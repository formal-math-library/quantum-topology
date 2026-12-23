import Canon.AlgebraicTopology.TQFT.Equivariant.BField
import Mathlib.GroupTheory.Perm.Basic

namespace TuraevAlgebraWidening

/-- The trivial cocycle `b ≡ 1` for `S₂` acting on `Fin 2`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.11), §7.3.1
(p. 53).
Catalogue: qt-def-turaev-algebra-of-little-loops-on-a-g-space. -/
def oneB : ActionBField (Equiv.Perm (Fin 2)) (Fin 2) where
  b _ _ _ := 1
  cocycle _ _ _ _ := rfl
  one_left _ _ := rfl
  one_right _ _ := rfl

/-- The linear form `θ(f) = f(0)` on `A(Fin 2) = Fin 2 → ℂ`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.15)-(7.16),
§7.3.2 (p. 56).
Catalogue: qt-def-turaev-algebra-of-little-loops-on-a-g-space. -/
def theta0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0

/-- Fact (1), the declaration at the instance: the Turaev algebra data `T(Fin 2, 1, θ)` of
`oneB` with the form `θ(f) = f(0)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.15)-(7.16),
§7.3.2 (p. 56).
Catalogue: qt-def-turaev-algebra-of-little-loops-on-a-g-space. -/
noncomputable def turaev0 : ActionBField.TuraevAlgebraData (Equiv.Perm (Fin 2)) :=
  oneB.turaevAlgebra theta0

/-- `ε_x = χ_x ⊗ 1` is a little loop of `oneB` (every point is fixed by `1`).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.13)-(7.14),
§7.3.2 (p. 55).
Catalogue: qt-def-turaev-algebra-of-little-loops-on-a-g-space. -/
theorem eps_mem (x : Fin 2) : oneB.crossedOp (Pi.single x 1) 1 ∈ oneB.littleLoops := by
  refine Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨1, ?_⟩)
  refine Submodule.subset_span ⟨x, one_smul _ x, ?_⟩
  congr; exact Subsingleton.elim _ _

/-- The inner product of `T(Fin 2, 1, θ)` against `1` at `ε_x` is `θ(ε_x)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.15)-(7.16),
§7.3.2 (p. 56).
Catalogue: qt-def-turaev-algebra-of-little-loops-on-a-g-space. -/
theorem turaev0_form_eps_one (x : Fin 2) :
    turaev0.form ⟨_, eps_mem x⟩ 1 = theta0 (Pi.single x 1) := by
  change ActionBField.littleLoopTrace theta0 (oneB.crossedOp (Pi.single x 1) 1 * 1) = _
  rw [mul_one]
  change theta0 (oneB.crossedOp (Pi.single x 1) 1 (Finsupp.single 1 1) 1) = _
  rw [ActionBField.crossedOp, Finsupp.lsum_single]
  congr 1
  funext y
  simp [oneB]

/-- Fact (1), the form is not zero: `η(ε_0, 1) = θ(ε_0) = 1` in `T(Fin 2, 1, θ)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.15)-(7.16),
§7.3.2 (p. 56).
Catalogue: qt-def-turaev-algebra-of-little-loops-on-a-g-space. -/
theorem turaev0_form_eps0 : turaev0.form ⟨_, eps_mem 0⟩ 1 = 1 := by
  rw [turaev0_form_eps_one]
  rfl

/-- Fact (1), continued: `η(ε_1, 1) = θ(ε_1) = 0` in `T(Fin 2, 1, θ)`, though `ε_1 = σ(ε_0)` (not
proved in this file)
for the swap `σ`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.15)-(7.16),
§7.3.2 (p. 56).
Catalogue: qt-def-turaev-algebra-of-little-loops-on-a-g-space. -/
theorem turaev0_form_eps1 : turaev0.form ⟨_, eps_mem 1⟩ 1 = 0 := by
  rw [turaev0_form_eps_one]
  rfl

/-- Fact (2), the dropped assumptions negated at the same instance: `θ` is not `G`-invariant
(`θ(f(σ⁻¹ ·)) ≠ θ(f)` for the swap `σ` and `f = χ_0`) and not nondegenerate (`θ(ε_1) = 0`).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.15)-(7.16),
§7.3.2 (p. 56).
Catalogue: qt-def-turaev-algebra-of-little-loops-on-a-g-space. -/
theorem theta0_not_invariant_not_nondegenerate :
    (¬ ∀ (g : Equiv.Perm (Fin 2)) (f : Fin 2 → ℂ), theta0 (fun x => f (g⁻¹ • x)) = theta0 f) ∧
      ¬ ∀ x : Fin 2, theta0 (Pi.single x 1) ≠ 0 := by
  refine ⟨fun h => ?_, fun h => h 1 rfl⟩
  have h' := h (Equiv.swap 0 1) (Pi.single 0 1)
  simp [theta0, Equiv.Perm.smul_def, Equiv.swap_inv] at h'

/-- The printed kind of form: `θ(f) = f(0) + f(1)` on `A(Fin 2)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.15)-(7.16),
§7.3.2 (p. 56).
Catalogue: qt-def-turaev-algebra-of-little-loops-on-a-g-space. -/
def thetaSum : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 +
    LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1

/-- The printed case back: `θ(f) = f(0) + f(1)` is `S₂`-invariant and nondegenerate, the
source's assumptions on `θ`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.15)-(7.16),
§7.3.2 (p. 56).
Catalogue: qt-def-turaev-algebra-of-little-loops-on-a-g-space. -/
theorem thetaSum_invariant_nondegenerate :
    (∀ (g : Equiv.Perm (Fin 2)) (f : Fin 2 → ℂ), thetaSum (fun x => f (g⁻¹ • x)) = thetaSum f) ∧
      ∀ x : Fin 2, thetaSum (Pi.single x 1) ≠ 0 := by
  refine ⟨fun g f => ?_, fun x => ?_⟩
  · have h := Equiv.sum_comp g⁻¹ f
    simp only [Fin.sum_univ_two] at h
    simpa [thetaSum, Equiv.Perm.smul_def] using h
  · fin_cases x <;> simp [thetaSum]

end TuraevAlgebraWidening
