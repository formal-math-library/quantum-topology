import Canon.AlgebraicTopology.TQFT.Equivariant.BField
import Mathlib.GroupTheory.Perm.Basic

namespace LittleLoopTraceWidening

/-- The trivial cocycle `b ≡ 1` for `S₂` acting on `Fin 2`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.11), §7.3.1
(p. 53).
Catalogue: qt-def-algebra-of-little-loops-loop-subalgebra-of-the-twisted-cross. -/
def oneB : ActionBField (Equiv.Perm (Fin 2)) (Fin 2) where
  b _ _ _ := 1
  cocycle _ _ _ _ := rfl
  one_left _ _ := rfl
  one_right _ _ := rfl

/-- The linear form `θ(f) = f(0)` on `A(Fin 2) = Fin 2 → ℂ`, not `S₂`-invariant.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.13)-(7.14),
§7.3.2 (p. 55).
Catalogue: qt-def-algebra-of-little-loops-loop-subalgebra-of-the-twisted-cross. -/
def theta0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0

/-- `littleLoopTrace θ` of a degree-`1` operator `f ⊗ 1` of `oneB` is `θ(f)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.13)-(7.14),
§7.3.2 (p. 55).
Catalogue: qt-def-algebra-of-little-loops-loop-subalgebra-of-the-twisted-cross. -/
theorem littleLoopTrace_crossedOp_one (θ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (f : Fin 2 → ℂ) :
    ActionBField.littleLoopTrace θ (oneB.crossedOp f 1) = θ f := by
  change θ (oneB.crossedOp f 1 (Finsupp.single 1 1) 1) = θ f
  rw [ActionBField.crossedOp, Finsupp.lsum_single]
  congr 1
  funext x
  simp [oneB]

/-- Fact (1), the declaration at the instance: the trace of the little loop `ℓ_{1, 0} = ε_0`
is `θ(ε_0) = 1`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.13)-(7.14),
§7.3.2 (p. 55).
Catalogue: qt-def-algebra-of-little-loops-loop-subalgebra-of-the-twisted-cross. -/
theorem littleLoopTrace_theta0_eps0 :
    ActionBField.littleLoopTrace theta0 (oneB.crossedOp (Pi.single 0 1) 1) = 1 := by
  rw [littleLoopTrace_crossedOp_one]
  rfl

/-- Fact (1), continued: the trace of the little loop `ℓ_{1, 1} = ε_1 = σ(ε_0)` is
`θ(ε_1) = 0`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.13)-(7.14),
§7.3.2 (p. 55).
Catalogue: qt-def-algebra-of-little-loops-loop-subalgebra-of-the-twisted-cross. -/
theorem littleLoopTrace_theta0_eps1 :
    ActionBField.littleLoopTrace theta0 (oneB.crossedOp (Pi.single 1 1) 1) = 0 := by
  rw [littleLoopTrace_crossedOp_one]
  rfl

/-- Fact (2), the dropped assumption negated at the same instance: `θ` is not `G`-invariant,
`θ(f(σ⁻¹ ·)) ≠ θ(f)` for the swap `σ` and `f = ε_0`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.13)-(7.14),
§7.3.2 (p. 55).
Catalogue: qt-def-algebra-of-little-loops-loop-subalgebra-of-the-twisted-cross. -/
theorem theta0_not_invariant :
    ¬ ∀ (g : Equiv.Perm (Fin 2)) (f : Fin 2 → ℂ), theta0 (fun x => f (g⁻¹ • x)) = theta0 f := by
  intro h
  have h' := h (Equiv.swap 0 1) (Pi.single 0 1)
  simp [theta0, Equiv.Perm.smul_def, Equiv.swap_inv] at h'

end LittleLoopTraceWidening
