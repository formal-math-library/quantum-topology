/-
Givental's action of `R`-matrices and translations on families of cohomology classes.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Givental's group action

An `R`-matrix on `(V, η)` is a series `R(z) = 1 + R₁ z + …` of endomorphisms preserving the
residue pairing.  It acts on families of cohomology classes on moduli spaces of curves by a sum
over stable graphs; a vector series `T(z)` acts by translation.

## Main definitions

* `RMatrix η`: the `R`-matrices.
* `RMatrix.edgeCoeff`: the coefficients of the edge series `E(z', z'')`.
* `RMatrix.translationCoeff`: the coefficients of `T(z) = z(1 - R⁻¹(z)1)`.
* `ModuliIntersectionData.naturalFamilies`: the space `A^DM` of multilinear natural families.
* `ModuliIntersectionData.IsTranslation`: a family is the translate `TΘ`.
* `ModuliIntersectionData.IsRMatrixAction`: a family is `RΘ`.
-/

universe u

open Finset TensorProduct

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- An **`R`-matrix** on a space `V` with pairing `η`: a series `R(z) = ∑ R_k z^k` of
endomorphisms of `V` with `R₀ = 1` and `η(R(z)u, R(-z)w) = η(u, w)` for all `u`, `w`.  In finite
dimension and for a nondegenerate pairing this is the symplectic condition `R^*(z) = R⁻¹(-z)` of the
source (`RMatrix.exists_series_eq_iff_adjoint`).

See more: teleman-structure-2d-semi p.8 ; teleman-structure-2d-semi p.19
Convention: the series `E(z)` of the source is written `R(z)`. -/
structure RMatrix (η : LinearMap.BilinForm ℂ V) where
  /-- The series `R(z)`. -/
  series : PowerSeries (Module.End ℂ V)
  /-- The constant term is the identity. -/
  constantCoeff_series : PowerSeries.constantCoeff series = 1
  /-- The symplectic condition, coefficient by coefficient. -/
  symplectic (k : ℕ) (u w : V) : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
    (-1 : ℂ) ^ p.2 * η (PowerSeries.coeff p.1 series u) (PowerSeries.coeff p.2 series w) =
      if k = 0 then η u w else 0

/-- The inverse bivector `η⁻¹ ∈ V ⊗ V` of a nondegenerate pairing: `∑ b_i ⊗ b^i` for a basis `b`
and the basis `b^i` dual to it for `η`. -/
def LinearMap.BilinForm.copairing (η : LinearMap.BilinForm ℂ V) (hη : η.Nondegenerate) :
    V ⊗[ℂ] V :=
  TensorProduct.map (η.toDual hη).symm.toLinearMap LinearMap.id
    ((dualTensorHomEquiv ℂ V V).symm LinearMap.id)

namespace RMatrix

variable {η : LinearMap.BilinForm ℂ V} (R : RMatrix η)

/-- The coefficients of the inverse series `R⁻¹(z)`. -/
def invCoeff (k : ℕ) : Module.End ℂ V :=
  PowerSeries.coeff k (PowerSeries.invOfUnit R.series 1)

/-- The coefficient of `z'^a z''^b` in `η⁻¹ - (R⁻¹(z') ⊗ R⁻¹(z''))η⁻¹`. -/
def defectCoeff (hη : η.Nondegenerate) (a b : ℕ) : V ⊗[ℂ] V :=
  (if a = 0 ∧ b = 0 then η.copairing hη else 0) -
    TensorProduct.map (R.invCoeff a) (R.invCoeff b) (η.copairing hη)

/-- The coefficient of `z'^a z''^b` in the **edge series**
`E(z', z'') = (η⁻¹ - (R⁻¹(z') ⊗ R⁻¹(z''))η⁻¹) / (z' + z'')` of an `R`-matrix.  If `F_{a,b}` are
the coefficients of the numerator, it is `∑_{j ≤ b} (-1)^j F_{a+1+j, b-j}`; the numerator
vanishes at `z' = -z''`. It is the only series whose product with `z' + z''` is the numerator
(`RMatrix.eq_edgeCoeff`), and minus the source's quadratic Hamiltonian `W`
(`RMatrix.eq_neg_edgeCoeff_iff`).

See more: teleman-structure-2d-semi p.19 ; teleman-structure-2d-semi p.25
Convention: it is `-W` for the `W` of p.19 and p.28: p.25 inserts `W` at every node with a minus sign, so an edge of a stable graph, whose insertion has the sign `+`, carries `-W`. -/
def edgeCoeff (hη : η.Nondegenerate) (a b : ℕ) : V ⊗[ℂ] V :=
  ∑ j ∈ Finset.range (b + 1), (-1 : ℂ) ^ j • R.defectCoeff hη (a + 1 + j) (b - j)

/-- The coefficient of `z^k` in the **translation vector** `T(z) = z(1 - R⁻¹(z)1)` fixed by an
`R`-matrix and the unit `1`.  A semisimple theory with flat unit `1` arises from its part of degree
zero by exactly one `R`-matrix and one translation, and the translation is this one, by
`RMatrix.exists_isRMatrixAction_iff`.  It is the only series `T(z)` with `R(z)(z 1 - T(z)) = z 1`
(`RMatrix.eq_translationCoeff_iff`).  It is the translation that keeps the unit: a forgotten point
of the translate of a semisimple theory of degree zero carries `R⁻¹(ψ)1`
(`RMatrix.pullback_forget_of_isTranslation`).  It is `-ζ` for the element
`ζ = z exp(-∑_{j>0} a_j z^j) - z` by which a theory with flat identity is translated, the
exponential being `R⁻¹(z)1`.

See more: teleman-structure-2d-semi p.19 ; teleman-structure-2d-semi p.27 ; teleman-structure-2d-semi p.29
Convention: the standard `z(1 - R⁻¹(z)1)` (PPZ, Fang–Zong p.15), `-ζ` for the `ζ` of p.10, as p.24 inserts `-ζ`. The last `ζ` of p.29 is it but for a star lost in print: for `E⁻¹(-z)1` read `E*(-z)1 = E⁻¹(z)1`, the equation of p.19 quoted there; as printed, in our formal reading, the unit is not kept (tests). So p.29 differs from itself, and p.19 and p.27 are followed. Any vector may stand for the identity of the Frobenius algebra. Where p.29 prints `R⁻¹(-z)` and the opposite sign it differs from p.19 with p.27 (and p.10). -/
def translationCoeff (one : V) : ℕ → V
  | 0 => 0
  | k + 1 => (if k = 0 then one else 0) - R.invCoeff k one

end RMatrix

/-- A family of cohomology classes `Θ_{g,n}(v₁, …, v_n)` on moduli spaces of curves. -/
abbrev ModuliIntersectionData.ClassFamily (M : ModuliIntersectionData.{u}) (V : Type*) : Type _ :=
  ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)

namespace ModuliIntersectionData

variable (M : ModuliIntersectionData.{u})

/-- The `m`-th term before push-forward and division by `m!` of a translation: the class
`Θ_{g,n+m}(v₁, …, v_n, T(ψ_{n+1}), …, T(ψ_{n+m}))`.  The powers of each `ψ` are taken up to
`3g - 3 + n + m`, the dimension of `M̄_{g,n+m}`, above which they vanish there. -/
def translationTerm (T : ℕ → V) (Θ : M.ClassFamily V) (g n m : ℕ) (v : Fin n → V) :
    ComplexCohomology (M.space g (n + m)) :=
  ∑ k : Fin m → Fin (3 * g + n + m - 2),
    Θ g (n + m) (Fin.append v fun j => T (k j)) *
      (List.ofFn fun j => M.psiClass (Fin.natAdd n j) ^ (k j : ℕ)).prod

/-- The space `A^DM` of the families which in every stable type are multilinear and natural in the
marked points: renumbering the points by `σ` renumbers the vectors.  The classes of a cohomological
field theory form such a family. -/
def naturalFamilies (V : Type*) [AddCommGroup V] [Module ℂ V] : Submodule ℂ (M.ClassFamily V) where
  carrier := {Θ | ∀ g n, 2 < 2 * g + n →
    (∃ W : MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)),
      ∀ x, Θ g n x = W x) ∧
    ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → V),
      ComplexCohomology.pullback (M.relabel σ).hom (Θ g n x) = Θ g n (x ∘ σ)}
  add_mem' {Θ Θ'} hΘ hΘ' g n h := by
    obtain ⟨⟨W, hW⟩, hσ⟩ := hΘ g n h
    obtain ⟨⟨W', hW'⟩, hσ'⟩ := hΘ' g n h
    exact ⟨⟨W + W', fun x => by simp [hW, hW']⟩, fun σ x => by simp [hσ, hσ']⟩
  zero_mem' g n h := ⟨⟨0, fun x => rfl⟩, fun σ x => map_zero _⟩
  smul_mem' c Θ hΘ g n h := by
    obtain ⟨⟨W, hW⟩, hσ⟩ := hΘ g n h
    exact ⟨⟨c • W, fun x => by simp [hW]⟩, fun σ x => by simp [hσ]⟩

/-- On the Deligne–Mumford spaces the family `Θ'` **is the translate** `TΘ` of `Θ ∈ A^DM` by the
series `T(z) = ∑ T_k z^k` without constant term: for stable `(g, n)`, `Θ'_{g,n}(v)` is the sum
`∑_{m≥0} β_m / m!` of the push-forwards
`β_m = p_{m*} Θ_{g,n+m}(v, T(ψ_{n+1}), …, T(ψ_{n+m}))`, where `p_m` forgets the last `m` points.
If `T = -a` starts in degree two, it is the source's sum with the signs `(-1)^m` and the insertions
`a(ψ)` (`ModuliIntersectionData.isTranslation_iff_translateSum`). The sum is finite when `T` starts
in degree two, as the terms with `m > 3g - 3 + n` then vanish for dimensional reasons.  In general
it is taken formally: `∑ β_m s^m / m!`, the translate by `sT`, is to be a rational function
`P(s) / q(s)` with `q(1) = 1`, and the sum is its value `P(1)` at `s = 1`.  A linear term scales the
projectors of a semisimple theory, as the source computes
(`FurtherNotions.GiventalAction.exists_isTranslation_projectors`), and there is no translate exactly
where one would be scaled to zero (`FurtherNotions.GiventalAction.exists_isTranslation_degreeZero_iff`).

Convention: it is `ₐΘ` for `a = -T` (sign as in PPZ §2.1, Fang–Zong p.15). Without linear term it is the finite sum. A linear term, formal on p.24, gives a rational function of `s`, taken at `s = 1` as on p.28; else there is no translate. Powers of `ψ` above the dimension are 0, unstable `M(g, n)` are empty. 

See more: teleman-structure-2d-semi p.24 ; teleman-structure-2d-semi p.28 ; fang-zong-topological-recursion-conifold p.15 -/
def IsTranslation (M : ModuliIntersectionData.{1}) (T : ℕ → V) (Θ Θ' : M.ClassFamily V) : Prop :=
  M.IsDeligneMumford ∧ T 0 = 0 ∧ Θ ∈ M.naturalFamilies V ∧
  ∀ (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V),
    ∃ (β : ℕ → ComplexCohomology (M.space g n)) (q : Polynomial ℂ)
      (P : Polynomial (ComplexCohomology (M.space g n))),
      (∀ m, IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
        (M.translationTerm T Θ g n m v) (β m)) ∧
      q.eval 1 = 1 ∧
      (PowerSeries.mk fun m => (m.factorial : ℂ)⁻¹ • β m) *
        (q.map (algebraMap ℂ _)).toPowerSeries = P.toPowerSeries ∧
      Θ' g n v = P.eval 1

/-- The class of a stable graph `Γ` before push-forward in the `R`-matrix action: on the vertices
the classes `Θ_{g(v),n(v)}`, with `R⁻¹(ψ)v` inserted on every leg and the two ends of every edge
contracted with `E(ψ', ψ'')`, expanded in a basis `b`. -/
def graphTerm {η : LinearMap.BilinForm ℂ V} (hη : η.Nondegenerate) (R : RMatrix η) {r : ℕ}
    (b : Module.Basis (Fin r) ℂ V) (Θ : M.ClassFamily V) {g n : ℕ} (Γ : StableGraph g n)
    (v : Fin n → V) : ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w)) :=
  ∑ k : Γ.Slot → Fin (3 * g + n - 2), ∑ i : Fin Γ.numEdges × Bool → Fin r,
    (∏ e, (b.tensorProduct b).repr
        (R.edgeCoeff hη (k (.inr (e, false))) (k (.inr (e, true))))
        (i (e, false), i (e, true))) •
      (List.ofFn fun w => ComplexCohomology.pullback
        ⟨fun x : ∀ w, M.space (Γ.genus w) (Γ.valence w) => x w, continuous_apply w⟩
        (Θ (Γ.genus w) (Γ.valence w)
            (fun a => Sum.elim (fun l => R.invCoeff (k (.inl l)) (v l)) (fun h => b (i h))
              (Γ.slot w a)) *
          (List.ofFn fun a : Fin (Γ.valence w) => M.psiClass a ^ (k (Γ.slot w a) : ℕ)).prod)).prod

/-- The family `Ω` **is the result `RΘ` of Givental's action** of the `R`-matrix `R` on `Θ`: for
stable `(g, n)`, `Ω_{g,n}(v)` is the sum over stable graphs `Γ` of `|Aut Γ|⁻¹ ξ_{Γ*}` of the
class with `Θ` at the vertices, `R⁻¹(ψ)v_l` on the legs and `E(ψ', ψ'')` on the edges.  It is taken
over numbered graphs with weight `1 / (V! E! 2^E)`; on the Deligne–Mumford spaces and for natural
families of classes of even degree this is the sum over isomorphism classes with weight
`1 / |Aut Γ|`: `ModuliIntersectionData.IsDeligneMumford.isRMatrixAction_iff_sum_classes`.

On the Deligne–Mumford spaces and for classes of even degree this is the action of the source: `Θ`
moves for the time one along the flow of the quadratic Hamiltonian `(R⁻¹(z₂)R(-z₁) - 1)/(z₁ + z₂)`,
which acts by push-forwards from the boundary divisors, and then the `i`-th argument is transformed
by `R⁻¹(ψ_i)`: see `ModuliIntersectionData.IsDeligneMumford.isRMatrixAction_iff_exists_flow`.

See more: teleman-structure-2d-semi p.24 ; teleman-structure-2d-semi p.19 ; teleman-structure-2d-semi p.25
Convention: the Pandharipande–Pixton–Zvonkine sum over stable graphs; every basis is asked to give the classes, which do not depend on it when `Θ` is multilinear, as in the source. Exponents of each `ψ` stop at `3g - 3 + n`, above which they vanish on the Deligne–Mumford spaces, the source's case. -/
def IsRMatrixAction {η : LinearMap.BilinForm ℂ V} (hη : η.Nondegenerate) (R : RMatrix η)
    (Θ Ω : M.ClassFamily V) : Prop :=
  ∀ (g n : ℕ), 2 < 2 * g + n → ∀ (v : Fin n → V) (r : ℕ) (b : Module.Basis (Fin r) ℂ V),
    ∃ β : StableGraph g n → ComplexCohomology (M.space g n),
      (∀ Γ : StableGraph g n, IsPushforward (M.glueGraph Γ)
        (M.productIntegral Γ.genus Γ.valence) (M.integral g n)
        (M.graphTerm hη R b Θ Γ v) (β Γ)) ∧
      Ω g n v = ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • β Γ

end ModuliIntersectionData
