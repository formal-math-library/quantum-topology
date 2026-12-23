import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RepresentationTheory.Basic

open scoped TensorProduct

namespace LieAlgebra

section Coadjoint

variable {R G L : Type*} [CommRing R] [Group G] [LieRing L] [LieAlgebra R L]
variable (Ad : Representation R G L) (ξ : Module.Dual R L)

/-- The stabilizer `G_ξ = {g ∈ G : Ad*(g) ξ = ξ}` of `ξ ∈ 𝔤*` under the coadjoint action.
See more: clay-harmonic-analysis-trace-formula, §17.3, unnumbered.
Catalogue: nt-def-coadjoint-action. -/
def coadjointStabilizer : Subgroup G where
  carrier := {g | Ad.dual g ξ = ξ}
  mul_mem' := by
    intro a b (ha : Ad.dual a ξ = ξ) (hb : Ad.dual b ξ = ξ)
    show Ad.dual (a * b) ξ = ξ
    rw [map_mul, Module.End.mul_apply, hb, ha]
  one_mem' := by
    show Ad.dual 1 ξ = ξ
    rw [map_one, Module.End.one_apply]
  inv_mem' := by
    intro a ha
    have ha : Ad.dual a ξ = ξ := ha
    calc Ad.dual a⁻¹ ξ = Ad.dual a⁻¹ (Ad.dual a ξ) := by rw [ha]
      _ = ξ := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply]

/-- The coadjoint orbit `O_ξ = {Ad*(g) ξ : g ∈ G}` of `ξ ∈ 𝔤*`, identified with `G/G_ξ` by
`g ↦ Ad*(g) ξ`.
See more: clay-harmonic-analysis-trace-formula, §17.3, unnumbered.
Catalogue: nt-def-coadjoint-action. -/
def coadjointOrbitOfRep : Set (Module.Dual R L) :=
  Set.range fun g => Ad.dual g ξ

end Coadjoint

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (ξ : Module.Dual R L)

/-- The Lie algebra `𝔤_ξ = {X ∈ 𝔤 : ad*(X) ξ = 0}` of the coadjoint stabilizer of `ξ ∈ 𝔤*`, as a
Lie subalgebra of `𝔤`; `ad*(X) ξ` is Mathlib's `⁅X, ξ⁆`. The quotient `𝔤 ⧸ 𝔤_ξ` is the tangent
space to `O_ξ` at `ξ`.
See more: clay-harmonic-analysis-trace-formula, §17.3, unnumbered.
Catalogue: nt-def-coadjoint-action. -/
def coadjointLieStabilizer : LieSubalgebra R L where
  carrier := {X | ⁅X, ξ⁆ = 0}
  add_mem' := by
    intro X Y hX hY
    simp_all only [Set.mem_ofPred_eq, add_lie, add_zero]
  zero_mem' := by simp only [Set.mem_ofPred_eq, zero_lie]
  smul_mem' := by
    intro c X hX
    simp_all only [Set.mem_ofPred_eq, smul_lie, smul_zero]
  lie_mem' := by
    intro X Y hX hY
    simp_all only [Set.mem_ofPred_eq, lie_lie, lie_zero, sub_self]

/-- The Kirillov form `ω_ξ(X, Y) = ξ⁅X, Y⁆ = -(ad*(X) ξ)(Y)` on `𝔤`, for `ξ ∈ 𝔤*`: an
alternating bilinear form whose kernel is `𝔤_ξ`.
See more: clay-harmonic-analysis-trace-formula, §17.3, eq. (17.3.1).
Catalogue: nt-def-kirillov-kostant-souriau-form. -/
def kirillovForm : LinearMap.BilinForm R L :=
  LinearMap.mk₂ R (fun X Y => ξ ⁅X, Y⁆) (fun _ _ _ => by simp only [add_lie, map_add])
    (fun _ _ _ => by simp only [smul_lie, map_smul, smul_eq_mul])
    (fun _ _ _ => by simp only [lie_add, map_add])
    (fun _ _ _ => by simp only [lie_smul, map_smul, smul_eq_mul])

/-- The Kirillov form descended to `𝔤 ⧸ 𝔤_ξ = T_ξ O_ξ`: `ω̄_ξ(X̄, Ȳ) = ξ⁅X, Y⁆`, well defined since
`𝔤_ξ` lies in the kernel of `ω_ξ` on both sides.
See more: clay-harmonic-analysis-trace-formula, §17.3, eq. (17.3.1).
Catalogue: nt-def-kirillov-kostant-souriau-form. -/
def kirillovFormQuot : LinearMap.BilinForm R (L ⧸ (coadjointLieStabilizer ξ).toSubmodule) :=
  have h₁ : ∀ X ∈ coadjointLieStabilizer ξ, ∀ Y, ξ ⁅X, Y⁆ = 0 := fun X hX Y => by
    simpa only [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero] using
      LinearMap.congr_fun (show ⁅X, ξ⁆ = 0 from hX) Y
  have h₂ : ∀ Y ∈ coadjointLieStabilizer ξ, ∀ X, ξ ⁅X, Y⁆ = 0 := fun Y hY X => by
    rw [← lie_skew, map_neg, h₁ Y hY X, neg_zero]
  (coadjointLieStabilizer ξ).toSubmodule.liftQ
    ((coadjointLieStabilizer ξ).toSubmodule.liftQ (kirillovForm ξ).flip fun Y hY =>
      LinearMap.mem_ker.mpr <| LinearMap.ext fun X => by
        simp only [kirillovForm, LinearMap.flip_apply, LinearMap.mk₂_apply, h₂ Y hY,
          LinearMap.zero_apply]).flip
    fun X hX => LinearMap.mem_ker.mpr <| Submodule.linearMap_qext _ <| LinearMap.ext fun Y => by
      simp only [kirillovForm, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        LinearMap.flip_apply, Submodule.liftQ_apply, LinearMap.mk₂_apply, h₁ X hX,
        LinearMap.zero_comp, LinearMap.zero_apply]

/-- The Kirillov–Kostant–Souriau 2-form at `ξ`: the alternating 2-form
`(X̄, Ȳ) ↦ ξ⁅X, Y⁆` on the tangent space `𝔤 ⧸ 𝔤_ξ` to the coadjoint orbit at `ξ`. As `ξ` runs
through an orbit `O` these values form the KKS 2-form on `O`.
See more: clay-harmonic-analysis-trace-formula, §17.3, eq. (17.3.1).
Catalogue: nt-def-kirillov-kostant-souriau-form. -/
def kirillovTwoForm : (L ⧸ (coadjointLieStabilizer ξ).toSubmodule) [⋀^Fin 2]→ₗ[R] R where
  toFun v := kirillovFormQuot ξ (v 0) (v 1)
  map_update_add' := by
    intro _ v i x y
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Function.update_self, map_add, ne_eq,
        one_ne_zero, zero_ne_one, not_false_eq_true, Function.update_of_ne, LinearMap.add_apply]
  map_update_smul' := by
    intro _ v i c x
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Function.update_self, map_smul, ne_eq,
        one_ne_zero, zero_ne_one, not_false_eq_true, Function.update_of_ne, LinearMap.smul_apply,
        smul_eq_mul]
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    have halt : ∀ x, kirillovFormQuot ξ x x = 0 := fun x => by
      obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simp only [kirillovFormQuot, kirillovForm, Submodule.liftQ_apply, LinearMap.flip_apply,
        LinearMap.mk₂_apply, lie_self, map_zero]
    fin_cases i <;> fin_cases j <;>
      simp_all only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq, not_true_eq_false,
        zero_ne_one, one_ne_zero, not_false_eq_true]

end LieAlgebra

namespace AlternatingMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The `d`-th wedge power `ω^d = ω ∧ ⋯ ∧ ω` of an alternating 2-form `ω`, an alternating
`2d`-form: `ω^0 = 1` and `ω^(d+1) = ω^d ∧ ω`, with Mathlib's shuffle-sum wedge product
(`AlternatingMap.domCoprod`, composed with multiplication `R ⊗ R → R`).
See more: clay-harmonic-analysis-trace-formula, §17.3, unnumbered.
Catalogue: nt-con-liouville-volume-form. -/
def wedgePow (ω : M [⋀^Fin 2]→ₗ[R] R) : (d : ℕ) → M [⋀^Fin (2 * d)]→ₗ[R] R
  | 0 => constOfIsEmpty R M (Fin 0) 1
  | d + 1 => ((LinearMap.mul' R R).compAlternatingMap ((wedgePow ω d).domCoprod ω)).domDomCongr
      (finSumFinEquiv.trans (finCongr (by omega)))

end AlternatingMap

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The Liouville volume form at `ξ ∈ 𝔤*`: the `d`-th wedge power `η = ω_ξ^d` of the KKS 2-form on
the tangent space `𝔤 ⧸ 𝔤_ξ` to the coadjoint orbit `O_ξ`, where `2d = dim 𝔤/𝔤_ξ = dim O_ξ`; a
top-degree alternating form. For `𝔤_ξ = 𝔤` (a point orbit) it is the constant `1`.

`K` has characteristic `0`, as in the source (`F` is `p`-adic): with the shuffle-sum wedge product
`ω^d(e₁, f₁, …, e_d, f_d) = d!` for the standard form, so in characteristic `p ≤ d` the form
`ω̄_ξ^d` vanishes although `ω̄_ξ` is nondegenerate, and is no volume form.
See more: clay-harmonic-analysis-trace-formula, §17.3, unnumbered.
Catalogue: nt-con-liouville-volume-form. -/
noncomputable def liouvilleForm [CharZero K] (ξ : Module.Dual K L) :
    (L ⧸ (coadjointLieStabilizer ξ).toSubmodule)
      [⋀^Fin (2 * (Module.finrank K (L ⧸ (coadjointLieStabilizer ξ).toSubmodule) / 2))]→ₗ[K] K :=
  (kirillovTwoForm ξ).wedgePow _

end LieAlgebra
