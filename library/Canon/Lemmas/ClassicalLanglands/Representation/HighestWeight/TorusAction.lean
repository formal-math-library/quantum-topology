/-
The Lie algebra of a split torus acting on weight spaces.
-/
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.LieAction
import Canon.Lemmas.Comodule.WeightDecomposition
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The Lie algebra of a torus

For `φ : H → k[X]` the additive maps `l : X → k` are the tangent vectors at the unit of the
diagonalisable group with character group `X`. The vector of `l` acts on the weight space of `χ`
by `l χ`, and in characteristic zero these scalars determine the weight when `X` is free.

## Main results

* `HopfAlgebra.torusLie`: the point derivation of an additive map `X → k`.
* `FDComod.lieAction_torusLie_of_mem`: the action on a weight space.
* `FDComod.mem_weightSpace_of_forall_torusLie`: the weight spaces as joint eigenspaces.
-/

noncomputable section

open scoped TensorProduct

open Coalgebra

universe u v w

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] (φ : H →ₐc[k] AddMonoidAlgebra k X)

/-- The linear form `∑ c_x eˣ ↦ ∑ c_x l x` on the group algebra. -/
def characterForm (l : X →+ k) : AddMonoidAlgebra k X →ₗ[k] k :=
  Finsupp.linearCombination k l ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The value of the form at a character. -/
theorem characterForm_single (l : X →+ k) (x : X) (c : k) :
    characterForm l (AddMonoidAlgebra.single x c) = c * l x := by
  simp [characterForm]

/-- The form satisfies the Leibniz rule at the unit. -/
theorem characterForm_mul (l : X →+ k) (f g : AddMonoidAlgebra k X) :
    characterForm l (f * g) = counit f * characterForm l g + characterForm l f * counit g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f f' h h' => simp only [add_mul, map_add, h, h']; ring
  | single x a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g g' h h' => simp only [mul_add, map_add, h, h']; ring
    | single y b =>
      rw [AddMonoidAlgebra.single_mul_single]
      simp only [characterForm_single, AddMonoidAlgebra.counit_single,
        CommSemiring.counit_apply, map_add]
      ring

/-- The tangent vector at the unit of `Spec H` of the additive map `l : X → k`, pushed forward
along `φ`. -/
def torusLie (l : X →+ k) : PointDerivation k H :=
  PointDerivation.mk (characterForm l ∘ₗ (φ : H →ₐ[k] AddMonoidAlgebra k X).toLinearMap)
    fun a b => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, characterForm_mul]
      simp

/-- The value of `torusLie` on a function. -/
theorem toForm_torusLie (l : X →+ k) (a : H) :
    PointDerivation.toForm k H (torusLie φ l) a = characterForm l (φ a) :=
  rfl

end HopfAlgebra

namespace FDComod

open HopfAlgebra

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} (M : FDComod k H)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The vector of `l` acts on the weight space of `χ` by `l χ`. -/
theorem lieAction_torusLie_of_mem {χ : X} {v : M} (hv : v ∈ weightSpace φ M χ) (l : X →+ k) :
    M.lieAction (torusLie φ l) v = l χ • v := by
  have h : ∀ t : M ⊗[k] H, TensorProduct.rid k M
      ((PointDerivation.toForm k H (torusLie φ l)).lTensor M t) =
      TensorProduct.rid k M ((characterForm l).lTensor M (φ.toCoalgHom.toLinearMap.lTensor M t)) :=
    fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m a => simp [toForm_torusLie]; rfl
      | add x y hx hy => simp only [map_add, hx, hy]
  rw [lieAction_apply, act_apply, h, mem_weightSpace.1 hv, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, characterForm_single, one_mul]

variable [CharZero k] [Module.Free ℤ X]

/-- Additive maps to a field of characteristic zero separate a free abelian group. -/
theorem exists_apply_ne {χ ψ : X} (h : χ ≠ ψ) : ∃ l : X →+ k, l χ ≠ l ψ := by
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero ℤ (sub_ne_zero.mpr h)
  refine ⟨(Int.castAddHom k).comp g.toAddMonoidHom, fun he => hg ?_⟩
  rw [map_sub, sub_eq_zero]
  exact Int.cast_injective (α := k) he

/-- A joint eigenvector of the Lie algebra of the torus with the eigenvalues `l χ` has
weight `χ`. -/
theorem mem_weightSpace_of_forall_torusLie {χ : X} {v : M}
    (hv : ∀ l : X →+ k, M.lieAction (torusLie φ l) v = l χ • v) : v ∈ weightSpace φ M χ := by
  obtain ⟨g, hg, rfl⟩ := exists_finsupp_weight φ M v
  refine Submodule.sum_mem _ fun ψ hψ => ?_
  suffices ψ = χ from this ▸ hg ψ
  by_contra hne
  obtain ⟨l, hl⟩ := exists_apply_ne (k := k) hne
  have hsum := hv l
  classical
  simp only [Finsupp.sum, map_sum, lieAction_torusLie_of_mem M (hg _), Finset.smul_sum] at hsum
  have h0 := congrArg (act (weightFunctional φ ψ) M) hsum
  simp only [map_sum, map_smul, act_weightFunctional_eq φ M (hg _), smul_ite, smul_zero,
    Finset.sum_ite_eq', if_pos hψ] at h0
  have h1 : (l ψ - l χ) • g ψ = 0 := by rw [sub_smul, h0, sub_self]
  exact (Finsupp.mem_support_iff.1 hψ)
    ((smul_eq_zero.1 h1).resolve_left (sub_ne_zero.mpr hl))

end FDComod
