/-
The generator of the unit category of a Deligne product has scalar endomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The unit of the Deligne product has scalar endomorphisms

Take a monoidal structure on the finite semisimple linear categories whose tensor product is the
Deligne product.  If the left unitor sends `e ⊠ x` to a copy of `x`, for an object `e` of the unit
category and one nonzero object `x`, then the endomorphisms of `e` are the scalars: the spaces
`End(e) ⊗ End(x)` and `End(x)` have the same finite dimension.  So the clause `unitObj_scalar` of
`CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat` follows from the unit law, and the unit
category is that of finite-dimensional vector spaces, as the source asks.

## Main results

* `Checks.DeligneUnit.finrank_end_eq_one`: `End(e)` is a line.
* `Checks.DeligneUnit.bijective_smul_id`: every endomorphism of `e` is one scalar times the
  identity.
-/

universe w v u

namespace Checks.DeligneUnit

open CategoryTheory Bicategory FinSemisimpleLinCat Limits TensorProduct
open scoped Pseudofunctor.StrongTrans

variable {k : Type w} [Field k] {S : TensorAssociator (FinSemisimpleLinCat.{w, v, u} k)}

/-- The left unitor `l : 1 ⊠ C ⟶ C` is an equivalence of categories. -/
theorem isEquivalence_lApp (U : TensorUnit S) (C : FinSemisimpleLinCat.{w, v, u} k) :
    (U.lApp C).functor.IsEquivalence :=
  (CategoryTheory.Equivalence.mk (U.lApp C).functor (U.leftUnitor.inv.app C).functor
    { hom := U.leftUnitor.unit.hom.as.app C
      inv := U.leftUnitor.unit.inv.as.app C
      hom_inv_id := congrArg (fun m => m.as.app C) U.leftUnitor.unit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app C) U.leftUnitor.unit.inv_hom_id }
    { hom := U.leftUnitor.counit.hom.as.app C
      inv := U.leftUnitor.counit.inv.as.app C
      hom_inv_id := congrArg (fun m => m.as.app C) U.leftUnitor.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app C)
        U.leftUnitor.counit.inv_hom_id }).isEquivalence_functor

variable (B : DeligneBox S) (U : TensorUnit S) {C : FinSemisimpleLinCat.{w, v, u} k}

/-- If the left unitor sends `e ⊠ x` to a copy of `x`, for one nonzero object `x`, then the
endomorphisms of the object `e` of the unit category form a line. -/
theorem finrank_end_eq_one {e : U.unit} {x : C} (hx : ¬ IsZero x)
    (i : (U.lApp C).functor.obj (B.pure e x) ≅ x) : Module.finrank k (e ⟶ e) = 1 := by
  have := isEquivalence_lApp U C
  have := Linear.HomFinite.finiteDimensional_hom (k := k) x x
  have := Linear.HomFinite.finiteDimensional_hom (k := k) e e
  obtain ⟨t, -⟩ := (B.isDeligneProduct U.unit C).exists_homEquiv e e x x
  let l : (B.pure e x ⟶ B.pure e x) ≃ₗ[k] (x ⟶ x) :=
    (LinearEquiv.ofBijective ((U.lApp C).functor.mapLinearMap k)
      ⟨(U.lApp C).functor.map_injective, (U.lApp C).functor.map_surjective⟩).trans
      (Linear.homCongr k i i)
  have h := (t.trans l).finrank_eq
  rw [Module.finrank_tensorProduct] at h
  have hpos : 0 < Module.finrank k (x ⟶ x) := by
    rw [Module.finrank_pos_iff]
    exact ⟨𝟙 x, 0, fun h0 => hx ((IsZero.iff_id_eq_zero x).2 h0)⟩
  exact Nat.eq_of_mul_eq_mul_right hpos (by rw [h, one_mul])

/-- If the left unitor sends `e ⊠ x` to a copy of `x`, for one nonzero object `x`, then every
endomorphism of the object `e` of the unit category is one scalar times the identity. -/
theorem bijective_smul_id {e : U.unit} {x : C} (hx : ¬ IsZero x)
    (i : (U.lApp C).functor.obj (B.pure e x) ≅ x) :
    Function.Bijective fun a : k => a • 𝟙 e := by
  have h := finrank_end_eq_one B U hx i
  have := Linear.HomFinite.finiteDimensional_hom (k := k) e e
  have hne : 𝟙 e ≠ 0 := fun h0 => by
    have : Subsingleton (e ⟶ e) := ⟨fun f g => ((IsZero.iff_id_eq_zero e).2 h0).eq_of_src f g⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    exact zero_ne_one h
  exact ⟨smul_left_injective k hne, fun f => (finrank_eq_one_iff_of_nonzero' (𝟙 e) hne).1 h f⟩

end Checks.DeligneUnit
