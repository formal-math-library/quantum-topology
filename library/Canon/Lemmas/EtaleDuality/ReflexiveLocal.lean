import Canon.Lemmas.EtaleDuality.Reflexive
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Reflexive objects and functors that take duals to duals

Let `D` and `D'` be dualities of `𝒯` and `𝒱`. A functor from `𝒯` to `𝒱` that takes duals to duals
keeps reflexive objects. If a family of such functors detects isomorphisms, then an object of `𝒯` is
reflexive if its images are. Retracts of reflexive objects are reflexive.

## Main results

* `EtaleDuality.isReflexive_obj`
* `EtaleDuality.isReflexive_of_jointlyReflectIsomorphisms`
-/

open CategoryTheory Opposite

namespace EtaleDuality

variable {𝒯 : Type*} [Category* 𝒯] [HasShift 𝒯 ℤ] {D : 𝒯ᵒᵖ ⥤ 𝒯} {c : ObjectProperty 𝒯}
  {η : 𝟭 𝒯 ⟶ D.rightOp ⋙ D}

/-- Retracts of reflexive objects are reflexive. -/
instance [c.IsStableUnderRetracts] : (isReflexive c η).IsStableUnderRetracts where
  of_retract r h := ⟨⟨c.prop_of_retract r h.1.1, c.prop_of_retract (r.op.map D) h.1.2⟩, fun n ↦
    MorphismProperty.of_retract (P := .isomorphisms 𝒯)
      (NatTrans.retractArrowApp η (r.map (shiftFunctor 𝒯 n))) (h.2 n)⟩

/-- A functor that takes duals to duals keeps reflexive objects. -/
theorem isReflexive_obj {𝒱 : Type*} [Category* 𝒱] [HasShift 𝒱 ℤ] {D' : 𝒱ᵒᵖ ⥤ 𝒱}
    {c' : ObjectProperty 𝒱} [c'.IsClosedUnderIsomorphisms] {η' : 𝟭 𝒱 ⟶ D'.rightOp ⋙ D'}
    (V : 𝒯 ⥤ 𝒱) [V.CommShift ℤ]
    (hV : ∀ K, Nonempty (V.obj (D.obj (op K)) ≅ D'.obj (op (V.obj K))))
    (hV' : ∀ K, IsIso (η.app K) → IsIso (η'.app (V.obj K))) (hc : ∀ K, c K → c' (V.obj K)) {K : 𝒯}
    (hK : isReflexive c η K) : isReflexive c' η' (V.obj K) :=
  ⟨⟨hc K hK.1.1, c'.prop_of_iso (hV K).some (hc _ hK.1.2)⟩, fun n ↦
    (NatTrans.isIso_app_iff_of_iso η' ((V.commShiftIso n).app K)).1 (hV' _ (hK.2 n))⟩

/-- An object is reflexive if its images under functors are that take duals to duals and together
detect isomorphisms. -/
theorem isReflexive_of_jointlyReflectIsomorphisms {I : Type*} {𝒱 : I → Type*}
    [∀ i, Category (𝒱 i)] [∀ i, HasShift (𝒱 i) ℤ] {D' : ∀ i, (𝒱 i)ᵒᵖ ⥤ 𝒱 i}
    {c' : ∀ i, ObjectProperty (𝒱 i)} [∀ i, (c' i).IsClosedUnderIsomorphisms]
    {η' : ∀ i, 𝟭 (𝒱 i) ⟶ (D' i).rightOp ⋙ D' i} {V : ∀ i, 𝒯 ⥤ 𝒱 i} [∀ i, (V i).CommShift ℤ]
    (h : JointlyReflectIsomorphisms V)
    (hV : ∀ i K, Nonempty ((V i).obj (D.obj (op K)) ≅ (D' i).obj (op ((V i).obj K))))
    (hV' : ∀ i K, IsIso ((η' i).app ((V i).obj K)) → IsIso ((V i).map (η.app K)))
    (hc : ∀ K, (∀ i, c' i ((V i).obj K)) → c K) {K : 𝒯}
    (hK : ∀ i, isReflexive (c' i) (η' i) ((V i).obj K)) : isReflexive c η K :=
  ⟨⟨hc K fun i ↦ (hK i).1.1, hc _ fun i ↦ (c' i).prop_of_iso (hV i K).some.symm (hK i).1.2⟩,
    fun n ↦ (h.isIso_iff _).2 fun i ↦ hV' i _
      ((NatTrans.isIso_app_iff_of_iso (η' i) (((V i).commShiftIso n).app K)).2 ((hK i).2 n))⟩

end EtaleDuality
