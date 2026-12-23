import Canon.InfinityCat.ConeLeg
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Preservation
import Canon.Lemmas.InfinityCat.PrRLimits.RightMapPullback

/-!
# Limits from preserved colimits in the opposite

If the opposite of a map of quasicategories preserves colimits of small discrete diagrams and
spans, these existing in the opposite of the source, then the source has all small limits and the
map preserves them.

## Main results

* `InfinityCat.nonempty_diagramLimit_of_hasPreservedColimit_op`,
  `InfinityCat.preservesSmallLimits_of_hasPreservedColimit_op`.

See more: Lurie, *Higher topos theory*, Proposition 4.4.2.7.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {F : X ⟶ Y}
  (hcoprod : ∀ (J : Type u) [Small.{w} J] (p : (∐ fun _ : J => (Δ[0] : SSet.{u})) ⟶ X.op),
    HasPreservedColimit (opFunctor.map F) p)
  (hpush : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ X.op,
    HasPreservedColimit (opFunctor.map F) σ)

omit [Quasicategory Y] in
include hcoprod hpush in
/-- **Small limits from preserved colimits in the opposite.** -/
theorem nonempty_diagramLimit_of_hasPreservedColimit_op (K : SSet.{u})
    (hK : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) : Nonempty (DiagramLimit p) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨c, hc⟩ := exists_isColimitCocone_of_small
    (fun J _ q => (hcoprod J q).imp fun _ => And.left) (fun σ => (hpush σ).imp fun _ => And.left)
    K.op (fun n => small_map opObjEquiv) (opFunctor.map p)
  exact ⟨⟨opObjEquiv ((coneOpIso K p).inv.app _ c),
    (isLimitCone_iff_isColimitCocone_coneOpIso K p _).2 (by
      rw [Equiv.symm_apply_apply, Iso.inv_hom_id_app_apply]
      exact hc)⟩⟩

include hcoprod hpush in
/-- **The map preserves small limits.** -/
theorem preservesSmallLimits_of_hasPreservedColimit_op :
    InfinityCat.PreservesSmallLimits.{w} F := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  exact preservesSmallLimits_iff_op.2 fun K hK =>
    preservesColimitsOfShape_of_small hcoprod hpush K hK

end InfinityCat
