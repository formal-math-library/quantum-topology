/-
Detection of the turn along families of arrows with fixed source.
-/
import Canon.FusionFieldTheory.Proofs.RotationSphere.DetectsTurnPath

/-!
# Detection along families of arrows

A family of arrows of a simplicial space out of a fixed object is a family of homotopy arrows
out of it. So, if arrows into `c` follow the targets of such a family, composition detects the
turn at one parameter when it does at another one of the same component.

## Main results

* `FusionFieldTheory.RotationSphere.CompositionDetectsTurn.of_strictFamily`: detection moves
  along such a family.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace FusionFieldTheory.RotationSphere

variable {Y : SimplicialObject SSet.{0}} {a c b b' : (Y _⦋0⦌) _⦋0⦌}

/-- An arrow from `a` to `b` is, as an arrow out of `a`, itself with its target. -/
theorem targetIncl_point (e : (Y _⦋1⦌) _⦋0⦌) (hs : edgeSource Y e = a) (ht : edgeTarget Y e = b)
    {S : SSet.{0}} (K : S ⟶ Y _⦋1⦌) (hK : K ≫ arrowEnds Y =
      (K ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ lift (SSet.const a) (𝟙 (Y _⦋0⦌)))
    {s : S _⦋0⦌} (he : K.app _ s = e) :
    (targetIncl Y a b).app _ (HigherCat.mapSpace.point Y e hs ht) =
      (hoPullback.lift hK).app _ s := by
  subst he ht
  refine SSet.yonedaEquiv.symm.injective ?_
  rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, ← SSet.const_comp,
    HigherCat.mapSpace.point]
  refine (congrArg (· ≫ targetIncl Y a _)
    ((SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _))).trans ?_
  refine (hoPullback.lift_map _ _ _ _ _ _).trans
    ((hoPullback.lift_congr _ ?_ ?_).trans (hoPullback.comp_lift _ _).symm)
  · exact (Category.comp_id _).trans (SSet.const_comp _ _).symm
  · rw [SSet.comp_const, SSet.const_comp]; rfl

/-- **Detection moves along families of arrows out of a fixed object**, with arrows into `c`
following their targets. -/
theorem CompositionDetectsTurn.of_strictFamily (hY : ∀ m : ℕ, SSet.KanComplex (Y _⦋m⦌))
    {S : SSet.{0}} (K : S ⟶ Y _⦋1⦌)
    (hK : K ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = SSet.const a)
    {R : S ⟶ arrowsInto Y c}
    (hR : R ≫ hoPullback.snd _ _ = K ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    {s t : S _⦋0⦌} (hst : SSet.π₀.mk s = SSet.π₀.mk t) {e e' : (Y _⦋1⦌) _⦋0⦌}
    (he : K.app _ s = e) (he' : K.app _ t = e')
    (hs : edgeSource Y e = a) (ht : edgeTarget Y e = b)
    (hs' : edgeSource Y e' = a) (ht' : edgeTarget Y e' = b')
    {r : (HigherCat.mapSpace Y b c) _⦋0⦌} {r' : (HigherCat.mapSpace Y b' c) _⦋0⦌}
    (hr : (sourceIncl Y c b).app _ r = R.app _ s) (hr' : (sourceIncl Y c b').app _ r' = R.app _ t)
    (h : CompositionDetectsTurn (HigherCat.mapSpace.point Y e hs ht) r) :
    CompositionDetectsTurn (HigherCat.mapSpace.point Y e' hs' ht') r' := by
  have w : K ≫ arrowEnds Y =
      (K ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ lift (SSet.const a) (𝟙 (Y _⦋0⦌)) := by
    ext : 1
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, hK, SSet.comp_const]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, Category.comp_id]
  exact CompositionDetectsTurn.of_family hY (hoPullback.lift_snd w) hR hst
    ((congrArg (edgeTarget Y) he).trans ht) ((congrArg (edgeTarget Y) he').trans ht')
    (targetIncl_point e hs ht K w he) hr (targetIncl_point e' hs' ht' K w he') hr' h

end FusionFieldTheory.RotationSphere
