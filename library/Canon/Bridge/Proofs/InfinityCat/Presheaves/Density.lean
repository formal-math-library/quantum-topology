import Canon.Bridge.Proofs.InfinityCat.Presheaves.TwistedArrowInitial
import Canon.Lemmas.InfinityCat.TwistedArrow.Symmetry
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Twisted arrows with fixed source

Sources and targets of twisted arrows are natural.  Turning twisted arrows round exchanges sources
and targets, so identities, which are initial among the twisted arrows with a given target, are
also initial among those with a given source.

See more: Lurie, *Higher algebra*, Proposition 5.2.1.10.

## Main results

* `SSet.TwistedArrow.isStronglyInitial_of_isPullback_source`: identities are initial among the
  twisted arrows with fixed source.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet.TwistedArrow

/-- The source is natural. -/
lemma map_comp_source {R C : SSet.{u}} (r : R ⟶ C) :
    edgewiseSubdivision.map r ≫ C.twistedDiagonal ≫ fst _ _ =
      (R.twistedDiagonal ≫ fst _ _) ≫ opFunctor.map r := by
  ext d x
  exact (NatTrans.naturality_apply r
    (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj d.unop) d.unop).op x).symm

/-- The target is natural. -/
lemma map_comp_target {R C : SSet.{u}} (r : R ⟶ C) :
    edgewiseSubdivision.map r ≫ C.twistedDiagonal ≫ snd _ _ =
      (R.twistedDiagonal ≫ snd _ _) ≫ r := by
  ext d x
  exact (NatTrans.naturality_apply r (AugmentedSimplexCategory.inr' d.unop d.unop).op x).symm

/-- The source of an identity. -/
lemma source_idArrow {C : SSet.{u}} (c : C.op _⦋0⦌) :
    (C.twistedDiagonal ≫ fst _ _).app (op ⦋0⦌) (idArrow (opObjEquiv c)) = c := by
  change C.map (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj ⦋0⦌) ⦋0⦌).op
    (C.map (SimplexCategory.const (SimplexCategory.edgewise.obj ⦋0⦌) ⦋0⦌ 0).op c) = c
  refine (map_comp_op C _ _ _).symm.trans ?_
  exact (congrArg (fun g => C.map g c) (Quiver.Hom.unop_inj
    (SimplexCategory.isTerminalZero.hom_ext _ _))).trans (Functor.map_id_apply C _ c)

variable {C : SSet.{u}} [Quasicategory C]

/-- Among the twisted arrows with a fixed source the identity is strongly initial. -/
theorem isStronglyInitial_of_isPullback_source {W : SSet.{u}} {c : C.op _⦋0⦌}
    {i : W ⟶ edgewiseSubdivision.obj C} {t : W ⟶ Δ[0]}
    (h : IsPullback i t (C.twistedDiagonal ≫ fst _ _) (SSet.const c))
    {v : W _⦋0⦌} (hv : i.app _ v = idArrow (opObjEquiv c)) :
    InfinityCat.IsStronglyInitial v := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  refine isStronglyInitial_of_isPullback (X := C.op) (c := c) (i := i ≫ (flipIso C).inv) (t := t)
    (h.of_iso (Iso.refl _) (flipIso C).symm (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_
      (by simp)) ?_
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
    rw [← flipIso_hom_source, Iso.inv_hom_id_assoc]
  · rw [NatTrans.comp_app_apply, hv, ← flipIso_hom_idArrow]
    exact congrArg (fun φ : edgewiseSubdivision.obj C.op ⟶ edgewiseSubdivision.obj C.op =>
      φ.app (op ⦋0⦌) (idArrow c)) (flipIso C).hom_inv_id

end SSet.TwistedArrow
