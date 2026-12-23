/-
Tracks of arrows to their constant arrows.
-/
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Absolute
import Canon.Lemmas.InfinityCat.RelativeAdjoint.InitialSquare

/-!
# Tracks of arrows to their ends

An arrow `h` of `D` moves to the constant arrow at its target by `r ↦ h (max s r)`, over the
targets, and away from the constant arrow at its start by `r ↦ h (min s r)`, over the starts.
Both tracks keep the constant arrows: the targets are left adjoint and the starts right adjoint
to the constant arrows (compare Lurie, *Higher topos theory*, 2.4.7.12).

## Main definitions

* `FieldTheoryResults.DefectTriple.universalArrow D`, `endTracks D`, `startTracks D`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable (D : SSet.{u})

/-- The universal arrow of `D`. -/
def universalArrow : Δ[1] ⊗ arrowsFrom (𝟙 D) ⟶ D :=
  (β_ (Δ[1] : SSet.{u}) (arrowsFrom (𝟙 D))).hom ≫ arrowsFrom.homotopy (𝟙 (arrowsFrom (𝟙 D)))

/-- The universal arrow starts at the starts. -/
theorem endIncl_zero_universalArrow :
    endIncl 0 _ ≫ universalArrow D = arrowsFrom.base (𝟙 D) := by
  have h := arrowsFrom.ι₀_homotopy (𝟙 (arrowsFrom (𝟙 D)))
  rw [Category.id_comp, Category.comp_id] at h
  refine Eq.trans ?_ h
  rw [universalArrow, ← Category.assoc]
  rfl

/-- The universal arrow ends at the targets. -/
theorem endIncl_one_universalArrow :
    endIncl 1 _ ≫ universalArrow D = arrowsFrom.π (𝟙 D) := by
  have h := arrowsFrom.ι₁_homotopy (𝟙 (arrowsFrom (𝟙 D)))
  rw [Category.id_comp] at h
  refine Eq.trans ?_ h
  rw [universalArrow, ← Category.assoc]
  rfl

/-- The homotopy of a family of arrows is the universal arrow on it. -/
theorem homotopy_eq_universalArrow {Z : SSet.{u}} (f : Z ⟶ arrowsFrom (𝟙 D)) :
    arrowsFrom.homotopy f = (β_ Z Δ[1]).hom ≫ (Δ[1] : SSet.{u}) ◁ f ≫ universalArrow D := by
  rw [← Category.comp_id f, arrowsFrom.homotopy_comp, universalArrow, Category.comp_id]
  rfl

/-- The universal arrow of a constant arrow is constant. -/
theorem idArrow_universalArrow :
    (Δ[1] : SSet.{u}) ◁ arrowsFrom.idArrow (𝟙 D) ≫ universalArrow D = snd _ _ := by
  rw [← cancel_epi (β_ D Δ[1]).hom, ← homotopy_eq_universalArrow, arrowsFrom.homotopy_idArrow,
    Category.comp_id]
  rfl

/-- Arrows moved to the constant arrows at their targets. -/
def endTracks : Δ[1] ⊗ arrowsFrom (𝟙 D) ⟶ arrowsFrom (𝟙 D) :=
  arrowsFrom.mk (universalArrow D)
    ((β_ (Δ[1] ⊗ arrowsFrom (𝟙 D)) Δ[1]).hom ≫ maxCylinder _ ≫ universalArrow D) (by
      rw [Category.comp_id]
      exact (congrArg (· ≫ universalArrow D) (endIncl_zero_maxCylinder _) :).trans
        (Category.id_comp _))

/-- The starts along the tracks to the ends are the points of the arrows. -/
theorem endTracks_base : endTracks D ≫ arrowsFrom.base (𝟙 D) = universalArrow D :=
  arrowsFrom.mk_base _ _ _

/-- The tracks to the ends lie over the targets. -/
theorem endTracks_π : endTracks D ≫ arrowsFrom.π (𝟙 D) = snd _ _ ≫ arrowsFrom.π (𝟙 D) := by
  rw [← arrowsFrom.ι₁_homotopy, endTracks, arrowsFrom.homotopy_mk, ← endIncl_one_universalArrow,
    ← Category.assoc (snd _ _), ← endIncl_one_maxCylinder]
  rfl

/-- The tracks to the ends start at the identity. -/
theorem endIncl_zero_endTracks : endIncl 0 _ ≫ endTracks D = 𝟙 _ := by
  refine arrowsFrom.hom_ext ?_ ?_
  · rw [Category.assoc, endTracks_base, endIncl_zero_universalArrow, Category.id_comp]
  · rw [arrowsFrom.homotopy_comp, endTracks, arrowsFrom.homotopy_mk,
      homotopy_eq_universalArrow, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    refine Eq.trans ?_ (congrArg ((β_ (arrowsFrom (𝟙 D)) Δ[1]).hom ≫ ·)
      ((congrArg (· ≫ universalArrow D) (whiskerLeft_endIncl_zero_maxCylinder _) :).trans
        (Category.id_comp _)))
    rfl

/-- The tracks to the ends end at the constant arrows at the targets. -/
theorem endIncl_one_endTracks :
    endIncl 1 _ ≫ endTracks D = arrowsFrom.π (𝟙 D) ≫ arrowsFrom.idArrow (𝟙 D) := by
  refine arrowsFrom.hom_ext ?_ ?_
  · rw [Category.assoc, endTracks_base, endIncl_one_universalArrow, Category.assoc,
      arrowsFrom.idArrow_base, Category.comp_id]
  · rw [arrowsFrom.homotopy_comp, endTracks, arrowsFrom.homotopy_mk, arrowsFrom.homotopy_comp,
      arrowsFrom.homotopy_idArrow, Category.comp_id]
    refine Eq.trans ?_ (Eq.trans (congrArg ((β_ (arrowsFrom (𝟙 D)) Δ[1]).hom ≫ ·)
      (congrArg (· ≫ universalArrow D) (whiskerLeft_endIncl_one_maxCylinder _) :)) ?_)
    · rfl
    · rw [Category.assoc, endIncl_one_universalArrow, whiskerRight_fst, ← Category.assoc]
      rfl

/-- The tracks to the ends keep the constant arrows. -/
theorem idArrow_endTracks :
    (Δ[1] : SSet.{u}) ◁ arrowsFrom.idArrow (𝟙 D) ≫ endTracks D =
      snd _ _ ≫ arrowsFrom.idArrow (𝟙 D) := by
  refine arrowsFrom.hom_ext ?_ ?_
  · rw [Category.assoc, endTracks_base, idArrow_universalArrow, Category.assoc,
      arrowsFrom.idArrow_base, Category.comp_id]
  · rw [arrowsFrom.homotopy_comp, endTracks, arrowsFrom.homotopy_mk, arrowsFrom.homotopy_comp,
      arrowsFrom.homotopy_idArrow, Category.comp_id]
    refine Eq.trans ?_ (Eq.trans (congrArg ((β_ (Δ[1] ⊗ D) Δ[1]).hom ≫ maxCylinder D ≫ ·)
      (idArrow_universalArrow D)) ?_)
    · rfl
    · rw [whiskerRight_fst]
      rfl

/-- Arrows moved from the constant arrows at their starts. -/
def startTracks : Δ[1] ⊗ arrowsFrom (𝟙 D) ⟶ arrowsFrom (𝟙 D) :=
  arrowsFrom.mk (snd _ _ ≫ arrowsFrom.base (𝟙 D))
    ((β_ (Δ[1] ⊗ arrowsFrom (𝟙 D)) Δ[1]).hom ≫ minCylinder _ ≫ universalArrow D) (by
      rw [Category.comp_id, ← endIncl_zero_universalArrow, ← Category.assoc (snd _ _),
        ← endIncl_zero_minCylinder]
      rfl)

/-- The tracks from the starts lie over the starts. -/
theorem startTracks_base :
    startTracks D ≫ arrowsFrom.base (𝟙 D) = snd _ _ ≫ arrowsFrom.base (𝟙 D) :=
  arrowsFrom.mk_base _ _ _

/-- The tracks from the starts begin at the constant arrows at the starts. -/
theorem endIncl_zero_startTracks :
    endIncl 0 _ ≫ startTracks D = arrowsFrom.base (𝟙 D) ≫ arrowsFrom.idArrow (𝟙 D) := by
  refine arrowsFrom.hom_ext ?_ ?_
  · rw [Category.assoc, startTracks_base, ← Category.assoc, lift_snd, Category.id_comp,
      Category.assoc, arrowsFrom.idArrow_base, Category.comp_id]
  · rw [arrowsFrom.homotopy_comp, startTracks, arrowsFrom.homotopy_mk, arrowsFrom.homotopy_comp,
      arrowsFrom.homotopy_idArrow, Category.comp_id]
    refine Eq.trans ?_ (Eq.trans (congrArg ((β_ (arrowsFrom (𝟙 D)) Δ[1]).hom ≫ ·)
      (congrArg (· ≫ universalArrow D) (whiskerLeft_endIncl_zero_minCylinder _) :)) ?_)
    · rfl
    · rw [Category.assoc, endIncl_zero_universalArrow, whiskerRight_fst, ← Category.assoc]
      rfl

/-- The tracks from the starts end at the identity. -/
theorem endIncl_one_startTracks : endIncl 1 _ ≫ startTracks D = 𝟙 _ := by
  refine arrowsFrom.hom_ext ?_ ?_
  · rw [Category.assoc, startTracks_base, ← Category.assoc, lift_snd, Category.id_comp]
  · rw [arrowsFrom.homotopy_comp, startTracks, arrowsFrom.homotopy_mk,
      homotopy_eq_universalArrow, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    refine Eq.trans ?_ (congrArg ((β_ (arrowsFrom (𝟙 D)) Δ[1]).hom ≫ ·)
      ((congrArg (· ≫ universalArrow D) (whiskerLeft_endIncl_one_minCylinder _) :).trans
        (Category.id_comp _)))
    rfl

/-- The tracks from the starts keep the constant arrows. -/
theorem idArrow_startTracks :
    (Δ[1] : SSet.{u}) ◁ arrowsFrom.idArrow (𝟙 D) ≫ startTracks D =
      snd _ _ ≫ arrowsFrom.idArrow (𝟙 D) := by
  refine arrowsFrom.hom_ext ?_ ?_
  · rw [Category.assoc, startTracks_base, whiskerLeft_snd_assoc, Category.assoc]
  · rw [arrowsFrom.homotopy_comp, startTracks, arrowsFrom.homotopy_mk, arrowsFrom.homotopy_comp,
      arrowsFrom.homotopy_idArrow, Category.comp_id]
    refine Eq.trans ?_ (Eq.trans (congrArg ((β_ (Δ[1] ⊗ D) Δ[1]).hom ≫ minCylinder D ≫ ·)
      (idArrow_universalArrow D)) ?_)
    · rfl
    · rw [whiskerRight_fst]
      rfl

end FieldTheoryResults.DefectTriple

end
