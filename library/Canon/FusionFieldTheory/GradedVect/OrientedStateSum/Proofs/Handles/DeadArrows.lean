/-
Dead morphisms of labels, from dead lines.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.DeadLabels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LabelArrowLines
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PartLabels

/-!
# Dead morphisms of labels

A property of the components of lines of length one is one of morphisms of labels of a circle, by
the lines of their arrows.  Where it passes to the long face of a line of length two from a short
one, it passes to composites; where it passes to the fold of a pair of lines starting in one
component from the first part, it passes to folds.  So a theory with two dead discs has a dead
identity at their circle.

## Main definitions and results

* `FusionFieldTheory.Handles.IsDeadArrow`: morphisms with dead lines.
* `FusionFieldTheory.Handles.IsDeadArrow.comp`, `FusionFieldTheory.Handles.IsDeadArrow.fold`:
  composites and folds.
* `FusionFieldTheory.Handles.dead_degenerate_of_disc`: **a dead disc gives a dead degenerate line.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open Canon.Bordism CobordismGeneral.Values
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Extension (Signs)
open FusionFieldTheory.CosliceTwo (lineLevel lineHom)

noncomputable section

namespace FusionFieldTheory.Handles

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (e : (C.obj (0 : ℕ)).Obj)
  (P : SSet.π₀ ((unitRelHom C 1).obj (op (lineLevel ⦋1⦌))) → Prop)

/-- The label of the unit circle, with its dimension explicit. -/
abbrev unitHubLabel (e : (C.obj (0 : ℕ)).Obj) : (labelHub e 1).Obj :=
  idHom (n := 0 + 1) (C.obj (1 : ℕ)) (gammaBase C e (1 : ℕ))

/-- A morphism of labels of a circle is dead when the line of an arrow of its class is. -/
def IsDeadArrow {u v : labelCat (n := 0) e 1} (g : u ⟶ v) : Prop :=
  ∃ f : ((labelHub e 1).homSpace u.as v.as).Obj,
    (hoCat.homMk f :) = g ∧ P (SSet.π₀.mk (arrowLine e f))

variable {e P} (hC : ∀ k : SegalGamma, IsCompleteNFoldSegal (C.obj k))

include hC in
/-- The class of an arrow is dead exactly when its line is. -/
theorem isDeadArrow_homMk_iff {x y : (labelHub e 1).Obj}
    (f : ((labelHub e 1).homSpace x y).Obj) :
    IsDeadArrow e P (hoCat.homMk f : (hoCat.mk x : labelCat (n := 0) e 1) ⟶ hoCat.mk y) ↔
      P (SSet.π₀.mk (arrowLine e f)) := by
  refine ⟨?_, fun h ↦ ⟨f, rfl, h⟩⟩
  rintro ⟨f', hf, h⟩
  exact (congrArg P (π₀_mk_arrowLine_congr e (hC _) hf)).mp h

/-- Long faces are dead with a short one. -/
abbrev DeadTriangles (P : SSet.π₀ ((unitRelHom C 1).obj (op (lineLevel ⦋1⦌))) → Prop) : Prop :=
  ∀ T : ((unitRelHom C 1).obj (op (lineLevel ⦋2⦌))) _⦋0⦌,
    P (SSet.π₀.mk (((unitRelHom C 1).map (lineHom (SimplexCategory.δ 2)).op).app (op ⦋0⦌) T)) ∨
      P (SSet.π₀.mk (((unitRelHom C 1).map (lineHom (SimplexCategory.δ 0)).op).app (op ⦋0⦌) T)) →
    P (SSet.π₀.mk (((unitRelHom C 1).map (lineHom (SimplexCategory.δ 1)).op).app (op ⦋0⦌) T))

/-- The image of a line of two circles at a change of label to one. -/
abbrev linePart (p : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) {a : SimplexCategory}
    (ℓ : ((unitRelHom C 2).obj (op (lineLevel a))) _⦋0⦌) :
    ((unitRelHom C 1).obj (op (lineLevel a))) _⦋0⦌ :=
  ((relHomMap (𝟙 _) (C.map p) (unitRelHom_comp C p)).app (op (lineLevel a))).app (op ⦋0⦌) ℓ

/-- The first end of a line of one circle. -/
abbrev lineStart (ℓ : ((unitRelHom C 1).obj (op (lineLevel ⦋1⦌))) _⦋0⦌) :
    ((unitRelHom C 1).obj (op (lineLevel ⦋0⦌))) _⦋0⦌ :=
  ((unitRelHom C 1).map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app (op ⦋0⦌) ℓ

/-- Folds of pairs starting in one component are dead with their first parts. -/
abbrev DeadFolds (P : SSet.π₀ ((unitRelHom C 1).obj (op (lineLevel ⦋1⦌))) → Prop) : Prop :=
  ∀ ℓ : ((unitRelHom C 2).obj (op (lineLevel ⦋1⦌))) _⦋0⦌,
    SSet.π₀.mk (lineStart (linePart (SegalGamma.segalMorphism 2 (0 : Fin 2)) ℓ)) =
      SSet.π₀.mk (lineStart (linePart (SegalGamma.segalMorphism 2 (1 : Fin 2)) ℓ)) →
    P (SSet.π₀.mk (linePart (SegalGamma.segalMorphism 2 (0 : Fin 2)) ℓ)) →
      P (SSet.π₀.mk (linePart SegalGamma.fold ℓ))

include hC in
/-- **Composites.** -/
theorem IsDeadArrow.comp (htri : DeadTriangles P) {u v w : labelCat (n := 0) e 1} (g : u ⟶ v)
    (g' : v ⟶ w) (h : IsDeadArrow e P g ∨ IsDeadArrow e P g') : IsDeadArrow e P (g ≫ g') := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 u
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 v
  obtain ⟨z, rfl⟩ := hoCat.mk_bijective.2 w
  have hs := isSegalSpace_labelHub e (hC ((1 : ℕ) : SegalGamma))
  obtain ⟨f, rfl⟩ := hoCat.exists_homMk_eq hs g
  obtain ⟨f', rfl⟩ := hoCat.exists_homMk_eq hs g'
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq hs (hoCat.homMk f ≫ hoCat.homMk f')
  obtain ⟨T, h₂, h₀, h₁⟩ := exists_line_of_comp e (hC _) f f' k hk.symm
  rw [← hk, isDeadArrow_homMk_iff hC, ← h₁]
  rw [isDeadArrow_homMk_iff hC, isDeadArrow_homMk_iff hC, ← h₂, ← h₀] at h
  exact htri T h

include hC in
/-- The part of the line of an arrow is the line of the part. -/
theorem isDeadArrow_part_iff {x y : (labelHub e 2).Obj}
    (p : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) (f : ((labelHub e 2).homSpace x y).Obj) :
    IsDeadArrow e P ((hoCat.map (labelChange e p)).map
        (hoCat.homMk f : (hoCat.mk x : labelCat (n := 0) e 2) ⟶ hoCat.mk y)) ↔
      P (SSet.π₀.mk (linePart p (arrowLine e f))) := by
  rw [hoCat.map_map_homMk]
  exact (isDeadArrow_homMk_iff hC _).trans
    (Iff.of_eq (congrArg (fun t ↦ P (SSet.π₀.mk t)) (arrowLine_map e p f)))

include hC in
/-- **Folds.** -/
theorem IsDeadArrow.fold (hfold : DeadFolds P) {z z' : labelCat (n := 0) e 2} (g : z ⟶ z')
    (i : Nonempty ((hoCat.map (labelChange e (SegalGamma.segalMorphism 2 (0 : Fin 2)))).obj z ≅
      (hoCat.map (labelChange e (SegalGamma.segalMorphism 2 (1 : Fin 2)))).obj z))
    (h : IsDeadArrow e P
      ((hoCat.map (labelChange e (SegalGamma.segalMorphism 2 (0 : Fin 2)))).map g)) :
    IsDeadArrow e P ((hoCat.map (labelChange e SegalGamma.fold)).map g) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 z
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 z'
  obtain ⟨f, rfl⟩ :=
    hoCat.exists_homMk_eq (isSegalSpace_labelHub e (hC ((2 : ℕ) : SegalGamma))) g
  rw [isDeadArrow_part_iff hC] at h ⊢
  refine hfold _ ?_ h
  have key : ∀ p : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      SSet.π₀.mk (lineStart (linePart p (arrowLine e f))) =
        SSet.π₀.mk (objLine e (objMap (labelChange e p) x)) := fun p ↦
    (congrArg (fun t ↦ SSet.π₀.mk (lineStart t)) (arrowLine_map e p f)).symm.trans
      (π₀_mk_source_arrowLine e _)
  obtain ⟨j⟩ := i
  rw [key, key]
  refine π₀_mk_labelLines_app e (Bridge.π₀_mk_app_eq ((labelHub e 1).map
    (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) ?_)
  exact @Extension.π₀_mk_eq_of_iso _ _ (isCompleteNFoldSegal_homSpace (hC _) _ _) _ _ j.hom
    (Iso.isIso_hom j)

include hC in
/-- **A dead identity has a dead degenerate line.** -/
theorem IsDeadArrow.degenerate {x : (labelHub e 1).Obj}
    (h : IsDeadArrow e P (𝟙 (hoCat.mk x : labelCat (n := 0) e 1))) :
    P (SSet.π₀.mk (((unitRelHom C 1).map (lineHom (a := ⦋1⦌) (b := ⦋0⦌) (SimplexCategory.σ (0 : Fin 1))).op).app
      (op ⦋0⦌) (objLine e x))) := by
  rw [← arrowLine_idHom]
  refine (isDeadArrow_homMk_iff hC _).1 ?_
  rw [hoCat.homMk_idHom]
  exact h

section Discs

variable (hS : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
  (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌)
  {x y x' : (labelHub e 1).Obj} (f : ((labelHub e 1).homSpace x y).Obj)
  (f' : ((labelHub e 1).homSpace x' x).Obj)
  (i : (hoCat.mk y : hoCat (labelHub e 1)) ≅
    hoCat.mk (unitHubLabel e))
  (i' : (hoCat.mk (unitHubLabel e) :
    hoCat (labelHub e 1)) ≅ hoCat.mk x')
  (h : SSet.π₀.mk (lineSquare (arrowLine e f)) = SSet.π₀.mk (discValue W reversedDisc))
  (h' : SSet.π₀.mk (lineSquare (arrowLine e f')) = SSet.π₀.mk (discValue W orientedDisc))
  (htri : DeadTriangles P) (hfold : DeadFolds P)

include hS hd i i' h h' htri hfold in
/-- **A dead disc gives a dead degenerate line** at its circle. -/
theorem dead_degenerate_of_disc
    (hdead : P (SSet.π₀.mk (arrowLine e f)) ∨ P (SSet.π₀.mk (arrowLine e f'))) :
    P (SSet.π₀.mk (((unitRelHom C 1).map (lineHom (a := ⦋1⦌) (b := ⦋0⦌) (SimplexCategory.σ (0 : Fin 1))).op).app
      (op ⦋0⦌) (objLine e x))) := by
  rw [lineSquare_arrowLine] at h h'
  refine IsDeadArrow.degenerate hS.2 ?_
  rcases hdead with hdead | hdead
  · exact dead_id_of_death hS hd W e f (IsDeadArrow.comp hS.2 htri)
      (fun g j _ ↦ IsDeadArrow.fold hS.2 hfold g j) i h f' i' h'
      ((isDeadArrow_homMk_iff hS.2 f).2 hdead)
  · exact dead_id_of_birth hS hd W e f (IsDeadArrow.comp hS.2 htri)
      (fun g j _ ↦ IsDeadArrow.fold hS.2 hfold g j) i h f' i' h'
      ((isDeadArrow_homMk_iff hS.2 f').2 hdead)

end Discs

end FusionFieldTheory.Handles
