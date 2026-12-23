/-
Cells starting at the unit, with their strict vertices pinned.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PathProducts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedTriangles
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitResolved

/-!
# Cells at a unit as pinned cells

When the units lift to the pins, a step at a unit with its strict end pinned is a step with both
ends pinned, and two steps at a unit with their strict vertices pinned are a pinned triangle,
compatibly with the faces.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.pinStart`, `pinTriangles`: the pinned cells.
* `FusionFieldTheory.CosliceTwo.pinTriangles_face`, `pinTriangles_last`: their faces.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J]

/-- Paths in a product are determined by their two parts. -/
theorem pathsProduct_ext {A X Y : J ⥤ SSet.{0}} {π π' : A ⟶ Canon.pathDiagram (X ⊗ Y)}
    (h₁ : π ≫ Functor.whiskerRight (fst X Y) (ihom Δ[1]) =
      π' ≫ Functor.whiskerRight (fst X Y) (ihom Δ[1]))
    (h₂ : π ≫ Functor.whiskerRight (snd X Y) (ihom Δ[1]) =
      π' ≫ Functor.whiskerRight (snd X Y) (ihom Δ[1])) : π = π' :=
  NatTrans.ext (funext fun j ↦ MonoidalClosed.uncurry_injective
    (CartesianMonoidalCategory.hom_ext _ _
      ((MonoidalClosed.uncurry_natural_right _ _).symm.trans
        ((congrArg MonoidalClosed.uncurry (NatTrans.congr_app h₁ j)).trans
          (MonoidalClosed.uncurry_natural_right _ _)))
      ((MonoidalClosed.uncurry_natural_right _ _).symm.trans
        ((congrArg MonoidalClosed.uncurry (NatTrans.congr_app h₂ j)).trans
          (MonoidalClosed.uncurry_natural_right _ _)))))

namespace CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ) {K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {k : K ⟶ stepCells Z m ⦋0⦌} {j₀ : stepCells Z 0 ⦋0⦌ ⟶ K} (hj : j₀ ≫ k = stepsUnit Z m ⦋0⦌)

/-- A cell at a unit with paths from its strict end to the pins, with the start at the unit. -/
def pinStart : hoPullbackFunctor (unitTail Z m) k ⟶ closedPins k :=
  hoPullbackMk (hoPullbackFunctor.fst _ _ ≫ unitToResolved Z m)
    (lift (hoPullbackFunctor.fst _ _ ≫ hoPullbackFunctor.snd _ _ ≫ fst _ _ ≫ j₀)
      (hoPullbackFunctor.snd _ _))
    (pairedPaths
      ((hoPullbackFunctor.fst _ _ ≫ hoPullbackFunctor.snd _ _ ≫ fst _ _ ≫ stepsUnit Z m ⦋0⦌) ≫
        constPaths _)
      (hoPullbackPaths (unitTail Z m) k))
    (by
      rw [pairedPaths_eval, Category.assoc, constPaths_eval, Category.comp_id,
        hoPullbackPaths_start, Category.assoc, unitToResolved_image]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.tensorHom_fst]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.tensorHom_snd, Category.comp_id])
    (by
      rw [pairedPaths_eval, Category.assoc, constPaths_eval, Category.comp_id,
        hoPullbackPaths_end, CartesianMonoidalCategory.lift_map]
      simp only [Category.assoc, hj])

/-- Two steps at a unit with paths from their strict vertices to the pins. -/
def pinTriangles : hoPullbackFunctor (unitTails Z m) (k ⊗ₘ k) ⟶ closedTriangles k :=
  hoPullbackMk (hoPullbackFunctor.fst _ _ ≫ unitToTriangles Z m)
    (lift (hoPullbackFunctor.fst _ _ ≫ hoPullbackFunctor.snd _ _ ≫ fst _ _ ≫ j₀)
      (hoPullbackFunctor.snd _ _))
    (pairedPaths
      ((hoPullbackFunctor.fst _ _ ≫ hoPullbackFunctor.snd _ _ ≫ fst _ _ ≫ stepsUnit Z m ⦋0⦌) ≫
        constPaths _)
      (hoPullbackPaths (unitTails Z m) (k ⊗ₘ k)))
    (by
      rw [pairedPaths_eval, Category.assoc, constPaths_eval, Category.comp_id,
        hoPullbackPaths_start, Category.assoc, show unitToTriangles Z m ≫ resolvedImage _ =
          hoPullbackFunctor.snd _ _ ≫ unitTriple Z m from hoPullbackMap_snd ..]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.tensorHom_fst]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.tensorHom_snd, Category.comp_id])
    (by
      rw [pairedPaths_eval, Category.assoc, constPaths_eval, Category.comp_id,
        hoPullbackPaths_end, CartesianMonoidalCategory.lift_map]
      simp only [Category.assoc, hj])

/-- The cell of a pinned face. -/
theorem trianglesFace_cell (i : Fin 3) :
    trianglesFace k i ≫ hoPullbackFunctor.fst _ _ =
      hoPullbackFunctor.fst _ _ ≫ resolvedFace Z m i :=
  hoPullbackFunctor.map_fst ..

/-- The pins of a pinned face. -/
theorem trianglesFace_pins (i : Fin 3) :
    trianglesFace k i ≫ hoPullbackFunctor.snd _ _ =
      hoPullbackFunctor.snd _ _ ≫ faceProjection K i :=
  hoPullbackMap_snd ..

/-- The paths of a pinned face. -/
theorem trianglesFace_paths (i : Fin 3) :
    trianglesFace k i ≫ hoPullbackPaths _ _ =
      hoPullbackPaths _ _ ≫ Functor.whiskerRight (faceEnds Z m i) (ihom Δ[1]) :=
  hoPullbackMap_paths ..

/-- The pin of a vertex of the edge. -/
def pinTail (K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) (e : Fin 2) : K ⊗ K ⟶ K :=
  match e with
  | 0 => fst _ _
  | 1 => snd _ _

/-- The pins of a vertex lie over it. -/
theorem pinTail_pins (e : Fin 2) : (k ⊗ₘ k) ≫ edgeTail Z m e = pinTail K e ≫ k := by
  fin_cases e <;> simp [edgeTail, pinTail]

/-- **The faces keeping the start** of pinned triangles at a unit. -/
theorem pinTriangles_face (e : Fin 2) :
    pinTriangles Z m hj ≫ trianglesFace k (faceIndex e) =
      hoPullbackFunctor.map (unitFace Z m e) (pinTail K e) (edgeTail Z m e)
        (unitFace_tail Z m e).symm (pinTail_pins Z m e) ≫ pinStart Z m hj := by
  have hs : hoPullbackFunctor.fst (unitTails Z m) (k ⊗ₘ k) ≫ unitFace Z m e ≫
      hoPullbackFunctor.snd (stepEnds Z m) (unitPair Z m) ≫ fst _ _ =
      hoPullbackFunctor.fst (unitTails Z m) (k ⊗ₘ k) ≫
        hoPullbackFunctor.snd (stepVertices Z m) (unitTriple Z m) ≫ fst _ _ := by
    rw [← Category.assoc (unitFace Z m e), show unitFace Z m e ≫ hoPullbackFunctor.snd _ _ =
      hoPullbackFunctor.snd _ _ ≫ (𝟙 _ ⊗ₘ edgeTail Z m e) from hoPullbackMap_snd ..,
      Category.assoc, CartesianMonoidalCategory.tensorHom_fst, Category.comp_id]
  have hf : unitToTriangles Z m ≫ resolvedFace Z m (faceIndex e) =
      unitFace Z m e ≫ unitToResolved Z m := by
    rw [unitToTriangles, resolvedFace, resolvedMap, unitFace, unitToResolved,
      hoPullbackFunctor.map_comp, hoPullbackFunctor.map_comp]
    refine hoPullbackFunctor.map_congr _ _ (by simp) ?_ (by simp)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      fin_cases e <;> simp [faceIndex, faceEnds, edgeTail, unitPair, unitTriple]
  refine hoPullback_ext ?_ ?_ ?_
  · rw [Category.assoc, trianglesFace_cell, Category.assoc, pinTriangles,
      pinStart, hoPullbackMk_fst, ← Category.assoc, hoPullbackMk_fst, Category.assoc, hf,
      ← Category.assoc (hoPullbackFunctor.map _ _ _ _ _), hoPullbackFunctor.map_fst,
      Category.assoc]
  · rw [Category.assoc, trianglesFace_pins, Category.assoc, pinTriangles, pinStart,
      hoPullbackMk_snd, ← Category.assoc, hoPullbackMk_snd, CartesianMonoidalCategory.comp_lift
      (hoPullbackFunctor.map _ _ _ _ _), ← Category.assoc (hoPullbackFunctor.map _ _ _ _ _),
      hoPullbackFunctor.map_fst, hoPullbackMap_snd, Category.assoc, reassoc_of% hs]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      fin_cases e <;> simp [faceIndex, faceProjection, pinTail]
  · rw [Category.assoc, trianglesFace_paths, Category.assoc, pinTriangles, pinStart,
      hoPullbackMk_path, ← Category.assoc, hoPullbackMk_path]
    refine pathsProduct_ext ?_ ?_
    · rw [Category.assoc, Category.assoc (hoPullbackFunctor.map _ _ _ _ _), pairedPaths_fst,
        ← Functor.whiskerRight_comp, ← Category.assoc (hoPullbackFunctor.map _ _ _ _ _),
        ← Category.assoc (hoPullbackFunctor.map _ _ _ _ _), hoPullbackFunctor.map_fst,
        Category.assoc]
      simp only [Category.assoc]
      rw [reassoc_of% hs, show faceEnds Z m (faceIndex e) ≫ fst _ _ = fst _ _ by
        fin_cases e <;> simp [faceIndex, faceEnds], pairedPaths_fst]
    · rw [Category.assoc, Category.assoc (hoPullbackFunctor.map _ _ _ _ _), pairedPaths_snd,
        ← Functor.whiskerRight_comp, hoPullbackMap_paths,
        show faceEnds Z m (faceIndex e) ≫ snd _ _ = snd _ _ ≫ edgeTail Z m e by
          fin_cases e <;> simp [faceIndex, faceEnds, edgeTail],
        Functor.whiskerRight_comp, ← Category.assoc, pairedPaths_snd]

/-- **The face off the start** of pinned triangles at a unit. -/
theorem pinTriangles_last :
    pinTriangles Z m hj ≫ trianglesFace k 0 =
      hoPullbackFunctor.map (unitLastFace Z m) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (unitLastFace_image Z m).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) := by
  refine hoPullback_ext ?_ ?_ ?_
  · rw [Category.assoc, trianglesFace_cell, hoPullbackFunctor.map_fst,
      pinTriangles, ← Category.assoc, hoPullbackMk_fst, Category.assoc]
    rfl
  · rw [Category.assoc, trianglesFace_pins, hoPullbackMap_snd, pinTriangles,
      ← Category.assoc, hoPullbackMk_snd, Category.comp_id,
      show faceProjection K 0 = snd _ _ from rfl, CartesianMonoidalCategory.lift_snd]
  · rw [Category.assoc, trianglesFace_paths, hoPullbackMap_paths, pinTriangles,
      ← Category.assoc, hoPullbackMk_path, show faceEnds Z m 0 = snd _ _ from rfl,
      pairedPaths_snd, Functor.whiskerRight_id']
    exact (Category.comp_id _).symm

end CosliceTwo

end FusionFieldTheory
