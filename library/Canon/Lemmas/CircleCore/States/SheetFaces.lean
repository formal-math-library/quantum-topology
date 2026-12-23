/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.FewerLevels
import Canon.Lemmas.CircleCore.States.SheetsOver

/-!
# Faces of the sheets over a surface

The sheets over a surface with levels are also sheets over this surface without one of its levels,
and so are their labels.

## Main definitions and results

* `AdditionalLemmas.CircleCore.Chart.face`, `AdditionalLemmas.CircleCore.Chart.faceSheet`
* `AdditionalLemmas.CircleCore.isMap_face`, `AdditionalLemmas.CircleCore.map_face_iso`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {b m l : ℕ} {Z : Stack (b + 1)}

/-- The framed bordism without the level `i`. -/
theorem Colouring.reindex_bordism (Y : Colouring Z m) (i : Fin (b + 2)) :
    StableStrTuple.reindex (levelMap 1 (SimplexCategory.δ i)) (Y.bordism l) =
      (Y.face i).bordism l := by
  have hI : ((Y.family (Z.isCutAt_levelCuts (l := l) (iUnion_subset Y.subset))).reindex
      (levelMap 1 (SimplexCategory.δ i))).I = levelCuts (Z.face i).c (Z.face i).mono l := by
    funext j
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  exact (PlanarFamily.toTuple_reindex _ _).trans
    (PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => and_congr Iff.rfl (by rw [hI]; rfl))

/-- The chart without the level `i`. -/
def Chart.face {s : (Discs.Bord m (b + 1)).Obj} {s' : (Discs.Bord m b).Obj} (i : Fin (b + 2))
    (hs : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) s = s') (c : Chart s) : Chart s' where
  stack := c.stack.face i
  colouring := c.colouring.face i
  bordism_eq := by
    rw [← c.colouring.reindex_bordism, c.bordism_eq, ← hs]
    exact (congrArg (fun t => objMap t s)
      (grids_map_second (R := PBordFrGamma 3 3) m (op ⦋1⦌) (SimplexCategory.δ i).op)).symm
  ground := c.ground

variable {s : (Discs.Bord 1 (b + 1)).Obj} {s' : (Discs.Bord 1 b).Obj} (i : Fin (b + 2))
  (hs : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) s = s')

/-- Sheets without the level `i`. -/
def Chart.faceSheet (c : Chart s) (u : c.Sheets) : (c.face i hs).Sheets :=
  (c.colouring.isPart_face i (fun _ => 𝟙 ⦋1⦌) c.ground).isPart_over.map u

theorem Chart.faceSheet_val (c : Chart s) (u : c.Sheets) : (c.faceSheet i hs u).1 =
    (fun j k => u.1.1 j (levelMap 1 (SimplexCategory.δ i.castSucc) j k), u.1.2) :=
  Prod.ext rfl (funext fun _ => Pits.flatten_of_notMem fun h => h.2 h.1)

theorem whiskerRight_parameter {W W' : NUpleSimplicialSpace.{0} 1} (k : W ⟶ W') :
    Functor.whiskerRight k (tensorLeft (Δ[l] : SSet.{0})) ≫ cylinderParameter W' l =
      cylinderParameter W l := by
  ext K : 2
  exact whiskerLeft_fst _ _

theorem whiskerRight_point {W W' : NUpleSimplicialSpace.{0} 1} (k : W ⟶ W') :
    Functor.whiskerRight k (tensorLeft (Δ[l] : SSet.{0})) ≫ cylinderPoint W' l =
      cylinderPoint W l ≫ k := by
  ext K : 2
  exact whiskerLeft_snd _ _

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {M : ℕ} (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
  (hf : IsConstantOnSheets f x) (hc : IsConstantOnClusters f M) (hM : 1 ≤ M)

theorem face_comp_fillingsι : Fill.face f i hs ≫ fillingsι _ =
    fillingsι _ ≫ gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i.succ) :=
  fillingsMap_ι _ _ _ _

/-- **Labels without the level `i`.** -/
theorem isMap_face (c : Chart s) : ((sheetCover h₀ hf hc hM s).family c).IsMap
    ((sheetCover h₀ hf hc hM s').family (c.face i hs)) (labelledWells.face i) (Fill.face f i hs)
      (c.faceSheet i hs) where
  map_comp {l} u := by
    have hP := c.colouring.isPart_face i (fun _ => 𝟙 ⦋1⦌) c.ground
    have hfloor := hP.reindex_floor c.colouring.isInside_iUnion
      (c.colouring.face i).isInside_iUnion u (g₀ := levelMap 1 (SimplexCategory.δ i)) fun j => by
        match j with
        | 0 => rfl
        | 1 => exact congrArg (·.toOrderHom) (SimplexCategory.δ_comp_δ (Fin.le_last i))
        | 2 => rfl
    have hsheet := hP.reindex_sheet c.colouring.isInside_iUnion
      (c.colouring.face i).isInside_iUnion u
    have h₁ := whiskerRight_parameter (l := l) (Fill.face f i hs)
    have h₂ := whiskerRight_point (l := l) (Fill.face f i hs)
    have ht : constHom (objMap ((gridsHom f).app _) s') _ = cylinderParameter (Fill f s) l ≫
        cellMap f (Stack.cell (c.colouring.face i).isInside_iUnion (c.faceSheet i hs ∘ u)).base :=
      ((congrArg (cylinderParameter _ l ≫ ·) ((c.colouring.face i).cellMap_base hc hM
        (P := c.ground) (c.faceSheet i hs ∘ u))).trans ((comp_constHom _ _).trans
          (congrArg (fun t => constHom (objMap ((gridsHom f).app _) t) _)
            (c.face i hs).bordism_eq))).symm
    refine (WellCell.label_face hf i hfloor hsheet
      (t' := fillStates h₀ (cylinderPoint _ l ≫ Fill.face f i hs) ht) ?_).trans ?_
    · exact congrArg (cylinderPoint _ l ≫ ·) (face_comp_fillingsι i hs).symm
    · let w := Stack.cell (c.colouring.face i).isInside_iUnion (c.faceSheet i hs ∘ u)
      refine (WellCell.label_ext hf (w := w) (w' := w) ?_ (congrArg (· ≫ cellMap f w.floor) h₁.symm)
        (congrArg (· ≫ cellMap f w.sheet) h₁.symm)).trans (WellCell.comp_label hf w _
          (t' := fillStates h₀ (cylinderPoint _ l ≫ Fill.face f i hs) ?_) ?_).symm
      · exact (fillStates_cell h₀ _ _).trans (fillStates_cell h₀ _ _).symm
      · exact ht.trans (congrArg (· ≫ cellMap f w.base) h₁.symm)
      · exact congrArg (· ≫ fillingsι _) h₂

variable {h₀ hf hc hM} {c c' : Chart s} {u : c.Sheets} {u' : c'.Sheets} {w : (Fill f s).Obj}
  {y y' : ((labelledWells (b + 1)).space x ⦋1⦌).Obj}

/-- The isomorphisms between the sheets over a surface, without the level `i`. -/
theorem map_face_iso (h : objMap (((sheetCover h₀ hf hc hM s).family c).obj u) w = y)
    (h' : objMap (((sheetCover h₀ hf hc hM s).family c').obj u') w = y') :
    (hoCat.map (labelledWells.face i)).mapIso (SimplexCover.iso h h') =
      SimplexCover.iso ((isMap_face i hs h₀ hf hc hM c).objMap_eq h)
        ((isMap_face i hs h₀ hf hc hM c').objMap_eq h') :=
  SimplexCover.map_iso (isMap_face i hs h₀ hf hc hM) (fun {c c'} v v' hv =>
    (c.faceSheet_val i hs v).trans ((congrArg (fun v => (fun j k => v.1 j (levelMap 1
      (SimplexCategory.δ i.castSucc) j k), v.2)) hv).trans (c'.faceSheet_val i hs v').symm)) h h'

end AdditionalLemmas.CircleCore

end
