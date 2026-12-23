import Canon.Lemmas.ComplementaryLemmas.TotTower.PathComplexLoops
import Canon.Lemmas.StableHomotopy.LevelHomotopy

/-!
# The loops that come from the stage of index `2`

In the tower of the cosimplicial spectrum of loops, paths and points of a spectrum `Z`, every loop
of `Z` comes from the stages of index `0` and `1`. A family on the simplices up to dimension `2`
contains a contraction of its loop, so that the map from the stage of index `2` to the loop spectrum
induces zero on homotopy groups.
-/

universe u

open CategoryTheory SequentialSpectrum
open scoped Simplicial unitInterval

noncomputable section

namespace ComplementaryLemmas.PathComplex

open SimplexFace SequentialTower

variable {Z : SequentialSpectrum.{u}} {k : ℕ}

/-- The path that a family has at a point of the edge. -/
def side (f : (totSpectrum (object Z) 3).space k) (y : stdSimplex ℝ (Fin 2)) : C(I, Z.space k) :=
  (f.1 ⟨1, by decide⟩ y).1.1 (𝟙 _)

/-- The point that a family has at a point of the triangle. -/
def filling (f : (totSpectrum (object Z) 3).space k) (z : stdSimplex ℝ (Fin 3)) : Z.space k :=
  (f.1 ⟨2, by decide⟩ z).1.2 (𝟙 _)

variable (f : (totSpectrum (object Z) 3).space k)

/-- The paths start at the base point. -/
theorem side_zero (y : stdSimplex ℝ (Fin 2)) : side f y 0 = Z.base k :=
  (f.1 ⟨1, by decide⟩ y).2.start _

/-- On the face opposite to the vertex `0` the points are the end points of the paths. -/
theorem filling_face_zero (y : stdSimplex ℝ (Fin 2)) : filling f (face 0 y) = side f y 1 := by
  have h := f.2 1 (by decide) 0 y
  refine (congrArg (fun x : (level Z ⦋2⦌).space k => x.1.2 (𝟙 _)) h).trans ?_
  exact (f.1 ⟨1, by decide⟩ y).2.face (𝟙 _)

/-- On the other faces the points are the base point. -/
theorem filling_eq_base {z : stdSimplex ℝ (Fin 3)} (i : Fin 2) (hz : z i.succ = 0) :
    filling f z = Z.base k := by
  have h := f.2 1 (by decide) i.succ (collapse i.succ z)
  refine (congrArg (filling f) (face_collapse hz).symm).trans ?_
  refine (congrArg (fun x : (level Z ⦋2⦌).space k => x.1.2 (𝟙 _)) h).trans ?_
  exact (f.1 ⟨1, by decide⟩ (collapse i.succ z)).2.other (𝟙 _) i

/-- The path at the vertex `1` is the loop of the family. -/
theorem side_vertex_one (s : I) : side f (face 0 (default : stdSimplex ℝ (Fin 1))) s =
    (Hom.app (toLoop Z 3 three_pos) k f : Path (Z.base k) (Z.base k)) s := by
  have h := f.2 0 (by decide) 0 (default : stdSimplex ℝ (Fin 1))
  refine (congrArg (fun x : (level Z ⦋1⦌).space k => x.1.1 (𝟙 _) s) h).trans ?_
  exact congrArg (fun g => (f.1 ⟨0, by decide⟩ (default : stdSimplex ℝ (Fin 1))).1.1 g s)
    ((Category.comp_id _).trans SimplexCategory.δ_zero_eq_const)

/-- The path at the vertex `0` is constant. -/
theorem side_vertex_zero {y : stdSimplex ℝ (Fin 2)} (hy : y 1 = 0) (s : I) :
    side f y s = Z.base k := by
  have h := f.2 0 (by decide) 1 (collapse 1 y)
  refine (congrArg (fun y => side f y s) (face_collapse hy).symm).trans ?_
  refine (congrArg (fun x : (level Z ⦋1⦌).space k => x.1.1 (𝟙 _) s) h).trans ?_
  refine Eq.trans ?_ ((f.1 ⟨0, by decide⟩ (collapse 1 y)).2.const s)
  exact congrArg (fun g => (f.1 ⟨0, by decide⟩ (collapse 1 y)).1.1 g s)
    ((Category.comp_id _).trans SimplexCategory.δ_one_eq_const)

/-- The paths of a family depend continuously on the family and the point of the edge. -/
theorem continuous_side : Continuous fun x : (totSpectrum (object Z) 3).space k ×
    stdSimplex ℝ (Fin 2) => side x.1 x.2 :=
  (continuous_path _).comp (continuous_eval.comp ((((TotStage.continuous_level
    (Y := cosimplicialLevel (object Z) k) ⟨1, _⟩)).comp continuous_fst).prodMk
      continuous_snd))

/-- The points of a family depend continuously on the family and the point of the triangle. -/
theorem continuous_filling : Continuous fun x : (totSpectrum (object Z) 3).space k ×
    stdSimplex ℝ (Fin 3) => filling x.1 x.2 :=
  (continuous_point _).comp (continuous_eval.comp ((((TotStage.continuous_level
    (Y := cosimplicialLevel (object Z) k) ⟨2, _⟩)).comp continuous_fst).prodMk
      continuous_snd))

/-- The points of the edge, from the vertex `1` to the vertex `0`. -/
def edgePoint (t : I) : stdSimplex ℝ (Fin 2) := slide (face 0 (default : stdSimplex ℝ (Fin 1)), t)

/-- The path of a family at a point of the edge. -/
def sidePath (t : I) : Path (Z.base k) (side f (edgePoint t) 1) :=
  ⟨side f (edgePoint t), side_zero f _, rfl⟩

/-- The points of a family on the segment from a point of the face opposite to the vertex `0` to
that vertex. -/
def fillingPath (t : I) : Path (side f (edgePoint t) 1) (Z.base k) where
  toFun r := filling f (slide (face 0 (edgePoint t), r))
  continuous_toFun := continuous_filling.comp (continuous_const.prodMk
    (slide.continuous.comp (continuous_const.prodMk continuous_id)))
  source' := (congrArg (filling f) (slide_zero _)).trans (filling_face_zero f _)
  target' := filling_eq_base f 0 (slide_one_apply _ 0)

/-- The contraction of the loop of a family. -/
def contraction (Z : SequentialSpectrum.{u}) (k : ℕ) :
    C((totSpectrum (object Z) 3).space k × I, Path (Z.base k) (Z.base k)) :=
  ⟨fun x => (sidePath x.1 x.2).trans (fillingPath x.1 x.2), by
    have h : Continuous fun x : (totSpectrum (object Z) 3).space k × I => edgePoint x.2 :=
      slide.continuous.comp (continuous_const.prodMk continuous_snd)
    refine Path.continuous_uncurry_iff.1 (Path.trans_continuous_family _ ?_ _ ?_)
    · exact continuous_eval.comp ((continuous_side.comp
        ((continuous_fst.comp continuous_fst).prodMk (h.comp continuous_fst))).prodMk
          continuous_snd)
    · exact continuous_filling.comp ((continuous_fst.comp continuous_fst).prodMk
        (slide.continuous.comp (((face 0).continuous.comp (h.comp continuous_fst)).prodMk
          continuous_snd)))⟩

/-- The contraction starts at the loop of the family, followed by the constant loop. -/
theorem contraction_zero : contraction Z k (f, 0) =
    (Hom.app (toLoop Z 3 three_pos) k f : Path (Z.base k) (Z.base k)).trans (.refl _) := by
  refine Path.ext (funext fun s => ?_)
  refine (Path.trans_apply _ _ s).trans (Eq.trans ?_ (Path.trans_apply _ _ s).symm)
  have h : edgePoint 0 = face 0 (default : stdSimplex ℝ (Fin 1)) := slide_zero _
  split_ifs
  · exact (congrArg (fun y => side f y _) h).trans (side_vertex_one f _)
  · refine filling_eq_base f 0 (slide_apply_eq_zero (i := 0) ?_ _)
    refine (face_apply_succAbove 0 0 _).trans ?_
    rw [h]
    exact face_apply_self 0 _

/-- The contraction ends at the constant loop. -/
theorem contraction_one : contraction Z k (f, 1) = .refl _ := by
  refine Path.ext (funext fun s => ?_)
  refine (Path.trans_apply _ _ s).trans ?_
  split_ifs
  · exact side_vertex_zero f (slide_one_apply _ 0) _
  · exact filling_eq_base f 1 (slide_apply_eq_zero (i := 1) ((face_apply_succAbove 0 1 _).trans
      (slide_one_apply _ 0)) _)

/-- The contraction fixes the base point. -/
theorem contraction_base (t : I) :
    contraction Z k ((totSpectrum (object Z) 3).base k, t) = .refl _ := by
  refine Path.ext (funext fun s => ?_)
  refine (Path.trans_apply _ _ s).trans ?_
  split_ifs <;> rfl

/-- The map from the stage of index `2` to the loop spectrum induces zero on homotopy groups. -/
theorem group_map_toLoop (Z : SequentialSpectrum.{u}) (n : ℤ) :
    (group n).map (toLoop Z 3 three_pos) = 0 := by
  have e := (loopMulReflHomotopy Z).map_eq (group n) fun _ _ _ h => isIso_group_map n h
  have h : (group n).map (toLoop Z 3 three_pos ≫ prodLift (𝟙 Z.loop)
      (toPoint Z.loop ≫ fromPoint Z.loop) ≫ loopMul Z) = (group n).map 0 := by
    ext x
    exact DFunLike.congr_fun (homotopyGroupMap_eq_of_levelHomotopy (contraction Z)
      (fun _ f => contraction_zero f) (fun _ f => contraction_one f) (fun _ => contraction_base)
      n) x
  rw [Functor.map_comp, ← e, CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h.trans (group_map_zero n _ _)

end ComplementaryLemmas.PathComplex
