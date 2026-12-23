import Canon.DefectTQFT.TrivialRT.Data
import Canon.DefectTQFT.TrivialRT.EulerData
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.Bord.MapLabel

/-!
# Defect data whose points are labelled by multimodule maps

The trivial Reshetikhin–Turaev theory is constructed by state sums on these data.

## Main definitions

* `trivialRTData k`: these defect data.
-/

universe u

noncomputable section

namespace DefectTQFT

variable (k : Type u) [Field k]

open StratifiedComplex

/-- Relabelling the spheres around the higher labels gives those around their images. -/
theorem mapLabel_higherLabel_adjacency (i : Fin 3)
    (y : trivialRTLabels k PEmpty.{u + 2} i.castSucc) (ε : ℤˣ)
    (S : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) (i + 1))
    (h : Class.mk S = higherAdjacency k i y ε) :
    Class.mk (S.mapLabel higherLabel) = trivialRTLabelAdjacency k i (higherLabel _ y) ε := by
  have key : ∀ R : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) (i + 1),
      higherAdjacency k i y ε = Class.mk R →
      Class.mk (S.mapLabel higherLabel) = Class.mk (R.mapLabel higherLabel) := fun R hR =>
    class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 (h.trans hR)).mapLabel _)
  have hline : ∀ x : LineMultimodule k,
      (LineMultimodule.lineSphere (P := PEmpty.{u + 2}) x).mapLabel higherLabel =
        LineMultimodule.lineSphere (P := PointLabel k) x := fun x => by
    have hv : ∀ v, (fun z : Σ i, trivialRTLabels k PEmpty.{u + 2} i =>
        (⟨z.1, higherLabel z.1 z.2⟩ : Σ i, trivialRTLabels k (PointLabel k) i))
          (circleVertexLabel (L := trivialRTLabels k PEmpty.{u + 2})
            (fun i => ((x.sheet i).surface, (x.sheet i).sign))
            (fun i => ULift.up (if h : i < x.size then (x.sheet ⟨i, h⟩).after else x.bulk)) v) =
        circleVertexLabel (L := trivialRTLabels k (PointLabel k))
            (fun i => ((x.sheet i).surface, (x.sheet i).sign))
            (fun i => ULift.up (if h : i < x.size then (x.sheet ⟨i, h⟩).after else x.bulk)) v :=
      fun v => by
        unfold circleVertexLabel
        by_cases h : v / 3 < x.size ∧ v % 3 = 0
        · rw [dif_pos h, dif_pos h]; rfl
        · rw [dif_neg h, dif_neg h]; rfl
    have hl : ∀ s,
        ((LineMultimodule.lineSphere (P := PEmpty.{u + 2}) x).mapLabel higherLabel).label s =
        (LineMultimodule.lineSphere (P := PointLabel k) x).label s := fun s => by
      simp only [StratifiedComplex.mapLabel, LineMultimodule.lineSphere, circleSphere, circleLabel]
      split_ifs <;> first | rfl | exact congrArg some (hv _)
    refine StratifiedComplex.ext (funext hl) (funext fun s => ?_)
    simp only [StratifiedComplex.mapLabel, LineMultimodule.lineSphere, circleSphere, topOrient]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨z, hz, hc⟩
      exact ⟨⟨z.1, higherLabel z.1 z.2⟩,
        (hl s).symm.trans (Option.map_eq_some_iff.2 ⟨z, hz, rfl⟩), hc⟩
    · rintro ⟨z, hz, hc⟩
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 ((hl s).trans hz)
      exact ⟨w, hw, hc⟩
  have hsurf : ∀ x : SurfaceLabel k,
      (surfaceSphere (P := PEmpty.{u + 2}) x).mapLabel higherLabel =
        surfaceSphere (P := PointLabel k) x := fun x => by
    refine StratifiedComplex.ext (funext fun s => ?_) rfl
    simp only [StratifiedComplex.mapLabel, surfaceSphere, twoPointSphere]
    split_ifs <;> rfl
  match i, y, S, h, key with
  | 0, y, _, _, _ => exact y.elim
  | 1, y, S, h, key =>
    by_cases hε : ε = 1
    · rw [key _ (if_pos hε), mapLabel_reverse]
      exact (congrArg (fun R => Class.mk R.reverse) (hline y)).trans (if_pos hε).symm
    · rw [key _ (if_neg hε)]
      exact (congrArg Class.mk (hline y)).trans (if_neg hε).symm
  | 2, y, S, h, key =>
    by_cases hε : ε = 1
    · rw [key _ (if_pos hε)]
      exact (congrArg Class.mk (hsurf y)).trans (if_pos hε).symm
    · rw [key _ (if_neg hε), mapLabel_reverse]
      exact (congrArg (fun R => Class.mk R.reverse) (hsurf y)).trans (if_neg hε).symm

/-- The defect data of the theory by state sums: regions are labelled by their weights, surfaces by
Δ-separable symmetric Frobenius algebras with an invertible central element, lines by cyclic
multimodules and points by multimodule maps.  `DefectTQFT.trivialRTData` labels the same strata of
positive dimension, and points by states. -/
def _root_.trivialRTData : DefectData.{u + 1} 3 where
  Label := trivialRTLabel k
  adjacency := trivialRTLabelAdjacency k
  adjacency_neg i x := by
    match i, x with
    | 0, x =>
      simp [trivialRTAdjacency, StratifiedComplex.Class.reverse, StratifiedComplex.Class.mk]
      rfl
    | 1, x => exact congrArg Class.mk (reverse_reverse_eq _).symm
    | 2, x =>
      simp [trivialRTAdjacency, StratifiedComplex.Class.reverse, StratifiedComplex.Class.mk]
      rfl
  exists_isDefectSphere i x ε := by
    match i, x with
    | 0, x =>
      have h := x.isDefectSphere.mapLabel higherLabel (mapLabel_higherLabel_adjacency k)
      by_cases hε : ε = 1
      · exact ⟨_, (if_pos hε).symm, h⟩
      · exact ⟨_, (if_neg hε).symm, h.reverse⟩
    | 1, x =>
      by_cases hε : ε = 1
      · exact ⟨_, (if_pos hε).symm, (isDefectSphere_lineSphere k _ x).reverse⟩
      · exact ⟨_, (if_neg hε).symm, isDefectSphere_lineSphere k _ x⟩
    | 2, x =>
      by_cases hε : ε = 1
      · exact ⟨_, (if_pos hε).symm, isDefectSphere_surfaceSphere k _ x⟩
      · exact ⟨_, (if_neg hε).symm, (isDefectSphere_surfaceSphere k _ x).reverse⟩

end DefectTQFT
