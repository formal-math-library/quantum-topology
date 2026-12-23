import Canon.CobordismSingularities.Structured.Datum
import Canon.Lemmas.CobordismSingularities.Structured.ScaleRadial
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The radial coordinate of the inclusion of shorter data does not matter

A bordism of the shorter datum can be placed off the new hyperplane at any positive radial
coordinate `a`.  This gives a bordism of the datum, and an edge joins the placement at `1`, the
inclusion, to that at `a`: the bordism rescaled in the new coordinate along the edge.

## Main results

* `StructuredSingularityDatum.exists_placement`: the placement at `a` is a bordism.
* `StructuredSingularityDatum.exists_edge_placement`: the edge.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff

noncomputable section

namespace CobordismSingularities

variable {n k l m : ℕ}

/-- Rescaling by `a⁻¹` takes the placement at `a` to that at `1`. -/
theorem scaleGraph_preimage_shift {F B : Type} {E : B → Type} {a : ℝ} (ha : a ≠ 0)
    (S : Set (GraphInf F E n l)) :
    scaleGraph (fun _ => a⁻¹) ⁻¹' (GraphInf.shift 1 '' S) = GraphInf.shift a '' S := by
  ext z
  constructor
  · rintro ⟨w, hw, he⟩
    have h1 : shiftInf 1 w.1.1.1 = mulFirst a⁻¹ z.1.1.1 := congrArg (fun y => y.1.1.1) he
    have h2 : shiftInf 0 w.1.2.1 = mulFirst a⁻¹ z.1.2.1 := congrArg (fun y => y.1.2.1) he
    refine ⟨w, hw, Prod.ext (Prod.ext (Prod.ext ?_ (congrArg (fun y => y.1.1.2) he :))
      (Prod.ext ?_ (congrArg (fun y => y.1.2.2) he :))) (congrArg (fun y => y.2) he :)⟩
    · funext p
      have h := congrFun h1 p
      cases p with
      | zero =>
        simp only [shiftInf, mulFirst, if_true] at h
        show a = z.1.1.1 0
        field_simp at h
        linarith
      | succ p => simpa [shiftInf, mulFirst, GraphInf.shift] using h
    · funext p
      have h := congrFun h2 p
      cases p with
      | zero =>
        simp only [shiftInf, mulFirst, if_true] at h
        show (0 : ℝ) = z.1.2.1 0
        exact ((mul_eq_zero.1 h.symm).resolve_left (inv_ne_zero ha)).symm
      | succ p => simpa [shiftInf, mulFirst, GraphInf.shift] using h
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, hw, Prod.ext (Prod.ext (Prod.ext (funext fun p => ?_) rfl)
      (Prod.ext (funext fun p => ?_) rfl)) rfl⟩ <;>
    cases p <;> simp [GraphInf.shift, scaleGraph, shiftInf, mulFirst, ha]

/-- A wall placed at radial coordinate `a` off a new hyperplane. -/
def WallGraph.shiftBy (a : ℝ) (w : WallGraph n l) : WallGraph n l :=
  ((((shiftInf a w.1.1.1.1, w.1.1.1.2), (shiftInf 0 w.1.1.2.1, w.1.1.2.2)), w.1.2),
    (shiftInf a w.2.1, shiftInf 0 w.2.2))

/-- Rescaling by `a⁻¹` takes the walls placed at `a` to those placed at `1`. -/
theorem scaleWall_preimage_shift {a : ℝ} (ha : a ≠ 0) (S : Set (WallGraph n l)) :
    scaleWall (fun _ => a⁻¹) ⁻¹' (WallGraph.shift '' S) = WallGraph.shiftBy a '' S := by
  ext z
  constructor
  · rintro ⟨w, hw, he⟩
    have hpt : ∀ {v u : ℕ → ℝ}, shiftInf 1 v = mulFirst a⁻¹ u → shiftInf a v = u := by
      intro v u h
      funext p
      have h := congrFun h p
      cases p with
      | zero =>
        simp only [shiftInf, mulFirst, if_true] at h
        show a = u 0
        field_simp at h
        linarith
      | succ p => simpa [shiftInf, mulFirst] using h
    have hvec : ∀ {v u : ℕ → ℝ}, shiftInf 0 v = mulFirst a⁻¹ u → shiftInf 0 v = u := by
      intro v u h
      funext p
      have h := congrFun h p
      cases p with
      | zero =>
        simp only [shiftInf, mulFirst, if_true] at h
        show (0 : ℝ) = u 0
        exact ((mul_eq_zero.1 h.symm).resolve_left (inv_ne_zero ha)).symm
      | succ p => simpa [shiftInf, mulFirst] using h
    refine ⟨w, hw, Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ (congrArg (fun y => y.1.1.1.2) he :))
      (Prod.ext ?_ (congrArg (fun y => y.1.1.2.2) he :))) (congrArg (fun y => y.1.2) he :))
      (Prod.ext ?_ ?_)⟩
    · exact hpt (congrArg (fun y => y.1.1.1.1) he)
    · exact hvec (congrArg (fun y => y.1.1.2.1) he)
    · exact hpt (congrArg (fun y => y.2.1) he)
    · exact hvec (congrArg (fun y => y.2.2) he)
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, hw, Prod.ext (Prod.ext (Prod.ext (Prod.ext (funext fun p => ?_) rfl)
      (Prod.ext (funext fun p => ?_) rfl)) rfl) (Prod.ext (funext fun p => ?_)
          (funext fun p => ?_))⟩ <;>
    cases p <;> simp [WallGraph.shift, WallGraph.shiftBy, scaleWall, scaleSource, shiftInf,
      mulFirst, ha]

/-- Restriction along a map of parameters commutes with rescaling. -/
theorem map_preimage_scaleGraph {F B : Type} {E : B → Type} {l' : ℕ}
    (f : Fin (l' + 1) → Fin (l + 1)) {g : (Fin (l + 1) → ℝ) → ℝ} {c : ℝ}
    (hc : ∀ s : ExtSimplex l', g (ExtSimplex.map f s).1 = c) (S : Set (GraphInf F E n l)) :
    GraphInf.map f ⁻¹' (scaleGraph g ⁻¹' S) = scaleGraph (fun _ => c) ⁻¹'
        (GraphInf.map f ⁻¹' S) := by
  ext z
  simp [scaleGraph, GraphInf.map, TotalInf.map, hc]

/-- Restriction of walls along a map of parameters commutes with rescaling. -/
theorem map_preimage_scaleWall {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    {g : (Fin (l + 1) → ℝ) → ℝ} {c : ℝ}
    (hc : ∀ s : ExtSimplex l', g (ExtSimplex.map f s).1 = c) (S : Set (WallGraph n l)) :
    WallGraph.map f ⁻¹' (scaleWall g ⁻¹' S) =
      scaleWall (fun _ => c) ⁻¹' (WallGraph.map f ⁻¹' S) := by
  ext z
  simp [scaleWall, scaleSource, WallGraph.map, mapSource, TotalInf.map, hc]

namespace StructuredSingularityDatum

/-- The placement of a bordism of the shorter datum at any positive radial coordinate is a
bordism of the datum. -/
theorem exists_placement {K : Fin n → ℕ} (X : StructuredSingularityDatum n (k + 1))
    (p : X.below.toStructuredShape.Tuple m K l) {a : ℝ} (ha : 0 < a) :
    ∃ q : X.toStructuredShape.Tuple m K l, q.intervals = p.intervals ∧
      (∀ β, q.strata (Fin.last (k + 1)) β = ∅) ∧
      (∀ (j : Fin (k + 1)) β, q.strata j.castSucc β = GraphInf.shift a '' p.strata j β) ∧
      (∀ j β, q.walls (Fin.last k) j β = ∅) ∧
      ∀ (i : Fin k) j β, q.walls i.castSucc j β = WallGraph.shiftBy a '' p.walls i j β := by
  have htop : ∀ β, (X.toLonger p).strata (Fin.last (k + 1)) β = ∅ := fun β => by
    show X.toStructuredShape.shiftGraphs p.strata (Fin.last (k + 1)) β = ∅
    simp [StructuredShape.shiftGraphs]
  obtain ⟨q, hI, hS, hW⟩ := (X.toLonger p).exists_scale htop (g := fun _ => a⁻¹)
    contDiff_const (inv_pos.2 ha) fun _ => le_rfl
  refine ⟨q, hI, fun β => ?_, fun j β => ?_, fun j β => ?_, fun i j β => ?_⟩
  · rw [hS, htop, Set.preimage_empty]
  · rw [hS]
    show scaleGraph _ ⁻¹' X.toStructuredShape.shiftGraphs p.strata j.castSucc β = _
    simp only [StructuredShape.shiftGraphs, Fin.lastCases_castSucc]
    exact scaleGraph_preimage_shift ha.ne' _
  · rw [hW]
    show scaleWall _ ⁻¹' StructuredShape.shiftWalls p.walls (Fin.last k) j β = _
    simp [StructuredShape.shiftWalls]
  · rw [hW]
    show scaleWall _ ⁻¹' StructuredShape.shiftWalls p.walls i.castSucc j β = _
    simp only [StructuredShape.shiftWalls, Fin.lastCases_castSucc]
    exact scaleWall_preimage_shift ha.ne' _

/-- **Two positive radial coordinates give joined bordisms.**  An edge joins the inclusion of a
bordism of the shorter datum to its placement at any radial coordinate `a > 0`. -/
theorem exists_edge_placement (X : StructuredSingularityDatum n (k + 1)) {M : SegalGamma}
    {K : (Fin n → SimplexCategory)ᵒᵖ} {a : ℝ} (ha : 0 < a)
    (p : ((X.below.bord.obj M).obj K) _⦋0⦌) :
    ∃ q : ((X.bord.obj M).obj K) _⦋0⦌,
      (q.1.1 = p.1.1 ∧ (∀ β, q.1.2.1 (Fin.last (k + 1)) β = ∅) ∧
        (∀ (j : Fin (k + 1)) β, q.1.2.1 j.castSucc β = GraphInf.shift a '' p.1.2.1 j β) ∧
        (∀ j β, q.1.2.2 (Fin.last k) j β = ∅) ∧
        ∀ (i : Fin k) j β, q.1.2.2 i.castSucc j β = WallGraph.shiftBy a '' p.1.2.2 i j β) ∧
      Nonempty (SSet.Edge (((X.inclusion.app M).app K).app (op ⦋0⦌) p) q) := by
  obtain ⟨q, hqI, hqtop, hqS, hqwtop, hqW⟩ := X.exists_placement p ha
  refine ⟨q, ⟨hqI, hqtop, hqS, hqwtop, hqW⟩, ?_⟩
  let c : Fin 2 → Fin 1 := fun _ => 0
  let P := StructuredShape.Tuple.spatial c (X.toLonger p)
  have htop : ∀ β, P.strata (Fin.last (k + 1)) β = ∅ := fun β => by
    show GraphInf.map c ⁻¹' X.toStructuredShape.shiftGraphs _ (Fin.last (k + 1)) β = ∅
    simp [StructuredShape.shiftGraphs]
  let h : (Fin 2 → ℝ) → ℝ := fun s => 1 + (a⁻¹ - 1) * Real.smoothTransition (s 1)
  have hh : ContDiff ℝ ∞ h := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)))
  have hlow : ∀ s, min 1 a⁻¹ ≤ h s := fun s => by
    have h0 := Real.smoothTransition.nonneg (s 1)
    have h1 := Real.smoothTransition.le_one (s 1)
    rcases le_total (1 : ℝ) a⁻¹ with hle | hle
    · rw [min_eq_left hle]
      simp only [h]
      nlinarith
    · rw [min_eq_right hle]
      simp only [h]
      nlinarith
  obtain ⟨e, heI, heS, heW⟩ := P.exists_scale htop hh (lt_min one_pos (inv_pos.2 ha)) hlow
  have hv : ∀ (i : Fin 2) (s : ExtSimplex 0),
      h (ExtSimplex.map (SimplexCategory.δ i).toOrderHom s).1 = if i = 1 then 1 else a⁻¹ := by
    intro i s
    rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
    fin_cases i <;> simp [h, ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex,
      SimplexCategory.δ, Fin.succAbove, Finset.sum_filter]
  have hback : ∀ i : Fin 2,
      StructuredShape.Tuple.spatial (SimplexCategory.δ i).toOrderHom P = X.toLonger p := fun i => by
    rw [← StructuredShape.Tuple.spatial_comp]
    refine Eq.trans ?_ (StructuredShape.Tuple.spatial_id _)
    congr 1
    exact funext fun x => Fin.ext (by omega)
  have hI : ∀ i : Fin 2, (fun d => (e.intervals d).spatial (SimplexCategory.δ i).toOrderHom) =
      p.intervals := fun i => by
    rw [heI]
    exact congrArg (fun r => r.intervals) (hback i)
  have hkey : ∀ i : Fin 2,
      (∀ j β, GraphInf.map (SimplexCategory.δ i).toOrderHom ⁻¹' e.strata j β =
        scaleGraph (fun _ => if i = 1 then 1 else a⁻¹) ⁻¹' (X.toLonger p).strata j β) ∧
      ∀ w j β, WallGraph.map (SimplexCategory.δ i).toOrderHom ⁻¹' e.walls w j β =
        scaleWall (fun _ => if i = 1 then 1 else a⁻¹) ⁻¹' (X.toLonger p).walls w j β := fun i =>
    ⟨fun j β => by
      rw [heS, map_preimage_scaleGraph _ (hv i)]
      exact congrArg (fun r => scaleGraph (fun _ => if i = 1 then 1 else a⁻¹) ⁻¹' r)
        (congrArg (fun r => r.strata j β) (hback i)),
    fun w j β => by
      rw [heW, map_preimage_scaleWall _ (hv i)]
      exact congrArg (fun r => scaleWall (fun _ => if i = 1 then 1 else a⁻¹) ⁻¹' r)
        (congrArg (fun r => r.walls w j β) (hback i))⟩
  refine ⟨SSet.Edge.mk (X := (X.bord.obj M).obj K) e ?_ ?_⟩
  · refine StructuredShape.Tuple.ext (hI 1) (fun j β => ?_) fun w j β => ?_
    · refine ((hkey 1).1 j β).trans ?_
      ext z
      simp [scaleGraph, mulFirst_one]
      rfl
    · refine ((hkey 1).2 w j β).trans ?_
      ext z
      simp [scaleWall, scaleSource, mulFirst_one]
      rfl
  · refine StructuredShape.Tuple.ext ((hI 0).trans hqI.symm) (fun j β => ?_) fun w j β => ?_
    · refine ((hkey 0).1 j β).trans ?_
      rw [if_neg (by decide)]
      show scaleGraph _ ⁻¹' X.toStructuredShape.shiftGraphs p.1.2.1 j β = q.1.2.1 j β
      induction j using Fin.lastCases with
      | last =>
        rw [show q.1.2.1 (Fin.last (k + 1)) β = ∅ from hqtop β]
        simp [StructuredShape.shiftGraphs]
      | cast j =>
        rw [show q.1.2.1 j.castSucc β = GraphInf.shift a '' p.1.2.1 j β from hqS j β]
        simp only [StructuredShape.shiftGraphs, Fin.lastCases_castSucc]
        exact scaleGraph_preimage_shift ha.ne' _
    · refine ((hkey 0).2 w j β).trans ?_
      rw [if_neg (by decide)]
      show scaleWall _ ⁻¹' StructuredShape.shiftWalls p.1.2.2 w j β = q.1.2.2 w j β
      induction w using Fin.lastCases with
      | last =>
        rw [show q.1.2.2 (Fin.last k) j β = ∅ from hqwtop j β]
        simp [StructuredShape.shiftWalls]
      | cast w =>
        rw [show q.1.2.2 w.castSucc j β = WallGraph.shiftBy a '' p.1.2.2 w j β from hqW w j β]
        simp only [StructuredShape.shiftWalls, Fin.lastCases_castSucc]
        exact scaleWall_preimage_shift ha.ne' _

end StructuredSingularityDatum

end CobordismSingularities
