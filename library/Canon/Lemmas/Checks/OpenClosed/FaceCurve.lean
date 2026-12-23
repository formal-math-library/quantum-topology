/-
The faces of a surface with corners are one-manifolds.
-/
import Canon.Bordism.OpenClosed.Curve
import Canon.Lemmas.Checks.OpenClosed.CollarFaces
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.RegularCut
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation

/-!
# The faces of a surface with corners are curves

Near each of its points a listed face of an ⟨n⟩-manifold of dimension two is one axis of a corner
box, so it is a one-manifold with boundary; its boundary points are its corners.

## Main results

* `Checks.exists_pieceChart_of_janich`: the charts of a face.
* `Checks.exists_faceCollar`: the face of a compact oriented surface as a curve with a collar.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold ChartedSpace

noncomputable section

namespace Checks

section Axis

variable (q : Fin 2)

/-- The inclusion of the line as the axis `q` of the plane. -/
def axis : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight (EuclideanSpace.single q (1 : ℝ))

/-- The coordinate `q` of the plane. -/
def axisCoord : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.proj q).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

theorem axisCoord_axis (z : EuclideanSpace ℝ (Fin 1)) : axisCoord q (axis q z) = z := by
  ext i
  simp [axis, axisCoord, Subsingleton.elim i 0]

theorem axis_axisCoord {p : Fin 2} (hp : p ≠ q) {y : EuclideanSpace ℝ (Fin 2)} (hy : y p = 0) :
    axis q (axisCoord q y) = y := by
  ext i
  rcases eq_or_ne i q with rfl | hi
  · simp [axis, axisCoord]
  · obtain rfl : i = p := by omega
    simp [axis, axisCoord, hi, hy]

end Axis

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant 2) X]
  [IsManifold (𝓠 2) ∞ X] {n : ℕ} (𝓙 : JanichStructure (m := 2) X n) (i : Fin n)

/-- **The charts of a face.**  A point of a face has a chart of the face, which puts it on the edge
exactly if it is in another face. -/
theorem exists_pieceChart_of_janich {x : X} (hx : x ∈ 𝓙.face i) :
    ∃ c : PieceChart (𝓡∂ 1) (𝓠 2) (𝓙.face i), x ∈ c.source ∧
      (c.coord x ∈ interior (range (𝓡∂ 1)) ↔ x ∉ ⋃ k ∈ {k | k ≠ i}, 𝓙.face k) := by
  obtain ⟨ε, hB⟩ := exists_isCornerBox (m := 2) x
  obtain ⟨p, hp⟩ := exists_wall_of_janich 𝓙 i hB hx
  obtain ⟨q, hq⟩ := exists_ne p
  set e := chartAt (EuclideanQuadrant 2) x with he
  have hself := mem_cornerBox_self hB.mem_source hB.pos
  have hval : ∀ y, extChartAt (𝓠 2) x y = (e y).1 := fun _ => rfl
  -- the points of the axis near the image of `x`
  have hax : ∀ z ∈ {z | dist (axis q z) (e x).1 < ε} ∩ range (𝓡∂ 1),
      axis q z ∈ (extChartAt (𝓠 2) x).target ∧
        (extChartAt (𝓠 2) x).symm (axis q z) ∈ 𝓙.face i ∩ cornerBox e x ε := by
    rintro z ⟨hz, hzr⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at hzr
    have hr : axis q z ∈ range (𝓠 2) := mem_range_quadrant.2 fun j => by
      have h0 : 0 ≤ z 0 := hzr
      rcases eq_or_ne j q with rfl | hj
      · simpa [axis] using h0
      · simp [axis, hj]
    obtain ⟨b, hb⟩ := hr
    have hbt : b ∈ e.target := hB.mem_target b (by
      rw [show b.1 = axis q z from hb]
      exact hz)
    have h1 : (extChartAt (𝓠 2) x).symm (axis q z) = e.symm b := by
      rw [← hb, extChartAt_coe_symm, comp_apply, ModelWithCorners.left_inv]
    have h2 : (e (e.symm b)).1 = axis q z := by
      rw [e.right_inv hbt]
      exact hb
    have h3 : e.symm b ∈ cornerBox e x ε := ⟨e.map_target hbt, by rwa [h2]⟩
    refine ⟨?_, ?_⟩
    · rw [extChartAt_target]
      exact ⟨by rw [← hb, mem_preimage, ModelWithCorners.left_inv]; exact hbt, b, hb⟩
    · rw [h1]
      refine ⟨(hp _ h3).1.2 ?_, h3⟩
      rw [h2]
      simp [axis, hq.symm]
  refine ⟨{
    source := cornerBox e x ε
    domain := {z | dist (axis q z) (e x).1 < ε}
    coord := axisCoord q ∘ extChartAt (𝓠 2) x
    param := (extChartAt (𝓠 2) x).symm ∘ axis q
    isOpen_source := isOpen_cornerBox
    isOpen_domain := isOpen_lt ((axis q).continuous.dist continuous_const) continuous_const
    contMDiffOn_coord := (axisCoord q).contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt.mono fun y hy => hy.1)
    contMDiffOn_param := (contMDiffOn_extChartAt_symm x).comp
      (axis q).contDiff.contMDiff.contMDiffOn fun z hz => (hax z hz).1
    coord_mem := ?_
    param_mem := fun z hz => (hax z hz).2
    param_coord := ?_
    coord_param := ?_ }, hself, ?_⟩
  · rintro y ⟨hy, hyB⟩
    refine ⟨?_, ?_⟩
    · show dist (axis q (axisCoord q (e y).1)) _ < _
      rw [axis_axisCoord q hq.symm ((hp y hyB).1.1 hy)]
      exact hyB.2
    · rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ axisCoord q (e y).1 0
      simpa [axisCoord] using (e y).2 q
  · rintro y ⟨hy, hyB⟩
    show (extChartAt (𝓠 2) x).symm (axis q (axisCoord q (e y).1)) = y
    rw [axis_axisCoord q hq.symm ((hp y hyB).1.1 hy)]
    exact (extChartAt (𝓠 2) x).left_inv (by rw [extChartAt_source]; exact hyB.1)
  · intro z hz
    show axisCoord q (extChartAt (𝓠 2) x ((extChartAt (𝓠 2) x).symm (axis q z))) = z
    rw [(extChartAt (𝓠 2) x).right_inv (hax z hz).1, axisCoord_axis]
  · rw [interior_range_modelWithCornersEuclideanHalfSpace, (hp x hself).2]
    show 0 < axisCoord q (e x).1 0 ↔ _
    have h0 : axisCoord q (e x).1 0 = (e x).1 q := by simp [axisCoord]
    rw [h0, ((e x).2 q).lt_iff_ne']
    refine ⟨fun h => ?_, fun h h' => h ⟨q, hq, h'⟩⟩
    rintro ⟨r, hr, h'⟩
    obtain rfl : r = q := by omega
    exact h h'

/-- **A face of a compact oriented surface with corners is a compact oriented curve with a
collar.** -/
theorem exists_faceCollar {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanQuadrant 2) X] [IsManifold (𝓠 2) ∞ X] {n : ℕ}
    (𝓙 : JanichStructure (m := 2) X n) (i : Fin n) (o : Manifold.Orientation (𝓠 2) X) :
    ∃ (P : CompactOrientedCurve) (c : EuclideanHalfSpace 1 × P.carrier → X),
      IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ c ∧ Injective c ∧
        (BordismB.halfLine.prod P.orientation).Preserves o c ∧
        range (fun z => c (halfLineMk 0, z)) = 𝓙.face i := by
  have h : ∀ x : 𝓙.face i, ∃ c : PieceChart (𝓡∂ 1) (𝓠 2) (𝓙.face i), (x : X) ∈ c.source := fun x =>
    (exists_pieceChart_of_janich 𝓙 i x.2).imp fun _ h => h.1
  let _ := PieceChart.chartedSpace h
  have : IsManifold (𝓡∂ 1) ∞ (𝓙.face i) := PieceChart.isManifold h
  have : CompactSpace (𝓙.face i) := isCompact_iff_compactSpace.1 (𝓙.isFace i).isClosed.isCompact
  obtain ⟨c, hc, hi, h0⟩ := exists_collar_of_janich 𝓙 i
    (by rw [finrank_euclideanSpace_fin]) (PieceChart.contMDiff_val h)
    Subtype.val_injective (PieceChart.injective_mfderiv_val h) Subtype.range_coe fun z hz => by
      obtain ⟨p, hp, hp'⟩ := exists_pieceChart_of_janich 𝓙 i z.2
      by_contra hcon
      exact ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint z).1
        ((PieceChart.isInteriorPoint_iff h p z hp).2 (hp'.2 hcon)) hz
  have hb : ∀ p, Bijective (mfderiv quarterPlane (𝓠 2) c p) := fun p =>
    (hc p).bijective_mfderiv (by simp)
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_eq_prod_right BordismB.halfLine (halfLineMk 0)
    (o.comap c (hc.contMDiff.of_le (by simp)) hb)
  have : SecondCountableTopology (EuclideanHalfSpace 1) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 1) (𝓙.face i)
  refine ⟨{ carrier := 𝓙.face i, orientation := R }, c, hc, hi, fun p => ?_, ?_⟩
  · have h1 : (BordismB.halfLine.prod R).PreservesAt o c (halfLineMk 0, p.2) := by
      obtain ⟨A, hA, hAo⟩ := Manifold.Orientation.preserves_comap o c
        (hc.contMDiff.of_le (by simp)) hb (halfLineMk 0, p.2)
      exact ⟨A, hA, by rw [← hR]; exact hAo⟩
    exact h1.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (isPreconnected_univ.prod isPreconnected_singleton) (fun q _ => hc q)
      (mk_mem_prod (mem_univ _) rfl) (mk_mem_prod (mem_univ p.1) rfl)
  · simp_rw [h0]
    exact Subtype.range_coe

end Checks
