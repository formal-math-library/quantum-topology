/-
The coordinates of a tetrahedron of a `C¹` triangulated three-manifold with boundary.
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.Lemmas.EulerStructure.Vect.Carrier
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.LocalModel
import Canon.Lemmas.Triangulation.FundamentalOrientation
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TriangulatedBoundary

/-!
# The coordinates of a tetrahedron

A tetrahedron of a `C¹` triangulation is parametrised by its coordinates at the vertices
`1, 2, 3`.  The inverse of this parametrisation has the inverse differential within the closed
tetrahedron, and on the open tetrahedron, which is open in the manifold, it is a `C¹` chart.

## Main definitions

* `FieldTheoryResults.Orbifold.Dual.cellPoint`, `FieldTheoryResults.Orbifold.Dual.cellCoord`: the parametrisation and
  its inverse.
* `FieldTheoryResults.Orbifold.Dual.cellFrame`: the differential of the parametrisation.

## Main results

* `FieldTheoryResults.Orbifold.Dual.hasMFDerivWithinAt_cellCoord`: the differential of the coordinates.
* `FieldTheoryResults.Orbifold.Dual.contMDiffAt_cellCoord`: they are `C¹` on the open tetrahedron.
-/

open Set Filter Function AbstractSimplicialComplex
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

variable {M : Type} [TopologicalSpace M] {T : TriangulationB M}

/-- The closed tetrahedron in coordinates. -/
def closedCell : Set (ℝ × ℝ × ℝ) :=
  {z | ∀ j, 0 ≤ bary z j}

/-- The open tetrahedron in coordinates. -/
def openCell : Set (ℝ × ℝ × ℝ) :=
  {z | ∀ j, 0 < bary z j}

/-- The open tetrahedron in coordinates is open. -/
theorem isOpen_openCell : IsOpen openCell := by
  rw [openCell, ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const ((continuous_apply j).comp continuous_bary)

/-- The open tetrahedron lies in the closed one. -/
theorem openCell_subset : openCell ⊆ closedCell := fun _ h j => (h j).le

/-- The closed tetrahedron in coordinates is convex. -/
theorem convex_closedCell : Convex ℝ closedCell := by
  intro z hz z' hz' a b ha hb hab j
  rw [bary_combination z z' hab]
  exact add_nonneg (mul_nonneg ha (hz j)) (mul_nonneg hb (hz' j))

/-- Differentials within the closed tetrahedron are unique. -/
theorem uniqueDiffOn_closedCell : UniqueDiffOn ℝ closedCell :=
  uniqueDiffOn_convex convex_closedCell ⟨centre, interior_maximal openCell_subset isOpen_openCell
    fun j => by fin_cases j <;> norm_num [bary_apply, centre]⟩

/-- The coordinates of a point of the closed tetrahedron form a point of the simplex. -/
theorem bary_mem_stdSimplex {z : ℝ × ℝ × ℝ} (hz : z ∈ closedCell) :
    bary z ∈ stdSimplex ℝ (Fin 4) :=
  ⟨hz, sum_bary z⟩

variable (T) in
/-- The coordinates of a point at the last three vertices of a tetrahedron. -/
def cellCoord (s : T.Simplex 3) (x : M) : ℝ × ℝ × ℝ :=
  lastThree fun j => DefectTQFT.coordinates T x (s.vertex j)

variable (T) in
open Classical in
/-- The point of a tetrahedron with given coordinates at its last three vertices. -/
def cellPoint (s : T.Simplex 3) (z : ℝ × ℝ × ℝ) : M :=
  s.toSingular (if h : z ∈ closedCell then ⟨bary z, bary_mem_stdSimplex h⟩
    else stdSimplex.barycenter)

/-- The open tetrahedron. -/
def cellInterior (s : T.Simplex 3) : Set M :=
  {x | ∀ j, 0 < DefectTQFT.coordinates T x (s.vertex j)}

/-- The open tetrahedron is open. -/
theorem isOpen_cellInterior (s : T.Simplex 3) : IsOpen (cellInterior s) := by
  rw [cellInterior, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
    ((continuous_apply _).comp (EulerVect.continuous_coords (T := T)))

/-- The four coordinates of a point of a tetrahedron add up to one. -/
theorem sum_coordinates_eq_one {s : T.Simplex 3} {x : M} (hx : x ∈ T.simplex s.1) :
    ∑ j, DefectTQFT.coordinates T x (s.vertex j) = 1 := by
  have h := EulerVect.carrier_subset_iff.1 (EulerVect.mem_simplex_iff_carrier_subset.1 hx)
  rw [← h.1.2]
  show ∑ j, EulerVect.coords T x (s.1.orderEmbOfFin s.2.2 j) = _
  rw [← Finset.sum_image (f := EulerVect.coords T x)
    (fun _ _ _ _ e => (s.1.orderEmbOfFin s.2.2).injective e), Finset.image_orderEmbOfFin_univ]
  exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => h.2 v hv

/-- The coordinates recover all four. -/
theorem bary_cellCoord {s : T.Simplex 3} {x : M} (hx : x ∈ T.simplex s.1) :
    bary (cellCoord T s x) = fun j => DefectTQFT.coordinates T x (s.vertex j) :=
  bary_lastThree (sum_coordinates_eq_one hx)

/-- The coordinates of a point of a tetrahedron are in the closed tetrahedron. -/
theorem cellCoord_mem {s : T.Simplex 3} {x : M} (hx : x ∈ T.simplex s.1) :
    cellCoord T s x ∈ closedCell := fun j => by
  rw [bary_cellCoord hx]
  exact (EulerVect.coords_mem_stdSimplex (T := T) x).1 _

/-- The parametrised point is in the tetrahedron. -/
theorem cellPoint_mem (s : T.Simplex 3) (z : ℝ × ℝ × ℝ) : cellPoint T s z ∈ T.simplex s.1 :=
  ⟨_, map_mem_closedFace s.vertex (fun j => Finset.orderEmbOfFin_mem _ _ j) _, rfl⟩

/-- The coordinates of a parametrised point. -/
theorem coordinates_cellPoint (s : T.Simplex 3) {z : ℝ × ℝ × ℝ} (hz : z ∈ closedCell)
    (j : Fin 4) : DefectTQFT.coordinates T (cellPoint T s z) (s.vertex j) = bary z j := by
  classical
  rw [cellPoint, dif_pos hz]
  show EulerVect.coords T (T.toHomeomorph _) _ = _
  rw [EulerVect.coords_toHomeomorph]
  show (stdSimplex.map s.vertex _ : Fin T.numVertices → ℝ) (s.vertex j) = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp [Finset.filter_eq']
  rfl

/-- The coordinates invert the parametrisation. -/
theorem cellCoord_cellPoint (s : T.Simplex 3) {z : ℝ × ℝ × ℝ} (hz : z ∈ closedCell) :
    cellCoord T s (cellPoint T s z) = z := by
  rw [cellCoord, funext (coordinates_cellPoint s hz), lastThree_bary]

/-- The parametrisation inverts the coordinates. -/
theorem cellPoint_cellCoord {s : T.Simplex 3} {x : M} (hx : x ∈ T.simplex s.1) :
    cellPoint T s (cellCoord T s x) = x := by
  refine EulerVect.coords_injective (T := T) (funext fun v => ?_)
  by_cases hv : v ∈ s.1
  · obtain ⟨j, rfl⟩ : v ∈ Set.range s.vertex := by
      show v ∈ Set.range (s.1.orderEmbOfFin s.2.2)
      rw [Finset.range_orderEmbOfFin]
      exact hv
    exact (coordinates_cellPoint s (cellCoord_mem hx) j).trans (congrFun (bary_cellCoord hx) j)
  · rw [(EulerVect.carrier_subset_iff.1 (EulerVect.mem_simplex_iff_carrier_subset.1 hx)).2 v hv,
      (EulerVect.carrier_subset_iff.1 (EulerVect.mem_simplex_iff_carrier_subset.1
        (cellPoint_mem s _))).2 v hv]

/-- The coordinates are continuous. -/
theorem continuous_cellCoord (s : T.Simplex 3) : Continuous (cellCoord T s) :=
  lastThree.continuous.comp (continuous_pi fun j =>
    (continuous_apply (s.vertex j)).comp (EulerVect.continuous_coords (T := T)))

/-- A point with positive coordinates is in the open tetrahedron. -/
theorem cellPoint_mem_cellInterior (s : T.Simplex 3) {z : ℝ × ℝ × ℝ} (hz : z ∈ openCell) :
    cellPoint T s z ∈ cellInterior s := fun j => by
  rw [coordinates_cellPoint s (openCell_subset hz) j]
  exact hz j

/-- The embedding of the coordinates of a tetrahedron in those of the triangulation. -/
def cellLin (s : T.Simplex 3) : (Fin 4 → ℝ) →L[ℝ] Fin T.numVertices → ℝ :=
  LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ s.vertex)

variable [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]

/-- The parametrisation is of class `C¹`, with injective differential. -/
theorem contMDiffOn_cellPoint (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (cellPoint T s) closedCell ∧
      ∀ z ∈ closedCell, Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (cellPoint T s) closedCell z) := by
  obtain ⟨g, hg, hgC, hinj⟩ := hT.2 s.1 s.2.1
  let f : ℝ × ℝ × ℝ → Fin T.numVertices → ℝ := fun z => cellLin s (bary z)
  have hmap : MapsTo f closedCell (closedFace s.1) := fun z hz => by
    have h := map_mem_closedFace s.vertex (fun j => Finset.orderEmbOfFin_mem s.1 s.2.2 j)
      ⟨bary z, bary_mem_stdSimplex hz⟩
    rwa [stdSimplex.map_coe] at h
  have hf : ∀ z, HasFDerivAt f ((cellLin s).comp rate) z := fun z =>
    (cellLin s).hasFDerivAt.comp z (hasFDerivAt_bary z)
  have hval : ∀ z ∈ closedCell, cellPoint T s z = g (f z) := fun z hz => by
    rw [cellPoint, dif_pos hz]
    refine (hg ⟨_, T.complex.map_mem_realization s.vertex s.2.1
      (Finset.orderEmbOfFin_mem _ _) ⟨bary z, bary_mem_stdSimplex hz⟩⟩
        (map_mem_closedFace s.vertex (fun j => Finset.orderEmbOfFin_mem s.1 s.2.2 j) _)).symm.trans
      ?_
    refine congrArg g ?_
    show (stdSimplex.map s.vertex _ : Fin T.numVertices → ℝ) = _
    rw [stdSimplex.map_coe]
    rfl
  have hfC : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Fin T.numVertices → ℝ) 1 f :=
    ((cellLin s).contDiff.comp (contDiff_const.add rate.contDiff)).contMDiff
  refine ⟨(hgC.comp hfC.contMDiffOn hmap).congr hval, fun z hz => ?_⟩
  have hgd := ((hgC (f z) (hmap hz)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hd := (hgd.comp z (hf z).hasMFDerivAt.hasMFDerivWithinAt hmap).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall hval) (hval z hz)
  rw [hd.mfderivWithin (uniqueDiffOn_closedCell z hz).uniqueMDiffWithinAt]
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have h0 := hinj (f z) (hmap hz) _ hgd (cellLin s (rate a)) (fun v hv => ?_) ?_ ha
  · refine lastThree_rate a ▸ (congrArg lastThree (funext fun j => ?_)).trans (map_zero _)
    have h := congrFun h0 (s.vertex j)
    rwa [cellLin, LinearMap.coe_toContinuousLinearMap', FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single j (fun i hi hne => absurd
        (s.vertex.injective (Finset.mem_filter.1 hi).2) hne) (by simp)] at h
  · rw [cellLin, LinearMap.coe_toContinuousLinearMap', FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun i hi => absurd ?_ hv
    exact (Finset.mem_filter.1 hi).2 ▸ Finset.orderEmbOfFin_mem s.1 s.2.2 i
  · show ∑ v, FunOnFinite.linearMap ℝ ℝ s.vertex (rate a) v = 0
    simp only [FunOnFinite.linearMap_apply_apply]
    rw [Finset.sum_fiberwise_of_maps_to fun i _ => Finset.mem_univ _]
    exact sum_rate a

variable (T) in
/-- The differential of the parametrisation of a tetrahedron. -/
def cellFrame (s : T.Simplex 3) (z : ℝ × ℝ × ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (cellPoint T s) closedCell z

/-- The parametrisation has the frame as its differential. -/
theorem hasMFDerivWithinAt_cellPoint (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3)
    {z : ℝ × ℝ × ℝ} (hz : z ∈ closedCell) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (cellPoint T s) closedCell z
      (cellFrame T s z) :=
  (((contMDiffOn_cellPoint hT s).1 z hz).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt

/-- The frame of a tetrahedron is bijective. -/
theorem bijective_cellFrame (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3)
    {z : ℝ × ℝ × ℝ} (hz : z ∈ closedCell) : Bijective (cellFrame T s z) :=
  have h : Injective (cellFrame T s z) := (contMDiffOn_cellPoint hT s).2 z hz
  ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (cellFrame T s z).toLinearMap) (by simp)).1 h⟩

/-- The frame as an equivalence. -/
def cellFrameEquiv (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3)
    {z : ℝ × ℝ × ℝ} (hz : z ∈ closedCell) : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
  .ofBijective (cellFrame T s z) (LinearMap.ker_eq_bot.2 (bijective_cellFrame hT s hz).1)
    (LinearMap.range_eq_top.2 (bijective_cellFrame hT s hz).2)

/-- **The differential of the coordinates** within the closed tetrahedron inverts the frame. -/
theorem hasMFDerivWithinAt_cellCoord (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {s : T.Simplex 3} {x : M}
    (hx : x ∈ T.simplex s.1) :
    HasMFDerivWithinAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (cellCoord T s) (T.simplex s.1) x
      ((cellFrameEquiv hT s (cellCoord_mem hx)).symm :
        EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ × ℝ × ℝ) := by
  refine ⟨(continuous_cellCoord s).continuousWithinAt, ?_⟩
  set e := extChartAt (𝓡∂ (2 + 1)) x
  have hP := (hasMFDerivWithinAt_cellPoint hT s (cellCoord_mem hx)).2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, id_eq, preimage_id_eq, modelWithCornersSelf_coe, range_id,
    inter_univ, cellPoint_cellCoord hx, comp_id, id_comp] at hP ⊢
  have hsymm : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  have hcont : ContinuousWithinAt (cellCoord T s ∘ e.symm) (range (𝓡∂ (2 + 1))) (e x) :=
    (continuous_cellCoord s).continuousAt.comp_continuousWithinAt
      (continuousAt_extChartAt_symm x).continuousWithinAt
  refine HasFDerivWithinAt.of_local_left_inverse (t := closedCell)
    (f := e ∘ cellPoint T s) (f' := cellFrameEquiv hT s (cellCoord_mem hx)) ?_ ?_
    ⟨by simpa [hsymm] using hx, mem_range_self _⟩ ?_
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hcont.mono inter_subset_right).tendsto) (eventually_nhdsWithin_of_forall ?_)
    exact fun y hy => cellCoord_mem hy.1
  · show HasFDerivWithinAt (e ∘ cellPoint T s) _ closedCell ((cellCoord T s ∘ e.symm) (e x))
    rw [comp_apply, hsymm]
    exact hP
  · filter_upwards [nhdsWithin_mono _ inter_subset_right (extChartAt_target_mem_nhdsWithin x),
      self_mem_nhdsWithin] with y hy hy'
    exact (congrArg e (cellPoint_cellCoord hy'.1)).trans (e.right_inv hy)

variable [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- The open tetrahedron lies in the closed one. -/
theorem cellInterior_subset (s : T.Simplex 3) : cellInterior s ⊆ T.simplex s.1 := by
  intro x hx
  have hsub : s.1 ⊆ EulerVect.carrier T x := fun v hv => by
    obtain ⟨j, rfl⟩ : v ∈ Set.range s.vertex := by
      show v ∈ Set.range (s.1.orderEmbOfFin s.2.2)
      rw [Finset.range_orderEmbOfFin]
      exact hv
    exact EulerVect.mem_carrier.2 (hx j).ne'
  obtain ⟨q, -, hq, hq4⟩ := T.exists_tetrahedron_superset (EulerVect.carrier_mem_faces (T := T) x)
  refine EulerVect.mem_simplex_iff_carrier_subset.2 ?_
  rw [Finset.eq_of_subset_of_card_le (hsub.trans hq) (le_of_eq (hq4.trans s.2.2.symm))]
  exact hq

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- The coordinates of a point of the open tetrahedron are positive. -/
theorem cellCoord_mem_openCell {s : T.Simplex 3} {x : M} (hx : x ∈ cellInterior s) :
    cellCoord T s x ∈ openCell := fun j => by
  rw [bary_cellCoord (cellInterior_subset s hx)]
  exact hx j

/-- The open tetrahedron is inside the manifold. -/
theorem cellInterior_subset_interior (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3) :
    cellInterior s ⊆ (𝓡∂ (2 + 1)).interior M := by
  intro x hx
  have h := hT.isInteriorPoint_toSingular (n := 3) finrank_euclideanSpace_fin s
    (b := ⟨bary (cellCoord T s x), bary_mem_stdSimplex (cellCoord_mem (cellInterior_subset s hx))⟩)
    fun j => (cellCoord_mem_openCell hx j).ne'
  have e := cellPoint_cellCoord (cellInterior_subset s hx)
  rw [cellPoint, dif_pos (cellCoord_mem (cellInterior_subset s hx))] at e
  rwa [e] at h

/-- **The coordinates are `C¹` on the open tetrahedron.** -/
theorem contMDiffAt_cellCoord (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {s : T.Simplex 3} {x : M}
    (hx : x ∈ cellInterior s) :
    ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (cellCoord T s) x := by
  set z := cellCoord T s x
  have hz : z ∈ openCell := cellCoord_mem_openCell hx
  have hz' : closedCell ∈ 𝓝 z :=
    mem_of_superset (isOpen_openCell.mem_nhds hz) openCell_subset
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (cellPoint T s) z) := by
    rw [((hasMFDerivWithinAt_cellPoint hT s (openCell_subset hz)).hasMFDerivAt hz').mfderiv]
    exact bijective_cellFrame hT s (openCell_subset hz)
  obtain ⟨Φ, hzΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := 1) one_ne_zero
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (isOpen_openCell.mem_nhds hz) fun w hw =>
      (contMDiffOn_cellPoint hT s).1.contMDiffAt
        (mem_of_superset (isOpen_openCell.mem_nhds hw) openCell_subset)) hbij
  have hxΦ : x ∈ Φ.target := by
    rw [← cellPoint_cellCoord (cellInterior_subset s hx), hΦ hzΦ]
    exact Φ.map_source hzΦ
  refine (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hxΦ)).congr_of_eventuallyEq ?_
  have hback : Φ.toPartialEquiv.symm x = z := by
    have e : x = Φ.toPartialEquiv z :=
      (cellPoint_cellCoord (cellInterior_subset s hx)).symm.trans (hΦ hzΦ)
    rw [e]
    exact Φ.left_inv' hzΦ
  filter_upwards [Φ.open_target.mem_nhds hxΦ,
    ((Φ.symm.contMDiffOn.continuousOn.continuousAt (Φ.open_target.mem_nhds hxΦ)).preimage_mem_nhds
      (show closedCell ∈ 𝓝 (Φ.toPartialEquiv.symm x) from hback.symm ▸ hz'))] with y hy hyc
  show cellCoord T s y = Φ.toPartialEquiv.symm y
  have e : cellPoint T s (Φ.toPartialEquiv.symm y) = y :=
    (hΦ (Φ.map_target' hy)).trans (Φ.right_inv' hy)
  conv_lhs => rw [← e]
  exact cellCoord_cellPoint s hyc

end FieldTheoryResults.Orbifold.Dual

end
