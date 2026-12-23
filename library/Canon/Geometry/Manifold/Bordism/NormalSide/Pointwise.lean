import Canon.Geometry.Manifold.Bordism.NormalSide.Header
import Canon.Geometry.Manifold.Bordism.NormalSide.Open

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace NormalSide

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

variable {n : ℕ} {M Y : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]

section Bare

/-- A vector points outward iff the chart image of its base point has last coordinate `0` and
the vector has negative last coordinate. -/
theorem pointsOutward_iff {x : M} {w : TangentSpace (𝓑 n) x} :
    PointsOutward (𝓑 n) x w ↔ lastCoord n (extChartAt (𝓑 n) x x) = 0 ∧ lastCoord n w < 0 :=
  eventually_not_mem_range_iff (extChartAt_target_subset_range x (mem_extChartAt_target x))

/-- The last coordinate of the opposite tangent vector is the opposite number. -/
theorem lastCoord_neg {x : M} (w : TangentSpace (𝓑 n) x) : lastCoord n (-w) = -lastCoord n w :=
  map_neg (lastCoord n) (show ModelE n from w)

/-- A boundary point has chart image of last coordinate `0`. -/
theorem lastCoord_eq_zero_of_mem_boundary {x : M} (hx : x ∈ (𝓑 n).boundary M) :
    lastCoord n (extChartAt (𝓑 n) x x) = 0 := by
  have hf : extChartAt (𝓑 n) x x ∈ frontier (range (𝓑 n)) :=
    ((𝓑 n).isBoundaryPoint_iff).1 hx
  have hr : 0 ≤ lastCoord n (extChartAt (𝓑 n) x x) :=
    (mem_range_iff _).1 (extChartAt_target_subset_range x (mem_extChartAt_target x))
  by_contra hne
  have hpos : 0 < lastCoord n (extChartAt (𝓑 n) x x) := lt_of_le_of_ne hr (Ne.symm hne)
  have hopen : IsOpen {v : ModelE n | 0 < lastCoord n v} :=
    isOpen_lt continuous_const (lastCoord n).continuous
  have hsub : {v : ModelE n | 0 < lastCoord n v} ⊆ range (𝓑 n) := fun v hv =>
    (mem_range_iff v).2 (le_of_lt hv)
  have hint : extChartAt (𝓑 n) x x ∈ interior (range (𝓑 n)) :=
    interior_maximal hsub hopen hpos
  exact hf.2 hint

/-- Two positive normals at a point whose image has chart last coordinate `0` have last
coordinates of one sign. -/
theorem mul_pos_of_isPositiveNormal
    {o : ∀ x : M, Orientation ℝ (TangentSpace (𝓑 n) x) (Fin (n + 1))}
    {σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)} {ι : Y → M} {y : Y}
    {w w' : TangentSpace (𝓑 n) (ι y)} (hb : lastCoord n (extChartAt (𝓑 n) (ι y) (ι y)) = 0)
    (hw : IsPositiveNormal (𝓑 n) (𝓡 n) o σ ι y w)
    (hw' : IsPositiveNormal (𝓑 n) (𝓡 n) o σ ι y w') :
    0 < lastCoord n w * lastCoord n w' := by
  obtain ⟨e, c, hc, hcw, ho⟩ := hw
  obtain ⟨e', c', hc', hcw', ho'⟩ := hw'
  have hl : ((lastCoord n : ModelE n →ₗ[ℝ] ℝ) : TangentSpace (𝓑 n) (ι y) →ₗ[ℝ] ℝ) ≠ 0 := by
    intro h
    exact lastCoord_ne_zero n (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v)
  have := mul_pos_of_orientation (U := TangentSpace (𝓡 n) y) (V := TangentSpace (𝓑 n) (ι y))
    (lastCoord n : ModelE n →ₗ[ℝ] ℝ) hl (mfderiv (𝓡 n) (𝓑 n) ι y).toLinearMap
    (fun u => lastCoord_mfderiv ι y hb u) (o (ι y)) (σ y) e e' c c' hc hc' ho ho'
  rw [← hcw, ← hcw']
  exact this

end Bare

variable [IsManifold (𝓑 n) ∞ M] [IsManifold (𝓡 n) ∞ Y]

/-- Header, first: a point at which some vector points outward lies on the boundary. -/
theorem boundaryOfOutward : BoundaryOfOutward n M := by
  intro x w h
  rcases (𝓑 n).isInteriorPoint_or_isBoundaryPoint x with hi | hb
  · have hc : Continuous fun t : ℝ => extChartAt (𝓑 n) x x + t • @id (ModelE n) w := by
      fun_prop
    have ht : Filter.Tendsto (fun t : ℝ => extChartAt (𝓑 n) x x + t • @id (ModelE n) w)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (extChartAt (𝓑 n) x x)) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [zero_smul, add_zero] at this
    obtain ⟨t, h1, h2⟩ := (h.and (ht.eventually (isOpen_interior.mem_nhds hi))).exists
    exact absurd (interior_subset h2) h1
  · exact hb

/-- Header, second: at one point, if one positive normal points outward, every one does. -/
theorem outAtPoint : OutAtPoint n M Y := by
  intro o σ ι y w w' hw hw' hout
  obtain ⟨hb, hlw⟩ := pointsOutward_iff.1 hout
  have := mul_pos_of_isPositiveNormal hb hw hw'
  refine pointsOutward_iff.2 ⟨hb, ?_⟩
  nlinarith

/-- Header, third: at one point, if one positive normal points inward, every one does. -/
theorem inAtPoint : InAtPoint n M Y := by
  intro o σ ι y w w' hw hw' hin
  obtain ⟨hb, hlw⟩ := pointsOutward_iff.1 hin
  have := mul_pos_of_isPositiveNormal hb hw hw'
  refine pointsOutward_iff.2 ⟨hb, ?_⟩
  rw [lastCoord_neg] at hlw ⊢
  nlinarith

/-- Header, fourth: at one point, no positive normal points outward while another points
inward. -/
theorem notOutAndIn : NotOutAndIn n M Y := by
  intro o σ ι y w w' hw hw' hout hin
  obtain ⟨hb, hlw⟩ := pointsOutward_iff.1 hout
  obtain ⟨-, hlw'⟩ := pointsOutward_iff.1 hin
  have := mul_pos_of_isPositiveNormal hb hw hw'
  rw [lastCoord_neg] at hlw'
  nlinarith

/-- Header, fifth, from its first half: at a boundary point, a positive normal points outward or
inward. -/
theorem normalExists_of (h5a : PositiveNormalExists n M Y) : NormalExists n M Y := by
  intro o σ ι hι y hy
  obtain ⟨w, hw⟩ := h5a o σ ι hι y
  have hb := lastCoord_eq_zero_of_mem_boundary hy
  have hsq := mul_pos_of_isPositiveNormal hb hw hw
  refine ⟨w, hw, ?_⟩
  rcases lt_or_gt_of_ne (fun h : lastCoord n w = 0 => by rw [h, mul_zero] at hsq; exact hsq.false)
    with hlt | hgt
  · exact Or.inl (pointsOutward_iff.2 ⟨hb, hlt⟩)
  · refine Or.inr (pointsOutward_iff.2 ⟨hb, ?_⟩)
    rw [lastCoord_neg]
    linarith

/-- Header, fifth (first half), from injective derivatives: the image of the standard basis is
completed by a last vector into a basis with the required orientation. -/
theorem positiveNormalExists_of (hinj : MfderivInjective n M Y) : PositiveNormalExists n M Y := by
  intro o σ ι hι y
  let e : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) y) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have : FiniteDimensional ℝ (TangentSpace (𝓑 n) (ι y)) :=
    inferInstanceAs (FiniteDimensional ℝ (ModelE n))
  have hV : Module.finrank ℝ (TangentSpace (𝓑 n) (ι y)) = n + 1 := by
    show Module.finrank ℝ (ModelE n) = n + 1
    simp [Module.finrank_prod]
  obtain ⟨c, hc, ho⟩ := exists_basis_completion hV (mfderiv (𝓡 n) (𝓑 n) ι y).toLinearMap
    (hinj ι hι y) e (o (ι y)) (σ y)
  exact ⟨c (Fin.last n), e, c, hc, rfl, ho⟩

/-- Header, seventh: along a smooth embedding, the points that land on the boundary form an open
set. -/
theorem boundaryPreimageOpen : BoundaryPreimageOpen n M Y :=
  fun _ hι => isOpen_boundary_preimage hι.isImmersion

/-- The out-boundary lemma, with only the sixth proposition left open. -/
theorem lemmaOut_of_outLocallyConstant (h6 : OutLocallyConstant n M Y) : LemmaOut n M Y :=
  lemmaOut_of_header boundaryOfOutward outAtPoint h6

/-- The connected out-boundary lemma, with only the sixth proposition left open. -/
theorem lemmaOutConn_of_outLocallyConstant (h6 : OutLocallyConstant n M Y) :
    LemmaOutConn n M Y :=
  lemmaOutConn_of_header boundaryOfOutward h6 boundaryPreimageOpen

/-- The in-boundary lemma, with only injective derivatives and the sixth proposition left
open. -/
theorem lemmaIn_of_open (hinj : MfderivInjective n M Y) (h6 : OutLocallyConstant n M Y) :
    LemmaIn n M Y :=
  lemmaIn_of_header boundaryOfOutward notOutAndIn (normalExists_of (positiveNormalExists_of hinj))
    h6 boundaryPreimageOpen

/-- Both characterisations, with only injective derivatives and the sixth proposition left
open. -/
theorem boundaryIff_of_open (hinj : MfderivInjective n M Y) (h6 : OutLocallyConstant n M Y) :
    InBoundaryIff n M Y ∧ OutBoundaryIff n M Y :=
  ⟨inBoundaryIff_of (lemmaIn_of_open hinj h6)
    (lemmaInEvery_of (lemmaIn_of_open hinj h6) inAtPoint) (positiveNormalExists_of hinj),
    outBoundaryIff_of (lemmaOutConn_of_outLocallyConstant h6) outAtPoint
      (positiveNormalExists_of hinj)⟩

end NormalSide
