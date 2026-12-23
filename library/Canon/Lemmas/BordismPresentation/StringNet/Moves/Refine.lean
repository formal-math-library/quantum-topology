import Canon.BordismPresentation.StringNet.Operators
import Canon.Lemmas.BordismPresentation.StringNet.Cells.EdgeChart
import Canon.Lemmas.BordismPresentation.StringNet.Cells.EdgeCone
import Canon.Lemmas.CombinatorialMap.Move

/-!
# A decomposition and one that it refines

When the darts of a coarser decomposition extend darts of a finer one, the open polygon on the
left of a dart of the finer decomposition lies in the open polygon on the left of the dart that
extends it.  For the erasure of an edge or of a vertex the skeleton of the coarser decomposition
is part of that of the finer one.

## Main results

* `BordismPresentation.StringNets.cell_image_subset`: the polygons nest.
* `BordismPresentation.StringNets.range_point_of_edgeErasure`,
  `BordismPresentation.StringNets.skeleton_subset_of_edgeErasure`: erasing an edge.
* `BordismPresentation.StringNets.range_point_of_vertexErasure`,
  `BordismPresentation.StringNets.skeleton_subset_of_vertexErasure`: erasing a vertex.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s t t'

/-- Between two different directions there is a short vector. -/
theorem exists_ccwVec_small {u w : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) (huw : ¬ SameRay ℝ u w)
    {r : ℝ} (hr : 0 < r) : ∃ v : ℂ, ‖v‖ < r ∧ CcwVec u v w := by
  suffices h : ∃ v : ℂ, CcwVec u v w by
    obtain ⟨v, hv⟩ := h
    have hc : 0 < r / (2 * (‖v‖ + 1)) := by positivity
    refine ⟨(r / (2 * (‖v‖ + 1))) • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, div_mul_eq_mul_div, div_lt_iff₀
          (by positivity)]
      nlinarith [norm_nonneg v]
    · simpa only [CcwVec, cross_smul_left, cross_smul_right, mul_pos_iff_of_pos_left hc] using hv
  have hn := Complex.normSq_pos.2 hu
  have key : ∀ ε : ℝ, cross u (u + ε • (Complex.I * u)) = ε * Complex.normSq u ∧
      cross (u + ε • (Complex.I * u)) w = cross u w + ε * cross (Complex.I * u) w := by
    intro ε
    constructor <;> simp [cross, Complex.normSq_apply] <;> ring
  rcases lt_trichotomy (cross u w) 0 with h | h | h
  · refine ⟨u + (1 : ℝ) • (Complex.I * u), .inr (.inr ⟨?_, ?_⟩)⟩
    · linarith [cross_swap u w]
    · rw [(key 1).1]; linarith
  · refine ⟨u + (1 : ℝ) • (Complex.I * u), .inl ⟨?_, ?_⟩⟩
    · rw [(key 1).1]; linarith
    · obtain ⟨c, rfl⟩ := exists_eq_smul_of_cross_eq_zero hu h
      have hc : c < 0 := lt_of_not_ge fun hc => huw (SameRay.sameRay_nonneg_smul_right u hc)
      rw [(key 1).2, h, cross_smul_right]
      have : cross (Complex.I * u) u = -Complex.normSq u := by
        simp [cross, Complex.normSq_apply]; ring
      rw [this]; nlinarith
  · set X := cross (Complex.I * u) w
    have hε : 0 < cross u w / (|X| + 1) := by positivity
    refine ⟨u + (cross u w / (|X| + 1)) • (Complex.I * u), .inl ⟨?_, ?_⟩⟩
    · rw [(key _).1]; positivity
    · rw [(key _).2]
      have h1 : cross u w / (|X| + 1) * |X| < cross u w := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith
      nlinarith [neg_abs_le X]

/-- The open square is connected. -/
theorem isPreconnected_openUnitSquare : IsPreconnected openUnitSquare :=
  (((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm)).isPreconnected

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

section Nest

variable {D V E F : Type t} {D' V' E' F' : Type t'} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'}

/-- A path ends at the vertex of the other dart of its edge. -/
theorem arc_one (Δ : CellDecomposition σ M base) (d : D) :
    Δ.arc d 1 = Δ.point (M.vert (M.flip d)) := by
  rw [← Δ.arc_zero, Δ.arc_flip d 0 (left_mem_Icc.2 zero_le_one), sub_zero]

/-- Along the other dart the path that ends a path is met where the latter meets a vertex. -/
theorem eq_one_of_mem_point {x : D'} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht0 : 0 < t)
    (hp : Δ'.arc x t ∈ range Δ'.point) : t = 1 := by
  by_contra h1
  exact Δ'.arc_notMem x t ⟨ht0, lt_of_le_of_ne ht.2 h1⟩ hp

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- Two germs of one path in two parameters point the same way. -/
theorem exists_eq_smul_of_germ {e : OpenPartialHomeomorph S ℂ} {γ γ' : ℝ → S} {δ δ' : ℝ}
    {u u' : ℂ} {τ : ℝ → ℝ} {y : ℂ} (hδ : 0 < δ) (hτ : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < τ s ∧ τ s ≤ δ' ∧ γ' (τ s) = γ s)
    (hu : ∀ s ∈ Icc (0 : ℝ) δ, e (γ s) = y + s • u)
    (hu' : ∀ s ∈ Icc (0 : ℝ) δ', e (γ' s) = y + s • u') : ∃ c : ℝ, 0 < c ∧ u = c • u' := by
  obtain ⟨s, ⟨h0, h1, h2⟩, hs0, hsδ⟩ :=
    (hτ.and ((self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)) |>
      fun h => Filter.inter_mem h (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)))).exists
  have e1 := hu s ⟨hs0.le, hsδ.le⟩
  rw [← h2, hu' _ ⟨h0.le, h1⟩, add_right_inj] at e1
  exact ⟨τ s / s, div_pos h0 hs0, by
    rw [div_eq_inv_mul, mul_smul, e1, smul_smul, inv_mul_cancel₀ (ne_of_gt hs0), one_smul]⟩

variable [T2Space S]

/-- **The polygons nest.**  If the skeleton of `Δ'` is part of that of `Δ` and the dart `x` of
`Δ'` extends the dart `y` of `Δ`, the open polygon on the left of `y` lies in the one on the left
of `x`. -/
theorem cell_image_subset (hsk : Δ'.skeleton ⊆ Δ.skeleton) {x : D'} {y : D} {φ : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hφm : StrictMonoOn φ (Icc 0 1)) (hφc : ContinuousOn φ (Icc 0 1))
    (hφI : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, Δ'.arc x (φ t) = Δ.arc y t) :
    Δ.cell (M.face y) '' openUnitSquare ⊆ Δ'.cell (M'.face x) '' openUnitSquare := by
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h12' : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h12
  set t := φ (1 / 2)
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨hφ0 ▸ hφm (left_mem_Icc.2 zero_le_one) h12' h12.1,
      (hφm h12' (right_mem_Icc.2 zero_le_one) h12.2).trans_le (hφI (right_mem_Icc.2 zero_le_one)).2⟩
  obtain ⟨e, he, hye⟩ := σ.exists_chart (Δ.arc y (1 / 2))
  have hxe : Δ'.arc x t ∈ e.source := by rwa [hφ _ h12']
  obtain ⟨δ, hδ, hδ0, hδ1, u, w, hu, hw, huw, hfwd, hbwd⟩ := exists_edge_germs Δ y h12 he hye
  obtain ⟨δ', hδ', hδ0', hδ1', u', w', hu', hw', huw', hfwd', hbwd'⟩ :=
    exists_edge_germs Δ' x ht he hxe
  have hy : e (Δ'.arc x t) = e (Δ.arc y (1 / 2)) := by rw [hφ _ h12']
  have hcont : ContinuousAt φ (1 / 2) := hφc.continuousAt (Icc_mem_nhds h12.1 h12.2)
  -- the two forward and the two backward directions agree
  obtain ⟨a, ha, rfl⟩ : ∃ c : ℝ, 0 < c ∧ u = c • u' := by
    refine exists_eq_smul_of_germ (e := e) (γ := fun s => Δ.arc y (1 / 2 + s))
      (γ' := fun s => Δ'.arc x (t + s)) (τ := fun s => φ (1 / 2 + s) - t) hδ ?_
      (fun s hs => (hfwd s hs).2) (fun s hs => hy ▸ (hfwd' s hs).2)
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), φ (1 / 2 + s) < t + δ' :=
      (hcont.tendsto.comp (f := fun s : ℝ => 1 / 2 + s)
        ((continuous_const.add continuous_id).tendsto' _ _ (add_zero _))).eventually
        (Iio_mem_nhds (by linarith))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (inter_mem h1 (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by
      norm_num))), self_mem_nhdsWithin] with s hs hs0
    obtain ⟨hs1, hs2⟩ := hs
    have hmem : (1 / 2 + s) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs0.out], by linarith [hs2.out]⟩
    refine ⟨sub_pos.2 (hφm h12' hmem (by linarith [hs0.out])), ?_,
      by rw [add_sub_cancel]; exact hφ _ hmem⟩
    have := hs1.out
    linarith
  obtain ⟨b, hb, rfl⟩ : ∃ c : ℝ, 0 < c ∧ w = c • w' := by
    refine exists_eq_smul_of_germ (e := e) (γ := fun s => Δ.arc y (1 / 2 - s))
      (γ' := fun s => Δ'.arc x (t - s)) (τ := fun s => t - φ (1 / 2 - s)) hδ ?_
      (fun s hs => (hbwd s hs).2) (fun s hs => hy ▸ (hbwd' s hs).2)
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), t - δ' < φ (1 / 2 - s) :=
      (hcont.tendsto.comp (f := fun s : ℝ => 1 / 2 - s)
        ((continuous_const.sub continuous_id).tendsto' _ _ (sub_zero _))).eventually
        (Ioi_mem_nhds (by linarith))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (inter_mem h1 (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by
      norm_num))), self_mem_nhdsWithin] with s hs hs0
    obtain ⟨hs1, hs2⟩ := hs
    have hmem : (1 / 2 - s) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs2.out], by linarith [hs0.out]⟩
    refine ⟨sub_pos.2 (hφm hmem h12' (by linarith [hs0.out])), ?_,
      by rw [sub_sub_cancel]; exact hφ _ hmem⟩
    have := hs1.out
    linarith
  obtain ⟨j, hj⟩ := exists_side (base := base) y
  obtain ⟨j₂, hj₂⟩ := exists_side (base := base) (M.flip y)
  obtain ⟨r, hr, -, hball⟩ := exists_edge_neighbourhood Δ j hj j₂ hj₂ he hδ hδ0 hδ1 hu hw huw
    hfwd hbwd one_pos
  obtain ⟨j', hj'⟩ := exists_side (base := base') x
  obtain ⟨j₂', hj₂'⟩ := exists_side (base := base') (M'.flip x)
  obtain ⟨r', hr', -, hball'⟩ := exists_edge_neighbourhood Δ' j' hj' j₂' hj₂' he hδ' hδ0' hδ1'
    hu' hw' huw' hfwd' hbwd' one_pos
  obtain ⟨v, hv, hccw⟩ := exists_ccwVec_small hu hw huw (lt_min hr hr')
  have hccw' : CcwVec u' v w' := by
    simpa only [CcwVec, cross_smul_left, cross_smul_right, mul_pos_iff_of_pos_left ha,
      mul_pos_iff_of_pos_left hb] using hccw
  obtain ⟨z, ⟨-, hz⟩, hze⟩ := (hball v (hv.trans_le (min_le_left _ _))).1 hccw
  obtain ⟨z', ⟨-, hz'⟩, hze'⟩ := (hball' v (hv.trans_le (min_le_right _ _))).1 hccw'
  rw [hy] at hze'
  -- the polygon is connected and avoids the coarser skeleton
  set U := Δ.cell (M.face y) '' openUnitSquare
  have hU : IsPreconnected U :=
    isPreconnected_openUnitSquare.image _ ((continuousOn_cell Δ _).mono openUnitSquare_subset)
  set A := Δ'.cell (M'.face x) '' openUnitSquare
  set B := ⋃ g ∈ {g | g ≠ M'.face x}, Δ'.cell g '' openUnitSquare
  refine IsPreconnected.subset_left_of_subset_union (u := A) (v := B)
    (isPlaneChart_cell Δ' _).isOpen_image
    (isOpen_biUnion fun g _ => (isPlaneChart_cell Δ' g).isOpen_image) ?_ ?_
    ⟨_, ⟨z, hz, rfl⟩, hze ▸ ⟨z', hz', hze'⟩⟩ hU
  · refine disjoint_left.2 fun q hqA hqB => ?_
    obtain ⟨g, hg, q₂, hq₂, rfl⟩ := mem_iUnion₂.1 hqB
    obtain ⟨q₁, hq₁, he₁⟩ := hqA
    exact Δ'.cell_disjoint _ g (Ne.symm hg) q₁ hq₁ q₂ hq₂ he₁
  · rintro _ ⟨q, hq, rfl⟩
    rcases Δ'.cover (Δ.cell (M.face y) q) with h | h
    · exact absurd (hsk h) (Δ.cell_notMem _ q hq)
    · obtain ⟨g, hg⟩ := mem_iUnion.1 h
      by_cases hgx : g = M'.face x
      · subst hgx; exact .inl hg
      · exact .inr (mem_biUnion hgx hg)

end Nest

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}

/-- A vertex of the coarser decomposition is a vertex of the finer one. -/
theorem point_vert_eq (hE : Extends Δ' Δ ι) (x : D') :
    Δ'.point (M'.vert x) = Δ.point (M.vert (ι x)) := by
  obtain ⟨φ, hφ0, -, -, -, hφ⟩ := hE x
  rw [← Δ'.arc_zero, ← Δ.arc_zero, ← hφ 0 (left_mem_Icc.2 zero_le_one), hφ0]

/-- Erasing an edge keeps the vertices. -/
theorem range_point_of_edgeErasure (h : M.IsEdgeErasure M' ι d) (hE : Extends Δ' Δ ι) :
    range Δ'.point = range Δ.point := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    obtain ⟨x, rfl⟩ := M'.vert_surjective v
    exact ⟨_, (point_vert_eq hE x).symm⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨x, rfl⟩ := h.vert_surjective v
    exact ⟨_, point_vert_eq hE x⟩

/-- After the erasure of an edge the paths of the two decompositions along a dart agree up to
the parameter. -/
theorem exists_param_of_edgeErasure (h : M.IsEdgeErasure M' ι d) (hE : Extends Δ' Δ ι) (x : D') :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ φ 1 = 1 ∧ StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
      MapsTo φ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Δ'.arc x (φ t) = Δ.arc (ι x) t := by
  obtain ⟨φ, hφ0, hφm, hφc, hφI, hφ⟩ := hE x
  refine ⟨φ, hφ0, ?_, hφm, hφc, hφI, hφ⟩
  refine eq_one_of_mem_point (Δ' := Δ') (x := x) (hφI (right_mem_Icc.2 zero_le_one)) ?_ ?_
  · exact hφ0 ▸ hφm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  · rw [hφ 1 (right_mem_Icc.2 zero_le_one), arc_one, range_point_of_edgeErasure h hE]
    exact mem_range_self _

/-- A full reparametrisation of a path keeps its points. -/
theorem arc_image_subset {x : D'} {y : D} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hφc : ContinuousOn φ (Icc 0 1)) (hφ : ∀ t ∈ Icc (0 : ℝ) 1, Δ'.arc x (φ t) = Δ.arc y t) :
    Δ'.arc x '' Icc 0 1 ⊆ Δ.arc y '' Icc 0 1 := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc zero_le_one hφc
    (show t ∈ Icc (φ 0) (φ 1) by rwa [hφ0, hφ1])
  exact ⟨r, hr, (hφ r hr).symm⟩

/-- Erasing an edge shrinks the skeleton. -/
theorem skeleton_subset_of_edgeErasure (h : M.IsEdgeErasure M' ι d) (hE : Extends Δ' Δ ι) :
    Δ'.skeleton ⊆ Δ.skeleton := by
  refine union_subset (range_point_of_edgeErasure h hE ▸ subset_union_left) ?_
  refine iUnion_subset fun x => ?_
  obtain ⟨φ, hφ0, hφ1, -, hφc, -, hφ⟩ := exists_param_of_edgeErasure h hE x
  exact (arc_image_subset hφ0 hφ1 hφc hφ).trans
    ((subset_iUnion (fun y => Δ.arc y '' Icc (0 : ℝ) 1) (ι x)).trans subset_union_right)

/-- Erasing a vertex removes its point from the vertices. -/
theorem range_point_of_vertexErasure (h : M.IsVertexErasure M' ι d) (hE : Extends Δ' Δ ι) :
    range Δ'.point = range Δ.point \ {Δ.point (M.vert d)} := by
  have hr := h.range_vertMap
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    obtain ⟨x, rfl⟩ := M'.vert_surjective v
    rw [point_vert_eq hE x]
    refine ⟨mem_range_self _, fun e => ?_⟩
    have hx : M.vert (ι x) ∈ range h.vertMap := ⟨_, h.vertMap_vert x⟩
    rw [hr] at hx
    exact hx (Δ.point_injective e)
  · rintro _ ⟨⟨v, rfl⟩, hv⟩
    obtain ⟨v', rfl⟩ : v ∈ range h.vertMap := hr ▸ fun e => hv (congrArg Δ.point e)
    obtain ⟨x, rfl⟩ := M'.vert_surjective v'
    exact ⟨_, (point_vert_eq hE x).trans (congrArg Δ.point (h.vertMap_vert x).symm)⟩

/-- The two darts that extend the halves of the merged edge are the two ends of one edge. -/
theorem exists_split_of_vertexErasure (h : M.IsVertexErasure M' ι d) (hE : Extends Δ' Δ ι) :
    ∃ x, ι x = M.flip d ∧ ι (M'.flip x) = M.flip (M.rot d) ∧ ∃ T ∈ Ioo (0 : ℝ) 1,
      Δ'.arc x T = Δ.point (M.vert d) ∧
      Δ'.arc x '' Icc 0 T ⊆ Δ.arc (M.flip d) '' Icc 0 1 ∧
      Δ'.arc x '' Icc T 1 ⊆ Δ.arc (M.flip (M.rot d)) '' Icc 0 1 := by
  obtain ⟨x, hx⟩ := h.exists_eq_flip
  have hx' := h.flip_apply_flip x hx
  refine ⟨x, hx, hx', ?_⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨φ, hφ0, hφm, hφc, hφI, hφ⟩ := hE x
  obtain ⟨χ, hχ0, hχm, hχc, hχI, hχ⟩ := hE (M'.flip x)
  have hp : Δ'.arc x (φ 1) = Δ.point (M.vert d) := by
    rw [hφ 1 hI1, hx, arc_one, M.flip_flip]
  have hp' : Δ'.arc x (1 - χ 1) = Δ.point (M.vert d) := by
    rw [← Δ'.arc_flip x _ (hχI hI1), hχ 1 hI1, hx', arc_one, M.flip_flip, M.vert_rot_eq]
  have hnot : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → Δ'.arc x t = Δ.point (M.vert d) →
      t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht het
    have hne : ∀ v, Δ'.point v ≠ Δ.point (M.vert d) := fun v e => by
      have := mem_range_self (f := Δ'.point) v
      rw [range_point_of_vertexErasure h hE] at this
      exact this.2 e
    refine ⟨ht.1.lt_of_ne fun e => ?_, ht.2.lt_of_ne fun e => ?_⟩
    · rw [← e, Δ'.arc_zero] at het; exact hne _ het
    · rw [e, arc_one] at het; exact hne _ het
  have hT := hnot (hφI hI1) hp
  have hT' := hnot ⟨by linarith [(hχI hI1).2], by linarith [(hχI hI1).1]⟩ hp'
  have heq : φ 1 = 1 - χ 1 := Δ'.arc_injOn x hT hT' (hp.trans hp'.symm)
  refine ⟨φ 1, hT, hp, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc zero_le_one hφc
      (show t ∈ Icc (φ 0) (φ 1) by rwa [hφ0])
    exact ⟨r, hr, by rw [hφ r hr, hx]⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨r, hr, hre⟩ := intermediate_value_Icc zero_le_one hχc
      (show 1 - t ∈ Icc (χ 0) (χ 1) from ⟨by rw [hχ0]; linarith [ht.2], by linarith [ht.1]⟩)
    refine ⟨r, hr, ?_⟩
    rw [← hx', ← hχ r hr, hre, Δ'.arc_flip x _ ⟨by linarith [ht.2], by linarith [ht.1, hT.1]⟩,
      sub_sub_cancel]

/-- Erasing a vertex shrinks the skeleton. -/
theorem skeleton_subset_of_vertexErasure (h : M.IsVertexErasure M' ι d) (hE : Extends Δ' Δ ι) :
    Δ'.skeleton ⊆ Δ.skeleton := by
  refine union_subset (range_point_of_vertexErasure h hE ▸
    Subset.trans sdiff_subset subset_union_left) (iUnion_subset fun x => ?_)
  have hsub : ∀ y, Δ.arc y '' Icc 0 1 ⊆ Δ.skeleton := fun y =>
    (subset_iUnion (fun y => Δ.arc y '' Icc (0 : ℝ) 1) y).trans subset_union_right
  obtain ⟨x₀, hx₀, hx₀', T, hT, -, hlo, hhi⟩ := exists_split_of_vertexErasure h hE
  have hbase : Δ'.arc x₀ '' Icc 0 1 ⊆ Δ.skeleton := by
    rw [← Icc_union_Icc_eq_Icc hT.1.le hT.2.le, image_union]
    exact union_subset (hlo.trans (hsub _)) (hhi.trans (hsub _))
  by_cases h1 : ι x = M.flip d
  · obtain rfl := h.injective (h1.trans hx₀.symm)
    exact hbase
  by_cases h2 : ι x = M.flip (M.rot d)
  · obtain rfl := h.injective (h2.trans hx₀'.symm)
    rintro _ ⟨t, ht, rfl⟩
    rw [Δ'.arc_flip x₀ t ht]
    exact hbase ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  obtain ⟨φ, hφ0, hφm, hφc, hφI, hφ⟩ := hE x
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine (arc_image_subset hφ0 (eq_one_of_mem_point (Δ' := Δ') (x := x) (hφI hI1)
    (hφ0 ▸ hφm (left_mem_Icc.2 zero_le_one) hI1 one_pos) ?_) hφc hφ).trans (hsub _)
  rw [hφ 1 hI1, arc_one, ← h.flip_apply x h1 h2, ← point_vert_eq hE]
  exact mem_range_self _

end BordismPresentation.StringNets
