import Canon.Lemmas.BordismPresentation.StringNet.Chain.Choices
import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerGeometry

/-!
# Erasing an edge of a decomposition

The move that erases an edge is defined for combinatorial maps. Here it is compared with cell
decompositions drawn on a surface: the erased map is the map of the decomposition without the edge.
The darts around a vertex are found from the decomposition as the rays that the rim of a small
square at the vertex crosses.

## Main results

* `BordismPresentation.StringNets.isEdgeErasure_iff_exists_decomposition`
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}

/-- Paths that meet inside are those of one edge. -/
theorem eq_or_eq_flip_of_arc_eq {a b : D} {r r' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hr' : r' ∈ Ioo (0 : ℝ) 1) (h : Δ.arc a r = Δ.arc b r') :
    b = a ∧ r' = r ∨ b = M.flip a ∧ r' = 1 - r := by
  have he : M.edge a = M.edge b := by_contra fun hne => Δ.arc_disjoint a b hne r hr r' hr' h
  rcases (M.edge_eq_iff a b).1 he with rfl | rfl
  · exact .inl ⟨rfl, (Δ.arc_injOn _ hr hr' h).symm⟩
  · rw [Δ.arc_flip _ _ (Ioo_subset_Icc_self hr')] at h
    exact .inr ⟨rfl, by linarith [Δ.arc_injOn _ hr ⟨by linarith [hr'.2], by linarith [hr'.1]⟩ h]⟩

/-- The rays of a square at a vertex are different. -/
theorem IsVertexSquare.eq_of_time_eq {p : V} {h : ℂ → S} {time place : D → ℝ}
    (H : IsVertexSquare Δ p h time place) {a b : D} (ha : M.vert a = p) (hb : M.vert b = p)
    (e : time a = time b) : a = b := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  have hp := H.place_mem a ha
  have hp' := H.place_mem b hb
  have h2 := (H.ray a ha 1 h1).trans (e ▸ (H.ray b hb 1 h1).symm)
  rw [mul_one, mul_one] at h2
  rcases eq_or_eq_flip_of_arc_eq ⟨hp.1, by linarith [hp.2]⟩ ⟨hp'.1, by linarith [hp'.2]⟩ h2 with
    ⟨e, -⟩ | ⟨-, e⟩
  · exact e.symm
  · linarith [hp.2, hp'.2]

/-- Darts of the coarser decomposition start where their darts of the finer one do. -/
theorem point_vert_eq_of_arc_eq
    (harc : ∀ x, ∀ r ∈ Icc (0 : ℝ) 1, Δ'.arc x r = Δ.arc (ι x) r) (x : D') :
    Δ'.point (M'.vert x) = Δ.point (M.vert (ι x)) := by
  rw [← Δ'.arc_zero, ← Δ.arc_zero, harc x 0 ⟨le_rfl, zero_le_one⟩]

/-- A square at a vertex is one for the decomposition without an edge. -/
theorem IsVertexSquare.erase {h : ℂ → S} {time place : D → ℝ} {x : D'}
    (H : IsVertexSquare Δ (M.vert (ι x)) h time place) (hι : range ι = {d, M.flip d}ᶜ)
    (harc : ∀ x, ∀ r ∈ Icc (0 : ℝ) 1, Δ'.arc x r = Δ.arc (ι x) r) :
    IsVertexSquare Δ' (M'.vert x) h (time ∘ ι) (place ∘ ι) := by
  have hpt := point_vert_eq_of_arc_eq harc
  have hv : ∀ {y}, M'.vert y = M'.vert x ↔ M.vert (ι y) = M.vert (ι x) := fun {y} => by
    rw [← Δ'.point_injective.eq_iff, hpt, hpt, Δ.point_injective.eq_iff]
  have hsk : range Δ'.point ⊆ range Δ.point := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨y, rfl⟩ := M'.vert_surjective p
    exact ⟨_, (hpt y).symm⟩
  refine ⟨H.disc_comp, H.disc, H.centre.trans (hpt x).symm, ?_, fun y hy => H.time_mem _ (hv.1 hy),
    fun y hy => H.place_mem _ (hv.1 hy), fun y hy r hr => ?_, fun z hz hzs => ?_⟩
  · refine subset_antisymm (fun q hq => ?_) (singleton_subset_iff.2 ⟨?_, _, rfl⟩)
    · rw [hpt, ← H.inter_points]
      exact ⟨hq.1, hsk hq.2⟩
    · rw [hpt]
      exact (H.inter_points.symm ▸ mem_singleton _ : _ ∈ h '' unitSquare ∩ range Δ.point).1
  · have hp := H.place_mem _ (hv.1 hy)
    exact (harc y _ ⟨mul_nonneg hp.1.le hr.1, by nlinarith [hp.1, hp.2, hr.1, hr.2]⟩).trans
      (H.ray _ (hv.1 hy) r hr)
  · have hzs' : h z ∈ Δ.skeleton := by
      rcases hzs with h1 | h1
      · exact .inl (hsk h1)
      · obtain ⟨y, r, hr, e⟩ := mem_iUnion.1 h1
        exact .inr (mem_iUnion.2 ⟨ι y, r, hr, (harc y r hr).symm.trans e⟩)
    obtain ⟨a, ha, hza⟩ := H.mem_skeleton z hz hzs'
    by_cases haι : a ∈ range ι
    · obtain ⟨y, rfl⟩ := haι
      exact ⟨y, hv.2 ha, hza⟩
    -- the erased edge is in the skeleton only at its ends
    rw [segment_eq_image_lineMap] at hza
    obtain ⟨r, hr, rfl⟩ := hza
    rcases hr.1.eq_or_lt with rfl | hr0
    · exact ⟨x, rfl, by rw [AffineMap.lineMap_apply_zero]; exact left_mem_segment ℝ _ _⟩
    have hp := H.place_mem a ha
    have hs : place a * r ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hp.1 hr0, by nlinarith [hp.1, hp.2, hr.2]⟩
    rw [← H.ray a ha r ⟨hr.1, by linarith [hr.2]⟩] at hzs
    exfalso
    rcases hzs with h1 | h1
    · exact Δ.arc_notMem a _ hs (hsk h1)
    obtain ⟨y, r', hr', e⟩ := mem_iUnion.1 h1
    rw [harc y r' hr'] at e
    have hr'' : r' ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨hr'.1.lt_of_ne ?_, hr'.2.lt_of_ne ?_⟩
      · rintro rfl
        rw [Δ.arc_zero] at e
        exact Δ.arc_notMem a _ hs ⟨_, e⟩
      · rintro rfl
        refine Δ.arc_notMem a _ hs ⟨M.vert (M.flip (ι y)), ?_⟩
        rw [← Δ.arc_zero, Δ.arc_flip _ _ ⟨le_rfl, zero_le_one⟩, sub_zero, e]
    have hmem : a ∈ ({d, M.flip d} : Set D) := by rwa [hι, notMem_compl_iff] at haι
    have hy : ι y ∉ ({d, M.flip d} : Set D) :=
      (hι ▸ mem_range_self y : ι y ∈ ({d, M.flip d} : Set D)ᶜ)
    rcases eq_or_eq_flip_of_arc_eq hr'' hs e with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hy hmem
    · rcases hmem with h2 | h2
      · exact hy (.inr ((M.flip_flip _).symm.trans (congrArg M.flip h2)))
      · exact hy (.inl (M.flip.injective h2))

/-- A map drawn as a decomposition without a regular edge between two cells is the map with this
edge erased. -/
theorem isEdgeErasure_of_arc_eq [T2Space S] (hv : M.vert d ≠ M.vert (M.flip d))
    (hf : M.face d ≠ M.face (M.flip d)) (hinj : Function.Injective ι)
    (hι : range ι = {d, M.flip d}ᶜ)
    (harc : ∀ x, ∀ r ∈ Icc (0 : ℝ) 1, Δ'.arc x r = Δ.arc (ι x) r) : M.IsEdgeErasure M' ι d := by
  have hmem : ∀ x, ι x ∉ ({d, M.flip d} : Set D) := fun x =>
    (hι ▸ mem_range_self x : ι x ∈ ({d, M.flip d} : Set D)ᶜ)
  have hcase : ∀ a, a ∈ ({d, M.flip d} : Set D) ∨ ∃ x, ι x = a := fun a => by
    by_cases ha : a ∈ range ι
    · exact .inr ha
    · exact .inl (by rwa [hι, notMem_compl_iff] at ha)
  refine ⟨hv, hf, hinj, hι, fun x => ?_, fun x => ?_⟩
  · have h4 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have h5 : 1 - (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have e := Δ'.arc_flip x _ (Ioo_subset_Icc_self h4)
    rw [harc _ _ (Ioo_subset_Icc_self h4), harc _ _ (Ioo_subset_Icc_self h5)] at e
    rcases eq_or_eq_flip_of_arc_eq h5 h4 e.symm with ⟨-, e⟩ | ⟨e, -⟩
    · norm_num at e
    · exact e
  obtain ⟨O, hO, key⟩ := exists_nhds_isCornerLoop Δ (M.vert (ι x)) one_pos
  obtain ⟨O', hO', key'⟩ := exists_nhds_isCornerLoop Δ' (M'.vert x) one_pos
  rw [point_vert_eq_of_arc_eq harc] at hO'
  obtain ⟨h, time, place, H, hmaps⟩ := exists_isVertexSquare Δ _ (Filter.inter_mem hO hO')
  have hsq := unitSquare_subset_ball.trans Metric.ball_subset_closedBall
  obtain ⟨span, arc, Hc, -⟩ := key H fun z hz => (hmaps (hsq hz)).1
  obtain ⟨span', arc', Hc', -⟩ := key' (H.erase hι harc) fun z hz => (hmaps (hsq hz)).2
  have hvι : ∀ {y}, M'.vert y = M'.vert x ↔ M.vert (ι y) = M.vert (ι x) := fun {y} => by
    rw [← Δ'.point_injective.eq_iff, point_vert_eq_of_arc_eq harc,
      point_vert_eq_of_arc_eq harc, Δ.point_injective.eq_iff]
  have hx' : M'.vert (M'.rot x) = M'.vert x := M'.vert_rot_eq x
  have hrot : M.vert (M.rot (ι x)) = M.vert (ι x) := M.vert_rot_eq _
  have hs' : Int.fract (time (ι x) + span' x) = time (ι (M'.rot x)) := Hc'.time_rot x rfl
  have hp' := Hc'.span_mem x rfl
  have hs := Hc.time_rot (ι x) rfl
  have hp := Hc.span_mem (ι x) rfl
  have hle : span (ι x) ≤ span' x := by
    by_contra hlt
    exact Hc.between _ _ rfl (hvι.1 hx') _ ⟨hp'.1, not_le.1 hlt⟩ hs'
  have hfr : ∀ u v : ℝ, Int.fract (Int.fract u + v) = Int.fract (u + v) := fun u v =>
    Int.fract_eq_fract.2 ⟨-⌊u⌋, by rw [Int.fract]; push_cast; ring⟩
  rcases hcase (M.rot (ι x)) with he | ⟨z, hz⟩
  · have hone : ∀ a b, a ∈ ({d, M.flip d} : Set D) → b ∈ ({d, M.flip d} : Set D) →
        M.vert a = M.vert b → a = b := by
      rintro a b (rfl | rfl) (rfl | rfl) h
      exacts [rfl, absurd h hv, absurd h.symm hv, rfl]
    have hb := M.vert_rot_eq (M.rot (ι x))
    obtain ⟨z, hz⟩ := (hcase (M.rot (M.rot (ι x)))).resolve_left fun hb' =>
      hmem x (M.rot.injective (hone _ _ hb' he hb) ▸ he)
    have hzx : M'.vert z = M'.vert x := hvι.2 (by rw [hz, hb, hrot])
    have hs₂ := Hc.time_rot _ hrot
    have hp₂ := Hc.span_mem _ hrot
    have hS : Int.fract (time (ι x) + (span (ι x) + span (M.rot (ι x)))) = time (ι z) := by
      rw [← add_assoc, ← hfr, hs, hs₂, hz]
    have hne : span (ι x) ≠ span' x := fun e => by
      rw [e, hs'] at hs
      exact hmem _ (H.eq_of_time_eq (hvι.1 hx') hrot hs ▸ he)
    have hge : span' x ≤ span (ι x) + span (M.rot (ι x)) := by
      by_contra hlt
      exact Hc'.between x z rfl hzx _ ⟨add_pos hp.1 hp₂.1, not_le.1 hlt⟩ hS
    have hle₂ : span (ι x) + span (M.rot (ι x)) ≤ span' x := by
      by_contra hlt
      refine Hc.between _ _ hrot (hvι.1 hx') (span' x - span (ι x))
        ⟨sub_pos.2 (hle.lt_of_ne hne), by linarith [not_le.1 hlt]⟩ ?_
      rw [← hs, hfr, add_add_sub_cancel, hs']
    rw [hle₂.antisymm hge, hs'] at hS
    refine ⟨1, (H.eq_of_time_eq (hvι.1 hx') (hvι.1 hzx) hS).trans hz, fun m hm => ?_⟩
    obtain rfl : m = 0 := by omega
    exact he
  · refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    have hzx : M'.vert z = M'.vert x := hvι.2 (by rw [hz, hrot])
    have hge : span' x ≤ span (ι x) := by
      by_contra hlt
      exact Hc'.between x z rfl hzx _ ⟨hp.1, not_le.1 hlt⟩ (hs.trans (congrArg time hz.symm))
    rw [hle.antisymm hge, hs'] at hs
    exact H.eq_of_time_eq (hvι.1 hx') hrot hs

/-- A decomposition without the edge of an edge erasure is one again. -/
theorem exists_decomposition_of_isEdgeErasure [T2Space S] (Δ : CellDecomposition σ M base)
    (h : M.IsEdgeErasure M' ι d) (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    ∃ Δ' : CellDecomposition σ M' base',
      ∀ x, ∀ r ∈ Icc (0 : ℝ) 1, Δ'.arc x r = Δ.arc (ι x) r := by
  obtain ⟨L, hL⟩ := exists_layout_of_decomposition Δ
  obtain ⟨pos, hP, hdiag⟩ := exists_polygons_three M'
  have hq : 0 < 3 := by norm_num
  have hd := hdiag (startCorner h hq).1 (endCorner h hq).1
    ((face_startCorner h hq).trans (face_endCorner h hq).symm) fun e => by
      have := congrArg ι e
      rw [ι_startCorner h, ι_endCorner h] at this
      exact M.flip_ne d ((M.rot⁻¹ * M.flip).injective this)
  rw [face_startCorner] at hd
  obtain ⟨L', -, hL'⟩ := L.exists_merge h hq pos hP hd
  obtain ⟨Δ', hΔ'⟩ := L'.exists_decomposition base'
  exact ⟨Δ', fun x r hr => (hΔ' x r hr).trans ((hL' x r hr).trans (hL _ r hr))⟩

/-- **Erasing an edge of a combinatorial map erases an edge of the decomposition.** Let the map `M`
be that of a cell decomposition of the surface. Then `M'` is `M` with the edge of `d` erased exactly
when this edge joins two different vertices and has two different cells on its sides and `M'` is the
map of the decomposition of the surface without this edge, whose darts are the others. -/
theorem isEdgeErasure_iff_exists_decomposition [T2Space S] (Δ : CellDecomposition σ M base)
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    M.IsEdgeErasure M' ι d ↔ M.vert d ≠ M.vert (M.flip d) ∧ M.face d ≠ M.face (M.flip d) ∧
      Function.Injective ι ∧ range ι = {d, M.flip d}ᶜ ∧ ∃ Δ' : CellDecomposition σ M' base',
        ∀ x, ∀ r ∈ Icc (0 : ℝ) 1, Δ'.arc x r = Δ.arc (ι x) r :=
  ⟨fun h => ⟨h.vert_ne, h.face_ne, h.injective, h.range_eq,
    exists_decomposition_of_isEdgeErasure Δ h base'⟩,
    fun ⟨hv, hf, hinj, hι, _, harc⟩ => isEdgeErasure_of_arc_eq hv hf hinj hι harc⟩

end BordismPresentation.StringNets
