import Canon.Lemmas.BordismPresentation.StringNet.Cells.Rim
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces
import Canon.Lemmas.StringNet.GraphBimodule

/-!
# The sides of the cells of a decomposition

Every dart is one side of exactly one polygon, the points of a polygon over the inside of an edge
are the points of the sides of that edge, and the closed polygons cover the surface, which is
compact.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The number of sides of a polygon is positive. -/
theorem length_walk_pos (f : F) : 0 < (_root_.StringNet.walk M (base.1 f)).length :=
  List.length_pos_of_mem ((_root_.StringNet.mem_walk_base_iff M base.2 f _).2 (base.2 f))

/-- Every dart is a side of the polygon on its left. -/
theorem exists_side (d : D) : ∃ j : Fin (_root_.StringNet.walk M (base.1 (M.face d))).length,
    (_root_.StringNet.walk M (base.1 (M.face d))).get j = d :=
  List.mem_iff_get.1 ((_root_.StringNet.mem_walk_base_iff M base.2 _ d).2 rfl)

/-- The dart of a side has the polygon on its left. -/
theorem face_side (f : F) (j : Fin (_root_.StringNet.walk M (base.1 f)).length) :
    M.face ((_root_.StringNet.walk M (base.1 f)).get j) = f :=
  (_root_.StringNet.mem_walk_base_iff M base.2 f _).1 (List.get_mem _ _)

/-- A side of a polygon is determined by its dart. -/
theorem side_injective (f : F) :
    Function.Injective (_root_.StringNet.walk M (base.1 f)).get :=
  List.nodup_iff_injective_get.1 (_root_.StringNet.nodup_walk M _)

/-- A point of a polygon over the inside of an edge lies on one of the sides of that edge. -/
theorem eq_side_of_cell_eq_arc (Δ : CellDecomposition σ M base) {f : F} {z : ℂ} {d : D} {t : ℝ}
    (hz : z ∈ unitSquare) (ht : t ∈ Ioo (0 : ℝ) 1) (h : Δ.cell f z = Δ.arc d t) :
    ∃ (j : Fin (_root_.StringNet.walk M (base.1 f)).length) (u : ℝ),
      z = rim ((j + u) / (_root_.StringNet.walk M (base.1 f)).length) ∧
      ((_root_.StringNet.walk M (base.1 f)).get j = d ∧ u = t ∨
        (_root_.StringNet.walk M (base.1 f)).get j = M.flip d ∧ u = 1 - t) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hmem : Δ.arc d t ∈ range Δ.point ∪ ⋃ d, Δ.arc d '' Icc (0 : ℝ) 1 :=
    .inr (mem_iUnion.2 ⟨d, t, ht', rfl⟩)
  obtain ⟨x, hx, rfl⟩ := exists_rim_eq
    (show z ∈ unitSquare \ openUnitSquare from
      ⟨hz, fun hzo => Δ.cell_notMem f z hzo (h ▸ hmem)⟩)
  obtain ⟨j, u, hu, rfl⟩ := exists_part_time (length_walk_pos (base := base) f) hx
  have hu' : u ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hu
  rw [Δ.cell_rim f j u hu'] at h
  refine ⟨j, u, rfl, ?_⟩
  set d' := (_root_.StringNet.walk M (base.1 f)).get j
  have hu0 : u ≠ 0 := fun h0 => Δ.arc_notMem d t ht ⟨M.vert d', by rw [← Δ.arc_zero, ← h0, h]⟩
  have hu'' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.lt_of_ne' hu0, hu.2⟩
  have he : M.edge d' = M.edge d := by
    by_contra he
    exact Δ.arc_disjoint d' d he u hu'' t ht h
  rcases (M.edge_eq_iff d' d).1 he with h1 | h1
  · rw [h1] at h ⊢
    exact .inl ⟨rfl, Δ.arc_injOn d' hu'' ht h⟩
  · refine .inr ⟨by rw [h1, M.flip_flip], ?_⟩
    rw [h1, Δ.arc_flip d' t ht'] at h
    exact Δ.arc_injOn d' hu'' ⟨by linarith [ht.2], by linarith [ht.1]⟩ h

/-- The closed polygons cover the surface. -/
theorem exists_cell_eq (Δ : CellDecomposition σ M base) (x : S) :
    ∃ (f : F), ∃ z ∈ unitSquare, Δ.cell f z = x := by
  have harc : ∀ d : D, ∀ u ∈ Icc (0 : ℝ) 1,
      ∃ (f : F), ∃ z ∈ unitSquare, Δ.cell f z = Δ.arc d u := fun d u hu => by
    obtain ⟨j, hj⟩ := exists_side (base := base) d
    refine ⟨M.face d, _, (rim_mem (side_time_mem j hu)).1, ?_⟩
    rw [Δ.cell_rim _ j u hu, hj]
  rcases Δ.cover x with (⟨v, rfl⟩ | h) | h
  · obtain ⟨d, rfl⟩ := M.vert_surjective v
    rw [← Δ.arc_zero d]
    exact harc d 0 ⟨le_rfl, zero_le_one⟩
  · obtain ⟨d, u, hu, rfl⟩ := mem_iUnion.1 h
    exact harc d u hu
  · obtain ⟨f, z, hz, rfl⟩ := mem_iUnion.1 h
    exact ⟨f, z, ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩, rfl⟩

/-- A polygon is continuous on the square. -/
theorem continuousOn_cell (Δ : CellDecomposition σ M base) (f : F) :
    ContinuousOn (Δ.cell f) unitSquare :=
  continuousOn_iff_continuous_domRestrict.2 (Δ.isPLMap_cell f).1

/-- Neighbourhoods in the closed polygons of the points over `x` make a neighbourhood of `x`. -/
theorem iUnion_cell_image_mem_nhds [T2Space S] (Δ : CellDecomposition σ M base) {x : S}
    (W : F → Set ℂ) (hW : ∀ f, ∀ z ∈ unitSquare, Δ.cell f z = x → W f ∈ 𝓝[unitSquare] z) :
    (⋃ f, Δ.cell f '' (W f ∩ unitSquare)) ∈ 𝓝 x := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have hU : ∀ f, ∃ U : Set ℂ, IsOpen U ∧ (∀ z ∈ unitSquare, Δ.cell f z = x → z ∈ U) ∧
      U ∩ unitSquare ⊆ W f := fun f => by
    refine ⟨⋃₀ {U | IsOpen U ∧ U ∩ unitSquare ⊆ W f},
      isOpen_sUnion fun U hU => hU.1, fun z hz he => ?_, fun y hy => ?_⟩
    · obtain ⟨U, hU, hzU, hUW⟩ := mem_nhdsWithin.1 (hW f z hz he)
      exact ⟨U, ⟨hU, hUW⟩, hzU⟩
    · obtain ⟨⟨U, hU, hyU⟩, hys⟩ := hy
      exact hU.2 ⟨hyU, hys⟩
  choose U hUo hUx hUW using hU
  have hc : IsClosed (⋃ f, Δ.cell f '' (unitSquare \ U f)) :=
    (isCompact_iUnion fun f => (isCompact_unitSquare.diff (hUo f)).image_of_continuousOn
      ((continuousOn_cell Δ f).mono sdiff_subset)).isClosed
  refine mem_of_superset (hc.isOpen_compl.mem_nhds (x := x) ?_) fun y hy => ?_
  · simp only [mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
    exact fun f z hz he => hz.2 (hUx f z hz.1 he)
  · obtain ⟨f, z, hz, rfl⟩ := exists_cell_eq Δ y
    refine mem_iUnion.2 ⟨f, z, ⟨hUW f ⟨?_, hz⟩, hz⟩, rfl⟩
    by_contra hzU
    exact hy (mem_iUnion.2 ⟨f, z, ⟨hz, hzU⟩, rfl⟩)

/-- Near a point inside a side a polygon is injective. -/
theorem exists_injOn_cell_near_side (Δ : CellDecomposition σ M base) (f : F)
    (j : Fin (_root_.StringNet.walk M (base.1 f)).length) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ r > 0, InjOn (Δ.cell f)
      (Metric.ball (rim ((j + u) / (_root_.StringNet.walk M (base.1 f)).length)) r ∩
        unitSquare) := by
  set n : ℝ := ((_root_.StringNet.walk M (base.1 f)).length : ℝ) with hn
  have hnpos : (0 : ℝ) < n := by rw [hn]; exact_mod_cast length_walk_pos (base := base) f
  have hj : (j : ℝ) + 1 ≤ n := by rw [hn]; exact_mod_cast j.2
  -- the rim off the inside of the side is a compact set without the point
  have hK : IsCompact (rim '' (Icc 0 ((j : ℝ) / n) ∪ Icc (((j : ℝ) + 1) / n) 1)) :=
    (isCompact_Icc.union isCompact_Icc).image continuous_rim
  set p := rim (((j : ℝ) + u) / n)
  have hp : p ∉ rim '' (Icc 0 ((j : ℝ) / n) ∪ Icc (((j : ℝ) + 1) / n) 1) := by
    have h0 : (j : ℝ) / n < ((j : ℝ) + u) / n :=
      div_lt_div_of_pos_right (by linarith [hu.1]) hnpos
    have h1 : ((j : ℝ) + u) / n < ((j : ℝ) + 1) / n :=
      div_lt_div_of_pos_right (by linarith [hu.2]) hnpos
    have hj0 : 0 ≤ (j : ℝ) / n := by positivity
    have hj1 : ((j : ℝ) + 1) / n ≤ 1 := (div_le_one hnpos).2 hj
    rintro ⟨y, hy, hye⟩
    have hy' : y ∈ Icc (0 : ℝ) 1 := by
      rcases hy with hy | hy
      · exact ⟨hy.1, hy.2.trans (h0.le.trans (h1.le.trans hj1))⟩
      · exact ⟨le_trans (hj0.trans (h0.le.trans h1.le)) hy.1, hy.2⟩
    have key : ∀ v ∈ Ico (0 : ℝ) 1, rim v = p → v = ((j : ℝ) + u) / n := fun v hv he =>
      rim_injOn hv ⟨hj0.trans h0.le, h1.trans_le hj1⟩ he
    rcases hy'.2.lt_or_eq with hy1 | hy1
    · have := key y ⟨hy'.1, hy1⟩ hye
      rcases hy with hy | hy
      · linarith [hy.2]
      · linarith [hy.1]
    · have h00 : rim 0 = rim y := by rw [hy1]; simp [rim]; norm_num
      have := key 0 ⟨le_rfl, one_pos⟩ (h00.trans hye)
      linarith
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl p hp
  refine ⟨r, hr, fun z hz z' hz' he => ?_⟩
  by_cases hzo : z ∈ openUnitSquare <;> by_cases hzo' : z' ∈ openUnitSquare
  · exact Δ.cell_injOn f hzo hzo' he
  all_goals
    have hside : ∀ w ∈ Metric.ball p r ∩ unitSquare, w ∉ openUnitSquare →
        ∃ v ∈ Ioo (0 : ℝ) 1, w = rim (((j : ℝ) + v) / n) := by
      intro w hw hwo
      obtain ⟨y, hy, rfl⟩ := exists_rim_eq ⟨hw.2, hwo⟩
      have hyK := hball hw.1
      simp only [mem_compl_iff, mem_image, mem_union, not_exists, not_and] at hyK
      refine ⟨y * n - j, ?_, by congr 1; field_simp; ring⟩
      have hyK' := fun h => hyK y h rfl
      refine ⟨?_, ?_⟩ <;> by_contra hc
      · exact hyK' (.inl ⟨hy.1, by rw [le_div_iff₀ hnpos]; linarith⟩)
      · exact hyK' (.inr ⟨by rw [div_le_iff₀ hnpos]; linarith, hy.2.le⟩)
    have hval : ∀ v ∈ Ioo (0 : ℝ) 1, Δ.cell f (rim (((j : ℝ) + v) / n)) =
        Δ.arc ((_root_.StringNet.walk M (base.1 f)).get j) v := fun v hv => by
      exact Δ.cell_rim f j v (Ioo_subset_Icc_self hv)
    have hmemS : ∀ v ∈ Ioo (0 : ℝ) 1, Δ.cell f (rim (((j : ℝ) + v) / n)) ∈
        range Δ.point ∪ ⋃ d, Δ.arc d '' Icc (0 : ℝ) 1 := fun v hv => by
      rw [hval v hv]
      exact .inr (mem_iUnion.2 ⟨_, v, Ioo_subset_Icc_self hv, rfl⟩)
  · obtain ⟨v', hv', rfl⟩ := hside z' hz' hzo'
    exact absurd (he ▸ hmemS v' hv') (Δ.cell_notMem f z hzo)
  · obtain ⟨v, hv, rfl⟩ := hside z hz hzo
    exact absurd (he ▸ hmemS v hv) (Δ.cell_notMem f z' hzo')
  · obtain ⟨v, hv, rfl⟩ := hside z hz hzo
    obtain ⟨v', hv', rfl⟩ := hside z' hz' hzo'
    rw [hval v hv, hval v' hv'] at he
    rw [Δ.arc_injOn _ hv hv' he]

end BordismPresentation.StringNets
