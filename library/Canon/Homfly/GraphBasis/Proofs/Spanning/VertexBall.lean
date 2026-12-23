/-
The columns round the coupons of a frame hold straight balls.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.RegionBall
import Canon.Homfly.GraphBasis.Proofs.Spanning.VertexDiagram

/-!
# The parts of figures round the vertices

A figure in the neighbourhood of a spine that is one straight strand of the colour of the ribbon
in the middle of every cut has straight balls as its parts in the columns round the coupons: no
line below and the legs of the coupon above.

## Main results

* `SkeinStructure.GraphBasis.SpineFrame.isStraightBall_vertex`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set
open RibbonDiagramB (rowY rowEnd)
open scoped ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} {M : DecoratedCobordism DecoratedSurface.empty S} (F : SpineFrame M)

/-- **A column round a coupon holds a straight ball.** -/
theorem SpineFrame.isStraightBall_vertex {G : Figure C} (hG : IsInFrame F G)
    {col : Fin M.graph.diagram.graph.ribbons → C}
    (ha : ∀ b : SpineCut M, IsStraightAt F b (col b.1.1) G)
    (c : Fin M.graph.diagram.graph.coupons) :
    IsStraightBall .unit (legRow M col c) F.δ (columnPart G (F.region (.inl c))) := by
  have hU := F.region_chart (.inl c)
  -- the part on the spine
  have hspine : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1 ∈ columnSlab →
      ((F.region (.inl c) z.1, fderiv ℝ (F.region (.inl c)) z.1 z.2.1,
        fderiv ℝ (F.region (.inl c)) z.1 z.2.2.1, z.2.2.2) ∈ shape M.graph.diagram col ↔
      ∃ i, ∃ t ∈ Ico (2 / 3 : ℝ) 2, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
        z = ((F.legFst c i t, F.legSnd c i t, t),
          (x * outward (M.graph.diagram.graph.upward
            ((M.graph.diagram.graph.legs c true).get i) false)) •
              ((deriv (F.legFst c i) t, deriv (F.legSnd c i) t, 1) : ℝ × ℝ × ℝ),
          y • ((1, F.legSlope c i t, 0) : ℝ × ℝ × ℝ) +
            k • ((deriv (F.legFst c i) t, deriv (F.legSnd c i) t, 1) : ℝ × ℝ × ℝ),
          col ((M.graph.diagram.graph.legs c true).get i).1)) := by
    intro z hz
    constructor
    · intro h
      obtain ⟨z', hz', e⟩ := (F.vertex_shape col c).subset ⟨h, mem_image_of_mem _ hz⟩
      have hz'c : z'.1 ∈ column := by
        obtain ⟨i, t, ht, x, -, y, -, k, rfl⟩ := hz'
        obtain ⟨h1, h2⟩ := F.leg_mem c i t ⟨ht.1, ht.2.le⟩
        exact ⟨⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩, by linarith [ht.1], ht.2.le⟩
      rwa [← hU.eq_of_push_eq hz'c (columnSlab_subset_column hz) e]
    · intro h
      exact ((F.vertex_shape col c).superset (mem_image_of_mem _ h)).1
  -- a point of the part in a middle is on the spine
  have hcut : ∀ z ∈ (columnPart G (F.region (.inl c))).1,
      (∃ b, F.region (.inl c) z.1 ∈ F.cut b '' cutCore M b) →
      (F.region (.inl c) z.1, fderiv ℝ (F.region (.inl c)) z.1 z.2.1,
        fderiv ℝ (F.region (.inl c)) z.1 z.2.2.1, z.2.2.2) ∈ shape M.graph.diagram col :=
    fun z hz ⟨b, hb⟩ => ((ha b).mem_iff F (col := col) rfl
      (image_mono (cutCore_subset_cutWindow _) hb)).1 hz.2
  have hlow : ∀ z ∈ (columnPart G (F.region (.inl c))).1, ¬ z.1.2.2 ≤ F.δ := fun z hz h => by
    obtain ⟨i, t, ht, x, -, y, -, k, rfl⟩ := (hspine z hz.1).1 (hcut z hz
      (F.exists_mem_core (columnSlab_subset_column hz.1) (hG.ribbons _ hz.2) (Or.inl h)))
    exact absurd h (not_le.2 (lt_of_lt_of_le (by linarith [F.δ_lt]) ht.1))
  have hn : (RibbonDiagramB.ends (legRow M col c)).length =
      (M.graph.diagram.graph.legs c true).length := by
    rw [legRow, RibbonDiagramB.ends_listRow, List.length_map]
  have hrow : ∀ j, rowY (legRow M col c) j = rowPos C _ (j.cast hn) := fun j =>
    rowY_listRow (List.length_map _) j
  have hend : ∀ j, rowEnd (legRow M col c) j =
      (col ((M.graph.diagram.graph.legs c true).get (j.cast hn)).1,
        M.graph.diagram.graph.upward ((M.graph.diagram.graph.legs c true).get (j.cast hn)) false) :=
    fun j => (List.getElem_of_eq (RibbonDiagramB.ends_listRow _) _).trans (List.getElem_map _)
  refine ⟨F.δ_pos, by linarith [F.δ_lt],
    fun z => ⟨fun h => absurd h.2 (hlow z h.1), ?_⟩, fun z => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨a, ha', -⟩
    obtain ⟨j, -⟩ := (RibbonDiagramB.mem_boundary_pts_iff _).1 ha'
    exact j.elim0
  · rintro ⟨hz, hzone⟩
    obtain ⟨i, t, ht, x, hx, y, hy, k, rfl⟩ := (hspine z hz.1).1 (hcut z hz
      (F.exists_mem_core (columnSlab_subset_column hz.1) (hG.ribbons _ hz.2) (Or.inr hzone)))
    obtain ⟨e₁, e₂, e₃⟩ := F.leg_straight c i t ⟨hzone, ht.2.le⟩
    obtain ⟨d₁, d₂⟩ := F.deriv_leg_eq_zero_of_mem_Ico c i ⟨hzone, ht.2⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin _, j.cast hn = i := ⟨i.cast hn.symm, rfl⟩
    refine ⟨_, (RibbonDiagramB.mem_boundary_pts_iff _).2 ⟨j, rfl⟩, t, ⟨hzone, ht.2⟩,
      x, hx, y, hy, k, ?_⟩
    simp [e₁, e₂, e₃, d₁, d₂, hrow, hend]
  · rintro ⟨a, ha', t, ht, x, hx, y, hy, k, rfl⟩
    obtain ⟨j, rfl⟩ := (RibbonDiagramB.mem_boundary_pts_iff _).1 ha'
    obtain ⟨e₁, e₂, e₃⟩ := F.leg_straight c (j.cast hn) t (Ico_subset_Icc_self ht)
    obtain ⟨d₁, d₂⟩ := F.deriv_leg_eq_zero_of_mem_Ico c (j.cast hn) ht
    obtain ⟨-, hm⟩ := F.leg_mem c (j.cast hn) t ⟨by linarith [ht.1, F.δ_lt], ht.2.le⟩
    rw [e₂, ← hrow] at hm
    have hslab : ((1 / 2, rowY (legRow M col c) j, t) : ℝ × ℝ × ℝ) ∈ columnSlab :=
      ⟨⟨⟨by norm_num, by norm_num⟩, Ioo_subset_Icc_self hm⟩, by linarith [ht.1, F.δ_lt], ht.2⟩
    have hs := (hspine ((1 / 2, rowY (legRow M col c) j, t),
      (x * outward (rowEnd (legRow M col c) j).2) • ((0, 0, 1) : ℝ × ℝ × ℝ),
      y • ((1, 0, 0) : ℝ × ℝ × ℝ) + k • ((0, 0, 1) : ℝ × ℝ × ℝ),
      (rowEnd (legRow M col c) j).1) hslab).2
      ⟨j.cast hn, t, ⟨by linarith [ht.1, F.δ_lt], ht.2⟩, x, hx, y, hy, k, by
        simp [e₁, e₂, e₃, d₁, d₂, hrow, hend]⟩
    obtain ⟨b, hb⟩ := F.exists_mem_core (columnSlab_subset_column hslab)
      (F.mem_V_of_mem_shape hs) (Or.inr ht.1)
    have hg := ((ha b).mem_iff F (col := col) rfl
      (image_mono (cutCore_subset_cutWindow _) hb)).2 hs
    refine ⟨⟨hslab, ?_⟩, ht.1⟩
    simpa [deriv_const] using hg
  · intro z hz hzz
    rcases F.region_capture _ z.1 (columnSlab_subset_column hz.1) (hG.ribbons _ hz.2) with h | hb
    · exact h
    · obtain ⟨i, t, ht, x, -, y, -, k, rfl⟩ := (hspine z hz.1).1 (hcut z hz hb)
      exact ⟨F.leg_mem c i t ⟨ht.1, ht.2.le⟩, hzz⟩
  · rintro w ⟨hw, hwG⟩ q
    exact (F.region_capture _ (w.1 q) (hw q) (hG.coupons _ hwG q)).resolve_right
      fun ⟨b, hb⟩ => (ha b).2 _ hwG q (image_mono (cutCore_subset_cutWindow _) hb)

end SkeinStructure.GraphBasis

end
