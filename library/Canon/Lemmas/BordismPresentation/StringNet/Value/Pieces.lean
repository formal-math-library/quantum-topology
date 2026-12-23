import Canon.BordismPresentation.StringNet.Orientation
import Canon.Lemmas.BordismPresentation.StringNet.Local.StarOrder
import Canon.Lemmas.BordismPresentation.StringNet.Value.Convex

/-!
# Pieces of a disc

The closed convex parts of the square in which values are taken, and the inverse continuity of a
disc on them.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s

/-- A piece of the square: a closed convex part. -/
structure IsPiece (Q : Set ℂ) : Prop where
  isClosed : IsClosed Q
  convex : Convex ℝ Q
  subset : Q ⊆ unitSquare

theorem isCompact_unitSquare : IsCompact unitSquare :=
  isCompact_Icc.reProdIm isCompact_Icc

theorem isPiece_unitSquare : IsPiece unitSquare :=
  ⟨isCompact_unitSquare.isClosed, ((convex_Icc 0 1).linear_preimage Complex.reLm).inter
    ((convex_Icc 0 1).linear_preimage Complex.imLm), subset_rfl⟩

theorem interior_unitSquare : interior unitSquare = openUnitSquare := by
  rw [unitSquare, openUnitSquare, Complex.interior_reProdIm, interior_Icc]

namespace IsPiece

variable {Q : Set ℂ}

theorem isCompact (hQ : IsPiece Q) : IsCompact Q :=
  isCompact_unitSquare.of_isClosed_subset hQ.isClosed hQ.subset

theorem frontier_subset (hQ : IsPiece Q) : frontier Q ⊆ Q :=
  hQ.isClosed.frontier_subset

theorem interior_subset_openUnitSquare (hQ : IsPiece Q) : interior Q ⊆ openUnitSquare :=
  interior_unitSquare ▸ interior_mono hQ.subset

theorem inter_lowerSide (hQ : IsPiece Q) (n : ℂ) (b : ℝ) : IsPiece (Q ∩ lowerSide n b) :=
  ⟨hQ.isClosed.inter (isClosed_lowerSide n b), hQ.convex.inter (convex_lowerSide n b),
    inter_subset_left.trans hQ.subset⟩

theorem inter_upperSide (hQ : IsPiece Q) (n : ℂ) (b : ℝ) : IsPiece (Q ∩ upperSide n b) := by
  rw [upperSide_eq_lowerSide]
  exact hQ.inter_lowerSide _ _

/-- The segment from an interior point to a frontier point stays in the piece and meets the
frontier at its end alone. -/
theorem eq_right_of_mem_segment (hQ : IsPiece Q) {m q z : ℂ} (hm : m ∈ interior Q)
    (hq : q ∈ frontier Q) (hz : z ∈ segment ℝ m q) (hzf : z ∈ frontier Q) : z = q := by
  rw [← insert_endpoints_openSegment ℝ m q] at hz
  rcases hz with rfl | rfl | hz
  · exact absurd hm hzf.2
  · rfl
  · exact absurd (hQ.convex.openSegment_interior_closure_subset_interior hm hq.1 hz) hzf.2

theorem segment_subset (hQ : IsPiece Q) {m q : ℂ} (hm : m ∈ interior Q) (hq : q ∈ frontier Q) :
    segment ℝ m q ⊆ Q :=
  hQ.convex.segment_subset (interior_subset hm) (hQ.frontier_subset hq)

end IsPiece

/-- The point at time `t` on the way from `p` to `q`. -/
theorem mem_segment_iff_exists {p q z : ℂ} :
    z ∈ segment ℝ p q ↔ ∃ t ∈ Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * q = z := by
  simp [segment_eq_image, Complex.real_smul]

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
  {Q : Set ℂ}

/-- Near the image of a point of a piece, the image of the piece comes from near the point. -/
theorem eventually_mem_image_imp (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {z : ℂ}
    (hz : z ∈ Q) {O : Set ℂ} (hO : O ∈ 𝓝 z) :
    ∀ᶠ y in 𝓝 (h z), y ∈ h '' Q → y ∈ h '' (Q ∩ O) := by
  obtain ⟨O', hO'O, hO', hzO'⟩ := mem_nhds_iff.1 hO
  have hc : IsClosed (h '' (Q \ O')) :=
    ((hQ.isCompact.diff hO').image_of_continuousOn
      ((continuousOn_disc hd).mono (sdiff_subset.trans hQ.subset))).isClosed
  have hzn : h z ∉ h '' (Q \ O') := by
    rintro ⟨w, ⟨hw, hwO⟩, e⟩
    exact hwO (hd.injOn (hQ.subset hw) (hQ.subset hz) e ▸ hzO')
  filter_upwards [hc.isOpen_compl.mem_nhds hzn] with y hy ⟨w, hw, e⟩
  subst e
  by_cases hwO : w ∈ O'
  · exact ⟨w, ⟨hw, hO'O hwO⟩, rfl⟩
  · exact absurd ⟨w, ⟨hw, hwO⟩, rfl⟩ hy

end BordismPresentation.StringNets
