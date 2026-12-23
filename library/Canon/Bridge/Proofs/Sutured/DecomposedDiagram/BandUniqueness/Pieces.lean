/-
The pieces into which a decomposing surface divides the annuli and the band curves.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.SideChart
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Sutured.CollarLift

/-!
# Pieces between the two parts of the cut boundary

Off what is left of the annuli and the curves that need a band, the boundary of the cut consists
of the part that becomes `R₊` and the part that becomes `R₋`.  Every relatively clopen piece of
the annuli and curves is adjacent to both parts: a crossing arc carries each of its sides from
edge to edge, and a circle homologous to the suture has its positive side towards the top.

## Main definitions

* `Sutured.DecomposingSurface.bandCurves`, `Sutured.DecomposingSurface.bandCore`,
  `Sutured.DecomposingSurface.part`

## Main results

* `Sutured.DecomposingSurface.inter_closure_part_nonempty`: pieces are adjacent to both parts.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace SuturedManifold

variable (γ) in
/-- `R₊` for the sign `1` and `R₋` for the other sign. -/
def sideR (σ : ℤˣ) : Set M :=
  if σ = 1 then γ.rPlus else γ.rMinus

theorem sideR_one : γ.sideR 1 = γ.rPlus := if_pos rfl

theorem sideR_neg_one : γ.sideR (-1) = γ.rMinus := if_neg (by decide)

theorem isClosed_sideR (σ : ℤˣ) : IsClosed (γ.sideR σ) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [sideR_one]
    exact γ.isClosed_rPlus
  · rw [sideR_neg_one]
    exact γ.isClosed_rMinus

theorem sideR_subset_boundary (σ : ℤˣ) : γ.sideR σ ⊆ (𝓡∂ 3).boundary M := by
  rw [γ.boundary_eq]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [sideR_one]
    exact fun x hx => .inl (.inl (.inl hx))
  · rw [sideR_neg_one]
    exact fun x hx => .inl (.inl (.inr hx))

theorem disjoint_sideR (σ : ℤˣ) : Disjoint (γ.sideR σ) (γ.sideR (-σ)) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [sideR_one, sideR_neg_one]
    exact γ.disjoint_rPlus_rMinus
  · rw [neg_neg, sideR_one, sideR_neg_one]
    exact γ.disjoint_rPlus_rMinus.symm

theorem collar_mem_sideR_iff (σ : ℤˣ) (i : Fin γ.numAnnuli) (p : Circle × ℝ) :
    γ.collar i p ∈ γ.sideR σ ↔ 1 ≤ ((σ : ℤ) : ℝ) * p.2 := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [sideR_one, γ.mem_rPlus_iff]
    simp
  · rw [sideR_neg_one, γ.mem_rMinus_iff]
    norm_num
    exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem isClosed_annuli' : IsClosed γ.annuli :=
  isClosed_iUnion_of_finite fun i => ((show IsCompact {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} by
    convert (isCompact_univ (X := Circle)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) using 1
    ext p
    simp).image (γ.collar i).contMDiff.continuous).isClosed

theorem annuli_subset_boundary : γ.annuli ⊆ (𝓡∂ 3).boundary M :=
  iUnion_subset fun i => (image_subset_range _ _).trans (γ.collar_subset i)

theorem mem_sideR_of_notMem (hT : γ.tori = ∅) {y : M} (hy : y ∈ (𝓡∂ 3).boundary M)
    (hA : y ∉ γ.annuli) {σ : ℤˣ} (hσ : y ∉ γ.sideR σ) : y ∈ γ.sideR (-σ) := by
  rw [γ.boundary_eq, hT, union_empty] at hy
  rcases hy with (hy | hy) | hy
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · exact absurd (by rwa [sideR_one]) hσ
    · rwa [neg_neg, sideR_one]
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · rwa [sideR_neg_one]
    · exact absurd (by rwa [sideR_neg_one]) hσ
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hy
    exact absurd (show γ.collar i q ∈ γ.annuli from
      mem_iUnion.2 ⟨i, q, Ioo_subset_Icc_self hq, rfl⟩) hA

end SuturedManifold

open SuturedManifold

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

/-- The curves in which the two parts of the boundary of the cut meet, about which a band is
needed. -/
def bandCurves : Set M :=
  (S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus)

/-- What is left of the annuli, with the band curves. -/
def bandCore : Set M :=
  γ.annuli ∩ S.cut ∪ S.bandCurves

/-- The part of the boundary of the cut that is to become `R₊`, or `R₋`. -/
def part (σ : ℤˣ) : Set M :=
  γ.sideR σ ∩ S.cut ∪ S.side σ

theorem mem_bandCurves_iff {y : M} :
    y ∈ S.bandCurves ↔ ∃ σ, y ∈ S.side σ ∩ γ.sideR (-σ) := by
  refine ⟨fun h => h.elim (fun h => ⟨1, h.1, by rw [sideR_neg_one]; exact h.2⟩)
    fun h => ⟨-1, h.1, by rw [neg_neg, sideR_one]; exact h.2⟩, fun ⟨σ, h⟩ => ?_⟩
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [sideR_neg_one] at h
    exact Or.inl h
  · rw [neg_neg, sideR_one] at h
    exact Or.inr h

theorem isClosed_part (σ : ℤˣ) : IsClosed (S.part σ) :=
  ((γ.isClosed_sideR σ).inter S.isClosed_cut).union (S.isCompact_side σ).isClosed

theorem isCompact_bandCore : IsCompact S.bandCore :=
  (((isClosed_annuli'.inter S.isClosed_cut).union
    (((S.isCompact_side 1).isClosed.inter γ.isClosed_rMinus).union
      ((S.isCompact_side (-1)).isClosed.inter γ.isClosed_rPlus)))).isCompact

theorem side_inter_side_eq_empty (σ : ℤˣ) : S.side σ ∩ S.side (-σ) = ∅ := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact S.disjoint_sides.inter_eq
  · rw [neg_neg]
    exact S.disjoint_sides.symm.inter_eq

theorem part_inter_part (σ : ℤˣ) : S.part σ ∩ S.part (-σ) = S.bandCurves := by
  refine subset_antisymm ?_ ?_
  · rintro y ⟨hy | hy, hy' | hy'⟩
    · exact absurd hy'.1 (disjoint_left.1 (γ.disjoint_sideR σ) hy.1)
    · exact S.mem_bandCurves_iff.2 ⟨-σ, hy', by rw [neg_neg]; exact hy.1⟩
    · exact S.mem_bandCurves_iff.2 ⟨σ, hy, hy'.1⟩
    · exact absurd (mem_inter hy hy') (by rw [S.side_inter_side_eq_empty σ]; exact notMem_empty y)
  · intro y hy
    obtain ⟨τ, h1, h2⟩ := S.mem_bandCurves_iff.1 hy
    have hc : y ∈ S.cut := S.side_subset_cut τ h1
    rcases Int.units_eq_one_or τ with rfl | rfl <;> rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp only [part, neg_neg, mem_inter_iff, mem_union] at * <;> tauto

theorem bandCore_subset_cutBoundary : S.bandCore ⊆ S.cutBoundary := by
  rintro y (hy | hy | hy)
  · exact Or.inl ⟨hy.2, annuli_subset_boundary hy.1⟩
  · exact S.side_subset_cutBoundary 1 hy.1
  · exact S.side_subset_cutBoundary (-1) hy.1

theorem part_subset_cutBoundary (σ : ℤˣ) : S.part σ ⊆ S.cutBoundary :=
  union_subset (fun _ hy => Or.inl ⟨hy.2, γ.sideR_subset_boundary σ hy.1⟩)
    (S.side_subset_cutBoundary σ)

/-- The boundary of the cut is covered by the core and the two parts. -/
theorem cutBoundary_cover (hT : γ.tori = ∅) {y : M} (hy : y ∈ S.cutBoundary) :
    y ∈ S.bandCore ∨ ∃ σ, y ∈ S.part σ := by
  rcases hy with ⟨hc, hb⟩ | hs | hs
  · rw [γ.boundary_eq, hT, union_empty] at hb
    rcases hb with (hb | hb) | hb
    · exact Or.inr ⟨1, Or.inl ⟨by rwa [sideR_one], hc⟩⟩
    · exact Or.inr ⟨-1, Or.inl ⟨by rwa [sideR_neg_one], hc⟩⟩
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hb
      exact Or.inl (Or.inl ⟨mem_iUnion.2 ⟨i, q, Ioo_subset_Icc_self hq, rfl⟩, hc⟩)
  · exact Or.inr ⟨1, Or.inr hs⟩
  · exact Or.inr ⟨-1, Or.inr hs⟩

/-- Every point of a copy is adjacent to its part off the core. -/
theorem side_subset_closure_part (σ : ℤˣ) : S.side σ ⊆ closure (S.part σ \ S.bandCore) := by
  intro y hy
  obtain ⟨x, rfl⟩ := S.mem_side_iff.1 hy
  have hc : Continuous fun x' : S.Surface => S.tube (x', -((σ : ℤ) : ℝ)) :=
    S.isOpenEmbedding_tube.continuous.comp (continuous_id.prodMk continuous_const)
  refine closure_mono ?_ (image_closure_subset_closure_image hc
    ⟨x, (ModelWithCorners.dense_interior (I := 𝓡∂ 2) (M := S.Surface)) x, rfl⟩)
  rintro _ ⟨x', hx', rfl⟩
  have hb : S.tube (x', -((σ : ℤ) : ℝ)) ∉ (𝓡∂ 3).boundary M := fun h =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x').1 hx' ((S.tube_mem_boundary_iff _).1 h)
  refine ⟨Or.inr (S.mem_side_iff.2 ⟨x', rfl⟩), ?_⟩
  rintro (h | h | h)
  · exact hb (annuli_subset_boundary h.1)
  · exact hb (γ.sideR_subset_boundary (-1) (by rw [sideR_neg_one]; exact h.2))
  · exact hb (γ.sideR_subset_boundary 1 (by rw [sideR_one]; exact h.2))

/-- A band curve off the annuli is adjacent to both parts off the core. -/
theorem mem_closure_part_of_mem_bandCurves (hT : γ.tori = ∅) {y : M} (hy : y ∈ S.bandCurves)
    (hA : y ∉ γ.annuli)
    (σ : ℤˣ) : y ∈ closure (S.part σ \ S.bandCore) := by
  obtain ⟨τ, hs, hR⟩ := S.mem_bandCurves_iff.1 hy
  by_cases hτ : σ = τ
  · exact hτ ▸ S.side_subset_closure_part τ hs
  rw [Int.units_ne_iff_eq_neg.1 hτ]
  obtain ⟨x, rfl⟩ := S.mem_side_iff.1 hs
  have hx : x ∈ (𝓡∂ 2).boundary S.Surface :=
    (S.tube_mem_boundary_iff _).1 (γ.sideR_subset_boundary _ hR)
  set c : ℝ → M := fun δ => S.tube (x, -((τ : ℤ) : ℝ) * (1 + δ)) with hcdef
  have hc : Continuous c := S.isOpenEmbedding_tube.continuous.comp
    (continuous_const.prodMk (continuous_const.mul (continuous_const.add continuous_id)))
  have hc0 : c 0 = S.tube (x, -((τ : ℤ) : ℝ)) := by simp [c]
  have hN : (γ.annuli ∪ γ.sideR τ)ᶜ ∈ 𝓝 (c 0) :=
    (isClosed_annuli'.union (γ.isClosed_sideR τ)).isOpen_compl.mem_nhds (by
      rw [hc0]
      exact fun h => h.elim hA fun h => disjoint_left.1 (γ.disjoint_sideR τ) h hR)
  rw [← hc0]
  refine mem_closure_of_tendsto (f := c) (b := 𝓝[>] (0 : ℝ))
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds hN),
    self_mem_nhdsWithin] with δ hδ (hδ0 : (0 : ℝ) < δ)
  have hb : c δ ∈ (𝓡∂ 3).boundary M := (S.tube_mem_boundary_iff _).2 hx
  have habs : 1 < |-((τ : ℤ) : ℝ) * (1 + δ)| := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + δ)]
    rcases Int.units_eq_one_or τ with rfl | rfl <;> norm_num <;> linarith
  have hside : ∀ ρ, c δ ∉ S.side ρ := fun ρ h => by
    have h' : -((τ : ℤ) : ℝ) * (1 + δ) = -((ρ : ℤ) : ℝ) := S.tube_mem_side_iff.1 h
    rw [h'] at habs
    rcases Int.units_eq_one_or ρ with rfl | rfl <;> norm_num at habs
  refine ⟨Or.inl ⟨?_, S.tube_mem_cut_iff.2 fun h => ?_⟩, ?_⟩
  · exact mem_sideR_of_notMem hT hb (fun h => hδ (Or.inl h)) fun h => hδ (Or.inr h)
  · exact absurd (abs_lt.2 h) (not_lt.2 habs.le)
  · rintro (h | h)
    · exact hδ (Or.inl h.1)
    · obtain ⟨ρ, h, -⟩ := S.mem_bandCurves_iff.1 h
      exact hside ρ h

/-- The band curves are dense near their ends in the annuli. -/
theorem bandCurves_subset_closure (hT : γ.tori = ∅) :
    S.bandCurves ⊆ closure (S.bandCurves \ γ.annuli) := by
  intro z hz
  by_cases hA : z ∈ γ.annuli
  swap
  · exact subset_closure ⟨hz, hA⟩
  obtain ⟨σ, hs, hR⟩ := S.mem_bandCurves_iff.1 hz
  have hzb : z ∈ (𝓡∂ 3).boundary M := annuli_subset_boundary hA
  obtain ⟨δ, g, G, hδ, hg0, -, -, hG, hmem, hgG, -, hside, hfib, hlift⟩ := S.exists_sideChart hs hzb
  have h0b : (0 : ℝ × ℝ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ
  have hG0 : G 0 = z := (hgG 0 le_rfl).symm.trans hg0
  obtain ⟨i, ⟨w, t⟩, ht, he⟩ := mem_iUnion.1 hA
  have hst : 1 ≤ ((-σ : ℤˣ) : ℤ) * t := by
    have := (γ.collar_mem_sideR_iff (-σ) i (w, t)).1 (he ▸ hR)
    simpa using this
  have htabs : |t| = 1 := le_antisymm (abs_le.2 ht) <| by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hst <;>
      linarith [le_abs_self t, neg_abs_le t]
  have hz1 : γ.heightAcross z = t := by
    rw [← he, heightAcross_collar, Profile.saturate_of_abs_le (by rw [htabs]; norm_num)]
  obtain ⟨ε, hε, hεδ, hφ, hinj⟩ := exists_edgeSlope hT hδ hG (fun v hv => (hmem v hv).1) hG0
    hfib hlift (by rw [hz1, htabs])
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  have hline : ContinuousAt (fun a : ℝ => G (a, 0)) 0 :=
    ContinuousAt.comp (f := fun a : ℝ => (a, (0 : ℝ))) (x := 0)
      ((hG.continuousOn).continuousAt (Metric.ball_mem_nhds _ hδ))
      (continuous_id.prodMk continuous_const).continuousAt
  obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhds_iff.1
    (hline.preimage_mem_nhds
        (show N ∈ 𝓝 (G (0, 0)) by rwa [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, hG0]))
  set r := min ρ ε / 2 with hrdef
  have hr : 0 < r := half_pos (lt_min hρ hε)
  have hrε : r < ε := by linarith [min_le_right ρ ε]
  have hrρ : r < ρ := by linarith [min_le_left ρ ε]
  have hball : ∀ a ∈ Icc (-r) r, ((a, 0) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε := fun a ha => by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, Real.norm_eq_abs]
    exact max_lt ((abs_le.2 ha).trans_lt hrε) hε
  set φ : ℝ → ℝ := fun a => γ.heightAcross (G (a, 0)) with hφdef
  have hφc : ContinuousOn φ (Icc (-r) r) :=
    hφ.comp (continuous_id.prodMk continuous_const).continuousOn hball
  have hφi : InjOn φ (Icc (-r) r) :=
    (hinj 0 (by rwa [abs_zero])).mono fun a ha =>
      show a ∈ Ioo (-ε) ε from ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hφ0 : φ 0 = t := by rw [← hz1, ← hG0]; rfl
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hl : -r ∈ Icc (-r) r := left_mem_Icc.2 (by linarith)
  have hu : r ∈ Icc (-r) r := right_mem_Icc.2 (by linarith)
  obtain ⟨a, ha, hat⟩ : ∃ a ∈ Icc (-r) r, 1 < ((-σ : ℤˣ) : ℤ) * φ a := by
    have hcases : ((φ 0 < φ r ∧ φ (-r) < φ 0) ∨ (φ r < φ 0 ∧ φ 0 < φ (-r))) := by
      rcases le_total (φ (-r)) (φ r) with h | h
      · have hm := hφc.strictMonoOn_of_injOn_Icc (by linarith) h hφi
        exact Or.inl ⟨hm h0 hu hr, hm hl h0 (by linarith)⟩
      · have hm := hφc.strictAntiOn_of_injOn_Icc (by linarith) h hφi
        exact Or.inr ⟨hm h0 hu hr, hm hl h0 (by linarith)⟩
    rw [hφ0] at hcases
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hst ⊢ <;>
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first
          | exact ⟨r, hu, by linarith⟩
          | exact ⟨-r, hl, by linarith⟩
  have hv : ((a, 0) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) δ := Metric.ball_subset_ball hεδ (hball a ha)
  obtain ⟨hAiff, hpiff, hmiff⟩ := γ.heightAcross_iff hT (hmem _ hv).1
  refine ⟨G (a, 0), hρN ?_, S.mem_bandCurves_iff.2 ⟨σ, ?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.2 ha).trans_lt hrρ
  · rw [← hgG (a, 0) le_rfl]
    exact (hside _ hv).1.2 le_rfl
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [sideR_neg_one, hmiff]
      simp only [hφdef] at hat
      push_cast at hat
      linarith
    · rw [neg_neg, sideR_one, hpiff]
      simp only [hφdef] at hat
      push_cast at hat
      linarith
  · rw [hAiff]
    intro h
    have h' := abs_le.1 h
    simp only [hφdef] at hat
    rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at hat <;> linarith [h'.1, h'.2]

/-- The annulus `i`. -/
def annulus (γ : SuturedManifold o) (i : Fin γ.numAnnuli) : Set M :=
  γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}

theorem annulus_subset_annuli (i : Fin γ.numAnnuli) : annulus γ i ⊆ γ.annuli :=
  subset_iUnion (fun i => γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) i

theorem isCompact_annulus (i : Fin γ.numAnnuli) : IsCompact (annulus γ i) :=
  (show IsCompact {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} by
    convert (isCompact_univ (X := Circle)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) using 1
    ext p
    simp).image (γ.collar i).contMDiff.continuous

theorem isPreconnected_annulus (i : Fin γ.numAnnuli) : IsPreconnected (annulus γ i) := by
  have h : {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 := by ext p; simp
  rw [annulus, h]
  exact (isPreconnected_univ.prod isPreconnected_Icc).image _
    (γ.collar i).contMDiff.continuous.continuousOn

/-- An annulus is locally connected. -/
theorem exists_connected_nhdsWithin {i : Fin γ.numAnnuli} {y : M} (hy : y ∈ annulus γ i)
    {N : Set M} (hN : N ∈ 𝓝[annulus γ i] y) :
    ∃ N', N' ∈ 𝓝[annulus γ i] y ∧ IsPreconnected N' ∧ y ∈ N' ∧ N' ⊆ N ∩ annulus γ i := by
  obtain ⟨⟨z, t⟩, ht, rfl⟩ := hy
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  set f := γ.collar i
  have hf : IsEmbedding f := γ.collar_isEmbedding i
  have hset : {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 := by ext p; simp
  have hmap : 𝓝[annulus γ i] (f (Circle.exp θ, t)) =
      Filter.map f (𝓝[univ ×ˢ Icc (-1 : ℝ) 1] (Circle.exp θ, t)) := by
    rw [annulus, hset]
    exact (hf.map_nhdsWithin_eq _ _).symm
  rw [hmap, mem_map, nhdsWithin_prod_eq, nhdsWithin_univ, mem_prod_iff] at hN
  obtain ⟨U, hU, V, hV, hUV⟩ := hN
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
      (Circle.exp.continuous.continuousAt.preimage_mem_nhds hU)
  obtain ⟨r', hr', hrV⟩ := Metric.mem_nhdsWithin_iff.1 hV
  have hbox : (Circle.exp '' Metric.ball θ r) ×ˢ (Metric.ball t r' ∩ Icc (-1 : ℝ) 1) ∈
      𝓝[univ ×ˢ Icc (-1 : ℝ) 1] (Circle.exp θ, t) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact prod_mem_prod (isLocalHomeomorph_circleExp.isOpenMap.image_mem_nhds
      (Metric.ball_mem_nhds θ hr)) (inter_mem (mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds t hr')) self_mem_nhdsWithin)
  refine ⟨f '' ((Circle.exp '' Metric.ball θ r) ×ˢ (Metric.ball t r' ∩ Icc (-1 : ℝ) 1)),
    hmap ▸ image_mem_map hbox, ?_, mem_image_of_mem f ⟨⟨θ, Metric.mem_ball_self hr, rfl⟩,
      Metric.mem_ball_self hr', ht⟩, ?_⟩
  · exact ((((convex_ball θ r).isPreconnected).image _ Circle.exp.continuous.continuousOn).prod
      ((convex_ball t r').inter (convex_Icc _ _)).isPreconnected).image _
      f.contMDiff.continuous.continuousOn
  · rintro _ ⟨⟨z', t'⟩, ⟨⟨θ', hθ', rfl⟩, ht'⟩, rfl⟩
    exact ⟨hUV ⟨hrU hθ', hrV ⟨ht'.1, ht'.2⟩⟩, (Circle.exp θ', t'), ht'.2, rfl⟩

/-- Along a fibre over the boundary the annulus does not change. -/
theorem tube_mem_annulus_iff {i : Fin γ.numAnnuli} {x : S.Surface}
    (hx : x ∈ (𝓡∂ 2).boundary S.Surface) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {t' : ℝ}
    (ht' : t' ∈ Icc (-1 : ℝ) 1) (h : S.tube (x, t') ∈ annulus γ i) :
    S.tube (x, t) ∈ annulus γ i := by
  have hfib := S.isDecomposingTube.2.2.2.2.2.1 x hx
  set L := (fun s : ℝ => S.tube (x, s)) '' Icc (-1) 1
  have hL : IsPreconnected L := isPreconnected_Icc.image _
    (S.isOpenEmbedding_tube.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hLA : L ⊆ γ.annuli := by
    rintro _ ⟨s, hs, rfl⟩
    exact (hfib s hs).2.2.2 ((hfib t' ht').2.2.1 (annulus_subset_annuli i h))
  by_contra hne
  have hLd : L ⊆ annulus γ i ∪ ⋃ j : {j // j ≠ i}, annulus γ j.1 := fun y hy => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hLA hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hL _ _ (isCompact_annulus i).isClosed
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => (isCompact_annulus j.1).isClosed) hLd
    ⟨_, mem_image_of_mem _ ht', h⟩
    ⟨_, mem_image_of_mem _ ht, (hLd (mem_image_of_mem _ ht)).resolve_left hne⟩
  obtain ⟨⟨j, hji⟩, hj⟩ := mem_iUnion.1 hy'
  exact disjoint_left.1 (γ.collar_disjoint (Ne.symm hji)) (image_subset_range _ _ hy)
    (image_subset_range _ _ hj)

/-- Next to a boundary point of the surface the fibres sweep a neighbourhood in the boundary, over
a preconnected piece of the boundary of the surface. -/
theorem exists_box {x : S.Surface} (hx : x ∈ (𝓡∂ 2).boundary S.Surface) (t₀ : ℝ) {N : Set M}
    (hN : N ∈ 𝓝[(𝓡∂ 3).boundary M] S.tube (x, t₀)) :
    ∃ (I : Set S.Surface) (r : ℝ), 0 < r ∧ IsPreconnected I ∧ x ∈ I ∧
      I ⊆ (𝓡∂ 2).boundary S.Surface ∧ S.tube '' I ×ˢ Ioo (t₀ - r) (t₀ + r) ⊆ N ∧
      S.tube '' I ×ˢ Ioo (t₀ - r) (t₀ + r) ∈ 𝓝[(𝓡∂ 3).boundary M] S.tube (x, t₀) := by
  obtain ⟨δ, ι, κ, U, hδ, hι0, hιc, -, hιb, -, -, hU, hxU, hκ0, hκs, hκ⟩ := exists_foldedChart hx
  have hline : ∀ a ∈ Ioo (-δ) δ, ((a, 0) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) δ := fun a ha => by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, Real.norm_eq_abs]
    exact max_lt (abs_lt.2 ⟨ha.1, ha.2⟩) hδ
  have hbd : ∀ a ∈ Ioo (-δ) δ, ι (a, 0) ∈ (𝓡∂ 2).boundary S.Surface := fun a ha =>
    (hιb _ (hline a ha)).2 le_rfl
  have hcont : ContinuousOn (fun v : ℝ × ℝ => S.tube (ι (v.1, 0), v.2)) (Ioo (-δ) δ ×ˢ univ) :=
    S.isOpenEmbedding_tube.continuous.comp_continuousOn
      ((hιc.comp (continuous_fst.prodMk continuous_const).continuousOn
        fun v hv => hline _ hv.1).prodMk continuousOn_snd)
  have hpre : (fun v : ℝ × ℝ => S.tube (ι (v.1, 0), v.2)) ⁻¹' N ∈ 𝓝 ((0 : ℝ), t₀) := by
    have hopen : Ioo (-δ) δ ×ˢ (univ : Set ℝ) ∈ 𝓝 ((0 : ℝ), t₀) :=
      prod_mem_nhds (Ioo_mem_nhds (by linarith) hδ) univ_mem
    have h0 : S.tube (ι ((0 : ℝ), 0), t₀) = S.tube (x, t₀) := by
      rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, hι0]
    have hmem : ((0 : ℝ), t₀) ∈ Ioo (-δ) δ ×ˢ (univ : Set ℝ) := mem_of_mem_nhds hopen
    exact nhdsWithin_eq_nhds.2 hopen ▸ (hcont _ hmem).tendsto_nhdsWithin
      (fun v hv => (S.tube_mem_boundary_iff _).2 (hbd _ hv.1)) (h0.symm ▸ hN)
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hpre
  set ρ := min r δ
  have hρ : 0 < ρ := lt_min hr hδ
  refine ⟨(fun a => ι (a, 0)) '' Ioo (-ρ) ρ, ρ, hρ, ?_, ⟨0, ⟨by linarith, hρ⟩, hι0⟩, ?_, ?_, ?_⟩
  · refine isPreconnected_Ioo.image _ (hιc.comp
      (continuous_id.prodMk continuous_const).continuousOn fun a ha => hline a ?_)
    exact ⟨by linarith [ha.1, min_le_right r δ], by linarith [ha.2, min_le_right r δ]⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact hbd a ⟨by linarith [ha.1, min_le_right r δ], by linarith [ha.2, min_le_right r δ]⟩
  · rintro _ ⟨⟨_, t⟩, ⟨⟨a, ha, rfl⟩, ht⟩, rfl⟩
    refine hrN (show ((a, t) : ℝ × ℝ) ∈ Metric.ball _ r from ?_)
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    refine max_lt ((abs_lt.2 ⟨ha.1, ha.2⟩).trans_le (min_le_left _ _)) ?_
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left r δ]
  · have hW : U ∩ κ ⁻¹' Ioo (-ρ) ρ ∈ 𝓝 x := by
      refine inter_mem (hU.mem_nhds hxU) ((hκs.continuousOn.continuousAt
        (hU.mem_nhds hxU)).preimage_mem_nhds ?_)
      rw [hκ0]
      exact Ioo_mem_nhds (by linarith) hρ
    refine mem_of_superset (inter_mem_nhdsWithin _ (S.isOpenEmbedding_tube.isOpenMap.image_mem_nhds
      (prod_mem_nhds hW (Ioo_mem_nhds (by linarith : t₀ - ρ < t₀) (by linarith : t₀ < t₀ + ρ))))) ?_
    rintro _ ⟨hb, ⟨b, t⟩, ⟨⟨hbU, hbκ⟩, ht⟩, rfl⟩
    exact ⟨(b, t), ⟨⟨κ b, hbκ, hκ b hbU ((S.tube_mem_boundary_iff _).1 hb)⟩, ht⟩, rfl⟩

/-- An annulus is a neighbourhood in the boundary of its points off the edges. -/
theorem annulus_mem_nhdsWithin {i : Fin γ.numAnnuli} {z : Circle} {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    annulus γ i ∈ 𝓝[(𝓡∂ 3).boundary M] γ.collar i (z, t) := by
  have h := (γ.isOpenEmbedding_collarToBoundary i).isOpenMap.image_mem_nhds
    (prod_mem_nhds (univ_mem (f := 𝓝 z)) (Ioo_mem_nhds ht.1 ht.2))
  rw [nhdsWithin_eq_map_subtype_coe (γ.collar_subset i (mem_range_self _)), mem_map]
  refine mem_of_superset h ?_
  rintro _ ⟨⟨z', t'⟩, ⟨-, ht'⟩, rfl⟩
  exact ⟨(z', t'), Ioo_subset_Icc_self ht', rfl⟩

/-- A point of the annulus `i` on neither edge is inner. -/
theorem annulus_mem_nhdsWithin_of_notMem {i : Fin γ.numAnnuli} {y : M} (hy : y ∈ annulus γ i)
    (h : ∀ σ, y ∉ γ.sideR σ) : annulus γ i ∈ 𝓝[(𝓡∂ 3).boundary M] y := by
  obtain ⟨⟨z, t⟩, ht, rfl⟩ := hy
  refine annulus_mem_nhdsWithin ⟨?_, ?_⟩
  · refine lt_of_not_ge fun hle => h (-1) ((γ.collar_mem_sideR_iff _ _ _).2 ?_)
    push_cast
    linarith
  · refine lt_of_not_ge fun hle => h 1 ((γ.collar_mem_sideR_iff _ _ _).2 ?_)
    push_cast
    linarith

/-- The section of the surface by the annulus `i`. -/
def annulusSection (i : Fin γ.numAnnuli) : Set M :=
  S.tube '' {p | p.2 = 0} ∩ annulus γ i

/-- The boundary points of the surface over the component of that section at the point over `x`. -/
def traceDomain (i : Fin γ.numAnnuli) (x : S.Surface) : Set S.Surface :=
  (fun b => S.tube (b, 0)) ⁻¹' connectedComponentIn (S.annulusSection i) (S.tube (x, 0))

variable {S} {i : Fin γ.numAnnuli} {x : S.Surface}

theorem tube_zero_mem_trace {b : S.Surface} (hb : S.tube (b, 0) ∈ annulus γ i) :
    S.tube (b, 0) ∈ S.annulusSection i :=
  ⟨⟨(b, 0), rfl, rfl⟩, hb⟩

theorem exists_of_mem_trace {y : M} (hy : y ∈ S.annulusSection i) :
    ∃ b ∈ (𝓡∂ 2).boundary S.Surface, S.tube (b, 0) = y := by
  obtain ⟨⟨⟨b, t⟩, (rfl : t = 0), rfl⟩, h⟩ := hy
  exact ⟨b, (S.tube_mem_boundary_iff (b, 0)).1
    (annuli_subset_boundary (annulus_subset_annuli i h)), rfl⟩

theorem mem_annulus_of_mem_traceDomain {b : S.Surface} (hb : b ∈ S.traceDomain i x) :
    b ∈ (𝓡∂ 2).boundary S.Surface ∧ ∀ t ∈ Icc (-1 : ℝ) 1, S.tube (b, t) ∈ annulus γ i := by
  have h := connectedComponentIn_subset (S.annulusSection i) _ hb
  obtain ⟨b', hb', he⟩ := exists_of_mem_trace h
  obtain rfl : b' = b := congrArg Prod.fst (S.injective_tube he)
  exact ⟨hb', fun t ht => S.tube_mem_annulus_iff hb' ht (by norm_num) h.2⟩

theorem isPreconnected_traceDomain : IsPreconnected (S.traceDomain i x) := by
  have he : IsEmbedding fun b : S.Surface => S.tube (b, (0 : ℝ)) :=
    S.isOpenEmbedding_tube.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  refine he.isInducing.isPreconnected_image.1 ?_
  rw [traceDomain, image_preimage_eq_of_subset fun y hy => ?_]
  · exact isPreconnected_connectedComponentIn
  · obtain ⟨b, -, hb⟩ := exists_of_mem_trace (connectedComponentIn_subset _ _ hy)
    exact ⟨b, hb⟩

theorem subset_traceDomain {I : Set S.Surface} (hI : IsPreconnected I) {b : S.Surface} (hb : b ∈ I)
    (hbx : b ∈ S.traceDomain i x) (hIA : ∀ b' ∈ I, S.tube (b', 0) ∈ annulus γ i) :
    I ⊆ S.traceDomain i x := by
  intro b' hb'
  show S.tube (b', 0) ∈ connectedComponentIn (S.annulusSection i) (S.tube (x, 0))
  rw [connectedComponentIn_eq (show S.tube (b, 0) ∈ _ from hbx)]
  exact (hI.image _ (S.isOpenEmbedding_tube.continuous.comp
    (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ hb) (image_subset_iff.2 fun c hc => tube_zero_mem_trace (hIA c hc))
    (mem_image_of_mem _ hb')

theorem isClosed_connectedComponentIn_trace (hx : S.tube (x, 0) ∈ annulus γ i) :
    IsClosed (connectedComponentIn (S.annulusSection i) (S.tube (x, 0))) := by
  refine isClosed_of_closure_subset fun y hy =>
    (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn (tube_zero_mem_trace hx)))
      (closure_minimal (connectedComponentIn_subset _ _) ?_) hy
  have h : S.tube '' {p | p.2 = 0} = S.tube '' univ ×ˢ {(0 : ℝ)} := by
    congr 1
    ext p
    simp
  rw [annulusSection, h]
  exact ((isCompact_univ.prod isCompact_singleton).image
    S.isOpenEmbedding_tube.continuous).isClosed.inter (isCompact_annulus i).isClosed

theorem tube_notMem_trace_component {b : S.Surface} {t : ℝ} (ht : t ≠ 0) {y : M} :
    S.tube (b, t) ∉ connectedComponentIn (S.annulusSection i) y := fun h => by
  obtain ⟨b', -, he⟩ := exists_of_mem_trace (connectedComponentIn_subset _ _ h)
  exact ht (congrArg Prod.snd (S.injective_tube he)).symm

/-- A suture-like circle avoids both edges and has on either side the component of the edge
there. -/
theorem sides_of_isSutureLikeCircle (hxA : S.tube (x, 0) ∈ annulus γ i)
    (hC : IsSutureLikeCircle γ S.tube i
        (connectedComponentIn (S.annulusSection i) (S.tube (x, 0)))) :
    (∀ z (s : ℤˣ), γ.collar i (z, ((s : ℤ) : ℝ)) ∉
        connectedComponentIn (S.annulusSection i) (S.tube (x, 0))) ∧
      (∀ s : ℤˣ, γ.collar i (1, -((s : ℤ) : ℝ)) ∉ connectedComponentIn
        (annulus γ i \ connectedComponentIn (S.annulusSection i) (S.tube (x, 0)))
        (γ.collar i (1, ((s : ℤ) : ℝ)))) ∧
      ∀ (s : ℤˣ), ∀ b ∈ S.traceDomain i x, ∀ t ∈ Ioc (0 : ℝ) 1,
        S.tube (b, ((s : ℤ) : ℝ) * t) ∈ connectedComponentIn
          (annulus γ i \ connectedComponentIn (S.annulusSection i) (S.tube (x, 0)))
          (γ.collar i (1, ((s : ℤ) : ℝ))) := by
  set C := connectedComponentIn (S.annulusSection i) (S.tube (x, 0))
  set A := annulus γ i
  obtain ⟨-, hsep, hpos⟩ := hC
  have hmem : ∀ (z : Circle) (s : ℤˣ), γ.collar i (z, ((s : ℤ) : ℝ)) ∈ A := fun z s =>
    ⟨(z, ((s : ℤ) : ℝ)), by rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num, rfl⟩
  have htopC : ∀ z, γ.collar i (z, 1) ∉ C := fun z hz => by
    obtain ⟨b, -, hb⟩ := exists_of_mem_trace (connectedComponentIn_subset _ _ hz)
    obtain ⟨ε, hε, hε'⟩ := hpos b z (by rw [hb]; exact hz)
    have := hε' (ε / 2) ⟨half_pos hε, half_lt_self hε⟩
    rw [connectedComponentIn_eq_empty fun h => h.2 hz] at this
    exact this
  have hbotC : ∀ z, γ.collar i (z, -1) ∉ C := fun z hz => by
    obtain ⟨b, hbb, hb⟩ := exists_of_mem_trace (connectedComponentIn_subset _ _ hz)
    obtain ⟨ε, hε, hε'⟩ := hpos b 1 (by rw [hb]; exact hz)
    set t := min (ε / 2) 1
    have ht : t ∈ Ioo 0 ε :=
      ⟨lt_min (half_pos hε) one_pos, (min_le_left _ _).trans_lt (half_lt_self hε)⟩
    have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], min_le_right _ _⟩
    obtain ⟨⟨z', t'⟩, ht', he⟩ := S.tube_mem_annulus_iff hbb ht1
        (by norm_num : (0:ℝ) ∈ Icc (-1:ℝ) 1)
      (hb ▸ (connectedComponentIn_subset (S.annulusSection i) _ hz).2)
    have hR : γ.collar i (z', t') ∈ γ.rMinus := by
      rw [he, (S.isDecomposingTube.2.2.2.2.2.1 b hbb t ht1).2.1, hb, γ.mem_rMinus_iff]
    obtain rfl : t' = -1 := le_antisymm ((γ.mem_rMinus_iff i _).1 hR) ht'.1
    exact hsep 1 z' (he ▸ hε' t ht)
  have hedgeC : ∀ z (s : ℤˣ), γ.collar i (z, ((s : ℤ) : ℝ)) ∉ C := fun z s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using htopC z
    · simpa using hbotC z
  set V : ℤˣ → Set M := fun s => connectedComponentIn (A \ C) (γ.collar i (1, ((s : ℤ) : ℝ)))
  have hVne : ∀ s : ℤˣ, γ.collar i (1, -((s : ℤ) : ℝ)) ∉ V s := fun s h => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [V, Units.val_one, Int.cast_one] at h
      exact hsep 1 1 h
    · simp only [V, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_neg] at h
      have h' := mem_connectedComponentIn (show γ.collar i (1, -1) ∈ A \ C from
        ⟨by simpa using hmem 1 (-1), hbotC 1⟩)
      rw [connectedComponentIn_eq h] at h'
      exact hsep 1 1 h'
  -- a fibre half off the circle stays in one component
  have hhalf : ∀ (s : ℤˣ), ∀ b ∈ S.traceDomain i x, ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ t' ∈ Ioc (0 : ℝ) 1, S.tube (b, ((s : ℤ) : ℝ) * t') ∈ V s →
        S.tube (b, ((s : ℤ) : ℝ) * t) ∈ V s := by
    intro s b hb t ht t' ht' h'
    show _ ∈ connectedComponentIn _ _
    rw [connectedComponentIn_eq h']
    refine (isPreconnected_Ioc.image (fun u : ℝ => S.tube (b, ((s : ℤ) : ℝ) * u))
      (S.isOpenEmbedding_tube.continuous.comp (continuous_const.prodMk
        (continuous_const.mul continuous_id))).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ht') (show _ ⊆ A \ C from image_subset_iff.2 fun u hu => ⟨?_, ?_⟩)
      (mem_image_of_mem _ ht)
    · refine (mem_annulus_of_mem_traceDomain hb).2 _ ?_
      rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num <;>
        constructor <;> linarith [hu.1, hu.2]
    · refine tube_notMem_trace_component (mul_ne_zero ?_ hu.1.ne')
      rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
  have hup : ∀ b ∈ S.traceDomain i x, ∀ t ∈ Ioc (0 : ℝ) 1, S.tube (b, t) ∈ V 1 := by
    intro b hb t ht
    obtain ⟨ε, hε, hε'⟩ := hpos b 1 hb
    have h := hε' (min (ε / 2) 1)
      ⟨lt_min (half_pos hε) one_pos, (min_le_left _ _).trans_lt (half_lt_self hε)⟩
    have := hhalf 1 b hb t ht (min (ε / 2) 1) ⟨lt_min (half_pos hε) one_pos, min_le_right _ _⟩
      (show _ ∈ connectedComponentIn (A \ C) _ by simpa [annulus, A] using h)
    simpa using this
  refine ⟨hedgeC, hVne, fun s => ?_⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · intro b hb t ht
    simpa [V] using hup b hb t ht
  -- the lower component reaches the circle
  set W := V (-1) with hWdef
  have hWsub : W ⊆ A \ C := connectedComponentIn_subset _ _
  have hbot : γ.collar i (1, (((-1 : ℤˣ) : ℤ) : ℝ)) ∈ W :=
    mem_connectedComponentIn (show _ ∈ A \ C from ⟨hmem 1 (-1), hedgeC 1 (-1)⟩)
  have hCcl : IsClosed C := isClosed_connectedComponentIn_trace hxA
  have hWo : ∀ y ∈ W, W ∈ 𝓝[A] y := fun y hy => by
    obtain ⟨N', hN', hN'p, hyN', hN'sub⟩ := exists_connected_nhdsWithin (hWsub hy).1
      (mem_nhdsWithin_of_mem_nhds (hCcl.isOpen_compl.mem_nhds (hWsub hy).2))
    refine mem_of_superset hN' ?_
    rw [show W = connectedComponentIn (A \ C) y from connectedComponentIn_eq hy]
    exact hN'p.subset_connectedComponentIn hyN' fun w hw => ⟨(hN'sub hw).2, (hN'sub hw).1⟩
  obtain ⟨c, hcC, hcW⟩ : (C ∩ closure W).Nonempty := by
    by_contra hne
    have hclosed : closure W ⊆ W := fun y hy =>
      (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure hbot) (show closure W ⊆ A \ C from fun w hw =>
          ⟨closure_minimal (hWsub.trans sdiff_subset) (isCompact_annulus i).isClosed hw,
            fun h => hne ⟨w, h, hw⟩⟩) hy
    have hdiff : IsClosed (A \ W) := isClosed_of_closure_subset fun y hy => by
      refine ⟨closure_minimal sdiff_subset (isCompact_annulus i).isClosed hy, fun hyW => ?_⟩
      obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hWo y hyW)
      obtain ⟨w, hw, hwA, hwW⟩ := mem_closure_iff_nhds.1 hy O hO
      exact hwW (hOs ⟨hw, hwA⟩)
    obtain ⟨y, -, hy, -, hy'⟩ := isPreconnected_closed_iff.1
        (isPreconnected_annulus i : IsPreconnected A)
      W (A \ W) (isClosed_of_closure_subset hclosed) hdiff
      (fun y hy => (em (y ∈ W)).imp id fun h => ⟨hy, h⟩) ⟨_, (hWsub hbot).1, hbot⟩
      ⟨γ.collar i (1, 1), by simpa using hmem 1 1, by simpa using hmem 1 1,
          fun h => hVne (-1) (by simpa [hWdef] using h)⟩
    exact hy' hy
  obtain ⟨b₀, hb₀, rfl⟩ := exists_of_mem_trace (connectedComponentIn_subset _ _ hcC)
  have hAn : A ∈ 𝓝[(𝓡∂ 3).boundary M] S.tube (b₀, 0) := by
    have hc := (connectedComponentIn_subset _ _ hcC).2
    refine annulus_mem_nhdsWithin_of_notMem hc fun τ hτ => ?_
    obtain ⟨⟨z, t⟩, ht, he⟩ := hc
    rw [← he, collar_mem_sideR_iff] at hτ
    refine hedgeC z τ ?_
    rw [show ((τ : ℤ) : ℝ) = t by
      rcases Int.units_eq_one_or τ with rfl | rfl <;> push_cast at hτ ⊢ <;>
        linarith [ht.1, ht.2], he]
    exact hcC
  obtain ⟨I, r, hr, hIp, hbI, hIb, hIA, hIn⟩ := S.exists_box hb₀ 0 hAn
  have hIK : I ⊆ S.traceDomain i x := subset_traceDomain hIp hbI hcC fun b' hb' =>
    hIA ⟨(b', 0), ⟨hb', by constructor <;> linarith⟩, rfl⟩
  obtain ⟨w, hwN, hwW⟩ := mem_closure_iff_nhdsWithin_neBot.1 hcW |>.nonempty_of_mem
    (show S.tube '' (I ×ˢ Ioo (-(min r 1)) (min r 1)) ∩ W ∈ 𝓝[W] S.tube (b₀, 0) from by
      refine inter_mem ?_ self_mem_nhdsWithin
      have hsub : W ⊆ (𝓡∂ 3).boundary M :=
        (hWsub.trans sdiff_subset).trans ((annulus_subset_annuli i).trans annuli_subset_boundary)
      refine nhdsWithin_mono _ hsub ?_
      obtain ⟨I', r', hr', -, hb', hI'b, hsub', hn'⟩ := S.exists_box hb₀ 0
        (inter_mem hIn (mem_nhdsWithin_of_mem_nhds (S.isOpenEmbedding_tube.isOpenMap.image_mem_nhds
          (prod_mem_nhds univ_mem (Ioo_mem_nhds (neg_lt_zero.2 (lt_min hr one_pos))
            (lt_min hr one_pos))))))
      refine mem_of_superset hn' ?_
      rintro v hv
      obtain ⟨⟨p, ⟨hp1, -⟩, rfl⟩, q, ⟨-, hq2⟩, he⟩ := hsub' hv
      exact ⟨p, ⟨hp1, (S.injective_tube he ▸ hq2)⟩, rfl⟩)
  obtain ⟨⟨b', t⟩, ⟨hb', ht⟩, rfl⟩ := hwN
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hb'W : S.tube (b', -1) ∈ W := by
      have h := hhalf (-1) b' (hIK hb') 1 ⟨one_pos, le_rfl⟩ (-t)
        ⟨by linarith, by linarith [ht.1, min_le_right r 1]⟩ (by simpa [W] using hwW)
      simpa [W] using h
    intro b hb u hu
    refine hhalf (-1) b hb u hu 1 ⟨one_pos, le_rfl⟩ ?_
    have hstrip : (fun b : S.Surface => S.tube (b, -1)) '' S.traceDomain i x ⊆ A \ C := by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨(mem_annulus_of_mem_traceDomain hb).2 _ (by norm_num),
        tube_notMem_trace_component (by norm_num)⟩
    have := ((isPreconnected_traceDomain (i := i) (x := x)).image
      (fun b : S.Surface => S.tube (b, -1)) (S.isOpenEmbedding_tube.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (hIK hb')) hstrip (mem_image_of_mem _ hb)
    rw [← connectedComponentIn_eq hb'W] at this
    simpa [W, V] using this
  · exact absurd (hIK hb') (fun h => (hWsub hwW).2 h)
  · have h1 := hup b' (hIK hb') t ⟨hgt, by linarith [ht.2, min_le_right r 1]⟩
    refine absurd ?_ (hVne 1)
    have h' := mem_connectedComponentIn (show γ.collar i (1, -1) ∈ A \ C from
      ⟨by simpa using hmem 1 (-1), hbotC 1⟩)
    have e1 : W = connectedComponentIn (A \ C) (γ.collar i (1, -1)) := by simp [W, V]
    rw [e1] at hwW
    rw [connectedComponentIn_eq hwW, ← connectedComponentIn_eq h1] at h'
    simpa [V] using h'

variable (S)

theorem tube_fibre_sideR {b : S.Surface} (hb : b ∈ (𝓡∂ 2).boundary S.Surface) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (σ : ℤˣ) :
    S.tube (b, t) ∈ γ.sideR σ ↔ S.tube (b, 0) ∈ γ.sideR σ := by
  have h := S.isDecomposingTube.2.2.2.2.2.1 b hb t ht
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [sideR_one]
    exact h.1
  · rw [sideR_neg_one]
    exact h.2.1

/-- **Pieces are adjacent to both parts.** -/
theorem inter_closure_part_nonempty (hT : γ.tori = ∅) {Q : Set M} (hQ : Q ⊆ S.bandCore)
    (hQc : IsClosed Q) (hQo : IsClosed (S.bandCore \ Q)) (hne : Q.Nonempty) (σ : ℤˣ) :
    (Q ∩ closure (S.part σ \ S.bandCore)).Nonempty := by
  by_contra hcon
  have hcl : ∀ y ∈ Q, y ∉ closure (S.part σ \ S.bandCore) := fun y hy h => hcon ⟨y, hy, h⟩
  -- connected sets of the core that meet the piece stay in it
  have hstay : ∀ T, IsPreconnected T → T ⊆ S.bandCore → (T ∩ Q).Nonempty → T ⊆ Q := by
    intro T hT' hTs hTQ y hy
    by_contra hyQ
    obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1 hT' Q (S.bandCore \ Q) hQc hQo
      (fun z hz => (em (z ∈ Q)).imp id fun h => ⟨hTs hz, h⟩) hTQ ⟨y, hy, hTs hy, hyQ⟩
    exact hw'.2 hw
  have hJ : ∀ y ∈ Q, y ∉ S.bandCurves := fun y hy hyJ => by
    obtain ⟨z, hzN, hzJ, hzA⟩ := mem_closure_iff.1 (S.bandCurves_subset_closure hT hyJ) _
      hQo.isOpen_compl fun h => h.2 hy
    exact hcl z (by_contra fun h => hzN ⟨Or.inr hzJ, h⟩)
      (S.mem_closure_part_of_mem_bandCurves hT hzJ hzA σ)
  have hside : ∀ y ∈ Q, y ∉ S.side σ := fun y hy h => hcl y hy (S.side_subset_closure_part σ h)
  have hAQ : ∀ y ∈ Q, y ∈ γ.annuli ∧ y ∈ S.cut := fun y hy => (hQ hy).resolve_right (hJ y hy)
  -- the piece misses the edge on its side
  have hedge : ∀ y ∈ Q, y ∉ γ.sideR σ := by
    intro y hy hyR
    have hn : y ∉ S.side (-σ) := fun h =>
      hJ y hy (S.mem_bandCurves_iff.2 ⟨-σ, h, by rwa [neg_neg]⟩)
    have hs : y ∉ S.side 1 ∧ y ∉ S.side (-1) := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact ⟨hside y hy, hn⟩
      · exact ⟨by simpa using hn, hside y hy⟩
    obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 (hAQ y hy).1
    have hc : Continuous fun δ : ℝ => γ.collar i (z, t + ((σ : ℤ) : ℝ) * δ) :=
      (γ.collar i).contMDiff.continuous.comp (continuous_const.prodMk
        (continuous_const.add (continuous_const.mul continuous_id)))
    have hc0 : γ.collar i (z, t + ((σ : ℤ) : ℝ) * 0) = γ.collar i (z, t) := by simp
    have h1 : 1 ≤ ((σ : ℤ) : ℝ) * t := (γ.collar_mem_sideR_iff σ i (z, t)).1 hyR
    have hN : S.cut ∩ (S.side 1 ∪ S.side (-1))ᶜ ∈ 𝓝 (γ.collar i (z, t)) :=
      inter_mem (S.cut_mem_nhds (hAQ _ hy).2 hs.1 hs.2)
        (((S.isCompact_side 1).isClosed.union
            (S.isCompact_side (-1)).isClosed).isOpen_compl.mem_nhds
          fun h => h.elim hs.1 hs.2)
    refine hcl _ hy ?_
    rw [← hc0]
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds
      (hc0.symm ▸ hN : S.cut ∩ (S.side 1 ∪ S.side (-1))ᶜ ∈ 𝓝 _)), self_mem_nhdsWithin]
      with δ ⟨hδc, hδs⟩ (hδ : (0 : ℝ) < δ)
    have h2 : 1 < ((σ : ℤ) : ℝ) * (t + ((σ : ℤ) : ℝ) * δ) := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at h1 ⊢ <;> linarith
    refine ⟨Or.inl ⟨(γ.collar_mem_sideR_iff σ i _).2 h2.le, hδc⟩, ?_⟩
    rintro (⟨hA, -⟩ | h)
    · obtain ⟨j, ⟨z', t'⟩, ht', he⟩ := mem_iUnion.1 hA
      obtain rfl : j = i := by
        by_contra hne'
        exact disjoint_left.1 (γ.collar_disjoint hne') ⟨_, rfl⟩ ⟨_, he.symm⟩
      have he' : t' = t + ((σ : ℤ) : ℝ) * δ :=
        congrArg Prod.snd ((γ.collar_isEmbedding j).injective he)
      rw [← he'] at h2
      rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at h2 <;>
        linarith [ht'.1, ht'.2]
    · obtain ⟨τ, h', -⟩ := S.mem_bandCurves_iff.1 h
      rcases Int.units_eq_one_or τ with rfl | rfl
      exacts [hδs (Or.inl h'), hδs (Or.inr h')]
  obtain ⟨q, hq⟩ := hne
  obtain ⟨i, hqi⟩ := mem_iUnion.1 (hAQ q hq).1
  change q ∈ annulus γ i at hqi
  set A := annulus γ i with hAdef
  have hAcut : A ∩ S.cut ⊆ S.bandCore := fun y hy => Or.inl ⟨annulus_subset_annuli i hy.1, hy.2⟩
  set Q₀ := connectedComponentIn (A ∩ S.cut) q
  have hq₀ : q ∈ Q₀ := mem_connectedComponentIn ⟨hqi, (hAQ q hq).2⟩
  have hQ₀A : Q₀ ⊆ A ∩ S.cut := connectedComponentIn_subset _ _
  have hQ₀Q : Q₀ ⊆ Q :=
    hstay _ isPreconnected_connectedComponentIn (hQ₀A.trans hAcut) ⟨q, hq₀, hq⟩
  have hgrow : ∀ T, IsPreconnected T → T ⊆ A ∩ S.cut → (T ∩ Q₀).Nonempty → T ⊆ Q₀ :=
    fun T hT' hTs ⟨y, hyT, hy⟩ => by
      rw [show Q₀ = connectedComponentIn (A ∩ S.cut) y from connectedComponentIn_eq hy]
      exact hT'.subset_connectedComponentIn hyT hTs
  have hQ₀cl : IsClosed Q₀ := isClosed_of_closure_subset fun y hy =>
    (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure hq₀) (closure_minimal hQ₀A
        ((isCompact_annulus i).isClosed.inter S.isClosed_cut)) hy
  set s : ℝ := ((σ : ℤ) : ℝ) with hs
  have hs1 : s = 1 ∨ s = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [s]
  have hsIcc : ∀ u ∈ Icc (0 : ℝ) 1, s * u ∈ Icc (-1 : ℝ) 1 := fun u hu => by
    rcases hs1 with h | h <;> rw [h] <;> constructor <;> linarith [hu.1, hu.2]
  have hcutout : ∀ t : ℝ, 1 ≤ s * t → ∀ b, S.tube (b, t) ∈ S.cut := fun t h b =>
    S.tube_mem_cut_iff.2 fun h' => by
      rcases hs1 with hs' | hs' <;> rw [hs'] at h <;> linarith [h'.1, h'.2]
  -- every side point of the piece lies next to a circle
  have hcirc : ∀ y ∈ Q₀, ∀ τ, y ∈ S.side τ → ∃ x ∈ (𝓡∂ 2).boundary S.Surface,
      S.tube (x, s) = y ∧ S.tube (x, 0) ∈ A ∧
        IsSutureLikeCircle γ S.tube i
            (connectedComponentIn (S.annulusSection i) (S.tube (x, 0))) := by
    intro y hy τ hyτ
    have hτ : τ = -σ := Int.units_ne_iff_eq_neg.1 fun h => hside y (hQ₀Q hy) (h ▸ hyτ)
    subst hτ
    obtain ⟨x, rfl⟩ := S.mem_side_iff.1 hyτ
    have hxs : (-((((-σ : ℤˣ) : ℤ)) : ℝ)) = s := by simp [s]
    rw [hxs] at hy hyτ ⊢
    have hxb : x ∈ (𝓡∂ 2).boundary S.Surface := (S.tube_mem_boundary_iff (x, s)).1
      (annuli_subset_boundary (annulus_subset_annuli i (hQ₀A hy).1))
    have hsI : s ∈ Icc (-1 : ℝ) 1 := by simpa using hsIcc 1 ⟨zero_le_one, le_rfl⟩
    have hx0 : S.tube (x, 0) ∈ A :=
      S.tube_mem_annulus_iff hxb (by norm_num) hsI (hQ₀A hy).1
    refine ⟨x, hxb, rfl, hx0,
      (S.isDecomposingTube.2.2.2.2.2.2 i _ (tube_zero_mem_trace hx0)).resolve_left ?_⟩
    rintro ⟨⟨e, z, z', he0, he1⟩, -⟩
    obtain ⟨p, hp, hpe⟩ : ∃ p ∈ connectedComponentIn (S.annulusSection i) (S.tube (x, 0)),
        p ∈ γ.sideR σ := by
      rcases Int.units_eq_one_or σ with h | h
      · exact ⟨e 1, (e 1).2, by rw [he1, collar_mem_sideR_iff, h]; norm_num⟩
      · exact ⟨e 0, (e 0).2, by rw [he0, collar_mem_sideR_iff, h]; norm_num⟩
    obtain ⟨b, hb, rfl⟩ := exists_of_mem_trace (connectedComponentIn_subset _ _ hp)
    have hsub : (fun b : S.Surface => S.tube (b, s)) '' S.traceDomain i x ⊆ Q₀ := by
      refine hgrow _ ((isPreconnected_traceDomain).image _ (S.isOpenEmbedding_tube.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn) ?_
        ⟨_, mem_image_of_mem _ (mem_connectedComponentIn (tube_zero_mem_trace hx0)), hy⟩
      rintro _ ⟨b', hb', rfl⟩
      exact ⟨(mem_annulus_of_mem_traceDomain hb').2 s hsI,
        hcutout s (by rcases hs1 with h | h <;> rw [h] <;> norm_num) b'⟩
    exact hedge _ (hQ₀Q (hsub (mem_image_of_mem _ hp)))
      ((S.tube_fibre_sideR hb hsI σ).2 hpe)
  -- points of the piece off the copies are inner points of it
  have hinner : ∀ y ∈ Q₀, y ∉ S.side 1 → y ∉ S.side (-1) → Q₀ ∈ 𝓝[A] y := by
    intro y hy h1 h2
    obtain ⟨N, hN, hNp, hyN, hNs⟩ := exists_connected_nhdsWithin (hQ₀A hy).1
      (mem_nhdsWithin_of_mem_nhds (S.cut_mem_nhds (hQ₀A hy).2 h1 h2))
    exact mem_of_superset hN (hgrow N hNp (fun w hw => ⟨(hNs hw).2, (hNs hw).1⟩) ⟨y, hyN, hy⟩)
  have hedgeA : γ.collar i (1, s) ∈ A :=
    ⟨(1, s), by rcases hs1 with h | h <;> rw [h] <;> norm_num, rfl⟩
  have hedgeR : γ.collar i (1, s) ∈ γ.sideR σ := by
    rw [collar_mem_sideR_iff]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [s]
  -- a closed set that is open in a connected set and meets it contains it
  have hclopen : ∀ {T U : Set M}, IsPreconnected T → T ⊆ A → IsClosed U →
      (∀ y ∈ T ∩ U, U ∈ 𝓝[A] y) → (T ∩ U).Nonempty → T ⊆ U := by
    intro T U hT' hTA hU hnb hTU y hy
    by_contra hyU
    obtain ⟨w, hwT, hw⟩ := isPreconnected_closed_iff.1 hT' U (closure (A \ U)) hU isClosed_closure
      (fun z hz => (em (z ∈ U)).imp id fun h => subset_closure ⟨hTA hz, h⟩) hTU
      ⟨y, hy, subset_closure ⟨hTA hy, hyU⟩⟩
    obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hnb w ⟨hwT, hw.1⟩)
    obtain ⟨z, hz, hzA, hzU⟩ := mem_closure_iff_nhds.1 hw.2 O hO
    exact hzU (hOs ⟨hz, hzA⟩)
  by_cases hno : ∀ y ∈ Q₀, y ∉ S.side 1 ∧ y ∉ S.side (-1)
  · exact hedge _ (hQ₀Q (hclopen (isPreconnected_annulus i) subset_rfl hQ₀cl
      (fun y hy => hinner y hy.2 (hno y hy.2).1 (hno y hy.2).2) ⟨q, hqi, hq₀⟩ hedgeA)) hedgeR
  obtain ⟨y₀, hy₀, hy₀s⟩ : ∃ y ∈ Q₀, ∃ τ, y ∈ S.side τ := by
    by_contra h
    exact hno fun y hy => ⟨fun h' => h ⟨y, hy, 1, h'⟩, fun h' => h ⟨y, hy, -1, h'⟩⟩
  obtain ⟨x₀, -, rfl, hx₀, hC₀⟩ := hcirc y₀ hy₀ _ hy₀s.choose_spec
  set C := fun x => connectedComponentIn (S.annulusSection i) (S.tube (x, (0 : ℝ)))
  set V := fun (x : S.Surface) (τ : ℤˣ) =>
    connectedComponentIn (A \ C x) (γ.collar i (1, ((τ : ℤ) : ℝ)))
  -- there is only one circle next to the piece
  have hlink : ∀ x x', S.tube (x, s) ∈ Q₀ → S.tube (x', s) ∈ Q₀ → S.tube (x, 0) ∈ A →
      S.tube (x', 0) ∈ A → IsSutureLikeCircle γ S.tube i (C x) → C x' ≠ C x → C x' ⊆ V x σ := by
    intro x x' hx hx' hxA hx'A hC hne
    obtain ⟨-, -, hV⟩ := sides_of_isSutureLikeCircle hxA hC
    have h1 : S.tube (x, s) ∈ V x σ := by
      simpa [V] using hV σ x (mem_connectedComponentIn (tube_zero_mem_trace hxA)) 1
        ⟨one_pos, le_rfl⟩
    set F := (fun u : ℝ => S.tube (x', s * u)) '' Icc 0 1
    have hFp : IsPreconnected F := isPreconnected_Icc.image _
      (S.isOpenEmbedding_tube.continuous.comp
        (continuous_const.prodMk (continuous_const.mul continuous_id))).continuousOn
    have hd : Disjoint (C x') (C x) := disjoint_left.2 fun w hw hw' =>
      hne ((connectedComponentIn_eq hw).trans (connectedComponentIn_eq hw').symm)
    have hx'C : S.tube (x', 0) ∈ C x' := mem_connectedComponentIn (tube_zero_mem_trace hx'A)
    have hp : IsPreconnected (Q₀ ∪ (F ∪ C x')) := by
      refine isPreconnected_connectedComponentIn.union (S.tube (x', s)) hx'
        (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩) ?_
      exact hFp.union (S.tube (x', 0)) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hx'C
        isPreconnected_connectedComponentIn
    have hs0 : s ≠ 0 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
    have hsub : Q₀ ∪ (F ∪ C x') ⊆ A \ C x := by
      rintro w (hw | ⟨u, hu, rfl⟩ | hw)
      · refine ⟨(hQ₀A hw).1, fun h => ?_⟩
        obtain ⟨b, -, rfl⟩ := exists_of_mem_trace (connectedComponentIn_subset _ _ h)
        exact S.tube_mem_cut_iff.1 (hQ₀A hw).2 (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
      · refine ⟨(mem_annulus_of_mem_traceDomain hx'C).2 _ (hsIcc u hu), fun h => ?_⟩
        rcases eq_or_ne u 0 with rfl | hu0
        · simp only [mul_zero] at h
          exact disjoint_left.1 hd hx'C h
        · exact tube_notMem_trace_component (mul_ne_zero hs0 hu0) h
      · exact ⟨(connectedComponentIn_subset _ _ hw).2, fun h => disjoint_left.1 hd hw h⟩
    show C x' ⊆ connectedComponentIn _ _
    rw [connectedComponentIn_eq h1]
    exact (subset_union_right.trans subset_union_right).trans
      (hp.subset_connectedComponentIn (Or.inl hx) hsub)
  have hunique : ∀ x', S.tube (x', s) ∈ Q₀ → S.tube (x', 0) ∈ A →
      IsSutureLikeCircle γ S.tube i (C x') → C x' = C x₀ := by
    intro x' hx' hx'A hC'
    by_contra hne
    have hsub := hlink x₀ x' hy₀ hx' hx₀ hx'A hC₀ hne
    have hsub' := hlink x' x₀ hx' hy₀ hx'A hx₀ hC' (Ne.symm hne)
    obtain ⟨he, hV', hhalf'⟩ := sides_of_isSutureLikeCircle hx'A hC'
    obtain ⟨he₀, hV₀, -⟩ := sides_of_isSutureLikeCircle hx₀ hC₀
    have hend : γ.collar i (1, -s) ∈ A :=
      ⟨(1, -s), by rcases hs1 with h | h <;> rw [h] <;> norm_num, rfl⟩
    have hsn : -s = (((-σ : ℤˣ) : ℤ) : ℝ) := by simp [s]
    -- the far component beyond `x'` avoids the circle at `x₀`
    have hWsub : V x' (-σ) ⊆ A \ C x₀ := fun w hw => by
      refine ⟨(connectedComponentIn_subset _ _ hw).1, fun h => hV' σ ?_⟩
      have h1 := hsub' h
      have h2 := mem_connectedComponentIn
        (show γ.collar i (1, -s) ∈ A \ C x' from ⟨hend, by rw [hsn]; exact he 1 (-σ)⟩)
      rw [connectedComponentIn_eq h1]
      simp only [V] at hw
      rw [← connectedComponentIn_eq hw, ← hsn]
      exact h2
    have hx'V : S.tube (x', 0) ∈ closure (V x' (-σ)) := by
      refine mem_closure_of_tendsto (f := fun u : ℝ => S.tube (x', -s * u)) (b := 𝓝[>] (0 : ℝ))
        (((S.isOpenEmbedding_tube.continuous.comp (continuous_const.prodMk
          (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp)).mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [Ioc_mem_nhdsGT one_pos] with u hu
      simpa [V, ← hsn] using
        hhalf' (-σ) x' (mem_connectedComponentIn (tube_zero_mem_trace hx'A)) u hu
    have hx'mem : S.tube (x', 0) ∈ V x₀ σ :=
      hsub (mem_connectedComponentIn (tube_zero_mem_trace hx'A))
    obtain ⟨N, hN, hNp, hxN, hNs⟩ := exists_connected_nhdsWithin hx'A
      (mem_nhdsWithin_of_mem_nhds ((isClosed_connectedComponentIn_trace hx₀).isOpen_compl.mem_nhds
        (connectedComponentIn_subset _ _ hx'mem).2))
    obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
    obtain ⟨w, hwO, hwV⟩ := mem_closure_iff_nhds.1 hx'V O hO
    have hwN : w ∈ N := hOs ⟨hwO, (hWsub hwV).1⟩
    have h3 : w ∈ V x₀ σ := by
      show w ∈ connectedComponentIn _ _
      rw [connectedComponentIn_eq hx'mem]
      exact hNp.subset_connectedComponentIn hxN
        (show N ⊆ A \ C x₀ from fun v hv => ⟨(hNs hv).2, (hNs hv).1⟩) hwN
    have h4 := (isPreconnected_connectedComponentIn (F := A \ C x')
      (x := γ.collar i (1, (((-σ : ℤˣ) : ℤ) : ℝ)))).subset_connectedComponentIn
      (mem_connectedComponentIn ⟨hsn ▸ hend, he 1 (-σ)⟩) hWsub hwV
    refine hV₀ σ ?_
    rw [connectedComponentIn_eq h3, ← connectedComponentIn_eq h4, hsn]
    exact mem_connectedComponentIn ⟨hsn ▸ hend, he₀ 1 (-σ)⟩
  -- the piece with the half strip along its circle fills the component of the edge
  obtain ⟨he, -, hhalf⟩ := sides_of_isSutureLikeCircle hx₀ hC₀
  set K := S.traceDomain i x₀
  set U := Q₀ ∪ S.tube '' K ×ˢ ((fun u => s * u) '' Icc 0 1)
  have hKc : IsCompact K := ((isClosed_connectedComponentIn_trace hx₀).preimage
    (S.isOpenEmbedding_tube.continuous.comp (continuous_id.prodMk continuous_const))).isCompact
  have hUc : IsClosed U := hQ₀cl.union (((hKc.prod (isCompact_Icc.image
    (continuous_const.mul continuous_id))).image S.isOpenEmbedding_tube.continuous).isClosed)
  have hcopy : ∀ b ∈ K, S.tube (b, s) ∈ Q₀ := fun b hb => by
    refine hgrow ((fun c : S.Surface => S.tube (c, s)) '' K)
      ((isPreconnected_traceDomain).image _ (S.isOpenEmbedding_tube.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn) ?_
      ⟨_, mem_image_of_mem _ (mem_connectedComponentIn (tube_zero_mem_trace hx₀)), hy₀⟩
      (mem_image_of_mem _ hb)
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨(mem_annulus_of_mem_traceDomain hc).2 s
      (by rcases hs1 with h | h <;> rw [h] <;> norm_num),
      hcutout s (by rcases hs1 with h | h <;> rw [h] <;> norm_num) c⟩
  have hoff : ∀ b ∈ K, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ τ, S.tube (b, t) ∉ γ.sideR τ := by
    intro b hb t ht τ h
    have hb' := mem_annulus_of_mem_traceDomain hb
    have h0 := (S.tube_fibre_sideR hb'.1 ht τ).1 h
    obtain ⟨⟨z, u⟩, hu, he'⟩ := hb'.2 0 (by norm_num)
    rw [← he', collar_mem_sideR_iff] at h0
    refine he z τ ?_
    have hτu : ((τ : ℤ) : ℝ) = u := by
      rcases Int.units_eq_one_or τ with rfl | rfl <;> push_cast at h0 ⊢ <;>
        linarith [hu.1, hu.2]
    rw [hτu, he']
    exact hb
  -- along the circle the fibres beyond the half strip stay in the piece
  have hstrip : ∀ b ∈ K, ∀ t, 0 < s * t → s * t ≤ 1 → U ∈ 𝓝[A] S.tube (b, t) := by
    intro b hb t ht0 ht1
    have hb' := mem_annulus_of_mem_traceDomain hb
    have htI : t ∈ Icc (-1 : ℝ) 1 := by
      rcases hs1 with h | h <;> rw [h] at ht0 ht1 <;> constructor <;> linarith
    have hAn : A ∈ 𝓝[(𝓡∂ 3).boundary M] S.tube (b, t) :=
      annulus_mem_nhdsWithin_of_notMem (hb'.2 t htI) (hoff b hb t htI)
    obtain ⟨I, r, hr, hIp, hbI, hIb, hIA, hIn⟩ := S.exists_box hb'.1 t hAn
    set r' := min r (s * t)
    have hr' : 0 < r' := lt_min hr ht0
    refine nhdsWithin_mono _ ((annulus_subset_annuli i).trans annuli_subset_boundary) ?_
    refine mem_of_superset (inter_mem hIn (mem_nhdsWithin_of_mem_nhds
      (S.isOpenEmbedding_tube.isOpenMap.image_mem_nhds (prod_mem_nhds univ_mem
        (Ioo_mem_nhds (by linarith : t - r' < t) (by linarith : t < t + r')))))) ?_
    rintro _ ⟨⟨⟨b', t'⟩, ⟨hb'I, ht'⟩, rfl⟩, ⟨p, ⟨-, hp⟩, he'⟩⟩
    obtain rfl := S.injective_tube he'
    have hIK : I ⊆ K := by
      refine subset_traceDomain hIp hbI hb fun c hc => ?_
      exact S.tube_mem_annulus_iff (hIb hc) (by norm_num) htI
        (hIA ⟨(c, t), ⟨hc, by constructor <;> linarith⟩, rfl⟩)
    have hpos : 0 < s * t' := by
      have hm : r' ≤ s * t := min_le_right _ _
      rcases hs1 with h | h <;> rw [h] at ht0 hm ⊢ <;> linarith [hp.1, hp.2]
    by_cases hle : s * t' ≤ 1
    · refine Or.inr ⟨(b', t'), ⟨hIK hb'I, s * t', ⟨hpos.le, hle⟩, ?_⟩, rfl⟩
      show s * (s * t') = t'
      rcases hs1 with h | h <;> rw [h] <;> ring
    · -- beyond the copy
      have ht1' : 1 - r < s * t := by
        rcases hs1 with h | h <;> rw [h] at hle ⊢ <;> linarith [ht'.1, ht'.2]
      have hsI : s ∈ Icc (-1 : ℝ) 1 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
      have hsr : s ∈ Ioo (t - r) (t + r) := by
        rcases hs1 with h | h <;> rw [h] at ht1 ht1' ⊢ <;> constructor <;> linarith
      set T := S.tube '' I ×ˢ {t'' ∈ Ioo (t - r) (t + r) | 1 ≤ s * t''}
      have hTp : IsPreconnected T := by
        refine (hIp.prod (Convex.isPreconnected ?_)).image _
          S.isOpenEmbedding_tube.continuous.continuousOn
        exact (convex_Ioo _ _).inter (convex_halfSpace_ge (IsLinearMap.mk
          (fun a b => mul_add s a b) fun c a => by simp [mul_left_comm]) 1)
      have hTA : T ⊆ A ∩ S.cut := by
        rintro _ ⟨⟨c, t''⟩, ⟨hc, ht'', h1⟩, rfl⟩
        exact ⟨hIA ⟨(c, t''), ⟨hc, ht''⟩, rfl⟩, hcutout t'' h1 c⟩
      refine Or.inl (hgrow T hTp hTA ?_ ⟨(b', t'), ⟨hb'I, ht', (not_le.1 hle).le⟩, rfl⟩)
      refine ⟨S.tube (b, s), ⟨(b, s), ⟨hbI, hsr, ?_⟩, rfl⟩, ?_⟩
      · rcases hs1 with h | h <;> rw [h] <;> norm_num
      · exact hcopy b hb
  have hVU : V x₀ σ ⊆ U := by
    refine hclopen isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans sdiff_subset) hUc (fun y hy => ?_)
      ⟨S.tube (x₀, s), ?_, Or.inl hy₀⟩
    swap
    · simpa [V] using hhalf σ x₀ (mem_connectedComponentIn (tube_zero_mem_trace hx₀)) 1
        ⟨one_pos, le_rfl⟩
    rcases hy.2 with h | ⟨⟨b, t⟩, ⟨hb, u, hu, hut⟩, rfl⟩
    · by_cases hn : y ∉ S.side 1 ∧ y ∉ S.side (-1)
      · exact mem_of_superset (hinner y h hn.1 hn.2) subset_union_left
      obtain ⟨τ, hτ⟩ : ∃ τ, y ∈ S.side τ := by
        by_contra h'
        exact hn ⟨fun h'' => h' ⟨1, h''⟩, fun h'' => h' ⟨-1, h''⟩⟩
      obtain ⟨x', -, rfl, hx'A, hC'⟩ := hcirc y h τ hτ
      have hx'K : x' ∈ K := by
        show S.tube (x', 0) ∈ C x₀
        rw [← hunique x' h hx'A hC']
        exact mem_connectedComponentIn (tube_zero_mem_trace hx'A)
      refine hstrip x' hx'K s ?_ ?_ <;>
        rcases hs1 with h' | h' <;> rw [h'] <;> norm_num
    · obtain rfl : s * u = t := hut
      have hu0 : u ≠ 0 := fun h => (connectedComponentIn_subset _ _ hy.1).2
        (by rw [h, mul_zero]; exact hb)
      have hss : s * (s * u) = u := by rcases hs1 with h | h <;> rw [h] <;> ring
      refine hstrip b hb (s * u) ?_ ?_ <;> rw [hss]
      · exact lt_of_le_of_ne hu.1 (Ne.symm hu0)
      · exact hu.2
  rcases hVU (show γ.collar i (1, s) ∈ V x₀ σ from
    mem_connectedComponentIn ⟨hedgeA, he 1 σ⟩) with h | ⟨⟨b, t⟩, ⟨hb, u, hu, rfl⟩, h⟩
  · exact hedge _ (hQ₀Q h) hedgeR
  · exact hoff b hb (s * u) (hsIcc u hu) σ (h ▸ hedgeR)

end DecomposingSurface

end Sutured
