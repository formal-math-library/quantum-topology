/-
Lemmas only: two regions of the resolved conifold, for the closed and for the other curves.
-/
import Canon.Lemmas.BareCurves.Brane.Embedding
import Canon.Lemmas.BareCurves.FlatConormal
import Canon.Lemmas.BareCurves.Path.FlatConifold
import Canon.Lemmas.Geometry.Conifold.RelativeHomology

/-!
# Two regions of the resolved conifold

The closed curves in the resolved conifold lie near its zero section, and the curves with boundary
on the conormal of a knot in the flat part.

## Main result

* `BareCurves.IsFlatConormal.exists_regions`: disjoint open sets around the two regions.
-/

open ConifoldTransition KnotContact Manifold Set SkeinCount
open Homfly (Annulus.region)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {i : thickening Annulus.region → X} {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space} {R h : ℝ}

/-- **Disjoint neighbourhoods** of the zero section, off the closed set `C`, and of the flat part
near the shifted conormal, both inside a compact set. -/
theorem IsFlatConormal.exists_regions (hK : IsFlatConormal E K b g N N' R h e i) {κ R' : ℝ}
    (hκ : 0 < κ) (hR : R + 2 / κ ≤ R') {K₀ C : Set X} (hK₀ : IsCompact K₀) (hC : IsClosed C)
    (hC0 : ∀ x ∈ C, (e x).2 ≠ 0) : ∃ U₁ U₂ K₁ K₂ : Set X,
      (IsOpen U₁ ∧ U₁.Nonempty ∧ IsCompact K₁ ∧ K₁ ⊆ U₁) ∧
      (IsOpen U₂ ∧ U₂.Nonempty ∧ IsCompact K₂ ∧ K₂ ⊆ U₂) ∧ IsCompact (closure (U₁ ∪ U₂)) ∧
      Disjoint U₁ U₂ ∧ Disjoint K₁ (closure U₂) ∧ Disjoint K₂ (closure U₁) ∧ Disjoint U₁ C ∧
      Disjoint U₁ (range i) ∧
      (∀ x ∈ U₂, ∃ q : Phase, ‖q.1‖ < R' ∧ h < ‖q.2‖ ∧ e x = flatPoint q) ∧
      (∀ x ∈ K₀, (e x).2 = 0 → x ∈ K₁) ∧
      ∀ x ∈ K₀, ∀ q : Phase, ‖q.1‖ ≤ R + 1 / κ → 2 * h ≤ ‖q.2‖ → e x = flatPoint q → x ∈ K₂ := by
  have he := hK.isSmoothEmbedding
  have hh := hK.height_pos
  have hec := he.isEmbedding.continuous
  have : T2Space X := he.isEmbedding.t2Space
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  have hl : Continuous fun x => level (e x) := contDiff_level.continuous.comp hec
  have hR0 : 0 < R := (norm_nonneg _).trans_lt (hK.norm_lt 0)
  have h1κ : 0 < 1 / κ := by positivity
  have h2κ : 2 / κ = 2 * (1 / κ) := by ring
  obtain ⟨φ, ψ, hφ, hφo, -, hφψ⟩ := exists_flatInverse he hK.range_eq
  have hlq {q : Phase} (hq : q.2 ≠ 0) : ‖q.2‖ ≤ level (flatPoint q) := by
    rw [level_flatPoint hq]
    nlinarith [mul_nonneg (sq_nonneg ‖q.1‖) (norm_nonneg q.2)]
  -- the flat part
  let O : Set Phase := {q | ‖q.1‖ < R' ∧ h < ‖q.2‖}
  have hO0 : O ⊆ {q | q.2 ≠ 0} := fun q hq => norm_pos_iff.1 (hh.trans hq.2)
  have hO : IsOpen O := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_const continuous_snd.norm)
  have hlO (x) (hx : x ∈ φ '' O) : h < level (e x) := by
    obtain ⟨q, hq, rfl⟩ := hx
    rw [(hφψ q (hO0 hq)).2]
    exact hq.2.trans_le (hlq (hO0 hq))
  -- a compact set around `K₀` and a point of each region
  obtain ⟨q₀, hq₀⟩ : O.Nonempty := by
    refine ⟨(0, EuclideanSpace.single 0 (2 * h)), ?_, ?_⟩
    · rw [norm_zero]
      linarith
    · rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
      linarith
  obtain ⟨x₀, hx₀⟩ :=
    hK.range_eq.ge (origin_mem_zeroSection (hK.range_eq.le (mem_range_self (φ q₀)))).1
  obtain ⟨M, hM, hM0⟩ := exists_compact_superset
    (hK₀.union ((isCompact_singleton (x := x₀)).union (isCompact_singleton (x := φ q₀))))
  obtain ⟨B, hB⟩ := hK₀.exists_bound_of_continuousOn hl.continuousOn
  let Q : Set Phase :=
    Metric.closedBall 0 (R + 1 / κ) ×ˢ Metric.closedBall 0 B ∩ {q | 2 * h ≤ ‖q.2‖}
  have hQ : IsCompact Q := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const continuous_snd.norm)
  have hQO : Q ⊆ O := fun q ⟨⟨h1, _⟩, h2⟩ => by
    have h3 := mem_closedBall_zero_iff.1 h1
    exact ⟨by linarith, by linarith [show 2 * h ≤ ‖q.2‖ from h2]⟩
  have h0 {x : X} (hx : (e x).2 = 0) : level (e x) = 0 := by simp [level, hx]
  have hU₁ : closure (interior M ∩ {x | level (e x) < h} ∩ Cᶜ) ⊆ {x | level (e x) ≤ h} :=
    closure_minimal (fun x hx => (show level (e x) < h from hx.1.2).le)
      (isClosed_le hl continuous_const)
  have hU₂ : closure (interior M ∩ φ '' O) ⊆ {x | h ≤ level (e x)} :=
    closure_minimal (fun x hx => (hlO x hx.2).le) (isClosed_le continuous_const hl)
  refine ⟨interior M ∩ {x | level (e x) < h} ∩ Cᶜ, interior M ∩ φ '' O, K₀ ∩ {x | (e x).2 = 0},
    K₀ ∩ φ '' Q, ⟨(isOpen_interior.inter (isOpen_lt hl continuous_const)).inter hC.isOpen_compl,
      ⟨x₀, ⟨hM0 (.inr (.inl rfl)), ?_⟩, fun hx => hC0 _ hx (congrArg Prod.snd hx₀)⟩,
      hK₀.inter_right (isClosed_eq hec.snd continuous_const), fun x hx =>
        ⟨⟨hM0 (.inl hx.1), (h0 hx.2).trans_lt hh⟩, fun hx' => hC0 _ hx' hx.2⟩⟩,
    ⟨isOpen_interior.inter (hφo O hO hO0), ⟨φ q₀, hM0 (.inr (.inr rfl)), q₀, hq₀, rfl⟩,
      hK₀.inter (hQ.image_of_continuousOn (hφ.mono (hQO.trans hO0))), fun x hx =>
        ⟨hM0 (.inl hx.1), image_mono hQO hx.2⟩⟩,
    hM.closure_of_subset (union_subset (fun x hx => interior_subset hx.1.1)
      fun x hx => interior_subset hx.1), ?_, ?_, ?_, ?_, ?_, ?_, fun x hx hx' => ⟨hx, hx'⟩, ?_⟩
  · exact (h0 (congrArg Prod.snd hx₀)).trans_lt hh
  · exact disjoint_left.2 fun x hx hx' => (hlO x hx'.2).not_gt hx.1.2
  · exact disjoint_left.2 fun x hx hx' => (hU₂ hx').not_gt ((h0 hx.2).trans_lt hh)
  · exact disjoint_left.2 fun x hx hx' => (hU₁ hx').not_gt (hlO x (image_mono hQO hx.2))
  · exact disjoint_left.2 fun x hx => hx.2
  · refine disjoint_left.2 ?_
    rintro _ hx ⟨m, rfl⟩
    have h1 : (conormalPoint K b g N N' 0 0 0 (torusCoord 0 m)).1 = K 0 (torusCoord 0 m).1 := by
      simp [conormalPoint]
    have h2 := hK.le_norm _ ⟨_, h1.symm, (inner_conormalPoint_zero hK.toIsConormalFrame _).2.2⟩
    have h3 := hlq (norm_pos_iff.1 (by linarith) :
      (conormalPoint K b g N N' 0 0 0 (torusCoord 0 m)).2 ≠ 0)
    rw [← hK.apply_eq] at h3
    linarith [show level (e (i m)) < h from hx.1.2]
  · rintro _ ⟨-, q, hq, rfl⟩
    exact ⟨q, hq.1, hq.2, (hφψ q (hO0 hq)).2⟩
  · intro x hx q h1 h2 h3
    have hq : q.2 ≠ 0 := norm_pos_iff.1 (by linarith)
    refine ⟨hx, q, ⟨⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 ?_⟩, h2⟩,
      he.isEmbedding.injective ((hφψ q hq).2.trans h3.symm)⟩
    have h4 := hB x hx
    rw [h3] at h4
    exact (hlq hq).trans ((le_abs_self _).trans h4)

end BareCurves
