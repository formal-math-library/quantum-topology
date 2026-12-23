/-
Small levels on the line.
-/
import Canon.Geometry.Manifold.MorseTheory.Choices
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Small levels on the line

The line is stratified by a point `c` and the two open half-lines. We show that this is a Whitney
stratification, determine the critical points of a function for it, and give criteria for levels to
be small.

## Main results

* `ComplementaryLemmas.Line.isConormalOfStratification`: the conormal set of the stratification is one of
  those by which small levels are measured.
* `ComplementaryLemmas.Line.eq_or_mfderiv_eq_zero`: a critical point for this stratification is `c` or an
  ordinary critical point.
* `ComplementaryLemmas.Line.areSmallLevels_one`, `ComplementaryLemmas.Line.areSmallLevels_sq`: criteria for
  small levels.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.Line

/-! ### The stratification by a point -/

/-- The real line has one chart, also when it is read as a space modelled on `ℝ` anew. -/
theorem boundarylessCharts_self : boundarylessCharts 𝓘(ℝ, ℝ) ℝ = chartedSpaceSelf ℝ := by
  have h : (OpenPartialHomeomorph.refl ℝ).transHomeomorph (𝓘(ℝ, ℝ)).toHomeomorph =
      OpenPartialHomeomorph.refl ℝ := by
    ext <;> rfl
  ext1
  · exact (image_singleton ..).trans (congrArg _ h)
  · exact funext fun x => h

/-- The stratum of a point: the sign of its difference with `c`. -/
def side (c x : ℝ) : SignType := SignType.sign (x - c)

theorem side_eq_zero {c x : ℝ} : side c x = 0 ↔ x = c := by
  rw [side, sign_eq_zero_iff, sub_eq_zero]

theorem preimage_side_zero (c : ℝ) : side c ⁻¹' {0} = {c} := by
  ext x
  exact side_eq_zero

theorem preimage_side_one (c : ℝ) : side c ⁻¹' {1} = Ioi c := by
  ext x
  simp [side, sign_eq_one_iff]

theorem preimage_side_neg_one (c : ℝ) : side c ⁻¹' {-1} = Iio c := by
  ext x
  simp [side, sign_eq_neg_one_iff]

/-- The strata other than the point are open. -/
theorem isOpen_preimage_side (c : ℝ) {α : SignType} (hα : α ≠ 0) : IsOpen (side c ⁻¹' {α}) := by
  cases α with
  | zero => exact absurd rfl hα
  | neg => exact preimage_side_neg_one c ▸ isOpen_Iio
  | pos => exact preimage_side_one c ▸ isOpen_Ioi

/-- The strata are submanifolds. -/
theorem isSubmanifold_side (c : ℝ) (α : SignType) : IsSubmanifold ℝ ℝ 1 (side c ⁻¹' {α}) := by
  intro y hy
  by_cases hα : α = 0
  · subst hα
    rw [preimage_side_zero, mem_singleton_iff] at hy
    subst hy
    refine ⟨1, (Homeomorph.addRight (-y)).toOpenPartialHomeomorph,
      OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
        (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
        (contDiff_id.add contDiff_const).contMDiff.contMDiffOn, mem_univ _, ⊥, ?_, ?_⟩
    · rw [(Submodule.quotEquivOfEqBot (⊥ : Submodule ℝ ℝ) rfl).rank_eq, Module.rank_self,
        Nat.cast_one]
    · rw [preimage_side_zero]
      ext z
      simp
  · refine ⟨0, (chartAt ℝ y).restr (side c ⁻¹' {α}), restr_mem_maximalAtlas _
      (IsManifold.chart_mem_maximalAtlas y) (isOpen_preimage_side c hα), ?_, ⊤, ?_, ?_⟩
    · simpa [chartAt_self_eq, (isOpen_preimage_side c hα).interior_eq] using hy
    · have := Submodule.Quotient.subsingleton_iff.2 (rfl : (⊤ : Submodule ℝ ℝ) = ⊤)
      simp
    · ext z
      simp [chartAt_self_eq, (isOpen_preimage_side c hα).interior_eq]

/-- A subspace of the line that has distance `0` from the line is the line. -/
theorem eq_top_of_gap {τ : Submodule ℝ ℝ} (h : Submodule.gap ⊤ τ = 0) : τ = ⊤ := by
  refine (eq_bot_or_eq_top τ).resolve_left fun hτ => ?_
  subst hτ
  have h1 : ((⊤ : Submodule ℝ ℝ) : Set ℝ) ∩ Metric.closedBall 0 1 = Icc (-1) 1 := by
    simp [Real.closedBall_eq_Icc]
  have h0 : ((⊥ : Submodule ℝ ℝ) : Set ℝ) ∩ Metric.closedBall 0 1 = {0} := by
    ext x
    simp +contextual
  rw [Submodule.gap, h0, h1, IsClosed.hausdorffDist_zero_iff_eq isClosed_Icc isClosed_singleton
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨0, by norm_num, by norm_num⟩
      (singleton_nonempty 0) (Metric.isBounded_Icc _ _) Bornology.isBounded_singleton)] at h
  exact one_ne_zero (h ▸ (right_mem_Icc.2 (by norm_num) : (1 : ℝ) ∈ Icc (-1 : ℝ) 1))

/-- The Whitney stratification of the line by the point `c` and the two open half-lines. -/
def byPoint (c : ℝ) : CpWhitneyStratification ℝ ℝ 1 ℝ SignType where
  strat := side c
  surjective_strat α := by
    cases α with
    | zero => exact ⟨c, side_eq_zero.2 rfl⟩
    | neg => exact ⟨c - 1, by simp [side]⟩
    | pos => exact ⟨c + 1, by simp [side]⟩
  locallyFinite := locallyFinite_of_finite _
  isLocallyClosed α := by
    by_cases hα : α = 0
    · exact hα ▸ preimage_side_zero c ▸ isClosed_singleton.isLocallyClosed
    · exact (isOpen_preimage_side c hα).isLocallyClosed
  frontier_axiom α := by
    cases α with
    | zero => exact ⟨{0}, by
        rw [show SignType.zero = 0 from rfl, preimage_side_zero, closure_singleton]⟩
    | neg => exact ⟨{0, -1}, by
        rw [show SignType.neg = -1 from rfl, preimage_side_neg_one, closure_Iio, insert_eq,
          preimage_union, preimage_side_zero, preimage_side_neg_one]
        ext x
        simp [le_iff_eq_or_lt]⟩
    | pos => exact ⟨{0, 1}, by
        rw [show SignType.pos = 1 from rfl, preimage_side_one, closure_Ioi, insert_eq,
          preimage_union, preimage_side_zero, preimage_side_one]
        ext x
        simp [le_iff_eq_or_lt]⟩
  isSubmanifold := isSubmanifold_side c
  one_le := le_rfl
  whitney α β hαβ x hx a b ℓ τ _ _ hb _ hbx _ hτ := by
    by_cases hα : α = 0
    · subst hα
      have hbc : ∀ i, b i = c := fun i => side_eq_zero.1 (hb i).1
      have hxc : x = c := tendsto_nhds_unique hbx (tendsto_const_nhds.congr fun i => (hbc i).symm)
      exact absurd ((side_eq_zero.2 hxc).symm.trans hx) hαβ
    · have hT : ∀ i, tangentPlaneIn ℝ (chartAt ℝ x) (side c ⁻¹' {α}) (b i) = ⊤ := fun i => by
        simp only [tangentPlaneIn, chartAt_self_eq, mfld_simps, image_id']
        rw [tangentConeAt_of_mem_nhds ((isOpen_preimage_side c hα).mem_nhds (hb i).1),
          Submodule.span_univ]
      simp only [hT] at hτ
      exact le_top.trans_eq (eq_top_of_gap (tendsto_nhds_unique tendsto_const_nhds hτ)).symm

/-- The union `Λ` of the conormal spaces of the point `c` and of the two open half-lines. -/
def conormal (c : ℝ) : Set (CotangentBundle 𝓘(ℝ, ℝ) ℝ) :=
  conicalLagrangian 𝓘(ℝ, ℝ) fun α => side c ⁻¹' {α}

/-- The conormal set of the stratification by `c` is one of those by which small levels are
measured, for each union `A` of strata. -/
theorem isConormalOfStratification (S : AnalyticManifoldSetSystem.{0})
    (hS : ∀ A, A ∈ S 𝓘(ℝ, ℝ) ℝ) (c : ℝ) {A : Set ℝ} (hA : ∃ T, A = side c ⁻¹' T) :
    IsConormalOfStratification S 𝓘(ℝ, ℝ) A (conormal c) := by
  unfold IsConormalOfStratification
  rw [boundarylessCharts_self]
  exact ⟨SignType, byPoint c, fun α => hS _, hA, rfl⟩

/-- On the line a covector that vanishes on the tangent cone of a neighbourhood is zero. -/
theorem eq_zero_of_chartTangentCone {A : Set ℝ} {x : ℝ} (hA : A ∈ 𝓝 x) {L : ℝ →L[ℝ] ℝ}
    (h : ∀ v ∈ chartTangentCone 𝓘(ℝ, ℝ) A x, L v = 0) : L = 0 := by
  have hc : chartTangentCone 𝓘(ℝ, ℝ) A x = univ := by
    simp only [chartTangentCone, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, PartialEquiv.refl_target, preimage_id, inter_univ, id]
    exact tangentConeAt_of_mem_nhds hA
  exact ContinuousLinearMap.ext_ring (h 1 (hc ▸ mem_univ _))

/-- The tangent cone of a subset of the line at an isolated point is zero. -/
theorem eq_zero_of_mem_chartTangentCone {A : Set ℝ} {x v : ℝ} (hA : ∃ U ∈ 𝓝 x, U ∩ A ⊆ {x})
    (hv : v ∈ chartTangentCone 𝓘(ℝ, ℝ) A x) : v = 0 := by
  simp only [chartTangentCone, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, PartialEquiv.refl_target, preimage_id, inter_univ, id] at hv
  refine tangentConeAt_subset_zero (fun h => ?_) hv
  obtain ⟨U, hU, hUA⟩ := hA
  obtain ⟨y, hy, hyx⟩ := accPt_iff_nhds.1 h U hU
  exact hyx (hUA hy)

/-- A point that is isolated in its piece is critical for every differentiable function. -/
theorem isStratifiedCriticalPoint_of_isolated {ι : Type*} {A : ι → Set ℝ} {α : ι} {f : ℝ → ℝ}
    {x : ℝ} (hf : DifferentiableAt ℝ f x) (hx : x ∈ A α) (hA : ∃ U ∈ 𝓝 x, U ∩ A α ⊆ {x}) :
    IsStratifiedCriticalPoint 𝓘(ℝ, ℝ) (conicalLagrangian 𝓘(ℝ, ℝ) A) f x := by
  refine ⟨hf.mdifferentiableAt, α, hx, fun v hv => ?_⟩
  obtain rfl := eq_zero_of_mem_chartTangentCone hA hv
  exact map_zero (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x : ℝ →L[ℝ] ℝ)

/-- A critical point for a decomposition of the line is an ordinary critical point if it lies inside
its piece. -/
theorem exists_mem_of_isStratifiedCriticalPoint {ι : Type*} {A : ι → Set ℝ} {f : ℝ → ℝ} {x : ℝ}
    (h : IsStratifiedCriticalPoint 𝓘(ℝ, ℝ) (conicalLagrangian 𝓘(ℝ, ℝ) A) f x) :
    ∃ α, x ∈ A α ∧ (A α ∈ 𝓝 x → mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x = 0) := by
  obtain ⟨-, α, hα, hv⟩ := h
  exact ⟨α, hα, fun hx => eq_zero_of_chartTangentCone hx hv⟩

/-- A critical point for the stratification by `c` is `c` or an ordinary critical point. -/
theorem eq_or_mfderiv_eq_zero {c : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (h : IsStratifiedCriticalPoint 𝓘(ℝ, ℝ) (conormal c) f x) :
    x = c ∨ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x = 0 := by
  obtain ⟨α, hα, hf⟩ := exists_mem_of_isStratifiedCriticalPoint h
  by_cases h0 : α = 0
  · exact Or.inl (side_eq_zero.1 (h0 ▸ hα))
  · exact Or.inr (hf ((isOpen_preimage_side c h0).mem_nhds hα))

/-! ### Small levels -/

/-- The region under the graph of a positive continuous function over `(0, a)` is fringed. -/
theorem isFringedSet_under {a : ℝ} (ha : 0 < a) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hpos : ∀ t, 0 < t → 0 < φ t) :
    IsFringedSet 1 {r | (0 < r 0 ∧ r 0 < a) ∧ 0 < r 1 ∧ r 1 < φ (r 0)} := by
  refine ⟨fun x hx i => ?_, ?_, ⟨a, ha, ?_⟩, fun x hx t ht htx => ?_⟩
  · fin_cases i
    exacts [hx.1.1, hx.2.1]
  · have h0 : Continuous fun r : Fin 2 → ℝ => r 0 := continuous_apply 0
    have h1 : Continuous fun r : Fin 2 → ℝ => r 1 := continuous_apply 1
    exact ((isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 (hφ.comp h0)))
  · ext y
    refine ⟨?_, fun hy => ⟨![y 0, φ (y 0) / 2], ⟨hy, half_pos (hpos _ hy.1),
      half_lt_self (hpos _ hy.1)⟩, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx.1
    · ext i
      fin_cases i
      rfl
  · exact ⟨hx.1, ht, htx.trans hx.2.2⟩

/-- Small levels for `m = 1`: the level of `m` has to lie below `1`, and that of `n` below the first
critical value of `n`. -/
theorem areSmallLevels_one {Λ : Set (CotangentBundle 𝓘(ℝ, ℝ) ℝ)} {n : ℝ → ℝ} {b η κ : ℝ}
    (hη : η ∈ Ioo 0 1) (hκ : κ ∈ Ioo 0 b)
    (hn : ∀ x, IsStratifiedCriticalPoint 𝓘(ℝ, ℝ) Λ n x → n x ∉ Ioo 0 b) :
    AreSmallLevels 𝓘(ℝ, ℝ) Λ (fun _ => 1) n η κ := by
  refine ⟨_, isFringedSet_under one_pos (continuous_const (y := b))
    fun _ _ => hκ.1.trans hκ.2, ⟨hη, hκ⟩, fun r hr => ⟨?_, ?_, fun x h => ?_⟩⟩
  · rintro ⟨x, -, h⟩
    exact hr.1.2.ne' h
  · rintro ⟨x, hx, h⟩
    exact hn x hx (h ▸ hr.2)
  · exact absurd h hr.1.2.ne'

/-- Small levels for functions `m` and `n` with `m = n²` where `n` is positive, such as the distance
to a half-line and the square of the distance to its end. -/
theorem areSmallLevels_sq {Λ : Set (CotangentBundle 𝓘(ℝ, ℝ) ℝ)} {m n : ℝ → ℝ} {η κ : ℝ}
    (hη : η ∈ Ioo 0 1) (hκ : κ ∈ Ioo 0 (√η))
    (hm : ∀ x, IsStratifiedCriticalPoint 𝓘(ℝ, ℝ) Λ m x → m x ∉ Ioo 0 1)
    (hn : ∀ x, IsStratifiedCriticalPoint 𝓘(ℝ, ℝ) Λ n x → n x ≤ 0)
    (hmn : ∀ x, 0 < n x → m x = n x ^ 2) : AreSmallLevels 𝓘(ℝ, ℝ) Λ m n η κ := by
  refine ⟨_, isFringedSet_under one_pos Real.continuous_sqrt fun _ => Real.sqrt_pos.2, ⟨hη, hκ⟩,
    fun r hr => ⟨?_, ?_, fun x h h' => ?_⟩⟩
  · rintro ⟨x, hx, h⟩
    exact hm x hx (h ▸ hr.1)
  · rintro ⟨x, hx, h⟩
    exact (hn x hx).not_gt (h ▸ hr.2.1)
  · have h1 := (Real.lt_sqrt hr.2.1.le).1 hr.2.2
    have h2 := hmn x (h' ▸ hr.2.1)
    rw [h, h'] at h2
    exact absurd h2 h1.ne'

end ComplementaryLemmas.Line
