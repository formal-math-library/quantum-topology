import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.FibreCalculus
import Canon.CobordismGeneral.Sites.Proofs.ConvexExtension
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.SmoothFrames
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.LieDeriv

/-!
# Points on an axis of the lips, and small changes

Coordinates `(x₁, w)` of the vectors already treated and `z` of the others are fixed, with a
vector `v` among the latter.  A point of the axis is a critical point at which the Hessian makes
`∂₁` orthogonal to itself, to the vectors `w` and to `v`; it is good when the Hessian is positive
definite on the vectors `w + s v`.  A change is small on the axis when it is small in first order,
its Hessian is small as soon as one argument is a treated vector, its third derivatives on treated
vectors are small and it is at most slightly concave along `v`.  Such changes add, and points of
the axis which are not good stay, under small changes, in any neighbourhood of the old ones.

## Main definitions

* `CobordismGeneral.FramedFunctions.IsAxisPoint`, `IsAxisGood`: the points.
* `CobordismGeneral.FramedFunctions.IsAxisSmall`: the changes.

## Main results

* `CobordismGeneral.FramedFunctions.exists_axis_margin`: stability.
* `CobordismGeneral.FramedFunctions.exists_isAxisSmall_coeff`: small multiples.
* `CobordismGeneral.FramedFunctions.exists_isAxisSmall_product`: a function of `z` cut off in the
  treated coordinates.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.FramedFunctions

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] {P : Type} [TopologicalSpace P]

/-- A treated vector among all vectors. -/
abbrev inner₁ (a : ℝ × Y) : (ℝ × Y) × Z := (a, 0)

/-- The first coordinate vector. -/
abbrev first : (ℝ × Y) × Z := ((1, 0), 0)

/-- The vector `w + s v`. -/
abbrev nextVec (v : Z) (u : Y × ℝ) : (ℝ × Y) × Z := ((0, u.1), u.2 • v)

/-- A critical point at which the first coordinate vector is orthogonal to itself, to the treated
vectors and to `v`. -/
def IsAxisPoint (f : ((ℝ × Y) × Z) × P → ℝ) (v : Z) (q : ((ℝ × Y) × Z) × P) : Prop :=
  fibreDeriv f q = 0 ∧ fibreDeriv (fibreDeriv f) q first first = 0 ∧
    (∀ w : Y, fibreDeriv (fibreDeriv f) q first (inner₁ (0, w)) = 0) ∧
      fibreDeriv (fibreDeriv f) q first (0, v) = 0

/-- The Hessian is positive definite on the vectors `w + s v`. -/
def IsAxisGood (f : ((ℝ × Y) × Z) × P → ℝ) (v : Z) (q : ((ℝ × Y) × Z) × P) : Prop :=
  ∀ u : Y × ℝ, u ≠ 0 → 0 < fibreDeriv (fibreDeriv f) q (nextVec v u) (nextVec v u)

/-- A change small on the axis of `v`. -/
structure IsAxisSmall (v : Z) (ε : ℝ) (h : ((ℝ × Y) × Z) × P → ℝ) : Prop where
  /-- The change is smooth along fibres. -/
  smooth : IsSmoothAlongFibres h univ
  /-- It is small. -/
  value_le : ∀ q, |h q| ≤ ε
  /-- Its derivative is small. -/
  norm_deriv_le : ∀ q, ‖fibreDeriv h q‖ ≤ ε
  /-- Its Hessian is small on a treated vector. -/
  hessian_le : ∀ q (a : ℝ × Y), ‖fibreDeriv (fibreDeriv h) q (inner₁ a)‖ ≤ ε * ‖a‖
  /-- Its third derivative is small on treated vectors. -/
  cubic_le : ∀ q (a b c : ℝ × Y), |fibreDeriv (fibreDeriv (fibreDeriv h)) q (inner₁ a)
    (inner₁ b) (inner₁ c)| ≤ ε * (‖a‖ * ‖b‖ * ‖c‖)
  /-- It is at most slightly concave along `v`. -/
  neg_le_next : ∀ q, -ε ≤ fibreDeriv (fibreDeriv h) q (0, v) (0, v)

variable {v : Z} {ε ε' : ℝ} {h h' : ((ℝ × Y) × Z) × P → ℝ}

/-- A bound of a small change is non-negative. -/
theorem IsAxisSmall.nonneg (hh : IsAxisSmall v ε h) (q : ((ℝ × Y) × Z) × P) : 0 ≤ ε :=
  (norm_nonneg _).trans (hh.norm_deriv_le q)

/-- A larger bound. -/
theorem IsAxisSmall.mono (hh : IsAxisSmall v ε h) (hε : ε ≤ ε') : IsAxisSmall v ε' h where
  smooth := hh.smooth
  value_le q := (hh.value_le q).trans hε
  norm_deriv_le q := (hh.norm_deriv_le q).trans hε
  hessian_le q a := (hh.hessian_le q a).trans (by gcongr)
  cubic_le q a b c := (hh.cubic_le q a b c).trans (by gcongr)
  neg_le_next q := (neg_le_neg hε).trans (hh.neg_le_next q)

/-- No change. -/
theorem isAxisSmall_zero (hε : 0 ≤ ε) :
    IsAxisSmall v ε (fun _ : ((ℝ × Y) × Z) × P ↦ (0 : ℝ)) where
  smooth := HigherBord.isSmoothAlongFibres_const 0
  value_le q := by simpa
  norm_deriv_le q := by simpa [fibreDeriv] using hε
  hessian_le q a := by
    simp only [fibreDeriv, fderiv_const_apply, zero_apply,
      norm_zero]
    positivity
  cubic_le q a b c := by
    simp only [fibreDeriv, fderiv_const_apply, zero_apply,
      abs_zero]
    positivity
  neg_le_next q := by simpa [fibreDeriv] using hε

/-- Small changes add. -/
theorem IsAxisSmall.add (hh : IsAxisSmall v ε h) (hh' : IsAxisSmall v ε' h') :
    IsAxisSmall v (ε + ε') (fun q ↦ h q + h' q) where
  smooth := hh.smooth.add hh'.smooth
  value_le q := (abs_add_le _ _).trans (add_le_add (hh.value_le q) (hh'.value_le q))
  norm_deriv_le q := by
    rw [fibreDeriv_add_eqOn hh.smooth hh'.smooth (mem_univ q)]
    exact (norm_add_le _ _).trans (add_le_add (hh.norm_deriv_le q) (hh'.norm_deriv_le q))
  hessian_le q a := by
    rw [fibreDeriv_two_add_eqOn isOpen_univ hh.smooth hh'.smooth (mem_univ q), add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hh.hessian_le q a) (hh'.hessian_le q a))
  cubic_le q a b c := by
    rw [fibreDeriv_three_add_eqOn isOpen_univ hh.smooth hh'.smooth (mem_univ q), add_apply,
      add_apply, add_apply, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hh.cubic_le q a b c) (hh'.cubic_le q a b c))
  neg_le_next q := by
    rw [fibreDeriv_two_add_eqOn isOpen_univ hh.smooth hh'.smooth (mem_univ q), add_apply,
      add_apply]
    linarith [hh.neg_le_next q, hh'.neg_le_next q]

/-- The Hessian of a small change is symmetric. -/
theorem IsAxisSmall.symm (hh : IsAxisSmall v ε h) (q : ((ℝ × Y) × Z) × P)
    (a b : (ℝ × Y) × Z) :
    fibreDeriv (fibreDeriv h) q a b = fibreDeriv (fibreDeriv h) q b a :=
  fibreDeriv_fibreDeriv_comm hh.smooth (mem_univ q) a b

/-- The Hessian of a small change on a treated vector and any other is small. -/
theorem IsAxisSmall.abs_hessian_le (hh : IsAxisSmall v ε h) (q : ((ℝ × Y) × Z) × P) (a : ℝ × Y)
    (x : (ℝ × Y) × Z) : |fibreDeriv (fibreDeriv h) q (inner₁ a) x| ≤ ε * ‖a‖ * ‖x‖ :=
  (Real.norm_eq_abs _).symm.trans_le ((ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul_of_nonneg_right (hh.hessian_le q a) (norm_nonneg x)))

/-- The Hessian of a small change on the vectors `w + s v` is only slightly negative. -/
theorem IsAxisSmall.neg_le_nextVec (hh : IsAxisSmall v ε h) (q : ((ℝ × Y) × Z) × P)
    (u : Y × ℝ) :
    -(ε * (2 + 2 * ‖v‖) * ‖u‖ ^ 2) ≤
      fibreDeriv (fibreDeriv h) q (nextVec v u) (nextVec v u) := by
  have hε := hh.nonneg q
  have hu : nextVec v u = inner₁ ((0 : ℝ), u.1) + u.2 • ((0, v) : (ℝ × Y) × Z) := by
    simp [nextVec, inner₁]
  rw [hu]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hh.symm q (0, v) (inner₁ ((0 : ℝ), u.1))]
  have ha : ‖((0 : ℝ), u.1)‖ ≤ ‖u‖ := by simp [Prod.norm_def]
  have hs : |u.2| ≤ ‖u‖ := by simp [Prod.norm_def]
  have h₁ := hh.abs_hessian_le q ((0 : ℝ), u.1) (inner₁ ((0 : ℝ), u.1))
  have h₂ := hh.abs_hessian_le q ((0 : ℝ), u.1) (0, v)
  have hv : ‖((0, v) : (ℝ × Y) × Z)‖ = ‖v‖ := by simp [Prod.norm_def]
  have hn : ‖(inner₁ ((0 : ℝ), u.1) : (ℝ × Y) × Z)‖ ≤ ‖u‖ := by
    simp [Prod.norm_def]
  rw [hv] at h₂
  have h₁' : |fibreDeriv (fibreDeriv h) q (inner₁ ((0 : ℝ), u.1)) (inner₁ ((0 : ℝ), u.1))| ≤
      ε * ‖u‖ * ‖u‖ := h₁.trans (by gcongr)
  have h₂' : |u.2 * fibreDeriv (fibreDeriv h) q (inner₁ ((0 : ℝ), u.1)) (0, v)| ≤
      ‖u‖ * (ε * ‖u‖ * ‖v‖) := by
    rw [abs_mul]
    gcongr
    exact h₂.trans (by gcongr)
  have h₃ : -(ε * ‖u‖ ^ 2) ≤ u.2 * u.2 * fibreDeriv (fibreDeriv h) q (0, v) (0, v) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh.neg_le_next q) (mul_self_nonneg u.2))
    have : u.2 * u.2 ≤ ‖u‖ ^ 2 := by nlinarith [abs_le.1 hs]
    nlinarith
  nlinarith [abs_le.1 h₁', abs_le.1 h₂']

/-- A point off the axis has a neighbourhood whose points stay off the axis under small
changes. -/
theorem exists_nhds_not_isAxisPoint {U : Set (((ℝ × Y) × Z) × P)} (hU : IsOpen U)
    {f : ((ℝ × Y) × Z) × P → ℝ} (hf : IsSmoothAlongFibres f U) (v : Z)
    {q : ((ℝ × Y) × Z) × P} (hqU : q ∈ U) (hpt : ¬ IsAxisPoint f v q) :
    ∃ δ > 0, ∃ N ∈ 𝓝 q, ∀ h, IsAxisSmall v δ h → ∀ q' ∈ N,
      ¬ IsAxisPoint (fun p ↦ f p + h p) v q' := by
  have h₁ := hf.fibreDeriv hU
  have h₂ := h₁.fibreDeriv hU
  have hUq : U ∈ 𝓝 q := hU.mem_nhds hqU
  -- a number of the original family which is not zero stays so
  have stay : ∀ (φ : ((ℝ × Y) × Z) × P → ℝ) (B : ℝ), ContinuousAt φ q → φ q ≠ 0 → 0 ≤ B →
      (∀ h : ((ℝ × Y) × Z) × P → ℝ, ∀ δ, IsAxisSmall v δ h → ∀ q' ∈ U,
        IsAxisPoint (fun p ↦ f p + h p) v q' → |φ q'| ≤ δ * B) →
      ∃ δ > 0, ∃ N ∈ 𝓝 q, ∀ h, IsAxisSmall v δ h → ∀ q' ∈ N,
        ¬ IsAxisPoint (fun p ↦ f p + h p) v q' := by
    intro φ B hφ hne hB hb
    refine ⟨|φ q| / (2 * (B + 1)), by positivity,
      {p | |φ q| / 2 < |φ p|} ∩ U, inter_mem (hφ.abs.eventually (lt_mem_nhds
        (half_lt_self (abs_pos.2 hne)))) hUq, fun h hh q' hq' hp ↦ ?_⟩
    have : |φ q| / (2 * (B + 1)) * B ≤ |φ q| / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [abs_nonneg (φ q)]
    exact absurd (hb h _ hh q' hq'.2 hp) (not_le.2 (this.trans_lt hq'.1))
  obtain hd | hx | ⟨w, hw⟩ | hv : fibreDeriv f q ≠ 0 ∨
      fibreDeriv (fibreDeriv f) q first first ≠ 0 ∨
      (∃ w : Y, fibreDeriv (fibreDeriv f) q first (inner₁ (0, w)) ≠ 0) ∨
      fibreDeriv (fibreDeriv f) q first (0, v) ≠ 0 := by
    by_contra hne
    simp only [not_or, not_exists, not_not] at hne
    exact hpt hne
  · refine stay (fun p ↦ ‖fibreDeriv f p‖) 1
      (h₁.continuousOn.continuousAt hUq).norm (norm_ne_zero_iff.2 hd) zero_le_one
      fun h δ hh q' hq' hp ↦ ?_
    have := hp.1
    rw [fibreDeriv_add_eqOn hf (hh.smooth.mono (subset_univ U)) hq',
      add_eq_zero_iff_eq_neg] at this
    rw [abs_norm, this, norm_neg, mul_one]
    exact hh.norm_deriv_le q'
  all_goals
    have hc : ∀ a b : (ℝ × Y) × Z, ContinuousAt (fun p ↦ fibreDeriv (fibreDeriv f) p a b) q :=
      fun a b ↦ ((h₂.continuousOn.continuousAt hUq).clm_apply continuousAt_const).clm_apply
        continuousAt_const
  · refine stay _ (‖((1 : ℝ), (0 : Y))‖ * ‖(first : (ℝ × Y) × Z)‖) (hc _ _) hx
      (by positivity) fun h δ hh q' hq' hp ↦ ?_
    have := hp.2.1
    rw [fibreDeriv_two_add_eqOn hU hf (hh.smooth.mono (subset_univ U)) hq', add_apply,
      add_apply, add_eq_zero_iff_eq_neg] at this
    rw [this, abs_neg, ← mul_assoc]
    exact hh.abs_hessian_le q' _ _
  · refine stay _ (‖((1 : ℝ), (0 : Y))‖ * ‖(inner₁ ((0 : ℝ), w) : (ℝ × Y) × Z)‖) (hc _ _) hw
      (by positivity) fun h δ hh q' hq' hp ↦ ?_
    have := hp.2.2.1 w
    rw [fibreDeriv_two_add_eqOn hU hf (hh.smooth.mono (subset_univ U)) hq', add_apply,
      add_apply, add_eq_zero_iff_eq_neg] at this
    rw [this, abs_neg, ← mul_assoc]
    exact hh.abs_hessian_le q' _ _
  · refine stay _ (‖((1 : ℝ), (0 : Y))‖ * ‖((0, v) : (ℝ × Y) × Z)‖) (hc _ _) hv
      (by positivity) fun h δ hh q' hq' hp ↦ ?_
    have := hp.2.2.2
    rw [fibreDeriv_two_add_eqOn hU hf (hh.smooth.mono (subset_univ U)) hq', add_apply,
      add_apply, add_eq_zero_iff_eq_neg] at this
    rw [this, abs_neg, ← mul_assoc]
    exact hh.abs_hessian_le q' _ _

/-- A good point has a neighbourhood whose points stay good under small changes. -/
theorem exists_nhds_isAxisGood [FiniteDimensional ℝ Y] {U : Set (((ℝ × Y) × Z) × P)}
    (hU : IsOpen U) {f : ((ℝ × Y) × Z) × P → ℝ} (hf : IsSmoothAlongFibres f U) (v : Z)
    {q : ((ℝ × Y) × Z) × P} (hqU : q ∈ U) (hgood : IsAxisGood f v q) :
    ∃ δ > 0, ∃ N ∈ 𝓝 q, ∀ h, IsAxisSmall v δ h → ∀ q' ∈ N,
      IsAxisGood (fun p ↦ f p + h p) v q' := by
  have h₂ := (hf.fibreDeriv hU).fibreDeriv hU
  have hUq : U ∈ 𝓝 q := hU.mem_nhds hqU
  obtain ⟨m, hm, hmq⟩ := (isCompact_sphere (0 : Y × ℝ) 1).exists_forall_le'
    (f := fun u ↦ fibreDeriv (fibreDeriv f) q (nextVec v u) (nextVec v u))
    (((fibreDeriv (fibreDeriv f) q).continuous.comp (by fun_prop)).clm_apply
      (by fun_prop)).continuousOn (a := (0 : ℝ))
    fun u hu ↦ hgood u (Metric.ne_of_mem_sphere hu one_ne_zero)
  have hnear : ∀ᶠ q' in 𝓝 q, ∀ u ∈ Metric.sphere (0 : Y × ℝ) 1,
      m / 2 < fibreDeriv (fibreDeriv f) q' (nextVec v u) (nextVec v u) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun u hu ↦ ?_
    have hc : ContinuousAt (fun z : (((ℝ × Y) × Z) × P) × (Y × ℝ) ↦
        fibreDeriv (fibreDeriv f) z.1 (nextVec v z.2) (nextVec v z.2)) (q, u) :=
      ((ContinuousAt.comp' (x := (q, u)) (h₂.continuousOn.continuousAt hUq)
        continuousAt_fst).clm_apply (Continuous.continuousAt (by fun_prop))).clm_apply
        (Continuous.continuousAt (by fun_prop))
    exact hc.eventually (lt_mem_nhds ((half_lt_self hm).trans_le (hmq u hu)))
  refine ⟨m / (4 * (2 + 2 * ‖v‖)), by positivity, _, inter_mem hnear hUq,
    fun h hh q' hq' u hu ↦ ?_⟩
  have hpos : ∀ x ∈ Metric.sphere (0 : Y × ℝ) 1,
      0 < fibreDeriv (fibreDeriv fun p ↦ f p + h p) q' (nextVec v x) (nextVec v x) := by
    intro x hx
    rw [fibreDeriv_two_add_eqOn hU hf (hh.smooth.mono (subset_univ U)) hq'.2, add_apply,
      add_apply]
    have hn := hh.neg_le_nextVec q' x
    rw [mem_sphere_zero_iff_norm.1 hx, one_pow, mul_one,
      show m / (4 * (2 + 2 * ‖v‖)) * (2 + 2 * ‖v‖) = m / 4 by
        field_simp] at hn
    linarith [hq'.1 x hx]
  have hu' : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Y × ℝ) 1 := by
    simp [norm_smul, norm_ne_zero_iff.2 hu]
  have hlin : nextVec v (‖u‖⁻¹ • u) = ‖u‖⁻¹ • nextVec v u := by
    simp [nextVec, mul_smul]
  have := hpos _ hu'
  rw [hlin, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc] at this
  exact (mul_pos_iff_of_pos_left (mul_pos (inv_pos.2 (norm_pos_iff.2 hu))
    (inv_pos.2 (norm_pos_iff.2 hu)))).1 this

/-- **Stability.** Under small changes the points of the axis in a compact set which are not good
stay in any neighbourhood of the old ones. -/
theorem exists_axis_margin [FiniteDimensional ℝ Y] {U : Set (((ℝ × Y) × Z) × P)} (hU : IsOpen U)
    {f : ((ℝ × Y) × Z) × P → ℝ} (hf : IsSmoothAlongFibres f U) (v : Z)
    {K O : Set (((ℝ × Y) × Z) × P)} (hK : IsCompact K) (hKU : K ⊆ U) (hO : IsOpen O)
    (hbad : ∀ q ∈ K, IsAxisPoint f v q → ¬ IsAxisGood f v q → q ∈ O) :
    ∃ δ > 0, ∀ h, IsAxisSmall v δ h → ∀ q ∈ K, IsAxisPoint (fun p ↦ f p + h p) v q →
      ¬ IsAxisGood (fun p ↦ f p + h p) v q → q ∈ O := by
  have hloc : ∀ q ∈ K \ O, ∃ δ > 0, ∃ N ∈ 𝓝 q, ∀ h, IsAxisSmall v δ h → ∀ q' ∈ N,
      IsAxisPoint (fun p ↦ f p + h p) v q' → IsAxisGood (fun p ↦ f p + h p) v q' := by
    intro q hq
    by_cases hpt : IsAxisPoint f v q
    · obtain ⟨δ, hδ, N, hN, hgood⟩ := exists_nhds_isAxisGood hU hf v (hKU hq.1)
        (by_contra fun hg ↦ hq.2 (hbad q hq.1 hpt hg))
      exact ⟨δ, hδ, N, hN, fun h hh q' hq' _ ↦ hgood h hh q' hq'⟩
    · obtain ⟨δ, hδ, N, hN, hoff⟩ := exists_nhds_not_isAxisPoint hU hf v (hKU hq.1) hpt
      exact ⟨δ, hδ, N, hN, fun h hh q' hq' hp ↦ absurd hp (hoff h hh q' hq')⟩
  have key : ∃ δ > 0, ∀ h, IsAxisSmall v δ h → ∀ q' ∈ K \ O,
      IsAxisPoint (fun p ↦ f p + h p) v q' → IsAxisGood (fun p ↦ f p + h p) v q' := by
    refine (hK.diff hO).induction_on ⟨1, one_pos, fun h _ q' hq' ↦ hq'.elim⟩ ?_ ?_ fun q hq ↦ ?_
    · rintro s t hst ⟨δ, hδ, ht⟩
      exact ⟨δ, hδ, fun h hh q' hq' ↦ ht h hh q' (hst hq')⟩
    · rintro s t ⟨δ, hδ, hs⟩ ⟨δ', hδ', ht⟩
      refine ⟨min δ δ', lt_min hδ hδ', fun h hh q' hq' ↦ hq'.elim
        (hs h (hh.mono (min_le_left _ _)) q') (ht h (hh.mono (min_le_right _ _)) q')⟩
    · obtain ⟨δ, hδ, N, hN, hgood⟩ := hloc q hq
      exact ⟨N, nhdsWithin_le_nhds hN, δ, hδ, hgood⟩
  obtain ⟨δ, hδ, hgood⟩ := key
  exact ⟨δ, hδ, fun h hh q hq hp hg ↦ by_contra fun hqO ↦ hg (hgood h hh q ⟨hq, hqO⟩ hp)⟩

omit [TopologicalSpace P] in
/-- The derivative along fibres of a multiple by a function of the parameter. -/
theorem fibreDeriv_smul_param {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × P → F} (c : P → ℝ) :
    (fibreDeriv fun q ↦ c q.2 • g q) = fun q ↦ c q.2 • fibreDeriv g q :=
  funext fun q ↦ congrFun (fderiv_const_smul_field (c q.2)) q.1

/-- **Small multiples.** The small multiples by functions of the parameter of a compactly supported
family are small on the axis. -/
theorem exists_isAxisSmall_coeff (v : Z) {g : ((ℝ × Y) × Z) × P → ℝ}
    (hg : IsSmoothAlongFibres g univ) {S : Set (((ℝ × Y) × Z) × P)} (hS : IsCompact S)
    (hSc : IsClosed S) (h0 : ∀ q ∉ S, g q = 0) :
    ∃ B, 0 ≤ B ∧ ∀ (c : P → ℝ) (δ : ℝ), Continuous c → (∀ p, |c p| ≤ δ) →
      IsAxisSmall v (B * δ) (fun q ↦ c q.2 * g q) := by
  have h₁ := hg.fibreDeriv isOpen_univ
  have h₂ := h₁.fibreDeriv isOpen_univ
  have h0₁ := fibreDeriv_eq_zero_off hSc h0
  have h0₂ := fibreDeriv_eq_zero_off hSc h0₁
  obtain ⟨B₀, hB₀, hg₀⟩ := exists_norm_le_of_support hg.continuousOn hS h0
  obtain ⟨B₁, hB₁, hg₁⟩ := exists_norm_le_of_support h₁.continuousOn hS h0₁
  obtain ⟨B₂, hB₂, hg₂⟩ := exists_norm_le_of_support h₂.continuousOn hS h0₂
  obtain ⟨B₃, hB₃, hg₃⟩ := exists_norm_le_of_support (h₂.fibreDeriv isOpen_univ).continuousOn hS
    (fibreDeriv_eq_zero_off hSc h0₂)
  refine ⟨B₀ + B₁ + B₂ * (1 + ‖v‖ * ‖v‖) + B₃, by positivity, fun c δ hc hcδ ↦ ?_⟩
  set B := B₀ + B₁ + B₂ * (1 + ‖v‖ * ‖v‖) + B₃
  have hv := mul_nonneg hB₂ (mul_self_nonneg ‖v‖)
  have le : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : P) (x : F) {b : ℝ},
      ‖x‖ ≤ b → ‖c p • x‖ ≤ b * δ := fun {F} _ _ p x b hx ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_comm b]
    exact mul_le_mul (hcδ p) hx (norm_nonneg _) ((abs_nonneg _).trans (hcδ p))
  refine ⟨CobordismGeneral.Sites.isSmoothAlongFibres_smul_param hg hc, fun q ↦ ?_, fun q ↦ ?_,
    fun q a ↦ ?_, fun q a b d ↦ ?_, fun q ↦ ?_⟩
  all_goals
    have hδ : 0 ≤ δ := (abs_nonneg _).trans (hcδ q.2)
  · exact (le q.2 (g q) (hg₀ q)).trans (mul_le_mul_of_nonneg_right (by nlinarith) hδ)
  all_goals
    simp only [← smul_eq_mul, fibreDeriv_smul_param, smul_apply]
  · exact (le q.2 _ (hg₁ q)).trans (mul_le_mul_of_nonneg_right (by nlinarith) hδ)
  · refine (le q.2 _ (b := B₂ * ‖a‖) ?_).trans ?_
    · exact ((fibreDeriv (fibreDeriv g) q).le_of_opNorm_le (hg₂ q) _).trans
        (by simp [Prod.norm_def])
    · rw [smul_eq_mul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hδ)
        (norm_nonneg _)
  · set T := fibreDeriv (fibreDeriv (fibreDeriv g)) q
    refine (le q.2 (T (inner₁ a) (inner₁ b) (inner₁ d))
      (b := B₃ * (‖a‖ * ‖b‖ * ‖d‖)) ?_).trans ?_
    · calc ‖T (inner₁ a) (inner₁ b) (inner₁ d)‖
          ≤ ‖T‖ * ‖inner₁ (Z := Z) a‖ * ‖inner₁ (Z := Z) b‖ * ‖inner₁ (Z := Z) d‖ := by
            refine ((T (inner₁ a) (inner₁ b)).le_opNorm _).trans ?_
            gcongr
            exact ((T (inner₁ a)).le_opNorm _).trans (by gcongr; exact T.le_opNorm _)
        _ ≤ B₃ * (‖a‖ * ‖b‖ * ‖d‖) := by
            simp only [inner₁, Prod.norm_mk, norm_zero, norm_nonneg, max_eq_left, mul_assoc]
            exact mul_le_mul_of_nonneg_right (hg₃ q) (by positivity)
    · rw [smul_eq_mul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hδ)
        (by positivity)
  · set H := fibreDeriv (fibreDeriv g) q
    have hH : ‖H (0, v) (0, v)‖ ≤ B₂ * (‖v‖ * ‖v‖) := by
      refine ((H (0, v)).le_opNorm _).trans ?_
      rw [← mul_assoc, show ‖((0, v) : (ℝ × Y) × Z)‖ = ‖v‖ by simp [Prod.norm_def]]
      gcongr
      exact (H.le_of_opNorm_le (hg₂ q) _).trans (by simp [Prod.norm_def])
    refine neg_le_of_abs_le ((le q.2 _ hH).trans ?_)
    exact mul_le_mul_of_nonneg_right (by nlinarith) hδ

/-- The derivative along the first factor of the vectors. -/
theorem fibreDeriv_apply_left {A B F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : (A × B) × P → F} (hG : IsSmoothAlongFibres G univ) (q : (A × B) × P) (x : A) :
    fibreDeriv G q (x, 0) = fderiv ℝ (fun a ↦ G ((a, q.1.2), q.2)) q.1.1 x := by
  have h : HasFDerivAt (fun a ↦ G ((a, q.1.2), q.2))
      ((fibreDeriv G q).comp (ContinuousLinearMap.inl ℝ A B)) q.1.1 :=
    HasFDerivAt.comp (g := fun e ↦ G (e, q.2)) q.1.1 (hG.hasFDerivAt (mem_univ q))
      (hasFDerivAt_prodMk_left q.1.1 q.1.2)
  rw [h.fderiv]
  rfl

/-- The derivative along the second factor of the vectors. -/
theorem fibreDeriv_apply_right {A B F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : (A × B) × P → F} (hG : IsSmoothAlongFibres G univ) (q : (A × B) × P) (x : B) :
    fibreDeriv G q (0, x) = fderiv ℝ (fun b ↦ G ((q.1.1, b), q.2)) q.1.2 x := by
  have h : HasFDerivAt (fun b ↦ G ((q.1.1, b), q.2))
      ((fibreDeriv G q).comp (ContinuousLinearMap.inr ℝ A B)) q.1.2 :=
    HasFDerivAt.comp (g := fun e ↦ G (e, q.2)) q.1.2 (hG.hasFDerivAt (mem_univ q))
      (hasFDerivAt_prodMk_right q.1.1 q.1.2)
  rw [h.fderiv]
  rfl

section Product

variable {χ : ℝ × Y → ℝ} {ψ : Z × P → ℝ} (hχ : ContDiff ℝ ∞ χ) (hψ : IsSmoothAlongFibres ψ univ)
include hχ hψ

/-- A product of a function of the treated coordinates and one of the others is smooth. -/
theorem isSmoothAlongFibres_product :
    IsSmoothAlongFibres (fun q : ((ℝ × Y) × Z) × P ↦ χ q.1.1 * ψ (q.1.2, q.2)) univ :=
  HigherBord.isSmoothAlongFibres_smul isOpen_univ
    (IsSmoothAlongFibres.of_contDiff (g := fun x : (ℝ × Y) × Z ↦ χ x.1) (hχ.comp contDiff_fst))
    (hψ.comp (IsSmoothAlongFibres.of_contDiff (g := fun x : (ℝ × Y) × Z ↦ x.2) contDiff_snd)
      isOpen_univ isOpen_univ fun _ _ ↦ trivial)

/-- The first derivative of a product. -/
theorem fibreDeriv_product :
    (fibreDeriv fun q : ((ℝ × Y) × Z) × P ↦ χ q.1.1 * ψ (q.1.2, q.2)) =
      fun q ↦ χ q.1.1 • (fibreDeriv ψ (q.1.2, q.2)).comp (ContinuousLinearMap.snd ℝ (ℝ × Y) Z) +
        ψ (q.1.2, q.2) • (fderiv ℝ χ q.1.1).comp (ContinuousLinearMap.fst ℝ (ℝ × Y) Z) :=
  funext fun q ↦
    (((hχ.differentiable (by simp) _).hasFDerivAt.comp q.1 hasFDerivAt_fst).mul
      (HasFDerivAt.comp (g := fun z ↦ ψ (z, q.2)) q.1
        (hψ.hasFDerivAt (q := (q.1.2, q.2)) trivial) hasFDerivAt_snd)).fderiv

/-- The Hessian of a product on a treated vector. -/
theorem hessian_product_inner (q : ((ℝ × Y) × Z) × P) (a : ℝ × Y) (x : (ℝ × Y) × Z) :
    fibreDeriv (fibreDeriv fun q ↦ χ q.1.1 * ψ (q.1.2, q.2)) q (inner₁ a) x =
      fderiv ℝ χ q.1.1 a * fibreDeriv ψ (q.1.2, q.2) x.2 +
        ψ (q.1.2, q.2) * fderiv ℝ (fderiv ℝ χ) q.1.1 a x.1 := by
  have hs := isSmoothAlongFibres_product hχ hψ
  have hχ₁ : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right le_rfl
  let π₁ := ContinuousLinearMap.fst ℝ (ℝ × Y) Z
  let π₂ := ContinuousLinearMap.snd ℝ (ℝ × Y) Z
  rw [fibreDeriv_apply_left (hs.fibreDeriv isOpen_univ) q a, fibreDeriv_product hχ hψ]
  have hc : HasFDerivAt (fun y : ℝ × Y ↦ χ y • (fibreDeriv ψ (q.1.2, q.2)).comp π₂ +
      ψ (q.1.2, q.2) • (fderiv ℝ χ y).comp π₁) _ q.1.1 :=
    ((hχ.differentiable (by simp) _).hasFDerivAt.smul_const
      ((fibreDeriv ψ (q.1.2, q.2)).comp π₂)).add
      (((hχ₁.differentiable (by simp) _).hasFDerivAt.clm_comp
        (hasFDerivAt_const π₁ q.1.1)).const_smul (ψ (q.1.2, q.2)))
  rw [hc.fderiv]
  simp [π₁, π₂]

/-- The third derivative of a product on treated vectors. -/
theorem cubic_product_inner (q : ((ℝ × Y) × Z) × P) (a b d : ℝ × Y) :
    fibreDeriv (fibreDeriv (fibreDeriv fun q ↦ χ q.1.1 * ψ (q.1.2, q.2))) q (inner₁ a) (inner₁ b)
        (inner₁ d) = ψ (q.1.2, q.2) * fderiv ℝ (fderiv ℝ (fderiv ℝ χ)) q.1.1 a b d := by
  have hs := isSmoothAlongFibres_product hχ hψ
  have hχ₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ χ)) :=
    (hχ.fderiv_right (m := ∞) le_rfl).fderiv_right le_rfl
  set h : ((ℝ × Y) × Z) × P → ℝ := fun q ↦ χ q.1.1 * ψ (q.1.2, q.2)
  have hs₂ := (hs.fibreDeriv isOpen_univ).fibreDeriv isOpen_univ
  have hfun : ∀ y : ℝ × Y, fibreDeriv (fibreDeriv h) ((y, q.1.2), q.2) (inner₁ b) (inner₁ d) =
      ψ (q.1.2, q.2) * fderiv ℝ (fderiv ℝ χ) y b d := fun y ↦ by
    simp [h, hessian_product_inner hχ hψ ((y, q.1.2), q.2) b (inner₁ d)]
  have hl := ((HasFDerivAt.comp
    (g := fun e ↦ fibreDeriv (fibreDeriv h) (e, q.2)) q.1.1 (hs₂.hasFDerivAt (mem_univ q))
    (hasFDerivAt_prodMk_left q.1.1 q.1.2)).clm_apply
      (hasFDerivAt_const (inner₁ b) q.1.1)).clm_apply (hasFDerivAt_const (inner₁ d) q.1.1)
  have hr := (((hχ₂.differentiable (by simp) _).hasFDerivAt.clm_apply
    (hasFDerivAt_const b q.1.1)).clm_apply (hasFDerivAt_const d q.1.1)).const_mul
      (ψ (q.1.2, q.2))
  have := DFunLike.congr_fun
    ((hl.congr_of_eventuallyEq (.of_eq (funext fun y ↦ (hfun y).symm))).unique hr) a
  simpa using this

/-- The Hessian of a product along one of the other vectors. -/
theorem hessian_product_snd (v : Z) (q : ((ℝ × Y) × Z) × P) :
    fibreDeriv (fibreDeriv fun q ↦ χ q.1.1 * ψ (q.1.2, q.2)) q (0, v) (0, v) =
      χ q.1.1 * fibreDeriv (fibreDeriv ψ) (q.1.2, q.2) v v := by
  have hs := isSmoothAlongFibres_product hχ hψ
  let π₁ := ContinuousLinearMap.fst ℝ (ℝ × Y) Z
  let π₂ := ContinuousLinearMap.snd ℝ (ℝ × Y) Z
  rw [fibreDeriv_apply_right (hs.fibreDeriv isOpen_univ) q v, fibreDeriv_product hχ hψ]
  have hc : HasFDerivAt (fun z : Z ↦ χ q.1.1 • (fibreDeriv ψ (z, q.2)).comp π₂ +
      ψ (z, q.2) • (fderiv ℝ χ q.1.1).comp π₁) _ q.1.2 :=
    (((((hψ.fibreDeriv isOpen_univ).hasFDerivAt (q := (q.1.2, q.2)) trivial).clm_comp
      (hasFDerivAt_const π₂ q.1.2))).const_smul (χ q.1.1)).add
      ((hψ.hasFDerivAt (q := (q.1.2, q.2)) trivial).smul_const
        ((fderiv ℝ χ q.1.1).comp π₁))
  rw [hc.fderiv]
  simp [π₁, π₂]

end Product

/-- **A function of the other coordinates cut off in the treated ones.** If a function of `z` is
small in first order and at most slightly concave along `v`, its product with a non-negative
compactly supported function of the treated coordinates is small on the axis. -/
theorem exists_isAxisSmall_product (v : Z) {χ : ℝ × Y → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ0 : ∀ y, 0 ≤ χ y) :
    ∃ B, 0 ≤ B ∧ ∀ (ψ : Z × P → ℝ) (η : ℝ), IsSmoothAlongFibres ψ univ →
      (∀ q, |ψ q| ≤ η ∧ ‖fibreDeriv ψ q‖ ≤ η) →
      (∀ q, -η ≤ fibreDeriv (fibreDeriv ψ) q v v) →
      IsAxisSmall v (B * η) (fun q ↦ χ q.1.1 * ψ (q.1.2, q.2)) := by
  have hχ₁ : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right le_rfl
  have hχ₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ χ)) := hχ₁.fderiv_right le_rfl
  obtain ⟨B₀, hB₀⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨B₁, hB₁⟩ := hχ₁.continuous.bounded_above_of_compact_support (hχc.fderiv ℝ)
  obtain ⟨B₂, hB₂⟩ := hχ₂.continuous.bounded_above_of_compact_support
    ((hχc.fderiv ℝ).fderiv ℝ)
  obtain ⟨B₃, hB₃⟩ := (hχ₂.fderiv_right (m := ∞) le_rfl).continuous.bounded_above_of_compact_support
    (((hχc.fderiv ℝ).fderiv ℝ).fderiv ℝ)
  have p₀ := (norm_nonneg _).trans (hB₀ 0)
  have p₁ := (norm_nonneg _).trans (hB₁ 0)
  have p₂ := (norm_nonneg _).trans (hB₂ 0)
  have p₃ := (norm_nonneg _).trans (hB₃ 0)
  refine ⟨B₀ + B₁ + B₂ + B₃, by positivity, fun ψ η hψ hψη hψv ↦ ?_⟩
  have hs := isSmoothAlongFibres_product hχ hψ
  have hη : ∀ q : ((ℝ × Y) × Z) × P, 0 ≤ η := fun q ↦
    (abs_nonneg _).trans (hψη (q.1.2, q.2)).1
  refine ⟨hs, fun q ↦ ?_, fun q ↦ ?_, fun q a ↦ ?_, fun q a b d ↦ ?_, fun q ↦ ?_⟩
  all_goals
    have hη₀ := hη q
    obtain ⟨hψ₀, hψ₁⟩ := hψη (q.1.2, q.2)
  · rw [abs_mul]
    calc |χ q.1.1| * |ψ (q.1.2, q.2)| ≤ B₀ * η := mul_le_mul (hB₀ _) hψ₀ (abs_nonneg _) p₀
      _ ≤ _ := by gcongr; linarith
  · rw [fibreDeriv_product hχ hψ]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    calc _ ≤ ‖χ q.1.1‖ * (η * ‖x‖) + |ψ (q.1.2, q.2)| * (B₁ * ‖x‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
          · gcongr
            exact ((fibreDeriv ψ _).le_of_opNorm_le hψ₁ _).trans (by gcongr; exact norm_snd_le x)
          · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact ((fderiv ℝ χ _).le_of_opNorm_le (hB₁ _) _).trans (by gcongr; exact norm_fst_le x)
      _ ≤ B₀ * (η * ‖x‖) + η * (B₁ * ‖x‖) := by gcongr; exact hB₀ _
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (add_nonneg p₂ p₃) hη₀) (norm_nonneg x)]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [hessian_product_inner hχ hψ]
    calc _ ≤ (B₁ * ‖a‖) * (η * ‖x‖) + η * (B₂ * ‖a‖ * ‖x‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
          · exact mul_le_mul ((fderiv ℝ χ _).le_of_opNorm_le (hB₁ _) _)
              (((fibreDeriv ψ _).le_of_opNorm_le hψ₁ _).trans (by gcongr; exact norm_snd_le x))
              (norm_nonneg _) (by positivity)
          · refine mul_le_mul hψ₀ ((ContinuousLinearMap.le_of_opNorm_le _
              ((fderiv ℝ (fderiv ℝ χ) _).le_of_opNorm_le (hB₂ _) a) _).trans
                (by gcongr; exact norm_fst_le x)) (norm_nonneg _) hη₀
      _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg p₀ p₃) hη₀) (norm_nonneg a))
            (norm_nonneg x)]
  · rw [cubic_product_inner hχ hψ, abs_mul]
    calc _ ≤ η * (B₃ * (‖a‖ * ‖b‖ * ‖d‖)) := by
          refine mul_le_mul hψ₀ ?_ (abs_nonneg _) hη₀
          refine ((Real.norm_eq_abs _).symm.trans_le ((ContinuousLinearMap.le_of_opNorm_le _
            (ContinuousLinearMap.le_of_opNorm_le _
              ((fderiv ℝ (fderiv ℝ (fderiv ℝ χ)) _).le_of_opNorm_le (hB₃ _) a) b) d))).trans_eq ?_
          ring
      _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg (add_nonneg (add_nonneg p₀ p₁) p₂) hη₀)
            (mul_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg d))]
  · rw [hessian_product_snd hχ hψ v q]
    have := mul_le_mul_of_nonneg_left (hψv (q.1.2, q.2)) (hχ0 q.1.1)
    have := hB₀ q.1.1
    rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 _)] at this
    nlinarith

end CobordismGeneral.FramedFunctions
