/-
A field along which a height increases between its two ends.
-/
import Canon.Lemmas.Bordism.FlowLine
import Canon.Lemmas.Sutured.DiagramOfField.SuturedFlow
import Canon.Lemmas.Sutured.DiagramOfField.LevelTime

/-!
# Fields with an increasing height

Between the ends `±1` of the height such a field, slowed down, has a height flow, so its integral
curves are pieces of orbits: the height rises along them, strictly where it passes the level zero,
two of them that meet are equal, and an interior point stays interior until the height is extreme.
Reversing the field and the height gives another such field.

## Main definitions

* `Sutured.Nice.IsHeightField w f`.

## Main results

* `Sutured.Nice.IsHeightField.monotoneOn`, `Sutured.Nice.IsHeightField.height_pos_of_level`.
* `Sutured.Nice.IsHeightField.eqOn_of_eq`.
* `Sutured.Nice.IsHeightField.exists_flow_curve`, `Sutured.Nice.IsHeightField.mem_interior_iff`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The smooth field `w` has, slowed down towards the extreme values `±1` of the height `f`, a
height flow; it has no zero at the level zero and no integral curve stays at an extreme height. -/
structure IsHeightField (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) : Prop where
  /-- The field is smooth. -/
  contMDiff_field :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)
  /-- The height is smooth. -/
  contMDiff_height : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f
  /-- The height has values between `-1` and `1`. -/
  mem_Icc : ∀ q, f q ∈ Icc (-1 : ℝ) 1
  /-- The field slowed down beyond any levels has a height flow. -/
  exists_flow : ∀ s : ℝ, 0 ≤ s → s < 1 → ∃ (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Θ : ℝ → M → M),
    IsHeightFlow v f Θ ∧ (∀ q, |f q| ≤ s → v q = w q) ∧ ∀ q, |f q| < 1 → (v q = 0 ↔ w q = 0)
  /-- No zero is at the level zero. -/
  ne_zero : ∀ q, f q = 0 → w q ≠ 0
  /-- No curve stays at an extreme height. -/
  exists_abs_lt : ∀ (c : ℝ → M) (a b : ℝ), a < b → IsMIntegralCurveOn c w (Icc a b) →
    ∃ s ∈ Icc a b, |f (c s)| < 1

namespace IsHeightField

variable {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} (h : IsHeightField w f)
  {c : ℝ → M} {a b : ℝ}

include h

omit h [IsManifold (𝓡∂ 3) ∞ M] in
/-- A curve of a field run backwards is one of the opposite field. -/
theorem isMIntegralCurveOn_neg {u : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hc : IsMIntegralCurveOn c u (Icc a b)) :
    IsMIntegralCurveOn (c ∘ (· * (-1))) (fun q => -u q) (Icc (-b) (-a)) := by
  have h1 := hc.comp_mul (-1)
  simp only [neg_smul, one_smul] at h1
  exact h1.mono fun t ht => show t * -1 ∈ Icc a b from
    ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The velocity of the height along a curve of the field is not negative. -/
theorem mfderiv_nonneg {t : ℝ} (hc : IsMIntegralCurveAt c w t) :
    0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (w (c t))) := by
  have hd : HasDerivAt (fun s => f (c s))
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (w (c t))) t :=
    Manifold.hasDerivAt_comp_of_hasMFDerivAt ((h.contMDiff_height _).mdifferentiableAt (by simp))
      hc.hasMFDerivAt
  rcases (abs_le.2 (h.mem_Icc (c t))).lt_or_eq with hlt | heq
  · obtain ⟨v, Θ, hΘ, hv, hv0⟩ := h.exists_flow _ (abs_nonneg _) hlt
    by_cases hw : w (c t) = 0
    · rw [hw]
      exact le_of_eq (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t)).map_zero.symm
    · have := hΘ.mfderiv_pos _ fun e => hw ((hv0 _ hlt).1 e)
      rw [hv _ le_rfl] at this
      exact this.le
  · refine le_of_eq (Eq.symm ?_)
    rcases (abs_eq one_pos.le).1 heq with e | e
    · exact (show IsLocalMax (fun s => f (c s)) t from Eventually.of_forall fun s =>
        (h.mem_Icc (c s)).2.trans e.ge).hasDerivAt_eq_zero hd
    · exact (show IsLocalMin (fun s => f (c s)) t from Eventually.of_forall fun s =>
        e.le.trans (h.mem_Icc (c s)).1).hasDerivAt_eq_zero hd

/-- At a point of height zero the height increases along the field. -/
theorem mfderiv_pos_of_level {q : M} (hq : f q = 0) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) := by
  obtain ⟨v, Θ, hΘ, hv, hv0⟩ := h.exists_flow 0 le_rfl zero_lt_one
  have h0 : |f q| ≤ 0 := by simp [hq]
  have := hΘ.mfderiv_pos q (by rw [hv q h0]; exact h.ne_zero q hq)
  rwa [hv q h0] at this

/-- Interior points are not at an extreme height. -/
theorem abs_lt_one {q : M} (hq : q ∈ (𝓡∂ 3).interior M) : |f q| < 1 := by
  obtain ⟨v, Θ, hΘ, -, -⟩ := h.exists_flow 0 le_rfl zero_lt_one
  exact hΘ.abs_lt_one q hq

/-- The height does not fall along a curve of the field. -/
theorem monotoneOn (hc : IsMIntegralCurveOn c w (Icc a b)) : MonotoneOn (f ∘ c) (Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (h.contMDiff_height.continuous.comp_continuousOn hc.continuousOn)
    (fun t ht => (Manifold.hasDerivAt_comp_of_hasMFDerivAt
      ((h.contMDiff_height _).mdifferentiableAt (by simp))
      (hc.isMIntegralCurveAt (Filter.mem_of_superset (isOpen_interior.mem_nhds ht)
        interior_subset)).hasMFDerivAt).hasDerivWithinAt)
    fun t ht => h.mfderiv_nonneg (hc.isMIntegralCurveAt (Filter.mem_of_superset
      (isOpen_interior.mem_nhds ht) interior_subset))

omit h in
/-- Reversing the field and the height gives a field with an increasing height. -/
theorem neg (h : IsHeightField w f) : IsHeightField (fun q => -w q) fun q => -f q where
  contMDiff_field := by simpa using h.contMDiff_field.const_smul_section (a := (-1 : ℝ))
  contMDiff_height := h.contMDiff_height.neg
  mem_Icc q := ⟨by linarith [(h.mem_Icc q).2], by linarith [(h.mem_Icc q).1]⟩
  exists_flow s hs hs1 := by
    obtain ⟨v, Θ, hΘ, hv, hv0⟩ := h.exists_flow s hs hs1
    exact ⟨fun q => -v q, fun t q => Θ (-t) q, hΘ.neg,
      fun q hq => congrArg Neg.neg (hv q (by simpa using hq)),
      fun q hq => neg_eq_zero.trans ((hv0 q (by simpa using hq)).trans neg_eq_zero.symm)⟩
  ne_zero q hq := neg_ne_zero.2 (h.ne_zero q (neg_eq_zero.1 hq))
  exists_abs_lt c a b hab hc := by
    have h1 := isMIntegralCurveOn_neg hc
    simp only [neg_neg] at h1
    obtain ⟨s, hs, hlt⟩ := h.exists_abs_lt _ (-b) (-a) (by linarith) h1
    exact ⟨s * -1, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simpa using hlt⟩

/-- A curve that starts at the level zero is above it afterwards. -/
theorem height_pos_of_level (hc : IsMIntegralCurveOn c w (Icc a b)) (hab : a < b)
    (ha : f (c a) = 0) : 0 < f (c b) := by
  have hmono := h.monotoneOn hc
  have hd : HasDerivWithinAt (f ∘ c)
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c a) (w (c a))) (Icc a b) a := by
    have h1 := (((h.contMDiff_height (c a)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt a (hc a (left_mem_Icc.2 hab.le)))
    rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at h1
    refine hasDerivWithinAt_iff_hasFDerivWithinAt.2 (h1.congr_fderiv ?_)
    refine ContinuousLinearMap.ext_ring ?_
    show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c a) ((1 : ℝ) • w (c a)) = _
    rw [one_smul]
    exact (one_smul ℝ _).symm
  by_contra hle
  push Not at hle
  have hzero : EqOn (f ∘ c) (fun _ => (0 : ℝ)) (Icc a b) := fun x hx =>
    le_antisymm ((hmono hx (right_mem_Icc.2 hab.le) hx.2).trans hle)
      (ha.symm.le.trans (hmono (left_mem_Icc.2 hab.le) hx hx.1))
  have h0 : HasDerivWithinAt (f ∘ c) 0 (Icc a b) a :=
    (hasDerivWithinAt_const a (Icc a b) (0 : ℝ)).congr hzero (hzero (left_mem_Icc.2 hab.le))
  exact (h.mfderiv_pos_of_level ha).ne'
    ((uniqueDiffOn_Icc hab a (left_mem_Icc.2 hab.le)).eq_deriv _ hd h0)

/-- A curve that ends at the level zero is below it before. -/
theorem height_neg_of_level (hc : IsMIntegralCurveOn c w (Icc a b)) (hab : a < b)
    (hb : f (c b) = 0) : f (c a) < 0 := by
  have := h.neg.height_pos_of_level (isMIntegralCurveOn_neg hc) (neg_lt_neg hab)
    (by simpa using hb)
  simpa using this

variable [T2Space M]

/-- Two curves of the field that meet are equal. -/
theorem eqOn_of_eq {c' : ℝ → M} (hc : IsMIntegralCurveOn c w (Icc a b))
    (hc' : IsMIntegralCurveOn c' w (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) (he : c s = c' s) :
    EqOn c c' (Icc a b) := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  intro t ht
  rcases le_total s t with hst | hts
  · exact Manifold.eqOn_Icc_of_isMIntegralCurveOn (hc.mono (Icc_subset_Icc_left hs.1))
      (hc'.mono (Icc_subset_Icc_left hs.1))
      (fun u _ => (h.contMDiff_field.of_le (by simp)).contMDiffAt) he ⟨hst, ht.2⟩
  · have h1 := isMIntegralCurveOn_neg (hc.mono (Icc_subset_Icc_right hs.2))
    have h2 := isMIntegralCurveOn_neg (hc'.mono (Icc_subset_Icc_right hs.2))
    have := Manifold.eqOn_Icc_of_isMIntegralCurveOn h1 h2
      (fun u _ => (h.neg.contMDiff_field.of_le (by simp)).contMDiffAt) (by simpa using he)
      (show -t ∈ Icc (-s) (-a) from ⟨by linarith, by linarith [ht.1]⟩)
    simpa using this

/-- Away from the extreme heights a curve of the field is a piece of an orbit of a height flow
that agrees with it on any given range of levels. -/
theorem exists_flow_curve {s : ℝ} (hs : s < 1) (hc : IsMIntegralCurveOn c w (Icc a b))
    (hlt : ∀ t ∈ Icc a b, |f (c t)| < 1) :
    ∃ (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Θ : ℝ → M → M) (r : ℝ), IsHeightFlow v f Θ ∧
      0 ≤ r ∧ s ≤ r ∧ r < 1 ∧ (∀ q, |f q| ≤ r → v q = w q) ∧
      (∀ t ∈ Icc a b, |f (c t)| ≤ r) ∧
      ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, c t = Θ (t - u) (c u) := by
  obtain ⟨r, hr0, hsr, hr1, hr⟩ : ∃ r, 0 ≤ r ∧ s ≤ r ∧ r < 1 ∧ ∀ t ∈ Icc a b, |f (c t)| ≤ r := by
    rcases (Icc a b).eq_empty_or_nonempty with he | hne
    · exact ⟨max s 0, le_max_right _ _, le_max_left _ _, max_lt hs one_pos,
        fun t ht => by simp [he] at ht⟩
    · obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
        (continuous_abs.comp_continuousOn
          (h.contMDiff_height.continuous.comp_continuousOn hc.continuousOn))
      exact ⟨max (max s 0) |f (c t₀)|, (le_max_right _ _).trans (le_max_left _ _),
        (le_max_left _ _).trans (le_max_left _ _), max_lt (max_lt hs one_pos) (hlt t₀ ht₀),
        fun t ht => (hmax ht).trans (le_max_right _ _)⟩
  obtain ⟨v, Θ, hΘ, hv, -⟩ := h.exists_flow r hr0 hr1
  have hcv : IsMIntegralCurveOn c v (Icc a b) := fun t ht => by
    have := hc t ht
    rwa [← hv _ (hr t ht)] at this
  refine ⟨v, Θ, r, hΘ, hr0, hsr, hr1, hv, hr, fun t ht u hu => ?_⟩
  rw [hΘ.eq_flow_of_Icc hcv ht, hΘ.eq_flow_of_Icc hcv hu, ← hΘ.map_add, sub_add_sub_cancel]

/-- A curve away from the extreme heights is in the interior throughout or nowhere. -/
theorem mem_interior_iff (hc : IsMIntegralCurveOn c w (Icc a b))
    (hlt : ∀ t ∈ Icc a b, |f (c t)| < 1) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    c t ∈ (𝓡∂ 3).interior M ↔ c s ∈ (𝓡∂ 3).interior M := by
  obtain ⟨v, Θ, r, hΘ, -, -, -, -, -, he⟩ := h.exists_flow_curve (s := 0) zero_lt_one hc hlt
  rw [he t ht s hs]
  exact hΘ.mem_interior_iff _ _

end IsHeightField

end Sutured.Nice
