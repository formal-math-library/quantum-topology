/-
The choices for folding a descending diagram.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Fold.Component
import Canon.Lemmas.BranchedCover.ThreeFold.Fold.Parameter
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.Finite

/-!
# Choices for folding a descending diagram

Windows at the base points, directions of the fingers missing the sites, and the two centres:
one to the right of everything for the components and one to the left for the circles, both
below everything and in general position with the sites.

## Main definitions

* `BranchedCover.DescendingDiagram.FoldChoice`.

## Main results

* `BranchedCover.DescendingDiagram.nonempty_foldChoice`.
* `BranchedCover.DescendingDiagram.eventually_site`: thin circles meet the shadow only at their
  sites.
-/

open Set Function Filter
open scoped ContDiff ComplexConjugate Topology

noncomputable section

namespace BranchedCover

/-- A property that holds near the origin of the plane holds on all small squares. -/
theorem eventually_forall_abs_le {P : ℝ → ℝ → Prop} (h : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), P p.1 p.2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v v', |v| ≤ ε → |v'| ≤ ε → P v v' := by
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr)] with ε hε v v' hv hv'
  exact hP (y := (v, v')) (by
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (hv.trans_lt hε) (hv'.trans_lt hε))

namespace DescendingDiagram

variable (D : DescendingDiagram)

/-- The shadow of a component. -/
def shadowCurve (k : Fin D.numComponents) (t : ℝ) : ℂ :=
  (D.curve k t).1

/-- The shadow of a component is smooth. -/
theorem contDiff_shadowCurve (k : Fin D.numComponents) : ContDiff ℝ ∞ (D.shadowCurve k) :=
  contDiff_fst.comp (D.contDiff_curve k)

/-- The shadow of a component is periodic. -/
theorem periodic_shadowCurve (k : Fin D.numComponents) : Periodic (D.shadowCurve k) 1 :=
  fun t => by simp only [shadowCurve, D.periodic_curve k t]

/-- Parameters of one visit give one point. -/
theorem curve_eq_of_sameVisit {p q : Fin D.numComponents × ℝ} (h : SameVisit p q) :
    D.curve q.1 q.2 = D.curve p.1 p.2 := by
  obtain ⟨h1, k, h2⟩ := h
  rw [← h1, h2]
  simpa using (D.periodic_curve p.1).int_mul k p.2

/-- The base point is no site. -/
theorem base_ne_sitePoint (k : Fin D.numComponents) (j : Fin D.numSites) :
    D.shadowCurve k 0 ≠ D.sitePoint j := fun h => by
  obtain ⟨e1, i1, f1⟩ := D.base_simple k (D.visit j).1 h
  obtain ⟨e2, i2, f2⟩ := D.base_simple k (D.visit j).2 (h.trans (D.visit_shadow j))
  exact D.visit_ne j ⟨e1.symm.trans e2, i2 - i1, by push_cast; linarith⟩

/-- The velocity at the base point is vertical. -/
theorem deriv_base_im_ne_zero (k : Fin D.numComponents) :
    (deriv (D.shadowCurve k) 0).im ≠ 0 := by
  have hd := ((D.contDiff_shadowCurve k).differentiable (by simp) 0).hasDerivAt
  have hre : HasDerivAt (fun t => (D.shadowCurve k t).re) (deriv (D.shadowCurve k) 0).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have hmax : IsLocalMax (fun t => (D.shadowCurve k t).re) 0 := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with t ht
    rcases lt_trichotomy t 0 with h | h | h
    · rw [← D.periodic_shadowCurve k t]
      exact (D.re_lt_base k (t + 1) ⟨by linarith [ht.1], by linarith⟩).le
    · rw [h]
    · exact (D.re_lt_base k t ⟨h, ht.2⟩).le
  intro him
  exact D.deriv_shadow_ne_zero k 0
    (Complex.ext (hmax.hasDerivAt_eq_zero hre) him)

/-- A neighbourhood of the base point is free of crossings. -/
theorem eventually_free (k : Fin D.numComponents) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q : Fin D.numComponents × ℝ,
      D.shadowCurve k s = D.shadowCurve q.1 q.2 → SameVisit (k, s) q := by
  set S := {p : Fin D.numComponents × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧
    ∃ q, ¬SameVisit p q ∧ (D.curve p.1 p.2).1 = (D.curve q.1 q.2).1}
  have hfin : (Prod.snd '' {p | p ∈ S ∧ p.1 = k} ∪
      (fun p : Fin D.numComponents × ℝ => p.2 - 1) '' S).Finite :=
    ((D.finite_crossings.subset fun p hp => hp.1).image _).union (D.finite_crossings.image _)
  have h0 : (0 : ℝ) ∉ Prod.snd '' {p | p ∈ S ∧ p.1 = k} ∪
      (fun p : Fin D.numComponents × ℝ => p.2 - 1) '' S := by
    rintro (⟨p, ⟨⟨-, q, hq, he⟩, hpk⟩, hp⟩ | ⟨p, ⟨hp, -⟩, hp'⟩)
    · rw [show p = (k, (0 : ℝ)) from Prod.ext hpk hp] at hq he
      exact hq (D.base_simple k q he)
    · simp only at hp'
      linarith [hp.2]
  filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds h0,
    Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with s hs hs1 q hq
  by_contra hne
  rcases lt_or_ge s 0 with h | h
  · refine hs (.inr ⟨(k, s + 1), ⟨⟨by linarith [hs1.1], by linarith⟩, q, fun hv => hne ?_, ?_⟩,
      by simp⟩)
    · obtain ⟨h1, i, h2⟩ := hv
      exact ⟨h1, i + 1, by push_cast; linarith⟩
    · rw [D.periodic_curve k s]
      exact hq
  · exact hs (.inl ⟨(k, s), ⟨⟨⟨h, hs1.2⟩, q, hne, hq⟩, rfl⟩, rfl⟩)

/-- **Thin circles meet the shadow only at their sites.** -/
theorem eventually_site : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j k (s v : ℝ), |v| ≤ ε →
    D.shadowCurve k s = D.sitePoint j + (v : ℂ) * D.direction j →
      v = 0 ∧ (SameVisit (D.visit j).1 (k, s) ∨ SameVisit (D.visit j).2 (k, s)) := by
  simp only [eventually_all]
  intro j k
  have key : ∀ᶠ v : ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1,
      D.shadowCurve k s = D.sitePoint j + (v : ℂ) * D.direction j → v = 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    by_cases hs : D.shadowCurve k s = D.sitePoint j
    · set f : ℝ → ℝ := fun s' =>
        ((D.shadowCurve k s' - D.sitePoint j) * conj (D.direction j)).im with hf
      have hd : HasDerivAt f (deriv (D.shadowCurve k) s * conj (D.direction j)).im s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
          ((((D.contDiff_shadowCurve k).differentiable (by simp) s).hasDerivAt.sub_const
            (D.sitePoint j)).mul_const _)
      have hne : (deriv (D.shadowCurve k) s * conj (D.direction j)).im ≠ 0 := by
        have hflip : ∀ a b : ℂ, (a * conj b).im = -(b * conj a).im := fun a b => by
          simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
          ring
        have hvis : ∀ p : Fin D.numComponents × ℝ, SameVisit p (k, s) →
            deriv (D.shadowCurve k) s = deriv (fun u => (D.curve p.1 u).1) p.2 := by
          rintro ⟨k', s'⟩ ⟨h1, i, h2⟩
          simp only at h1 h2
          subst h1
          have := (periodic_deriv (D.periodic_shadowCurve k')).int_mul i s'
          rw [mul_one] at this
          rw [h2, this]
          rfl
        rcases D.double (D.visit j).1 (D.visit j).2 (k, s) (D.visit_shadow j) hs.symm with h | h | h
        · exact absurd h (D.visit_ne j)
        · rw [hflip, neg_ne_zero, hvis _ h]
          exact (D.direction_transverse j).1
        · rw [hflip, neg_ne_zero, hvis _ h]
          exact (D.direction_transverse j).2
      have h1 := hd.eventually_ne (c := f s) hne
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [(continuous_snd.tendsto ((0 : ℝ), s)).eventually h1] with p hp he
      by_cases hp2 : p.2 = s
      · rw [hp2, hs, left_eq_add, mul_eq_zero, Complex.ofReal_eq_zero] at he
        refine he.resolve_right fun hw => (D.direction_transverse j).1 ?_
        simp [hw]
      · refine absurd ?_ (hp hp2)
        simp only [hf, hs, he, sub_self, zero_mul, Complex.zero_im, add_sub_cancel_left, mul_assoc,
          Complex.mul_conj, Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero]
    · have hc : Continuous fun p : ℝ × ℝ => D.shadowCurve k p.2 -
          (D.sitePoint j + (p.1 : ℂ) * D.direction j) := by
        have := (D.contDiff_shadowCurve k).continuous
        fun_prop
      filter_upwards [hc.continuousAt.eventually_ne (show D.shadowCurve k s -
        (D.sitePoint j + ((0 : ℝ) : ℂ) * D.direction j) ≠ 0 by simpa [sub_eq_zero] using hs)]
        with p hp he
      exact absurd (sub_eq_zero.2 he) hp
  obtain ⟨r, hr, hkey⟩ := Metric.eventually_nhds_iff.1 key
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr)] with ε hε s v hv he
  have he' : D.shadowCurve k (Int.fract s) = D.sitePoint j + (v : ℂ) * D.direction j := by
    rw [← he, ← ((D.periodic_shadowCurve k).sub_int_mul_eq (x := s) ⌊s⌋), mul_one,
      Int.self_sub_floor]
  have hv0 : v = 0 := hkey (by rw [dist_zero_right, Real.norm_eq_abs]; exact hv.trans_lt hε)
    _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ he'
  refine ⟨hv0, ?_⟩
  rw [hv0, Complex.ofReal_zero, zero_mul, add_zero] at he
  exact (D.double _ _ (k, s) (D.visit_shadow j) he.symm).resolve_left (D.visit_ne j)

/-- What is chosen to fold a diagram. -/
structure FoldChoice where
  /-- The profile of the bands. -/
  profile : ℝ → ℝ
  /-- The centre for the circles. -/
  left : ℂ
  /-- The centre for the components. -/
  right : ℂ
  /-- A bound for the shadow. -/
  bound : ℝ
  /-- The size of the windows in the plane. -/
  radius : ℝ
  /-- The choices for the components. -/
  setting : Fin D.numComponents → FoldSetting
  contDiff_profile : ContDiff ℝ ∞ profile
  profile_neg : ∀ σ, profile (-σ) = -profile σ
  deriv_profile_zero : deriv profile 0 ≠ 0
  profile_eq_one : ∀ σ, 1 ≤ σ → profile σ = 1
  profile_mem : ∀ σ, 0 < σ → profile σ ∈ Ioc (0 : ℝ) 1
  radius_pos : 0 < radius
  curve_eq : ∀ k, (setting k).curve = D.shadowCurve k
  centre_eq : ∀ k, (setting k).centre = right
  bound_eq : ∀ k, (setting k).bound = bound
  radius_eq : ∀ k, (setting k).radius = radius
  bound_nonneg : 0 ≤ bound
  sitePoint_le : ∀ j, ‖D.sitePoint j‖ + 1 ≤ bound
  free : ∀ k s, |s| ≤ (setting k).gap → ∀ q : Fin D.numComponents × ℝ,
    D.shadowCurve k s = D.shadowCurve q.1 q.2 → SameVisit (k, s) q
  far : ∀ k j, ∀ r ∈ Icc 0 (setting k).length,
    4 * radius ≤ ‖D.sitePoint j - (D.shadowCurve k 0 + (r : ℂ) * (setting k).dir)‖
  left_re : left.re < -(bound + 3 * radius)
  right_re : bound < right.re
  right_im : right.im = left.im
  left_im : left.im < -bound
  left_independent : ∀ j, ((D.sitePoint j - left) * conj (D.direction j)).im ≠ 0
  left_general : ∀ i j, i ≠ j →
    ((D.sitePoint i - left) * conj (D.sitePoint j - left)).im ≠ 0

/-- **The choices exist.** -/
theorem nonempty_foldChoice : Nonempty D.FoldChoice := by
  obtain ⟨g, hg⟩ := exists_oddPlateau
  obtain ⟨R0, hR0⟩ := (isCompact_iUnion fun k => (D.periodic_shadowCurve k).compact_of_continuous
    one_ne_zero (D.contDiff_shadowCurve k).continuous).isBounded.exists_norm_le
  have hR : ∀ k s, ‖D.shadowCurve k s‖ ≤ R0 := fun k s => hR0 _ (mem_iUnion.2 ⟨k, s, rfl⟩)
  have hRj : ∀ j, ‖D.sitePoint j‖ ≤ R0 := fun j => hR _ _
  set R := max R0 0 + 1 with hRdef
  have hR1 : R0 + 1 ≤ R := by rw [hRdef]; linarith [le_max_left R0 0]
  set M := 2 * R + 2 with hM
  have hR2 : 1 ≤ R := by rw [hRdef]; linarith [le_max_right R0 0]
  -- the direction of the fingers
  obtain ⟨α, hα⟩ := ((finite_range fun p : Fin D.numComponents × Fin D.numSites =>
    (D.sitePoint p.2 - D.shadowCurve p.1 0).im /
      (D.sitePoint p.2 - D.shadowCurve p.1 0).re).exists_notMem)
  set e : ℂ := 1 + (α : ℂ) * Complex.I
  have hne : ∀ k j (r : ℝ), D.sitePoint j ≠ D.shadowCurve k 0 + (r : ℂ) * e := fun k j r h => by
    have h' : D.sitePoint j - D.shadowCurve k 0 = (r : ℂ) * e := by rw [h, add_sub_cancel_left]
    have hr : r ≠ 0 := fun hr => D.base_ne_sitePoint k j (by
      rw [h, hr, Complex.ofReal_zero, zero_mul, add_zero])
    refine hα ⟨(k, j), ?_⟩
    simp only [h', e, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    simp [hr]
  -- the radius
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 4 * ρ ≤ 1 ∧ ∀ k j, ∀ r ∈ Icc 0 M,
      4 * ρ ≤ ‖D.sitePoint j - (D.shadowCurve k 0 + (r : ℂ) * e)‖ := by
    simp only [eventually_and, eventually_all]
    refine ⟨?_, fun k j => ?_⟩
    · filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
        with ρ hρ
      rw [mem_Iic] at hρ
      linarith
    have hc : Continuous fun r : ℝ => ‖D.sitePoint j - (D.shadowCurve k 0 + (r : ℂ) * e)‖ := by
      fun_prop
    obtain ⟨r0, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_isMinOn
      ⟨0, le_rfl, by linarith⟩ hc.continuousOn
    have hpos := norm_pos_iff.2 (sub_ne_zero.2 (hne k j r0))
    filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) <
      ‖D.sitePoint j - (D.shadowCurve k 0 + (r0 : ℂ) * e)‖ / 4 by positivity))] with ρ hρ r hr
    rw [mem_Iic] at hρ
    linarith [isMinOn_iff.1 hmin r hr]
  obtain ⟨ρ, ⟨hρ4, hfar⟩, hρ0⟩ := (hρ.and self_mem_nhdsWithin).exists
  set K := R + M * ‖e‖ + 3 * ρ
  have hK : R ≤ K := by
    have := mul_nonneg (show 0 ≤ M by linarith) (norm_nonneg e)
    linarith
  -- the centre for the circles
  set Y := -(K + 1)
  have hbad : ((⋃ j, {x : ℝ | ((D.sitePoint j - (x + Y * Complex.I)) *
      conj (D.direction j)).im = 0}) ∪ ⋃ p : Fin D.numSites × Fin D.numSites,
        {x : ℝ | p.1 ≠ p.2 ∧ ((D.sitePoint p.1 - (x + Y * Complex.I)) *
          conj (D.sitePoint p.2 - (x + Y * Complex.I))).im = 0}).Finite := by
    refine (finite_iUnion fun j => Set.Subsingleton.finite fun a ha b hb => ?_).union
      (finite_iUnion fun p => Set.Subsingleton.finite fun a ha b hb => ?_)
    · -- a direction
      have him : Y < (D.sitePoint j).im := by
        linarith [(abs_le.1 (Complex.abs_im_le_norm (D.sitePoint j))).1, hRj j]
      have hd := (D.direction_transverse j).1
      simp at ha hb
      by_cases hw : (D.direction j).im = 0
      · exfalso
        have hwr : (D.direction j).re ≠ 0 := fun h => hd (by simp [h, hw])
        rw [hw] at ha
        simp [hwr] at ha
        linarith
      · have : (a - b) * (D.direction j).im = 0 := by linear_combination ha - hb
        simpa [sub_eq_zero, hw] using this
    · -- two sites
      obtain ⟨hne', ha⟩ := ha
      obtain ⟨-, hb⟩ := hb
      have him : Y < (D.sitePoint p.1).im := by
        linarith [(abs_le.1 (Complex.abs_im_le_norm (D.sitePoint p.1))).1, hRj p.1]
      simp at ha hb
      by_cases hw : (D.sitePoint p.1).im = (D.sitePoint p.2).im
      · exfalso
        have hre : (D.sitePoint p.1).re ≠ (D.sitePoint p.2).re := fun h =>
          hne' (D.site_injective (Complex.ext h hw))
        rw [hw] at ha him
        exact mul_ne_zero (sub_pos.2 him).ne' (sub_ne_zero.2 hre.symm) (by linear_combination ha)
      · have : (a - b) * ((D.sitePoint p.2).im - (D.sitePoint p.1).im) = 0 := by
          linear_combination ha - hb
        simpa [sub_eq_zero, Ne.symm hw] using this
  obtain ⟨x, hxlt, hx⟩ := (Iio_infinite (-(R + 3 * ρ))).exists_notMem_finite hbad
  rw [mem_Iio] at hxlt
  simp only [mem_union, mem_iUnion, not_or, not_exists,
    mem_ofPred_eq, not_and] at hx
  -- the windows
  have hwin : ∀ k, ∃ F : FoldSetting, F.curve = D.shadowCurve k ∧
      F.centre = ((K + 2 : ℝ) : ℂ) + Y * Complex.I ∧ F.bound = R ∧ F.radius = ρ ∧
      F.length = M ∧ F.dir = e ∧
      ∀ s, |s| ≤ F.gap → ∀ q : Fin D.numComponents × ℝ,
        D.shadowCurve k s = D.shadowCurve q.1 q.2 → SameVisit (k, s) q := by
    intro k
    set z := D.shadowCurve k with hz
    have hcd : Continuous (deriv z) := (D.contDiff_shadowCurve k).continuous_deriv (by simp)
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (deriv z s).im ≠ 0 ∧ ‖z s - z 0‖ ≤ ρ ∧
        ∀ q : Fin D.numComponents × ℝ, z s = D.shadowCurve q.1 q.2 → SameVisit (k, s) q :=
      ((Complex.continuous_im.comp hcd).continuousAt.eventually_ne
        (D.deriv_base_im_ne_zero k)).and
        ((((D.contDiff_shadowCurve k).continuous.sub continuous_const).norm.tendsto' 0 0
          (by simp) |>.eventually_le_const hρ0).and (D.eventually_free k))
    obtain ⟨r, hr, hwin⟩ := Metric.eventually_nhds_iff.1 hev
    set δ := min (r / 3) (1 / 4) with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ4 : 4 * δ ≤ 1 := by linarith [min_le_right (r / 3) (1 / 4)]
    have hwin' : ∀ s, |s| ≤ 2 * δ → dist s 0 < r := fun s hs => by
      rw [dist_zero_right, Real.norm_eq_abs]
      linarith [min_le_left (r / 3) (1 / 4)]
    have hcz : Continuous fun s => (z s).re :=
      Complex.continuous_re.comp (D.contDiff_shadowCurve k).continuous
    obtain ⟨b0, hb0, hmax⟩ := (isCompact_Icc (a := δ) (b := 1 - δ)).exists_isMaxOn
      ⟨δ, le_rfl, by linarith⟩ hcz.continuousOn
    obtain ⟨r', hr', hsep⟩ := Metric.eventually_nhds_iff.1
      (hcz.continuousAt.eventually_const_lt (show (z b0).re < (z 0).re from
        D.re_lt_base k b0 ⟨by linarith [hb0.1], by linarith [hb0.2]⟩))
    set η := min (r' / 2) (δ / 2)
    have hη0 : 0 < η := lt_min (by positivity) (by positivity)
    have hηδ : η < δ := by linarith [min_le_right (r' / 2) (δ / 2)]
    obtain ⟨τ, hτ, hτd, hτp, hτ0, hτh⟩ := exists_foldTime hη0 (by linarith)
    obtain ⟨B, hB⟩ := exists_periodicPlateau hδ0.le (show δ < 2 * δ by linarith) (by linarith)
    obtain ⟨B', hB'⟩ := exists_periodicPlateau (a := (η + δ) / 2) (b := δ) (by positivity)
      (by linarith) (by linarith)
    refine ⟨{
      curve := z
      time := τ
      inner := B
      outer := B'
      width := δ
      gap := η
      radius := ρ
      length := M
      bound := R
      dir := e
      centre := ((K + 2 : ℝ) : ℂ) + Y * Complex.I
      contDiff_curve := D.contDiff_shadowCurve k
      periodic_curve := D.periodic_shadowCurve k
      contDiff_time := hτ
      deriv_time_pos := hτd
      time_add_one := hτp
      time_zero := hτ0
      time_half := hτh
      contDiff_inner := hB.1
      periodic_inner := hB.2.1
      inner_mem := hB.2.2.1
      inner_eq_one := hB.2.2.2.1
      inner_eq_zero := hB.2.2.2.2
      contDiff_outer := hB'.1
      periodic_outer := hB'.2.1
      outer_mem := hB'.2.2.1
      outer_eq_one := hB'.2.2.2.1
      outer_eq_zero := hB'.2.2.2.2
      gap_pos := hη0
      gap_lt_width := hηδ
      width_le := hδ4
      radius_pos := hρ0
      length_nonneg := by linarith
      bound_lt := by linarith [(abs_le.1 (Complex.abs_re_le_norm (z 0))).1, hR k 0]
      norm_curve_le := fun s => by linarith [hR k s]
      norm_sub_base_le := fun s hs => (hwin (hwin' s hs)).2.1
      injOn_im := ?_
      deriv_im_ne_zero := fun s hs => (hwin (hwin' s (by linarith))).1
      ne_before := fun a ha b hb h => by
        obtain ⟨-, i, hi⟩ :=
          (hwin (hwin' a (abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩))).2.2
          (k, b) h
        have h4 : ((i : ℤ) : ℝ) ∈ Ioo (0 : ℝ) 1 :=
          ⟨by linarith [hb.1], by linarith [hb.2]⟩
        have h5 : (0 : ℤ) < i := by exact_mod_cast h4.1
        have h6 : i < (1 : ℤ) := by exact_mod_cast h4.2
        omega
      re_lt_before := fun a ha b hb => by
        refine (isMaxOn_iff.1 hmax b hb).trans_lt (hsep ?_)
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonpos ha.2]
        linarith [ha.1, min_le_left (r' / 2) (δ / 2)]
      dir_re := by simp [e]
      centre_re := by simp; linarith
      centre_im := by simp [Y]; linarith }, rfl, rfl, rfl, rfl, rfl, rfl,
      fun s (hs : |s| ≤ η) => (hwin (hwin' s (by linarith))).2.2⟩
    -- injectivity of the imaginary part in the window
    intro a ha b hb hab
    by_contra hne'
    wlog hlt : a < b generalizing a b
    · exact this hb ha hab.symm (Ne.symm hne') (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne'))
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero (f := fun s => (z s).im) hlt
      (Complex.continuous_im.comp (D.contDiff_shadowCurve k).continuous).continuousOn hab
    rw [(show HasDerivAt (fun s => (z s).im) (deriv z c).im c from
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt c
        ((D.contDiff_shadowCurve k).differentiable (by simp) c).hasDerivAt).deriv] at hc0
    exact (hwin (hwin' c (abs_le.2 ⟨by linarith [ha.1, hc.1], by linarith [hb.2, hc.2]⟩))).1 hc0
  choose F hF using hwin
  exact ⟨{
    profile := g
    left := (x : ℂ) + Y * Complex.I
    right := ((K + 2 : ℝ) : ℂ) + Y * Complex.I
    bound := R
    radius := ρ
    setting := F
    contDiff_profile := hg.1
    profile_neg := hg.2.1
    deriv_profile_zero := hg.2.2.1
    profile_eq_one := hg.2.2.2.1
    profile_mem := hg.2.2.2.2
    radius_pos := hρ0
    curve_eq := fun k => (hF k).1
    centre_eq := fun k => (hF k).2.1
    bound_eq := fun k => (hF k).2.2.1
    radius_eq := fun k => (hF k).2.2.2.1
    bound_nonneg := by linarith
    sitePoint_le := fun j => by linarith [hRj j]
    free := fun k => (hF k).2.2.2.2.2.2
    far := fun k j => by
      rw [(hF k).2.2.2.2.1, (hF k).2.2.2.2.2.1]
      exact hfar k j
    left_re := by simpa using hxlt
    right_re := by simp; linarith
    right_im := by simp
    left_im := by simp [Y]; linarith
    left_independent := fun j => hx.1 j
    left_general := fun i j h => hx.2 (i, j) h }⟩

end DescendingDiagram

end BranchedCover
