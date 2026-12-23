/-
Thin tubes along a link in symmetric position.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.AxisCoord
import Canon.Lemmas.BranchedCover.ThreeFold.Slices
import Canon.Lemmas.BranchedCover.ThreeFold.TubeFold
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Thin tubes

Downstairs two points `(s, h)`, `(s', h')` of the box agree when `h = h'` and `3 s' = ± 3 s` modulo
`2π`.  On the halves of the cores between the fixed points this happens only for one point, and
near a fixed point only through the flip; by compactness the same holds for thin tubes.

## Main results

* `BranchedCover.LiftedLink.Tubes.eventually_isGoodRadius`: every small radius is good.
* `BranchedCover.LiftedLink.Tubes.exists_miss_segmentSlab`: off the end heights thin tubes miss
  the slab over the segment.
-/

open Set Function Filter Metric Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BranchedCover

/-- Where `cos (3 ·)` takes one value twice. -/
theorem exists_int_of_cos_three_eq {a b : ℂ} (h : Complex.cos (3 * a) = Complex.cos (3 * b)) :
    ∃ k : ℤ, b = a + k * (2 * Real.pi / 3) ∨ b = -a + k * (2 * Real.pi / 3) := by
  obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.1 h
  · exact ⟨k, .inl (by linear_combination hk / 3)⟩
  · exact ⟨k, .inr (by linear_combination hk / 3)⟩

/-- Equal values of `cos (3 ·)` above the middle third of the strip come from one point. -/
theorem eq_of_cos_three_eq {a b : ℂ} (h : Complex.cos (3 * a) = Complex.cos (3 * b))
    (ha : a.re ∈ Ioo (Real.pi / 3) (2 * Real.pi / 3))
    (hb : b.re ∈ Ioo (Real.pi / 3) (2 * Real.pi / 3)) (hai : 0 < a.im) (hbi : 0 < b.im) :
    a = b := by
  obtain ⟨k, hk | hk⟩ := exists_int_of_cos_three_eq h
  · have e : b.re = a.re + k * (2 * Real.pi / 3) := by rw [hk]; simp
    have h1 : (k : ℝ) < 1 := by nlinarith [ha.1, hb.2, Real.pi_pos]
    have h2 : (-1 : ℝ) < k := by nlinarith [ha.2, hb.1, Real.pi_pos]
    norm_cast at h1 h2
    obtain rfl : k = 0 := by omega
    simpa using hk.symm
  · have e : b.im = -a.im := by rw [hk]; simp
    linarith

/-- Near a centre equal values of `cos (3 ·)` come from the reflection about the centre. -/
theorem eq_or_eq_of_cos_three_eq {a b : ℂ} {σ : Bool}
    (h : Complex.cos (3 * a) = Complex.cos (3 * b))
    (ha : |a.re - reflectCentre σ| < Real.pi / 6) (hb : |b.re - reflectCentre σ| < Real.pi / 6) :
    b = a ∨ b = 2 * (reflectCentre σ : ℂ) - a := by
  rw [abs_lt] at ha hb
  obtain ⟨k, hk | hk⟩ := exists_int_of_cos_three_eq h
  · have e : b.re = a.re + k * (2 * Real.pi / 3) := by rw [hk]; simp
    have h1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
    norm_cast at h1 h2
    obtain rfl : k = 0 := by omega
    exact .inl (by simpa using hk)
  · have e : b.re = -a.re + k * (2 * Real.pi / 3) := by rw [hk]; simp
    refine .inr ?_
    cases σ <;> simp only [reflectCentre, Bool.false_eq_true, if_true, if_false] at ha hb ⊢
    · have h1 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
      have h2 : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
      norm_cast at h1 h2
      obtain rfl : k = 1 := by omega
      rw [hk]; push_cast; ring
    · have h1 : (k : ℝ) < 3 := by nlinarith [Real.pi_pos]
      have h2 : (1 : ℝ) < k := by nlinarith [Real.pi_pos]
      norm_cast at h1 h2
      obtain rfl : k = 2 := by omega
      rw [hk]; push_cast; ring

/-- Where `cos (3 ·)` is `± 1`. -/
theorem exists_int_of_cos_three_eq_one {s : ℂ}
    (h : Complex.cos (3 * s) = 1 ∨ Complex.cos (3 * s) = -1) :
    ∃ m : ℤ, s = m * (Real.pi / 3) := by
  rw [Complex.cos_eq_one_iff, Complex.cos_eq_neg_one_iff] at h
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨2 * k, by push_cast; linear_combination -hk / 3⟩
  · exact ⟨2 * k + 1, by push_cast; linear_combination -hk / 3⟩

/-- The covering does not see the reflections. -/
theorem cos_three_reflectCentre (σ : Bool) (s : ℂ) :
    Complex.cos (3 * (2 * (reflectCentre σ : ℂ) - s)) = Complex.cos (3 * s) := by
  rw [Complex.cos_eq_cos_iff]
  cases σ
  · exact ⟨1, .inr (by simp [reflectCentre]; ring)⟩
  · exact ⟨2, .inr (by simp [reflectCentre]; ring)⟩

/-- Equality downstairs in the coordinates of the box. -/
theorem cubicCover_cosPoint_eq_iff {x y : ℂ × ℝ} (hx : x.2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hy : y.2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    cubicCover (cosPoint x) = cubicCover (cosPoint y) ↔
      Complex.cos (3 * x.1) = Complex.cos (3 * y.1) ∧ x.2 = y.2 := by
  rw [cubicCover_cosPoint, cubicCover_cosPoint, cosPoint, cosPoint, axisPoint_eq_iff]
  constructor
  · rintro ⟨h1, k, hk⟩
    simp only at hk h1
    have e1 : (k : ℝ) < 1 := by nlinarith [hx.1, hy.2, Real.pi_pos]
    have e2 : (-1 : ℝ) < k := by nlinarith [hx.2, hy.1, Real.pi_pos]
    norm_cast at e1 e2
    obtain rfl : k = 0 := by omega
    exact ⟨mul_left_cancel₀ two_ne_zero h1, by simpa using hk.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simp only [h1], 0, by simp [h2]⟩

/-- The points over the branch circles. -/
theorem cubicCover_cosPoint_mem_cubicBranch_iff {x : ℂ × ℝ} :
    cubicCover (cosPoint x) ∈ cubicBranch ↔
      Complex.cos (3 * x.1) = 1 ∨ Complex.cos (3 * x.1) = -1 := by
  rw [cubicCover_cosPoint, cosPoint]
  constructor
  · rintro (⟨θ, h⟩ | ⟨θ, h⟩)
    · exact .inl (mul_left_cancel₀ two_ne_zero (by simpa using (axisPoint_eq_iff.1 h).1.symm))
    · exact .inr (mul_left_cancel₀ two_ne_zero (by simpa using (axisPoint_eq_iff.1 h).1.symm))
  · rintro (h | h)
    · exact .inl ⟨x.2, by simp [h]⟩
    · exact .inr ⟨x.2, by simp [h]⟩

/-- A condition near a compact core holds on all thin tubes around it. -/
theorem eventually_thin {E Y : Type*} [SeminormedAddCommGroup E] [TopologicalSpace Y] {K : Set Y}
    (hK : IsCompact K) {P : E → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ q : E × Y in 𝓝 (0, y), P q.1 q.2) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x : E, ‖x‖ ≤ ρ → ∀ y ∈ K, P x y := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 (hK.eventually_forall_of_forall_eventually h)
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ x hx using hP (by simpa using hx.trans_lt hρ.2)

namespace LiftedLink

variable {L : LiftedLink}

/-- At its fixed parameters a component is on the centre. -/
theorem curve_fst_of_end (L : LiftedLink) (i : Fin L.numComponents) {t : ℝ}
    (ht : t = 0 ∨ t = 1 / 2) : (L.curve i t).1 = reflectCentre (L.side i) := by
  have h1 : L.curve i (-t) = L.curve i t := by
    rcases ht with rfl | rfl
    · rw [neg_zero]
    · rw [← L.periodic_curve i]; norm_num
  have h2 := congrArg Prod.fst ((L.curve_neg i t).symm.trans h1)
  linear_combination -h2 / 2

namespace Tubes

variable (T : L.Tubes) (i : Fin L.numComponents)

/-- The tube has period `1`. -/
theorem map_add_intCast (t : ℝ) (k : ℤ) (z : ℂ) : T.map i (t + k, z) = T.map i (t, z) := by
  have h : ∀ {f : ℝ → ℂ × ℝ}, Periodic f 1 → f (t + k) = f t :=
    fun hf => by simpa using hf.int_mul k t
  simp only [Tubes.map, h (L.periodic_curve i), h (T.periodic_first i), h (T.periodic_second i)]

/-- The tube takes the flip to the reflection. -/
theorem map_tubeFlip (p : ℝ × ℂ) :
    T.map i (tubeFlip p) = (2 * (reflectCentre (L.side i) : ℂ) - (T.map i p).1, (T.map i p).2) := by
  simp only [Tubes.map, tubeFlip, L.curve_neg, T.first_neg, T.second_neg, reflectVec, Complex.conj_re,
    Complex.conj_im]
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.neg_mk, neg_neg,
      smul_eq_mul, Complex.real_smul, Complex.ofReal_neg] <;> ring

/-- On the core the tube is the component. -/
@[simp] theorem map_zero (t : ℝ) : T.map i (t, 0) = L.curve i t := by
  simp [Tubes.map]

/-- The tube is smooth. -/
theorem contDiff_map : ContDiff ℝ ∞ (T.map i) :=
  (((L.contDiff_curve i).comp contDiff_fst).add
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul ((T.contDiff_first i).comp contDiff_fst))).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).smul ((T.contDiff_second i).comp contDiff_fst))

/-- The differential of the tube at the core is bijective. -/
theorem bijective_fderiv_map_zero (t : ℝ) : Bijective (fderiv ℝ (T.map i) (t, 0)) := by
  have hd : ∀ {f : ℝ → ℂ × ℝ}, ContDiff ℝ ∞ f →
      HasFDerivAt (fun p : ℝ × ℂ => f p.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f t)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℂ)) (t, 0) := fun {f} hf => by
    have h : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (deriv f t)) t :=
      (hf.differentiable (by simp) t).hasDerivAt.hasFDerivAt
    exact h.comp (t, (0 : ℂ)) hasFDerivAt_fst
  have hre : HasFDerivAt (fun p : ℝ × ℂ => p.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
    Complex.reCLM.hasFDerivAt.comp (t, (0 : ℂ)) hasFDerivAt_snd
  have him : HasFDerivAt (fun p : ℝ × ℂ => p.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
    Complex.imCLM.hasFDerivAt.comp (t, (0 : ℂ)) hasFDerivAt_snd
  set D := fderiv ℝ (T.map i) (t, 0) with hD
  have key : ∀ p, D p =
      p.1 • deriv (L.curve i) t + p.2.re • T.first i t + p.2.im • T.second i t := by
    intro p
    have h : HasFDerivAt (T.map i) _ (t, 0) :=
      ((hd (L.contDiff_curve i)).add (hre.smul (hd (T.contDiff_first i)))).add
        (him.smul (hd (T.contDiff_second i)))
    rw [hD, h.fderiv]
    simp
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun p hp => ?_
    rw [key] at hp
    have h := Fintype.linearIndependent_iff.1 (T.independent i t) ![p.1, p.2.re, p.2.im]
      (by simpa [Fin.sum_univ_three] using hp)
    exact Prod.ext (h 0) (Complex.ext (h 1) (h 2))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : ℝ × ℂ →ₗ[ℝ] ℂ × ℝ)) (by simp [Module.finrank_prod, add_comm])).1 hinj⟩

/-- Near the core the differential of the tube is bijective. -/
theorem eventually_bijective_fderiv (t : ℝ) :
    ∀ᶠ p in 𝓝 (t, (0 : ℂ)), Bijective (fderiv ℝ (T.map i) p) := by
  set D := fderiv ℝ (T.map i) (t, 0)
  have hb := T.bijective_fderiv_map_zero i t
  set e := (LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv
  have he : (e : ℝ × ℂ →L[ℝ] ℂ × ℝ) = D := by ext <;> rfl
  have hc : Continuous (fderiv ℝ (T.map i)) :=
    (T.contDiff_map i).continuous_fderiv (by simp)
  filter_upwards [hc.continuousAt.preimage_mem_nhds (show range ((↑) :
    ((ℝ × ℂ) ≃L[ℝ] (ℂ × ℝ)) → (ℝ × ℂ) →L[ℝ] (ℂ × ℝ)) ∈ 𝓝 D from he ▸ ContinuousLinearEquiv.nhds e)]
    with p hp
  obtain ⟨e', he'⟩ := hp
  rw [← he']
  exact e'.bijective

/-- Near the core the tube is injective. -/
theorem exists_injOn_map (t : ℝ) : ∃ U ∈ 𝓝 (t, (0 : ℂ)), InjOn (T.map i) U := by
  set D := fderiv ℝ (T.map i) (t, 0)
  have hb := T.bijective_fderiv_map_zero i t
  set e := (LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv
  have he : (e : ℝ × ℂ →L[ℝ] ℂ × ℝ) = D := by ext <;> rfl
  have hs : HasStrictFDerivAt (T.map i) (e : ℝ × ℂ →L[ℝ] ℂ × ℝ) (t, 0) :=
    he ▸ (T.contDiff_map i).contDiffAt.hasStrictFDerivAt (by simp)
  refine ⟨{p | hs.localInverse _ _ _ (T.map i p) = p}, hs.eventually_left_inverse, ?_⟩
  intro p hp q hq h
  rw [← hp, ← hq, h]

/-- Two points of tubes do not agree downstairs unless the symmetry says so. -/
def GoodPair (i j : Fin L.numComponents) (p q : ℝ × ℂ) : Prop :=
  Complex.cos (3 * (T.map i p).1) = Complex.cos (3 * (T.map j q).1) →
    (T.map i p).2 = (T.map j q).2 → i = j ∧ SameFold p q

/-- A point of a tube is not over the branch circles unless it is fixed by the symmetry. -/
def GoodPoint (p : ℝ × ℂ) : Prop :=
  Complex.cos (3 * (T.map i p).1) = 1 ∨ Complex.cos (3 * (T.map i p).1) = -1 →
    p.2.im = 0 ∧ ∃ k : ℤ, 2 * p.1 = k

/-- The flip about a fixed parameter keeps a neighbourhood of it. -/
theorem exists_symmetric_nhds {t : ℝ} (ht : t = 0 ∨ t = 1 / 2) :
    ∃ U ∈ 𝓝 (t, (0 : ℂ)), InjOn (T.map i) U ∧
      (∀ p ∈ U, |(T.map i p).1.re - reflectCentre (L.side i)| < Real.pi / 6) ∧
      ∀ p ∈ U, ((2 * t - p.1, conj p.2) : ℝ × ℂ) ∈ U ∧
        T.map i (2 * t - p.1, conj p.2) =
          (2 * (reflectCentre (L.side i) : ℂ) - (T.map i p).1, (T.map i p).2) := by
  obtain ⟨U₀, hU₀, hinj⟩ := T.exists_injOn_map i t
  set σ : ℝ × ℂ → ℝ × ℂ := fun p => (2 * t - p.1, conj p.2) with hσ
  have hσc : Continuous σ := by fun_prop
  have hσσ : ∀ p, σ (σ p) = p := fun p => by simp [σ]
  have hmap : ∀ p, T.map i (σ p) =
      (2 * (reflectCentre (L.side i) : ℂ) - (T.map i p).1, (T.map i p).2) := by
    intro p
    obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * t = k := by
      rcases ht with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by norm_num⟩
    rw [← T.map_tubeFlip, hσ]
    simp only [hk, tubeFlip, sub_eq_add_neg]
    rw [add_comm, T.map_add_intCast]
  have hc : Continuous fun p => |(T.map i p).1.re - reflectCentre (L.side i)| :=
    ((Complex.continuous_re.comp (continuous_fst.comp (T.contDiff_map i).continuous)).sub
      continuous_const).abs
  set V := U₀ ∩ {p | |(T.map i p).1.re - reflectCentre (L.side i)| < Real.pi / 6}
  have hV : V ∈ 𝓝 (t, (0 : ℂ)) := inter_mem hU₀
    ((isOpen_lt hc continuous_const).mem_nhds (by
      simp [L.curve_fst_of_end i ht, Real.pi_pos]))
  refine ⟨V ∩ σ ⁻¹' V, inter_mem hV (hσc.continuousAt.preimage_mem_nhds ?_),
    hinj.mono fun p hp => hp.1.1, fun p hp => hp.1.2, fun p hp => ⟨⟨hp.2, ?_⟩, hmap p⟩⟩
  · have : σ (t, 0) = (t, 0) := Prod.ext (by simp [σ]; ring) (by simp [σ])
    rwa [this]
  · rw [mem_preimage, hσσ]
    exact hp.1

/-- Points near the cores agree downstairs only as the symmetry says. -/
theorem eventually_goodPair (i j : Fin L.numComponents) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2))
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    ∀ᶠ pq : (ℝ × ℂ) × (ℝ × ℂ) in 𝓝 ((t, 0), (u, 0)), T.GoodPair i j pq.1 pq.2 := by
  have hci := (T.contDiff_map i).continuous
  have hcj := (T.contDiff_map j).continuous
  have hcos : ∀ (k : Fin L.numComponents) (g : (ℝ × ℂ) × (ℝ × ℂ) → ℝ × ℂ), Continuous g →
      Continuous fun pq => Complex.cos (3 * (T.map k (g pq)).1) := fun k g hg =>
    Complex.continuous_cos.comp
      (continuous_const.mul (continuous_fst.comp ((T.contDiff_map k).continuous.comp hg)))
  by_cases hh : (L.curve i t).2 = (L.curve j u).2
  swap
  · have hne : (T.map i (t, 0)).2 ≠ (T.map j (u, 0)).2 := by simpa using hh
    filter_upwards [(isOpen_ne_fun (continuous_snd.comp (hci.comp continuous_fst))
      (continuous_snd.comp (hcj.comp continuous_snd))).mem_nhds hne] with pq hpq h1 h2
    exact absurd h2 hpq
  by_cases hz : Complex.cos (3 * (L.curve i t).1) = Complex.cos (3 * (L.curve j u).1)
  swap
  · have hne : Complex.cos (3 * (T.map i (t, 0)).1) ≠ Complex.cos (3 * (T.map j (u, 0)).1) := by
      simpa using hz
    filter_upwards [(isOpen_ne_fun (hcos i _ continuous_fst) (hcos j _ continuous_snd)).mem_nhds
      hne] with pq hpq h1 h2
    exact absurd h1 hpq
  have hcases : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) (1 / 2) →
      (s = 0 ∨ s = 1 / 2) ∨ s ∈ Ioo (0 : ℝ) (1 / 2) := fun {s} hs => by
    rcases eq_or_lt_of_le hs.1 with h | h
    · exact .inl (.inl h.symm)
    rcases eq_or_lt_of_le hs.2 with h' | h'
    · exact .inl (.inr h')
    · exact .inr ⟨h, h'⟩
  have him : (L.curve j u).1.im = (L.curve i t).1.im ∨
      (L.curve j u).1.im = -(L.curve i t).1.im := by
    obtain ⟨k, hk | hk⟩ := exists_int_of_cos_three_eq hz <;> rw [hk] <;> simp
  rcases hcases ht with hte | hti <;> rcases hcases hu with hue | hui
  · -- both ends
    have hb : ∀ {s : ℝ}, s = 0 ∨ s = 1 / 2 → ∃ b : Bool, s = if b then 0 else 1 / 2 := by
      rintro s (rfl | rfl)
      exacts [⟨true, by simp⟩, ⟨false, by simp⟩]
    obtain ⟨b, hb1⟩ := hb hte
    obtain ⟨b', hb2⟩ := hb hue
    have := @L.ends_injective (i, b) (j, b') (by simp only [← hb1, ← hb2]; exact hh)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 this
    obtain rfl : t = u := hb1.trans hb2.symm
    obtain ⟨U, hU, hinj, hnear, hsymm⟩ := T.exists_symmetric_nhds i hte
    filter_upwards [prod_mem_nhds hU hU] with pq hpq h1 h2
    refine ⟨rfl, ?_⟩
    rcases eq_or_eq_of_cos_three_eq h1 (hnear _ hpq.1) (hnear _ hpq.2) with h | h
    · rw [hinj hpq.1 hpq.2 (Prod.ext h.symm h2)]
      exact .inl ⟨rfl, 0, by simp⟩
    · obtain ⟨hmem, hmap⟩ := hsymm _ hpq.1
      have e := hinj hpq.2 hmem (by rw [hmap]; exact Prod.ext h h2.symm)
      obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * t = k := by
        rcases hte with rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by norm_num⟩
      refine .inr ⟨congrArg Prod.snd e, k, ?_⟩
      rw [congrArg Prod.fst e, hk]
      ring
  · have := L.im_pos j u hui
    have h0 : (L.curve i t).1.im = 0 := by simp [L.curve_fst_of_end i hte]
    exfalso
    rcases him with h | h <;> linarith
  · have := L.im_pos i t hti
    have h0 : (L.curve j u).1.im = 0 := by simp [L.curve_fst_of_end j hue]
    exfalso
    rcases him with h | h <;> linarith
  · obtain ⟨rfl, rfl⟩ := L.eq_imp i j t hti u hui (Prod.ext (eq_of_cos_three_eq hz
      (L.re_mem i t hti) (L.re_mem j u hui) (L.im_pos i t hti) (L.im_pos j u hui)) hh)
    obtain ⟨U₀, hU₀, hinj⟩ := T.exists_injOn_map i t
    set O : Set (ℂ × ℝ) := {x | x.1.re ∈ Ioo (Real.pi / 3) (2 * Real.pi / 3) ∧ 0 < x.1.im}
    have hO : IsOpen O := (isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst))
    have hU : U₀ ∩ T.map i ⁻¹' O ∈ 𝓝 (t, (0 : ℂ)) := inter_mem hU₀
      ((hO.preimage hci).mem_nhds (by simpa [O] using ⟨L.re_mem i t hti, L.im_pos i t hti⟩))
    filter_upwards [prod_mem_nhds hU hU] with pq hpq h1 h2
    refine ⟨rfl, ?_⟩
    rw [hinj hpq.1.1 hpq.2.1 (Prod.ext
      (eq_of_cos_three_eq h1 hpq.1.2.1 hpq.2.2.1 hpq.1.2.2 hpq.2.2.2) h2)]
    exact .inl ⟨rfl, 0, by simp⟩

/-- Points near the cores are over the branch circles only where the symmetry fixes them. -/
theorem eventually_goodPoint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    ∀ᶠ p in 𝓝 (t, (0 : ℂ)), T.GoodPoint i p := by
  by_cases hend : t = 0 ∨ t = 1 / 2
  · obtain ⟨U, hU, hinj, hnear, hsymm⟩ := T.exists_symmetric_nhds i hend
    filter_upwards [hU] with p hp h
    obtain ⟨m, hm⟩ := exists_int_of_cos_three_eq_one h
    have hc : (T.map i p).1 = (reflectCentre (L.side i) : ℂ) := by
      have h' := abs_lt.1 (hnear p hp)
      have e : (T.map i p).1.re = m * (Real.pi / 3) := by rw [hm]; simp
      rw [hm]
      cases hs : L.side i <;>
        simp only [hs, reflectCentre, Bool.false_eq_true, if_true, if_false] at h' ⊢
      · have h1 : (m : ℝ) < 2 := by nlinarith [Real.pi_pos]
        have h2 : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
        norm_cast at h1 h2
        obtain rfl : m = 1 := by omega
        push_cast; ring
      · have h1 : (m : ℝ) < 3 := by nlinarith [Real.pi_pos]
        have h2 : (1 : ℝ) < m := by nlinarith [Real.pi_pos]
        norm_cast at h1 h2
        obtain rfl : m = 2 := by omega
        push_cast; ring
    obtain ⟨hmem, hmap⟩ := hsymm p hp
    have e := hinj hmem hp (by rw [hmap]; exact Prod.ext (by rw [hc]; ring) rfl)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * t = k := by
      rcases hend with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by norm_num⟩
    refine ⟨Complex.conj_eq_iff_im.1 (congrArg Prod.snd e), k, ?_⟩
    have := congrArg Prod.fst e
    simp only at this
    linarith
  · push Not at hend
    have hti : t ∈ Ioo (0 : ℝ) (1 / 2) :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hend.1), lt_of_le_of_ne ht.2 hend.2⟩
    have hc : Continuous fun p => (T.map i p).1.im :=
      Complex.continuous_im.comp (continuous_fst.comp (T.contDiff_map i).continuous)
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds
      (show (0 : ℝ) < (T.map i (t, 0)).1.im by simpa using L.im_pos i t hti)] with p hp h
    obtain ⟨m, hm⟩ := exists_int_of_cos_three_eq_one h
    rw [hm] at hp
    simp at hp

/-- Up to period and flip the parameter is in `[0, 1/2]`. -/
theorem exists_sameFold (p : ℝ × ℂ) :
    ∃ q, SameFold p q ∧ q.1 ∈ Icc (0 : ℝ) (1 / 2) ∧ ‖q.2‖ = ‖p.2‖ := by
  have h0 := Int.fract_nonneg p.1
  have h1 := Int.fract_lt_one p.1
  have h := Int.fract_add_floor p.1
  by_cases hle : Int.fract p.1 ≤ 1 / 2
  · exact ⟨(Int.fract p.1, p.2), .inl ⟨rfl, -⌊p.1⌋, by push_cast; linarith⟩, ⟨h0, hle⟩, rfl⟩
  · push Not at hle
    exact ⟨(1 - Int.fract p.1, conj p.2), .inr ⟨rfl, ⌊p.1⌋ + 1, by push_cast; linarith⟩,
      ⟨by linarith, by linarith⟩, Complex.norm_conj _⟩

/-- Points in one orbit agree downstairs. -/
theorem cos_three_map_eq {p q : ℝ × ℂ} (h : SameFold p q) :
    Complex.cos (3 * (T.map i q).1) = Complex.cos (3 * (T.map i p).1) ∧
      (T.map i q).2 = (T.map i p).2 := by
  rcases h with ⟨hz, k, hk⟩ | ⟨hz, k, hk⟩
  · rw [show q = (p.1 + k, p.2) from Prod.ext hk hz, T.map_add_intCast]
    exact ⟨rfl, rfl⟩
  · rw [show q = ((tubeFlip p).1 + k, (tubeFlip p).2) from Prod.ext hk hz, T.map_add_intCast,
      T.map_tubeFlip]
    exact ⟨cos_three_reflectCentre _ _, rfl⟩

/-- Every small radius is good. -/
theorem eventually_isGoodRadius : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), T.IsGoodRadius ρ := by
  have hswap : ∀ (y : ℝ), Tendsto (fun q : ℂ × ℝ => ((q.2, q.1) : ℝ × ℂ)) (𝓝 (0, y))
      (𝓝 (y, 0)) := fun y => (continuous_snd.prodMk continuous_fst).tendsto (0, y)
  have hbox : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ k z, ‖z‖ ≤ ρ → ∀ t ∈ Icc (0 : ℝ) 1,
      T.map k (t, z) ∈ coordBox ∧ Bijective (fderiv ℝ (T.map k) (t, z)) :=
    eventually_all.2 fun k => eventually_thin isCompact_Icc fun y hy => by
      refine (hswap y).eventually (p := fun q => T.map k q ∈ coordBox ∧
        Bijective (fderiv ℝ (T.map k) q)) (Eventually.and ?_ (T.eventually_bijective_fderiv k y))
      refine (T.contDiff_map k).continuous.continuousAt.preimage_mem_nhds
        (isOpen_coordBox.mem_nhds ?_)
      rw [T.map_zero]
      refine ⟨?_, L.height_mem k y⟩
      have hπ := Real.pi_pos
      rcases eq_or_lt_of_le hy.1 with h | h
      · rw [← h, L.curve_fst_of_end k (.inl rfl)]
        cases L.side k <;> simp [reflectCentre] <;> constructor <;> linarith
      rcases lt_trichotomy y (1 / 2) with h' | h' | h'
      · have := L.re_mem k y ⟨h, h'⟩
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · rw [h', L.curve_fst_of_end k (.inr rfl)]
        cases L.side k <;> simp [reflectCentre] <;> constructor <;> linarith
      rcases eq_or_lt_of_le hy.2 with h'' | h''
      · have := L.periodic_curve k 0
        rw [zero_add] at this
        rw [h'', this, L.curve_fst_of_end k (.inl rfl)]
        cases L.side k <;> simp [reflectCentre] <;> constructor <;> linarith
      · have e : L.curve k y = L.curve k (-(1 - y)) := by
          rw [← L.periodic_curve k (-(1 - y))]; congr 1; ring
        have := L.re_mem k (1 - y) ⟨by linarith, by linarith⟩
        rw [e, L.curve_neg]
        cases L.side k <;> simp [reflectCentre] <;> constructor <;>
          linarith [this.1, this.2]
  have hpair : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, ∀ zw : ℂ × ℂ, ‖zw‖ ≤ ρ →
      ∀ tu ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2),
        T.GoodPair i j (tu.1, zw.1) (tu.2, zw.2) :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_thin (isCompact_Icc.prod isCompact_Icc) fun y hy => by
        have h : Tendsto (fun q : (ℂ × ℂ) × (ℝ × ℝ) =>
            (((q.2.1, q.1.1), (q.2.2, q.1.2)) : (ℝ × ℂ) × (ℝ × ℂ))) (𝓝 (0, y))
            (𝓝 ((y.1, 0), (y.2, 0))) :=
          (by fun_prop : Continuous fun q : (ℂ × ℂ) × (ℝ × ℝ) =>
            (((q.2.1, q.1.1), (q.2.2, q.1.2)) : (ℝ × ℂ) × (ℝ × ℂ))).tendsto _
        exact h.eventually (T.eventually_goodPair i j hy.1 hy.2)
  have hpoint : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ k z, ‖z‖ ≤ ρ → ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      T.GoodPoint k (t, z) :=
    eventually_all.2 fun k => eventually_thin isCompact_Icc fun y hy =>
      (hswap y).eventually (T.eventually_goodPoint k hy)
  filter_upwards [hbox, hpair, hpoint, self_mem_nhdsWithin] with ρ hbox hpair hpoint hρ
  have hbox' : ∀ k p, ‖p.2‖ ≤ ρ →
      T.map k p ∈ coordBox ∧ Bijective (fderiv ℝ (T.map k) p) := by
    intro k p hp
    have hshift : T.map k = fun q => T.map k (q + (((-⌊p.1⌋ : ℤ) : ℝ), 0)) := by
      funext q
      rw [← T.map_add_intCast k q.1 (-⌊p.1⌋) q.2]
      congr 1
      simp [Prod.ext_iff]
    have hp' : p + (((-⌊p.1⌋ : ℤ) : ℝ), (0 : ℂ)) = (Int.fract p.1, p.2) := by
      refine Prod.ext ?_ (by simp)
      simp [Int.fract, sub_eq_add_neg]
    have := hbox k p.2 hp (Int.fract p.1)
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    constructor
    · rw [hshift]; simp only [hp']; exact this.1
    · rw [hshift, fderiv_comp_add_right, hp']; exact this.2
  refine ⟨hρ, fun k p hp => (hbox' k p hp).1, fun k p hp => (hbox' k p hp).2, ?_, ?_⟩
  · intro i j p q hp hq heq
    obtain ⟨p', hpp, hp1, hp2⟩ := exists_sameFold p
    obtain ⟨q', hqq, hq1, hq2⟩ := exists_sameFold q
    obtain ⟨h1, h2⟩ := (cubicCover_cosPoint_eq_iff (hbox' i p hp).1.2 (hbox' j q hq).1.2).1 heq
    obtain ⟨hij, hfold⟩ := hpair i j (p'.2, q'.2) (by
      rw [Prod.norm_def, hp2, hq2]; exact max_le hp hq) (p'.1, q'.1) ⟨hp1, hq1⟩
      (by rw [(T.cos_three_map_eq i hpp).1, (T.cos_three_map_eq j hqq).1, h1])
      (by rw [(T.cos_three_map_eq i hpp).2, (T.cos_three_map_eq j hqq).2, h2])
    exact ⟨hij, tubeFold_eq_iff.1 ((tubeFold_eq_iff.2 hpp).trans
      ((tubeFold_eq_iff.2 hfold).trans (tubeFold_eq_iff.2 hqq).symm))⟩
  · intro k p hp
    rw [cubicCover_cosPoint_mem_cubicBranch_iff]
    obtain ⟨p', hpp, hp1, hp2⟩ := exists_sameFold p
    constructor
    · intro h
      obtain ⟨h0, l, hl⟩ := hpoint k p'.2 (by rw [hp2]; exact hp) p'.1 hp1
        (by rw [(T.cos_three_map_eq k hpp).1]; exact h)
      rcases hpp with ⟨hz, m, hm⟩ | ⟨hz, m, hm⟩
      · exact ⟨by simpa [hz] using h0, l - 2 * m, by push_cast; simp only at hl; linarith⟩
      · exact ⟨by simpa [hz] using h0, 2 * m - l, by push_cast; simp only at hl; linarith⟩
    · rintro ⟨h0, l, hl⟩
      have hfix : T.map k (tubeFlip p) = T.map k p := by
        have : tubeFlip p = (p.1 + ((-l : ℤ) : ℝ), p.2) :=
          Prod.ext (by simp [tubeFlip]; linarith) (Complex.conj_eq_iff_im.2 h0)
        rw [this, T.map_add_intCast]
      rw [T.map_tubeFlip] at hfix
      have h1 := congrArg Prod.fst hfix
      have hc : (T.map k p).1 = (reflectCentre (L.side k) : ℂ) := by
        linear_combination -h1 / 2
      rw [hc]
      cases L.side k
      · right
        rw [Complex.cos_eq_neg_one_iff]
        exact ⟨0, by simp [reflectCentre]; ring⟩
      · left
        rw [Complex.cos_eq_one_iff]
        exact ⟨1, by simp [reflectCentre]; ring⟩

/-- Off the end heights thin tubes miss the slab over the segment. -/
theorem exists_miss_segmentSlab {θ : ℝ} (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hend : ∀ i, ∀ t ∈ ({0, 1 / 2} : Set ℝ), (L.curve i t).2 ≠ θ) :
    ∃ δ > 0, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i p, ‖p.2‖ ≤ ρ →
      cubicCover (cosPoint (T.map i p)) ∉ axisPoint '' segmentSlab θ δ := by
  set S : Set ℂ := Complex.ofReal '' Icc (-2) 2 with hS
  have hSc : IsClosed S := (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hSn : S.Nonempty := (nonempty_Icc.2 (by norm_num)).image _
  set g : ℂ × ℝ → ℝ := fun x => max |x.2 - θ| (infDist (2 * Complex.cos (3 * x.1)) S) with hg
  have hgc : Continuous g := (continuous_snd.sub continuous_const).abs.max
    ((continuous_infDist_pt S).comp (continuous_const.mul
      (Complex.continuous_cos.comp (continuous_const.mul continuous_fst))))
  have hpos : ∀ i, ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 < g (L.curve i t) := by
    intro i t ht
    by_contra h
    have hh : |(L.curve i t).2 - θ| = 0 :=
      le_antisymm ((le_max_left _ _).trans (not_lt.1 h)) (abs_nonneg _)
    have hm : 2 * Complex.cos (3 * (L.curve i t).1) ∈ S :=
      (hSc.mem_iff_infDist_zero hSn).2
        (le_antisymm ((le_max_right _ _).trans (not_lt.1 h)) infDist_nonneg)
    rw [abs_eq_zero, sub_eq_zero] at hh
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact hend i 0 (by simp) hh
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact hend i (1 / 2) (by simp) hh
    obtain ⟨x, hx, hxe⟩ := hm
    have hx2 : Complex.cos (3 * (L.curve i t).1) = Complex.cos (3 * ((Real.arccos (x / 2) / 3 :
        ℝ) : ℂ)) := by
      rw [show (3 : ℂ) * ((Real.arccos (x / 2) / 3 : ℝ) : ℂ) = ((Real.arccos (x / 2) : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_cos, Real.cos_arccos (by linarith [hx.1])
          (by linarith [hx.2])]
      push_cast
      linear_combination -hxe / 2
    have him := L.im_pos i t ⟨h0, h1⟩
    obtain ⟨k, hk | hk⟩ := exists_int_of_cos_three_eq hx2.symm <;> rw [hk] at him <;>
      simp at him
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ∀ t ∈ Icc (0 : ℝ) (1 / 2), δ < g (L.curve i t) :=
    eventually_all.2 fun i => by
      obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (hgc.comp (L.contDiff_curve i).continuous).continuousOn
      filter_upwards [Ioo_mem_nhdsGT (hpos i t₀ ht₀)] with δ hδ t ht
      exact hδ.2.trans_le (hmin ht)
  obtain ⟨δ, hδ, hδ0⟩ := (hδ.and (Ioo_mem_nhdsGT (half_pos Real.pi_pos))).exists
  refine ⟨δ, hδ0.1, ?_⟩
  have hthin : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i z, ‖z‖ ≤ ρ → ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      δ < g (T.map i (t, z)) :=
    eventually_all.2 fun i => eventually_thin isCompact_Icc fun y hy => by
      refine ((continuous_snd.prodMk continuous_fst).tendsto ((0 : ℂ), y)).eventually
        (p := fun q : ℝ × ℂ => δ < g (T.map i q)) ?_
      exact (isOpen_lt continuous_const (hgc.comp (T.contDiff_map i).continuous)).mem_nhds
        (show δ < g (T.map i (y, 0)) by simpa using hδ i y hy)
  filter_upwards [hthin, T.eventually_isGoodRadius] with ρ hthin hgood i p hp
  rintro ⟨⟨w, φ⟩, ⟨hw, hφ⟩, heq⟩
  obtain ⟨p', hpp, hp1, hp2⟩ := exists_sameFold p
  have hlt := hthin i p'.2 (by rw [hp2]; exact hp) p'.1 hp1
  simp only [hg, (T.cos_three_map_eq i hpp).1, (T.cos_three_map_eq i hpp).2] at hlt
  rw [cubicCover_cosPoint, cosPoint] at heq
  obtain ⟨h1, k, hk⟩ := axisPoint_eq_iff.1 heq
  simp only at h1 hk
  have hb := (hgood.mem_box i p hp).2
  have e1 : (k : ℝ) < 1 := by nlinarith [hb.1, hb.2, hφ.1, hφ.2, hθ.1, hθ.2, hδ0.2, Real.pi_pos]
  have e2 : (-1 : ℝ) < k := by
    nlinarith [hb.1, hb.2, hφ.1, hφ.2, hθ.1, hθ.2, hδ0.2, Real.pi_pos]
  norm_cast at e1 e2
  obtain rfl : k = 0 := by omega
  rw [mem_thickening_iff_infDist_lt hSn, h1] at hw
  simp only [Int.cast_zero, zero_mul, add_zero] at hk
  rcases lt_max_iff.1 hlt with h | h
  · rw [hk, lt_abs] at h
    rcases h with h | h <;> linarith [hφ.1, hφ.2]
  · linarith

end Tubes

end LiftedLink

end BranchedCover
