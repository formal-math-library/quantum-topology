/-
Regions of the plane cut out by circles with centres on the real axis.
-/
import Canon.Lemmas.FloerAnalysis.HS.PantsNormalForm
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Canon.Lemmas.FloerAnalysis.HS.RoundCircle
import Canon.Lemmas.FloerAnalysis.HS.RoundRegions.Basic
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Regions between round circles

For circles with real centres the forms are affine functions of the real part and the squared
norm.  In these coordinates a region that is given by their signs is convex, above the axis and,
when it meets the axis, up to the symmetry about it.  So such regions are connected, those above
the axis are discs, and so are those whose horizontal slices are intervals: two discs with a
third removed that lies on one side, also after an inversion about a real point.

## Main results

* `FloerAnalysis.HS.isPreconnected_of_convex`: connectedness.
* `FloerAnalysis.HS.nonempty_homeomorph_upper`: a region above the axis is a disc.
* `FloerAnalysis.HS.nonempty_homeomorph_lens`: two discs with a third removed on one side.
* `FloerAnalysis.HS.nonempty_homeomorph_outer`: a disc with two others removed.
-/

open Set Metric Complex

noncomputable section

namespace FloerAnalysis.HS

/-- A region between the graphs of two continuous functions of the imaginary part, bounded and
connected, is a disc. -/
theorem nonempty_homeomorph_between {R : Set ℂ} {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hR : ∀ z : ℂ, z ∈ R ↔ f z.im < z.re ∧ z.re < g z.im)
    (hne : R.Nonempty) (hconn : IsPreconnected R) (hb : Bornology.IsBounded R) :
    Nonempty (R ≃ₜ ball (0 : ℂ) 1) := by
  set Y := {y : ℝ | f y < g y} with hY
  have hYim : Y = Complex.im '' R := by
    ext y
    constructor
    · intro hy
      refine ⟨⟨(f y + g y) / 2, y⟩, (hR _).2 ⟨?_, ?_⟩, rfl⟩ <;> simp only <;>
        linarith [show f y < g y from hy]
    · rintro ⟨z, hz, rfl⟩
      exact ((hR z).1 hz).1.trans ((hR z).1 hz).2
  have hYc : Convex ℝ Y := by
    rw [hYim]
    exact (hconn.image _ Complex.continuous_im.continuousOn).ordConnected.convex
  obtain ⟨M, hM⟩ := hb.subset_closedBall 0
  set D : Set ℂ := {u | u.im ∈ Y ∧ u.re ∈ Ioo (0 : ℝ) 1} with hD
  have hDo : IsOpen D := ((isOpen_lt hf hg).preimage Complex.continuous_im).inter
    (isOpen_Ioo.preimage Complex.continuous_re)
  have hDc : Convex ℝ D :=
    (hYc.linear_preimage Complex.imLm).inter ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm)
  have hDb : Bornology.IsBounded D := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + M)).subset fun u hu => ?_
    obtain ⟨z, hz, hzu⟩ : u.im ∈ Complex.im '' R := hYim ▸ hu.1
    rw [mem_closedBall_zero_iff]
    have h1 := Complex.norm_le_abs_re_add_abs_im u
    have h2 : |z.im| ≤ M := (Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 (hM hz))
    rw [← hzu] at h1
    rw [abs_of_pos hu.2.1] at h1
    linarith [hu.2.2]
  obtain ⟨z₀, hz₀⟩ := hne
  have hDne : D.Nonempty :=
    ⟨⟨1 / 2, z₀.im⟩, by rw [hYim]; exact ⟨z₀, hz₀, rfl⟩, by norm_num⟩
  obtain ⟨e⟩ := nonempty_homeomorph_ball_of_convex hDo hDc hDne hDb
  let q : R ≃ₜ D :=
    { toFun := fun z => ⟨⟨((z : ℂ).re - f (z : ℂ).im) / (g (z : ℂ).im - f (z : ℂ).im), (z : ℂ).im⟩,
        by
          obtain ⟨h1, h2⟩ := (hR _).1 z.2
          refine ⟨h1.trans h2, div_pos (by linarith) (by linarith), ?_⟩
          rw [div_lt_one (by linarith)]
          linarith⟩
      invFun := fun u => ⟨⟨f (u : ℂ).im + (u : ℂ).re * (g (u : ℂ).im - f (u : ℂ).im), (u : ℂ).im⟩,
        by
          obtain ⟨h0, h1, h2⟩ := u.2
          have h0' : 0 < g (u : ℂ).im - f (u : ℂ).im := sub_pos.2 h0
          exact (hR _).2 ⟨by simp only; nlinarith, by simp only; nlinarith⟩⟩
      left_inv := fun z => Subtype.ext (Complex.ext (by
        obtain ⟨h1, h2⟩ := (hR _).1 z.2
        have : g (z : ℂ).im - f (z : ℂ).im ≠ 0 := by linarith
        simp only
        field_simp
        ring) rfl)
      right_inv := fun u => Subtype.ext (Complex.ext (by
        have : g (u : ℂ).im - f (u : ℂ).im ≠ 0 := (sub_pos.2 u.2.1).ne'
        simp only
        field_simp
        ring) rfl)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine (Complex.equivRealProdCLM.symm.continuous).comp (Continuous.prodMk ?_ ?_)
        · refine Continuous.div (by fun_prop) (by fun_prop) fun z => ?_
          obtain ⟨h1, h2⟩ := (hR _).1 z.2
          linarith
        · fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (Complex.equivRealProdCLM.symm.continuous).comp
          (Continuous.prodMk (by fun_prop) (by fun_prop)) }
  exact ⟨q.trans e⟩

/-- A set given by a convex condition on the real part and the squared norm that contains a
point of the axis is connected. -/
theorem isPreconnected_of_convex {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {x₀ : ℝ}
    (hx₀ : (x₀, x₀ * x₀) ∈ C) : IsPreconnected {z : ℂ | (z.re, normSq z) ∈ C} := by
  refine isPreconnected_of_forall (x₀ : ℂ) fun z hz => ?_
  set γ : ℝ → ℂ := fun t => ⟨t * z.re + (1 - t) * x₀,
    (if 0 ≤ z.im then 1 else -1) * Real.sqrt (max 0 (t * normSq z + (1 - t) * (x₀ * x₀) -
      (t * z.re + (1 - t) * x₀) ^ 2))⟩ with hγ
  have hcont : Continuous γ := Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk (by fun_prop) (by fun_prop))
  have hnn : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ t * normSq z + (1 - t) * (x₀ * x₀) - (t * z.re + (1 - t) * x₀) ^ 2 := fun t ht => by
    rw [normSq_apply]
    nlinarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg (z.re - x₀)),
      mul_nonneg ht.1 (mul_self_nonneg z.im)]
  have h1 : γ 1 = z := by
    have hsq : max 0 (normSq z - z.re ^ 2) = z.im ^ 2 := by
      rw [normSq_apply]
      rw [max_eq_right (by nlinarith [sq_nonneg z.im])]
      ring
    simp only [hγ, one_mul, sub_self, zero_mul, add_zero, hsq, Real.sqrt_sq_eq_abs]
    refine Complex.ext rfl ?_
    show (if 0 ≤ z.im then (1 : ℝ) else -1) * |z.im| = z.im
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have h0 : γ 0 = (x₀ : ℂ) := by
    simp only [hγ, zero_mul, sub_zero, one_mul, zero_add]
    rw [show x₀ * x₀ - x₀ ^ 2 = 0 by ring, max_self, Real.sqrt_zero, mul_zero]
    rfl
  refine ⟨γ '' Icc 0 1, ?_, ⟨0, by simp, h0⟩, ⟨1, by simp, h1⟩,
    isPreconnected_Icc.image _ hcont.continuousOn⟩
  rintro _ ⟨t, ht, rfl⟩
  have hcomb := hC hz hx₀ ht.1 (sub_nonneg.2 ht.2) (add_sub_cancel _ _)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
  have hsq : ((if 0 ≤ z.im then (1 : ℝ) else -1) *
      Real.sqrt (max 0 (t * normSq z + (1 - t) * (x₀ * x₀) -
        (t * z.re + (1 - t) * x₀) ^ 2))) ^ 2 =
      t * normSq z + (1 - t) * (x₀ * x₀) - (t * z.re + (1 - t) * x₀) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_max_left _ _), max_eq_right (hnn t ht)]
    split_ifs <;> ring
  show ((γ t).re, normSq (γ t)) ∈ C
  rw [normSq_apply]
  simp only [hγ]
  convert hcomb using 2
  rw [← sq, ← sq, hsq]
  exact add_sub_cancel _ _

/-- A set given above the axis by an open convex condition on the real part and the squared norm
is a disc when it is bounded and not empty. -/
theorem nonempty_homeomorph_upper {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (ho : IsOpen C)
    (hne : {z : ℂ | 0 < z.im ∧ (z.re, normSq z) ∈ C}.Nonempty)
    (hb : Bornology.IsBounded {z : ℂ | 0 < z.im ∧ (z.re, normSq z) ∈ C}) :
    Nonempty ({z : ℂ | 0 < z.im ∧ (z.re, normSq z) ∈ C} ≃ₜ ball (0 : ℂ) 1) := by
  set R := {z : ℂ | 0 < z.im ∧ (z.re, normSq z) ∈ C}
  set D : Set ℂ := {u | (u.re, u.im) ∈ C ∧ u.re ^ 2 < u.im} with hD
  have hpar : Convex ℝ {u : ℂ | u.re ^ 2 < u.im} := by
    intro u hu v hv s t hs ht hst
    simp only [mem_ofPred_eq, add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul] at hu hv ⊢
    rcases hs.eq_or_lt with rfl | hs'
    · rw [zero_add] at hst; subst hst; simpa using hv
    · nlinarith [mul_lt_mul_of_pos_left hu hs', mul_le_mul_of_nonneg_left hv.le ht,
        mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u.re - v.re))]
  have hDc : Convex ℝ D :=
    (hC.linear_preimage Complex.equivRealProdCLM.toContinuousLinearMap.toLinearMap).inter hpar
  have hDo : IsOpen D := (ho.preimage Complex.equivRealProdCLM.continuous).inter
    (isOpen_lt (Complex.continuous_re.pow 2) Complex.continuous_im)
  have hto : ∀ z ∈ R, (⟨z.re, normSq z⟩ : ℂ) ∈ D := fun z hz => by
    refine ⟨hz.2, ?_⟩
    show z.re ^ 2 < normSq z
    rw [normSq_apply]
    nlinarith [mul_pos hz.1 hz.1]
  have hinv : ∀ u ∈ D, (⟨u.re, Real.sqrt (u.im - u.re ^ 2)⟩ : ℂ) ∈ R := fun u hu => by
    refine ⟨Real.sqrt_pos.2 (sub_pos.2 hu.2), ?_⟩
    convert hu.1 using 2
    rw [normSq_apply, Real.mul_self_sqrt (sub_nonneg.2 hu.2.le)]
    ring
  let q : R ≃ₜ D :=
    { toFun := fun z => ⟨⟨(z : ℂ).re, normSq (z : ℂ)⟩, hto _ z.2⟩
      invFun := fun u => ⟨⟨(u : ℂ).re, Real.sqrt ((u : ℂ).im - (u : ℂ).re ^ 2)⟩, hinv _ u.2⟩
      left_inv := fun z => Subtype.ext (Complex.ext rfl (by
        show Real.sqrt (normSq (z : ℂ) - (z : ℂ).re ^ 2) = (z : ℂ).im
        rw [normSq_apply, show (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im - (z : ℂ).re ^ 2 =
          (z : ℂ).im ^ 2 by ring, Real.sqrt_sq z.2.1.le]))
      right_inv := fun u => Subtype.ext (Complex.ext rfl (by
        show normSq (⟨(u : ℂ).re, Real.sqrt ((u : ℂ).im - (u : ℂ).re ^ 2)⟩ : ℂ) = (u : ℂ).im
        rw [normSq_apply, Real.mul_self_sqrt (sub_nonneg.2 u.2.2.le)]
        ring))
      continuous_toFun := Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (by fun_prop) (by fun_prop))) _
      continuous_invFun := Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (by fun_prop) (by fun_prop))) _ }
  obtain ⟨M, hM⟩ := hb.subset_closedBall 0
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨e⟩ := nonempty_homeomorph_ball_of_convex hDo hDc ⟨_, hto z₀ hz₀⟩
    ((isBounded_closedBall (x := (0 : ℂ)) (r := M + M ^ 2)).subset fun u hu => by
      rw [mem_closedBall_zero_iff]
      have hz := mem_closedBall_zero_iff.1 (hM (hinv u hu))
      have h1 := (Complex.norm_le_abs_re_add_abs_im u)
      have h2 : |u.re| ≤ M := (Complex.abs_re_le_norm ⟨u.re, Real.sqrt (u.im - u.re ^ 2)⟩).trans hz
      have h3 : ‖(⟨u.re, Real.sqrt (u.im - u.re ^ 2)⟩ : ℂ)‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz 2
      rw [Complex.sq_norm, normSq_apply] at h3
      simp only [Real.mul_self_sqrt (sub_nonneg.2 hu.2.le)] at h3
      have h4 : 0 ≤ u.im := (sq_nonneg _).trans hu.2.le
      rw [abs_of_nonneg h4] at h1
      nlinarith)
  exact ⟨q.trans e⟩

/-- The conditions on the real part and the squared norm for lying inside some round circles
and outside others are convex and open. -/
theorem convex_roundConditions (a b : ℝ) :
    Convex ℝ {q : ℝ × ℝ | q.2 - (a + b) * q.1 + a * b < 0} ∧
      Convex ℝ {q : ℝ × ℝ | 0 < q.2 - (a + b) * q.1 + a * b} ∧
      IsOpen {q : ℝ × ℝ | q.2 - (a + b) * q.1 + a * b < 0} ∧
      IsOpen {q : ℝ × ℝ | 0 < q.2 - (a + b) * q.1 + a * b} := by
  set L : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ - (a + b) • LinearMap.fst ℝ ℝ ℝ
  have h1 : {q : ℝ × ℝ | q.2 - (a + b) * q.1 + a * b < 0} = L ⁻¹' Iio (-(a * b)) := by
    ext q; simp [L]; constructor <;> intro h <;> linarith
  have h2 : {q : ℝ × ℝ | 0 < q.2 - (a + b) * q.1 + a * b} = L ⁻¹' Ioi (-(a * b)) := by
    ext q; simp [L]; constructor <;> intro h <;> linarith
  exact ⟨h1 ▸ (convex_Iio _).linear_preimage L, h2 ▸ (convex_Ioi _).linear_preimage L,
    isOpen_lt (by fun_prop) (by fun_prop), isOpen_lt (by fun_prop) (by fun_prop)⟩

/-- The inside of a round circle by horizontal slices. -/
theorem roundForm_neg_iff {a b : ℝ} (z : ℂ) :
    roundForm a b z < 0 ↔
      (a + b) / 2 - Real.sqrt (max 0 (((b - a) / 2) ^ 2 - z.im ^ 2)) < z.re ∧
        z.re < (a + b) / 2 + Real.sqrt (max 0 (((b - a) / 2) ^ 2 - z.im ^ 2)) := by
  rw [roundForm_eq]
  set s := Real.sqrt (max 0 (((b - a) / 2) ^ 2 - z.im ^ 2)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = max 0 (((b - a) / 2) ^ 2 - z.im ^ 2) := Real.sq_sqrt (le_max_left _ _)
  constructor
  · intro h
    have hpos : max 0 (((b - a) / 2) ^ 2 - z.im ^ 2) = ((b - a) / 2) ^ 2 - z.im ^ 2 :=
      max_eq_right (by nlinarith [sq_nonneg (z.re - (a + b) / 2)])
    rw [hpos] at hsq
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    have hpos : 0 < s := by linarith
    rcases max_cases 0 (((b - a) / 2) ^ 2 - z.im ^ 2) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hsq
    · nlinarith
    · nlinarith

/-- Right of the centre, the outside of a round circle by horizontal slices. -/
theorem roundForm_pos_iff {a b : ℝ} (z : ℂ) (hz : (a + b) / 2 < z.re) :
    0 < roundForm a b z ↔
      (a + b) / 2 + Real.sqrt (max 0 (((b - a) / 2) ^ 2 - z.im ^ 2)) < z.re := by
  rw [roundForm_eq]
  set s := Real.sqrt (max 0 (((b - a) / 2) ^ 2 - z.im ^ 2)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = max 0 (((b - a) / 2) ^ 2 - z.im ^ 2) := Real.sq_sqrt (le_max_left _ _)
  constructor
  · intro h
    rcases max_cases 0 (((b - a) / 2) ^ 2 - z.im ^ 2) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hsq
    · nlinarith
    · nlinarith
  · intro h
    rcases max_cases 0 (((b - a) / 2) ^ 2 - z.im ^ 2) with ⟨he, hle⟩ | ⟨he, -⟩ <;> rw [he] at hsq
    · nlinarith
    · nlinarith

/-- Two discs with a third removed that lies on their left: a disc. -/
theorem nonempty_homeomorph_lens {p₁ p₂ q₁ q₂ r₁ r₂ x₀ : ℝ}
    (hside : ∀ z : ℂ, roundForm p₁ p₂ z < 0 → roundForm q₁ q₂ z < 0 → 0 < roundForm r₁ r₂ z →
      (r₁ + r₂) / 2 < z.re)
    (hx₀ : roundForm p₁ p₂ x₀ < 0 ∧ roundForm q₁ q₂ x₀ < 0 ∧ 0 < roundForm r₁ r₂ x₀) :
    Nonempty ({z : ℂ | roundForm p₁ p₂ z < 0 ∧ roundForm q₁ q₂ z < 0 ∧ 0 < roundForm r₁ r₂ z} ≃ₜ
      ball (0 : ℂ) 1) := by
  set R := {z : ℂ | roundForm p₁ p₂ z < 0 ∧ roundForm q₁ q₂ z < 0 ∧ 0 < roundForm r₁ r₂ z}
  have hconn : IsPreconnected R := by
    obtain ⟨hp, -, -, -⟩ := convex_roundConditions p₁ p₂
    obtain ⟨hq, -, -, -⟩ := convex_roundConditions q₁ q₂
    obtain ⟨-, hr, -, -⟩ := convex_roundConditions r₁ r₂
    have h := isPreconnected_of_convex (hp.inter (hq.inter hr)) (x₀ := x₀) (by
      simpa [roundForm] using hx₀)
    convert h using 1
    ext z
    simp [R, roundForm]
  set L : ℝ → ℝ → ℝ → ℝ := fun a b y =>
    (a + b) / 2 - Real.sqrt (max 0 (((b - a) / 2) ^ 2 - y ^ 2)) with hL
  set U : ℝ → ℝ → ℝ → ℝ := fun a b y =>
    (a + b) / 2 + Real.sqrt (max 0 (((b - a) / 2) ^ 2 - y ^ 2)) with hU
  refine nonempty_homeomorph_between
    (f := fun y => max (max (L p₁ p₂ y) (L q₁ q₂ y)) (U r₁ r₂ y))
    (g := fun y => min (U p₁ p₂ y) (U q₁ q₂ y)) (by simp only [hL, hU]; fun_prop)
    (by simp only [hU]; fun_prop) (fun z => ?_) ⟨(x₀ : ℂ), hx₀⟩ hconn ?_
  · show (roundForm p₁ p₂ z < 0 ∧ roundForm q₁ q₂ z < 0 ∧ 0 < roundForm r₁ r₂ z) ↔ _
    constructor
    · rintro ⟨hp, hq, hr⟩
      have hc := hside z hp hq hr
      rw [roundForm_pos_iff z hc] at hr
      rw [roundForm_neg_iff] at hp hq
      exact ⟨max_lt (max_lt hp.1 hq.1) hr, lt_min hp.2 hq.2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨hpq, hr⟩ := max_lt_iff.1 h1
      obtain ⟨hp, hq⟩ := max_lt_iff.1 hpq
      obtain ⟨hp', hq'⟩ := lt_min_iff.1 h2
      refine ⟨(roundForm_neg_iff z).2 ⟨hp, hp'⟩, (roundForm_neg_iff z).2 ⟨hq, hq'⟩, ?_⟩
      have hc : (r₁ + r₂) / 2 < z.re := lt_of_le_of_lt (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hr
      exact (roundForm_pos_iff z hc).2 hr
  · refine (isBounded_ball (x := (((p₁ + p₂) / 2 : ℝ) : ℂ)) (r := |p₂ - p₁| / 2)).subset
      fun z hz => ?_
    have h := hz.1
    rw [roundForm_eq_norm] at h
    rw [mem_ball_iff_norm]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [div_pow, sq_abs, ← div_pow]
    exact sub_neg.1 h

/-- The reflection of the plane in the imaginary axis on round forms. -/
theorem roundForm_neg (a b : ℝ) (z : ℂ) : roundForm a b (-z) = roundForm (-b) (-a) z := by
  simp only [roundForm_eq, neg_re, neg_im]
  ring

/-- Two discs with a third removed that lies on their right: a disc. -/
theorem nonempty_homeomorph_lens_left {p₁ p₂ q₁ q₂ r₁ r₂ x₀ : ℝ}
    (hside : ∀ z : ℂ, roundForm p₁ p₂ z < 0 → roundForm q₁ q₂ z < 0 → 0 < roundForm r₁ r₂ z →
      z.re < (r₁ + r₂) / 2)
    (hx₀ : roundForm p₁ p₂ x₀ < 0 ∧ roundForm q₁ q₂ x₀ < 0 ∧ 0 < roundForm r₁ r₂ x₀) :
    Nonempty ({z : ℂ | roundForm p₁ p₂ z < 0 ∧ roundForm q₁ q₂ z < 0 ∧ 0 < roundForm r₁ r₂ z} ≃ₜ
      ball (0 : ℂ) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_lens (p₁ := -p₂) (p₂ := -p₁) (q₁ := -q₂) (q₂ := -q₁)
    (r₁ := -r₂) (r₂ := -r₁) (x₀ := -x₀) (fun z hp hq hr => by
      rw [← roundForm_neg] at hp hq hr
      have := hside (-z) hp hq hr
      simp only [neg_re] at this
      linarith) (by simpa [← roundForm_neg] using hx₀)
  refine ⟨((Homeomorph.neg ℂ).sets ?_).trans e⟩
  ext z
  simp [← roundForm_neg]

/-- A disc with two others removed, one around its right end and one meeting it on the left, is
a disc when the inversion about a point of the first turns it into a lens. -/
theorem nonempty_homeomorph_outer {p₁ p₂ q₁ q₂ r₁ r₂ c x₀ : ℝ}
    (hp₁ : p₁ < c) (hp₂ : c < p₂) (hq : q₁ < c ∧ q₂ < c) (hr : r₁ < c ∧ r₂ < c)
    (hside : ∀ z : ℂ, roundForm (1 / (p₁ - c)) (1 / (p₂ - c)) z < 0 →
      roundForm (1 / (q₂ - c)) (1 / (q₁ - c)) z < 0 →
      0 < roundForm (1 / (r₂ - c)) (1 / (r₁ - c)) z →
      z.re < (1 / (r₂ - c) + 1 / (r₁ - c)) / 2)
    (hx₀ : 0 < roundForm p₁ p₂ x₀ ∧ roundForm q₁ q₂ x₀ < 0 ∧ 0 < roundForm r₁ r₂ x₀) :
    Nonempty ({z : ℂ | 0 < roundForm p₁ p₂ z ∧ roundForm q₁ q₂ z < 0 ∧ 0 < roundForm r₁ r₂ z} ≃ₜ
      ball (0 : ℂ) 1) := by
  set A := {z : ℂ | 0 < roundForm p₁ p₂ z ∧ roundForm q₁ q₂ z < 0 ∧ 0 < roundForm r₁ r₂ z}
  set B := {u : ℂ | roundForm (1 / (p₁ - c)) (1 / (p₂ - c)) u < 0 ∧
    roundForm (1 / (q₂ - c)) (1 / (q₁ - c)) u < 0 ∧ 0 < roundForm (1 / (r₂ - c)) (1 / (r₁ - c)) u}
  have hP : (p₁ - c) * (p₂ - c) < 0 := mul_neg_of_neg_of_pos (sub_neg.2 hp₁) (sub_pos.2 hp₂)
  have hQ : 0 < (q₁ - c) * (q₂ - c) := mul_pos_of_neg_of_neg (sub_neg.2 hq.1) (sub_neg.2 hq.2)
  have hR : 0 < (r₁ - c) * (r₂ - c) := mul_pos_of_neg_of_neg (sub_neg.2 hr.1) (sub_neg.2 hr.2)
  have hu0 : ∀ u ∈ B, u ≠ 0 := by
    rintro u ⟨-, hu, -⟩ rfl
    simp only [roundForm, map_zero, zero_re, mul_zero, sub_zero, zero_add] at hu
    have : 0 < 1 / (q₂ - c) * (1 / (q₁ - c)) :=
      mul_pos_of_neg_of_neg (one_div_neg.2 (sub_neg.2 hq.2)) (one_div_neg.2 (sub_neg.2 hq.1))
    exact hu.not_ge this.le
  have hz0 : ∀ z ∈ A, z - c ≠ 0 := by
    intro z hz h0
    have hz' := hz.2.1
    rw [sub_eq_zero.1 h0, roundForm_eq] at hz'
    simp only [ofReal_re, ofReal_im] at hz'
    nlinarith
  have hiff : ∀ u : ℂ, u ≠ 0 → (c + 1 / u ∈ A ↔ u ∈ B) := by
    intro u hu
    have hn : 0 < normSq u := normSq_pos.2 hu
    have e1 := roundForm_inversion 1 c p₁ p₂ hp₁.ne hp₂.ne' hu
    have e2 := roundForm_inversion 1 c q₁ q₂ hq.1.ne hq.2.ne hu
    have e3 := roundForm_inversion 1 c r₁ r₂ hr.1.ne hr.2.ne hu
    rw [ofReal_one] at e1 e2 e3
    simp only [A, B, mem_ofPred_eq, roundForm_comm (1 / (q₂ - c)), roundForm_comm (1 / (r₂ - c))]
    refine and_congr ?_ (and_congr ?_ ?_)
    · rw [← mul_pos_iff_of_pos_right hn, e1]
      constructor <;> intro h <;> nlinarith
    · rw [← mul_lt_mul_iff_of_pos_right hn, zero_mul, e2]
      constructor <;> intro h <;> nlinarith
    · rw [← mul_pos_iff_of_pos_right hn, e3]
      exact mul_pos_iff_of_pos_left hR
  have hto : ∀ z ∈ A, 1 / (z - c) ∈ B := fun z hz => by
    rw [← hiff _ (one_div_ne_zero (hz0 z hz)), one_div_one_div, add_sub_cancel]
    exact hz
  let q : A ≃ₜ B :=
    { toFun := fun z => ⟨1 / ((z : ℂ) - c), hto _ z.2⟩
      invFun := fun u => ⟨c + 1 / (u : ℂ), (hiff _ (hu0 _ u.2)).2 u.2⟩
      left_inv := fun z => Subtype.ext (by simp)
      right_inv := fun u => Subtype.ext (by simp)
      continuous_toFun := Continuous.subtype_mk
        (continuous_const.div (by fun_prop) fun z => hz0 _ z.2) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_const.add (continuous_const.div (by fun_prop) fun u => hu0 _ u.2)) _ }
  have hx : ((1 / (x₀ - c) : ℝ) : ℂ) ∈ B := by
    convert hto _ (show (x₀ : ℂ) ∈ A from hx₀) using 1
    push_cast
    exact rfl
  obtain ⟨e⟩ := nonempty_homeomorph_lens_left hside hx
  exact ⟨q.trans e⟩

end FloerAnalysis.HS

end
