/-
Homeomorphisms of the solid cylinder that move the points of the side wall vertically.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Alexander
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Rescale
import Canon.Lemmas.Jordan.Arc
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sliding the points of the side wall back

Let a homeomorphism of the solid cylinder fix the points of the two discs and move the points of
the side wall only vertically.  What it does to a cobordism, and to finitely many points off the
wall, is also done by a homeomorphism that fixes every point of the boundary: near the wall the
cobordism consists of strips, and these can be slid along themselves.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_bijOn_straight`: near the wall the strips can be made
  straight.
* `ComparisonTheorems.WehrliEmbedded.exists_bijOn_of_wall`: the homeomorphism that fixes the boundary.
-/

open Set Metric Filter Topology BarNatan.CylinderCobordism
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- **Making the strips straight.**  A homeomorphism of the solid cylinder that keeps the radii and
the levels and fixes the points of the side wall carries the part of a cobordism near the wall to
the radial strips over its end points. -/
theorem exists_bijOn_straight {B T₀ T₁ : Set ℂ} {C : Set (ℂ × ℝ)} (hC : IsCobordism B T₀ T₁ C) :
    ∃ (S : ℂ × ℝ → ℂ × ℝ) (δ : ℝ), 0 < δ ∧ δ < 1 ∧ Continuous S ∧
      BijOn S solidCylinder solidCylinder ∧ (∀ q, ‖(S q).1‖ = ‖q.1‖ ∧ (S q).2 = q.2) ∧
      (∀ q ∈ solidCylinder, ‖q.1‖ = 1 → S q = q) ∧
      ∀ q ∈ solidCylinder, 1 - δ ≤ ‖q.1‖ → (q ∈ C ↔ ∃ p ∈ B, (S q).1 = ‖q.1‖ * p) := by
  obtain ⟨⟨hBf, -, -, -, hB⟩, -, -, hsub, -, -, -, -⟩ := id hC
  have hBn : ∀ p ∈ B, ‖p‖ = 1 := fun p hp => mem_sphere_zero_iff_norm.1 (hB.symm.subset hp).2
  -- the sectors and the strips
  set N : ℕ := hBf.toFinset.card with hN
  have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ x in 𝓝[>] (0 : ℝ), x < a := fun ha =>
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  obtain ⟨η, hηB, hη⟩ : ∃ η : ℝ, (∀ a ∈ B ×ˢ B, a.1 ≠ a.2 → η < ‖a.1 - a.2‖ / 3) ∧ 0 < η := by
    refine ((((hBf.prod hBf).eventually_all).2 fun a _ => ?_).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    by_cases h : a.1 = a.2
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (small (by have := norm_pos_iff.2 (sub_ne_zero.2 h); positivity)).mono fun _ h' _ => h'
  set ε : ℝ := η / (2 * (N + 1)) with hε
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hε0 : 0 < ε := by positivity
  have hεη : ε ≤ η := div_le_self hη.le (by linarith)
  obtain ⟨δ, f, hδ, hδ1, hf, hf1, hfb, hiff⟩ := exists_wall_graphs hC hε0
  have hδ1' : 0 < 1 - δ := by linarith
  -- the angles
  let ρ : ℂ × ℝ → ℝ := fun q => max ‖q.1‖ (1 - δ)
  have hρ0 : ∀ q, 0 < ρ q := fun q => hδ1'.trans_le (le_max_right _ _)
  have hρc : Continuous ρ := by fun_prop
  let A : ℂ × ℝ → ℝ := fun q => ∑ p ∈ hBf.toFinset, plateau η p ((ρ q)⁻¹ • q.1) * -f p (ρ q, q.2)
  have hAc : Continuous A := continuous_finsetSum _ fun p hp =>
    ((continuous_plateau η p).comp ((hρc.inv₀ fun q => (hρ0 q).ne').smul continuous_fst)).mul
      ((hf p (hBf.mem_toFinset.1 hp)).continuous.comp (hρc.prodMk continuous_snd)).neg
  have hAl : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) r,
      ∀ w ∈ sphere (0 : ℂ) r, r * |A (z, t) - A (w, t)| ≤ ‖z - w‖ / 2 := by
    intro r hr t ht z hz w hw
    rw [mem_sphere_zero_iff_norm] at hz hw
    set r' : ℝ := max r (1 - δ) with hr'
    have hr'0 : 0 < r' := hδ1'.trans_le (le_max_right _ _)
    have hr'I : r' ∈ Icc (1 - δ) 1 := ⟨le_max_right _ _, max_le hr.2 (by linarith)⟩
    have ez : ρ (z, t) = r' := by simp only [ρ, hz, hr']
    have ew : ρ (w, t) = r' := by simp only [ρ, hw, hr']
    have h1 : |A (z, t) - A (w, t)| ≤ ∑ p ∈ hBf.toFinset, ‖z - w‖ / r' / η * ε := by
      simp only [A, ez, ew]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [← sub_mul, abs_mul, abs_neg]
      refine mul_le_mul ((abs_plateau_sub_le hη _ _ _).trans_eq ?_)
        (hfb p (hBf.mem_toFinset.1 hp) r' hr'I t ht).le (abs_nonneg _) (by positivity)
      rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hr'0.le, inv_mul_eq_div]
    rw [Finset.sum_const, nsmul_eq_mul, ← hN] at h1
    have h2 : r * |A (z, t) - A (w, t)| ≤ r' * (N * (‖z - w‖ / r' / η * ε)) :=
      mul_le_mul (le_max_left _ _) h1 (abs_nonneg _) hr'0.le
    refine h2.trans ?_
    have h3 : r' * (N * (‖z - w‖ / r' / η * ε)) = ‖z - w‖ / 2 * (N / (N + 1)) := by
      rw [hε]
      field_simp
    rw [h3]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  let S : ℂ × ℝ → ℂ × ℝ := fun q => (q.1 * Complex.exp (A q * Complex.I), q.2)
  have hS : BijOn S solidCylinder solidCylinder :=
    bijOn_solidCylinder_of_lipschitz (φ := fun _ s => s) (fun _ _ => bijOn_id _) hAl
  have hSn : ∀ q, ‖(S q).1‖ = ‖q.1‖ := fun q => by
    show ‖q.1 * Complex.exp (A q * Complex.I)‖ = _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  -- a point of a strip becomes a point of the straight strip
  have hstrip : ∀ r ∈ Icc (1 - δ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ B,
      S (r * (p * Complex.exp (f p (r, s) * Complex.I)), s) = (r * p, s) := by
    intro r hr s hs p hp
    have hr0 : 0 < r := hδ1'.trans_le hr.1
    set w : ℂ := p * Complex.exp (f p (r, s) * Complex.I) with hw
    have hw1 : ‖w‖ = 1 := by rw [hw, norm_mul, hBn p hp, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hrw : ‖(r : ℂ) * w‖ = r := by
      rw [norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hwp : ‖w - p‖ ≤ η := by
      have h1 := norm_mul_exp_sub_le p (f p (r, s)) 0
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_zero, hBn p hp,
        one_mul] at h1
      exact h1.trans ((hfb p hp r hr s hs).le.trans hεη)
    have hρr : ρ ((r : ℂ) * w, s) = r := by simp only [ρ, hrw, max_eq_left hr.1]
    have hA : A ((r : ℂ) * w, s) = -f p (r, s) := by
      have h1 : (r : ℝ)⁻¹ • ((r : ℂ) * w) = w := by
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne',
          Complex.ofReal_one, one_mul]
      simp only [A, hρr, h1]
      rw [Finset.sum_eq_single p, plateau_eq_one hη hwp, one_mul]
      · intro q hq hqp
        have h2 := hηB (p, q) ⟨hp, hBf.mem_toFinset.1 hq⟩ (Ne.symm hqp)
        have h3 : ‖p - q‖ ≤ ‖w - p‖ + ‖w - q‖ := by
          rw [norm_sub_rev w p]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        rw [plateau_eq_zero hη (by dsimp only at h2; linarith), zero_mul]
      · exact fun h2 => absurd (hBf.mem_toFinset.2 hp) h2
    show ((r : ℂ) * w * Complex.exp (A ((r : ℂ) * w, s) * Complex.I), s) = _
    rw [hA, hw, mul_assoc, mul_assoc, ← Complex.exp_add]
    have e : (f p (r, s) : ℂ) * Complex.I + ((-f p (r, s) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [e, Complex.exp_zero, mul_one]
  refine ⟨S, δ, hδ, hδ1, ?_, hS, fun q => ⟨hSn q, rfl⟩, fun q hq hq1 => ?_, fun q hq hq1 => ?_⟩
  · exact (continuous_fst.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp hAc).mul continuous_const))).prodMk continuous_snd
  · have h4 : ρ q = 1 := by
      show max ‖q.1‖ (1 - δ) = 1
      rw [hq1, max_eq_left (by linarith)]
    have h5 : A q = 0 := Finset.sum_eq_zero fun p hp => by
      rw [h4, hf1 p (hBf.mem_toFinset.1 hp) _ hq.2, neg_zero, mul_zero]
    show (q.1 * Complex.exp (A q * Complex.I), q.2) = q
    rw [h5, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  · have hr : ‖q.1‖ ∈ Icc (1 - δ) 1 := ⟨hq1, mem_closedBall_zero_iff.1 hq.1⟩
    have hr0 : (‖q.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hδ1'.trans_le hq1).ne'
    constructor
    · intro hqC
      have h1 : (‖q.1‖ : ℂ) * (q.1 / ‖q.1‖) = q.1 := mul_div_cancel₀ q.1 hr0
      have h2 : ‖q.1 / (‖q.1‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (hδ1'.trans_le hq1).ne']
      obtain ⟨p, hp, h3⟩ := (hiff ‖q.1‖ hr q.2 hq.2 _ h2).1 (by rwa [h1])
      refine ⟨p, hp, ?_⟩
      have h4 := hstrip ‖q.1‖ hr q.2 hq.2 p hp
      rw [← h3, h1] at h4
      exact congrArg Prod.fst h4
    · rintro ⟨p, hp, h1⟩
      have h2 := hstrip ‖q.1‖ hr q.2 hq.2 p hp
      have h3 : ((‖q.1‖ : ℂ) * (p * Complex.exp (f p (‖q.1‖, q.2) * Complex.I)), q.2) ∈ C :=
        (hiff ‖q.1‖ hr q.2 hq.2 _ (by
          rw [norm_mul, hBn p hp, Complex.norm_exp_ofReal_mul_I, mul_one])).2 ⟨p, hp, rfl⟩
      have h4 : S q = (‖q.1‖ * p, q.2) := Prod.ext h1 rfl
      rwa [← hS.injOn hq (hsub h3) (h4.trans h2.symm)] at h3

/-- **Sliding the points of the side wall back.**  Let `g` be a homeomorphism of the solid cylinder
that fixes the points of the two discs and moves the points of the side wall only vertically, and
let `D` be a finite set of points off the side wall.  A homeomorphism that fixes every point of the
boundary carries the cobordism `C` and the set `D` to the same sets as `g`. -/
theorem exists_bijOn_of_wall {B T₀ T₁ : Set ℂ} {C D : Set (ℂ × ℝ)} (hC : IsCobordism B T₀ T₁ C)
    (hD : D.Finite) (hD' : ∀ q ∈ D, q ∈ solidCylinder ∧ ‖q.1‖ < 1) {g : ℂ × ℝ → ℂ × ℝ}
    (hg : ContinuousOn g solidCylinder) (hb : BijOn g solidCylinder solidCylinder)
    (hdisc : ∀ q ∈ solidCylinder, q.2 = 0 ∨ q.2 = 1 → g q = q)
    (hwall : ∀ q ∈ solidCylinder, ‖q.1‖ = 1 → (g q).1 = q.1) :
    ∃ h : ℂ × ℝ → ℂ × ℝ, ContinuousOn h solidCylinder ∧ BijOn h solidCylinder solidCylinder ∧
      (∀ q ∈ solidCylinder, ‖q.1‖ = 1 ∨ q.2 = 0 ∨ q.2 = 1 → h q = q) ∧
      h '' C = g '' C ∧ h '' D = g '' D := by
  have hsub : C ⊆ solidCylinder := hC.2.2.2.1
  obtain ⟨S, δ₀, hδ₀, hδ₀1, hSc, hSb, hS, hSw, hSC⟩ := exists_bijOn_straight hC
  obtain ⟨δ, hδD, hδδ, hδ⟩ : ∃ δ : ℝ, (∀ q ∈ D, δ < 1 - ‖q.1‖) ∧ δ < δ₀ ∧ 0 < δ := by
    have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ x in 𝓝[>] (0 : ℝ), x < a := fun ha =>
      nhdsWithin_le_nhds (Iio_mem_nhds ha)
    exact (((hD.eventually_all).2 fun q hq => small (sub_pos.2 (hD' q hq).2)).and
      ((small hδ₀).and self_mem_nhdsWithin)).exists
  have hδ1 : 0 < 1 - δ := by linarith
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- what `g` does to the levels on a line of the wall
  have hline : ∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Icc (0 : ℝ) 1, (w, t) ∈ solidCylinder := fun w hw t ht =>
    ⟨mem_closedBall_zero_iff.2 hw.le, ht⟩
  have hmono : ∀ w : ℂ, ‖w‖ = 1 → StrictMonoOn (fun t => (g (w, t)).2) (Icc 0 1) := by
    intro w hw
    refine ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one ?_ ?_ ?_
    · show (g (w, 0)).2 ≤ (g (w, 1)).2
      rw [hdisc _ (hline w hw 0 hI0) (Or.inl rfl), hdisc _ (hline w hw 1 hI1) (Or.inr rfl)]
      exact zero_le_one
    · exact continuous_snd.comp_continuousOn
        (hg.comp (Continuous.prodMk_right w).continuousOn fun t ht => hline w hw t ht)
    · intro s hs t ht hst
      have h1 : g (w, s) = g (w, t) := Prod.ext
        ((hwall _ (hline w hw s hs) hw).trans (hwall _ (hline w hw t ht) hw).symm) hst
      exact congrArg Prod.snd (hb.injOn (hline w hw s hs) (hline w hw t ht) h1)
  -- the slide along the vertical lines near the wall
  let W : ℂ → ℂ := fun z => (max ‖z‖ (1 - δ))⁻¹ • z
  have hm0 : ∀ z : ℂ, 0 < max ‖z‖ (1 - δ) := fun z => hδ1.trans_le (le_max_right _ _)
  have hWn : ∀ z, ‖W z‖ = (max ‖z‖ (1 - δ))⁻¹ * ‖z‖ := fun z => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hm0 z).le]
  have hW1 : ∀ z, 1 - δ ≤ ‖z‖ → ‖W z‖ = 1 := fun z hz => by
    rw [hWn, max_eq_left hz, inv_mul_cancel₀ (hδ1.trans_le hz).ne']
  have hWle : ∀ z, ‖W z‖ ≤ 1 := fun z => by
    rw [hWn, inv_mul_le_one₀ (hm0 z)]
    exact le_max_left _ _
  have hWc : Continuous W :=
    ((continuous_norm.max continuous_const).inv₀ fun z => (hm0 z).ne').smul continuous_id
  let l : ℝ → ℝ := fun r => max 0 (1 - (1 - r) / δ)
  have hlc : Continuous l := by fun_prop
  have hl0 : ∀ r, r ≤ 1 - δ → l r = 0 := fun r hr =>
    max_eq_left (by linarith [(one_le_div hδ).2 (by linarith : δ ≤ 1 - r)])
  have hl1 : l 1 = 1 := by simp [l]
  have hlI : ∀ r, r ≤ 1 → l r ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [div_nonneg (sub_nonneg.2 hr) hδ.le])⟩
  let L : ℂ × ℝ → ℝ := fun q => (1 - l ‖q.1‖) * q.2 + l ‖q.1‖ * (g (W q.1, q.2)).2
  let K : ℂ × ℝ → ℂ × ℝ := fun q => (q.1, L q)
  have hWq : MapsTo (fun q : ℂ × ℝ => (W q.1, q.2)) solidCylinder solidCylinder := fun q hq =>
    ⟨mem_closedBall_zero_iff.2 (hWle q.1), hq.2⟩
  have hKc : ContinuousOn K solidCylinder := by
    refine continuous_fst.continuousOn.prodMk (ContinuousOn.add (by fun_prop)
      (ContinuousOn.mul (by fun_prop) (continuous_snd.comp_continuousOn (hg.comp ?_ hWq))))
    exact ((hWc.comp continuous_fst).prodMk continuous_snd).continuousOn
  have hKin : ∀ q : ℂ × ℝ, ‖q.1‖ ≤ 1 - δ → K q = q := fun q hq => Prod.ext rfl (by
    show (1 - l ‖q.1‖) * q.2 + l ‖q.1‖ * (g (W q.1, q.2)).2 = q.2
    rw [hl0 _ hq]
    ring)
  have hKd : ∀ q ∈ solidCylinder, q.2 = 0 ∨ q.2 = 1 → K q = q := fun q hq h => Prod.ext rfl (by
    show (1 - l ‖q.1‖) * q.2 + l ‖q.1‖ * (g (W q.1, q.2)).2 = q.2
    rw [hdisc _ (hWq hq) h]
    ring)
  have hLb : ∀ z : ℂ, ‖z‖ ≤ 1 → BijOn (fun t => L (z, t)) (Icc 0 1) (Icc 0 1) := by
    intro z hz
    have hzq : ∀ t ∈ Icc (0 : ℝ) 1, (z, t) ∈ solidCylinder := fun t ht =>
      ⟨mem_closedBall_zero_iff.2 hz, ht⟩
    have e0 : L (z, 0) = 0 := congrArg Prod.snd (hKd _ (hzq 0 hI0) (Or.inl rfl))
    have e1 : L (z, 1) = 1 := congrArg Prod.snd (hKd _ (hzq 1 hI1) (Or.inr rfl))
    have hc : ContinuousOn (fun t => L (z, t)) (Icc 0 1) := continuous_snd.comp_continuousOn
      (hKc.comp (Continuous.prodMk_right z).continuousOn fun t ht => hzq t ht)
    have hm : StrictMonoOn (fun t => L (z, t)) (Icc 0 1) := by
      intro s hs t ht hst
      show (1 - l ‖z‖) * s + l ‖z‖ * (g (W z, s)).2 < (1 - l ‖z‖) * t + l ‖z‖ * (g (W z, t)).2
      rcases le_total ‖z‖ (1 - δ) with h | h
      · rw [hl0 _ h]
        linarith
      · have h1 : (g (W z, s)).2 < (g (W z, t)).2 := hmono _ (hW1 z h) hs ht hst
        obtain ⟨h2, h3⟩ := hlI _ hz
        rcases h2.eq_or_lt with h4 | h4
        · rw [← h4]
          linarith
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hst.le (sub_nonneg.2 h3))
            (mul_lt_mul_of_pos_left h1 h4)
    refine ⟨fun t ht => ⟨e0 ▸ hm.monotoneOn hI0 ht ht.1, e1 ▸ hm.monotoneOn ht hI1 ht.2⟩,
      hm.injOn, ?_⟩
    have h := intermediate_value_Icc zero_le_one hc
    rwa [e0, e1] at h
  have hKb : BijOn K solidCylinder solidCylinder := by
    refine ⟨fun q hq => ⟨hq.1, (hLb q.1 (mem_closedBall_zero_iff.1 hq.1)).mapsTo hq.2⟩,
      fun q hq q' hq' h => ?_, fun q hq => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 ((hLb q.1 (mem_closedBall_zero_iff.1 hq.1)).injOn hq.2 hq'.2 ?_)
      show L (q.1, q.2) = L (q.1, q'.2)
      rw [show L (q.1, q'.2) = L q' by rw [h1]]
      exact h2
    · obtain ⟨t, ht, h⟩ := (hLb q.1 (mem_closedBall_zero_iff.1 hq.1)).surjOn hq.2
      exact ⟨(q.1, t), ⟨hq.1, ht⟩, Prod.ext rfl h⟩
  -- the slide along the strips
  set S' := Function.invFunOn S solidCylinder
  have hS' : InvOn S' S solidCylinder solidCylinder := hSb.invOn_invFunOn
  have hS'm : MapsTo S' solidCylinder solidCylinder := hSb.surjOn.mapsTo_invFunOn
  have hS'c : ContinuousOn S' solidCylinder := by
    have := Jordan.continuousOn_invFunOn isCompact_solidCylinder hSc.continuousOn hSb.injOn
    rwa [hSb.image_eq] at this
  let k : ℂ × ℝ → ℂ × ℝ := fun q => S' (K (S q))
  have hkc : ContinuousOn k solidCylinder :=
    hS'c.comp (hKc.comp hSc.continuousOn hSb.mapsTo) (hKb.mapsTo.comp hSb.mapsTo)
  have hkb : BijOn k solidCylinder solidCylinder :=
    (hS'.symm.bijOn hS'm hSb.mapsTo).comp (hKb.comp hSb)
  have hSk : ∀ q ∈ solidCylinder, S (k q) = K (S q) := fun q hq =>
    hS'.2 (hKb.mapsTo (hSb.mapsTo hq))
  have hkid : ∀ q ∈ solidCylinder, K (S q) = S q → k q = q := fun q hq h => by
    show S' (K (S q)) = q
    rw [h]
    exact hS'.1 hq
  have hkin : ∀ q ∈ solidCylinder, ‖q.1‖ ≤ 1 - δ → k q = q := fun q hq h =>
    hkid q hq (hKin _ (by rwa [(hS q).1]))
  have hkC : ∀ q ∈ solidCylinder, k q ∈ C ↔ q ∈ C := fun q hq => by
    rcases le_total ‖q.1‖ (1 - δ) with h | h
    · rw [hkin q hq h]
    · have h1 : ‖(k q).1‖ = ‖q.1‖ := by rw [← (hS (k q)).1, hSk q hq, ← (hS q).1]
      rw [hSC q hq (by linarith), hSC _ (hkb.mapsTo hq) (by rw [h1]; linarith), h1, hSk q hq]
  have hkw : ∀ q ∈ solidCylinder, ‖q.1‖ = 1 → k q = g q := fun q hq h => by
    have h1 : K q = g q := by
      refine Prod.ext (hwall q hq h).symm ?_
      show (1 - l ‖q.1‖) * q.2 + l ‖q.1‖ * (g (W q.1, q.2)).2 = (g q).2
      have h2 : W q.1 = q.1 := by
        show (max ‖q.1‖ (1 - δ))⁻¹ • q.1 = q.1
        rw [h, max_eq_left (by linarith), inv_one, one_smul]
      rw [h2, h, hl1]
      ring
    have h3 : S (g q) = g q := hSw _ (hb.mapsTo hq) (by rw [hwall q hq h, h])
    show S' (K (S q)) = g q
    rw [hSw q hq h, h1, ← h3]
    exact (hS'.1 (hb.mapsTo hq)).trans h3.symm
  -- the corrected homeomorphism
  set k' := Function.invFunOn k solidCylinder
  have hk' : InvOn k' k solidCylinder solidCylinder := hkb.invOn_invFunOn
  have hk'm : MapsTo k' solidCylinder solidCylinder := hkb.surjOn.mapsTo_invFunOn
  have hk'c : ContinuousOn k' solidCylinder := by
    have := Jordan.continuousOn_invFunOn isCompact_solidCylinder hkc hkb.injOn
    rwa [hkb.image_eq] at this
  refine ⟨fun q => g (k' q), hg.comp hk'c hk'm, hb.comp (hk'.symm.bijOn hk'm hkb.mapsTo),
    fun q hq h => ?_, ?_, ?_⟩
  · obtain ⟨q', hq', h1, h2⟩ : ∃ q' ∈ solidCylinder, k q' = q ∧ g q' = q := by
      rcases h with h | h
      · obtain ⟨t, ht, h1⟩ : ∃ t ∈ Icc (0 : ℝ) 1, (g (q.1, t)).2 = q.2 := by
          have h1 := intermediate_value_Icc zero_le_one (continuous_snd.comp_continuousOn
            (hg.comp (Continuous.prodMk_right q.1).continuousOn fun t ht => hline q.1 h t ht))
          refine h1 ?_
          show q.2 ∈ Icc (g (q.1, 0)).2 (g (q.1, 1)).2
          rw [hdisc _ (hline q.1 h 0 hI0) (Or.inl rfl), hdisc _ (hline q.1 h 1 hI1) (Or.inr rfl)]
          exact hq.2
        have h2 : g (q.1, t) = q := Prod.ext (hwall _ (hline q.1 h t ht) h) h1
        exact ⟨(q.1, t), hline q.1 h t ht, (hkw _ (hline q.1 h t ht) h).trans h2, h2⟩
      · exact ⟨q, hq, hkid q hq (hKd _ (hSb.mapsTo hq) (by rwa [(hS q).2])), hdisc q hq h⟩
    show g (k' q) = q
    rw [← h1, hk'.1 hq', h1, h2]
  · rw [← image_image g k']
    congr 1
    ext q
    constructor
    · rintro ⟨q', hq', rfl⟩
      rw [← hkC _ (hk'm (hsub hq')), hk'.2 (hsub hq')]
      exact hq'
    · exact fun hq => ⟨k q, (hkC q (hsub hq)).2 hq, hk'.1 (hsub hq)⟩
  · refine image_congr fun q hq => congrArg g ?_
    have h1 := hkin q (hD' q hq).1 (by linarith [hδD q hq])
    conv_lhs => rw [← h1]
    exact hk'.1 (hD' q hq).1

end ComparisonTheorems.WehrliEmbedded
