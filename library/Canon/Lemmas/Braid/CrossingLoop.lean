/-
A polynomial family over the circle whose roots sweep the two sides of the crossing path.
-/
import Canon.Lemmas.Analysis.LinearisedApproximation
import Canon.Lemmas.Analysis.MonicRoots.Lift
import Canon.Lemmas.Analysis.ThinCurve
import Canon.Lemmas.Braid.CrossingSweep
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The loop of roots of a crossing path

The model path of coefficients is approximated by a polynomial in the time, and the time runs
along a thin polynomial loop around the interval, above it on one half of the circle and below it
on the other. The result is a monic polynomial whose coefficients are polynomials in `z`, with
simple roots over `|z| = 1`; their holonomy is the inverse of the product of the gap words, times
the product of the gap words with the generators inserted.

## Main results

* `Braid.CrossingPath.exists_rootLoop`.
-/

open Set
open scoped ContDiff Topology

namespace Braid.CrossingPath

open Complex (I sqrt)

variable {N k : ℕ}

/-- Simple roots at one time of the sweep. -/
theorem injective_of_near (i : Fin k → Fin N) (T : ℕ → List (Fin (N + 1 - 1) × Bool))
    {c U : Fin (N + 1) → ℂ} (hU : MonicRoots.IsRoots c U) {X δ η ε : ℝ} {ξ : ℂ}
    (hX : X ∈ Icc (0 : ℝ) (2 * k + 1)) (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hηδ : 8 * η ≤ δ)
    (hε : ε < η ^ (N + 1 + 2) * (3 / 4) ^ (N + 1))
    (hsep : ∀ j ≤ k, ∀ t ∈ Icc (2 * j : ℝ) (2 * j + 1), ∀ a b, a ≠ b →
      δ ≤ ‖wordConf (T j) (2 * j) t a - wordConf (T j) (2 * j) t b‖)
    (hξ : ‖ξ - X‖ ≤ 1 / 64)
    (hnear : (∑ l, ‖c l - coeffPath i T X l‖) * ((N : ℝ) + 1) ^ (N + 1) < η ^ (N + 1))
    (hlin : ∀ j : Fin k, |X - (2 * (j : ℕ) + 3 / 2)| ≤ 1 / 8 → ξ.im ≠ 0 ∧
      (∑ l, ‖c l - (coeffs (pairConf (i j) 0) l +
        (ξ - ((2 * (j : ℕ) + 3 / 2 : ℝ) : ℂ)) * slope (i j) l)‖) * ((N : ℝ) + 1) ^ (N + 1) ≤
          ε * ‖ξ - ((2 * (j : ℕ) + 3 / 2 : ℝ) : ℂ)‖) :
    Function.Injective U := by
  obtain ⟨j, hjl, hju⟩ : ∃ j : ℕ, (2 * j : ℝ) ≤ X ∧ X < 2 * j + 2 :=
    ⟨⌊X / 2⌋₊, by linarith [Nat.floor_le (show 0 ≤ X / 2 by linarith [hX.1])],
      by linarith [Nat.lt_floor_add_one (X / 2)]⟩
  have hjk : j ≤ k := by
    have h : (j : ℝ) < k + 1 := by linarith [hX.2]
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h)
  rcases le_or_gt X (2 * j + 1) with hw | hw
  · rw [coeffPath_eq_word i T hjk ⟨hjl, hw⟩] at hnear
    exact (MonicRoots.exists_equiv_of_disc (U := U) (d := fun _ => η)
      (fun a b hab => by linarith [hsep j hjk X ⟨hjl, hw⟩ a b hab])
      (exists_norm_sub_le_of_near hU (by simp) (norm_wordConf_le _ _ _) hη.le hnear)).1
  · have hjk' : j < k := lt_of_le_of_ne hjk fun he => by
      subst he
      linarith [hX.2]
    set J : Fin k := ⟨j, hjk'⟩
    set t₀ : ℝ := 2 * (j : ℕ) + 3 / 2
    rcases le_or_gt (|X - t₀|) (1 / 8) with ht | ht
    · obtain ⟨him, hl⟩ := hlin J ht
      set v := sqrt (I * (ξ - t₀))
      have hv : v * v = I * (ξ - t₀) := Complex.sqrt_mul_self _
      have hn : ‖v‖ ^ 2 = ‖ξ - t₀‖ := by
        rw [sq, ← norm_mul, hv, norm_mul, Complex.norm_I, one_mul]
      have hhalf : ‖v‖ ≤ 1 / 2 := by
        have h1 := norm_sub_le_norm_sub_add_norm_sub ξ (X : ℂ) (t₀ : ℂ)
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
        nlinarith [norm_nonneg v]
      have hv0 : v ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hv
        have h2 := congrArg Complex.re hv
        simp at h2
        exact him h2
      refine (MonicRoots.exists_equiv_of_disc (U := U)
        (fun a b hab => discRadius_add_lt (i J) hhalf hη1 ?_ ?_ hab)
        (exists_norm_sub_le_pair hU (i J) hhalf hv0 hη hη1 hε fun a => ?_)).1
      · exact mul_le_of_le_one_right hη.le (by linarith)
      · exact mul_lt_of_lt_one_left (norm_pos_iff.2 hv0) (by linarith)
      · have hb := MonicRoots.norm_eval_sub_eval_le c (coeffs (pairConf (i J) v))
          (show (1 : ℝ) ≤ (N : ℝ) + 1 by simp) (norm_pairConf_le (i J) hhalf a)
        rw [(isRoots_coeffs _).eval_apply a, sub_zero] at hb
        refine hb.trans ?_
        rw [hn]
        simp only [coeffs_pairConf_eq_affine (i J) hv]
        exact hl
    · rw [coeffPath_eq_event i T J ⟨by simp only [J]; linarith, by simp only [J]; linarith⟩]
        at hnear
      have hoff : ‖offset (X - t₀)‖ ≤ 1 / 2 := by
        nlinarith [norm_offset_sq_le (X - t₀), norm_nonneg (offset (X - t₀))]
      have hvp : η < ‖offset (X - t₀)‖ := by
        linarith [offset_im_ge ht.le, Complex.abs_im_le_norm (offset (X - t₀)),
          le_abs_self (offset (X - t₀)).im]
      refine (MonicRoots.exists_equiv_of_disc (U := U)
        (fun a b hab => discRadius_add_lt (i J) hoff hη1 le_rfl hvp hab) fun a => ?_).1
      obtain ⟨b, hb⟩ := exists_norm_sub_le_of_near hU (by simp) (norm_pairConf_le (i J) hoff)
        hη.le hnear a
      exact ⟨b, hb.trans (by unfold discRadius; split_ifs <;> rfl)⟩

/-- The strands of the gap words stay uniformly apart. -/
theorem exists_separation (T : ℕ → List (Fin (N + 1 - 1) × Bool)) (k : ℕ) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ j ≤ k, ∀ t ∈ Icc (2 * j : ℝ) (2 * j + 1), ∀ a b, a ≠ b →
      δ ≤ ‖wordConf (T j) (2 * j) t a - wordConf (T j) (2 * j) t b‖ := by
  have hpair : ∀ p : {p : Fin (k + 1) × Fin (N + 1) × Fin (N + 1) // p.2.1 ≠ p.2.2},
      ∃ δ > 0, ∀ t ∈ Icc (2 * (p.1.1 : ℕ) : ℝ) (2 * (p.1.1 : ℕ) + 1),
        δ ≤ ‖wordConf (T p.1.1) (2 * (p.1.1 : ℕ)) t p.1.2.1 -
          wordConf (T p.1.1) (2 * (p.1.1 : ℕ)) t p.1.2.2‖ := by
    rintro ⟨⟨j, a, b⟩, hab⟩
    have hc : ∀ a, Continuous fun t : ℝ => wordConf (T j) (2 * (j : ℕ)) t a := fun a =>
      continuous_const.mul (Complex.continuous_conj.comp ((contDiff_strand _ a).continuous.comp
        ((continuous_id.sub continuous_const).mul continuous_const)))
    obtain ⟨t₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith :
      (2 * (j : ℕ) : ℝ) ≤ 2 * (j : ℕ) + 1)) ((hc a).sub (hc b)).norm.continuousOn
    refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun he => hab ?_), fun t ht => hmin ht⟩
    refine strand_injective (T j) ((t₀ - 2 * (j : ℕ)) * ((T j).length + 1))
      ((starRingEnd ℂ).injective ?_)
    exact mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) he
  choose δ hδ hsep using hpair
  obtain ⟨δ₀, hδ₀, hle⟩ := exists_pos_le_of_finite δ hδ
  exact ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, fun j hj t ht a b hab =>
    ((min_le_left _ _).trans (hle ⟨(⟨j, Nat.lt_succ_iff.2 hj⟩, a, b), hab⟩)).trans
      (hsep ⟨(⟨j, Nat.lt_succ_iff.2 hj⟩, a, b), hab⟩ t ht)⟩

/-- The monodromy of a continuous loop of simple roots. -/
theorem exists_monodromy {n : ℕ} {c : ℝ → Fin n → ℂ} (hc : ∀ θ, c (θ + 2 * Real.pi) = c θ)
    {U : Fin n → ℝ → ℂ} (hU : ∀ b, Continuous (U b))
    (hinj : ∀ θ, Function.Injective fun b => U b θ)
    (hroots : ∀ θ, MonicRoots.IsRoots (c θ) fun b => U b θ) :
    ∃ π : Equiv.Perm (Fin n), ∀ b θ, U b (θ + 2 * Real.pi) = U (π b) θ := by
  have hex : ∀ b θ, ∃ b', U b (θ + 2 * Real.pi) = U b' θ := fun b θ =>
    (hroots θ).eval_eq_zero_iff.1 (by rw [← hc θ]; exact (hroots _).eval_apply b)
  choose g hg using hex
  have hconst : ∀ b θ, g b θ = g b 0 := fun b θ => by
    refine isPreconnected_univ.constant (f := g b) (fun θ₀ _ => ?_) (mem_univ θ) (mem_univ 0)
    refine (continuousWithinAt_const (b := g b θ₀)).congr_of_eventuallyEq ?_ rfl
    have hne : ∀ b', b' ≠ g b θ₀ → ∀ᶠ θ in 𝓝 θ₀, U b (θ + 2 * Real.pi) ≠ U b' θ := fun b' hb' => by
      have h0 : U b (θ₀ + 2 * Real.pi) - U b' θ₀ ≠ 0 := by
        rw [hg b θ₀, sub_ne_zero]
        exact fun he => hb' (hinj θ₀ he).symm
      have hcont : ContinuousAt (fun θ => U b (θ + 2 * Real.pi) - U b' θ) θ₀ :=
        (((hU b).comp (continuous_id.add continuous_const)).sub (hU b')).continuousAt
      exact (hcont.eventually_ne h0).mono fun θ hθ => sub_ne_zero.1 hθ
    have hall : ∀ᶠ θ in 𝓝 θ₀, ∀ b', b' ≠ g b θ₀ → U b (θ + 2 * Real.pi) ≠ U b' θ :=
      Filter.eventually_all.2 fun b' => by
        by_cases hb' : b' = g b θ₀
        · exact Filter.Eventually.of_forall fun _ h => absurd hb' h
        · exact (hne b' hb').mono fun _ h _ => h
    filter_upwards [hall.filter_mono nhdsWithin_le_nhds] with θ hθ
    by_contra hcon
    exact hθ _ hcon (hg b θ)
  have hinj' : Function.Injective fun b => g b 0 := fun a b hab => hinj (0 + 2 * Real.pi)
    ((hg a 0).trans ((congrArg (fun b' => U b' 0) hab).trans (hg b 0).symm))
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj'), fun b θ => by
    rw [hg b θ, hconst b θ]; rfl⟩

/-- **A loop of roots over the circle along the crossing path.** Its holonomy is the inverse of
the upper side times the lower side. -/
theorem exists_rootLoop (i : Fin k → Fin N) (T : ℕ → List (Fin (N + 1 - 1) × Bool))
    (G : ℕ → BraidGroup (N + 1)) (hG : ∀ j : Fin k, G j = BraidGroup.σ (n := N + 1) (i j)) :
    ∃ (A : Fin (N + 1) → Polynomial ℂ) (π : Equiv.Perm (Fin (N + 1)))
      (U : Fin (N + 1) → ℝ → ℂ), (∀ b, ContDiff ℝ ∞ (U b)) ∧
      (∀ θ, Function.Injective fun b => U b θ) ∧
      (∀ θ : ℝ, MonicRoots.IsRoots (fun l => (A l).eval (Complex.exp (θ * I))) fun b => U b θ) ∧
      (∀ b θ, U b (θ + 2 * Real.pi) = U (π b) θ) ∧
      ∀ R₀ : ℝ, Holonomy (fun b θ => R₀ + (U b θ).im) (fun b θ => (U b θ).re) 0 (2 * Real.pi)
        ((((List.range k).map fun j => BraidGroup.mk (N + 1) (FreeGroup.mk (T j))).prod *
            BraidGroup.mk (N + 1) (FreeGroup.mk (T k)))⁻¹ *
          (((List.range k).map fun j => BraidGroup.mk (N + 1) (FreeGroup.mk (T j)) * G j).prod *
            BraidGroup.mk (N + 1) (FreeGroup.mk (T k)))) := by
  obtain ⟨δ₀, hδ₀, hδ1, hsep⟩ := exists_separation T k
  set η := min (δ₀ / 8) (1 / 16) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ 1 / 16 := min_le_right _ _
  have hηδ : 8 * η ≤ δ₀ := by linarith [min_le_left (δ₀ / 8) (1 / 16)]
  set ε := η ^ (N + 1 + 2) * (3 / 4) ^ (N + 1) / 2 with hεdef
  have hε0 : 0 < ε := by positivity
  have hεlt : ε < η ^ (N + 1 + 2) * (3 / 4) ^ (N + 1) := half_lt_self (by positivity)
  have hεη : ε < η ^ (N + 1) := hεlt.trans_le <| by
    calc η ^ (N + 1 + 2) * (3 / 4) ^ (N + 1) ≤ η ^ (N + 1) * 1 :=
          mul_le_mul (pow_le_pow_of_le_one hη.le (by linarith) (Nat.le_add_right _ _))
            (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (by positivity)
      _ = η ^ (N + 1) := mul_one _
  set R : ℝ := ((N : ℝ) + 1) ^ (N + 1) with hR
  set ε' := ε / (((N : ℝ) + 1) * R) with hε'
  have hε'0 : 0 < ε' := by positivity
  -- the polynomials in the time
  have hq : ∀ l, ∃ q : Polynomial ℂ, ∃ δ > 0,
      (∀ x ∈ Icc (0 : ℝ) (2 * k + 1), ∀ ξ : ℂ, ‖ξ - x‖ ≤ δ →
        ‖q.eval ξ - coeffPath i T x l‖ ≤ ε') ∧
      ∀ j : Fin k, ∀ x ∈ Icc (2 * (j : ℕ) + 3 / 2 - 1 / 8 : ℝ) (2 * (j : ℕ) + 3 / 2 + 1 / 8),
        ∀ ξ : ℂ, ‖ξ - x‖ ≤ δ → ‖q.eval ξ - (coeffs (pairConf (i j) 0) l +
          (ξ - ((2 * (j : ℕ) + 3 / 2 : ℝ) : ℂ)) * slope (i j) l)‖ ≤
            ε' * ‖ξ - ((2 * (j : ℕ) + 3 / 2 : ℝ) : ℂ)‖ := fun l => by
    have h0 : ∀ j : Fin k, coeffPath i T (2 * (j : ℕ) + 3 / 2) l = coeffs (pairConf (i j) 0) l :=
      fun j => by simpa using coeffPath_eq_affine i T j (t := 2 * (j : ℕ) + 3 / 2) (by simp) l
    obtain ⟨q, δ, hδ, h1, h2⟩ := Complex.exists_polynomial_near_linearised
      (a := (0 : ℝ)) (b := 2 * k + 1) (w := 1 / 8) (by norm_num)
      (f := fun t => coeffPath i T t l) (continuous_coeffPath i T l).continuousOn
      (t := fun j : Fin k => (2 * (j : ℕ) + 3 / 2 : ℝ)) (fun j => slope (i j) l)
      (fun j => Icc_subset_Icc (by linarith [(Nat.cast_nonneg (α := ℝ) (j : ℕ))])
        (by
          have : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
          linarith))
      (fun a b hab hmem => by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
        · have : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast h
          linarith [hmem.1]
        · have : ((b : ℕ) : ℝ) + 1 ≤ (a : ℕ) := by exact_mod_cast h
          linarith [hmem.2])
      (fun j x hx => by
        rw [h0 j]
        exact coeffPath_eq_affine i T j (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) l)
      hε'0
    exact ⟨q, δ, hδ, h1, fun j x hx ξ hξ => by simpa only [h0] using h2 j x hx ξ hξ⟩
  choose q δ hδ hqnear hqlin using hq
  obtain ⟨δ', hδ', hδle⟩ := exists_pos_le_of_finite δ hδ
  set δc := min δ' (1 / 64) with hδc
  obtain ⟨P, X, hXc, hXm, hX0, hXπ, hP⟩ := Complex.exists_polynomial_thin_curve
    (a := (0 : ℝ)) (b := 2 * k + 1) (c := 1) (d := 2 * k) (by positivity) one_pos (by linarith)
    (lt_min hδ' (by norm_num : (0 : ℝ) < 1 / 64))
  set A : Fin (N + 1) → Polynomial ℂ := fun l => (q l).comp P with hA
  set cθ : ℝ → Fin (N + 1) → ℂ := fun θ l => (A l).eval (Complex.exp (θ * I)) with hcθ
  have hcθq : ∀ θ l, cθ θ l = (q l).eval (P.eval (Complex.exp (θ * I))) := fun θ l => by
    simp [hcθ, hA]
  have hXI : ∀ s ∈ Icc 0 Real.pi, X s ∈ Icc (0 : ℝ) (2 * k + 1) := fun s hs =>
    ⟨by rw [← hX0]; exact hXm hs.1, by rw [← hXπ]; exact hXm hs.2⟩
  -- the estimates on a side
  have hside : ∀ σ : ℝ → ℝ, (∀ s ∈ Icc 0 Real.pi,
      ‖P.eval (Complex.exp (σ s * I)) - X s‖ ≤ δc) → ∀ s ∈ Icc 0 Real.pi,
      ((∑ l, ‖cθ (σ s) l - coeffPath i T (X s) l‖) * R < η ^ (N + 1)) ∧
      ∀ j : Fin k, |X s - (2 * (j : ℕ) + 3 / 2)| ≤ 1 / 8 →
        (∑ l, ‖cθ (σ s) l - (coeffs (pairConf (i j) 0) l +
          (P.eval (Complex.exp (σ s * I)) - ((2 * (j : ℕ) + 3 / 2 : ℝ) : ℂ)) * slope (i j) l)‖) *
            R ≤ ε * ‖P.eval (Complex.exp (σ s * I)) - ((2 * (j : ℕ) + 3 / 2 : ℝ) : ℂ)‖ := by
    intro σ hσ s hs
    have hd : ∀ l, ‖P.eval (Complex.exp (σ s * I)) - X s‖ ≤ δ l := fun l =>
      (hσ s hs).trans ((min_le_left _ _).trans (hδle l))
    have hRpos : 0 < R := by positivity
    have heps : ((N : ℝ) + 1) * ε' * R = ε := by
      rw [hε']
      field_simp
    constructor
    · refine lt_of_le_of_lt ?_ hεη
      rw [← heps]
      refine mul_le_mul_of_nonneg_right ?_ hRpos.le
      refine (Finset.sum_le_card_nsmul _ _ ε' fun l _ => ?_).trans (by simp [nsmul_eq_mul])
      rw [hcθq]
      exact hqnear l (X s) (hXI s hs) _ (hd l)
    · intro j hj
      rw [← heps, mul_right_comm _ R]
      refine mul_le_mul_of_nonneg_right ?_ hRpos.le
      refine (Finset.sum_le_card_nsmul _ _ (ε' * ‖P.eval (Complex.exp (σ s * I)) -
        ((2 * (j : ℕ) + 3 / 2 : ℝ) : ℂ)‖) fun l _ => ?_).trans
        (by simp [nsmul_eq_mul, mul_assoc])
      rw [hcθq]
      obtain ⟨a1, a2⟩ := abs_le.1 hj
      exact hqlin l j (X s) ⟨by linarith, by linarith⟩ _ (hd l)
  have him : ∀ s ∈ Icc 0 Real.pi, ∀ j : Fin k, |X s - (2 * (j : ℕ) + 3 / 2)| ≤ 1 / 8 →
      0 < (P.eval (Complex.exp ((Real.pi - s : ℝ) * I))).im ∧
        (P.eval (Complex.exp ((Real.pi + s : ℝ) * I))).im < 0 := fun s hs j hj => by
    obtain ⟨a1, a2⟩ := abs_le.1 hj
    have : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
    exact (hP s hs).2.2 ⟨by linarith [(Nat.cast_nonneg (α := ℝ) (j : ℕ))], by linarith⟩
  have hupper := hside (fun s => Real.pi - s) fun s hs => (hP s hs).1
  have hlower := hside (fun s => Real.pi + s) fun s hs => (hP s hs).2.1
  -- the roots are simple over the circle
  have hper : ∀ θ, cθ (θ + 2 * Real.pi) = cθ θ := fun θ => by
    funext l
    simp only [hcθ]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hsimple : ∀ θ u, MonicRoots.eval (cθ θ) u = 0 → MonicRoots.evalDeriv (cθ θ) u ≠ 0 := by
    intro θ u hu
    obtain ⟨m, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
    have hcm : cθ (θ₀ + m * (2 * Real.pi)) = cθ θ₀ := by
      simpa using (Function.Periodic.int_mul hper m) θ₀
    rw [hcm] at hu ⊢
    obtain ⟨V, hV⟩ := MonicRoots.exists_isRoots (cθ θ₀)
    obtain ⟨b, rfl⟩ := hV.eval_eq_zero_iff.1 hu
    refine hV.evalDeriv_ne_zero ?_ b
    rcases le_or_gt θ₀ Real.pi with hle | hgt
    · have hs : Real.pi - θ₀ ∈ Icc 0 Real.pi := ⟨by linarith, by linarith [hθ₀.1]⟩
      obtain ⟨h1, h2⟩ := hupper _ hs
      rw [sub_sub_cancel] at h1 h2
      refine injective_of_near i T hV (hXI _ hs) hη hη1 hηδ hεlt hsep
        (((hP _ hs).1).trans (min_le_right _ _) |> fun h => by rwa [sub_sub_cancel] at h) h1
        fun j hj => ⟨?_, h2 j hj⟩
      have := (him _ hs j hj).1
      rw [sub_sub_cancel] at this
      exact this.ne'
    · have hs : θ₀ - Real.pi ∈ Icc 0 Real.pi := ⟨by linarith, by linarith [hθ₀.2]⟩
      obtain ⟨h1, h2⟩ := hlower _ hs
      rw [add_sub_cancel] at h1 h2
      refine injective_of_near i T hV (hXI _ hs) hη hη1 hηδ hεlt hsep
        (((hP _ hs).2.1).trans (min_le_right _ _) |> fun h => by rwa [add_sub_cancel] at h) h1
        fun j hj => ⟨?_, h2 j hj⟩
      have := (him _ hs j hj).2
      rw [add_sub_cancel] at this
      exact this.ne
  have hsmooth : ∀ l, ContDiff ℝ ∞ fun θ => cθ θ l := fun l => by
    have h1 : ContDiff ℂ ∞ fun z : ℂ => (A l).eval z := (A l).differentiable.contDiff
    have h2 : ContDiff ℝ ∞ fun θ : ℝ => Complex.exp (θ * I) :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    exact (h1.restrict_scalars ℝ).comp h2
  obtain ⟨U, hU, hinj, hroots⟩ := MonicRoots.exists_contDiff_isRoots hsmooth hsimple
  obtain ⟨π, hπ⟩ := exists_monodromy hper (fun b => (hU b).continuous) hinj hroots
  refine ⟨A, π, U, hU, hinj, hroots, hπ, fun R₀ => ?_⟩
  have hξc : ∀ σ : ℝ → ℝ, Continuous σ →
      Continuous fun s => P.eval (Complex.exp (σ s * I)) := fun σ hσ =>
    P.continuous.comp (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp hσ).mul continuous_const))
  -- the holonomy of a side
  have hhol : ∀ (σ : ℝ → ℝ) (F : ℕ → BraidGroup (N + 1)), Continuous σ →
      (∀ s ∈ Icc 0 Real.pi, ‖P.eval (Complex.exp (σ s * I)) - X s‖ ≤ δc) →
      (IsSweep i T (fun b s => U b (σ s)) (fun s => cθ (σ s)) X
          (fun s => P.eval (Complex.exp (σ s * I))) η ε →
        ∀ (j : Fin k) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ Real.pi →
          X a = 2 * (j : ℕ) + 1 → X b = 2 * (j : ℕ) + 2 →
          Holonomy (fun c s => R₀ + (U c (σ s)).im) (fun c s => (U c (σ s)).re) a b (F j)) →
      Holonomy (fun c s => R₀ + (U c (σ s)).im) (fun c s => (U c (σ s)).re) 0 Real.pi
        (((List.range k).map fun j => BraidGroup.mk (N + 1) (FreeGroup.mk (T j)) * F j).prod *
          BraidGroup.mk (N + 1) (FreeGroup.mk (T k))) := by
    intro σ F hσ hσP hF
    have hS : IsSweep i T (fun b s => U b (σ s)) (fun s => cθ (σ s)) X
        (fun s => P.eval (Complex.exp (σ s * I))) η ε :=
      ⟨fun b => (hU b).continuous.comp hσ, hXc, hXm, hξc σ hσ, hη, hη1, hεlt,
        fun s _ => hroots (σ s), fun s hs => (hσP s hs).trans (min_le_right _ _),
        fun s hs => (hside σ hσP s hs).1, fun j s hs => (hside σ hσP s hs).2 j⟩
    refine exists_holonomy_chain hXc Real.pi_pos.le hX0 hXπ _ F ?_ ?_ ?_
    · have hp : PatternOn (fun c s => R₀ + (U c (σ s)).im) (fun c s => (U c (σ s)).re) 0 0 :=
        fun θ hθ θ' hθ' a b hab => by
          rw [le_antisymm hθ.2 hθ.1, le_antisymm hθ'.2 hθ'.1]
          by_contra hcon
          rw [not_or, not_lt, not_lt] at hcon
          refine hab (hinj (σ 0) (Complex.ext ?_ ?_))
          · exact sub_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm hcon.2 (mul_self_nonneg _)))
          · exact add_left_cancel
              (sub_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm hcon.1 (mul_self_nonneg _))))
      have h1 := Holonomy.piece le_rfl hp
      rwa [transportAt, transport_self] at h1
    · exact fun j hj a b ha hab hb hXa hXb =>
        hS.holonomy_word R₀ hj hδ₀ hδ1 hηδ (hsep j hj) ha hab hb hXa hXb
    · exact fun j hj a b ha hab hb hXa hXb => hF hS ⟨j, hj⟩ a b ha hab hb hXa hXb
  have hup := hhol (fun s => Real.pi - s) (fun _ => 1) (continuous_const.sub continuous_id)
    (fun s hs => (hP s hs).1) fun hS j a b ha hab hb hXa hXb =>
      hS.holonomy_event_upper R₀ j ha hab hb hXa hXb fun s hs hj => (him s hs j hj).1
  have hlow := hhol (fun s => Real.pi + s) G (continuous_const.add continuous_id)
    (fun s hs => (hP s hs).2.1) fun hS j a b ha hab hb hXa hXb => by
      rw [hG j]
      exact hS.holonomy_event_lower R₀ j ha hab hb hXa hXb fun s hs hj => (him s hs j hj).2
  simp only [mul_one] at hup
  have h1 := hup.comp_antitone (φ := fun θ => Real.pi - θ) (α' := 0) (β' := Real.pi)
    (continuous_const.sub continuous_id).continuousOn
    (fun a _ b _ hab => by linarith) Real.pi_pos.le (sub_zero _) (sub_self _)
  have h2 := hlow.comp_monotone (φ := fun θ => θ - Real.pi)
    (continuous_id.sub continuous_const) (fun a b hab => by linarith)
    (α' := Real.pi) (β' := 2 * Real.pi) (by linarith [Real.pi_pos]) (sub_self _) (by ring)
  simp only [sub_sub_cancel] at h1
  simp only [add_sub_cancel] at h2
  exact h1.trans h2

end Braid.CrossingPath
