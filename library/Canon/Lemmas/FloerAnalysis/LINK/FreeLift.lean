/-
The tuples of two points in the disc over a tuple of one, with a given small product.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeKernel
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Lifts of the projection with a given product

For numbers `Z` and `P` with `P` small against `ρ ^ 2` there is one pair `{a, b}` in the unit disc
with twisted sum `Z` and product `P`: the roots of `X ^ 2 - Z X + P` where `Z` is small, and
otherwise the fixed point `a` of `a ↦ Z - β(‖a‖) P / a` with `b = P / a`.  So over a tuple with one
point in the disc there is one tuple of the first region with a given small product, and near one
of them the lift is smooth.

## Main results

* `FloerAnalysis.Link.exists_pair_of_pairSum_prod`, `FloerAnalysis.Link.eq_of_pairSum_prod`: one
  pair of numbers with a given sum and product.
* `FloerAnalysis.Link.exists_pair_lift`, `FloerAnalysis.Link.eq_of_pair_lift`: one lift.
* `FloerAnalysis.Link.exists_eventually_pair_lift`: it is smooth.
* `FloerAnalysis.Link.mem_pairRegion_of_inner`: lifts of the second region.
-/

open Set Metric Filter Topology SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open GLUA (mapDeriv valueDeriv)

/-! ### Two numbers -/

section Numbers

variable {β : ℝ → ℝ} {ρ L : ℝ}

/-- A small product has a small factor. -/
theorem norm_lt_of_prod_small (hρ : 0 < ρ) {a b P : ℂ} (hab : a * b = P)
    (hle : ‖b‖ ≤ ‖a‖) (hP : ‖P‖ < (ρ / 4) ^ 2) : ‖b‖ < ρ / 4 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_le_of_lt ?_ hP)
  rw [← hab, norm_mul, sq]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg b)

/-- The cut-off times `P / a` varies less than a quarter as fast as `a` away from zero. -/
theorem norm_twist_sub_le (hρ : 0 < ρ) (hβ : Differentiable ℝ β)
    (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1) (hd : ∀ r, |deriv β r| ≤ L) {P : ℂ}
    (hP : 16 * (L * ρ + 1) * ‖P‖ < ρ ^ 2) {a a' : ℂ} (ha : ρ / 2 ≤ ‖a‖) (ha' : ρ / 2 ≤ ‖a'‖) :
    ‖(β ‖a‖ : ℂ) * (P / a) - β ‖a'‖ * (P / a')‖ ≤ 1 / 4 * ‖a - a'‖ := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hd 0)
  have hna : 0 < ‖a‖ := by linarith
  have hna' : 0 < ‖a'‖ := by linarith
  have ha0 : a ≠ 0 := norm_pos_iff.1 hna
  have ha0' : a' ≠ 0 := norm_pos_iff.1 hna'
  have hlip : |β ‖a‖ - β ‖a'‖| ≤ L * ‖a - a'‖ := by
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := β) (C := L)
      (fun r _ => hβ r) (fun r _ => by simpa using hd r) (mem_univ ‖a'‖) (mem_univ ‖a‖)
    simp only [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a a') hL)
  have he : (β ‖a‖ : ℂ) * (P / a) - β ‖a'‖ * (P / a') =
      ((β ‖a‖ - β ‖a'‖ : ℝ) : ℂ) * (P / a) + (β ‖a'‖ : ℂ) * (P * (a' - a) / (a * a')) := by
    push_cast
    field_simp
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_sub_rev a' a, abs_of_nonneg (hI _).1]
  have h1 : ‖P‖ / ‖a‖ ≤ ‖P‖ / (ρ / 2) := by gcongr
  have h2 : ‖P‖ * ‖a - a'‖ / (‖a‖ * ‖a'‖) ≤ ‖P‖ * ‖a - a'‖ / (ρ / 2 * (ρ / 2)) := by gcongr
  calc |β ‖a‖ - β ‖a'‖| * (‖P‖ / ‖a‖) + β ‖a'‖ * (‖P‖ * ‖a - a'‖ / (‖a‖ * ‖a'‖))
      ≤ L * ‖a - a'‖ * (‖P‖ / (ρ / 2)) + 1 * (‖P‖ * ‖a - a'‖ / (ρ / 2 * (ρ / 2))) :=
        add_le_add (mul_le_mul hlip h1 (by positivity) (by positivity))
          (mul_le_mul (hI _).2 h2 (by positivity) zero_le_one)
    _ = ‖a - a'‖ * ((2 * (L * ρ) + 4) * ‖P‖ / ρ ^ 2) := by field_simp; ring
    _ ≤ ‖a - a'‖ * (1 / 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg P, mul_nonneg (mul_nonneg hL hρ.le) (norm_nonneg P)]
    _ = 1 / 4 * ‖a - a'‖ := mul_comm _ _

/-- The size of a product that is small against `ρ ^ 2`. -/
theorem norm_lt_sq_of_small (hρ : 0 < ρ) (hd : ∀ r, |deriv β r| ≤ L) {P : ℂ}
    (hP : 16 * (L * ρ + 1) * ‖P‖ < ρ ^ 2) : ‖P‖ < (ρ / 4) ^ 2 := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hd 0)
  nlinarith [mul_nonneg (mul_nonneg hL hρ.le) (norm_nonneg P)]

/-- **A pair with a given sum and product.**  The two numbers are in the unit disc, distinct or
both inside `‖ζ‖ < ρ`. -/
theorem exists_pair_of_pairSum_prod (hρ : 0 < ρ) (hρ' : 4 * ρ ≤ 1) (hβ : Differentiable ℝ β)
    (h1 : ∀ r ≤ ρ, β r = 1) (h0 : ∀ r, 2 * ρ ≤ r → β r = 0)
    (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1) (hd : ∀ r, |deriv β r| ≤ L) {Z P : ℂ} (hZ : ‖Z‖ < 1)
    (hP : 16 * (L * ρ + 1) * ‖P‖ < ρ ^ 2) :
    ∃ a b : ℂ, ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ (a ≠ b ∨ ‖a‖ < ρ ∧ ‖b‖ < ρ) ∧
      pairSum β {a, b} = Z ∧ a * b = P := by
  have hP' := norm_lt_sq_of_small hρ hd hP
  rcases lt_or_ge ‖Z‖ (3 * ρ / 4) with hlt | hge
  · -- the roots
    set σ := (Z ^ 2 - 4 * P) ^ (2⁻¹ : ℂ) with hσ
    have hsq : σ ^ 2 = Z ^ 2 - 4 * P := Complex.cpow_ofNat_inv_pow _ 2
    obtain ⟨a, b, hs, hp⟩ : ∃ a b : ℂ, a + b = Z ∧ a * b = P :=
      ⟨(Z + σ) / 2, (Z - σ) / 2, by ring, by linear_combination -(hsq) / 4⟩
    have key : ∀ {a b : ℂ}, a + b = Z → a * b = P → ‖a‖ < ρ := by
      intro a b hs hp
      by_contra hle
      push Not at hle
      have hsq' : a * a = Z * a - P := by linear_combination -a * hs.symm - hp
      have h := norm_sub_le (Z * a) P
      rw [← hsq', norm_mul, norm_mul] at h
      nlinarith [mul_le_mul hle hle hρ.le (norm_nonneg a), norm_nonneg a]
    have ha := key hs hp
    have hb := key ((add_comm b a).trans hs) ((mul_comm b a).trans hp)
    refine ⟨a, b, by linarith, by linarith, Or.inr ⟨ha, hb⟩, ?_, hp⟩
    rw [pairSum_pair, h1 _ ha.le, h1 _ hb.le]
    simpa using hs
  · -- the fixed point
    set T : ℂ → ℂ := fun a => Z - β ‖a‖ * (P / a)
    have hlow : ∀ a ∈ closedBall Z (ρ / 4), ρ / 2 ≤ ‖a‖ := fun a ha => by
      have := norm_le_norm_add_norm_sub' Z a
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at ha
      linarith
    have hquot : ∀ a ∈ closedBall Z (ρ / 4), ‖P / a‖ ≤ ρ / 8 := fun a ha => by
      rw [norm_div, div_le_iff₀ (by linarith [hlow a ha])]
      nlinarith [hlow a ha]
    have hmaps : MapsTo T (closedBall Z (ρ / 4)) (closedBall Z (ρ / 4)) := fun a ha => by
      rw [mem_closedBall, dist_eq_norm]
      simp only [T, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hI _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hI _).2).trans (by linarith [hquot a ha])
    have hK : ContractingWith (1 / 4) (hmaps.restrict T _ _) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      simp only [Subtype.dist_eq, dist_eq_norm, MapsTo.val_restrict_apply, T,
        sub_sub_sub_cancel_left]
      refine (norm_twist_sub_le hρ hβ hI hd hP (hlow _ b.2) (hlow _ a.2)).trans ?_
      rw [norm_sub_rev]
      simp
    obtain ⟨a, ha, hfix, -⟩ := hK.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
      (mem_closedBall_self (by positivity) : Z ∈ _) (edist_ne_top _ _)
    have hl := hlow a ha
    have ha0 : a ≠ 0 := norm_pos_iff.1 (by linarith)
    have hb := hquot a ha
    have hfix' : Z - β ‖a‖ * (P / a) = a := hfix
    refine ⟨a, P / a, ?_, by linarith, Or.inl fun h => ?_, ?_, mul_div_cancel₀ _ ha0⟩
    · rcases le_or_gt (2 * ρ) ‖a‖ with h | h
      · rw [h0 _ h, Complex.ofReal_zero, zero_mul, sub_zero] at hfix'
        rwa [← hfix']
      · linarith
    · rw [← h] at hb
      linarith
    · rw [pairSum_pair, h1 _ (by linarith : ‖P / a‖ ≤ ρ)]
      push_cast
      linear_combination hfix'.symm

/-- **The pair is the only one.** -/
theorem eq_of_pairSum_prod (hρ : 0 < ρ) (hβ : Differentiable ℝ β) (h1 : ∀ r ≤ ρ, β r = 1)
    (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1) (hd : ∀ r, |deriv β r| ≤ L) {a b a' b' : ℂ}
    (hs : pairSum β {a, b} = pairSum β {a', b'}) (hp : a * b = a' * b')
    (hP : 16 * (L * ρ + 1) * ‖a * b‖ < ρ ^ 2) : ({a, b} : Multiset ℂ) = {a', b'} := by
  wlog hle : ‖b‖ ≤ ‖a‖ generalizing a b
  · rw [Multiset.pair_comm]
    exact this (Multiset.pair_comm a b ▸ hs) ((mul_comm b a).trans hp) (by rwa [mul_comm b a])
      (le_of_not_ge hle)
  wlog hle' : ‖b'‖ ≤ ‖a'‖ generalizing a' b'
  · rw [Multiset.pair_comm a' b']
    exact this (Multiset.pair_comm a' b' ▸ hs) (hp.trans (mul_comm a' b')) (le_of_not_ge hle')
  have hP' := norm_lt_sq_of_small hρ hd hP
  have hb := norm_lt_of_prod_small hρ rfl hle hP'
  have hb' := norm_lt_of_prod_small hρ rfl hle' (hp ▸ hP')
  rw [pairSum_pair, pairSum_pair, h1 _ (by linarith : ‖b‖ ≤ ρ),
    h1 _ (by linarith : ‖b'‖ ≤ ρ)] at hs
  push_cast at hs
  by_cases hsm : ‖a‖ ≤ ρ ∧ ‖a'‖ ≤ ρ
  · rw [h1 _ hsm.1, h1 _ hsm.2] at hs
    push_cast at hs
    have hz : (a - a') * (a - b') = 0 := by linear_combination a * hs - hp
    rcases mul_eq_zero.1 hz with h | h
    · obtain rfl := sub_eq_zero.1 h
      rw [show b = b' by linear_combination hs]
    · obtain rfl := sub_eq_zero.1 h
      rw [show b = a' by linear_combination hs, Multiset.pair_comm]
  · -- both large
    have hsum : ∀ {x y : ℂ}, ‖(β ‖x‖ : ℂ) * y‖ ≤ ‖y‖ := fun {x y} => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hI _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hI _).2
    have hup : ‖a‖ ≤ ‖a'‖ + (‖b'‖ + ‖b‖) ∧ ‖a'‖ ≤ ‖a‖ + (‖b'‖ + ‖b‖) := by
      constructor
      · rw [show a = a' + ((β ‖a'‖ : ℂ) * b' - β ‖a‖ * b) by linear_combination hs]
        exact (norm_add_le _ _).trans (by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add hsum hsum))
      · rw [show a' = a + ((β ‖a‖ : ℂ) * b - β ‖a'‖ * b') by linear_combination -hs]
        refine (norm_add_le _ _).trans ?_
        rw [add_comm ‖b'‖]
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add hsum hsum)
    rw [not_and_or, not_le, not_le] at hsm
    obtain ⟨hla, hla'⟩ : ρ / 2 ≤ ‖a‖ ∧ ρ / 2 ≤ ‖a'‖ := by
      rcases hsm with h | h <;> constructor <;> linarith [hup.1, hup.2]
    have hna : a ≠ 0 := norm_pos_iff.1 (by linarith)
    have hna' : a' ≠ 0 := norm_pos_iff.1 (by linarith)
    have h := norm_twist_sub_le hρ hβ hI hd hP hla hla'
    rw [mul_div_cancel_left₀ _ hna, hp, mul_div_cancel_left₀ _ hna',
      show (β ‖a‖ : ℂ) * b - β ‖a'‖ * b' = a' - a by linear_combination hs,
      norm_sub_rev] at h
    obtain rfl : a = a' :=
      sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (a - a')]))
    rw [mul_left_cancel₀ hna hp]

end Numbers

/-! ### Tuples -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c : BoundaryCoordinates X 1} {d : ℕ} {β : ℝ → ℝ} {ρ L : ℝ}

omit [RiemannSurface X] in
/-- A tuple of the first region projects to one with one point in the unit disc. -/
theorem exists_cons_of_mem_pairRegion (hρ : 4 * ρ ≤ 1) (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) {y : SymmetricProductSpace X (d + 1)}
    (hy : y ∈ pairRegion c β ρ) :
    ∃ (a b : X) (r : Multiset X), points y = ({a, b} : Multiset X) + r ∧
      a ∈ coordDisc c 1 ∧ b ∈ coordDisc c 1 ∧ (∀ x ∈ r, x ∈ (closure (coordDisc c 2))ᶜ) ∧
      pairSum β {c.coord 0 a, c.coord 0 b} ∈ (c.coord 0).target ∧
      (c.coord 0).symm (pairSum β {c.coord 0 a, c.coord 0 b}) ∈ coordDisc c 1 ∧
      points (freeProjection c β ρ y) =
        (c.coord 0).symm (pairSum β {c.coord 0 a, c.coord 0 b}) ::ₘ r ∧
      discValues c 1 y = {c.coord 0 a, c.coord 0 b} := by
  obtain ⟨x, r, hyr, hr, hx, -, hZ⟩ := hy
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 (card_points x)
  have ha := hx a (by rw [hab]; simp)
  have hb := hx b (by rw [hab]; simp)
  obtain ⟨h1, h2⟩ := points_freeProjection_of_pair (β := β) (ρ := ρ) (hab ▸ hyr) ha hb
    fun z hz h => hr z hz (subset_closure (coordDisc_mono c one_le_two h))
  rw [hab, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    ← Multiset.insert_eq_cons] at hZ
  exact ⟨a, b, r, hab ▸ hyr, ha, hb, hr, hZ, ⟨(c.coord 0).map_target hZ, by
    rw [mem_preimage, (c.coord 0).right_inv hZ]
    exact mem_ball_zero_iff.2 (norm_pairSum_lt_one hρ hI h0 (mem_ball_zero_iff.1 ha.2)
      (mem_ball_zero_iff.1 hb.2))⟩, h1, h2⟩

omit [RiemannSurface X] in
/-- **A lift with a given product.**  Over a tuple with one point in the unit disc and the others
off that of radius two there is a tuple of the first region with a given small product. -/
theorem exists_pair_lift (hc : (c.coord 0).target = ball 0 4) (hρ : 0 < ρ) (hρ' : 4 * ρ ≤ 1)
    (hβ : ContDiff ℝ ∞ β) (h1 : ∀ r ≤ ρ, β r = 1) (h0 : ∀ r, 2 * ρ ≤ r → β r = 0)
    (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1) (hd : ∀ r, |deriv β r| ≤ L)
    {z : SymmetricProductSpace X d} {w : X} {r : Multiset X} (hz : points z = w ::ₘ r)
    (hw : w ∈ coordDisc c 1) (hr : ∀ a ∈ r, a ∈ (closure (coordDisc c 2))ᶜ) {P : ℂ}
    (hP : 16 * (L * ρ + 1) * ‖P‖ < ρ ^ 2) :
    ∃ y ∈ pairRegion c β ρ, freeProjection c β ρ y = z ∧ (discValues c 1 y).prod = P := by
  obtain ⟨a, b, ha, hb, hn, hs, hp⟩ := exists_pair_of_pairSum_prod hρ hρ'
    (hβ.differentiable (by simp)) h1 h0 hI hd (mem_ball_zero_iff.1 hw.2) hP
  have ht : ∀ {e : ℂ}, ‖e‖ < 1 → e ∈ (c.coord 0).target := fun he => by
    rw [hc, mem_ball_zero_iff]
    linarith
  have hd1 : ∀ {e : ℂ}, ‖e‖ < 1 → (c.coord 0).symm e ∈ coordDisc c 1 := fun he =>
    ⟨(c.coord 0).map_target (ht he), by
      rw [mem_preimage, (c.coord 0).right_inv (ht he)]; exact mem_ball_zero_iff.2 he⟩
  have hcard := congrArg Multiset.card hz
  rw [card_points, Multiset.card_cons] at hcard
  set p := (c.coord 0).symm a
  set q := (c.coord 0).symm b
  let x : SymmetricProductSpace X 2 := ⟨{p, q}, rfl⟩
  let y : SymmetricProductSpace X (d + 1) := ⟨({p, q} : Multiset X) + r, by
    rw [Multiset.card_add, Multiset.card_pair]
    omega⟩
  have hpq : c.coord 0 p = a ∧ c.coord 0 q = b :=
    ⟨(c.coord 0).right_inv (ht ha), (c.coord 0).right_inv (ht hb)⟩
  have hy : points y = ({p, q} : Multiset X) + r := rfl
  obtain ⟨hπ, hval⟩ := points_freeProjection_of_pair (β := β) (ρ := ρ) hy (hd1 ha) (hd1 hb)
    fun e he h => hr e he (subset_closure (coordDisc_mono c one_le_two h))
  rw [hpq.1, hpq.2] at hπ hval
  have hx : points x = ({p, q} : Multiset X) := rfl
  refine ⟨y, ⟨x, r, hy, hr, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [hx, p, q, hd1 ha, hd1 hb]
  · rw [hx]
    refine hn.imp (fun hne => ?_) fun hsm e he => ?_
    · simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton,
        Multiset.nodup_singleton, and_true]
      exact fun h => hne (by rw [← hpq.1, ← hpq.2, h])
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨(hd1 ha).1, by rw [mem_preimage, hpq.1]; exact mem_ball_zero_iff.2 hsm.1⟩
      · exact ⟨(hd1 hb).1, by rw [mem_preimage, hpq.2]; exact mem_ball_zero_iff.2 hsm.2⟩
  · rw [hx, show ({p, q} : Multiset X).map (c.coord 0) = {a, b} by simp [hpq], hs]
    exact (c.coord 0).map_source hw.1
  · refine SymmetricProductSpace.ext ?_
    rw [hπ, hs, (c.coord 0).left_inv hw.1, hz]
  · rw [hval, Multiset.prod_pair, hp]

omit [RiemannSurface X] in
/-- **The lift is the only one.** -/
theorem eq_of_pair_lift (hρ : 0 < ρ) (hρ' : 4 * ρ ≤ 1) (hβ : ContDiff ℝ ∞ β)
    (h1 : ∀ r ≤ ρ, β r = 1) (h0 : ∀ r, 2 * ρ ≤ r → β r = 0)
    (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1) (hd : ∀ r, |deriv β r| ≤ L)
    {y y' : SymmetricProductSpace X (d + 1)} (hy : y ∈ pairRegion c β ρ)
    (hy' : y' ∈ pairRegion c β ρ) (hπ : freeProjection c β ρ y = freeProjection c β ρ y')
    (hp : (discValues c 1 y).prod = (discValues c 1 y').prod)
    (hP : 16 * (L * ρ + 1) * ‖(discValues c 1 y).prod‖ < ρ ^ 2) : y = y' := by
  classical
  obtain ⟨a, b, r, hyr, ha, hb, hr, hZ, hw, hπy, hv⟩ := exists_cons_of_mem_pairRegion hρ' hI h0 hy
  obtain ⟨a', b', r', hyr', ha', hb', hr', hZ', hw', hπy', hv'⟩ :=
    exists_cons_of_mem_pairRegion hρ' hI h0 hy'
  have hpts := congrArg points hπ
  rw [hπy, hπy'] at hpts
  have hout : ∀ {r : Multiset X}, (∀ x ∈ r, x ∈ (closure (coordDisc c 2))ᶜ) →
      ∀ x ∈ r, x ∉ coordDisc c 1 := fun hr x hx h =>
    hr x hx (subset_closure (coordDisc_mono c one_le_two h))
  have hf := congrArg (Multiset.filter (· ∈ coordDisc c 1)) hpts
  rw [Multiset.filter_cons_of_pos _ hw, Multiset.filter_cons_of_pos _ hw',
    Multiset.filter_eq_nil.2 (hout hr), Multiset.filter_eq_nil.2 (hout hr'), Multiset.cons_zero,
    Multiset.cons_zero, Multiset.singleton_inj] at hf
  rw [hf, Multiset.cons_inj_right] at hpts
  have hs := congrArg (c.coord 0) hf
  rw [(c.coord 0).right_inv hZ, (c.coord 0).right_inv hZ'] at hs
  rw [hv, hv', Multiset.prod_pair, Multiset.prod_pair] at hp
  rw [hv, Multiset.prod_pair] at hP
  have hpair := eq_of_pairSum_prod hρ (hβ.differentiable (by simp)) h1 hI hd hs hp hP
  refine SymmetricProductSpace.ext ?_
  rw [hyr, hyr', hpts]
  congr 1
  have hm := congrArg (Multiset.map (c.coord 0).symm) hpair
  simpa [(c.coord 0).left_inv ha.1, (c.coord 0).left_inv hb.1, (c.coord 0).left_inv ha'.1,
    (c.coord 0).left_inv hb'.1] using hm

/-- **The lift is smooth.**  Near the projection and the product of a tuple of the first region
with small product the lift is a smooth map. -/
theorem exists_eventually_pair_lift (hρ : 0 < ρ) (hρ' : 4 * ρ ≤ 1) (hβ : ContDiff ℝ ∞ β)
    (h1 : ∀ r ≤ ρ, β r = 1) (h0 : ∀ r, 2 * ρ ≤ r → β r = 0)
    (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1) (hd : ∀ r, |deriv β r| ≤ L)
    {y₀ : SymmetricProductSpace X (d + 1)} (hy : y₀ ∈ pairRegion c β ρ)
    (hP : 16 * (L * ρ + 1) * ‖(discValues c 1 y₀).prod‖ < ρ ^ 2) :
    ∃ f : SymmetricProductSpace X d × ℂ → SymmetricProductSpace X (d + 1),
      ContMDiffAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ f
          (freeProjection c β ρ y₀, (discValues c 1 y₀).prod) ∧
        f (freeProjection c β ρ y₀, (discValues c 1 y₀).prod) = y₀ ∧
        ∀ᶠ p in 𝓝 (freeProjection c β ρ y₀, (discValues c 1 y₀).prod),
          f p ∈ pairRegion c β ρ ∧ freeProjection c β ρ (f p) = p.1 ∧
            (discValues c 1 (f p)).prod = p.2 := by
  have hρ2 : 2 * ρ ≤ 1 := by linarith
  have hPo := isOpen_pairRegion (c := c) (d := d) hβ hρ h1
  set g : SymmetricProductSpace X (d + 1) → SymmetricProductSpace X d × ℂ :=
    fun y => (freeProjection c β ρ y, (discValues c 1 y).prod)
  have hsm : ∀ y ∈ pairRegion c β ρ,
      ContMDiffAt 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ g y := fun y hy =>
    ((contMDiffOn_freeProjection hρ hρ2 hβ h1 h0).contMDiffAt
      ((hPo.union isOpen_innerRegion).mem_nhds (Or.inl hy))).prodMk
      (contMDiffOn_discProd.contMDiffAt (hPo.mem_nhds hy))
  have hsmall : (L * ρ + 1) * ‖(discValues c 1 y₀).prod‖ < ρ ^ 2 := by
    have hL : 0 ≤ L := (abs_nonneg _).trans (hd 0)
    nlinarith [norm_nonneg (discValues c 1 y₀).prod,
      mul_nonneg (mul_nonneg hL hρ.le) (norm_nonneg (discValues c 1 y₀).prod)]
  -- the derivative is bijective
  set D : (Fin (d + 1) → ℂ) →L[ℝ] (Fin d → ℂ) × ℂ :=
    (mapDeriv (e := d) (freeProjection c β ρ) y₀).prod
      (valueDeriv (fun y => (discValues c 1 y).prod) y₀)
  have hD : mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) g y₀ = D :=
    mfderiv_prodMk
      (((contMDiffOn_freeProjection hρ hρ2 hβ h1 h0).contMDiffAt
        ((hPo.union isOpen_innerRegion).mem_nhds (Or.inl hy))).mdifferentiableAt (by simp))
      ((contMDiffOn_discProd.contMDiffAt (hPo.mem_nhds hy)).mdifferentiableAt (by simp))
  have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 fun v hv =>
    eq_zero_of_pair_deriv hρ hρ2 hβ h1 h0 hI hd hy (pairRegion_sum hρ' hI h0 hy).1 hsmall
      (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  have hbij : Function.Bijective D := by
    refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : (Fin (d + 1) → ℂ) →ₗ[ℝ] (Fin d → ℂ) × ℂ)) ?_).1 hinj⟩
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    omega
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ g y₀ :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint) ((eventually_mem_nhds_iff.2 (hPo.mem_nhds hy)).mono
        fun y hy => hsm y (mem_of_mem_nhds hy)) (by rw [hD]; exact hbij)
  obtain ⟨Φ, hΦy, hΦ⟩ := hloc
  refine ⟨Φ.symm, ?_, ?_, ?_⟩
  · have ht : g y₀ ∈ Φ.target := hΦ hΦy ▸ Φ.map_source hΦy
    exact Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ht)
  · show Φ.symm (g y₀) = y₀
    rw [hΦ hΦy]
    exact Φ.left_inv hΦy
  · have ht : g y₀ ∈ Φ.target := hΦ hΦy ▸ Φ.map_source hΦy
    have hsymm : Φ.symm (g y₀) = y₀ := by rw [hΦ hΦy]; exact Φ.left_inv hΦy
    have hc : ContinuousAt Φ.symm (g y₀) :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ht)).continuousAt
    filter_upwards [Φ.open_target.mem_nhds ht,
      hc.eventually_mem (hPo.mem_nhds (hsymm.symm ▸ hy))] with p hp hpR
    have hgp : g (Φ.symm p) = p := (hΦ (Φ.map_target hp)).trans (Φ.right_inv hp)
    exact ⟨hpR, congrArg Prod.fst hgp, congrArg Prod.snd hgp⟩

omit [RiemannSurface X] in
/-- A tuple of the second region over one with a point in the disc is in the first. -/
theorem mem_pairRegion_of_inner (hρ' : 2 * ρ ≤ 1) (h1 : ∀ r ≤ ρ, β r = 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) {y : SymmetricProductSpace X (d + 1)}
    (hy : y ∈ innerRegion c ρ) {w : X} {r : Multiset X}
    (hπ : points (freeProjection c β ρ y) = w ::ₘ r) (hw : w ∈ coordDisc c 1)
    (hr : ∀ a ∈ r, a ∈ (closure (coordDisc c 2))ᶜ) : y ∈ pairRegion c β ρ := by
  rw [freeProjection_of_inner hρ' h1 h0 hy] at hπ
  set Θ := Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
    (disjoint_coordOuter_coordDisc c _)
  obtain ⟨hx, he2⟩ := (Stab.mem_splitChart_source _ _ _).1 (Θ.map_target hy.1)
  set e := (Θ.symm y).2
  have hpts : points y = ({e, w} : Multiset X) + r := by
    conv_lhs => rw [← Θ.right_inv hy.1]
    rw [← Prod.mk.eta (p := Θ.symm y), points_splitChart_coordOuter, hπ]
    simp [Multiset.insert_eq_cons, e]
  have hwx : w ∈ points (Θ.symm y).1 := hπ ▸ Multiset.mem_cons_self _ _
  have hne : e ≠ w := fun h =>
    disjoint_left.1 (disjoint_coordOuter_coordDisc c _) (hx w hwx) (h ▸ he2)
  have hel : ‖c.coord 0 e‖ < ρ := mem_ball_zero_iff.1 (mem_prod.1 hy.2).2.2
  let x : SymmetricProductSpace X 2 := ⟨{e, w}, rfl⟩
  refine ⟨x, r, hpts, hr, ?_, Or.inl ?_, ?_⟩
  · show ∀ a ∈ ({e, w} : Multiset X), a ∈ coordDisc c 1
    simp [hw, coordDisc_mono c hρ' he2, e]
  · show ({e, w} : Multiset X).Nodup
    simp [hne]
  · show pairSum β (({e, w} : Multiset X).map (c.coord 0)) ∈ _
    rw [show ({e, w} : Multiset X).map (c.coord 0) = {c.coord 0 e, c.coord 0 w} by simp,
      pairSum_pair, h1 _ hel.le, h0 _ (le_norm_of_mem_coordOuter (hx w hwx) hw.1)]
    simpa using (c.coord 0).map_source hw.1

end FloerAnalysis.Link

end
