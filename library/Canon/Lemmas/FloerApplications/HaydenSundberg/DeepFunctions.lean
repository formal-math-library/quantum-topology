/-
The functions of the deep levels: thin tubes in separate balls, carried by a diffeomorphism.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.NestedLevels
import Canon.Lemmas.FloerApplications.HaydenSundberg.RoundTubes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Deep levels

Separate round circles sit in separate balls.  A function of thin tubes round them and one that has
the balls below the level `2` and the same tubes below the level `1`, both carried by a
diffeomorphism with compact support, are regular at both levels; the tubes can be asked to lie in
any open set round the carried circles.

## Main definitions and results

* `FarFloer.HaydenSundberg.ballFun`.
* `FarFloer.HaydenSundberg.exists_hump_lt_iff`: the threshold of a hump.
* `FarFloer.HaydenSundberg.exists_deepFunctions`.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {C : Fin n → E3} {R : Fin n → ℝ} {p : E3}

/-- The function of balls round the circles: `1/2` up to `3/2` of the radii, `3` from twice. -/
def ballFun (C : Fin n → E3) (R : Fin n → ℝ) (p : E3) : ℝ :=
  3 - 5/2 * ∑ i, hump (9/4 * R i ^ 2) (4 * R i ^ 2) (‖p - C i‖ ^ 2)

/-- The function of balls is smooth. -/
theorem contDiff_ballFun : ContDiff ℝ ∞ (ballFun C R) :=
  contDiff_const.sub (contDiff_const.mul (ContDiff.sum fun _ _ =>
    contDiff_hump.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)))

/-- The square of the distance from the centre near a circle. -/
theorem norm_sub_sq_le_of_torusQ_lt {c : E3} {ρ : ℝ} (hρ : 0 < ρ)
    (h : torusQ c ρ p < ρ ^ 2 / 4) : ‖p - c‖ ^ 2 < 9/4 * ρ ^ 2 := by
  have h' : ((shadowSq c p - ρ ^ 2) / (2 * ρ)) ^ 2 + (p 2 - c 2) ^ 2 < ρ ^ 2 / 4 := h
  have h₁ : (shadowSq c p - ρ ^ 2) ^ 2 ≤ (ρ ^ 2) ^ 2 := by
    have h'' : ((shadowSq c p - ρ ^ 2) / (2 * ρ)) ^ 2 ≤ ρ ^ 2 / 4 := by
      linarith [sq_nonneg (p 2 - c 2)]
    rw [div_pow, div_le_iff₀ (by positivity)] at h''
    linarith
  have h₂ := (abs_le.1 (abs_le_of_sq_le_sq h₁ (by positivity))).2
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  rw [shadowSq] at h₂
  nlinarith [sq_nonneg ((shadowSq c p - ρ ^ 2) / (2 * ρ))]

/-- **The threshold of a hump**: it exceeds a value strictly between zero and one exactly below
one point of its window. -/
theorem exists_hump_lt_iff {a b v : ℝ} (hab : a < b) (hv₀ : 0 < v) (hv₁ : v < 1) :
    ∃ c ∈ Ioo a b, ∀ s, v < hump a b s ↔ s < c := by
  obtain ⟨c, hc, hvc⟩ := intermediate_value_Icc' hab.le
    (contDiff_hump (a := a) (b := b)).continuous.continuousOn
    (show v ∈ Icc (hump a b b) (hump a b a) by
      rw [hump_eq_zero hab le_rfl, hump_eq_one hab le_rfl]
      exact ⟨hv₀.le, hv₁.le⟩)
  refine ⟨c, ⟨lt_of_hump_lt_one hab (by rwa [hvc]), lt_of_hump_pos hab (by rwa [hvc])⟩,
    fun s => ?_⟩
  have hstrict : StrictAntiOn (hump a b) (Icc a b) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_hump.continuous.continuousOn
      fun t ht => by rw [interior_Icc] at ht; exact deriv_hump_neg ht.1 ht.2
  rcases le_or_gt s a with h | h
  · rw [hump_eq_one hab h]
    exact iff_of_true hv₁ (h.trans_lt (lt_of_hump_lt_one hab (by rwa [hvc])))
  rcases le_or_gt b s with h' | h'
  · rw [hump_eq_zero hab h']
    exact iff_of_false hv₀.le.not_gt (hc.2.trans h').not_gt
  rw [← hvc]
  exact hstrict.lt_iff_gt hc ⟨h.le, h'.le⟩

section balls

variable (hR : ∀ i, 0 < R i) (hsep : ∀ i j, i ≠ j → 2 * R i + 2 * R j ≤ dist (C i) (C j))

include hR hsep in
/-- A point of one large ball lies in no other, and the function is given by that ball. -/
theorem ballFun_eq {i : Fin n} (h : ‖p - C i‖ ^ 2 < 4 * R i ^ 2) :
    ballFun C R p = 3 - 5/2 * hump (9/4 * R i ^ 2) (4 * R i ^ 2) (‖p - C i‖ ^ 2) := by
  have hlt : ∀ k, ‖p - C k‖ ^ 2 < 4 * R k ^ 2 → dist p (C k) < 2 * R k := fun k hk => by
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith [hR k]) (hk.trans_eq (by ring))
  rw [ballFun, Finset.sum_eq_single i (fun j _ hj => hump_eq_zero
    (by nlinarith [hR j]) (not_lt.1 fun hk => ?_)) (by simp)]
  linarith [hsep j i hj, dist_triangle_left (C j) (C i) p, hlt i h, hlt j hk]

/-- Off all large balls the function is `3`. -/
theorem ballFun_eq_three (hR : ∀ i, 0 < R i) (h : ∀ i, 4 * R i ^ 2 ≤ ‖p - C i‖ ^ 2) :
    ballFun C R p = 3 := by
  rw [ballFun, Finset.sum_eq_zero fun i _ => hump_eq_zero (by nlinarith [hR i]) (h i),
    mul_zero, sub_zero]

include hR hsep in
/-- The values lie between `1/2` and `3`. -/
theorem ballFun_mem (p : E3) : ballFun C R p ∈ Icc (1/2 : ℝ) 3 := by
  by_cases h : ∃ i, ‖p - C i‖ ^ 2 < 4 * R i ^ 2
  · obtain ⟨i, hi⟩ := h
    rw [ballFun_eq hR hsep hi]
    exact ⟨by linarith [hump_le_one (9/4 * R i ^ 2) (4 * R i ^ 2) (‖p - C i‖ ^ 2)],
      by linarith [hump_nonneg (9/4 * R i ^ 2) (4 * R i ^ 2) (‖p - C i‖ ^ 2)]⟩
  · rw [ballFun_eq_three hR (by simpa using h)]
    norm_num

include hR hsep in
/-- **The level `2` of the balls is regular.** -/
theorem fderiv_ballFun_ne_zero (h : ballFun C R p = 2) : fderiv ℝ (ballFun C R) p ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ‖p - C i‖ ^ 2 < 4 * R i ^ 2 := by
    by_contra hn
    rw [ballFun_eq_three hR (by simpa using hn)] at h
    norm_num at h
  have hc : Continuous fun q : E3 => ‖q - C i‖ ^ 2 := by fun_prop
  have hev : ballFun C R =ᶠ[𝓝 p]
      fun q => 3 - 5/2 * hump (9/4 * R i ^ 2) (4 * R i ^ 2) (‖q - C i‖ ^ 2) :=
    (hc.continuousAt.eventually_lt_const hi).mono fun q hq => ballFun_eq hR hsep hq
  have hab : 9/4 * R i ^ 2 < 4 * R i ^ 2 := by nlinarith [hR i]
  have hv := hev.eq_of_nhds
  have hd : HasFDerivAt (fun q : E3 => ‖q - C i‖ ^ 2) _ p :=
    ((hasFDerivAt_id p).sub_const (C i)).norm_sq
  have hdh : DifferentiableAt ℝ
      (fun q : E3 => hump (9/4 * R i ^ 2) (4 * R i ^ 2) (‖q - C i‖ ^ 2)) p :=
    (contDiff_hump.differentiable (by simp) _).comp p hd.differentiableAt
  rw [hev.fderiv_eq, fderiv_const_sub, neg_ne_zero, fderiv_const_mul hdh]
  refine smul_ne_zero (by norm_num) (fderiv_hump_comp_ne_zero hab hd.differentiableAt
    (by linarith) (by linarith) fun h0 => ?_)
  have hpos := lt_of_hump_lt_one hab
    (show hump (9/4 * R i ^ 2) (4 * R i ^ 2) (‖p - C i‖ ^ 2) < 1 by linarith)
  rw [hd.fderiv] at h0
  have h2 := congrArg (fun T : E3 →L[ℝ] ℝ => T (p - C i)) h0
  simp at h2
  rw [← inner_sub_left, real_inner_self_eq_norm_sq] at h2
  nlinarith [hR i]

include hR hsep in
/-- **Below the level `2` there are only the balls, which are convex.** -/
theorem convex_ballFun_lt (i : Fin n) :
    Convex ℝ ({p | ballFun C R p < 2} ∩ ball (C i) (2 * R i)) := by
  have heq : {p | ballFun C R p < 2} ∩ ball (C i) (2 * R i) =
      {p | p ∈ ball (C i) (2 * R i) ∧
        2/5 < hump (9/4 * R i ^ 2) (4 * R i ^ 2) (‖p - C i‖ ^ 2)} := by
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_ball, dist_eq_norm]
    refine ⟨fun ⟨h, hq⟩ => ⟨hq, ?_⟩, fun ⟨hq, h⟩ => ⟨?_, hq⟩⟩ <;>
      have hq' : ‖q - C i‖ ^ 2 < 4 * R i ^ 2 := by nlinarith [norm_nonneg (q - C i)]
    · rw [ballFun_eq hR hsep hq'] at h
      linarith
    · rw [ballFun_eq hR hsep hq']
      linarith
  rw [heq]
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb hab => ?_
  have hball := (convex_ball (C i) (2 * R i)) hx.1 hy.1 ha.le hb.le hab
  refine ⟨hball, ?_⟩
  have hn : ‖a • x + b • y - C i‖ ≤ max ‖x - C i‖ ‖y - C i‖ := by
    have e : a • x + b • y - C i = a • (x - C i) + b • (y - C i) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
    calc a * ‖x - C i‖ + b * ‖y - C i‖
        ≤ a * max ‖x - C i‖ ‖y - C i‖ + b * max ‖x - C i‖ ‖y - C i‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
      _ = _ := by rw [← add_mul, hab, one_mul]
  have hmono : ∀ {s t : ℝ}, s ≤ t → hump (9/4 * R i ^ 2) (4 * R i ^ 2) t ≤
      hump (9/4 * R i ^ 2) (4 * R i ^ 2) s := fun hst =>
    sub_le_sub_left (Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) (by nlinarith [hR i]))) _
  rcases le_total ‖x - C i‖ ‖y - C i‖ with h | h
  · exact hy.2.trans_le (hmono (pow_le_pow_left₀ (norm_nonneg _) (hn.trans (max_le h le_rfl)) 2))
  · exact hx.2.trans_le (hmono (pow_le_pow_left₀ (norm_nonneg _) (hn.trans (max_le le_rfl h)) 2))

include hR hsep in
/-- **The deep functions** of the circles carried by `X`: `b` with thin tubes round the carried
circles in a given open set, and `e` with the carried balls below `2` and the same tubes. -/
theorem exists_deepFunctions {X X' : E3 → E3} (hX : ContDiff ℝ ∞ X) (hX' : ContDiff ℝ ∞ X')
    (hl : ∀ x, X' (X x) = x) (hr : ∀ y, X (X' y) = y) {K : Set E3} (hK : IsCompact K)
    (hfix : ∀ y ∉ K, X' y = y) {N : Set E3} (hN : IsOpen N)
    (hCN : ∀ i p, torusQ (C i) (R i) p = 0 → X p ∈ N) :
    ∃ b e : E3 → ℝ, (∃ r > 0, (∀ i, r ≤ R i / 2) ∧ b = roundTube C R r ∘ X' ∧
        e = nested (ballFun C R) (roundTube C R r) ∘ X') ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ e ∧
      (∃ K', IsCompact K' ∧ ∀ y ∉ K', b y = 3 ∧ e y = 3) ∧
      (∀ y, b y ∈ Icc (1/2 : ℝ) 3 ∧ e y ∈ Ioo (0 : ℝ) 4) ∧
      (∀ y, b y = 1 ∨ b y = 2 → fderiv ℝ b y ≠ 0) ∧
      (∀ y, e y = 1 ∨ e y = 2 → fderiv ℝ e y ≠ 0) ∧
      (∀ y, b y < 3 → y ∈ N) ∧ (∀ y, e y < 11/10 ∨ b y < 11/10 → e y = b y) ∧
      (∀ i p, torusQ (C i) (R i) p = 0 → b (X p) = 1/2) ∧
      (∀ y, e y < 2 → ∃ i, X' y ∈ ball (C i) (2 * R i)) ∧
      ∀ i, Convex ℝ (X' '' {y | e y < 2} ∩ ball (C i) (2 * R i)) ∧
        IsPathConnected ({y | b y < 1} ∩ X' ⁻¹' ball (C i) (2 * R i)) := by
  obtain ⟨r, hr0, hr₀⟩ := exists_roundTube_subset hR (fun i j p hi hj => by
    by_contra hij
    have a := norm_sub_sq_le_of_torusQ_lt (c := C i) (hR i)
      (by rw [hi]; nlinarith [hR i] : torusQ (C i) (R i) p < R i ^ 2 / 4)
    have b := norm_sub_sq_le_of_torusQ_lt (c := C j) (hR j)
      (by rw [hj]; nlinarith [hR j] : torusQ (C j) (R j) p < R j ^ 2 / 4)
    have a' : dist p (C i) < 3/2 * R i := by
      rw [dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith [hR i]) (a.trans_eq (by ring))
    have b' : dist p (C j) < 3/2 * R j := by
      rw [dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith [hR j]) (b.trans_eq (by ring))
    linarith [hsep i j hij, dist_triangle_left (C i) (C j) p, hR i, hR j])
    (hN.preimage hX.continuous) hCN
  obtain ⟨htube, hrange, hreg⟩ := hr₀ r hr0 le_rfl
  set T := roundTube C R r with hT
  have hin : ∀ p, T p < 3 → ∃ i, torusQ (C i) (R i) p < r ^ 2 := fun p hp => by
    by_contra hn
    exact hp.ne (roundTube_eq_three hr0 (by simpa using hn))
  have hball : ∀ i p, torusQ (C i) (R i) p < r ^ 2 →
      ‖p - C i‖ ^ 2 < 9/4 * R i ^ 2 ∧ ballFun C R p = 1/2 := fun i p hp => by
    have h := norm_sub_sq_le_of_torusQ_lt (hR i) (htube i p hp).2.1
    refine ⟨h, ?_⟩
    rw [ballFun_eq hR hsep (by nlinarith [hR i]), hump_eq_one (by nlinarith [hR i]) h.le]
    norm_num
  have hsmall : ∀ i, r ^ 2 ≤ R i ^ 2 / 4 := fun i => by
    by_contra hn
    obtain ⟨q, hq⟩ : ∃ q, torusQ (C i) (R i) q = 0 :=
      ⟨!₂[C i 0 + R i, C i 1, C i 2], by simp [torusQ, shadowSq]⟩
    have h := intermediate_value_univ q (C i) contDiff_torusQ.continuous
      (show R i ^ 2 / 4 ∈ Icc (torusQ (C i) (R i) q) (torusQ (C i) (R i) (C i)) by
        refine ⟨by rw [hq]; positivity, le_of_eq ?_⟩
        simp [torusQ, shadowSq]
        field_simp [(hR i).ne']
        ring)
    obtain ⟨z, hz⟩ := h
    exact lt_irrefl (R i ^ 2 / 4) (lt_of_eq_of_lt hz.symm
      (htube i z (by linarith [not_le.1 hn])).2.1)
  have hab : ∀ p, T p ≤ 7/5 → ballFun C R p ≤ 3/2 := fun p hp => by
    obtain ⟨i, hi⟩ := hin p (by linarith)
    linarith [(hball i p hi).2]
  set S := nested (ballFun C R) T with hS
  have hSs : ContDiff ℝ ∞ S := contDiff_iff_contDiffAt.2 fun p =>
    contDiffAt_nested contDiff_ballFun.contDiffAt contDiff_roundTube.contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hreg' : ∀ p, S p = 1 ∨ S p = 2 → fderiv ℝ S p ≠ 0 := fun p hp =>
    fderiv_nested_ne_zero (p := id) continuousAt_id contDiff_ballFun.continuous.continuousAt
      hSs.continuous.continuousAt (Eventually.of_forall hab) (fun h => hreg _ (Or.inl h))
      (fun h => fderiv_ballFun_ne_zero hR hsep h) hp
  have hcomp : ∀ {F : E3 → ℝ}, ContDiff ℝ ∞ F → ∀ y, fderiv ℝ F (X' y) ≠ 0 →
      fderiv ℝ (F ∘ X') y ≠ 0 := fun {F} hF y hy h0 => hy <| by
    have hd := ((hF.comp hX').differentiable hn y).hasFDerivAt
    rw [h0] at hd
    have hd' := HasFDerivAt.comp (X' y) (by rw [hr]; exact hd)
      (hX.differentiable hn (X' y)).hasFDerivAt
    rw [show (F ∘ X') ∘ X = F from funext fun x => by simp [hl],
      ContinuousLinearMap.zero_comp] at hd'
    exact hd'.fderiv
  refine ⟨T ∘ X', S ∘ X', ⟨r, hr0, fun i => by nlinarith [hsmall i, hR i], rfl, rfl⟩,
    contDiff_roundTube.comp hX', hSs.comp hX',
    ⟨K ∪ ⋃ i, closedBall (C i) (2 * R i),
      hK.union (isCompact_iUnion fun i => isCompact_closedBall _ _), fun y hy => ?_⟩,
    fun y => ⟨hrange _, nested_mem_Ioo ⟨by linarith [(ballFun_mem hR hsep (X' y)).1],
      by linarith [(ballFun_mem hR hsep (X' y)).2]⟩ (by linarith [(hrange (X' y)).1])⟩,
    fun y hy => hcomp contDiff_roundTube y (hreg _ hy),
    fun y hy => hcomp hSs y (hreg' _ hy),
    fun y hy => ?_, fun y hy => ?_, fun i p hp => ?_, fun y hy => ?_, fun i => ⟨?_, ?_⟩⟩
  · simp only [mem_union, mem_iUnion, mem_closedBall, not_or, not_exists, not_le] at hy
    have hout : ∀ i, 4 * R i ^ 2 ≤ ‖X' y - C i‖ ^ 2 := fun i => by
      rw [hfix y hy.1, ← dist_eq_norm]
      nlinarith [hy.2 i, hR i]
    have h3 := ballFun_eq_three hR hout
    have hT3 : T (X' y) = 3 := roundTube_eq_three hr0 fun i => not_lt.1 fun h => by
      linarith [(hball i _ h).2]
    exact ⟨hT3, (nested_eq_outer (by linarith)).trans h3⟩
  · obtain ⟨i, hi⟩ := hin (X' y) hy
    simpa [hr] using (htube i _ hi).1
  · rcases hy with h | h
    · exact (eq_inner_of_nested_lt (hab _) h).2
    · exact nested_eq_inner (le_of_lt h)
        (by linarith [hab _ (show T (X' y) ≤ 7/5 by
          simp only [Function.comp_apply] at h; linarith)])
  · have hlt' : torusQ (C i) (R i) p < r ^ 2 := by rw [hp]; positivity
    show T (X' (X p)) = 1/2
    rw [hl, (htube i p hlt').2.2, hp, hump_eq_one (by nlinarith) (by positivity)]
    norm_num
  · have h := nested_lt_two_iff.1 hy
    by_contra hno
    simp only [not_exists, mem_ball, not_lt, dist_eq_norm] at hno
    linarith [ballFun_eq_three (p := X' y) hR fun i => by nlinarith [hno i, hR i]]
  · have himg : X' '' {y | (S ∘ X') y < 2} = {p | ballFun C R p < 2} := by
      ext p
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact nested_lt_two_iff.1 hy
      · exact fun h => ⟨X p, show S (X' (X p)) < 2 by rw [hl]; exact nested_lt_two_iff.2 h, hl p⟩
    rw [himg]
    exact convex_ballFun_lt hR hsep i
  · -- in the ball, the sublevel of the tubes is a sublevel of one polynomial
    obtain ⟨a, ha, ha', hiff⟩ : ∃ a, 0 < a ∧ a ≤ R i ^ 2 / 4 ∧
        {p | T p < 1} ∩ ball (C i) (2 * R i) = {p | torusQ (C i) (R i) p < a} := by
      have hr2 : r ^ 2 / 2 < r ^ 2 := by nlinarith
      obtain ⟨a, ⟨ha1, ha2⟩, key⟩ :=
        exists_hump_lt_iff hr2 (show (0 : ℝ) < 4/5 by norm_num) (by norm_num)
      refine ⟨a, by nlinarith, by linarith [hsmall i], Set.ext fun p =>
        ⟨fun ⟨hp, hb⟩ => ?_, fun hp => ?_⟩⟩
      · have hp' : T p < 1 := hp
        obtain ⟨j, hj⟩ := hin p (by linarith)
        obtain rfl : j = i := by
          by_contra hne
          have h1 := (hball j p hj).1
          have h1' : dist p (C j) < 2 * R j := by
            rw [dist_eq_norm]
            exact lt_of_pow_lt_pow_left₀ 2 (by linarith [hR j]) (by nlinarith [hR j])
          linarith [hsep j i hne, dist_triangle_left (C j) (C i) p, mem_ball.1 hb]
        rw [(htube j p hj).2.2] at hp'
        exact (key _).1 (by linarith)
      · have hp' : torusQ (C i) (R i) p < r ^ 2 := lt_trans hp ha2
        have h4 := (key _).2 hp
        refine ⟨show T p < 1 by rw [(htube i p hp').2.2]; linarith, mem_ball.2 ?_⟩
        rw [dist_eq_norm]
        exact lt_of_pow_lt_pow_left₀ 2 (by linarith [hR i])
          (by nlinarith [(hball i p hp').1, hR i])
    have himg : {y | (T ∘ X') y < 1} ∩ X' ⁻¹' ball (C i) (2 * R i) =
        X '' ({p | T p < 1} ∩ ball (C i) (2 * R i)) := by
      ext y
      exact ⟨fun hy => ⟨X' y, hy, hr y⟩, by rintro ⟨p, hp, rfl⟩; simpa [hl] using hp⟩
    rw [himg, hiff]
    exact (isPathConnected_torusQ_lt (hR i) ha ha').image hX.continuous

end balls

end FarFloer.HaydenSundberg

end
