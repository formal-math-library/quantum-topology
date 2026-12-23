/-
Pushing the bottoms of the cones of a block down its fingers.
-/
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Node

/-!
# The deepened cones

One motion of space along the fingers pushes the bottoms of the cones at the used fingers down,
so that each cone becomes the deepened cone of its finger; the tubes under a bottom are cut
lower, and nothing else moves.

## Main definitions

* `Canon.CraneYetter.fingerPush`: the push at a point of space;

## Main results

* `Canon.CraneYetter.exists_deepen`: the motion, a homeomorphism of space;
* `Canon.CraneYetter.mem_modelCone_iff`: a cone in the coordinates along its finger;
* `Canon.CraneYetter.deepen_mem_iff`: the deepened cone and the lowered cut;
* `Canon.CraneYetter.deepen_coneBoundary`: what the motion does on the boundary of a cone.
-/

open Set Real Filter Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The push at a point of space, for the fingers `K`. -/
def fingerPush (K : Finset (Fin 5)) (p : E) : ℝ :=
  ∑ k ∈ K, capPush (p 0 - 16 * (k : ℕ)) (p 1) (p 2)

theorem capPush_eq_zero {x y z : ℝ} (h : 3 / 80 ≤ |x|) : capPush x y z = 0 := by
  rw [capPush, show capDepth x z = 0 from mul_eq_zero_of_left (capHalf_eq_zero h) _, zero_mul]

theorem capPush_of_disc {x y z : ℝ} (h : (3 / 80) ^ 2 ≤ x ^ 2 + z ^ 2) : capPush x y z = 0 := by
  rw [capPush, capDepth_eq_zero h, zero_mul]

/-- Fingers are apart. -/
theorem finger_unique {k l : Fin 5} {x : ℝ} (hk : |x - 16 * (k : ℕ)| ≤ 1)
    (hl : |x - 16 * (l : ℕ)| ≤ 1) : k = l := by
  obtain ⟨a, b⟩ := abs_le.1 hk
  obtain ⟨c, d⟩ := abs_le.1 hl
  rcases lt_trichotomy (k : ℕ) (l : ℕ) with h | h | h
  · have : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h
    linarith
  · exact Fin.ext h
  · have : ((l : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
    linarith

theorem fingerPush_of_near {K : Finset (Fin 5)} {k : Fin 5} (hk : k ∈ K) {p : E}
    (h : |p 0 - 16 * (k : ℕ)| ≤ 1) :
    fingerPush K p = capPush (p 0 - 16 * (k : ℕ)) (p 1) (p 2) :=
  Finset.sum_eq_single k (fun l _ hl => capPush_eq_zero (le_of_not_gt fun hlt =>
    hl (finger_unique (hlt.le.trans (by norm_num)) h))) fun hn => absurd hk hn

theorem fingerPush_of_far {K : Finset (Fin 5)} {p : E}
    (h : ∀ k ∈ K, 3 / 80 ≤ |p 0 - 16 * (k : ℕ)|) : fingerPush K p = 0 :=
  Finset.sum_eq_zero fun k hk => capPush_eq_zero (h k hk)

/-- Low down nothing is pushed. -/
theorem fingerPush_of_low {K : Finset (Fin 5)} {p : E} (h : p 1 ≤ 383 / 16 - 1 / 4) :
    fingerPush K p = 0 :=
  Finset.sum_eq_zero fun k _ => by
    rw [capPush, if_pos (by linarith), max_eq_left (by linarith), mul_zero]

@[fun_prop]
theorem continuous_capPush :
    Continuous fun q : ℝ × ℝ × ℝ => capPush q.1 q.2.1 q.2.2 := by
  have hQ : Continuous fun q : ℝ × ℝ × ℝ => capDepth q.1 q.2.2 :=
    continuous_capDepth.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hT : Continuous fun q : ℝ × ℝ × ℝ => coneTop q.1 q.2.2 - 383 / 16 := by
    unfold coneTop; fun_prop
  have hupper : Continuous fun q : ℝ × ℝ × ℝ =>
      capDepth q.1 q.2.2 * unitClamp (1 - (q.2.1 - 383 / 16) / (coneTop q.1 q.2.2 - 383 / 16)) := by
    refine continuous_iff_continuousAt.2 fun a => ?_
    rcases eq_or_ne (coneTop a.1 a.2.2 - 383 / 16) 0 with h | h
    · refine continuousAt_mul_of_bounded hQ.continuousAt ?_ fun q => by
        rw [abs_of_nonneg (unitClamp_mem _).1]; exact (unitClamp_mem _).2
      refine capDepth_eq_zero ?_
      have h' : max 0 (5 / 6 * (3 / 80 - √(a.1 ^ 2 + a.2.2 ^ 2))) = 0 := by
        simp only [coneTop] at h; linarith
      have := h' ▸ le_max_right (0 : ℝ) (5 / 6 * (3 / 80 - √(a.1 ^ 2 + a.2.2 ^ 2)))
      exact (le_sqrt (by norm_num) (by positivity)).1 (by linarith)
    · exact hQ.continuousAt.mul (continuous_unitClamp.continuousAt.comp
        (continuousAt_const.sub ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ × ℝ =>
          q.2.1 - 383 / 16) a).div hT.continuousAt h)))
  have hlower : Continuous fun q : ℝ × ℝ × ℝ =>
      capDepth q.1 q.2.2 * max 0 (1 - 4 * (383 / 16 - q.2.1)) :=
    hQ.mul (by fun_prop)
  refine (Continuous.if_le hlower hupper (continuous_fst.comp continuous_snd)
    (continuous_const (y := (383 / 16 : ℝ))) fun q hq => by
      simp only [Function.comp_apply] at hq
      rw [hq]; simp [unitClamp]).congr fun q => ?_
  simp only [capPush, Function.comp_apply]
  split_ifs with h
  · rfl
  · refine congrArg _ ?_
    rw [unitClamp, min_eq_right (sub_le_self _ (div_nonneg (by linarith [not_le.1 h])
      (by simp [coneTop])))]

theorem continuous_fingerPush (K : Finset (Fin 5)) : Continuous (fingerPush K) := by
  have happ : ∀ i : Fin 3, Continuous fun v : E => v i := fun i => PiLp.continuous_apply 2 _ i
  exact continuous_finsetSum _ fun k _ => continuous_capPush.comp
    (((happ 0).sub continuous_const).prodMk ((happ 1).prodMk (happ 2)))

theorem capPush_nonneg (x y z : ℝ) : 0 ≤ capPush x y z := by
  unfold capPush
  split_ifs <;> exact mul_nonneg (capDepth_nonneg x z) (le_max_left _ _)

theorem capPush_le (x : ℝ) {y : ℝ} (z : ℝ) : capPush x y z ≤ 3 / 80 := by
  have hQ := (capDepth_le x z).trans (capHalf_le x)
  unfold capPush
  split_ifs with h
  · exact (mul_le_of_le_one_right (capDepth_nonneg x z) (max_le zero_le_one (by linarith))).trans hQ
  · exact (mul_le_of_le_one_right (capDepth_nonneg x z) (max_le zero_le_one
      (sub_le_self _ (div_nonneg (by linarith [not_le.1 h]) (by simp [coneTop]))))).trans hQ

/-- Along a line parallel to a finger the push keeps the order. -/
theorem strictMono_sub_capPush (x z : ℝ) : StrictMono fun y => y - capPush x y z := by
  intro a b hab
  have hQ0 := capDepth_nonneg x z
  have hQ := (capDepth_le x z).trans (capHalf_le x)
  have low : ∀ a b : ℝ, a ≤ b → max 0 (1 - 4 * (383 / 16 - b)) * capDepth x z ≤
      max 0 (1 - 4 * (383 / 16 - a)) * capDepth x z + 4 * (b - a) * capDepth x z := fun a b h => by
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right (max_le ?_ ?_) hQ0
    · linarith [le_max_left (0 : ℝ) (1 - 4 * (383 / 16 - a))]
    · linarith [le_max_right (0 : ℝ) (1 - 4 * (383 / 16 - a))]
  have high : ∀ a b : ℝ, a ≤ b → max 0 (1 - (b - 383 / 16) / (coneTop x z - 383 / 16)) ≤
      max 0 (1 - (a - 383 / 16) / (coneTop x z - 383 / 16)) := fun a b h => by
    gcongr
    simp [coneTop]
  simp only [capPush]
  by_cases hb : b ≤ 383 / 16
  · rw [if_pos hb, if_pos (hab.le.trans hb)]
    nlinarith [low a b hab.le]
  rw [not_le] at hb
  by_cases ha : a ≤ 383 / 16
  · rw [if_pos ha, if_neg (not_le.2 hb)]
    have h1 := low a (383 / 16) ha
    have h2 := high (383 / 16) b hb.le
    simp only [sub_self, mul_zero, sub_zero, zero_div, max_eq_right zero_le_one] at h1 h2
    nlinarith [mul_le_mul_of_nonneg_left h2 hQ0]
  · rw [if_neg ha, if_neg (not_le.2 hb)]
    nlinarith [mul_le_mul_of_nonneg_left (high a b hab.le) hQ0]

/-- **The motion that deepens the cones.** -/
theorem exists_deepen (K : Finset (Fin 5)) :
    ∃ Ψ : E ≃ₜ E, ∀ p, Ψ p = !₂[p 0, p 1 - fingerPush K p, p 2] := by
  have happ : ∀ i : Fin 3, Continuous fun v : E => v i := fun i => PiLp.continuous_apply 2 _ i
  set f : E → E := fun p => !₂[p 0, p 1 - fingerPush K p, p 2] with hf
  have hc : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp
    exacts [happ 0, (happ 1).sub (continuous_fingerPush K), happ 2]
  have hline : ∀ u v : ℝ, StrictMono fun y => y - fingerPush K !₂[u, y, v] := by
    intro u v
    by_cases h : ∃ k ∈ K, |u - 16 * (k : ℕ)| ≤ 1
    · obtain ⟨k, hk, hd⟩ := h
      have e : ∀ y, fingerPush K !₂[u, y, v] = capPush (u - 16 * (k : ℕ)) y v := fun y => by
        rw [fingerPush_of_near hk (by simpa using hd)]; simp
      simpa only [e] using strictMono_sub_capPush _ v
    · have e : ∀ y, fingerPush K !₂[u, y, v] = 0 := fun y =>
        fingerPush_of_far fun k hk => by
          simp; linarith [not_le.1 fun h' => h ⟨k, hk, h'⟩]
      exact fun a b h => by simpa [e] using h
  have eta : ∀ p : E, p = !₂[p 0, p 1, p 2] := fun p => by ext i; fin_cases i <;> simp
  have hbound : ∀ p, 0 ≤ fingerPush K p ∧ fingerPush K p ≤ 3 / 80 := fun p => by
    refine ⟨Finset.sum_nonneg fun k _ => capPush_nonneg _ _ _, ?_⟩
    by_cases h : ∃ k ∈ K, |p 0 - 16 * (k : ℕ)| ≤ 1
    · obtain ⟨k, hk, hd⟩ := h
      rw [fingerPush_of_near hk hd]
      exact capPush_le _ _
    · rw [fingerPush_of_far fun k hk => by linarith [not_le.1 fun h' => h ⟨k, hk, h'⟩]]
      norm_num
  have hinj : Function.Injective f := fun p q e => by
    have e0 := congrArg (fun v : E => v 0) e
    have e1 := congrArg (fun v : E => v 1) e
    have e2 := congrArg (fun v : E => v 2) e
    simp [hf] at e0 e1 e2
    rw [eta p, eta q, e0, e2]
    have := (hline (q 0) (q 2)).injective (a₁ := p 1) (a₂ := q 1) (by
      show p 1 - fingerPush K !₂[q 0, p 1, q 2] = q 1 - fingerPush K !₂[q 0, q 1, q 2]
      rw [← e0, ← e2, ← eta p]
      conv_rhs => rw [e0, e2, ← eta q]
      exact e1)
    rw [this]
  have hsurj : Function.Surjective f := fun q => by
    have hcl : Continuous fun y => y - fingerPush K !₂[q 0, y, q 2] :=
      continuous_id.sub ((continuous_fingerPush K).comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i <;> simp <;> fun_prop)))
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc (show q 1 ≤ q 1 + 3 / 80 by linarith)
      hcl.continuousOn (show q 1 ∈ Icc _ _ from
        ⟨by linarith [(hbound !₂[q 0, q 1, q 2]).1], by
          linarith [(hbound !₂[q 0, q 1 + 3 / 80, q 2]).2]⟩)
    refine ⟨!₂[q 0, y, q 2], ?_⟩
    ext i
    fin_cases i <;> simp [hf]
    exact hy
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hc fun U hU =>
    isOpen_image_of_continuousOn_injOn hU hc.continuousOn hinj.injOn, fun p => rfl⟩

/-- A cone in the coordinates along its finger. -/
theorem mem_modelCone_iff (k : Fin 5) (p : E) :
    p ∈ modelCone k ↔ (p 0 - 16 * (k : ℕ)) ^ 2 + p 2 ^ 2 < (3 / 80) ^ 2 ∧ 383 / 16 < p 1 ∧
      p 1 < coneTop (p 0 - 16 * (k : ℕ)) (p 2) := by
  set x := p 0 - 16 * (k : ℕ) with hx
  have hnorm : ‖(⟨40 / 3 * x, 40 / 3 * p 2⟩ : ℂ)‖ = 40 / 3 * √(x ^ 2 + p 2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, show 40 / 3 * x * (40 / 3 * x) +
      40 / 3 * p 2 * (40 / 3 * p 2) = (40 / 3) ^ 2 * (x ^ 2 + p 2 ^ 2) by ring,
      sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have hs := sqrt_nonneg (x ^ 2 + p 2 ^ 2)
  constructor
  · rintro ⟨⟨z, u⟩, ⟨h1, h2⟩, rfl⟩
    simp [sideSign] at h1 h2
    simp [fingerPoint] at hx hnorm hs ⊢
    have hz : (⟨40 / 3 * (3 / 40 * z.re), 40 / 3 * (3 / 40 * z.im)⟩ : ℂ) = z :=
      Complex.ext (by simp; ring) (by simp; ring)
    rw [hx, hz] at hnorm
    rw [hx]
    have hr : √((3 / 40 * z.re) ^ 2 + (3 / 40 * z.im) ^ 2) < 3 / 80 := by linarith [norm_nonneg z]
    refine ⟨(sqrt_lt' (by norm_num)).1 hr, by linarith, ?_⟩
    rw [coneTop, max_eq_right (by linarith)]
    linarith
  · rintro ⟨h1, h2, h3⟩
    have hr : √(x ^ 2 + p 2 ^ 2) < 3 / 80 := (sqrt_lt' (by norm_num)).2 h1
    rw [coneTop, max_eq_right (by linarith)] at h3
    refine ⟨(⟨40 / 3 * x, 40 / 3 * p 2⟩, 16 * (p 1 - 24)), ⟨?_, ?_⟩, ?_⟩
    · simp only [sideSign, cond_false]
      rw [hnorm]
      linarith
    · simp only [sideSign, cond_false]
      linarith
    · ext i
      fin_cases i <;> simp [fingerPoint, hx] <;> ring

/-- The motion carries a cone onto the deepened cone and a cut onto the lowered one. -/
theorem deepen_mem_iff {K : Finset (Fin 5)} {Ψ : E ≃ₜ E}
    (hΨ : ∀ p, Ψ p = !₂[p 0, p 1 - fingerPush K p, p 2]) {k : Fin 5} (hk : k ∈ K) (p : E)
    (hp : |p 0 - 16 * (k : ℕ)| ≤ 1) :
    (Ψ.symm p ∈ modelCone k ↔ (p 0 - 16 * (k : ℕ)) ^ 2 + p 2 ^ 2 < (3 / 80) ^ 2 ∧
        383 / 16 - capDepth (p 0 - 16 * (k : ℕ)) (p 2) < p 1 ∧
          p 1 < coneTop (p 0 - 16 * (k : ℕ)) (p 2)) ∧
      (Ψ.symm p 1 ≤ 383 / 16 ↔ p 1 ≤ 383 / 16 - capDepth (p 0 - 16 * (k : ℕ)) (p 2)) := by
  obtain ⟨q, rfl⟩ := Ψ.surjective p
  rw [Ψ.symm_apply_apply, mem_modelCone_iff]
  rw [hΨ] at hp
  simp only [hΨ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.toLp_apply] at hp ⊢
  rw [fingerPush_of_near hk hp]
  set x := q 0 - 16 * (k : ℕ)
  have hm := strictMono_sub_capPush x (q 2)
  have e0 : capPush x (383 / 16) (q 2) = capDepth x (q 2) := by
    rw [capPush, if_pos le_rfl]; norm_num
  have key : ∀ a b : ℝ, a - capPush x a (q 2) < b - capPush x b (q 2) ↔ a < b := fun a b =>
    hm.lt_iff_lt
  have keyle : ∀ a b : ℝ, a - capPush x a (q 2) ≤ b - capPush x b (q 2) ↔ a ≤ b := fun a b =>
    hm.le_iff_le
  refine ⟨?_, by rw [← e0, keyle]⟩
  refine and_congr_right fun hdisc => ?_
  have hr : √(x ^ 2 + q 2 ^ 2) < 3 / 80 := (sqrt_lt' (by norm_num)).2 hdisc
  have hT : 383 / 16 < coneTop x (q 2) := by
    rw [coneTop, max_eq_right (by linarith)]; linarith
  have eT : capPush x (coneTop x (q 2)) (q 2) = 0 := by
    rw [capPush, if_neg (not_le.2 hT), div_self (sub_ne_zero.2 hT.ne'), sub_self, max_self,
      mul_zero]
  refine and_congr (by rw [← e0, key]) ?_
  conv_rhs => arg 2; rw [← sub_zero (coneTop x (q 2)), ← eT]
  exact (key _ _).symm

/-- On the boundary of a cone the bottom goes down by the depth and the rest stays. -/
theorem deepen_coneBoundary {K : Finset (Fin 5)} {Ψ : E ≃ₜ E}
    (hΨ : ∀ p, Ψ p = !₂[p 0, p 1 - fingerPush K p, p 2]) {k : Fin 5} (hk : k ∈ K) {q : E}
    (hq : q ∈ modelConeBoundary k) :
    q 1 = max (383 / 16) (Ψ q 1) ∧ Ψ q 0 = q 0 ∧ Ψ q 2 = q 2 := by
  obtain ⟨⟨z, u⟩, ⟨h1, h2, h3⟩, rfl⟩ := hq
  simp [sideSign] at h1 h2 h3
  refine ⟨?_, by simp [hΨ], by simp [hΨ]⟩
  have hz := norm_nonneg z
  have hnear : |fingerPoint k (z, u) 0 - 16 * (k : ℕ)| ≤ 1 := by
    have := Complex.abs_re_le_norm z
    simp [fingerPoint, abs_mul]
    linarith
  simp only [hΨ, fingerPush_of_near hk hnear]
  simp only [fingerPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.toLp_apply, add_sub_cancel_left]
  set y := 24 + u / 16 with hy
  set x := 3 / 40 * z.re with hx
  set w := 3 / 40 * z.im with hw
  have hr : √(x ^ 2 + w ^ 2) = 3 / 40 * ‖z‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, hx, hw, show (3 / 40 * z.re) ^ 2 +
      (3 / 40 * z.im) ^ 2 = (3 / 40) ^ 2 * (z.re * z.re + z.im * z.im) by ring,
      sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  rcases h3 with h3 | h3
  · have hy' : y = coneTop x w := by
      rw [coneTop, hr, max_eq_right (by linarith)]; linarith
    rcases eq_or_lt_of_le (show 383 / 16 ≤ y by linarith) with h | h
    · have hT : 3 / 80 ≤ √(x ^ 2 + w ^ 2) := by
        have := le_max_right (0 : ℝ) (5 / 6 * (3 / 80 - √(x ^ 2 + w ^ 2)))
        rw [hy', coneTop] at h
        linarith
      rw [capPush_of_disc ((le_sqrt (by norm_num) (by positivity)).1 hT), sub_zero, ← h,
        max_self]
    · have : capPush x y w = 0 := by
        rw [capPush, if_neg (not_le.2 h), ← hy', div_self (sub_ne_zero.2 h.ne'), sub_self,
          max_self, mul_zero]
      rw [this, sub_zero, max_eq_right h.le]
  · have e : y = 383 / 16 := by linarith
    rw [e, max_eq_left (sub_le_self _ (capPush_nonneg _ _ _))]

end Canon.CraneYetter

end
