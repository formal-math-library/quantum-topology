/-
The exchange of two columns moves the ribbon of a staple onto that of a wider or narrower one.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.CrossMove.Cone
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.CrossMove.Layered
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Layout.Reversal

/-!
# Staples into the finger `1`

A staple that goes right into a column of the finger `1`, in the layer of that column, is carried
by the exchange of two columns onto the staple into the exchanged column: the time shifts by the
share of the push along the course.

## Main definitions

* `Canon.CraneYetter.Staple.EndsInColumn`: the staples considered.

## Main results

* `Canon.CraneYetter.exists_crossMove`: the exchange, keeping the cones;
* `Canon.CraneYetter.Staple.exists_shift_reverse`: the same for staples run backwards.
-/

open Set Real Function

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace Staple

/-- A staple that goes right, from left of the finger `1` into its column `m`, in the layer `l`. -/
structure EndsInColumn (S : Staple) (m : Fin 4) (l : ℝ) : Prop where
  right_eq : S.right = true
  start_le : S.start ≤ 1
  finish_eq : S.finish = 16 + (strandPlace m).1
  last_eq : S.last = (strandPlace m).2
  layer_eq : S.layer = l

variable {S : Staple} {m : Fin 4} {l : ℝ}

theorem EndsInColumn.width_eq (h : S.EndsInColumn m l) :
    S.width = 16 + (strandPlace m).1 - S.start := by
  rw [← h.finish_eq]; simp [finish, h.right_eq, sideSign]

theorem turnPrimitive_nonneg (x : ℝ) : 0 ≤ turnPrimitive x := by
  rcases le_total x 0 with h | h
  · rw [turnPrimitive_of_nonpos h]
  · simpa [turnPrimitive_of_nonpos le_rfl] using monotone_turnPrimitive h

theorem turnPrimitive_sub_id_le (x : ℝ) : x - turnPrimitive x ≤ 1 / 4 := by
  rcases le_total (1 / 2) x with h | h
  · rw [turnPrimitive_of_half_le h, turnLoss_eq]; linarith
  · have := antitone_turnPrimitive_sub h
    simp only [turnPrimitive_of_half_le le_rfl, turnLoss_eq] at this
    linarith

/-- Before the end of the first turn the staple is far left of the finger. -/
theorem EndsInColumn.posX_le (h : S.EndsInColumn m l) {t : ℝ} (ht : t ≤ S.depth + 1 / 2) :
    S.posX t ≤ 3 / 2 := by
  have := turnPrimitive_nonneg (t - S.depth - S.width)
  have := monotone_turnPrimitive (show t - S.depth ≤ 1 / 2 by linarith)
  rw [turnPrimitive_of_half_le le_rfl, turnLoss_eq] at this
  simp only [posX, h.right_eq, sideSign, cond_true, one_mul]
  linarith [h.start_le]

/-- After the first turn a staple into a column, by the time `s` since its last turn began. -/
theorem EndsInColumn.late (h : S.EndsInColumn m l) {t s : ℝ} (ht : S.depth + 1 / 2 ≤ t)
    (hs : s = t - S.depth - S.width) :
    S.posX t = 16 + (strandPlace m).1 + (s - 1 / 4 - turnPrimitive s) ∧
      S.posY t = 45 / 2 - S.depth - 1 / 4 + turnPrimitive s ∧
      S.posZ t = l + ((strandPlace m).2 - l) * smoothTransition (2 * (s - S.depth)) ∧
      S.velX t = 1 - smoothTransition (2 * s) ∧ S.velY t = smoothTransition (2 * s) := by
  have e1 : smoothTransition (2 * (t - S.depth)) = 1 :=
    smoothTransition.one_of_one_le (by linarith)
  have e2 : turnPrimitive (t - S.depth) = t - S.depth - 1 / 4 := by
    rw [turnPrimitive_of_half_le (by linarith), turnLoss_eq]
  have e3 : smoothTransition (2 * t) = 1 :=
    smoothTransition.one_of_one_le (by linarith [S.three_le_depth])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [posX, h.right_eq, sideSign, cond_true, one_mul, e2, ← hs]
    linarith [h.width_eq]
  · simp only [posY, e2, ← hs]; ring
  · simp only [posZ, e3, h.layer_eq, h.last_eq, S.length_eq]
    rw [show 2 * (t - (2 * S.depth + S.width + 1 / 2)) + 1 = 2 * (s - S.depth) by rw [hs]; ring]
    ring
  · simp [velX, turnIn, turnOut, e1, h.right_eq, sideSign, hs]
  · simp [velY, turnIn, turnOut, e1, hs]

theorem norm_of_vel {S' : Staple} {t t' : ℝ} (hx : S'.velX t' = S.velX t)
    (hy : S'.velY t' = S.velY t) : S'.normX t' = S.normX t ∧ S'.normY t' = S.normY t := by
  simp [normX, normY, speed, hx, hy]

/-- Where the last turn is done the staple rises, its real direction to the left. -/
theorem EndsInColumn.upright (h : S.EndsInColumn m l) {t : ℝ}
    (ht : S.depth + S.width + 1 / 2 ≤ t) (e : ℂ) :
    S.ribbon (t, e) = !₂[16 + ((strandPlace m).1 - tubeRadius * e.re),
      22 + (t - S.depth - S.width) - S.depth,
      l + ((strandPlace m).2 - l) * riseShare (22 + (t - S.depth - S.width) - S.depth) +
        tubeRadius * e.im] := by
  obtain ⟨ex, ey, ez, -, -⟩ := h.late (t := t) (by linarith [S.two_le_width]) rfl
  obtain ⟨vx, vy⟩ := S.velX_velY_of_ge ht
  rw [turnPrimitive_of_half_le (by linarith), turnLoss_eq] at ex ey
  have hr : riseShare (22 + (t - S.depth - S.width) - S.depth) =
      smoothTransition (2 * (t - S.depth - S.width - S.depth)) := by rw [riseShare]; ring_nf
  ext i
  fin_cases i <;> simp [ribbon, normX, normY, speed, vx, vy, ex, ey, ez, hr] <;> ring

theorem abs_tubeRadius_re {e : ℂ} (he : ‖e‖ ≤ 1) :
    |tubeRadius * e.re| ≤ 1 / 250 ∧ |tubeRadius * e.im| ≤ 1 / 250 := by
  simp only [tubeRadius, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 250)]
  exact ⟨mul_le_of_le_one_right (by norm_num) ((Complex.abs_re_le_norm e).trans he),
    mul_le_of_le_one_right (by norm_num) ((Complex.abs_im_le_norm e).trans he)⟩

/-- The ribbon of a staple into a column is low, far from the finger or in the columns. -/
theorem EndsInColumn.inColumns (h : S.EndsInColumn m l) (t : ℝ) {e : ℂ} (he : ‖e‖ ≤ 1) :
    InColumns (S.ribbon (t, e)) := by
  obtain ⟨r1, r2⟩ := abs_tubeRadius_re he
  have hd := S.three_le_depth
  have bnd : ∀ {n : ℝ}, |n| ≤ 1 → |tubeRadius * e.re * n| ≤ 1 / 250 := fun {n} hn => by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hn).trans r1
  rcases le_or_gt t (S.depth + 1 / 2) with ht | ht
  · refine .inr (.inl ?_)
    simp only [ribbon, Matrix.cons_val_zero]
    rw [abs_of_neg] <;> linarith [h.posX_le ht, (abs_le.1 (bnd (S.norm_abs_le t).1)).2]
  rcases le_or_gt (S.depth + S.width + 1 / 2) t with ht' | ht'
  · rw [h.upright ht']
    set y := 22 + (t - S.depth - S.width) - S.depth
    rcases le_or_gt y (45 / 2) with hy | hy
    · exact .inl (by simpa using hy)
    have hm : |(strandPlace m).1| ≤ 1 / 50 ∧ |(strandPlace m).2| ≤ 3 / 125 := by
      fin_cases m <;> norm_num [strandPlace]
    refine .inr (.inr ?_)
    simp only [Matrix.cons_val_zero, Matrix.cons_val, riseShare_of_ge hy.le]
    constructor
    · rw [add_sub_cancel_left]; linarith [abs_sub (strandPlace m).1 (tubeRadius * e.re)]
    · rw [mul_one, add_sub_cancel]; linarith [abs_add_le (strandPlace m).2 (tubeRadius * e.im)]
  · refine .inl ?_
    simp only [ribbon, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith [(S.posY_mem_band (by linarith) ht'.le).2,
      (abs_le.1 (bnd (S.norm_abs_le t).2)).2]

/-- **The exchange carries the ribbon of a staple onto that of the moved one.** -/
theorem EndsInColumn.exists_shift {p : Fin 3} {lay : Fin 4 → ℤ} {G : E ≃ₜ E}
    (hfix : ∀ w : E, 6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2| → G w = w)
    (hmove : ∀ (m : Fin 4) (a y b : ℝ), riseShare y = 0 ∨ |a| ≤ 1 / 250 → |b| ≤ 1 / 4 →
      G !₂[16 + ((strandPlace m).1 + a), y,
          (lay m : ℝ) + ((strandPlace m).2 - (lay m : ℝ)) * riseShare y + b] =
        !₂[16 + ((strandPlace m).1 + a +
            ((strandPlace (Equiv.swap p.castSucc p.succ m)).1 - (strandPlace m).1) *
              columnReach (strandPlace m).1 ((strandPlace m).1 + a) y), y,
          (lay m : ℝ) + ((strandPlace (Equiv.swap p.castSucc p.succ m)).2 - (lay m : ℝ)) *
            riseShare y + b])
    {S' : Staple} (h : S.EndsInColumn m ((lay m : ℝ)))
    (h' : S'.EndsInColumn (Equiv.swap p.castSucc p.succ m) ((lay m : ℝ)))
    (hs : S'.start = S.start) (hd : S'.depth = S.depth) (hf : S'.first = S.first) :
    ∃ σ : ℝ → ℝ, Surjective σ ∧
      ∀ t e, ‖e‖ ≤ 1 → G (S.ribbon (t, e)) = S'.ribbon (σ t, e) := by
  set l := (lay m : ℝ)
  set m' := Equiv.swap p.castSucc p.succ m
  set x := (strandPlace m).1
  set δ := (strandPlace m').1 - x
  set ρ : ℝ → ℝ := fun u => unitClamp ((u + 6 / 5) / (3 / 5))
  have hw : S'.width = S.width + δ := by rw [h'.width_eq, h.width_eq, hs]; ring
  have d3 := S.three_le_depth
  have w2 := S.two_le_width
  have hx : |x| ≤ 1 / 40 := (abs_strandPlace_le m).1
  have hδ : |δ| ≤ 1 / 20 := by
    linarith [abs_sub (strandPlace m').1 x, (abs_strandPlace_le m').1]
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  refine ⟨fun t => t + δ * ρ (S.posX t - 16), fun v => ?_, fun t e he => ?_⟩
  · have hc : Continuous fun t => t + δ * ρ (S.posX t - 16) := by
      have : Continuous S.posX := continuous_iff_continuousAt.2 fun t =>
        (S.hasDerivAt_posX t).continuousAt
      simp only [ρ]; fun_prop
    have hb : ∀ t, |δ * ρ (S.posX t - 16)| ≤ 1 := fun t => by
      rw [abs_mul]
      exact mul_le_one₀ (by linarith) (abs_nonneg _) (abs_unitClamp_le _)
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show v - 1 ≤ v + 1 by linarith) hc.continuousOn
      (show v ∈ Icc _ _ from ⟨by linarith [(abs_le.1 (hb (v - 1))).2],
        by linarith [(abs_le.1 (hb (v + 1))).1]⟩)
    exact ⟨t, ht⟩
  obtain ⟨r1, r2⟩ := abs_tubeRadius_re he
  rcases le_or_gt t (S.depth + 1 / 2) with ht | ht
  · have hfar : ρ (S.posX t - 16) = 0 :=
      unitClamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [h.posX_le ht])
        (by norm_num))
    simp only [hfar, mul_zero, add_zero]
    obtain ⟨δ1, δ2⟩ := abs_le.1 hδ
    have eq : S'.ribbon (t, e) = S.ribbon (t, e) := by
      have a := turnPrimitive_of_nonpos (show t - S.depth - S.width ≤ 0 by linarith)
      have a' := turnPrimitive_of_nonpos (show t - S.depth - S'.width ≤ 0 by linarith)
      have b := smoothTransition.zero_of_nonpos (show 2 * (t - S.depth - S.width) ≤ 0 by linarith)
      have b' := smoothTransition.zero_of_nonpos (show 2 * (t - S.depth - S'.width) ≤ 0 by linarith)
      have c := smoothTransition.zero_of_nonpos (show 2 * (t - S.length) + 1 ≤ 0 by
        rw [S.length_eq]; linarith)
      have c' := smoothTransition.zero_of_nonpos (show 2 * (t - S'.length) + 1 ≤ 0 by
        rw [S'.length_eq, hd]; linarith)
      simp [ribbon, posX, posY, posZ, normX, normY, speed, velX, velY, turnIn, turnOut, hd, hs, hf,
        h.right_eq, h'.right_eq, h.layer_eq, h'.layer_eq, a, a', b, b', c, c']
    rw [eq, hfix]
    refine .inl ?_
    simp only [ribbon, Matrix.cons_val_zero]
    have : |tubeRadius * e.re * S.normX t| ≤ 1 / 250 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (S.norm_abs_le t).1).trans r1
    rw [abs_of_neg] <;> linarith [h.posX_le ht, (abs_le.1 this).2]
  -- the course and the last turn
  set s := t - S.depth - S.width with hsdef
  obtain ⟨ex, ey, ez, evx, evy⟩ := h.late ht.le hsdef
  set g := s - 1 / 4 - turnPrimitive s
  have hu : S.posX t - 16 = x + g := by rw [ex]; ring
  simp only [hu]
  set s' := s + δ * (ρ (x + g) - 1)
  have hcases : ρ (x + g) = 1 ∨ s ≤ -(1 / 4) := by
    refine or_iff_not_imp_right.2 fun c => unitClamp_of_one_le ?_
    rw [one_le_div (by norm_num)]
    simp only [g]
    rcases le_total s 0 with c' | c'
    · linarith [turnPrimitive_of_nonpos c']
    · have := antitone_turnPrimitive_sub c'
      simp only [turnPrimitive_of_nonpos le_rfl] at this
      linarith
  have key : g + δ * ρ (x + g) = δ + (s' - 1 / 4 - turnPrimitive s') ∧
      turnPrimitive s' = turnPrimitive s ∧
      smoothTransition (2 * (s' - S.depth)) = smoothTransition (2 * (s - S.depth)) ∧
      smoothTransition (2 * s') = smoothTransition (2 * s) := by
    rcases hcases with c | c
    · have : s' = s := by simp [s', c]
      rw [this, c]
      exact ⟨by simp only [g]; ring, rfl, rfl, rfl⟩
    · have hsm : s' ≤ 0 := by
        have : |δ * (ρ (x + g) - 1)| ≤ 1 / 20 := by
          rw [abs_mul]
          refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans hδ
          have := unitClamp_mem ((x + g + 6 / 5) / (3 / 5))
          simp only [ρ]
          rw [abs_le]; constructor <;> linarith [this.1, this.2]
        linarith [(abs_le.1 this).2]
      have a := turnPrimitive_of_nonpos hsm
      have a' := turnPrimitive_of_nonpos (show s ≤ 0 by linarith)
      refine ⟨by rw [a]; simp only [g, a', s']; ring, by rw [a, a'], ?_, ?_⟩ <;>
        rw [smoothTransition.zero_of_nonpos (by linarith),
          smoothTransition.zero_of_nonpos (by linarith)]
  obtain ⟨ex', ey', ez', evx', evy'⟩ := h'.late (t := t + δ * ρ (x + g)) (s := s')
    (by
      rw [hd]
      have hwide : 14 ≤ S.width := by
        linarith [h.width_eq, h.start_le, show (strandPlace m).1 = x from rfl]
      rcases le_or_gt s (-(3 / 2)) with c | c
      · have : ρ (x + g) = 0 := unitClamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by
          simp only [g]; linarith [turnPrimitive_nonneg s]) (by norm_num))
        rw [this]; linarith
      · have : |δ * ρ (x + g)| ≤ 1 / 20 := by
          rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_unitClamp_le _)).trans hδ
        linarith [(abs_le.1 this).1])
    (by rw [hd, hw]; simp only [s', s]; ring)
  rw [key.2.1] at ey'
  rw [hd, key.2.2.1] at ez'
  rw [key.2.2.2, ← evx] at evx'
  rw [key.2.2.2, ← evy] at evy'
  obtain ⟨en, en'⟩ := norm_of_vel evx' evy'
  set a := g + tubeRadius * e.re * S.normX t
  set y := S.posY t + tubeRadius * e.re * S.normY t
  have hn := S.norm_abs_le t
  have bn : |tubeRadius * e.re * S.normX t| ≤ 1 / 250 ∧
      |tubeRadius * e.re * S.normY t| ≤ 1 / 250 := by
    constructor <;> rw [abs_mul] <;>
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans r1
    exacts [hn.1, hn.2]
  have main : riseShare y = smoothTransition (2 * (s - S.depth)) ∧
      (riseShare y = 0 ∨ |a| ≤ 1 / 250) ∧ columnReach x (x + a) y = ρ (x + g) := by
    rcases le_or_gt (1 / 2) s with c | c
    · obtain ⟨vx, vy⟩ := S.velX_velY_of_ge (t := t) (by linarith)
      have hg : g = 0 := by simp only [g]; rw [turnPrimitive_of_half_le c, turnLoss_eq]; ring
      have hy : y = 22 + s - S.depth := by
        simp only [y, ey, normY, vx, zero_div, mul_zero, add_zero,
          turnPrimitive_of_half_le c, turnLoss_eq]
        ring
      have ha : |a| ≤ 1 / 250 := by simpa [a, hg] using bn.1
      refine ⟨by rw [riseShare, hy]; ring_nf, .inr ha, ?_⟩
      rw [columnReach_near hx (by rwa [add_sub_cancel_left]), hcases.resolve_right (by linarith)]
    · have hy : y ≤ 41 / 2 := by
        have := monotone_turnPrimitive c.le
        rw [turnPrimitive_of_half_le le_rfl, turnLoss_eq] at this
        simp only [y, ey]
        linarith [(abs_le.1 bn.2).2]
      have hg : g ≤ 0 := by simp only [g]; linarith [turnPrimitive_sub_id_le s]
      refine ⟨?_, .inl (riseShare_of_le (by linarith)), ?_⟩
      · rw [riseShare_of_le (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
      rw [columnReach_low hy (by simp only [a]; linarith [(abs_le.1 bn.1).2])]
      rcases le_or_gt s 0 with c' | c'
      · have : S.normX t = 0 := by
          simp [normX, evy, smoothTransition.zero_of_nonpos (show 2 * s ≤ 0 by linarith)]
        simp [a, this, ρ]
      · have := antitone_turnPrimitive_sub c'.le
        simp only [turnPrimitive_of_nonpos le_rfl] at this
        rw [hcases.resolve_right (by linarith), unitClamp_of_one_le]
        rw [one_le_div (by norm_num)]
        simp only [a, g]
        linarith [(abs_le.1 bn.1).1, monotone_turnPrimitive c.le,
          turnPrimitive_of_half_le (le_refl (1 / 2 : ℝ)),
          turnLoss_eq]
  obtain ⟨hrise, hsmall, hreach⟩ := main
  have hmv := hmove m a y (tubeRadius * e.im) hsmall (r2.trans (by norm_num))
  rw [show (strandPlace (Equiv.swap p.castSucc p.succ m)).1 - (strandPlace m).1 = δ from rfl,
    hreach, hrise] at hmv
  refine Eq.trans (congrArg G ?_) (hmv.trans ?_)
  · ext i; fin_cases i <;> simp [ribbon, ez, a, y, ex, l]
    ring
  · ext i; fin_cases i <;> simp [ribbon, ez', ex', ey', en, en', a, y, ey, hd, l, m']
    linarith [key.1]

/-- The ribbon of the staple run backwards. -/
theorem ribbon_reverse (S : Staple) (t : ℝ) (e : ℂ) :
    S.reverse.ribbon (t, e) = S.ribbon (S.length - t, ⟨-e.re, e.im⟩) := by
  have hp := fun u => S.point_reverse u
  have e0 : ∀ u, S.reverse.posX u = S.posX (S.length - u) := fun u => by
    simpa [point] using congrArg (fun v : E => v 0) (hp u)
  have e1 : ∀ u, S.reverse.posY u = S.posY (S.length - u) := fun u => by
    simpa [point] using congrArg (fun v : E => v 1) (hp u)
  have e2 : S.reverse.posZ t = S.posZ (S.length - t) := by
    simpa [point] using congrArg (fun v : E => v 2) (hp t)
  have v0 : S.reverse.velX t = -S.velX (S.length - t) :=
    (funext e0 ▸ S.reverse.hasDerivAt_posX t).unique
      (by simpa [Function.comp_def] using
        (S.hasDerivAt_posX _).comp t ((hasDerivAt_id t).const_sub S.length))
  have v1 : S.reverse.velY t = -S.velY (S.length - t) :=
    (funext e1 ▸ S.reverse.hasDerivAt_posY t).unique
      (by simpa [Function.comp_def] using
        (S.hasDerivAt_posY _).comp t ((hasDerivAt_id t).const_sub S.length))
  simp [ribbon, normX, normY, speed, e0, e1, e2, v0, v1, neg_div]

/-- A shift between two staples gives one between them run backwards. -/
theorem exists_shift_reverse {S S' : Staple} {R : E → E → Prop}
    (h : ∃ σ : ℝ → ℝ, Surjective σ ∧
      ∀ t e, ‖e‖ ≤ 1 → R (S.ribbon (t, e)) (S'.ribbon (σ t, e))) :
    ∃ σ : ℝ → ℝ, Surjective σ ∧
      ∀ t e, ‖e‖ ≤ 1 → R (S.reverse.ribbon (t, e)) (S'.reverse.ribbon (σ t, e)) := by
  obtain ⟨σ, hσ, h⟩ := h
  refine ⟨fun t => S'.length - σ (S.length - t), fun v => ?_, fun t e he => ?_⟩
  · obtain ⟨u, hu⟩ := hσ (S'.length - v)
    exact ⟨S.length - u, by simp [hu]⟩
  · rw [ribbon_reverse, ribbon_reverse, sub_sub_cancel]
    refine h _ _ ?_
    rwa [show (⟨-e.re, e.im⟩ : ℂ) = -(starRingEnd ℂ) e from Complex.ext (by simp) (by simp),
      norm_neg, Complex.norm_conj]

end Staple

/-- **The exchange of two columns at the finger `1`**: a motion that keeps the cones, with what
it does to staples into the columns; at the bottoms of the cones it is the end of a motion that
translates the discs of the strands along their places. -/
theorem exists_crossMove {p : Fin 3} {lay : Fin 4 → ℤ} (hp : IsSplitPair p lay) :
    ∃ G : E ≃ₜ E, (∀ w, G w 1 = w 1) ∧
      (∀ w : E, 6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2| ∨ 24 ≤ w 1 → G w = w) ∧
      (∀ w : E, 383 / 16 < w 1 → w ∉ modelCone 1 → G w = w) ∧
      (∀ k, G '' modelCone k = modelCone k ∧ G '' modelConeBoundary k = modelConeBoundary k) ∧
      (∀ (m : Fin 4) (a b : ℝ), |a| ≤ 1 / 250 → |b| ≤ 1 / 250 →
        G !₂[16 + ((strandPlace m).1 + a), 383 / 16, (strandPlace m).2 + b] =
          !₂[16 + ((strandPlace (Equiv.swap p.castSucc p.succ m)).1 + a), 383 / 16,
            (strandPlace (Equiv.swap p.castSucc p.succ m)).2 + b]) ∧
      (∀ (S S' : Staple) (m : Fin 4), S.EndsInColumn m ((lay m : ℝ)) →
        S'.EndsInColumn (Equiv.swap p.castSucc p.succ m) ((lay m : ℝ)) →
        S'.start = S.start → S'.depth = S.depth → S'.first = S.first →
        ∃ σ : ℝ → ℝ, Surjective σ ∧ ∀ t e, ‖e‖ ≤ 1 →
          S'.ribbon (σ t, e) 1 = S.ribbon (t, e) 1 ∧
            (S.ribbon (t, e) 1 ≤ 383 / 16 → G (S.ribbon (t, e)) = S'.ribbon (σ t, e))) ∧
      ∃ Φ : ℝ → E ≃ₜ E, (Continuous fun q : ℝ × E => Φ q.1 q.2) ∧ (∀ w, Φ 0 w = w) ∧
        (∀ t w, Φ t w 1 = w 1) ∧
        (∀ t, ∀ w : E, 6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2| → Φ t w = w) ∧
        (∀ w : E, w 1 ≤ 383 / 16 → Φ 1 w = G w) ∧
        ∀ (m : Fin 4) (t a b : ℝ), |a| ≤ 1 / 250 → |b| ≤ 1 / 250 →
          Φ t !₂[16 + ((strandPlace m).1 + a), 383 / 16, (strandPlace m).2 + b] =
            !₂[16 + ((exchangePlace p lay m (unitClamp (2 * t))).1 + a), 383 / 16,
              (exchangePlace p lay m (unitClamp (2 * t))).2 + b] := by
  obtain ⟨F, hFc, hF0, hFy, hFfix, hFplace, hmove⟩ := exists_layeredMove hp
  obtain ⟨G, hGy, hGfix, hGout, hcone, hagree, Φ, hΦc, hΦ0, hΦy, hΦfix, hΦ1, hΦF⟩ :=
    exists_coneFixedMove hFc hF0 hFy hFfix
  set G₀ := F 1
  have hy := hFy 1
  have hfix := hFfix 1
  have col : ∀ (n : Fin 4) {a b : ℝ}, |a| ≤ 1 / 250 → |b| ≤ 1 / 250 → InColumns
      !₂[16 + ((strandPlace n).1 + a), 383 / 16, (strandPlace n).2 + b] := fun n a b ha hb => by
    have hn : |(strandPlace n).1| ≤ 1 / 50 ∧ |(strandPlace n).2| ≤ 3 / 125 := by
      fin_cases n <;> norm_num [strandPlace]
    refine .inr (.inr ?_)
    simp only [Matrix.cons_val_zero, Matrix.cons_val, add_sub_cancel_left]
    constructor <;>
      linarith [abs_add_le (strandPlace n).1 a, abs_add_le (strandPlace n).2 b]
  refine ⟨G, hGy, hGfix, hGout, hcone, fun m a b ha hb => ?_,
    fun S S' m h h' hs hd hf => ?_, Φ, hΦc, hΦ0, hΦy, hΦfix, hΦ1, fun m t a b ha hb => ?_⟩
  · set m' := Equiv.swap p.castSucc p.succ m
    have e := hmove m a (383 / 16) b (.inr ha) (hb.trans (by norm_num))
    rw [riseShare_of_ge (by norm_num), columnReach_near (abs_strandPlace_le m).1
      (by rwa [add_sub_cancel_left])] at e
    simp only [mul_one, add_sub_cancel, show ∀ u v w : ℝ, u + v + (w - u) = w + v from
      fun u v w => by ring] at e
    rw [hagree _ (by simp) (col m ha hb) (e ▸ col m' ha hb), e]
  · obtain ⟨σ, hσ, hmv⟩ := h.exists_shift hfix hmove h' hs hd hf
    refine ⟨σ, hσ, fun t e he => ⟨by rw [← hmv t e he, hy], fun hle => ?_⟩⟩
    rw [hagree _ hle (h.inColumns t he) ?_, hmv t e he]
    rw [hmv t e he]
    exact h'.inColumns _ he
  · set m' := Equiv.swap p.castSucc p.succ m
    have hend : G₀ !₂[16 + ((strandPlace m).1 + a), 383 / 16, (strandPlace m).2 + b] =
        !₂[16 + ((strandPlace m').1 + a), 383 / 16, (strandPlace m').2 + b] := by
      rw [hFplace m 1 a (383 / 16) b (by norm_num) ha hb]
      simp [exchangePlace, m', unitClamp_of_one_le, show (1 : ℝ) ≤ 3 - 1 by norm_num,
        show (1 : ℝ) ≤ 3 - 2 by norm_num]
    rw [hΦF t _ (col m ha hb) (hend ▸ col m' ha hb)
      (by simp only [Matrix.cons_val_zero, add_sub_cancel_left]
          linarith [abs_add_le (strandPlace m).1 a, (abs_strandPlace_le m).1]),
      hFplace m _ a (383 / 16) b (by norm_num) ha hb]

end Canon.CraneYetter

end
