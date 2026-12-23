/-
The zones of the arms, and their disjointness.
-/
import Canon.Lemmas.FiniteTypeFoundations.Realisation.YMap

/-!
# Zones

Beyond the chord an arm stands over the band of its node below height `2`, stays in a narrow
column up to the height at which it sets off, and is off the row afterwards.  Arms whose leaves
are at heights far apart do not meet, nor do the two arms of an edge, whose leaves are linked.

## Main results

* `FiniteTypeFoundations.Unfolding.inZone_yMap`: the points of an arm are in its zone.
* `FiniteTypeFoundations.Unfolding.InHigh.bounds`: the upper zone is off the row.
* `FiniteTypeFoundations.Unfolding.not_inZone_both`: different arms have disjoint zones.
* `FiniteTypeFoundations.Unfolding.not_inZone_of_mem_linkBox`: only the arms of an edge enter the
  box of its leaves.
-/

open Set

noncomputable section

namespace FiniteTypeFoundations.Unfolding

open Clasper.ThetaRealisation
  (slotCoord slotDir_mul_slotCoord slotCoord_slotDir_mul slotCoord_re_le)

variable {g f : ℕ}

/-- The upper zone of an arm: the riser under way, and the band and the leaf at the top. -/
def InHigh (N : ℂ) (s : ℝ) (k : Fin 3) (G : Goal) (x : ℝ × ℂ) : Prop :=
  (G.height - G.lead + 10 < x.1 ∧ x.1 ≤ G.height ∧
    ∃ ρ, IsRiserOffset ρ ∧ x.2 = riserSpot (route N s k G) x.1 ρ) ∨
  ∃ u, (IsLeafOffset u ∨ IsBandOffset u) ∧ 103 / 50 ≤ u.re + 26 / 5 ∧
    x.1 = G.height + G.thick * u.im * Real.sin (tiltAngle G.tilt (u.re + 26 / 5)) ∧
    x.2 = G.spot u

/-- The zone of the arm at slot `k` of the node at `N` of size `s` with the goal `G`. -/
def InZone (N : ℂ) (s : ℝ) (k : Fin 3) (G : Goal) (x : ℝ × ℂ) : Prop :=
  (0 < x.1 ∧ x.1 < 2 ∧ ∃ q : ℂ, 2 < q.re ∧ q.re ≤ 103 / 50 ∧ |q.im| ≤ 21 / 10 ∧
    x.2 = N + (s : ℂ) * (Complex.I * Clasper.slotDir k * q)) ∨
  (2 ≤ x.1 ∧ x.1 ≤ G.height - G.lead + 10 ∧ |x.2.re - (rowPoint N s k).re| ≤ s * (211 / 2000) ∧
    |x.2.im + 1| ≤ 1 / 10 + s * 3 ∧
    (3 ≤ x.1 → x.1 ≤ G.height - G.lead → |x.2.im + 1| ≤ s * (211 / 2000))) ∨
  InHigh N s k G x

variable {N N' : ℂ} {s : ℝ} {k k' : Fin 3} {G G' : Goal}

theorem inZone_yMap {Gs : Fin 3 → Goal} (hG : (Gs k).Fits g f) (hs : 0 < s) (hN : N.im = -1)
    {p : ℝ × ℂ} (hp0 : p.1 = 0) (hp : p ∈ slotPart k)
    (ha : IsArmPoint (Gs k).turn (slotCoord k p.2)) :
    InZone N s k (Gs k) (yMap N s Gs p) := by
  rw [yMap_of_mem_slotPart hp, hp0]
  set q := slotCoord k p.2
  set u := squeezeLeaf (Gs k).turn q - (26 / 5 : ℝ) with hu
  have hre : u.re + 26 / 5 = (squeezeLeaf (Gs k).turn q).re := by simp [hu]
  have hkind : IsLeafOffset u ∨ IsBandOffset u := ha.2.2.symm.imp (·.1) (·.1)
  rcases le_or_gt (103 / 50) (u.re + 26 / 5) with hx | hx
  · rw [route_map_outer hG hu hkind hx]
    exact .inr (.inr (.inr ⟨u, hkind, hx, rfl, rfl⟩))
  rw [route_map_riser hu hx.le]
  have hx2 : 2 < u.re + 26 / 5 := hre ▸ ha.2.1
  have him : |u.im| ≤ 21 / 10 := (offset_bounds hkind).1
  set x := u.re + 26 / 5
  set z := riser (Gs k).height x with hz
  have hH : 0 < (Gs k).height := lt_of_lt_of_le (by norm_num) hG.height_ge
  have hz0 : 0 < z := mul_pos hH (Real.smoothTransition.pos_of_pos (by linarith))
  have hzH : z ≤ (Gs k).height := mul_le_of_le_one_right hH.le (Real.smoothTransition.le_one _)
  set ρ := u + ((26 / 5 - 203 / 100 : ℝ) : ℂ) with hρdef
  have hρre : ρ.re = x - 203 / 100 := by
    simp [hρdef, x]
    ring
  have hρim : ρ.im = u.im := by simp [hρdef]
  have hρ : IsRiserOffset ρ := ⟨abs_le.2 ⟨by linarith, by linarith⟩, hρim ▸ him⟩
  rcases lt_or_ge z 2 with h2 | h2
  · obtain ⟨τ, ⟨t0, t1⟩, e⟩ := route_low (N := N) (s := s) (k := k) (ρ := ρ) hG h2
    refine .inl ⟨hz0, h2, ((203 / 100 : ℝ) : ℂ) + (τ : ℂ) * ρ, ?_, ?_, ?_, e⟩
    · simp [hρre]
      nlinarith
    · simp [hρre]
      nlinarith
    · simp [hρim, abs_mul]
      rw [abs_of_pos (by linarith : (0 : ℝ) < τ)]
      nlinarith [abs_nonneg u.im]
  rcases le_or_gt z ((Gs k).height - (Gs k).lead + 10) with hB | hB
  · exact .inr (.inl ⟨h2, hB, route_column hG hs hN h2 hB hρ⟩)
  · exact .inr (.inr (.inl ⟨hB, hzH, ρ, hρ, rfl⟩))

/-- The upper zone is in the domain, off the row on the side of the goal, near the top. -/
theorem InHigh.bounds {x : ℝ × ℂ} (h : InHigh N s k G x) (hG : G.Fits g f) (hs : 0 < s)
    (hN : |N.re| + 3 * s < 1) (hs' : s ≤ 1 / 20) :
    G.height - G.lead + 10 < x.1 ∧ x.1 ≤ G.height + 21 / 100 ∧ x.2 ∈ unfoldDomain g f ∧
      9 / 100 ≤ G.side * (x.2.im + 1) ∧ 9 / 100 ≤ |x.2.im + 1| := by
  have key : ∀ {y : ℝ}, 9 / 100 ≤ G.side * y → 9 / 100 ≤ |y| := fun {y} hy => by
    rcases hG.side_sq with e | e <;> rw [e] at hy <;> linarith [le_abs_self y, neg_le_abs y]
  rcases h with ⟨h1, h2, ρ, hρ, e⟩ | ⟨u, hu, hx, e1, e2⟩
  · obtain ⟨a, b⟩ := route_moved_clear (k := k) hG hs hN hs' h1.le hρ
    rw [← e] at a b
    exact ⟨h1, by linarith, freeBox_subset a, b, key b⟩
  · have hsm := hG.abs_lift_le hu
    rw [abs_le] at hsm
    obtain ⟨a, b⟩ := hG.clear u hu
    rw [← e2] at a b
    have := hG.lead_mem.1
    exact ⟨by linarith, by linarith, a, by linarith, key (by linarith)⟩

/-- Two arms leave two nodes far apart, or one node at two slots. -/
def DifferentPorts (N N' : ℂ) (s : ℝ) (k k' : Fin 3) : Prop :=
  (N = N' ∧ k ≠ k') ∨ 20 * s ≤ |N.re - N'.re|

theorem DifferentPorts.symm (h : DifferentPorts N N' s k k') : DifferentPorts N' N s k' k :=
  h.imp (fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩) fun h => by rwa [abs_sub_comm]

theorem rowPoint_re (N : ℂ) (s : ℝ) (k : Fin 3) :
    (rowPoint N s k).re = N.re + s * (203 / 100 * -(Clasper.slotDir k).im) := by
  simp [rowPoint, startPoint]

/-- Different ports have points of the row well apart. -/
theorem rowPoint_apart (h : DifferentPorts N N' s k k') (hs : 0 < s) :
    s * (17 / 10) ≤ |(rowPoint N s k).re - (rowPoint N' s k').re| := by
  rw [rowPoint_re, rowPoint_re]
  have hb : ∀ j, |(Clasper.slotDir j).im| ≤ 1 := fun j =>
    (Complex.abs_im_le_norm _).trans (Clasper.norm_slotDir j).le
  rcases h with ⟨rfl, hk⟩ | h
  · rw [show N.re + s * (203 / 100 * -(Clasper.slotDir k).im) -
        (N.re + s * (203 / 100 * -(Clasper.slotDir k').im)) =
      s * (203 / 100 * ((Clasper.slotDir k').im - (Clasper.slotDir k).im)) by ring,
      abs_mul, abs_of_pos hs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 203 / 100)]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    have hd : 85 / 100 ≤ |(Clasper.slotDir k').im - (Clasper.slotDir k).im| := by
      have h3 : (17 / 10 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt] <;> norm_num
      rw [Clasper.slotDir_eq_cases k, Clasper.slotDir_eq_cases k']
      fin_cases k <;> fin_cases k' <;> simp at hk ⊢ <;> rw [le_abs] <;>
        first
          | (left; linarith)
          | (right; linarith)
    nlinarith
  · have e1 : |s * (203 / 100 * -(Clasper.slotDir k).im)| ≤ s * (203 / 100) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hs, abs_of_pos (by norm_num : (0 : ℝ) < 203 / 100)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by norm_num) (hb k)) hs.le
    have e2 : |s * (203 / 100 * -(Clasper.slotDir k').im)| ≤ s * (203 / 100) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hs, abs_of_pos (by norm_num : (0 : ℝ) < 203 / 100)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by norm_num) (hb k')) hs.le
    rw [abs_le] at e1 e2
    rcases abs_cases (N.re - N'.re) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)

/-- The zones of two halves of one edge are disjoint. -/
theorem not_inZone_partners {H : ℝ} (hH : 100 ≤ H) (hp : DifferentPorts N N' s k k') (hs : 0 < s)
    (hs' : s ≤ 1 / 20) (hN : |N.re| + 3 * s < 1) (hN' : |N'.re| + 3 * s < 1) {x : ℝ × ℂ}
    (h1 : 2 ≤ x.1) (h : InZone N s k (firstGoal H) x) (h' : InZone N' s k' (secondGoal H) x) :
    False := by
  have hfa : (firstGoal H).Fits 0 0 := fits_firstGoal hH
  have hfb : (secondGoal H).Fits 0 0 := fits_secondGoal hH
  -- from height `H - 70` on the first half is parked
  have hpark : InHigh N s k (firstGoal H) x → H - 70 ≤ x.1 → ∃ u,
      (IsLeafOffset u ∨ IsBandOffset u) ∧ x.2 = (firstGoal H).spot u ∧
      (u.re ≤ -(313 / 100) ∨
        x.1 = H + u.im * Real.sin (tiltAngle (Real.pi / 2) (u.re + 26 / 5)) / 20) := by
    rintro (⟨h2, h3, ρ, hρ, e⟩ | ⟨u, hu, hx, e1, e2⟩) h70
    · obtain ⟨τ, -, hτ, e'⟩ := route_moved (N := N) (s := s) (k := k) hfa h2.le hρ
      rw [e', hτ (by simp [firstGoal]; linarith), sub_self, zero_smul, one_smul, zero_add] at e
      exact ⟨_, .inr hρ.isBandOffset.1, e, .inl hρ.isBandOffset.2⟩
    · refine ⟨u, hu, e2, .inr ?_⟩
      rw [e1]
      simp only [firstGoal]
      ring
  have him : ∀ {u : ℂ}, IsLeafOffset u ∨ IsBandOffset u → x.2 = (firstGoal H).spot u →
      -(101 / 200) ≤ x.2.im := fun {u} hu e => by
    have := abs_le.1 (abs_offset_le hu (tiltAngle (Real.pi / 2) (u.re + 26 / 5))).1
    rw [e, firstGoal_spot]
    dsimp only
    linarith
  rcases h with ⟨-, h2, -⟩ | hc | hh
  · linarith
  · rcases h' with ⟨-, h2, -⟩ | hc' | hh'
    · linarith
    · have ha := rowPoint_apart hp hs
      have := abs_sub_le (rowPoint N s k).re x.2.re (rowPoint N' s k').re
      rw [abs_sub_comm (rowPoint N s k).re x.2.re] at this
      linarith [hc.2.2.1, hc'.2.2.1]
    · have := (hh'.bounds hfb hs hN' hs').1
      simp [firstGoal] at hc
      simp [secondGoal] at this
      linarith [hc.2.1]
  obtain ⟨hz, -, -, hside, -⟩ := hh.bounds hfa hs hN hs'
  simp [firstGoal] at hz hside
  rcases h' with ⟨-, h2, -⟩ | hc' | hh'
  · linarith
  · rcases le_or_gt x.1 (H - 40) with hlt | hgt
    · have := abs_le.1 (hc'.2.2.2.2 (by linarith) (by simp [secondGoal]; linarith))
      linarith [this.2, mul_le_mul_of_nonneg_right hs' (by norm_num : (0 : ℝ) ≤ 211 / 2000)]
    · obtain ⟨u, hu, ex, -⟩ := hpark hh (by linarith)
      linarith [(abs_le.1 hc'.2.2.2.1).2, him hu ex]
  have hz' := (hh'.bounds hfb hs hN' hs').1
  simp [secondGoal] at hz'
  obtain ⟨u, hu, ex, hkind⟩ := hpark hh (by linarith)
  have him := him hu ex
  rcases hh' with ⟨h2, h3, ρ, hρ, e⟩ | ⟨v, hv, hx, e1, e2⟩
  · -- the second riser stays below
    obtain ⟨τ, ⟨t0, t1⟩, -, e'⟩ := route_moved (N := N') (s := s) (k := k') hfb h2.le hρ
    rw [e'] at e
    have hn : ‖((s / 20 : ℝ) : ℂ) * (Complex.exp ((secondGoal H).heading * Complex.I) * ρ)‖ ≤
        s / 20 * (211 / 100) := by
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hρ.norm_le (by positivity)
    have hstart := abs_le.1 ((Complex.abs_im_le_norm _).trans hn)
    have e3 := congrArg Complex.im e
    rw [secondGoal_spot] at e3
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at e3
    have hr := abs_le.1 hρ.1
    simp [secondGoal, rowPoint] at e3 hstart
    nlinarith
  -- a point that is not yet tilted is too far out for the other half
  rw [secondGoal_spot] at e2
  rw [firstGoal_spot] at ex
  have eX := congrArg Complex.re (ex.symm.trans e2)
  have eY := congrArg Complex.im (ex.symm.trans e2)
  dsimp only at eX eY
  have hbu := abs_le.1 (abs_offset_le hu (tiltAngle (Real.pi / 2) (u.re + 26 / 5))).1
  have hbv := abs_le.1 (abs_offset_le hv (tiltAngle (Real.pi / 2) (v.re + 26 / 5))).1
  have hfull : ∀ w : ℂ, -(21 / 10) ≤ w.re → tiltAngle (Real.pi / 2) (w.re + 26 / 5) =
      Real.pi / 2 := fun w hw => by
    rw [tiltAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  rw [hfull v (by linarith), Real.cos_pi_div_two] at eX
  rw [hfull u (by linarith), Real.cos_pi_div_two] at eY
  have hu0 : u.re = 0 := by linarith
  have hv0 : v.re = 0 := by linarith
  have hring : ∀ w : ℂ, w.re = 0 → IsLeafOffset w ∨ IsBandOffset w →
      9 / 10 ≤ |w.im| ∧ |w.im| ≤ 69 / 50 := fun w hw h => by
    have e : ‖w‖ = |w.im| := by
      rw [← Complex.re_add_im w, hw, Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs]
      simp
    rw [← e]
    exact h.resolve_right fun hb => by linarith [hb.1]
  obtain ⟨a1, a2⟩ := hring u hu0 hu
  obtain ⟨b1, b2⟩ := hring v hv0 hv
  have e3 := hkind.resolve_left (by linarith)
  rw [hfull u (by linarith), Real.sin_pi_div_two] at e3
  simp only [secondGoal, hfull v (by linarith), Real.sin_pi_div_two] at e1
  rcases abs_cases u.im with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] at a1 a2 <;>
    rcases abs_cases v.im with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [b] at b1 b2 <;> linarith

/-- The relation between the goals of two different ports: heights far apart, or the two halves
of one edge. -/
def GoalsApart (G G' : Goal) : Prop :=
  100 ≤ |G.height - G'.height| ∨
    ∃ H, 100 ≤ H ∧ (G = firstGoal H ∧ G' = secondGoal H ∨ G = secondGoal H ∧ G' = firstGoal H)

theorem GoalsApart.symm (h : GoalsApart G G') : GoalsApart G' G :=
  h.imp (fun h => by rwa [abs_sub_comm])
    fun ⟨H, h, h'⟩ => ⟨H, h, h'.symm.imp (fun a => ⟨a.2, a.1⟩) fun a => ⟨a.2, a.1⟩⟩

/-- **Different arms have disjoint zones.** -/
theorem not_inZone_both (hG : G.Fits g f) (hG' : G'.Fits g f) (hp : DifferentPorts N N' s k k')
    (hap : GoalsApart G G') (hs : 0 < s) (hs' : s ≤ 1 / 20) (hN : |N.re| + 3 * s < 1)
    (hN' : |N'.re| + 3 * s < 1) {x : ℝ × ℂ} (h : InZone N s k G x) (h' : InZone N' s k' G' x) :
    False := by
  have hlow : x.1 < 2 → False := fun h2 => by
    rcases h with ⟨-, -, q, q1, q2, q3, e⟩ | h | h
    · rcases h' with ⟨-, -, q', q1', q2', q3', e'⟩ | h' | h'
      · rw [e] at e'
        rcases hp with ⟨rfl, hk⟩ | hfar
        · have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
          have e2 := mul_left_cancel₀ hs0 (add_left_cancel e')
          rw [mul_assoc, mul_assoc] at e2
          have e3 : Clasper.slotDir k * q = Clasper.slotDir k' * q' :=
            mul_left_cancel₀ Complex.I_ne_zero e2
          have := slotCoord_re_le hk q
          rw [e3, slotCoord_slotDir_mul] at this
          linarith
        · have hb : ∀ (j : Fin 3) (w : ℂ), 2 < w.re → w.re ≤ 103 / 50 → |w.im| ≤ 21 / 10 →
              |((s : ℂ) * (Complex.I * Clasper.slotDir j * w)).re| ≤ s * 5 :=
            fun j w a b c => by
              refine (Complex.abs_re_le_norm _).trans ?_
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Clasper.norm_slotDir, one_mul,
                one_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
              refine mul_le_mul_of_nonneg_left ((Complex.norm_le_abs_re_add_abs_im w).trans ?_)
                  hs.le
              rw [abs_of_pos (by linarith : (0 : ℝ) < w.re)]
              linarith
          have e4 := congrArg Complex.re e'
          simp only [Complex.add_re] at e4
          have := abs_le.1 (hb k q q1 q2 q3)
          have := abs_le.1 (hb k' q' q1' q2' q3')
          rcases abs_cases (N.re - N'.re) with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] at hfar <;> linarith
      · linarith [h'.1]
      · linarith [(h'.bounds hG' hs hN' hs').1, four_le_start hG']
    · linarith [h.1]
    · linarith [(h.bounds hG hs hN hs').1, four_le_start hG]
  rcases lt_or_ge x.1 2 with h2 | h2
  · exact hlow h2
  rcases hap with hfar | ⟨H, hH, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  rotate_left
  · exact not_inZone_partners hH hp hs hs' hN hN' h2 h h'
  · exact not_inZone_partners hH hp.symm hs hs' hN' hN h2 h' h
  -- heights far apart
  have hmixed : ∀ {M M' : ℂ} {j j' : Fin 3} {K K' : Goal}, K.Fits g f → K'.Fits g f →
      |M'.re| + 3 * s < 1 → 100 ≤ |K.height - K'.height| →
      (2 ≤ x.1 ∧ x.1 ≤ K.height - K.lead + 10 ∧ |x.2.re - (rowPoint M s j).re| ≤ s * (211 / 2000) ∧
        |x.2.im + 1| ≤ 1 / 10 + s * 3 ∧
        (3 ≤ x.1 → x.1 ≤ K.height - K.lead → |x.2.im + 1| ≤ s * (211 / 2000))) →
      InHigh M' s j' K' x → False := by
    intro M M' j j' K K' hK hK' hM' hd hc hh
    obtain ⟨a, b, -, -, c⟩ := hh.bounds hK' hs hM' hs'
    have := four_le_start hK'
    rcases le_or_gt x.1 (K.height - K.lead) with hle | hgt
    · have := hc.2.2.2.2 (by linarith) hle
      linarith [mul_le_mul_of_nonneg_right hs' (by norm_num : (0 : ℝ) ≤ 211 / 2000)]
    · obtain ⟨l, l'⟩ := hK.lead_mem
      obtain ⟨r, r'⟩ := hK'.lead_mem
      rcases abs_cases (K.height - K'.height) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hd <;>
        linarith [hc.2.1]
  rcases h with ⟨-, h3, -⟩ | hc | hh
  · linarith
  · rcases h' with ⟨-, h3, -⟩ | hc' | hh'
    · linarith
    · have ha := rowPoint_apart hp hs
      have := abs_sub_le (rowPoint N s k).re x.2.re (rowPoint N' s k').re
      rw [abs_sub_comm (rowPoint N s k).re x.2.re] at this
      linarith [hc.2.2.1, hc'.2.2.1]
    · exact hmixed hG hG' hN' hfar hc hh'
  · rcases h' with ⟨-, h3, -⟩ | hc' | hh'
    · linarith
    · exact hmixed hG' hG hN (by rwa [abs_sub_comm]) hc' hh
    · obtain ⟨a, b, -⟩ := hh.bounds hG hs hN hs'
      obtain ⟨a', b', -⟩ := hh'.bounds hG' hs hN' hs'
      obtain ⟨l, l'⟩ := hG.lead_mem
      obtain ⟨r, r'⟩ := hG'.lead_mem
      rcases abs_cases (G.height - G'.height) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hfar <;>
        linarith

/-- The box around the leaves of an edge at height `H`. -/
def linkBox (H : ℝ) : Set (ℝ × ℂ) :=
  {x | x.1 - H ∈ Ioo (-(3 / 40) : ℝ) (1 / 8) ∧ |x.2.re| < 1 / 10 ∧ |x.2.im + 2 / 5| < 1 / 10}

/-- An arm whose leaf is at a height far from that of an edge does not enter its box. -/
theorem not_inZone_of_mem_linkBox (hG : G.Fits g f) (hs : 0 < s) (hs' : s ≤ 1 / 20)
    (hN : |N.re| + 3 * s < 1) {H : ℝ} (hH : 100 ≤ H) (hfar : 100 ≤ |G.height - H|) {x : ℝ × ℂ}
    (hx : x ∈ linkBox H) (h : InZone N s k G x) : False := by
  obtain ⟨⟨h1, h1'⟩, -, h3⟩ := hx
  rw [abs_lt] at h3
  have := hG.lead_mem
  rcases h with ⟨-, h2, -⟩ | ⟨-, h2, -, -, h5⟩ | hh
  · linarith
  · rcases le_or_gt x.1 (G.height - G.lead) with hle | hgt
    · have := abs_le.1 (h5 (by linarith) hle)
      linarith [this.1, mul_le_mul_of_nonneg_right hs' (by norm_num : (0 : ℝ) ≤ 211 / 2000)]
    · rcases abs_cases (G.height - H) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hfar <;>
        linarith [this.1, this.2]
  · obtain ⟨a, b, -⟩ := hh.bounds hG hs hN hs'
    rcases abs_cases (G.height - H) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hfar <;>
      linarith [this.1, this.2]

end FiniteTypeFoundations.Unfolding
