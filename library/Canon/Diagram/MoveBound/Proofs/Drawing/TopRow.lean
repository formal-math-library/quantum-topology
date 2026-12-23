/-
The dart of the top row is outer in the picture of a walk.
-/
import Canon.Diagram.MoveBound.Proofs.Drawing.OuterDart
import Canon.Diagram.MoveBound.Proofs.Drawing.TopDart
import Canon.Diagram.MoveBound.Proofs.Drawing.WalkPicture

/-!
# The top row

A part of the walk at the greatest height is pictured by a part with the outside above it.

## Main results

* `LowDimensionalTopology.IsWalkPicture.isOuterDart_top`
-/

open Real Set Grid.RoundStair Diagram Diagram.PlaneDiagram Diagram.PD
open scoped Real

noncomputable section

namespace LowDimensionalTopology

open GridPicture

variable {P : PD} {o : P.Orientation} {s : Sketch P.numCrossings} {m N n : ℕ}
  {d : Fin m → P.Dart} {Z : ℤ → ℝ × ℝ} {C : ℤ → Prop} {j : ℤ → ℤ} {off : Fin m → ℤ}
  {A B : ℤ → ℝ} {K cc : ℝ} {D : PlaneDiagram 1}

/-- A staircase stays below a bound on its values. -/
private theorem stair_le {a : ℤ → ℝ} {M : ℝ} (h : ∀ q, a q ≤ M) (x : ℝ) : stair a x ≤ M := by
  unfold stair
  nlinarith [h ⌊x / 2⌋, h (⌊x / 2⌋ + 1), smoothTransition.nonneg (x - 2 * ⌊x / 2⌋ - 1),
    smoothTransition.le_one (x - 2 * ⌊x / 2⌋ - 1)]

/-- **The outside is above the top row.**  Neighbouring corners of the path of a dart at the
greatest height make that dart outer if the path runs west there, the other end of the arc if it
runs east. -/
theorem IsWalkPicture.isOuterDart_top [NeZero m] (hW : IsWalkPicture s d N n Z C j off A B K cc D)
    {slot : P.Dart → Fin m} (hslot : ∀ t, slot (d t) = t ∧ slot (P.opp (d t)) = t)
    (hout : ∀ t, o.out (d t) = true) (hedge : ∀ t, P.edge (d t) = P.opp (d (t + 1)))
    {T : Fin m → ℝ} (hTt : ∀ t, IsPassage Z j A B cc (off t) (T t))
    (hm : P.IsMarking o D (fun _ => 0) fun x => T (slot x) * (π / n)) {H : ℝ}
    (hH : ∀ q, turnY Z j q ≤ H) {t : Fin m} {k : ℤ} (hk1 : off t < k) (hk2 : k + 1 < N)
    (hkC : ∀ l, off t < l → l ≤ k + 1 → C l) (hR : (Z k).2 = H) (hS : (Z (k + 1)).2 = H) :
    ((Z (k + 1)).1 < (Z k).1 →
        IsOuterDart o D (fun _ => 0) (fun x => T (slot x) * (π / n)) (d t)) ∧
      ((Z k).1 < (Z (k + 1)).1 →
        IsOuterDart o D (fun _ => 0) (fun x => T (slot x) * (π / n)) (P.edge (d t))) := by
  obtain ⟨hT, hnC, hoffm, hoffb, hoff, hX, hainj, hbinj, hO, hn, hl, hsmall, hcc, hcur, hover⟩ := hW
  have hπn : (0 : ℝ) < π / n := div_pos pi_pos (Nat.cast_pos.2 hn)
  have h2π : 2 * (n : ℝ) * (π / n) = 2 * π := by field_simp
  have hwalk := hT.walk
  have hone : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
  set par : P.Dart → ℝ := fun x => T (slot x) * (π / n) with hpar
  have hTlt : ∀ t t', t < t' → T t < T t' := fun t t' h =>
    (hTt t).lt (hTt t') hT hO hsmall hcc (hoffm h)
  have hTwin : ∀ t t', T t < T t' + 2 * n := fun t t' =>
    (hTt t).lt ((hTt t').add_period hT hl) hT hO hsmall hcc
      (by have := hoffb t; have := hoffb t'; omega)
  obtain ⟨ik, hik⟩ := (hT.corner_iff k).1 (hkC k hk1 (by omega))
  obtain ⟨ik', hik'⟩ := (hT.corner_iff (k + 1)).1 (hkC (k + 1) (by omega) le_rfl)
  obtain rfl : ik' = ik + 1 := by
    have h1 := hT.strictMono.lt_iff_lt.1 (show j ik < j ik' by omega)
    by_contra hne
    have := hT.strictMono (show ik + 1 < ik' by omega)
    have := hT.strictMono (show ik < ik + 1 by omega)
    omega
  obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' ik
  · obtain ⟨-, -, g⟩ := (hwalk.coord_of_part hT.strictMono hT.corner_iff hT.parity
      (i := 2 * q) hik.le (show k < k + 1 by omega) hik'.ge).1 (even_two_mul q)
    rw [hR, hS, sub_self, mul_zero] at g
    exact absurd g (lt_irrefl _)
  rw [show (2 * q + 1 + 1 : ℤ) = 2 * q + 2 by ring] at hik'
  obtain ⟨f1, f2⟩ := hT.turn_odd q
  rw [hik] at f1 f2
  have f3 : (Z (k + 1)).1 = turnX Z j (q + 1) := by
    rw [← hik', turnX, mul_add, mul_one]
  have hmaxB : ∀ q', B q' ≤ B (q + 1) := fun q' =>
    not_lt.1 fun g => ((hH q').trans_eq (hR.symm.trans f2)).not_gt ((hO.snd _ _).1 g)
  -- the middle of the top part
  set σ₀ : ℝ := 2 * (q : ℝ) + 3 / 2 with hσ₀
  set u := σ₀ * (π / n)
  have hdiv : u / (π / n) = σ₀ := mul_div_cancel_right₀ _ hπn.ne'
  have hσmem : σ₀ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2) :=
    ⟨by rw [hσ₀]; linarith, by rw [hσ₀]; linarith⟩
  have hval : D 0 u 1 = B (q + 1) := by
    rw [hcur, curve_apply_one, hdiv]
    have g := abs_le.1 (abs_shift_sub_le hsmall.1 (σ₀ + 1))
    exact stair_of_mem_Icc _ (q := q + 1) (by push_cast; linarith [hsmall.2.1])
      (by push_cast; linarith [hsmall.2.1])
  have hmax : ∀ i v, D i v 1 ≤ D 0 u 1 := fun i v => by
    rw [hone i, hval, hcur, curve_apply_one]
    exact stair_le hmaxB _
  -- the passages around it
  have hTt1 : T t < σ₀ := by
    obtain ⟨i, g1, g2, g3⟩ := (hTt t).exists_part
    have := hT.strictMono.lt_iff_lt.1 (show j i < j (2 * q + 1) by omega)
    have : (i : ℝ) + 1 ≤ 2 * q + 1 := by exact_mod_cast this
    linarith [g3.2, hsmall.1]
  have hafter : ∀ k' τ, IsPassage Z j A B cc k' τ → k + 1 < k' → σ₀ < τ := by
    intro k' τ hp hlt'
    obtain ⟨i, g1, g2, g3⟩ := hp.exists_part
    have := hT.strictMono.lt_iff_lt.1 (show j (2 * q + 2) < j (i + 1) by omega)
    have : (2 * (q : ℝ) + 2) ≤ i := by exact_mod_cast (show 2 * q + 2 ≤ i by omega)
    linarith [g3.1, hsmall.1]
  obtain ⟨δ, hδ, ⟨-, l, hl'⟩, hfree⟩ := hm.2.2.2.2.2.1 (d t) (hout t)
  have hpd : par (d t) = T t * (π / n) := by simp [hpar, (hslot t).1]
  have hpe : par (P.edge (d t)) = T (t + 1) * (π / n) := by
    simp [hpar, hedge, (hslot _).2]
  have hv : u < par (d t) + δ := by
    rw [hpd, hpe] at hl'
    rw [hpd]
    have hl2 : T (t + 1) - (T t + δ / (π / n)) = l * (2 * n) := by
      field_simp
      field_simp at hl'
      linarith
    have hδ' : 0 < δ / (π / n) := div_pos hδ hπn
    suffices σ₀ < T t + δ / (π / n) by
      have := mul_lt_mul_of_pos_right this hπn
      have := div_mul_cancel₀ δ hπn.ne'
      linarith
    have hn' : (0 : ℝ) < 2 * n := by positivity
    by_cases hwrap : t.val + 1 < m
    · have hlt' : t < t + 1 := by
        rw [Fin.lt_def, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hwrap]
        omega
      have h1 : k + 1 < off (t + 1) := by
        by_contra hle
        exact hnC _ (hkC _ (hoffm hlt') (not_lt.1 hle))
      have h2 := hafter _ _ (hTt (t + 1)) h1
      have hlq : (l : ℝ) ≤ 0 := by
        have h3 : (l : ℝ) * (2 * n) < 1 * (2 * n) := by linarith [hTwin (t + 1) t]
        have : (l : ℝ) < 1 := lt_of_mul_lt_mul_right h3 hn'.le
        exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this : l < 0 + 1)
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hlq hn'.le]
    · have e : (t + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, show t.val + 1 = m by omega,
          Nat.mod_self]
      have h1 : k + 1 < off (t + 1) + N := by
        have := hoffb (t + 1); omega
      have h2 := hafter _ _ ((hTt (t + 1)).add_period hT hl) h1
      have hle : T (t + 1) ≤ T t := by
        rcases eq_or_ne (t + 1) t with g | g
        · rw [g]
        · exact (hTlt _ _ (lt_of_le_of_ne (by rw [Fin.le_def, e]; exact Nat.zero_le _) g)).le
      have h3 : (l : ℝ) * (2 * n) < 0 := by linarith
      have : (l : ℝ) ≤ -1 := by
        have : (l : ℝ) < 0 := neg_of_mul_neg_left h3 hn'.le
        exact_mod_cast Int.le_sub_one_iff.2 (by exact_mod_cast this : l < 0)
      nlinarith [mul_le_mul_of_nonneg_right this hn'.le]
  have hu : par (d t) < u := by rw [hpd]; exact mul_lt_mul_of_pos_right hTt1 hπn
  have key := isOuterDart_of_max hm (hout t) hu hv ⟨rfl, l, hl'⟩
    (fun v hv' => by
      have := hfree (v - par (d t)) ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
      rwa [add_sub_cancel] at this) hmax
  -- the velocity in the middle
  obtain ⟨X₁, hX₁, hX₁'⟩ := exists_hasDerivAt_moving (a := A) (q := q) hsmall hcc
    (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (hl.step_fst q).1))) hσmem
  have hder : deriv (D 0) u 0 = X₁ * (π / n)⁻¹ := by
    have hY : DifferentiableAt ℝ (fun t => stair B (shift cc (t + 1))) σ₀ :=
      (((Real.contDiff_stair B).differentiable (by simp)) _).comp σ₀
        ((hasDerivAt_shift cc (σ₀ + 1)).comp_add_const σ₀ 1).differentiableAt
    have h' := hY.hasDerivAt
    rw [← hdiv] at hX₁ h'
    rw [funext hcur, (hasDerivAt_curve hX₁ h').deriv]
    simp
  rw [f1, f3]
  refine ⟨fun g => key.1 ?_, fun g => key.2 ?_⟩
  · rw [hder]
    refine mul_neg_of_neg_of_pos ?_ (inv_pos.2 hπn)
    have := (hO.fst _ _).2 g
    nlinarith
  · rw [hder]
    refine mul_pos ?_ (inv_pos.2 hπn)
    have := (hO.fst _ _).2 g
    nlinarith

end LowDimensionalTopology
