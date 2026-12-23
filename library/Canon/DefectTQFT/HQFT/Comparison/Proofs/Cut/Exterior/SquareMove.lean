/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Bend
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Layout

/-!
# Round discs about the arcs made square

The radial move that takes the disc of radius `1 / 20` to the square of half side `1 / 8` and fixes
the points at the distance `6 / 25` or more, made at each time about the strands of the arcs.

## Main definitions

* `FieldTheoryResults.CutExterior.squareMove`: the move of the plane about `0`.
* `FieldTheoryResults.CutExterior.Layout.squareArcs`: it about the strands of the arcs.

## Main results

* `FieldTheoryResults.CutExterior.squareMove_mem_square_iff`: the disc goes onto the square.
-/

open Set Complex Topology Filter

noncomputable section

namespace FieldTheoryResults.CutExterior

/-- The radius of the square of half side `1 / 8` in a direction. -/
def squareRadius (o : ℂ) : ℝ :=
  max (1 / 8) (‖o‖ / (8 * max |o.re| |o.im|))

theorem maxPart_le_norm (o : ℂ) : max |o.re| |o.im| ≤ ‖o‖ :=
  max_le (abs_re_le_norm o) (abs_im_le_norm o)

theorem maxPart_pos {o : ℂ} (h : o ≠ 0) : 0 < max |o.re| |o.im| := by
  refine lt_of_le_of_ne (le_max_of_le_left (abs_nonneg _)) fun e => h (Complex.ext ?_ ?_)
  · simpa using le_antisymm ((le_max_left _ _).trans e.symm.le) (abs_nonneg o.re)
  · simpa using le_antisymm ((le_max_right _ _).trans e.symm.le) (abs_nonneg o.im)

theorem squareRadius_eq {o : ℂ} (h : o ≠ 0) :
    squareRadius o = ‖o‖ / (8 * max |o.re| |o.im|) := by
  refine max_eq_right ?_
  rw [div_le_div_iff₀ (by norm_num) (by linarith [maxPart_pos h])]
  linarith [maxPart_le_norm o]

theorem squareRadius_mem (o : ℂ) : squareRadius o ∈ Icc (1 / 8 : ℝ) (3 / 16) := by
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  rcases eq_or_ne o 0 with rfl | h
  · norm_num
  have hm := maxPart_pos h
  rw [div_le_iff₀ (by linarith)]
  have h₁ : ‖o‖ ^ 2 = |o.re| ^ 2 + |o.im| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs, sq_abs]; ring
  have h₂ := pow_le_pow_left₀ (abs_nonneg o.re) (le_max_left |o.re| |o.im|) 2
  have h₃ := pow_le_pow_left₀ (abs_nonneg o.im) (le_max_right |o.re| |o.im|) 2
  nlinarith [norm_nonneg o]

theorem maxPart_smul {t : ℝ} (ht : 0 ≤ t) (o : ℂ) :
    max |(t • o).re| |(t • o).im| = t * max |o.re| |o.im| := by
  simp [abs_mul, abs_of_nonneg ht, mul_max_of_nonneg _ _ ht]

theorem squareRadius_smul {t : ℝ} (ht : 0 < t) (o : ℂ) :
    squareRadius (t • o) = squareRadius o := by
  rcases eq_or_ne o 0 with rfl | h
  · simp
  rw [squareRadius_eq h, squareRadius_eq (smul_ne_zero ht.ne' h), maxPart_smul ht.le,
    norm_smul_of_nonneg ht.le]
  field_simp

/-- A radial bend that depends on the direction. -/
def radialBend (A B : ℂ → ℝ) (o : ℂ) : ℂ :=
  (bend 0 (A o) (B o) (6 / 25) ‖o‖ / ‖o‖) • o

section Radial

variable {A B : ℂ → ℝ} (hA : ∀ o, A o ∈ Icc (1 / 20 : ℝ) (3 / 16))
  (hB : ∀ o, B o ∈ Icc (1 / 20 : ℝ) (3 / 16))

include hA hB

theorem norm_radialBend (o : ℂ) : ‖radialBend A B o‖ = bend 0 (A o) (B o) (6 / 25) ‖o‖ := by
  obtain ⟨a₁, a₂⟩ := hA o
  obtain ⟨b₁, b₂⟩ := hB o
  rcases eq_or_ne o 0 with rfl | h
  · rw [radialBend, smul_zero, norm_zero, bend_of_le (by linarith) le_rfl]
  · have hp := (le_bend_iff (x := ‖o‖) (by linarith : (0 : ℝ) < A o) (by linarith)
      (by linarith : (0 : ℝ) < B o) (by linarith : B o < 6 / 25) (Or.inl le_rfl)).2 (norm_nonneg o)
    rw [radialBend, norm_smul_of_nonneg (div_nonneg hp (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]

theorem radialBend_radialBend (hA' : ∀ o (t : ℝ), 0 < t → A (t • o) = A o)
    (hB' : ∀ o (t : ℝ), 0 < t → B (t • o) = B o) (o : ℂ) :
    radialBend B A (radialBend A B o) = o := by
  obtain ⟨a₁, a₂⟩ := hA o
  obtain ⟨b₁, b₂⟩ := hB o
  rcases eq_or_ne o 0 with rfl | h
  · simp [radialBend]
  have hn : 0 < ‖o‖ := norm_pos_iff.2 h
  have hla : (0 : ℝ) < A o := by linarith
  have hlb : (0 : ℝ) < B o := by linarith
  have hah : A o < 6 / 25 := by linarith
  have hbh : B o < 6 / 25 := by linarith
  have hp : 0 < bend 0 (A o) (B o) (6 / 25) ‖o‖ := by
    have := bend_strictMono hla hah hlb hbh hn
    rwa [bend_of_le hla le_rfl] at this
  have ht := div_pos hp hn
  rw [radialBend, norm_radialBend hA hB, radialBend, hA' _ _ ht, hB' _ _ ht,
    bend_bend hla hah hlb hbh, smul_smul]
  rw [show ‖o‖ / bend 0 (A o) (B o) (6 / 25) ‖o‖ * (bend 0 (A o) (B o) (6 / 25) ‖o‖ / ‖o‖) = 1 by
    field_simp, one_smul]

theorem norm_radialBend_le (o : ℂ) (h : ‖o‖ ≤ 1 / 20) : ‖radialBend A B o‖ ≤ 4 * ‖o‖ := by
  obtain ⟨a₁, a₂⟩ := hA o
  obtain ⟨b₁, b₂⟩ := hB o
  rw [norm_radialBend hA hB, bend_of_mem_left (by linarith) (by linarith) (norm_nonneg o)
    (h.trans a₁)]
  simp only [sub_zero, zero_add]
  have : B o / A o ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  nlinarith [norm_nonneg o]

theorem continuous_radialBend (hAc : ContinuousOn A {0}ᶜ) (hBc : ContinuousOn B {0}ᶜ) :
    Continuous (radialBend A B) := by
  refine continuous_iff_continuousAt.2 fun o => ?_
  rcases eq_or_ne o 0 with rfl | h
  · rw [ContinuousAt, show radialBend A B 0 = 0 by simp [radialBend]]
    refine squeeze_zero_norm' ?_ (by simpa using (continuous_norm.const_mul 4).tendsto (0 : ℂ))
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 20)] with o ho
    exact norm_radialBend_le hA hB o (mem_closedBall_zero_iff.1 ho)
  · have hU : ({0}ᶜ : Set ℂ) ∈ 𝓝 o := isOpen_compl_singleton.mem_nhds h
    have hA0 := hAc.continuousAt hU
    have hB0 := hBc.continuousAt hU
    have d₁ : A o - 0 ≠ 0 := by linarith [(hA o).1]
    have d₂ : 6 / 25 - A o ≠ 0 := by linarith [(hA o).2]
    have d₃ : ‖o‖ ≠ 0 := norm_ne_zero_iff.2 h
    unfold radialBend bend
    fun_prop (disch := assumption)

end Radial

theorem continuousOn_squareRadius : ContinuousOn squareRadius {0}ᶜ := by
  unfold squareRadius
  refine (continuous_const.max continuous_id).comp_continuousOn
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun o ho => ?_)
  exact (by linarith [maxPart_pos ho] : (0 : ℝ) < 8 * max |o.re| |o.im|).ne'

/-- **The disc of radius `1 / 20` made the square of half side `1 / 8`**, radially. -/
def squareMove : ℂ ≃ₜ ℂ where
  toFun := radialBend (fun _ => 1 / 20) squareRadius
  invFun := radialBend squareRadius fun _ => 1 / 20
  left_inv := radialBend_radialBend (fun _ => by norm_num)
    (fun o => ⟨by linarith [(squareRadius_mem o).1], (squareRadius_mem o).2⟩) (fun _ _ _ => rfl)
    fun o _ ht => squareRadius_smul ht o
  right_inv := radialBend_radialBend
    (fun o => ⟨by linarith [(squareRadius_mem o).1], (squareRadius_mem o).2⟩)
    (fun _ => by norm_num) (fun o _ ht => squareRadius_smul ht o) fun _ _ _ => rfl
  continuous_toFun := continuous_radialBend (fun _ => by norm_num)
    (fun o => ⟨by linarith [(squareRadius_mem o).1], (squareRadius_mem o).2⟩) continuousOn_const
    continuousOn_squareRadius
  continuous_invFun := continuous_radialBend
    (fun o => ⟨by linarith [(squareRadius_mem o).1], (squareRadius_mem o).2⟩)
    (fun _ => by norm_num) continuousOn_squareRadius continuousOn_const

theorem squareMove_apply (o : ℂ) : squareMove o =
    (bend 0 (1 / 20) (squareRadius o) (6 / 25) ‖o‖ / ‖o‖) • o := rfl

theorem squareMove_of_le {o : ℂ} (h : 6 / 25 ≤ ‖o‖) : squareMove o = o := by
  rw [squareMove_apply, bend_of_ge (by norm_num) h, div_self (by linarith), one_smul]

theorem squareMove_eq_squared {o : ℂ} (h : ‖o‖ = 1 / 20) : squareMove o = squared o := by
  have ho : o ≠ 0 := fun e => by rw [e, norm_zero] at h; norm_num at h
  rw [squareMove_apply, h, bend_knot (by norm_num) (by norm_num), squareRadius_eq ho, h, squared]
  have := maxPart_pos ho
  congr 1
  field_simp

theorem mem_square_iff {δ : ℝ} {o : ℂ} : o ∈ square δ ↔ |o.re| ≤ δ ∧ |o.im| ≤ δ := by
  simp only [square, mem_reProdIm, mem_Icc, abs_le]

/-- **The disc goes onto the square.** -/
theorem squareMove_mem_square_iff (o : ℂ) : squareMove o ∈ square (1 / 8) ↔ ‖o‖ ≤ 1 / 20 := by
  rw [mem_square_iff, ← max_le_iff]
  rcases eq_or_ne o 0 with rfl | h
  · simp [squareMove_apply]
  obtain ⟨r₁, r₂⟩ := squareRadius_mem o
  have hm := maxPart_pos h
  have hn : 0 < ‖o‖ := norm_pos_iff.2 h
  have hp := (le_bend_iff (x := ‖o‖) (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num)
    (by linarith : (0 : ℝ) < squareRadius o) (by linarith : squareRadius o < 6 / 25)
    (Or.inl le_rfl)).2 hn.le
  rw [squareMove_apply, maxPart_smul (div_nonneg hp hn.le),
    ← bend_le_knot_iff (b := squareRadius o) (by norm_num : (0 : ℝ) < 1 / 20)
      (by norm_num : (1 / 20 : ℝ) < 6 / 25) (by linarith) (by linarith)]
  generalize bend 0 (1 / 20) (squareRadius o) (6 / 25) ‖o‖ = b at hp ⊢
  rw [squareRadius_eq h, div_mul_eq_mul_div, div_le_iff₀ hn, le_div_iff₀ (by linarith)]
  constructor <;> intro <;> linarith

namespace Layout

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : Layout w)

/-- The square move about one strand. -/
def squareStrand (w : List (Fin (n - 1) × Bool)) (k : Fin n) : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun x := (strandAt w k x.2 + squareMove (x.1 - strandAt w k x.2), x.2)
  invFun x := (strandAt w k x.2 + squareMove.symm (x.1 - strandAt w k x.2), x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by
    have := (continuous_strandAt w k).comp (continuous_snd (X := ℂ) (Y := ℝ))
    exact (this.add (squareMove.continuous.comp (continuous_fst.sub this))).prodMk continuous_snd
  continuous_invFun := by
    have := (continuous_strandAt w k).comp (continuous_snd (X := ℂ) (Y := ℝ))
    exact (this.add (squareMove.symm.continuous.comp (continuous_fst.sub this))).prodMk
      continuous_snd

open scoped Classical in
/-- **The discs about the strands of the arcs made squares.** -/
def squareArcs : ℂ × ℝ ≃ₜ ℂ × ℝ :=
  glueMoves (fun k : {k // k ∈ L.arcSlots} => squareStrand w k.1)
    (fun k => {x | ‖x.1 - strandAt w k.1 x.2‖ < 6 / 25})
    (fun k k' hk => disjoint_left.2 fun x h h' => by
      simp only [mem_ofPred_eq] at h h'
      have := one_le_norm_strandAt_sub w (fun e => hk (Subtype.ext e)) x.2
      have := norm_sub_le_norm_sub_add_norm_sub (strandAt w k.1 x.2) x.1 (strandAt w k'.1 x.2)
      rw [norm_sub_rev (strandAt w k.1 x.2) x.1] at this
      linarith)
    fun k x hx => by
      simp only [mem_ofPred_eq, not_lt] at hx
      simp [squareStrand, squareMove_of_le hx]

theorem squareArcs_near {k : Fin n} (hk : k ∈ L.arcSlots) {x : ℂ × ℝ}
    (hx : ‖x.1 - strandAt w k x.2‖ < 6 / 25) :
    L.squareArcs x = (strandAt w k x.2 + squareMove (x.1 - strandAt w k x.2), x.2) := by
  classical
  exact glueMoves_apply (i := (⟨k, hk⟩ : {k // k ∈ L.arcSlots})) hx

theorem squareArcs_far {x : ℂ × ℝ}
    (hx : ∀ k ∈ L.arcSlots, 6 / 25 ≤ ‖x.1 - strandAt w k x.2‖) : L.squareArcs x = x := by
  classical
  refine glueMoves_apply_self fun k => ?_
  simp [squareStrand, squareMove_of_le (hx k.1 k.2)]

theorem squareArcs_snd (x : ℂ × ℝ) : (L.squareArcs x).2 = x.2 := by
  by_cases h : ∃ k ∈ L.arcSlots, ‖x.1 - strandAt w k x.2‖ < 6 / 25
  · obtain ⟨k, hk, hx⟩ := h
    rw [L.squareArcs_near hk hx]
  · push Not at h
    rw [L.squareArcs_far h]

theorem squareArcs_near_iff {k : Fin n} (hk : k ∈ L.arcSlots) (x : ℂ × ℝ) :
    ‖(L.squareArcs x).1 - strandAt w k (L.squareArcs x).2‖ < 6 / 25 ↔
      ‖x.1 - strandAt w k x.2‖ < 6 / 25 := by
  classical
  unfold squareArcs
  set U := fun k : {k // k ∈ L.arcSlots} => {x : ℂ × ℝ | ‖x.1 - strandAt w k.1 x.2‖ < 6 / 25}
  exact glueMoves_mem_iff (U := U) (i := ⟨k, hk⟩)

theorem squareArcs_sub_strandAt {k : Fin n} (hk : k ∈ L.arcSlots) (x : ℂ × ℝ) :
    (L.squareArcs x).1 - strandAt w k (L.squareArcs x).2 ∈ square (1 / 8) ↔
      ‖x.1 - strandAt w k x.2‖ ≤ 1 / 20 := by
  by_cases h : ‖x.1 - strandAt w k x.2‖ < 6 / 25
  · rw [L.squareArcs_near hk h, add_sub_cancel_left, squareMove_mem_square_iff]
  · have h₁ : ¬‖x.1 - strandAt w k x.2‖ ≤ 1 / 20 := fun hl => h (by linarith)
    refine iff_of_false (fun hs => h ?_) h₁
    refine (L.squareArcs_near_iff hk x).1 ?_
    obtain ⟨h₂, h₃⟩ := mem_square_iff.1 hs
    have := Complex.norm_le_abs_re_add_abs_im ((L.squareArcs x).1 - strandAt w k (L.squareArcs x).2)
    have hsq := Complex.normSq_eq_norm_sq ((L.squareArcs x).1 - strandAt w k (L.squareArcs x).2)
    rw [Complex.normSq_apply] at hsq
    nlinarith [abs_le.1 h₂, abs_le.1 h₃]

theorem squareArcs_add_one (x : ℂ × ℝ) :
    L.squareArcs (x.1, x.2 + 1) = L.squareArcs x + (0, 1) := by
  by_cases h : ∃ k ∈ L.arcSlots, ‖x.1 - strandAt w k x.2‖ < 6 / 25
  · obtain ⟨k, hk, hx⟩ := h
    obtain ⟨k', rfl⟩ := (Braid.strandPerm w).surjective k
    rw [← strandAt_add_one] at hx
    rw [L.squareArcs_near ((L.strandPerm_mem_arcSlots_iff k').1 hk) hx,
      L.squareArcs_near hk (by rwa [← strandAt_add_one]), strandAt_add_one]
    simp
  · push Not at h
    rw [L.squareArcs_far h, L.squareArcs_far fun k hk => ?_]
    · simp [Prod.ext_iff]
    · rw [show ((x.1, x.2 + 1) : ℂ × ℝ).2 = x.2 + 1 from rfl, strandAt_add_one]
      exact h _ ((L.strandPerm_mem_arcSlots_iff k).2 hk)

end Layout

end FieldTheoryResults.CutExterior
