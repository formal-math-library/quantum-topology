/-
Shifted copies of the zigzag, towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.CopiesFamily
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Zigzag

/-!
# Shifted copies of the zigzag

The tilted zigzag becomes straight through translatable tangles: first the second coordinate
becomes the ramp, which moves wherever the height can be stationary, then the heights become the
parameter, then the two other coordinates shrink.  So close shifted copies of the zigzag are
isotopic to straight lines.

## Main results

* `Canon.SlabTangle.exists_zigzag_copies_isIsotopic`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set
open Real (smoothTransition)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n R : ℕ} {ε a : ℝ}

/-- A strand on the way from the zigzag, at `u = 0`, to the straight line, at `u = 1`. -/
def unwindArc (R : ℕ) (ε a u : ℝ) (i : Fin n) (t : ℝ) : V :=
  !₂[(i : ℝ) + 1 + (1 - smoothTransition (3 * u - 2)) * ε *
      (zigStep R (zigPhase R t) * (1 - smoothTransition (100 * t - 98))),
    (1 - smoothTransition (3 * u - 2)) * a *
      ((1 - smoothTransition (3 * u)) * zigTilt R (zigPhase R t) +
        smoothTransition (3 * u) * (zigRamp t * (1 - smoothTransition (100 * t - 98)))),
    zigHeight R t + smoothTransition (3 * u - 1) * (t - zigHeight R t)]

/-- One of the three moves is going on at a time. -/
theorem unwind_stages (u : ℝ) :
    smoothTransition (3 * u - 1) = 0 ∧ smoothTransition (3 * u - 2) = 0 ∨
      smoothTransition (3 * u) = 1 ∧ smoothTransition (3 * u - 2) = 0 ∨
      smoothTransition (3 * u - 1) = 1 := by
  rcases le_or_gt (3 * u) 1 with h | h
  · exact Or.inl ⟨smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith)⟩
  rcases le_or_gt (3 * u) 2 with h' | h'
  · exact Or.inr (Or.inl ⟨smoothTransition.one_of_one_le h.le,
      smoothTransition.zero_of_nonpos (by linarith)⟩)
  · exact Or.inr (Or.inr (smoothTransition.one_of_one_le (by linarith)))

theorem contDiff_unwindArc (R : ℕ) (ε a : ℝ) (i : Fin n) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => unwindArc R ε a q.1 i q.2 := by
  have hS : ∀ c d : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothTransition (c * q.1 - d) := fun c d =>
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hφ := contDiff_zigPhase (R := R).comp (contDiff_snd (E := ℝ) (F := ℝ))
  have hh := contDiff_zigHeight (R := R).comp (contDiff_snd (E := ℝ) (F := ℝ))
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - smoothTransition (100 * q.2 - 98) :=
    contDiff_const.sub
      (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const))
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothTransition (3 * q.1) := by simpa using hS 3 0
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [unwindArc]
  · exact contDiff_const.add (((contDiff_const.sub (hS 3 2)).mul contDiff_const).mul
      ((contDiff_zigStep.comp hφ).mul hc))
  · exact ((contDiff_const.sub (hS 3 2)).mul contDiff_const).mul
      (((contDiff_const.sub h0).mul (contDiff_zigTilt.comp hφ)).add
        (h0.mul ((contDiff_zigRamp.comp contDiff_snd).mul hc)))
  · exact hh.add ((hS 3 1).mul (contDiff_snd.sub hh))

/-- Near the ends the strands are vertical. -/
theorem unwindArc_of_end (R : ℕ) (ε a u : ℝ) (i : Fin n) {t : ℝ}
    (ht : t ≤ 1 / 100 ∨ 99 / 100 ≤ t) : unwindArc R ε a u i t = !₂[(i : ℝ) + 1, 0, t] := by
  have e := zigDeformArc_of_end (n := n) R 1 1 0 0 i ht
  have e0 := congrArg (fun x : V => x 0) e
  have e1 := congrArg (fun x : V => x 1) e
  have e2 := congrArg (fun x : V => x 2) e
  simp [zigDeformArc] at e0 e1 e2
  have hr : zigRamp t * (1 - smoothTransition (100 * t - 98)) = 0 := by
    rcases ht with ht | ht
    · rw [zigRamp, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [smoothTransition.one_of_one_le (show 1 ≤ 100 * t - 98 by linarith), sub_self, mul_zero]
  ext j
  fin_cases j <;> simp [unwindArc, e0, e1, e2, hr]

/-- Where the height is stationary the second coordinate moves. -/
theorem unwindArc_translatable (ha : a ≠ 0) (u : ℝ) (i : Fin n) (t : ℝ) :
    deriv (fun s => unwindArc R ε a u i s 1) t ≠ 0 ∨
      deriv (fun s => unwindArc R ε a u i s 2) t ≠ 0 := by
  set l := smoothTransition (3 * u)
  set σ := smoothTransition (3 * u - 1) with hσdef
  set q := smoothTransition (3 * u - 2)
  have hz : HasDerivAt (fun s => unwindArc R ε a u i s 2)
      ((1 - σ) * deriv (zigHeight R) t + σ) t := by
    have hh : HasDerivAt (zigHeight R) (deriv (zigHeight R) t) t :=
      (contDiff_zigHeight.differentiable (by simp) t).hasDerivAt
    have := (hh.add (((hasDerivAt_id' t).sub hh).const_mul σ)).congr_deriv
      (show _ = (1 - σ) * deriv (zigHeight R) t + σ by ring)
    simpa [unwindArc, σ, Pi.add_def] using this
  by_cases h0 : (1 - σ) * deriv (zigHeight R) t + σ = 0
  swap
  · exact Or.inr (hz.deriv.symm ▸ h0)
  have hσ1 : σ < 1 := (smoothTransition.le_one _).lt_of_ne fun h => by
    rw [show σ = 1 from h] at h0
    norm_num at h0
  have hσ0 : 0 ≤ σ := smoothTransition.nonneg _
  -- beyond the wiggle the height increases
  have houter : ∀ k, k ≤ 2 * R → Even k → (k ≠ 0 → (k : ℝ) < zigPhase R t) →
      (k ≠ 2 * R → zigPhase R t < k + 1) → False := fun k hk he h1 h2 => by
    have := neg_one_pow_mul_deriv_zigHeight_pos hk h1 h2
    rw [he.neg_one_pow, one_mul] at this
    nlinarith [mul_pos (sub_pos.2 hσ1) this]
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  rcases le_or_gt t (1 / 50) with ht | ht
  · refine (houter 0 (Nat.zero_le _) Even.zero (fun h => absurd rfl h) fun _ => ?_).elim
    have := (zigPhase_strictMono R).monotone ht
    rw [zigPhase_one_div_fifty] at this
    push_cast
    linarith
  rcases le_or_gt (98 / 100) t with ht' | ht'
  · refine (houter (2 * R) le_rfl (even_two_mul R) (fun _ => ?_) fun h => absurd rfl h).elim
    have := (zigPhase_strictMono R).monotone (show (49 / 50 : ℝ) ≤ t by linarith)
    rw [zigPhase_top] at this
    push_cast
    linarith
  -- in the wiggle the ramp increases
  set r := deriv smoothTransition ((t - 1 / 100) * (50 / 49)) * (50 / 49)
  have hr : 0 < r := mul_pos (deriv_smoothTransition_pos
    (mul_pos (by linarith) (by norm_num)) (by linarith)) (by norm_num)
  set v := deriv (fun s => zigTilt R (zigPhase R s)) t
  have hy : HasDerivAt (fun s => unwindArc R ε a u i s 1)
      ((1 - q) * a * ((1 - l) * v + l * r)) t := by
    have hv : HasDerivAt (fun s => zigTilt R (zigPhase R s)) v t :=
      ((contDiff_zigTilt.comp contDiff_zigPhase).differentiable (by simp) t).hasDerivAt
    have hcut : HasDerivAt (fun s => 1 - smoothTransition (100 * s - 98)) 0 t := by
      refine (((hasDerivAt_smoothTransition _).comp t
        (((hasDerivAt_id' t).const_mul 100).sub_const 98)).const_sub 1).congr_deriv ?_
      rw [deriv_smoothTransition_eq_zero (Or.inl (by linarith))]
      ring
    have := ((hv.const_mul (1 - l)).add
      (((hasDerivAt_zigRamp t).mul hcut).const_mul l)).const_mul ((1 - q) * a)
    rw [mul_zero, add_zero,
      smoothTransition.zero_of_nonpos (show 100 * t - 98 ≤ 0 by linarith), sub_zero, mul_one]
      at this
    simpa [unwindArc, l, q, r, Pi.add_def, Pi.mul_def] using this
  refine Or.inl (hy.deriv.symm ▸ ?_)
  rcases unwind_stages u with ⟨hs, hq⟩ | ⟨hl, hq⟩ | hs
  · rw [show q = 0 from hq, sub_zero, one_mul]
    rw [show σ = 0 from hs, sub_zero, one_mul, add_zero] at h0
    obtain ⟨j, hj, hjφ⟩ := exists_turn_of_deriv_zigHeight_eq_zero h0
    have hv : v = 25 / 24 * (2 * (R : ℝ) + 1) := by
      refine ((((hjφ ▸ hasDerivAt_zigTilt_turn hj :
        HasDerivAt (zigTilt R) 1 (zigPhase R t))).comp t (hasDerivAt_zigPhase R t)).congr_deriv
          (one_mul _)).deriv
    refine mul_ne_zero ha (ne_of_gt ?_)
    rw [hv]
    rcases (smoothTransition.le_one (3 * u)).lt_or_eq with hl | hl
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hl) (by positivity))
        (mul_nonneg (smoothTransition.nonneg _) hr.le)
    · simpa [show l = 1 from hl] using hr
  · rw [show q = 0 from hq, show l = 1 from hl]
    simpa [ha] using hr.ne'
  · exact absurd hs hσ1.ne

theorem contDiff_unwindArc_fix (R : ℕ) (ε a u : ℝ) (i : Fin n) :
    ContDiff ℝ ∞ (unwindArc R ε a u i) := by
  have h := (contDiff_unwindArc R ε a i).comp (f := fun t : ℝ => (u, t))
    (contDiff_prodMk_right u)
  simpa only [Function.comp_def] using h

theorem deriv_unwindArc_ne_zero (ha : a ≠ 0) (u : ℝ) (i : Fin n) (t : ℝ) :
    deriv (unwindArc R ε a u i) t ≠ 0 := fun h => by
  have hD := ((contDiff_unwindArc_fix R ε a u i).differentiable (by simp) t).hasDerivAt
  rw [h] at hD
  rcases unwindArc_translatable (R := R) (ε := ε) ha u i t with hd | hd <;>
    exact hd (by simpa using (hasDerivAt_coord hD _).deriv)

theorem unwindArc_injective (hε : IsPassWidth R ε) (ha : a ≠ 0) (u : ℝ) {i j : Fin n} {s t : ℝ}
    (e : unwindArc R ε a u i s = unwindArc R ε a u j t) : i = j ∧ s = t := by
  have e0 := congrArg (fun x : V => x 0) e
  have e1 := congrArg (fun x : V => x 1) e
  have e2 := congrArg (fun x : V => x 2) e
  simp only [unwindArc] at e0 e1 e2
  simp at e0 e1 e2
  -- an arc with the same first and last coordinate is injective
  have key : ∀ {ε' l σ}, IsZigParam R ε' l σ →
      ((i : ℝ) + ε' * ((zigStep R (zigPhase R s) + l * zigRamp s) *
          (1 - smoothTransition (100 * s - 98))) =
        (j : ℝ) + ε' * ((zigStep R (zigPhase R t) + l * zigRamp t) *
          (1 - smoothTransition (100 * t - 98)))) →
      zigHeight R s + σ * (s - zigHeight R s) = zigHeight R t + σ * (t - zigHeight R t) →
      i = j ∧ s = t := fun {ε' l σ} hp h0 h2 => by
    refine zigDeformArc_injective (a := 0) hp ?_
    ext k
    fin_cases k <;> simp [zigDeformArc]
    exacts [by linarith, h2]
  have hσ : smoothTransition (3 * u - 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  rcases unwind_stages u with ⟨hs, hq⟩ | ⟨hl, hq⟩ | hs
  · rw [hs] at e2
    rw [hq] at e0
    exact key hε.isZigParam (by linear_combination e0) (by simpa using e2)
  · rw [hq] at e0 e1
    rw [hl] at e1
    simp [ha] at e1
    refine key (l := 1 / 2) (σ := smoothTransition (3 * u - 1)) ⟨hε.1.le, hε.2,
      ⟨by norm_num, le_rfl⟩, hσ, Or.inr ⟨hε.1, Or.inr (by norm_num)⟩⟩ ?_ e2
    simp at e0
    linear_combination e0 + ε / 2 * e1
  · refine key (l := 0) (σ := 1)
      (ε' := (1 - smoothTransition (3 * u - 2)) * ε) ⟨?_, ?_, ⟨le_rfl, by norm_num⟩,
      ⟨zero_le_one, le_rfl⟩, Or.inl rfl⟩ (by linear_combination e0)
      (by linear_combination e2 - (s - zigHeight R s - t + zigHeight R t) * hs)
    · exact mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _)) hε.1.le
    · exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hε.1.le
        (by linarith [smoothTransition.nonneg (3 * u - 2)])) (by positivity)).trans hε.2

/-- The tangles on the way from the tilted zigzag to the straight one. -/
def unwind (n : ℕ) (hε : IsPassWidth R ε) (ha : a ≠ 0) (u : ℝ) : SlabTangle n 0 where
  toFun := unwindArc R ε a u
  smooth := contDiff_unwindArc_fix R ε a u
  deriv_ne_zero i t _ := deriv_unwindArc_ne_zero ha u i t
  vertical := ⟨1 / 100, by norm_num, fun i t ht =>
    unwindArc_of_end R ε a u i (ht.imp le_of_lt fun h => by linarith)⟩
  mem_slab i t ht := by
    simpa [zigDeformArc, unwindArc] using zigDeformArc_height_mem (R := R) (ε := 0) (a := 0)
        (l := 0)
      (σ := smoothTransition (3 * u - 1))
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩ i ht
  injective _ _ _ _ _ _ e := unwindArc_injective hε ha u e
  avoids _ _ _ hf := by
    obtain ⟨j, -⟩ := hf
    exact j.elim0

/-- Close shifted copies of the tilted zigzag are isotopic to straight lines. -/
theorem exists_zigzag_copies_isIsotopic (hε : IsPassWidth R ε) (ha : a ≠ 0) :
    ∃ η > (0 : ℝ), ∀ {M : ℕ} {π : Fin M → Fin n} {o : Fin M → ℝ} {F : ℝ → ℝ}
      (h : IsShift (zigzag n R hε a) π o F), (∀ m, o m ∈ Icc 0 η) →
        h.copies.IsIsotopic (straight M 0) := by
  obtain ⟨η, hη, hj⟩ := exists_copies_joined (Ψ := unwind n hε ha)
    (fun i => contDiff_unwindArc R ε a i) (δ := 1 / 100) (by norm_num)
    (fun u i t ht => unwindArc_of_end R ε a u i (ht.imp le_of_lt fun h => by linarith))
    fun u _ i t _ => unwindArc_translatable ha u i t
  refine ⟨η, hη, fun {M π o F} h ho => ?_⟩
  have hlow : ∀ x : ℝ, x ≤ 0 → smoothTransition x = 0 := fun _ =>
    smoothTransition.zero_of_nonpos
  have hhigh : ∀ x : ℝ, 1 ≤ x → smoothTransition x = 1 := fun _ =>
    smoothTransition.one_of_one_le
  have e0 : unwind n hε ha 0 = zigzag n R hε a := eq_of_toFun fun i t => by
    ext k
    fin_cases k <;> simp [unwind, unwindArc, zigzag, zigzagArc, hlow (-1 : ℝ) (by norm_num),
      hlow (-2 : ℝ) (by norm_num)]
  have e1 : unwind n hε ha 1 = straight n 0 := eq_of_toFun fun i t => by
    ext k
    fin_cases k <;> norm_num [unwind, unwindArc, straight, hhigh (2 : ℝ) (by norm_num),
      hhigh (3 : ℝ) (by norm_num)]
  have h₁ : IsShift (straight n 0) π o F :=
    { contDiff := h.contDiff
      deriv_pos := h.deriv_pos
      apply := h.apply
      injective := fun m m' s _ t _ d0 _ d2 => by
        have hF := congrArg F (show ((π m : ℕ) : ℝ) + 1 + o m = (π m' : ℕ) + 1 + o m' by
          simpa [straight] using d0)
        rw [h.apply, h.apply] at hF
        exact ⟨Fin.ext (by exact_mod_cast show ((m : ℕ) : ℝ) = (m' : ℕ) by linarith),
          by simpa [straight] using d2⟩ }
  have hs : h₁.copies = straight M 0 := eq_of_toFun fun m t => by
    rw [IsShift.copies_toFun]
    simp [straight, h.apply]
  refine hs ▸ .rel _ _ ?_
  convert hj (h₀ := e0 ▸ h) (h₁ := e1 ▸ h₁) ho using 1 <;>
    exact eq_of_toFun fun m t => by simp [IsShift.copies_toFun, e0, e1]

end Canon.SlabTangle

end
