/-
Lifts of space vectors without zeros to pairs of complex numbers.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Pole lifts

A space vector, given by a height and a point of the plane, that is not zero has a complex line in
the pairs of complex numbers, as in the Hopf fibration.  A pair in it has first entry zero exactly
when the vector points straight down, and away from the vectors that point straight up the first
entry is a multiple without zeros of the conjugate point of the plane.  Along a continuous family
on a compact convex set such pairs can be chosen continuously.

## Main definitions

* `FloerLinks.OnePigment.MoveWrithe.IsPoleLift`: the pair is in the line of the vector.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.exists_poleLift`: continuous choices.
-/

noncomputable section

open Set Complex ComplexConjugate

namespace FloerLinks.OnePigment.MoveWrithe

/-- The Euclidean length of the vector with height `p.1` over `p.2`. -/
def spaceNorm (p : ℝ × ℂ) : ℝ := Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)

theorem spaceNorm_sq (p : ℝ × ℂ) : spaceNorm p ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem spaceNorm_nonneg (p : ℝ × ℂ) : 0 ≤ spaceNorm p := Real.sqrt_nonneg _

theorem spaceNorm_pos {p : ℝ × ℂ} (h : p ≠ 0) : 0 < spaceNorm p := by
  refine (spaceNorm_nonneg p).lt_of_ne fun e => h ?_
  have hs := spaceNorm_sq p
  rw [← e] at hs
  have h₁ : p.1 = 0 := by nlinarith
  have h₂ : ‖p.2‖ = 0 := by nlinarith [norm_nonneg p.2]
  exact Prod.ext h₁ (norm_eq_zero.1 h₂)

@[fun_prop]
theorem continuous_spaceNorm : Continuous spaceNorm := by unfold spaceNorm; fun_prop

/-- The pair is a vector of the complex line of the space vector that is not zero. -/
def IsPoleLift (p : ℝ × ℂ) (v : ℂ × ℂ) : Prop :=
  v ≠ 0 ∧ ((spaceNorm p - p.1 : ℝ) : ℂ) * v.1 = conj p.2 * v.2 ∧
    p.2 * v.1 = ((spaceNorm p + p.1 : ℝ) : ℂ) * v.2

variable {p q : ℝ × ℂ} {v : ℂ × ℂ}

/-- The first entry vanishes exactly over the vectors that point straight down. -/
theorem IsPoleLift.fst_eq_zero_iff (h : IsPoleLift p v) (hp : p ≠ 0) :
    v.1 = 0 ↔ p.2 = 0 ∧ p.1 < 0 := by
  have hr := spaceNorm_pos hp
  have hs := spaceNorm_sq p
  obtain ⟨hv, h₁, h₂⟩ := h
  constructor
  · intro h0
    have hb : v.2 ≠ 0 := fun e => hv (Prod.ext h0 e)
    rw [h0, mul_zero] at h₁ h₂
    have hw : p.2 = 0 := by simpa using (mul_eq_zero.1 h₁.symm).resolve_right hb
    refine ⟨hw, ?_⟩
    have : spaceNorm p + p.1 = 0 := by exact_mod_cast (mul_eq_zero.1 h₂.symm).resolve_right hb
    linarith
  · rintro ⟨hw, hneg⟩
    rw [hw, map_zero, zero_mul] at h₁
    refine (mul_eq_zero.1 h₁).resolve_left fun e => ?_
    have : spaceNorm p - p.1 = 0 := by exact_mod_cast e
    linarith

/-- Away from the vectors that point straight up the first entry is the conjugate point of the
plane times a number that is not zero. -/
theorem IsPoleLift.fst_eq (h : IsPoleLift p v) (hp : ¬ (p.2 = 0 ∧ 0 ≤ p.1)) :
    spaceNorm p - p.1 ≠ 0 ∧ v.2 ≠ 0 ∧
      v.1 = conj p.2 * (v.2 / ((spaceNorm p - p.1 : ℝ) : ℂ)) := by
  have hs := spaceNorm_sq p
  have hr : spaceNorm p - p.1 ≠ 0 := fun e => hp ⟨norm_eq_zero.1 (by
    rw [sub_eq_zero.1 e] at hs; nlinarith [norm_nonneg p.2]),
      by linarith [spaceNorm_nonneg p]⟩
  obtain ⟨hv, h₁, -⟩ := h
  have hc : ((spaceNorm p - p.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr
  refine ⟨hr, fun e => hv (Prod.ext ?_ e), ?_⟩
  · rw [e, mul_zero] at h₁
    exact (mul_eq_zero.1 h₁).resolve_left hc
  · field_simp
    linear_combination h₁

/-- The projection to the line of the vector, twice its length. -/
def poleStep (p : ℝ × ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (((spaceNorm p + p.1 : ℝ) : ℂ) * v.1 + conj p.2 * v.2,
    p.2 * v.1 + ((spaceNorm p - p.1 : ℝ) : ℂ) * v.2)

/-- What is projected lies in the line, unless it is zero. -/
theorem isPoleLift_poleStep (h : poleStep p v ≠ 0) : IsPoleLift p (poleStep p v) := by
  have hs : ((spaceNorm p : ℂ)) ^ 2 = (p.1 : ℂ) ^ 2 + conj p.2 * p.2 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq]
    exact_mod_cast spaceNorm_sq p
  refine ⟨h, ?_, ?_⟩ <;> simp only [poleStep] <;> push_cast
  · linear_combination v.1 * hs
  · linear_combination (-v.2) * hs

/-- The projection does not vanish on the lines of nearby vectors. -/
theorem poleStep_ne_zero (hp : spaceNorm p = 1) (hq : spaceNorm q = 1)
    (hd : |p.1 - q.1| + ‖p.2 - q.2‖ < 2) (hv : IsPoleLift q v) : poleStep p v ≠ 0 := by
  intro h0
  obtain ⟨hv0, h₁, h₂⟩ := hv
  have e₁ : ((spaceNorm p + p.1 : ℝ) : ℂ) * v.1 + conj p.2 * v.2 = 0 := congrArg Prod.fst h0
  have e₂ : p.2 * v.1 + ((spaceNorm p - p.1 : ℝ) : ℂ) * v.2 = 0 := congrArg Prod.snd h0
  rw [hp] at e₁ e₂
  rw [hq] at h₁ h₂
  push_cast at e₁ e₂ h₁ h₂
  have key : ((2 * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) : ℝ) : ℂ) =
      (((q.1 - p.1) * (‖v.1‖ ^ 2 - ‖v.2‖ ^ 2) : ℝ) : ℂ) +
        (conj v.1 * (conj q.2 - conj p.2) * v.2 + conj v.2 * (q.2 - p.2) * v.1) := by
    push_cast
    simp only [← conj_mul']
    linear_combination conj v.1 * h₁ + conj v.1 * e₁ - conj v.2 * h₂ + conj v.2 * e₂
  set a := ‖v.1‖
  set b := ‖v.2‖
  have hn : ‖conj q.2 - conj p.2‖ = ‖p.2 - q.2‖ := by
    rw [← map_sub, norm_conj, norm_sub_rev]
  have hle : 2 * (a ^ 2 + b ^ 2) ≤
      |p.1 - q.1| * |a ^ 2 - b ^ 2| + (‖p.2 - q.2‖ * (a * b) + ‖p.2 - q.2‖ * (a * b)) := by
    refine le_trans (le_of_eq ?_) ((congrArg norm key).le.trans ((norm_add_le _ _).trans
      (add_le_add (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add (le_of_eq ?_)
        (le_of_eq ?_))))))
    · rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · rw [norm_real, Real.norm_eq_abs, abs_mul, abs_sub_comm]
    · rw [norm_mul, norm_mul, norm_conj, hn]; ring
    · rw [norm_mul, norm_mul, norm_conj, norm_sub_rev q.2]; ring
  have h3 : |a ^ 2 - b ^ 2| ≤ a ^ 2 + b ^ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h4 : 0 < a ^ 2 + b ^ 2 := by
    by_contra! h
    exact hv0 (Prod.ext (norm_eq_zero.1 (show a = 0 by nlinarith [norm_nonneg v.1]))
      (norm_eq_zero.1 (show b = 0 by nlinarith [norm_nonneg v.2])))
  nlinarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg (p.1 - q.1)),
    mul_le_mul_of_nonneg_left (two_mul_le_add_sq a b) (norm_nonneg (p.2 - q.2)),
    mul_lt_mul_of_pos_right hd h4]

/-- A multiple by a positive number has the same line. -/
theorem IsPoleLift.of_smul {t : ℝ} (ht : 0 < t) (h : IsPoleLift (t • p) v) : IsPoleLift p v := by
  have hs : spaceNorm (t • p) = t * spaceNorm p := by
    rw [← sq_eq_sq₀ (spaceNorm_nonneg _) (mul_nonneg ht.le (spaceNorm_nonneg p)), mul_pow,
      spaceNorm_sq, spaceNorm_sq]
    simp [abs_of_pos ht]
    ring
  obtain ⟨hv, h₁, h₂⟩ := h
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [hs] at h₁ h₂
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_smul, map_mul, conj_ofReal] at h₁ h₂
  push_cast at h₁ h₂
  refine ⟨hv, mul_left_cancel₀ hc ?_, mul_left_cancel₀ hc ?_⟩ <;> push_cast
  · linear_combination h₁
  · linear_combination h₂

/-- **Pole lifts along a family.** -/
theorem exists_poleLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (hS : IsCompact S) (hconv : Convex ℝ S) {H : E → ℝ × ℂ} (hH : ContinuousOn H S)
    (h0 : ∀ x ∈ S, H x ≠ 0) :
    ∃ v : E → ℂ × ℂ, ContinuousOn v S ∧ ∀ x ∈ S, IsPoleLift (H x) (v x) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, continuousOn_const, fun x hx => absurd hx (notMem_empty x)⟩
  set G : E → ℝ × ℂ := fun x => (spaceNorm (H x))⁻¹ • H x with hG
  have hr : ∀ x ∈ S, 0 < spaceNorm (H x) := fun x hx => spaceNorm_pos (h0 x hx)
  have hGc : ContinuousOn G S :=
    ((continuous_spaceNorm.comp_continuousOn hH).inv₀ fun x hx => (hr x hx).ne').smul hH
  have hG1 : ∀ x ∈ S, spaceNorm (G x) = 1 := fun x hx => by
    rw [← sq_eq_sq₀ (spaceNorm_nonneg _) zero_le_one, one_pow, spaceNorm_sq]
    simp only [hG, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    rw [← mul_add, ← spaceNorm_sq, ← mul_pow, inv_mul_cancel₀ (hr x hx).ne', one_pow]
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuousOn_iff.1 (hS.uniformContinuousOn_of_continuous hGc) 1 one_pos
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall x₀
  obtain ⟨n, hn⟩ := exists_nat_gt (|R| / δ)
  have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  set st : ℕ → E → E := fun k x => x₀ + ((k : ℝ) / n) • (x - x₀) with hst
  have hmem : ∀ k ≤ n, MapsTo (st k) S S := fun k hk x hx =>
    hconv.add_smul_sub_mem hx₀ hx
      ⟨by positivity, (div_le_one hn0).2 (Nat.cast_le.2 hk)⟩
  suffices key : ∀ k ≤ n,
      ∃ v : E → ℂ × ℂ, ContinuousOn v S ∧ ∀ x ∈ S, IsPoleLift (G (st k x)) (v x) by
    obtain ⟨v, hv, hlift⟩ := key n le_rfl
    refine ⟨v, hv, fun x hx => IsPoleLift.of_smul (inv_pos.2 (hr x hx)) ?_⟩
    have := hlift x hx
    simpa [hst, div_self hn0.ne', hG] using this
  intro k
  induction k with
  | zero =>
    intro _
    have h1 : spaceNorm (G x₀) = 1 := hG1 x₀ hx₀
    have hs := spaceNorm_sq (G x₀)
    rw [h1] at hs
    obtain ⟨v, hv⟩ : ∃ v, poleStep (G x₀) v ≠ 0 := by
      by_contra! h
      have e₁ := congrArg Prod.fst (h (1, 0))
      have e₂ := congrArg Prod.snd (h (0, 1))
      simp only [poleStep, h1, Prod.fst_zero, Prod.snd_zero, mul_one, mul_zero, add_zero,
        zero_add] at e₁ e₂
      have e₁' : 1 + (G x₀).1 = 0 := by exact_mod_cast e₁
      have e₂' : 1 - (G x₀).1 = 0 := by exact_mod_cast e₂
      linarith
    exact ⟨fun _ => poleStep (G x₀) v, continuousOn_const, fun x _ => by
      simpa [hst] using isPoleLift_poleStep hv⟩
  | succ k ih =>
    intro hk
    obtain ⟨v, hv, hlift⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨fun x => poleStep (G (st (k + 1) x)) (v x), ?_, fun x hx => isPoleLift_poleStep ?_⟩
    · have hc : ContinuousOn (fun x => G (st (k + 1) x)) S :=
        hGc.comp (by fun_prop) (hmem _ hk)
      have hr' : ContinuousOn (fun x => spaceNorm (G (st (k + 1) x))) S :=
        continuous_spaceNorm.comp_continuousOn hc
      have h₁ := continuous_fst.comp_continuousOn hc
      have h₂ := continuous_snd.comp_continuousOn hc
      have v₁ := continuous_fst.comp_continuousOn hv
      have v₂ := continuous_snd.comp_continuousOn hv
      exact (((continuous_ofReal.comp_continuousOn (hr'.add h₁)).mul v₁).add
        ((continuous_conj.comp_continuousOn h₂).mul v₂)).prodMk
        ((h₂.mul v₁).add ((continuous_ofReal.comp_continuousOn (hr'.sub h₁)).mul v₂))
    · refine poleStep_ne_zero (hG1 _ (hmem _ hk hx)) (hG1 _ (hmem _ (Nat.le_of_succ_le hk) hx))
        ?_ (hlift x hx)
      have hd : dist (st (k + 1) x) (st k x) < δ := by
        rw [dist_eq_norm]
        simp only [hst, add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
        rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, norm_div, norm_one, Real.norm_natCast]
        have hxR : ‖x - x₀‖ ≤ |R| := (mem_closedBall_iff_norm.1 (hR hx)).trans (le_abs_self R)
        have hn' := (div_lt_iff₀ hδ).1 hn
        rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hn0]
        nlinarith
      have hd2 := hclose _ (hmem _ hk hx) _ (hmem _ (Nat.le_of_succ_le hk) hx) hd
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, max_lt_iff] at hd2
      linarith [hd2.1, hd2.2]

end FloerLinks.OnePigment.MoveWrithe
