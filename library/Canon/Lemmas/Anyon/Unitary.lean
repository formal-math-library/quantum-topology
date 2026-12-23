/-
Consequences of the unitarity of the F-symbols for the amplitudes of the duality axiom.
-/
import Canon.Lemmas.Anyon.Invariants
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Unitary F-symbols and the amplitudes of the duality axiom

For unitary F-symbols every entry of an F-move has absolute value at most one, so that the
quantum dimensions are at least `1`, and a label that fuses with its antiparticle to the vacuum
only has quantum dimension `1`. Unitarity is preserved by a change of the basis vectors of the
fusion spaces by phases, and a change by nonzero factors that preserves it does not alter the
absolute values of the entries of the F-moves.
-/

namespace Anyon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {one : M} {dual : M → M}

/-- An entry of a unitary F-move has absolute value at most one. -/
theorem norm_le_one_of_unitary (hU : Unitary N F) {a b c u e f : M} (h1 : N a b e)
    (h2 : N e c u) (h3 : N a f u) (h4 : N b c f) : ‖F a b c u e f‖ ≤ 1 := by
  have h := hU.2.2.1 a b c u f h3 h4
  have key : ∀ e', (if N a b e' ∧ N e' c u then star (F a b c u e' f) * F a b c u e' f else 0) =
      ((if N a b e' ∧ N e' c u then ‖F a b c u e' f‖ ^ 2 else 0 : ℝ) : ℂ) := by
    intro e'
    split_ifs
    · rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    · rw [Complex.ofReal_zero]
  simp only [key] at h
  rw [← Complex.ofReal_sum] at h
  have h' : ∑ e', (if N a b e' ∧ N e' c u then ‖F a b c u e' f‖ ^ 2 else 0 : ℝ) = 1 := by
    exact_mod_cast h
  have hle := Finset.single_le_sum
    (f := fun e' => (if N a b e' ∧ N e' c u then ‖F a b c u e' f‖ ^ 2 else 0 : ℝ))
    (fun i _ => by positivity) (Finset.mem_univ e)
  rw [h'] at hle
  simp only [h1, h2, and_self, if_true] at hle
  nlinarith [norm_nonneg (F a b c u e f)]

/-- The quantum dimensions of unitary F-symbols are at least `1`. -/
theorem one_le_quantumDim (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual)
    (a : M) : 1 ≤ quantumDim N F one dual a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD.2 a
  rw [quantumDim_eq hP hU hD]
  exact (one_le_inv₀ (norm_pos_iff.2 h5)).2 (norm_le_one_of_unitary hU h1 h4 h3 h2)

/-- A label that fuses with its antiparticle to the vacuum only has quantum dimension `1`. -/
theorem quantumDim_eq_one_of_abelian (hP : Pentagon N F) (hU : Unitary N F)
    (hD : Duality N F one dual) {a : M} (ha : ∀ e, N a (dual a) e → e = one) :
    quantumDim N F one dual a = 1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hD.2 a
  have h := hU.2.2.1 a (dual a) a a one h3 h2
  rw [Finset.sum_eq_single one (fun e _ he => if_neg fun hh => he (ha e hh.1))
    (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨h1, h4⟩, Complex.star_def,
    Complex.conj_mul'] at h
  have h' : ‖F a (dual a) a a one one‖ ^ 2 = 1 := by exact_mod_cast h
  rw [quantumDim_eq hP hU hD, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h',
    inv_one]

/-- A sum of terms with a common factor, over the labels satisfying a condition. -/
theorem sum_ite_mul_left (P : M → Prop) [DecidablePred P] (C : ℂ) (x : M → ℂ) :
    (∑ f, if P f then C * x f else 0) = C * ∑ f, if P f then x f else 0 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by rw [mul_ite, mul_zero]

/-- A change of the basis vectors of the fusion spaces by phases `g a b c`, which multiplies the
F-symbols by `g a b e * g e c u / (g b c f * g a f u)`, preserves unitarity. -/
theorem unitary_gauge {g : M → M → M → ℂ} (hg : ∀ a b c, ‖g a b c‖ = 1) (hU : Unitary N F) :
    Unitary N (fun a b c u e f =>
      g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) := by
  have hinv : ∀ a b c, (g a b c)⁻¹ = star (g a b c) := fun a b c => Complex.inv_eq_conj (hg a b c)
  have hmul : ∀ a b c, g a b c * star (g a b c) = 1 := fun a b c => by
    rw [Complex.star_def, Complex.mul_conj', hg]
    norm_num
  have erow : ∀ a b c u e e' f,
      g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f *
          star (g a b e' * g e' c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e' f) =
        g a b e * g e c u * star (g a b e') * star (g e' c u) *
          (F a b c u e f * star (F a b c u e' f)) := by
    intro a b c u e e' f
    simp only [hinv, star_mul, star_star]
    linear_combination
      (g a b e * g e c u * star (g a b e') * star (g e' c u) * F a b c u e f *
        star (F a b c u e' f) * (g a f u * star (g a f u))) * hmul b c f +
      (g a b e * g e c u * star (g a b e') * star (g e' c u) * F a b c u e f *
        star (F a b c u e' f)) * hmul a f u
  have ecol : ∀ a b c u e f f',
      star (g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) *
          (g a b e * g e c u * (g b c f')⁻¹ * (g a f' u)⁻¹ * F a b c u e f') =
        g b c f * g a f u * star (g b c f') * star (g a f' u) *
          (star (F a b c u e f) * F a b c u e f') := by
    intro a b c u e f f'
    simp only [hinv, star_mul, star_star]
    linear_combination
      (g b c f * g a f u * star (g b c f') * star (g a f' u) * star (F a b c u e f) *
        F a b c u e f' * (g e c u * star (g e c u))) * hmul a b e +
      (g b c f * g a f u * star (g b c f') * star (g a f' u) * star (F a b c u e f) *
        F a b c u e f') * hmul e c u
  refine ⟨fun a b c u e h1 h2 => ?_, fun a b c u e e' hne h1 h2 h3 h4 => ?_,
    fun a b c u f h1 h2 => ?_, fun a b c u f f' hne h1 h2 h3 h4 => ?_⟩
  · simp only [erow]
    rw [sum_ite_mul_left, hU.1 a b c u e h1 h2]
    linear_combination (g e c u * star (g e c u)) * hmul a b e + hmul e c u
  · simp only [erow]
    rw [sum_ite_mul_left, hU.2.1 a b c u e e' hne h1 h2 h3 h4, mul_zero]
  · simp only [ecol]
    rw [sum_ite_mul_left, hU.2.2.1 a b c u f h1 h2]
    linear_combination (g a f u * star (g a f u)) * hmul b c f + hmul a f u
  · simp only [ecol]
    rw [sum_ite_mul_left, hU.2.2.2 a b c u f f' hne h1 h2 h3 h4, mul_zero]

/-- Unitarity does not depend on the choice of unit basis vectors of the fusion spaces. -/
theorem unitary_gauge_iff {g : M → M → M → ℂ} (hg : ∀ a b c, ‖g a b c‖ = 1) :
    Unitary N (fun a b c u e f =>
        g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) ↔
      Unitary N F := by
  refine ⟨fun h => ?_, unitary_gauge hg⟩
  have hg0 : ∀ a b c, g a b c ≠ 0 := fun a b c h0 => by
    have := hg a b c
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have e : (fun a b c u e f => (g a b e)⁻¹ * (g e c u)⁻¹ * ((g b c f)⁻¹)⁻¹ * ((g a f u)⁻¹)⁻¹ *
      (g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f)) = F := by
    funext a b c u e f
    have n1 := hg0 a b e
    have n2 := hg0 e c u
    have n3 := hg0 b c f
    have n4 := hg0 a f u
    field_simp
  exact (congrArg (Unitary N) e).mp
    (unitary_gauge (g := fun a b c => (g a b c)⁻¹) (fun a b c => by rw [norm_inv, hg, inv_one]) h)

/-- If the F-symbols are unitary before and after a change of the basis vectors of the fusion
spaces by nonzero factors `g a b c`, then the change does not alter the absolute values of the
entries of the F-moves. -/
theorem norm_gauge_of_unitary {g : M → M → M → ℂ} (hg : ∀ a b c, N a b c → g a b c ≠ 0)
    (hU : Unitary N F)
    (hU' : Unitary N (fun a b c u e f =>
      g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f))
    {a b c u e f : M} (h1 : N a b e) (h2 : N e c u) (h3 : N a f u) (h4 : N b c f) :
    ‖g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f‖ = ‖F a b c u e f‖ := by
  classical
  have hp0 : ∀ e', N a b e' → N e' c u → g a b e' * g e' c u ≠ 0 := fun e' k1 k2 =>
    mul_ne_zero (hg _ _ _ k1) (hg _ _ _ k2)
  have hW : ∀ e' f', g a b e * g e c u * (g b c f')⁻¹ * (g a f' u)⁻¹ * F a b c u e f' *
      star (g a b e' * g e' c u * (g b c f')⁻¹ * (g a f' u)⁻¹ * F a b c u e' f') =
        g a b e * g e c u * star (g a b e' * g e' c u) *
          ((g b c f' * g a f' u)⁻¹ * star ((g b c f' * g a f' u)⁻¹) *
            (F a b c u e f' * star (F a b c u e' f'))) := by
    intro e' f'
    simp only [star_mul, mul_inv]
    ring
  have hstar : ∀ e', N a b e' → N e' c u →
      (∑ f', if N a f' u ∧ N b c f' then
        (g b c f' * g a f' u)⁻¹ * star ((g b c f' * g a f' u)⁻¹) *
          (F a b c u e f' * star (F a b c u e' f')) else 0) =
        if e = e' then (g a b e * g e c u)⁻¹ * star ((g a b e * g e c u)⁻¹) else 0 := by
    intro e' k1 k2
    by_cases he : e = e'
    · rw [← he, if_pos rfl]
      have h := hU'.1 a b c u e h1 h2
      simp only [hW] at h
      rw [sum_ite_mul_left] at h
      rw [star_inv₀, ← mul_inv]
      exact eq_inv_of_mul_eq_one_right h
    · rw [if_neg he]
      have h := hU'.2.1 a b c u e e' he h1 h2 k1 k2
      simp only [hW] at h
      rw [sum_ite_mul_left] at h
      exact (mul_eq_zero.1 h).resolve_left
        (mul_ne_zero (hp0 e h1 h2) (star_ne_zero.2 (hp0 e' k1 k2)))
  have hcol : ∀ f', N a f' u → N b c f' →
      (∑ e', if N a b e' ∧ N e' c u then star (F a b c u e' f') * F a b c u e' f else 0) =
        if f' = f then 1 else 0 := by
    intro f' k3 k4
    by_cases hf : f' = f
    · rw [hf, if_pos rfl]
      exact hU.2.2.1 a b c u f h3 h4
    · rw [if_neg hf]
      exact hU.2.2.2 a b c u f' f hf k3 k4 h3 h4
  have key : (g b c f * g a f u)⁻¹ * star ((g b c f * g a f u)⁻¹) * F a b c u e f =
      (g a b e * g e c u)⁻¹ * star ((g a b e * g e c u)⁻¹) * F a b c u e f := by
    calc (g b c f * g a f u)⁻¹ * star ((g b c f * g a f u)⁻¹) * F a b c u e f
        = ∑ f', if N a f' u ∧ N b c f' then
            (g b c f' * g a f' u)⁻¹ * star ((g b c f' * g a f' u)⁻¹) * F a b c u e f' *
              (if f' = f then 1 else 0) else 0 := by
          rw [Finset.sum_eq_single f (fun f' _ hf => by rw [if_neg hf, mul_zero, ite_self])
            (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨h3, h4⟩, if_pos rfl, mul_one]
      _ = ∑ f', ∑ e', if N a b e' ∧ N e' c u then
            (if N a f' u ∧ N b c f' then
              (g b c f' * g a f' u)⁻¹ * star ((g b c f' * g a f' u)⁻¹) *
                (F a b c u e f' * star (F a b c u e' f')) else 0) * F a b c u e' f
            else 0 := by
          refine Finset.sum_congr rfl fun f' _ => ?_
          by_cases hf : N a f' u ∧ N b c f'
          · rw [if_pos hf, ← hcol f' hf.1 hf.2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e' _ => ?_
            by_cases he : N a b e' ∧ N e' c u
            · rw [if_pos he, if_pos he, if_pos hf]
              ring
            · rw [if_neg he, if_neg he, mul_zero]
          · simp only [if_neg hf, zero_mul, ite_self, Finset.sum_const_zero]
      _ = ∑ e', ∑ f', if N a b e' ∧ N e' c u then
            (if N a f' u ∧ N b c f' then
              (g b c f' * g a f' u)⁻¹ * star ((g b c f' * g a f' u)⁻¹) *
                (F a b c u e f' * star (F a b c u e' f')) else 0) * F a b c u e' f
            else 0 := Finset.sum_comm
      _ = ∑ e', if N a b e' ∧ N e' c u then
            (if e = e' then (g a b e * g e c u)⁻¹ * star ((g a b e * g e c u)⁻¹) else 0) *
              F a b c u e' f else 0 := by
          refine Finset.sum_congr rfl fun e' _ => ?_
          by_cases he : N a b e' ∧ N e' c u
          · simp only [if_pos he]
            rw [← Finset.sum_mul, hstar e' he.1 he.2]
          · simp only [if_neg he, Finset.sum_const_zero]
      _ = (g a b e * g e c u)⁻¹ * star ((g a b e * g e c u)⁻¹) * F a b c u e f := by
          rw [Finset.sum_eq_single e
            (fun e' _ he => by rw [if_neg (Ne.symm he), zero_mul, ite_self])
            (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨h1, h2⟩, if_pos rfl]
  by_cases hF : F a b c u e f = 0
  · rw [hF, mul_zero]
  · have hnorm := congrArg norm (mul_right_cancel₀ hF key)
    rw [norm_mul, norm_mul, norm_star, norm_star, norm_inv, norm_inv] at hnorm
    have hpq : ‖g b c f * g a f u‖⁻¹ = ‖g a b e * g e c u‖⁻¹ :=
      (mul_self_inj (by positivity) (by positivity)).1 hnorm
    rw [show g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f =
        g a b e * g e c u * (g b c f * g a f u)⁻¹ * F a b c u e f by rw [mul_inv]; ring,
      norm_mul, norm_mul, norm_inv, hpq,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (hp0 e h1 h2)), one_mul]

end Anyon
