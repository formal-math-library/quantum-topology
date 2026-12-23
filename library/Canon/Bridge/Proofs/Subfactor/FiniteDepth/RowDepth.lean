import Canon.Other.Proofs.Lemmas.Subfactor.RowData
import Mathlib.Tactic.NoncommRing

/-!
# The Jones–Wenzl recursion makes a row of parameter above `1/4` stationary

In a row of algebras with Jones projections and a faithful Markov trace of parameter `τ` the
Jones–Wenzl projections `f` satisfy `e f e = r g e`, with `g` the previous one and `r` obeying
`r ↦ 1 - τ / r`, for as long as they do not vanish. For `1/4 < τ` this iteration cannot stay
positive, so some `f` vanishes: the unit lies in a basic ideal. No finiteness of the principal
graph and no bound on the dimensions is used.

## Main results

* `Canon.Subfactor.IsRowData.exists_one_mem_basicIdeal`
-/

noncomputable section

open scoped ComplexOrder

namespace Canon.Subfactor

universe u

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {e : ∀ k, A (k + 2)} {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {φ : ∀ k, A k →ₗ[ℂ] ℂ} {τ : ℝ}

namespace IsRowData

variable (h : IsRowData e ι φ τ)

include h

/-- The basic ideals keep the unit. -/
theorem one_mem_basicIdeal_of_le {k m : ℕ} (hkm : k ≤ m) (hk : (1 : A k) ∈ basicIdeal e k) :
    (1 : A m) ∈ basicIdeal e m := by
  induction m, hkm using Nat.le_induction with
  | base => exact hk
  | succ m _ ih => simpa using h.map_mem_basicIdeal ih

/-- A step of the Jones–Wenzl recursion. -/
theorem jonesWenzl_step [∀ k, StarModule ℂ (A k)] {k : ℕ} {f : A (k + 1)} {g : A k} {r : ℝ}
    (hr : 0 < r) (hf : IsStarProjection f) (hfI : 1 - f ∈ basicIdeal e (k + 1))
    (hfg : f * ι k g = f) (hefe : e k * ι (k + 1) f * e k = (r : ℂ) • (ι (k + 1) (ι k g) * e k)) :
    ∃ f' : A (k + 2), IsStarProjection f' ∧ 1 - f' ∈ basicIdeal e (k + 2) ∧
      f' * ι (k + 1) f = f' ∧
      e (k + 1) * ι (k + 2) f' * e (k + 1) =
        ((1 - τ / r : ℝ) : ℂ) • (ι (k + 2) (ι (k + 1) f) * e (k + 1)) ∧
      (τ : ℂ) * φ (k + 2) f' =
        ((1 - τ / r : ℝ) : ℂ) * ((τ : ℂ) * φ (k + 1) f) := by
  set F := ι (k + 1) f with hFdef
  set G := ι (k + 1) (ι k g) with hGdef
  have hF : IsStarProjection F := hf.map _
  have hFF : F * F = F := hF.isIdempotentElem.eq
  have hFG : F * G = F := by rw [hFdef, hGdef, ← map_mul, hfg]
  set x := F * e k * F with hxdef
  have hxs : star x = x := by
    simp only [hxdef, star_mul, hF.isSelfAdjoint.star_eq, h.proj_star, mul_assoc]
  have hxx : x * x = (r : ℂ) • x := by
    calc x * x = F * (e k * (F * F) * e k) * F := by simp only [hxdef, mul_assoc]
      _ = (r : ℂ) • (F * G * e k * F) := by
        simp only [hFF, hefe, mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = (r : ℂ) • x := by rw [hFG, hxdef]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  set P := (r : ℂ)⁻¹ • x with hPdef
  have hPs : star P = P := by
    rw [hPdef, star_smul, hxs, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hPP : P * P = P := by
    rw [hPdef, smul_mul_smul_comm, hxx, smul_smul, mul_assoc, inv_mul_cancel₀ hr0, mul_one]
  have hFP : F * P = P := by
    rw [hPdef, mul_smul_comm, hxdef]; simp only [← mul_assoc, hFF]
  have hPF : P * F = P := by
    rw [hPdef, smul_mul_assoc, hxdef, mul_assoc, hFF]
  refine ⟨F - P, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · show (F - P) * (F - P) = F - P
    rw [sub_mul, mul_sub, mul_sub, hFF, hFP, hPF, hPP]
    abel
  · show star (F - P) = F - P
    rw [star_sub, hF.isSelfAdjoint.star_eq, hPs]
  · have h1 : 1 - F ∈ basicIdeal e (k + 2) := by
      simpa [hFdef] using h.map_mem_basicIdeal hfI
    have h2 : P ∈ basicIdeal e (k + 2) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(F, F), rfl⟩)
    rw [show 1 - (F - P) = 1 - F + P by abel]
    exact add_mem h1 h2
  · rw [sub_mul, hFF, hPF]
  · set F₂ := ι (k + 2) F with hF2
    have hc : e (k + 1) * F₂ = F₂ * e (k + 1) := h.commute (k + 1) f
    have hF2F : F₂ * F₂ = F₂ := by rw [hF2, ← map_mul, hFF]
    have hP2 : ι (k + 2) P = (r : ℂ)⁻¹ • (F₂ * ι (k + 2) (e k) * F₂) := by
      rw [hPdef, map_smul, hxdef, map_mul, map_mul]
    have h1 : e (k + 1) * F₂ * e (k + 1) = F₂ * e (k + 1) := by
      rw [hc, mul_assoc, h.proj_mul_self]
    have h2 : e (k + 1) * (F₂ * ι (k + 2) (e k) * F₂) * e (k + 1) =
        (τ : ℂ) • (F₂ * e (k + 1)) := by
      calc e (k + 1) * (F₂ * ι (k + 2) (e k) * F₂) * e (k + 1)
          = (e (k + 1) * F₂) * ι (k + 2) (e k) * (F₂ * e (k + 1)) := by simp only [mul_assoc]
        _ = F₂ * (e (k + 1) * ι (k + 2) (e k) * e (k + 1)) * F₂ := by
          conv_lhs => rw [hc]; arg 2; rw [← hc]
          simp only [mul_assoc]
        _ = _ := by
          rw [h.proj_mul_map_proj_mul_proj, mul_smul_comm, smul_mul_assoc, mul_assoc, hc,
            ← mul_assoc, hF2F]
    rw [map_sub, hP2, mul_sub, sub_mul, h1, mul_smul_comm, smul_mul_assoc, h2, smul_smul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, sub_smul, one_smul,
      inv_mul_eq_div]
  · have h1 : φ (k + 2) x = (τ : ℂ) * φ (k + 1) f := by
      rw [hxdef, h.trace_mul_comm, ← mul_assoc, hFF, hFdef, h.markov]
    rw [map_sub, hPdef, map_smul, h1, hFdef, h.trace_map, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_div, smul_eq_mul]
    field_simp

/-- For a parameter above `1/4` the unit lies in a basic ideal. -/
theorem exists_one_mem_basicIdeal [∀ k, StarModule ℂ (A k)] (hτ : 1 / 4 < τ) :
    ∃ k, (1 : A k) ∈ basicIdeal e k := by
  by_contra! hnone
  have key : ∀ n : ℕ, ∃ (k : ℕ) (f : A (k + 1)) (g : A k) (r : ℝ), 0 < r ∧
      r ≤ 1 - n * (τ - 1 / 4) ∧ IsStarProjection f ∧ 1 - f ∈ basicIdeal e (k + 1) ∧
      f * ι k g = f ∧ e k * ι (k + 1) f * e k = (r : ℂ) • (ι (k + 1) (ι k g) * e k) := by
    intro n
    induction n with
    | zero =>
      exact ⟨0, 1, 1, 1, one_pos, by simp, .one _, by simp, by simp, by simp [h.proj_mul_self]⟩
    | succ n ih =>
      obtain ⟨k, f, g, r, hr, hrn, hf, hfI, hfg, hefe⟩ := ih
      obtain ⟨f', hf', hf'I, hf'g, hf'e, htr⟩ := h.jonesWenzl_step hr hf hfI hfg hefe
      have hne : ∀ {m : ℕ} {p : A m}, 1 - p ∈ basicIdeal e m → p ≠ 0 := by
        rintro m p hp rfl
        exact hnone m (by simpa using hp)
      have hpos : ∀ {m : ℕ} {p : A m}, IsStarProjection p → p ≠ 0 → 0 < (φ m p).re := by
        intro m p hp hp0
        have := h.trace_pos m p hp0
        rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at this
        exact (Complex.pos_iff.1 this).1
      have h1 := congrArg Complex.re htr
      rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h1
      have hr' : 0 < 1 - τ / r := by
        refine pos_of_mul_pos_left (h1 ▸ mul_pos h.pos (hpos hf' (hne hf'I))) ?_
        exact (mul_pos h.pos (hpos hf (hne hfI))).le
      refine ⟨k + 1, f', f, 1 - τ / r, hr', ?_, hf', hf'I, hf'g, hf'e⟩
      have hr1 : r ≤ 1 := hrn.trans (sub_le_self _ (by
        have : (0 : ℝ) < τ - 1 / 4 := sub_pos.2 hτ
        positivity))
      have h2 : τ - 1 / 4 ≤ r - (1 - τ / r) := by
        rw [show r - (1 - τ / r) = ((r - 1 / 2) ^ 2 + (τ - 1 / 4)) / r by field_simp; ring,
          le_div_iff₀ hr]
        nlinarith [sq_nonneg (r - 1 / 2)]
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (τ - 1 / 4))
  obtain ⟨k, f, g, r, hr, hrn, -⟩ := key n
  rw [div_lt_iff₀ (sub_pos.2 hτ)] at hn
  linarith

end IsRowData

end Canon.Subfactor

end
