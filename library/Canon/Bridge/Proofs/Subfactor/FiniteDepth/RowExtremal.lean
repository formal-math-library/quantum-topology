import Canon.Bridge.Proofs.Subfactor.FiniteDepth.RowDepth
import Canon.Other.Proofs.Lemmas.Subfactor.MinimalProjection
import Mathlib.Analysis.Complex.Order

/-!
# The trace of a stationary row is extreme

Let a row of finite dimensional algebras with Jones projections start with the scalars and have the
unit in some basic ideal. Then there is one number `K` such that any two minimal projections of a
level are joined by a non-zero corner `K` levels higher. A minimal projection below another one a
level higher has at least `τ` times its trace, so a tracial positive functional below the trace has
its ratio to the trace contracted by a fixed factor over `K` levels, and is a multiple of it.

No eigenvector of the principal graph is used.

## Main results

* `Canon.Subfactor.IsRowData.exists_forall_linked`
* `Canon.Subfactor.IsRowData.exists_eq_mul_trace`
-/

noncomputable section

open scoped ComplexOrder

namespace Canon.Subfactor

universe u

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {e : ∀ k, A (k + 2)} {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {φ : ∀ k, A k →ₗ[ℂ] ℂ} {τ : ℝ}

/-- Two elements of a level are linked at distance `K` if the corner between their images `K`
levels higher is not zero. -/
def Linked (ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)) : ℕ → ∀ L : ℕ, A L → A L → Prop
  | 0, L, p, q => ∃ x : A L, p * x * q ≠ 0
  | K + 1, L, p, q => Linked ι K (L + 1) (ι L p) (ι L q)

namespace Linked

/-- Linking passes from products to their middle factors. -/
theorem of_mul {K L : ℕ} {p q a b c d : A L} (h : Linked ι K L (a * p * b) (c * q * d)) :
    Linked ι K L p q := by
  induction K generalizing L with
  | zero =>
    obtain ⟨x, hx⟩ := h
    refine ⟨b * x * c, fun h0 => hx ?_⟩
    calc a * p * b * x * (c * q * d) = a * (p * (b * x * c) * q) * d := by noncomm_ring
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  | succ K ih => exact ih (L := L + 1) (by simpa only [Linked, map_mul] using h)

/-- Two linked sums have a linked pair of summands. -/
theorem exists_of_sum {K L : ℕ} {m n : ℕ} {s : Fin m → A L} {t : Fin n → A L}
    (h : Linked ι K L (∑ i, s i) (∑ j, t j)) : ∃ i j, Linked ι K L (s i) (t j) := by
  induction K generalizing L with
  | zero =>
    obtain ⟨x, hx⟩ := h
    by_contra! hall
    refine hx ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ =>
      not_ne_iff.1 fun hne => hall i j ⟨x, hne⟩
  | succ K ih => exact ih (L := L + 1) (by simpa only [Linked, map_sum] using h)

end Linked

namespace IsRowData

variable (h : IsRowData e ι φ τ)

include h

/-- Projections linked at `K` levels higher are linked one level higher still. -/
theorem linked_succ {K L : ℕ} {p q : A L} (hpq : Linked ι K L p q) :
    Linked ι (K + 1) L p q := by
  induction K generalizing L with
  | zero =>
    obtain ⟨x, hx⟩ := hpq
    exact ⟨ι L x, fun h0 => hx (h.map_injective L (by rw [map_mul, map_mul, h0, map_zero]))⟩
  | succ K ih => exact ih (L := L + 1) hpq

/-- Linking persists at all higher levels. -/
theorem linked_mono {K K' L : ℕ} (hK : K ≤ K') {p q : A L} (hpq : Linked ι K L p q) :
    Linked ι K' L p q := by
  induction K', hK using Nat.le_induction with
  | base => exact hpq
  | succ K' _ ih => exact h.linked_succ ih

/-- Linking is kept by `r ↦ r e`, two levels up. -/
theorem linked_reflect {K L : ℕ} {r s : A L} (hrs : Linked ι K L r s) :
    Linked ι K (L + 2) (ι (L + 1) (ι L r) * e L) (ι (L + 1) (ι L s) * e L) := by
  induction K generalizing L with
  | zero =>
    obtain ⟨x, hx⟩ := hrs
    refine ⟨ι (L + 1) (ι L x) * e L, fun h0 => hx ?_⟩
    rw [h.map_map_mul_proj_mul, h.map_map_mul_proj_mul] at h0
    exact h.eq_of_map_map_mul_proj (h0.trans (by simp))
  | succ K ih =>
    have key : ∀ r : A L, ι (L + 2) (ι (L + 1) (ι L r)) * e (L + 1) =
        ((τ : ℂ)⁻¹ • e (L + 1)) * ι (L + 2) (ι (L + 1) (ι L r) * e L) * e (L + 1) := by
      intro r
      rw [map_mul, smul_mul_assoc, smul_mul_assoc, ← mul_assoc (e (L + 1)), h.commute (L + 1),
        mul_assoc _ (e (L + 1)), mul_assoc, h.proj_mul_map_proj_mul_proj, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 h.pos.ne'), one_smul]
    have h1 := ih (L := L + 1) hrs
    rw [key r, key s] at h1
    exact h1.of_mul

variable [∀ k, FiniteDimensional ℂ (A k)] [∀ k, StarModule ℂ (A k)]

/-- An element with corner `z e` at the Jones projection, `φ z ≠ 0`, is a middle factor of the
reflection of a minimal projection. -/
theorem exists_reflect_factor {k : ℕ} {y : A (k + 2)} {z : A k}
    (hy : e k * y * e k = ι (k + 1) (ι k z) * e k) (hz : φ k z ≠ 0) :
    ∃ r : A k, IsMinimalProjection r ∧
      ∃ a b : A (k + 2), ι (k + 1) (ι k r) * e k = a * y * b := by
  obtain ⟨m, q, hq, -, hsum⟩ := exists_isMinimalProjection_sum_eq (p := (1 : A k)) (.one _)
  obtain ⟨i, hi⟩ : ∃ i, φ k (q i * z) ≠ 0 := by
    by_contra! hall
    refine hz ?_
    rw [← one_mul z, ← hsum, Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun i _ => hall i
  obtain ⟨t, ht⟩ := (hq i).exists_mul_mul_eq_smul (h.trace_pos k) z
  have ht0 : t ≠ 0 := by
    rintro rfl
    have h1 : φ k (q i * z * q i) = 0 := by rw [ht, zero_smul, map_zero]
    rw [h.trace_mul_comm, ← mul_assoc, (hq i).1.isIdempotentElem.eq] at h1
    exact hi h1
  set R := ι (k + 1) (ι k (q i)) * e k with hR
  have hRe : R * e k = R := by rw [hR, mul_assoc, h.proj_mul_self]
  have heR : e k * R = R := by
    rw [hR, ← mul_assoc, h.commute, mul_assoc, h.proj_mul_self]
  refine ⟨q i, hq i, t⁻¹ • R, R, ?_⟩
  calc R = t⁻¹ • (ι (k + 1) (ι k (q i * z * q i)) * e k) := by
        rw [ht, map_smul, map_smul, smul_mul_assoc, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    _ = t⁻¹ • (R * (e k * y * e k) * R) := by
        rw [hy, hR, h.map_map_mul_proj_mul, h.map_map_mul_proj_mul]
    _ = t⁻¹ • R * y * R := by
        rw [show R * (e k * y * e k) * R = R * e k * y * (e k * R) by noncomm_ring, hRe, heR,
          smul_mul_assoc, smul_mul_assoc]

/-- A minimal projection of the next level is, one level up, a factor of a reflection. -/
theorem exists_factor_succ {k : ℕ} {p : A (k + 1)} (hp : IsMinimalProjection p) :
    ∃ r : A k, IsMinimalProjection r ∧
      ∃ a b, ι (k + 1) (ι k r) * e k = a * ι (k + 1) p * b := by
  obtain ⟨z, hz, hz'⟩ := h.exists_expectation k p
  refine h.exists_reflect_factor hz' ?_
  have h1 := hz 1
  rw [one_mul, map_one, one_mul] at h1
  rw [h1]
  have h2 := h.trace_pos _ p hp.2.1
  rw [hp.1.isSelfAdjoint.star_eq, hp.1.isIdempotentElem.eq] at h2
  exact h2.ne'

/-- A minimal projection of a level equal to its basic ideal is a factor of a reflection. -/
theorem exists_factor_of_one_mem {k : ℕ} (h1 : (1 : A (k + 2)) ∈ basicIdeal e (k + 2))
    {p : A (k + 2)} (hp : IsMinimalProjection p) :
    ∃ r : A k, IsMinimalProjection r ∧
      ∃ a b, ι (k + 1) (ι k r) * e k = a * p * b := by
  obtain ⟨a, ha⟩ : ∃ a, p * a * e k ≠ 0 := by
    by_contra! hall
    have : ∀ x ∈ basicIdeal e (k + 2), p * x = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨⟨a, b⟩, rfl⟩ := hx
        rw [← mul_assoc, ← mul_assoc, hall, zero_mul]
      | zero => simp
      | add _ _ _ _ hx hy => rw [mul_add, hx, hy, add_zero]
      | smul r _ _ hx => rw [mul_smul_comm, hx, smul_zero]
    exact hp.2.1 (by simpa using this 1 h1)
  obtain ⟨z, hz⟩ := h.exists_eq_of_mem_corner (star a * p * a)
  have hz0 : φ k z ≠ 0 := fun h0 => by
    have hpos := h.trace_pos _ _ ha
    rw [show star (p * a * e k) * (p * a * e k) = e k * (star a * p * a) * e k by
      rw [star_mul, star_mul, hp.1.isSelfAdjoint.star_eq, h.proj_star,
        show e k * (star a * p) * (p * a * e k) = e k * (star a * (p * p) * a) * e k by
          noncomm_ring, hp.1.isIdempotentElem.eq],
      hz, h.markov, h.trace_map, h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨r, hr, b, c, hbc⟩ := h.exists_reflect_factor hz hz0
  exact ⟨r, hr, b * star a, a * c, by rw [hbc]; noncomm_ring⟩

variable (h₀ : ∀ x : A 0, ∃ c : ℂ, x = c • 1)

include h₀

/-- Any two minimal projections of a level are linked at some distance. -/
theorem exists_linked (L : ℕ) : ∃ K, ∀ p q : A L, IsMinimalProjection p → IsMinimalProjection q →
    Linked ι K L p q := by
  induction L with
  | zero =>
    refine ⟨0, fun p q hp hq => ⟨1, ?_⟩⟩
    obtain ⟨c, rfl⟩ := h₀ p
    obtain ⟨d, rfl⟩ := h₀ q
    have hc : c ≠ 0 := fun h0 => hp.2.1 (by rw [h0, zero_smul])
    rw [mul_one, smul_mul_assoc, one_mul]
    exact smul_ne_zero hc hq.2.1
  | succ L ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K + 1, fun p q hp hq => ?_⟩
    obtain ⟨r, hr, a, b, hab⟩ := h.exists_factor_succ hp
    obtain ⟨s, hs, c, d, hcd⟩ := h.exists_factor_succ hq
    have h1 := h.linked_reflect (hK r s hr hs)
    rw [hab, hcd] at h1
    exact h1.of_mul

/-- Once the unit lies in a basic ideal, one distance links all levels. -/
theorem exists_forall_linked (hd : ∃ k, (1 : A k) ∈ basicIdeal e k) :
    ∃ K, ∀ (L : ℕ) (p q : A L), IsMinimalProjection p → IsMinimalProjection q →
      Linked ι K L p q := by
  obtain ⟨d, hd⟩ := hd
  choose K hK using h.exists_linked h₀
  refine ⟨(Finset.range (d + 2)).sup K, fun L => ?_⟩
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro p q hp hq
    by_cases hL : L < d + 2
    · exact h.linked_mono (Finset.le_sup (Finset.mem_range.2 hL)) (hK L p q hp hq)
    · obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
      have h1 := h.one_mem_basicIdeal_of_le (by omega : d ≤ m + 2) hd
      obtain ⟨r, hr, a, b, hab⟩ := h.exists_factor_of_one_mem h1 hp
      obtain ⟨s, hs, c, d', hcd⟩ := h.exists_factor_of_one_mem h1 hq
      have h2 := h.linked_reflect (ih m (by omega) r s hr hs)
      rw [hab, hcd] at h2
      exact h2.of_mul

omit h₀

omit [∀ k, FiniteDimensional ℂ (A k)] [∀ k, StarModule ℂ (A k)] in
/-- A non-zero projection has positive trace. -/
theorem trace_proj_pos {k : ℕ} {p : A k} (hp : IsStarProjection p) (h0 : p ≠ 0) :
    0 < φ k p := by
  have h1 := h.trace_pos k p h0
  rwa [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at h1

/-- A non-zero projection below a minimal one a level higher has at least `τ` times its trace. -/
theorem mul_trace_le {k : ℕ} {p : A k} {s : A (k + 1)} (hp : IsMinimalProjection p)
    (hs : IsStarProjection s) (hs0 : s ≠ 0) (hsp : s * ι k p = s) :
    (τ : ℂ) * φ k p ≤ φ (k + 1) s := by
  obtain ⟨z, hz, hz'⟩ := h.exists_expectation k s
  obtain ⟨t, ht⟩ := hp.exists_mul_mul_eq_smul (h.trace_pos k) z
  have hps : ι k p * s = s := by
    simpa [hs.isSelfAdjoint.star_eq, (hp.1.map (ι k)).isSelfAdjoint.star_eq] using congrArg star hsp
  have hzt : z = t • p := by
    rw [← ht]
    refine sub_eq_zero.1 (h.eq_zero_of_trace_eq_zero ?_)
    have key : ∀ u, φ k (u * (p * z * p)) = φ k (u * z) := fun u => by
      rw [show u * (p * z * p) = u * p * z * p by noncomm_ring, h.trace_mul_comm,
        show p * (u * p * z) = p * u * p * z by noncomm_ring, hz, hz, map_mul (ι k),
        map_mul (ι k), mul_assoc (ι k p * ι k u), hps, h.trace_mul_comm, ← mul_assoc, hsp,
        h.trace_mul_comm]
    rw [mul_sub, map_sub, key, sub_self]
  have htp : φ (k + 1) s = t * φ k p := by
    have h1 := hz 1
    rwa [one_mul, map_one, one_mul, hzt, map_smul, smul_eq_mul, eq_comm] at h1
  have ht0 : t ≠ 0 := fun h0 => (h.trace_proj_pos hs hs0).ne' (by rw [htp, h0, zero_mul])
  set S := ι (k + 1) s with hSdef
  set G := ι (k + 1) (ι k p) with hGdef
  have hS : IsStarProjection S := hs.map _
  have hSG : S * G = S := by rw [hSdef, hGdef, ← map_mul, hsp]
  rw [hzt, map_smul, map_smul, smul_mul_assoc] at hz'
  set P := t⁻¹ • (S * e k * S) with hP
  have hPP : P * P = P := by
    rw [hP, smul_mul_smul_comm, show S * e k * S * (S * e k * S) = S * (e k * (S * S) * e k) * S by
      noncomm_ring, hS.isIdempotentElem.eq, hz', mul_smul_comm, smul_mul_assoc, ← mul_assoc S,
      hSG, smul_smul, mul_assoc t⁻¹, inv_mul_cancel₀ ht0, mul_one]
  have hφP : φ (k + 2) P = (τ : ℂ) * φ k p := by
    rw [hP, map_smul, h.trace_mul_comm, ← mul_assoc, hS.isIdempotentElem.eq, hSdef, h.markov, htp,
      smul_eq_mul]
    field_simp
  have ht' : star t = t := by
    have h2 := h.trace_proj_pos hs hs0
    rw [htp] at h2
    have h3 := h.trace_proj_pos hp.1 hp.2.1
    rw [Complex.pos_iff] at h2 h3
    rw [Complex.mul_im, ← h3.2, mul_zero, zero_add] at h2
    exact Complex.conj_eq_iff_im.2 ((mul_eq_zero.1 h2.2.symm).resolve_right h3.1.ne')
  have hPproj : IsStarProjection P := ⟨hPP, by
    show star P = P
    rw [hP, star_smul, star_inv₀, ht']
    simp only [star_mul, hS.isSelfAdjoint.star_eq, h.proj_star, mul_assoc]⟩
  have hSP : P * S = P := by
    rw [hP, smul_mul_assoc, mul_assoc (S * e k), hS.isIdempotentElem.eq]
  have hdiff : IsStarProjection (S - P) := hPproj.sub_of_mul_eq_left hS hSP
  rw [← hφP, ← h.trace_map (k + 1) s, ← hSdef, ← sub_nonneg, ← map_sub]
  rcases eq_or_ne (S - P) 0 with h0 | h0
  · rw [h0, map_zero]
  · exact (h.trace_proj_pos hdiff h0).le

include h₀

/-- In a stationary row, a tracial positive functional below the trace is a multiple of it. -/
theorem exists_eq_mul_trace (hd : ∃ k, (1 : A k) ∈ basicIdeal e k) (ψ : ∀ k, A k →ₗ[ℂ] ℂ)
    (hmap : ∀ k x, ψ (k + 1) (ι k x) = ψ k x) (htr : ∀ k x y, ψ k (x * y) = ψ k (y * x))
    (hpos : ∀ k x, 0 ≤ ψ k (star x * x) ∧ ψ k (star x * x) ≤ φ k (star x * x)) :
    ∃ c : ℂ, ∀ k x, ψ k x = c * φ k x := by
  obtain ⟨K, hK⟩ := h.exists_forall_linked h₀ hd
  let w : ∀ L, A L → ℝ := fun L p => (φ L p).re
  let ρ : ∀ L, A L → ℝ := fun L p => (ψ L p).re / w L p
  have hval : ∀ {L} {p : A L}, IsMinimalProjection p →
      0 < w L p ∧ 0 ≤ ρ L p ∧ ρ L p ≤ 1 ∧ ψ L p = (ρ L p : ℂ) * φ L p := by
    intro L p hp
    have h1 := hpos L p
    rw [hp.1.isSelfAdjoint.star_eq, hp.1.isIdempotentElem.eq] at h1
    obtain ⟨hw, hwim⟩ := Complex.pos_iff.1 (h.trace_proj_pos hp.1 hp.2.1)
    obtain ⟨h2, h2im⟩ := Complex.nonneg_iff.1 h1.1
    obtain ⟨h3, -⟩ := Complex.le_def.1 h1.2
    refine ⟨hw, div_nonneg h2 hw.le, (div_le_one hw).2 h3, Complex.ext ?_ ?_⟩
    · simp only [ρ, w, Complex.re_ofReal_mul]
      field_simp
    · simp [← h2im, ← hwim]
  let S : Set ℝ := {d | ∃ (L : ℕ) (p q : A L), IsMinimalProjection p ∧ IsMinimalProjection q ∧
    d = ρ L p - ρ L q}
  have hSb : BddAbove S := ⟨1, by
    rintro d ⟨L, p, q, hp, hq, rfl⟩
    linarith [(hval hp).2.2.1, (hval hq).2.1]⟩
  set D := sSup S with hDdef
  have hleD : ∀ {L} {p q : A L}, IsMinimalProjection p → IsMinimalProjection q →
      ρ L p - ρ L q ≤ D := fun hp hq => le_csSup hSb ⟨_, _, _, hp, hq, rfl⟩
  have key : ∀ (j L : ℕ) (p q : A L), IsMinimalProjection p → IsMinimalProjection q →
      Linked ι j L p q → ρ L p - ρ L q ≤ (1 - τ ^ (2 * j)) * D := by
    intro j
    induction j with
    | zero =>
      rintro L p q hp hq ⟨x, hx⟩
      obtain ⟨v, hv, hv'⟩ := hq.exists_partialIsometry_of_ne_zero (h.trace_pos L) hp hx
      have h1 : ρ L p = ρ L q := by
        simp only [ρ, w]
        rw [← hv, ← hv', htr, h.trace_mul_comm]
      simp [h1]
    | succ j ih =>
      intro L p q hp hq hpq
      obtain ⟨m, s, hs, hsorth, hssum⟩ := exists_isMinimalProjection_sum_eq (hp.1.map (ι L))
      obtain ⟨n, t, ht, htorth, htsum⟩ := exists_isMinimalProjection_sum_eq (hq.1.map (ι L))
      have hlink : Linked ι j (L + 1) (∑ i, s i) (∑ i, t i) := by
        rw [hssum, htsum]; exact hpq
      obtain ⟨i₀, j₀, h₀₀⟩ := hlink.exists_of_sum
      have hdec : ∀ {p : A L} (hp : IsMinimalProjection p) {m : ℕ} {s : Fin m → A (L + 1)},
          (∀ i, IsMinimalProjection (s i)) → (∀ i j, i ≠ j → s i * s j = 0) →
          ∑ i, s i = ι L p → ∃ a : Fin m → ℝ, (∀ i, τ ≤ a i) ∧ ∑ i, a i = 1 ∧
            ρ L p = ∑ i, a i * ρ (L + 1) (s i) := by
        intro p hp m s hs hsorth hssum
        have hw := (hval hp).1
        refine ⟨fun i => w (L + 1) (s i) / w L p, fun i => ?_, ?_, ?_⟩
        · rw [le_div_iff₀ hw]
          have hsp : s i * ι L p = s i := by
            rw [← hssum, Finset.mul_sum, Finset.sum_eq_single i (fun k _ hk => hsorth i k hk.symm)
              (by simp), (hs i).1.isIdempotentElem.eq]
          have := (Complex.le_def.1 (h.mul_trace_le hp (hs i).1 (hs i).2.1 hsp)).1
          rwa [Complex.re_ofReal_mul] at this
        · rw [← Finset.sum_div, div_eq_one_iff_eq hw.ne']
          simp only [w, ← Complex.re_sum, ← map_sum, hssum, h.trace_map]
        · have h1 : (ψ L p).re = ∑ i, w (L + 1) (s i) * ρ (L + 1) (s i) := by
            rw [← hmap, ← hssum, map_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [ρ]
            rw [mul_div_cancel₀ _ (hval (hs i)).1.ne']
          show (ψ L p).re / w L p = _
          rw [h1, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
      obtain ⟨a, ha, ha1, hpa⟩ := hdec hp hs hsorth hssum
      obtain ⟨b, hb, hb1, hqb⟩ := hdec hq ht htorth htsum
      have ha0 : ∀ i, 0 ≤ a i := fun i => h.pos.le.trans (ha i)
      have hb0 : ∀ i, 0 ≤ b i := fun i => h.pos.le.trans (hb i)
      have hD0 : 0 ≤ D := by simpa using hleD hp hp
      have e1 : ρ L p - ρ L q =
          ∑ i, ∑ k, a i * b k * (ρ (L + 1) (s i) - ρ (L + 1) (t k)) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hpa, hqb]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum, hb1, mul_one]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul, ← Finset.sum_mul, ha1, one_mul]
      have e2 : D - (ρ L p - ρ L q) =
          ∑ i, ∑ k, a i * b k * (D - (ρ (L + 1) (s i) - ρ (L + 1) (t k))) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [e1]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hb1,
          mul_one, ha1, one_mul]
      have e3 : τ ^ 2 * (τ ^ (2 * j) * D) ≤ D - (ρ L p - ρ L q) := by
        rw [e2]
        have hnn : ∀ i k, 0 ≤ a i * b k * (D - (ρ (L + 1) (s i) - ρ (L + 1) (t k))) := fun i k =>
          mul_nonneg (mul_nonneg (ha0 i) (hb0 k)) (sub_nonneg.2 (hleD (hs i) (ht k)))
        refine le_trans ?_ ((Finset.single_le_sum (fun k _ => hnn i₀ k) (Finset.mem_univ j₀)).trans
          (Finset.single_le_sum (f := fun i => ∑ k, a i * b k *
            (D - (ρ (L + 1) (s i) - ρ (L + 1) (t k))))
            (fun i _ => Finset.sum_nonneg fun k _ => hnn i k) (Finset.mem_univ i₀)))
        refine mul_le_mul ?_ ?_ (mul_nonneg (pow_nonneg h.pos.le _) hD0)
          (mul_nonneg (ha0 _) (hb0 _))
        · rw [sq]; exact mul_le_mul (ha i₀) (hb j₀) h.pos.le (ha0 i₀)
        · linarith [ih (L + 1) (s i₀) (t j₀) (hs i₀) (ht j₀) h₀₀]
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]
      linarith
  have hconst : ∀ {L} {p q : A L}, IsMinimalProjection p → IsMinimalProjection q →
      ρ L p - ρ L q ≤ 0 := by
    intro L p q hp hq
    have h1 : D ≤ (1 - τ ^ (2 * K)) * D := csSup_le ⟨_, L, p, q, hp, hq, rfl⟩ (by
      rintro d ⟨L, p, q, hp, hq, rfl⟩
      exact key K L p q hp hq (hK L p q hp hq))
    exact (hleD hp hq).trans (nonpos_of_mul_nonpos_right (by linarith) (pow_pos h.pos (2 * K)))
  refine ⟨ψ 0 1 / φ 0 1, fun k x => ?_⟩
  obtain ⟨m, r, hr, -, hsum⟩ := exists_isMinimalProjection_sum_eq (p := (1 : A k)) (.one _)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : x = 0 := by rw [← mul_one x, ← hsum]; simp
    simp [this]
  set c := ρ k (r ⟨0, hm⟩) with hc
  have hci : ∀ i, ψ k (r i) = (c : ℂ) * φ k (r i) := fun i => by
    rw [(hval (hr i)).2.2.2, show ρ k (r i) = c by
      linarith [hconst (hr i) (hr ⟨0, hm⟩), hconst (hr ⟨0, hm⟩) (hr i)]]
  have hall : ∀ y, ψ k y = (c : ℂ) * φ k y := fun y => by
    rw [← mul_one y, ← hsum, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨d, hd⟩ := (hr i).exists_mul_mul_eq_smul (h.trace_pos k) y
    have hf : ∀ f : A k →ₗ[ℂ] ℂ, (∀ a b, f (a * b) = f (b * a)) →
        f (y * r i) = d * f (r i) := fun f hf => by
      have h1 : f (r i * y * r i) = d * f (r i) := by rw [hd, map_smul, smul_eq_mul]
      rw [hf, ← mul_assoc, (hr i).1.isIdempotentElem.eq, hf] at h1
      exact h1
    rw [hf _ (htr k), hf _ (h.trace_mul_comm k), hci]
    ring
  have h01 : ∀ n, ψ n 1 = ψ 0 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, ← hmap n 1, map_one (ι n)]
  have hc' := hall 1
  rw [h01, h.trace_one] at hc'
  have hne : φ 0 1 ≠ 0 := fun h0 => by
    have h1 := h.trace_proj_pos (hr ⟨0, hm⟩).1 (hr ⟨0, hm⟩).2.1
    have : (1 : A 0) = 0 := h.eq_zero_of_trace_eq_zero (by simpa using h0)
    have h2 : (1 : A k) = 0 := by
      by_contra hne
      have h3 := h.trace_proj_pos (IsStarProjection.one (A k)) hne
      rw [h.trace_one, h0] at h3
      exact lt_irrefl _ h3
    rw [← mul_one (r ⟨0, hm⟩), h2, mul_zero, map_zero] at h1
    exact lt_irrefl _ h1
  rw [hc', mul_div_cancel_right₀ _ hne]
  exact hall x

end IsRowData

end Canon.Subfactor

end
