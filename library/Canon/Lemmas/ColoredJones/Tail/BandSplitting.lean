/-
Splitting bands of strands of colour one into single strands.
-/
import Canon.Lemmas.ColoredJones.Tail.BandFusion
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Logic.Equiv.Sum

/-!
# Splittings

A band splits into a family of single strands when an invertible matrix between their states is
made of band maps.  Every band of a strand of colour `j` and `r` strands of colour `1` splits,
with the colours of the expansion of `S_j X ^ r` in Chebyshev polynomials.

## Main definitions

* `Diagram.PD.SplitsInto`: a band splits into single strands.
-/

open Finset PowerSeries Matrix

namespace Diagram

namespace PD

variable {R : Type*} [CommRing R] {η A : Rˣ} {φ : PowerSeries ℤ →+* R}

variable (η A φ) in
/-- A band splits into the strands of colours `e k`: an invertible matrix between the states,
each block of which is a band map. -/
def SplitsInto (L : List ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℕ) : Prop :=
  ∃ (F : Matrix (BandState L) (Σ k, BandState [e k]) R)
    (G : Matrix (Σ k, BandState [e k]) (BandState L) R),
    G * F = 1 ∧ F * G = 1 ∧ ∀ k, IsBandMap η A φ L [e k] fun u s => F u ⟨k, s⟩

/-- The identity is a band map. -/
theorem isBandMap_id (L : List ℕ) :
    IsBandMap η A φ L L fun u w => if u = w then 1 else 0 where
  under pos M u v t y := by simp
  over pos M u v x t := by simp
  charge u t h := if_neg fun h' => h (by rw [h'])

/-- Band maps compose. -/
theorem IsBandMap.comp {L L' L'' : List ℕ} {F : BandState L → BandState L' → R}
    {F' : BandState L' → BandState L'' → R} (hF : IsBandMap η A φ L L' F)
    (hF' : IsBandMap η A φ L' L'' F') :
    IsBandMap η A φ L L'' fun u t => ∑ w, F u w * F' w t where
  under pos M u v t y := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    simp only [← mul_assoc, ← sum_mul, hF.under]
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, hF'.under]
    simp only [mul_sum]
    rw [sum_comm]
  over pos M u v x t := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    simp only [← mul_assoc, ← sum_mul, hF.over]
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, hF'.over]
    simp only [mul_sum]
    rw [sum_comm]
  charge u t h := by
    refine sum_eq_zero fun w _ => ?_
    by_cases h' : bandCharge L u = bandCharge L' w
    · rw [hF'.charge w t (h' ▸ h), mul_zero]
    · rw [hF.charge u w h', zero_mul]

/-- A single strand is split. -/
theorem splitsInto_singleton (j : ℕ) : SplitsInto η A φ [j] fun _ : Unit => j := by
  refine ⟨Matrix.of fun u s => if u = s.2 then 1 else 0,
    Matrix.of fun s u => if s.2 = u then 1 else 0, ?_, ?_,
    fun _ => isBandMap_id [j]⟩
  · ext ⟨⟨⟩, s⟩ ⟨⟨⟩, s'⟩
    simp [Matrix.mul_apply, Matrix.one_apply]
  · ext u u'
    rcases eq_or_ne u u' with h | h <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, h]

/-- A band that maps invertibly to one band splits as that band does. -/
theorem SplitsInto.of_map {L L₁ : List ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → ℕ}
    (h : SplitsInto η A φ L₁ e) {Φ : Matrix (BandState L) (BandState L₁) R}
    {Γ : Matrix (BandState L₁) (BandState L) R} (hΓΦ : Γ * Φ = 1) (hΦΓ : Φ * Γ = 1)
    (hΦ : IsBandMap η A φ L L₁ Φ) : SplitsInto η A φ L e := by
  obtain ⟨F, G, hGF, hFG, hF⟩ := h
  exact ⟨Φ * F, G * Γ, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Γ, hΓΦ, Matrix.one_mul, hGF],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc F, hFG, Matrix.one_mul, hΦΓ],
    fun k => hΦ.comp (hF k)⟩

/-- A band that maps invertibly to two bands splits into the strands of both. -/
theorem SplitsInto.of_two {L L₁ L₂ : List ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {e : ι → ℕ} {g : κ → ℕ} (h₁ : SplitsInto η A φ L₁ e)
    (h₂ : SplitsInto η A φ L₂ g) {Φ₁ : Matrix (BandState L) (BandState L₁) R}
    {Φ₂ : Matrix (BandState L) (BandState L₂) R} {Γ₁ : Matrix (BandState L₁) (BandState L) R}
    {Γ₂ : Matrix (BandState L₂) (BandState L) R} (h11 : Γ₁ * Φ₁ = 1) (h22 : Γ₂ * Φ₂ = 1)
    (h12 : Γ₁ * Φ₂ = 0) (h21 : Γ₂ * Φ₁ = 0) (hsum : Φ₁ * Γ₁ + Φ₂ * Γ₂ = 1)
    (hΦ₁ : IsBandMap η A φ L L₁ Φ₁) (hΦ₂ : IsBandMap η A φ L L₂ Φ₂) :
    SplitsInto η A φ L (Sum.elim e g) := by
  obtain ⟨F, G, hGF, hFG, hF⟩ := h₁
  obtain ⟨F', G', hGF', hFG', hF'⟩ := h₂
  obtain ⟨E, hE⟩ : ∃ E : (Σ k, BandState [Sum.elim e g k]) ≃
      (Σ k, BandState [e k]) ⊕ (Σ k, BandState [g k]),
      E = Equiv.sumSigmaDistrib fun k => BandState [Sum.elim e g k] := ⟨_, rfl⟩
  refine ⟨(fromCols (Φ₁ * F) (Φ₂ * F')).submatrix id E,
    (fromRows (G * Γ₁) (G' * Γ₂)).submatrix E id, ?_, ?_, ?_⟩
  · rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, fromRows_mul_fromCols,
      Matrix.mul_assoc, ← Matrix.mul_assoc Γ₁, h11, Matrix.one_mul, hGF,
      Matrix.mul_assoc, ← Matrix.mul_assoc Γ₁, h12, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_assoc, ← Matrix.mul_assoc Γ₂, h21, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_assoc, ← Matrix.mul_assoc Γ₂, h22, Matrix.one_mul, hGF', fromBlocks_one,
      submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, fromCols_mul_fromRows, Matrix.mul_assoc,
      ← Matrix.mul_assoc F, hFG, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F', hFG',
      Matrix.one_mul, hsum, submatrix_id_id]
  · subst hE
    rintro (k | k)
    · exact hΦ₁.comp (hF k)
    · exact hΦ₂.comp (hF' k)

/-- The product of two extended matrices over the sources. -/
theorem sum_extend_extend {a b e e' : ℕ} (t : List ℕ) (G : BandState [a, b] → BandState [e] → R)
    (F : BandState [a, b] → BandState [e'] → R) (w : BandState (e :: t))
    (w' : BandState (e' :: t)) :
    ∑ u, BandState.extend t G u w * BandState.extend t F u w' =
      if w.2 = w'.2 then ∑ u, G u (w.1, ()) * F u (w'.1, ()) else 0 := by
  obtain ⟨w0, wt⟩ := w'
  rw [sum_extend_left, sum_bandState_pair]
  simp only [BandState.extend, ite_mul, zero_mul, eq_comm (a := wt)]
  split_ifs with h
  · rfl
  · simp

/-- The product of two extended matrices over the targets. -/
theorem sum_extend_extend' {a b e : ℕ} (t : List ℕ) (F G : BandState [a, b] → BandState [e] → R)
    (u u' : BandState (a :: b :: t)) :
    ∑ w, BandState.extend t F u w * BandState.extend t G u' w =
      if u.2.2 = u'.2.2 then ∑ w, F (u.1, u.2.1, ()) w * G (u'.1, u'.2.1, ()) w else 0 := by
  rw [sum_extend_right, sum_bandState_singleton]
  simp only [BandState.extend, mul_ite, mul_zero, eq_comm (a := u'.2.2)]
  split_ifs <;> simp

/-- A pair of strands of colours `j` and `1`, with `1 - q ^ (j + 1)` inverted, fuses into
`j + 1` and, for positive `j`, `j - 1`. -/
theorem exists_splitsInto_step (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (t : List ℕ) (j : ℕ) :
    (j = 0 → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → ℕ},
      SplitsInto η A φ ((j + 1) :: t) e → SplitsInto η A φ (j :: 1 :: t) e) ∧
    (∀ i, j = i + 1 → ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {e : ι → ℕ} {g : κ → ℕ}, SplitsInto η A φ ((j + 1) :: t) e →
      SplitsInto η A φ (i :: t) g → SplitsInto η A φ (j :: 1 :: t) (Sum.elim e g)) := by
  obtain ⟨c, hc⟩ := (isUnit_qBracket_succ (φ := φ) j).exists_left_inv
  let Γp : BandState [j, 1] → BandState [j + 1] → R := fun u w =>
    c * fusionPlusInv η A j w.1 u.1 u.2.1
  have hΦ := (isBandMap_plusMap (η := η) hφ j).extend t
  have hpp : ∀ w w' : BandState [j + 1], ∑ u, Γp u w * plusMap η A φ j u w' =
      if w = w' then 1 else 0 := fun w w' => by
    have h := sum_fusionPlusInv_fusionPlus (η := η) hφ j w.1 w'.1 (Nat.le_of_lt_succ w'.1.2)
    simp only [← Fin.sum_univ_eq_sum_range] at h
    rw [sum_bandState_pair]
    simp only [Γp, plusMap, mul_assoc, ← mul_sum]
    rw [h, mul_ite, hc, mul_zero]
    exact if_congr (by simp [Prod.ext_iff, Fin.ext_iff]) rfl rfl
  have hcompl : ∀ u u' : BandState [j, 1],
      ∑ w, plusMap η A φ j u w * Γp u' w + c * ∑ M ∈ range j,
        fusionMinus η A j u.1 u.2.1 M * fusionMinusInv η A φ j M u'.1 u'.2.1 =
      if u = u' then 1 else 0 := fun u u' => by
    have h := sum_fusion_completeness (η := η) hφ j u.1 u.2.1 u'.1 u'.2.1
      (Nat.le_of_lt_succ u.1.2) (Nat.le_of_lt_succ u.2.1.2) (Nat.le_of_lt_succ u'.1.2)
      (Nat.le_of_lt_succ u'.2.1.2)
    rw [sum_bandState_singleton]
    simp only [Γp, plusMap, mul_left_comm _ c, ← mul_sum, ← mul_add,
      Fin.sum_univ_eq_sum_range fun M => fusionPlus η A φ j u.1 u.2.1 M *
        fusionPlusInv η A j M u'.1 u'.2.1]
    rw [h, mul_ite, hc, mul_zero]
    exact if_congr (by simp [Prod.ext_iff, Fin.ext_iff]) rfl rfl
  refine ⟨fun hj ι _ _ e h => ?_, fun i hi ι κ _ _ _ _ e g h₁ h₂ => ?_⟩
  · subst hj
    refine h.of_map (Φ := Matrix.of (BandState.extend t (plusMap η A φ 0)))
      (Γ := Matrix.of fun w u => BandState.extend t Γp u w) ?_ ?_ hΦ
    · ext w w'
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [sum_extend_extend, hpp, ← ite_and]
      exact if_congr (by simp [Prod.ext_iff, and_comm]) rfl rfl
    · ext u u'
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      have h := hcompl (u.1, u.2.1, ()) (u'.1, u'.2.1, ())
      simp only [sum_range_zero, mul_zero, add_zero] at h
      rw [sum_extend_extend']
      rw [h, ← ite_and]
      exact if_congr (by simp [Prod.ext_iff, and_comm, and_assoc]) rfl rfl
  · subst hi
    let Γm : BandState [i + 1, 1] → BandState [i] → R := fun u w =>
      c * fusionMinusInv η A φ (i + 1) w.1 u.1 u.2.1
    refine h₁.of_two h₂ (Φ₁ := Matrix.of (BandState.extend t (plusMap η A φ (i + 1))))
      (Φ₂ := Matrix.of (BandState.extend t (minusMap η A i)))
      (Γ₁ := Matrix.of fun w u => BandState.extend t Γp u w)
      (Γ₂ := Matrix.of fun w u => BandState.extend t Γm u w) ?_ ?_ ?_ ?_ ?_ hΦ
      ((isBandMap_minusMap (η := η) hφ i).extend t)
    · ext w w'
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [sum_extend_extend, hpp, ← ite_and]
      exact if_congr (by simp [Prod.ext_iff, and_comm]) rfl rfl
    · ext w w'
      have h := sum_fusionMinusInv_fusionMinus (η := η) hφ (i + 1) w.1 w'.1 w'.1.2
      simp only [← Fin.sum_univ_eq_sum_range] at h
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [sum_extend_extend, sum_bandState_pair]
      simp only [Γm, minusMap, mul_assoc, ← mul_sum, h, mul_ite, hc, mul_zero, ← ite_and]
      exact if_congr (by simp [Prod.ext_iff, Fin.ext_iff, and_comm]) rfl rfl
    · ext w w'
      have h := sum_fusionPlusInv_fusionMinus (η := η) (A := A) (i + 1) w.1 w'.1 w'.1.2
      simp only [← Fin.sum_univ_eq_sum_range] at h
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      rw [sum_extend_extend, sum_bandState_pair]
      simp only [Γp, minusMap, mul_assoc, ← mul_sum, h, mul_zero, ite_self]
    · ext w w'
      have h := sum_fusionMinusInv_fusionPlus (η := η) (A := A) (φ := φ) (i + 1) w.1 w'.1
        (Nat.le_of_lt_succ w'.1.2)
      simp only [← Fin.sum_univ_eq_sum_range] at h
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      rw [sum_extend_extend, sum_bandState_pair]
      simp only [Γm, plusMap, mul_assoc, ← mul_sum, h, mul_zero, ite_self]
    · ext u u'
      have h := hcompl (u.1, u.2.1, ()) (u'.1, u'.2.1, ())
      have hm : ∑ w, minusMap η A i (u.1, u.2.1, ()) w * Γm (u'.1, u'.2.1, ()) w =
          c * ∑ M ∈ range (i + 1), fusionMinus η A (i + 1) u.1 u.2.1 M *
            fusionMinusInv η A φ (i + 1) M u'.1 u'.2.1 := by
        rw [sum_bandState_singleton]
        simp only [Γm, minusMap, mul_left_comm _ c, ← mul_sum,
          ← Fin.sum_univ_eq_sum_range]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [sum_extend_extend', sum_extend_extend']
      rw [hm]
      split_ifs with h1 h2
      · rw [h, if_pos (by rw [h2])]
      · rw [h, if_neg fun h3 => h2 ?_]
        simp only [Prod.ext_iff] at h3 ⊢
        exact ⟨h3.1, h3.2.1, h1⟩
      · exact absurd (by rw [‹u = u'›]) h1
      · exact add_zero _

/-- **Splitting.**  A strand of colour `j` with `r` strands of colour `1` splits into the strands
of the colours of `S_j X ^ r`. -/
theorem exists_splitsInto (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) :
    ∀ r j : ℕ, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (e : ι → ℕ),
      SplitsInto η A φ (j :: List.replicate r 1) e ∧
        ∑ k, Polynomial.Chebyshev.S ℤ (e k) = Polynomial.Chebyshev.S ℤ j * Polynomial.X ^ r := by
  intro r
  induction r with
  | zero => exact fun j => ⟨Unit, inferInstance, inferInstance, _, splitsInto_singleton j, by simp⟩
  | succ r ih =>
    intro j
    rw [List.replicate_succ]
    have hstep := exists_splitsInto_step (η := η) hφ (List.replicate r 1) j
    rcases j with _ | i
    · obtain ⟨ι, _, _, e, he, hpoly⟩ := ih 1
      exact ⟨ι, inferInstance, inferInstance, e, hstep.1 rfl he, by
        rw [hpoly, pow_succ']; simp⟩
    · obtain ⟨ι, _, _, e, he, hpoly⟩ := ih (i + 2)
      obtain ⟨κ, _, _, g, hg, hpoly'⟩ := ih i
      refine ⟨ι ⊕ κ, inferInstance, inferInstance, Sum.elim e g, hstep.2 i rfl he hg, ?_⟩
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, hpoly, hpoly', pow_succ']
      push_cast
      rw [Polynomial.Chebyshev.S_add_two]
      ring

end PD

end Diagram
