/-
The Ohtsuki series of surgery on a framed link with nonzero linking determinant.
-/
import Canon.Bridge.Proofs.WRT.AlgebraicallySplitting
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.DiagonalSeries

/-!
# Ohtsuki's congruences for framed links with nonzero linking determinant

Split framed unknots make such a link algebraically split up to slides, so the series of the
split link, divided by those of the unknots, is congruent to `(|det| / p)` times the surgery
ratio in the colours of odd dimension.

## Main results

* `Canon.SpatialFramedLink.exists_series_oddColourValue`
-/

noncomputable section

open Finset CyclotomicAdic

namespace Canon.SpatialFramedLink

/-- Ohtsuki's congruences for surgery on a framed link with nonzero linking determinant. -/
theorem exists_series_oddColourValue (F : SpatialFramedLink) (h0 : F.linkingMatrix.det ≠ 0) :
    ∃ (x : PowerSeries ℚ) (P : ℕ), ∀ (p : ℕ) [Fact p.Prime], P < p →
      ∀ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (2 * p) → ∀ D : LinkDiagram, D.RepresentsFramed F →
        IsCongr p ((a : ℂ) ^ 4) ((p - 1) / 2) x
          ((jacobiSym (F.linkingMatrix.det.natAbs : ℤ) p : ℂ) * D.oddColourValue p a) := by
  classical
  obtain ⟨n, e, L, g, he, hg, hL, hdet, hval⟩ := F.exists_algebraicallySplit_oddColourValue h0
  obtain ⟨x, P, -, hx⟩ := L.exists_series_oddColourValue_of_diagonal g hg hL
  have hunknot : ∀ i, (framedUnknot (e i)).linkingMatrix = Matrix.diagonal fun _ => e i := fun i => by
    have : Subsingleton (Fin (framedUnknot (e i)).numComponents) := by
      rw [numComponents_framedUnknot]; infer_instance
    ext j k
    rw [linkingMatrix_framedUnknot, Subsingleton.elim k j, Matrix.diagonal_apply_eq]
  choose u Q hu0 hu using fun i =>
    (framedUnknot (e i)).exists_series_oddColourValue_of_diagonal _ (fun _ => he i) (hunknot i)
  have hprod : ∀ i, (∏ _j : Fin (framedUnknot (e i)).numComponents, e i).natAbs = (e i).natAbs :=
    fun i => by rw [prod_const, card_univ, Fintype.card_fin, numComponents_framedUnknot, pow_one]
  refine ⟨x * ∏ i, (u i)⁻¹, max (P + 2) ((∑ i, Q i) + ∑ i, (e i).natAbs), fun p hp hP a ha D hD => ?_⟩
  have hp3 : 3 ≤ p := by omega
  have hodd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hζ : IsPrimitiveRoot ((a : ℂ) ^ 4) p := by
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    exact (ha.pow (by omega) rfl).pow_of_coprime 2
      ((Nat.coprime_primes Nat.prime_two hp.out).2 (by omega))
  obtain ⟨E, hE⟩ := L.exists_representsFramed
  choose U hU using fun i => (framedUnknot (e i)).exists_representsFramed
  have hUi : ∀ i, (jacobiSym ((e i).natAbs : ℤ) p : ℂ) * (U i).oddColourValue p a ≠ 0 ∧
      IsCongr p ((a : ℂ) ^ 4) ((p - 1) / 2) (u i)⁻¹
        ((jacobiSym ((e i).natAbs : ℤ) p : ℂ) * (U i).oddColourValue p a)⁻¹ := fun i => by
    have hQ : Q i < p := lt_of_le_of_lt
      ((single_le_sum (fun j _ => Nat.zero_le (Q j)) (mem_univ i)).trans
        ((Nat.le_add_right _ _).trans (le_max_right _ _))) hP
    have hei : (e i).natAbs < p := lt_of_le_of_lt
      ((single_le_sum (f := fun j => (e j).natAbs) (fun j _ => Nat.zero_le _) (mem_univ i)).trans
        ((Nat.le_add_left _ _).trans (le_max_right _ _))) hP
    have h := hu i p hQ a ha (U i) (hU i)
    rw [hprod] at h
    refine h.inv_of_constantCoeff hζ (by omega) ?_
    rw [hu0, hprod, Rat.inv_natCast_num_of_pos (Int.natAbs_pos.2 (he i))]
    exact_mod_cast hp.out.not_dvd_one
  have h := (hx p (by omega) a ha E hE).mul (isCongr_prod univ _ _ fun i _ => (hUi i).2)
  convert h using 1
  rw [hdet, hval p a D E U hp3 hodd ha hD hE hU, Nat.cast_mul, jacobiSym.mul_left,
    show ((∏ i, e i).natAbs : ℤ) = ∏ i, ((e i).natAbs : ℤ) by
      exact_mod_cast map_prod Int.natAbsHom _ _,
    show jacobiSym (∏ i, ((e i).natAbs : ℤ)) p = ∏ i, jacobiSym ((e i).natAbs : ℤ) p by
      induction (univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simp [jacobiSym.one_left]
      | cons j s hj ih => rw [prod_cons, prod_cons, jacobiSym.mul_left, ih],
    Int.cast_mul, Int.cast_prod, prod_inv_distrib, prod_mul_distrib]
  have hne := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => (hUi i).1
  rw [prod_mul_distrib] at hne
  field_simp
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  field_simp

end Canon.SpatialFramedLink

end
