/-
Proof that the doubled Yang-Lee and the doubled Fibonacci model have the same spectrum.
-/
import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.FurtherTheorems.GaloisConjugates.CommutingIdempotents
import Canon.Lemmas.NumberTheory.MinpolyRoots
import Canon.Lemmas.YangLeeNet.GroundRank
import Canon.Lemmas.YangLeeNet.Model
import Canon.FurtherTheorems.GaloisConjugates.Statements
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# The spectrum of the doubled Yang-Lee model: proof

A field automorphism of `ℂ` that carries `√φ` to the parameter of the doubled Yang-Lee model carries
the matrix elements of the one model to those of the other.

## Main results

* `FurtherTheorems.doubledYangLee_spectrum_eq_doubledFibonacci_proved`.
-/

open Module.End YangLee.StringNet YangLeeNet

namespace FurtherTheorems

namespace GaloisConjugates

/-- A field automorphism of `ℂ` carries the square roots of `φ` to those of `-1/φ`. -/
theorem exists_ringEquiv_apply_eq {s r : ℂ} (hs : s ^ 2 = -(Real.goldenRatio : ℂ)⁻¹)
    (hr : r ^ 2 = Real.goldenRatio) : ∃ σ : ℂ ≃+* ℂ, σ r = s := by
  have hmin : minpoly ℚ (Real.goldenRatio : ℂ) = minpoly ℚ Real.goldenRatio :=
    minpoly.algebraMap_eq (algebraMap ℝ ℂ).injective _
  have hne : minpoly ℚ Real.goldenRatio ≠ 0 := by
    rw [MinpolyRoots.minpoly_goldenRatio]
    exact Polynomial.Monic.ne_zero (by monicity!)
  obtain ⟨τ, hτ⟩ := Complex.exists_ringEquiv_apply_eq_of_aeval_minpoly_eq_zero
    (z := Real.goldenRatio) (w := (Real.goldenConj : ℝ))
    ⟨_, hmin ▸ hne, minpoly.aeval ℚ _⟩
    (by rw [hmin]; exact MinpolyRoots.aeval_goldenConj_minpoly_goldenRatio)
  have hinv : (Real.goldenRatio⁻¹ : ℝ) = -Real.goldenConj := Real.inv_goldenRatio
  have hs' : s ^ 2 = (Real.goldenConj : ℝ) := by
    rw [hs, ← Complex.ofReal_inv, hinv, Complex.ofReal_neg, neg_neg]
  have hsq : τ r ^ 2 = s ^ 2 := by rw [← map_pow, hr, hτ, hs']
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact ⟨τ, h⟩
  · have hc : (starRingEnd ℂ) s ^ 2 = s ^ 2 := by rw [← map_pow, hs', Complex.conj_ofReal]
    refine ⟨τ.trans (starRingAut : ℂ ≃+* ℂ), ?_⟩
    change (starRingEnd ℂ) (τ r) = s
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc with h' | h'
    · obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.1 h'
      have h0 : x ^ 2 = Real.goldenConj := by exact_mod_cast hs'
      exact absurd (h0 ▸ sq_nonneg x) (not_le.2 Real.goldenConj_neg)
    · rw [h, map_neg, h', neg_neg]

variable {L : ℕ}

/-- A field automorphism of `ℂ` applied to the coordinates. -/
noncomputable def conj {ι : Type*} (σ : ℂ ≃+* ℂ) : EuclideanSpace ℂ ι ≃+ EuclideanSpace ℂ ι :=
  ((WithLp.addEquiv 2 (ι → ℂ)).trans (AddEquiv.piCongrRight fun _ => σ.toAddEquiv)).trans
    (WithLp.addEquiv 2 (ι → ℂ)).symm

/-- The coordinates of the conjugate vector. -/
theorem conj_apply {ι : Type*} (σ : ℂ ≃+* ℂ) (v : EuclideanSpace ℂ ι) (i : ι) :
    conj σ v i = σ (v i) := rfl

/-- Scalars are carried too. -/
theorem conj_smul {ι : Type*} (σ : ℂ ≃+* ℂ) (c : ℂ) (v : EuclideanSpace ℂ ι) :
    conj σ (c • v) = σ c • conj σ v := by
  ext i
  simp [conj_apply]

/-- The matrix with the conjugate entries. -/
theorem toEuclideanLin_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℂ ≃+* ℂ)
    (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (M.map σ) (conj σ v) = conj σ (Matrix.toEuclideanLin M v) := by
  ext i
  simp [conj_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The F-symbols of the conjugate parameter. -/
theorem fSymbol_map (σ : ℂ ≃+* ℂ) (t : ℂ) (a b c e m n : Bool) :
    fSymbol (σ t) a b c e m n = σ (fSymbol t a b c e m n) := by
  unfold fSymbol
  split_ifs <;> simp

/-- The plaquette operators of the conjugate parameter. -/
theorem plaquetteOperator_conj [NeZero L] (σ : ℂ ≃+* ℂ) (t : ℂ) (p : ZMod L × ZMod L)
    (v : EuclideanSpace ℂ (Labelling L)) :
    plaquetteOperator (σ t) p (conj σ v) = conj σ (plaquetteOperator t p v) := by
  have h : ∀ a, loopOperator (σ t) a p (conj σ v) = conj σ (loopOperator t a p v) := fun a => by
    rw [loopOperator, loopOperator, ← toEuclideanLin_conj]
    congr 2
    ext c' c
    simp only [Matrix.of_apply, Matrix.map_apply, fSymbol_map, apply_ite σ, map_prod, map_zero]
  simp only [plaquetteOperator, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, conj_smul, h]
  refine Finset.sum_congr rfl fun a _ => congrArg (· • _) ?_
  cases a <;> simp [labelDim]

/-- The parameters are those of the fusion rule `τ² = 1 + τ`. -/
theorem pow_four_eq {t : ℂ} (ht : t ^ 2 = -(Real.goldenRatio : ℂ)⁻¹ ∨ t ^ 2 = Real.goldenRatio) :
    t ^ 4 = t ^ 2 + 1 := by
  rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]
  rcases ht with h | h
  · rw [h, ← Complex.ofReal_inv, Real.inv_goldenRatio, Complex.ofReal_neg, neg_neg]
    exact_mod_cast Real.goldenConj_sq
  · rw [h]
    exact_mod_cast Real.goldenRatio_sq

/-- The plaquette operators are commuting idempotents. -/
theorem plaquetteOperator_isIdempotentElem_and_commute [NeZero L] (hL : 3 ≤ L) {t : ℂ}
    (ht : t ^ 4 = t ^ 2 + 1) :
    (∀ p : ZMod L × ZMod L, IsIdempotentElem (plaquetteOperator t p)) ∧
      ∀ p q : ZMod L × ZMod L, Commute (plaquetteOperator t p) (plaquetteOperator t q) := by
  have h1 : L ≠ 1 := by omega
  let P : Param ℂ := ⟨t, ht⟩
  have hB : ∀ p, plaquetteOperator t p = transport L (plaquetteMatrix P h1 h1 p) :=
    plaquetteOperator_eq P h1
  refine ⟨fun p => ?_, fun p q => ?_⟩
  · rw [hB]
    exact IsIdempotentElem.map (plaquetteMatrix_mul_self P h1 h1 p) (transport L)
  · rw [hB, hB]
    exact (plaquetteMatrix_comm P h1 h1 (loopsCommute_of_three_le P hL hL) p q).map (transport L)

end GaloisConjugates

attribute [local instance 2000] Module.Free.of_divisionRing in
open GaloisConjugates in
/-- The doubled Yang-Lee and the doubled Fibonacci model have the same spectrum.

Route: as in the source, the plaquette operators are commuting projectors
(`GaloisConjugates.plaquetteOperator_isIdempotentElem_and_commute`), so their joint eigenspaces give
those of the Hamiltonian (`GaloisConjugates.eigenspace_neg_sum`), and a field automorphism of `ℂ`
that carries the one parameter to the other (`GaloisConjugates.exists_ringEquiv_apply_eq`) carries
the matrix elements (`GaloisConjugates.plaquetteOperator_conj`), hence the eigenspaces for the
integral eigenvalues.  The algebraic multiplicities are the geometric ones because sums of commuting
idempotents are semisimple (`GaloisConjugates.isSemisimple_sum`). -/
theorem doubledYangLee_spectrum_eq_doubledFibonacci_proved (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (s r : ℂ) (hs : s ^ 2 = -(Real.goldenRatio : ℂ)⁻¹) (hr : r ^ 2 = Real.goldenRatio) :
    let H : ℂ → Module.End ℂ (EuclideanSpace ℂ (Labelling L)) :=
      fun t => hamiltonian 1 t - ((L : ℂ) ^ 2) • 1
    (H s).charpoly = (H r).charpoly ∧
      (∀ μ : ℂ, Module.finrank ℂ (eigenspace (H s) μ) = Module.finrank ℂ (eigenspace (H r) μ)) ∧
      ∀ t ∈ ({s, r} : Set ℂ), ∀ μ : ℂ, eigenspace (H t) μ =
        ⨆ S ∈ {S : Finset (ZMod L × ZMod L) | μ = -(L : ℂ) ^ 2 + S.card},
          ⨅ p, eigenspace (plaquetteOperator t p) (if p ∈ S then 0 else 1) := by
  intro H
  have hH : ∀ t, H t = -∑ p, plaquetteOperator t p := hamiltonian_one_sub
  have hcard : (Fintype.card (ZMod L × ZMod L) : ℂ) = (L : ℂ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  have hB : ∀ t ∈ ({s, r} : Set ℂ), t ^ 4 = t ^ 2 + 1 := by
    rintro t (rfl | rfl)
    · exact pow_four_eq (.inl hs)
    · exact pow_four_eq (.inr hr)
  have h3 : ∀ t ∈ ({s, r} : Set ℂ), ∀ μ : ℂ, eigenspace (H t) μ =
      ⨆ S ∈ {S : Finset (ZMod L × ZMod L) | μ = -(L : ℂ) ^ 2 + S.card},
        ⨅ p, eigenspace (plaquetteOperator t p) (if p ∈ S then 0 else 1) := fun t ht μ => by
    obtain ⟨hid, hcomm⟩ := plaquetteOperator_isIdempotentElem_and_commute hL (hB t ht)
    rw [hH, eigenspace_neg_sum hid hcomm, hcard]
  have h2 : ∀ μ : ℂ, Module.finrank ℂ (eigenspace (H s) μ) =
      Module.finrank ℂ (eigenspace (H r) μ) := by
    intro μ
    by_cases hμ : ∃ S : Finset (ZMod L × ZMod L), μ = -(L : ℂ) ^ 2 + S.card
    · obtain ⟨S, hS⟩ := hμ
      obtain ⟨σ, rfl⟩ := exists_ringEquiv_apply_eq hs hr
      have hσμ : σ μ = μ := by rw [hS]; simp
      have hσ : ∀ v, H (σ r) (conj σ v) = conj σ (H r v) := fun v => by
        simp only [hH, LinearMap.neg_apply, LinearMap.sum_apply, plaquetteOperator_conj, map_neg,
          map_sum]
      have hmem : ∀ v, conj σ v ∈ eigenspace (H (σ r)) μ ↔ v ∈ eigenspace (H r) μ := fun v => by
        rw [mem_eigenspace_iff, mem_eigenspace_iff, hσ, ← (conj σ).injective.eq_iff (b := μ • v),
          conj_smul, hσμ]
      let j : eigenspace (H r) μ ≃+ eigenspace (H (σ r)) μ :=
        { toFun := fun v => ⟨conj σ v.1, (hmem v.1).2 v.2⟩
          invFun := fun w => ⟨(conj σ).symm w.1, (hmem _).1 (by
            rw [AddEquiv.apply_symm_apply]
            exact w.2)⟩
          left_inv := fun v => Subtype.ext ((conj σ).symm_apply_apply v.1)
          right_inv := fun w => Subtype.ext ((conj σ).apply_symm_apply w.1)
          map_add' := fun v w => Subtype.ext (map_add (conj σ) v.1 w.1) }
      exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv σ j σ.bijective fun c v =>
        Subtype.ext (conj_smul σ c v.1)).symm
    · have h0 : ∀ t ∈ ({s, r} : Set ℂ), eigenspace (H t) μ = ⊥ := fun t ht => by
        rw [h3 t ht]
        exact iSup₂_eq_bot.2 fun S hS => absurd ⟨S, hS⟩ hμ
      rw [h0 s (by simp), h0 r (by simp)]
  have h1 : ∀ t ∈ ({s, r} : Set ℂ), ∀ μ : ℂ,
      (H t).charpoly.rootMultiplicity μ = Module.finrank ℂ (eigenspace (H t) μ) := by
    intro t ht μ
    obtain ⟨hid, hcomm⟩ := plaquetteOperator_isIdempotentElem_and_commute hL (hB t ht)
    have hsemi : (H t).IsSemisimple := by
      rw [hH, ← neg_one_smul ℂ]
      exact IsSemisimple_smul _ (isSemisimple_sum hid hcomm _)
    rw [← LinearMap.finrank_maxGenEigenspace_eq,
      hsemi.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
  refine ⟨?_, h2, h3⟩
  rw [(IsAlgClosed.splits (H s).charpoly).eq_prod_roots_of_monic (H s).charpoly_monic,
    (IsAlgClosed.splits (H r).charpoly).eq_prod_roots_of_monic (H r).charpoly_monic]
  congr 2
  ext μ
  rw [Polynomial.count_roots, Polynomial.count_roots, h1 s (by simp), h1 r (by simp), h2]

end FurtherTheorems
