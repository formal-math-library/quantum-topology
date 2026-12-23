/-
The torsion monomial as the values of the torsion half-density.
-/
import Canon.Lemmas.FieldTheory.BVBFV.TorsionHalfDensity
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.BasisChange
import Canon.Lemmas.FieldTheoryResults.BVBFV.State

/-!
# The torsion monomial and the torsion half-density

A basis of `H(M, ∂₁M)` and its dual make a basis of the residual fields.  At this basis the
half-density `T_M` is, as a function of `ħ`, the torsion monomial of the basis.  On cohomological
residual fields the torsion half-density of a state is the same monomial.

## Main results

* `FieldTheoryResults.BVBFV.isTorsionMonomial_iff_halfDensity`: the monomial and the half-density `T_M`.
* `FieldTheoryResults.BVBFV.hasTorsion_ofBases_iff`: the half-density of a state.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- **The torsion monomial is the half-density `T_M` in the given basis**: for a basis `h` of
`H(M, ∂₁M)`, the classes `h'` dual to it and the basis `a` of the residual fields made of both, it
is `z ħ ^ m` exactly if `T_M` has this value at `a` for all `ħ > 0`. -/
theorem isTorsionMonomial_iff_halfDensity {k : ℕ → ℕ}
    {h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)}
    {h' : ∀ p, Fin (k p) → P.cohomologyB (n + 1 - p)} (hdual : IsDualClasses P h h')
    {a : GradedBasis (ResidualFields P)} (ha : IsMadeOf (fun p => h p) h' a)
    {T : ℝ → GradedBasis (ResidualFields P) → ℂ}
    (hT : ∀ ħ : ℝ, 0 < ħ → IsTorsionHalfDensity P ħ (T ħ)) {m : ℤ} {z : ℂ} :
    IsTorsionMonomial (fun p : Fin (n + 2) => h p) (HahnSeries.single m z) ↔
      ∀ ħ : ℝ, 0 < ħ → T ħ a = z * (ħ : ℂ) ^ m := by
  obtain ⟨t, ht⟩ : ∃ t, IsRelativeTorsion P h t := by
    obtain ⟨-, -, -, -, -, -, -, t, -, -, ⟨K, -, hK, hcov, -⟩, -⟩ := hT 1 one_pos
    exact exists_isRelativeTorsion hK hcov (periodsAgree hK) h
  have hval (ħ : ℝ) (hħ : 0 < ħ) : T ħ a = phase (n + 1) ħ k * t :=
    (hT ħ hħ).apply_eq hdual ha ht
  constructor
  · rintro ⟨β, b, t', m', z', hb, ht', hs, hv⟩ ħ hħ
    obtain rfl : β = k := funext fun p =>
      Fin.equiv_iff_eq.1 ⟨(b p).indexEquiv (h p)⟩
    obtain rfl : b = h := funext fun p => Basis.eq_of_apply_eq fun j => by
      by_cases hp : p < n + 2
      · exact (hb ⟨p, hp⟩).2 j
      · exact (P.cohomologyA_eq_zero (by omega) _).trans (P.cohomologyA_eq_zero (by omega) _).symm
    have hz : z' ≠ 0 := fun h0 => mul_ne_zero (phase_ne_zero (n + 1) one_pos β)
      (Complex.ofReal_ne_zero.2 ht'.pos.ne') (by rw [← hv 1 one_pos, h0, zero_mul])
    obtain ⟨rfl, rfl⟩ := (single_eq_single_iff hz).1 hs
    rw [hval ħ hħ, ht.unique ht', hv ħ hħ]
  · exact fun hv => ⟨k, h, t, m, z, fun p => ⟨rfl, fun j => rfl⟩, ht, rfl,
      fun ħ hħ => (hv ħ hħ).symm.trans (hval ħ hħ)⟩

/-- **On cohomological residual fields** the torsion half-density of a state is the torsion
monomial of their basis. -/
theorem hasTorsion_ofBases_iff {gf : GaugeFixing P} (c : ResidualBases gf)
    {T : LaurentPolynomial ℂ} : (ResidualSpace.ofBases c).HasTorsion T ↔
      ∃ z e, T = hbarMonomial z e ∧ IsTorsionMonomial c.basisA (HahnSeries.single e z) := by
  rw [hasTorsion_iff]
  refine exists_congr fun z => exists_congr fun e => and_congr_right fun _ => ?_
  rw [isTorsionFactor_ofBases_iff, isTorsionFactor_iff, Fintype.card_unit]
  simp

end FieldTheoryResults.BVBFV
