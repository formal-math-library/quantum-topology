/-
The cosets of SL(3, ℂ) given by vectors of the plane up to sign.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.Basic
import Canon.Lemmas.Ptolemy.DecorationIndependenceMoves
import Canon.Lemmas.Ptolemy.SymPowerUnipotent
import Canon.Ptolemy.SymPower

/-!
# Cosets from vectors up to sign

The representation of `SL(2, ℂ)` on binary quadratic forms kills `-1` and carries the upper
unitriangular group into that of `SL(3, ℂ)`. So a nonzero vector of the plane up to sign gives a
coset: the image of any matrix with that vector as first column.

## Main definitions and results

* `FiniteTypeFoundations.symCoset`: the coset of a vector up to sign.
* `FiniteTypeFoundations.coe_symPowerRep_three`: the entries of the representation.
* `FiniteTypeFoundations.symCoset_smul`: equivariance.
-/

noncomputable section

open Matrix DecoratedSimplex
open scoped MatrixGroups

namespace FiniteTypeFoundations

open MvPolynomial in
/-- The entries of the action on quadratic forms. -/
theorem coe_symPowerRep_three (g : SL(2, ℂ)) :
    (Ptolemy.symPowerRep 3 g : Matrix (Fin 3) (Fin 3) ℂ) =
      !![g 0 0 ^ 2, g 0 0 * g 0 1, g 0 1 ^ 2;
        2 * g 0 0 * g 1 0, g 0 0 * g 1 1 + g 0 1 * g 1 0, 2 * g 0 1 * g 1 1;
        g 1 0 ^ 2, g 1 0 * g 1 1, g 1 1 ^ 2] := by
  refine Matrix.ext fun i j => ?_
  rw [Ptolemy.coe_symPowerRep, Ptolemy.symPowerExtension_apply, Ptolemy.substitution,
    aeval_monomial, map_one, one_mul, Ptolemy.symExponent, Ptolemy.symExponent,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [Ptolemy.linearForm, Fin.sum_univ_two, pow_two, mul_add, add_mul, X, monomial_mul,
      C_mul_monomial, coeff_monomial, coeff_add, Finsupp.ext_iff, Fin.forall_fin_two] <;> ring

/-- Minus the identity acts trivially on quadratic forms. -/
theorem symPowerRep_three_neg (g : SL(2, ℂ)) :
    Ptolemy.symPowerRep 3 (-g) = Ptolemy.symPowerRep 3 g := by
  refine Subtype.ext ?_
  rw [coe_symPowerRep_three, coe_symPowerRep_three]
  simp [Matrix.SpecialLinearGroup.coe_neg]

/-- A matrix with given first column. -/
theorem exists_firstColumn {v : ℂ × ℂ} (hv : v ≠ 0) :
    ∃ g : SL(2, ℂ), g 0 0 = v.1 ∧ g 1 0 = v.2 := by
  by_cases h : v.1 = 0
  · have h' : v.2 ≠ 0 := fun e => hv (Prod.ext h e)
    exact ⟨⟨!![0, -v.2⁻¹; v.2, 0], by rw [Matrix.det_fin_two_of]; field_simp; ring⟩, h.symm, rfl⟩
  · exact ⟨⟨!![v.1, 0; v.2, v.1⁻¹], by rw [Matrix.det_fin_two_of]; field_simp; ring⟩, rfl, rfl⟩

/-- Matrices with the same first column up to sign give one coset. -/
theorem mk_symPowerRep_eq {g g' : SL(2, ℂ)}
    (h : (g' 0 0 = g 0 0 ∧ g' 1 0 = g 1 0) ∨ (g' 0 0 = -g 0 0 ∧ g' 1 0 = -g 1 0)) :
    (Ptolemy.symPowerRep 3 g' : Ptolemy.Coset 3) = Ptolemy.symPowerRep 3 g := by
  wlog hp : g' 0 0 = g 0 0 ∧ g' 1 0 = g 1 0 generalizing g'
  · obtain ⟨h0, h1⟩ := h.resolve_left hp
    rw [← symPowerRep_three_neg g']
    exact this (Or.inl ⟨by simp [h0], by simp [h1]⟩) ⟨by simp [h0], by simp [h1]⟩
  refine QuotientGroup.eq.2 ?_
  rw [← map_inv, ← map_mul]
  have hd := g.2
  have hd' := g'.2
  rw [Matrix.det_fin_two] at hd hd'
  have h00 : (g'⁻¹ * g : SL(2, ℂ)) 0 0 = 1 := by
    simp [SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two]
    rw [← hp.1, ← hp.2]
    linear_combination hd'
  have h10 : (g'⁻¹ * g : SL(2, ℂ)) 1 0 = 0 := by
    simp [SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two]
    rw [← hp.1, ← hp.2]
    ring
  have h11 : (g'⁻¹ * g : SL(2, ℂ)) 1 1 = 1 := by
    have := (g'⁻¹ * g).2
    rw [Matrix.det_fin_two, h00, h10] at this
    linear_combination this
  have he : ∀ i j : Fin 3, j ≤ i → (Ptolemy.symPowerRep 3 (g'⁻¹ * g)).1 i j =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := fun i j hij => by
    rw [coe_symPowerRep_three, h00, h10, h11]
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨⟨Ptolemy.symPowerRep 3 (g'⁻¹ * g), fun i j hij => ?_⟩, funext fun i => ?_, rfl⟩
  · rw [he i j (le_of_lt hij), Matrix.one_apply_ne (show i ≠ j from ne_of_gt hij)]
  · exact (he i i le_rfl).trans (Matrix.one_apply_eq i)

/-- The coset of a vector up to sign. -/
def symCoset (u : SignedVec) : Ptolemy.Coset 3 :=
  Ptolemy.symPowerRep 3 (exists_firstColumn u.rep_ne_zero).choose

/-- The coset is given by any matrix with the vector as first column. -/
theorem symCoset_mk (g : SL(2, ℂ)) (hg : (g 0 0, g 1 0) ≠ 0) :
    symCoset (.mk (g 0 0, g 1 0) hg) = Ptolemy.symPowerRep 3 g := by
  obtain ⟨h0, h1⟩ := (exists_firstColumn (SignedVec.mk (g 0 0, g 1 0) hg).rep_ne_zero).choose_spec
  refine mk_symPowerRep_eq ?_
  rcases (SignedVec.mk_eq_mk (SignedVec.rep_ne_zero _) hg).1
      (SignedVec.mk_rep (SignedVec.mk (g 0 0, g 1 0) hg)) with e | e
  · exact Or.inl ⟨h0.trans (congrArg Prod.fst e), h1.trans (congrArg Prod.snd e)⟩
  · exact Or.inr ⟨h0.trans (congrArg Prod.fst e), h1.trans (congrArg Prod.snd e)⟩

/-- The coset is equivariant. -/
theorem symCoset_smul (A : SL(2, ℂ)) (u : SignedVec) :
    symCoset (A • u) = Ptolemy.symPowerRep 3 A • symCoset u := by
  obtain ⟨g, h0, h1⟩ := exists_firstColumn u.rep_ne_zero
  have hu : (g 0 0, g 1 0) ≠ 0 := by rw [h0, h1]; exact u.rep_ne_zero
  have hAg : ((A * g) 0 0, (A * g) 1 0) ≠ 0 := by
    convert act_ne_zero A hu using 1
    simp [act, Matrix.mul_apply, Fin.sum_univ_two]
  have e : u = SignedVec.mk (g 0 0, g 1 0) hu := by
    conv_lhs => rw [← u.mk_rep]
    simp only [h0, h1]
  have e' : A • u = SignedVec.mk ((A * g) 0 0, (A * g) 1 0) hAg := by
    rw [e, smul_mk]
    simp [act, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e', symCoset_mk, e, symCoset_mk, map_mul]
  rfl

end FiniteTypeFoundations

end
