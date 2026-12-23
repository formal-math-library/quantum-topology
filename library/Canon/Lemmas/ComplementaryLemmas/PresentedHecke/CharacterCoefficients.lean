import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.BruhatWords
import Canon.RepresentationTheory.Hecke.IwahoriStandardBasis

/-!
# Coefficients of characters

The coefficients of the character of the Bott–Samelson object of a reduced word with respect to the
standard basis of the Hecke algebra are graded ranks of morphism spaces. The coefficients of a
Kazhdan–Lusztig basis element have no constant term but the leading one.

## Main results

* `ComplementaryLemmas.SoergelCalculus.repr_diagrammaticCharacter`
* `ComplementaryLemmas.SoergelCalculus.coeff_repr_klBasis`
-/

noncomputable section

universe u w

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization LaurentPolynomial Idempotents

namespace ComplementaryLemmas.SoergelCalculus

open BruhatWords

/-- The coordinates of a finite combination of the standard basis. -/
theorem repr_finsum {B W R : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [CommRing R] (p : M.HeckeParameters R) {c : W → R} (hc : (Function.support c).Finite) (w : W) :
    (cs.standardBasis p).repr (∑ᶠ y, c y • cs.iwahoriHeckeStandard p y) w = c w := by
  have h1 := AddMonoidHom.map_finsum ((cs.standardBasis p).coord w).toAddMonoidHom
    (f := fun y => c y • cs.iwahoriHeckeStandard p y)
    (hc.subset fun y hy h0 => hy (by simp [h0]))
  refine h1.trans ?_
  rw [finsum_eq_single _ w fun y hy => ?_]
  · simp [← cs.standardBasis_apply]
  · simp [← cs.standardBasis_apply, hy]

/-- The coefficients of a Kazhdan–Lusztig basis element, in Soergel's normalisation, have no
constant term but the leading one. -/
theorem coeff_repr_klBasis {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (p : M.HeckeParameters ℤ[T;T⁻¹]) {x w : W} (hw : w ≠ x) :
    ((cs.standardBasis p).repr (∑ᶠ y ∈ {y | cs.BruhatLE y x},
      invert (cs.klPolynomial (fun _ ↦ 1) (fun _ _ _ ↦ rfl) y x) •
        cs.iwahoriHeckeStandard p y) w).coeff 0 = 0 := by
  refine finsum_mem_induction (fun a => ((cs.standardBasis p).repr a w).coeff 0 = 0) (by simp)
    (fun a b ha hb => by simp [ha, hb]) fun y _ => ?_
  rw [map_smul, ← cs.standardBasis_apply, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
  by_cases hy : y = w
  · subst hy
    rw [Finsupp.single_eq_same, mul_one, invert_apply, neg_zero, CoxeterSystem.klPolynomial]
    cases cs.length x - cs.length y with
    | zero => simp [CoxeterSystem.klPolynomialAux, hw]
    | succ n =>
      rw [CoxeterSystem.klPolynomialAux, if_neg hw, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
        AddMonoidAlgebra.coeff_ofCoeff, neg_eq_zero]
      exact Finsupp.filter_apply_neg (· < 0) _ (lt_irrefl 0)
  · rw [Finsupp.single_eq_of_ne (Ne.symm hy), mul_zero]
    rfl

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W} {D : P.DiagrammaticHeckeModel.{_, w} cs}
  (G : D.Grading)

/-- The character of a Bott–Samelson object. -/
theorem diagrammaticCharacter_word (x : List B) :
    D.diagrammaticCharacter G ((toKaroubi _).obj (⟨D.word x, 0⟩ : G.Shifted)) =
      ∑ᶠ w, D.gradedRank G (X := D.word x) (Y := D.word (cs.exists_isReduced w).choose) ⊤
        (D.cellularIdeal {y | ¬cs.BruhatLE w y} (isBruhatIdeal_compl_ge cs w) _ _) •
          cs.iwahoriHeckeStandard _ w := by
  have h2 (w : W) : fixedBy (D := D) {y | ¬cs.BruhatLE w y} (isBruhatIdeal_compl_ge cs w)
      (𝟙 (D.word x)) (D.word (cs.exists_isReduced w).choose) = ⊤ := fixedBy_id _ _ _ _
  simp only [← h2]
  refine (?_ : _ = (1 : ℤ[T;T⁻¹]) • _).trans (one_smul _ _)
  rw [← T_zero]
  rfl

/-- The coefficients of the character of the Bott–Samelson object of a reduced word are the graded
ranks of the morphisms to the objects of reduced words, modulo lower ones. -/
theorem repr_diagrammaticCharacter [Nontrivial k] {x : List B} (hx : cs.IsReduced x) (w : W) :
    (cs.standardBasis _).repr (D.diagrammaticCharacter G
        ((toKaroubi _).obj (⟨D.word x, 0⟩ : G.Shifted))) w =
      D.gradedRank G (X := D.word x) (Y := D.word (cs.exists_isReduced w).choose) ⊤
        (D.cellularIdeal {y | ¬cs.BruhatLE w y} (isBruhatIdeal_compl_ge cs w) _ _) := by
  rw [diagrammaticCharacter_word, repr_finsum cs _ ((finite_setOf_bruhatLE cs
    (cs.wordProd x)).subset fun w hw => by_contra fun h => hw ?_)]
  refine gradedRank_eq_zero G fun φ _ => ?_
  rw [← Category.id_comp φ]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨x, hx, h, 𝟙 _, φ, rfl⟩)

end ComplementaryLemmas.SoergelCalculus
