/-
Proof of Proposition 3.27 of Khovanov and Lauda, the homomorphism from the integral form of the
idempotented quantum group to the split Grothendieck category of their 2-category, and of their
conjecture that it is an isomorphism.
-/
import Canon.Bridge.Proofs.KacMoody.AUdotClasses
import Canon.KacMoody.DividedPower.Statements
import Canon.Lemmas.KacMoody.Gamma.Assembly
import Canon.Lemmas.KacMoody.Gamma.Finiteness
import Canon.Lemmas.KacMoody.SerreMate

/-!
# The homomorphism from `AU̇` to `K₀(U̇)` and its bijectivity: proofs

The morphism groups of the split Grothendieck category of the shifted 1-morphisms of the
2-category `U` of Khovanov and Lauda are free over `ℤ[q, q⁻¹]`, and the classes of the
divided-power 1-morphisms satisfy the defining relations of the idempotented quantum group.
So the assignment of the class `[E_w 1_λ]` to the product of divided powers `E_w 1_λ` is
defined over `ℚ(q)` on the presentation of the idempotented quantum group, and it restricts to
the integral form. It is bijective for every set of colours and every group of weights:
classes come from finitely many colours and split over the weights of a free lattice, where the
categorification theorem for finitely many colours applies.

## Main statements

* `KacMoody.exists_linearMap_AUdot_splitGrothendieck_proved`: the homomorphism.
* `KacMoody.exists_bijective_linearMap_AUdot_splitGrothendieck_proved`: the isomorphism.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

namespace KacMoody

/-- Route: the proof of the source. The results that it cites, and the lemmas that stand
for them here:
the freeness of `K₀(U̇)` over `ℤ[q, q⁻¹]` is `KacMoody.U.free_laurent_hom_of_symm`; as in the
source it comes from the spanning sets of the spaces of 2-morphisms (the source's
Proposition 3.11, here `KacMoody.U.star`: every 2-morphism from a word `F_b E_x` to the empty
word is a combination of dots and crossings, nested caps and bubbles, proved by sorting words
with the relations of `U`), by which the degrees of 2-morphisms are bounded below and each degree
is finite-dimensional modulo the 2-morphisms divisible by an endomorphism of positive degree of an
identity 1-morphism (`KacMoody.U.hbdd_hfin_of_endoFD`), and from the
Krull–Schmidt property (`CategoryTheory.Bicategory.SplitGrothendieck.free_laurent_hom`);
Proposition 3.24, the quantum Serre relations for the `E_i` and for the `F_i`, is
`KacMoody.U.sum_neg_one_pow_smul_divClass`: the contractible complex of Khovanov and Lauda and
Rouquier in the quiver Hecke algebras (`KacMoody.B.exists_isContraction_serre`) is drawn on
upward strands, and its right adjoints give the relation for the `F_i`;
Proposition 3.25, the relation between `E_i F_i 1_λ` and `F_i E_i 1_λ`, is
`KacMoody.U.divClass_E_F_sub_F_E`;
Proposition 3.26, `E_i F_j 1_λ ≅ F_j E_i 1_λ` for `i ≠ j`, is
`KacMoody.U.divClass_E_F_eq_F_E_of_ne`;
the relation `[E_i]^a = [a]_i! [E_i^(a)]` behind the divided powers, and the same for `F_i`, is
`KacMoody.U.divClass_replicate`, and `KacMoody.U.divClass_append` is the multiplicativity of
the classes.
The passage through `ℚ(q)` is `QuantumGroup.AUdot.exists_linearMap_of_divClass`: a family of
classes in a category whose morphism groups have no `ℤ[q, q⁻¹]`-torsion that satisfies these
relations extends to linear maps on the integral form;
`KacMoody.U.exists_linearMap_AUdot_of_free_of_serre` assembles the two inputs, and the matrix
of Khovanov and Lauda satisfies the hypotheses of these lemmas: it is symmetric with unit
leading coefficients (`KacMoody.standardDatum_swap`, `KacMoody.isUnit_coeff_standardDatum`,
`KacMoody.standardDatum_support`).
Departures: the Serre relations are proved for the classes, as the vanishing of the alternating
sum of the classes of the terms of a contractible complex
(`CategoryTheory.Bicategory.IsContraction.sum_neg_one_pow_smul_classOfShiftedIdem`), in place
of a 2-isomorphism between the sum of its even terms and the sum of its odd terms; and where
the source also maps the quiver Hecke algebras to the downward strands, the complex for the
`F_i` is here the complex of the right adjoints of the terms of the complex for the `E_i`
(`KacMoody.exists_adjunction_upHom_power_E_power`,
`CategoryTheory.Bicategory.IsContraction.sum_neg_one_pow_smul_classOfShiftedIdem_conjugate`). -/
theorem exists_linearMap_AUdot_splitGrothendieck_proved {I : Type u} {X : Type v}
    [AddCommGroup X] (C : QuantumGroup.CartanDatum I) (α : I → X) (h : I → X →+ ℤ)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (k : Type w) [Field k] :
    haveI : Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1) :=
      ⟨isBubbleCompatible_of_scalars (t := 1) hα
        (fun _ _ hij => coeff_single_standardDatum C k hij) (fun _ => rfl)
        fun _ _ _ => (one_mul _).symm⟩
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    ∃ γ : ∀ lam mu : X, QuantumGroup.AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
        ((SplitGrothendieck.mk (Shifted.mk
            (U.obj k α h (standardDatum k C) (fun _ _ => 1) lam)) :
          SplitGrothendieck (Shifted (U k α h (standardDatum k C) (fun _ _ => 1)))) ⟶
            SplitGrothendieck.mk (Shifted.mk
              (U.obj k α h (standardDatum k C) (fun _ _ => 1) mu))),
      (∀ lam : X, γ lam lam (QuantumGroup.AUdot.one C α h lam) = 𝟙 _) ∧
      (∀ (lam mu nu : X) (x : QuantumGroup.AUdot.Hom C α h mu nu)
          (y : QuantumGroup.AUdot.Hom C α h lam mu),
        γ lam nu (QuantumGroup.AUdot.comp C α h lam mu nu x y) =
          γ lam mu y ≫ γ mu nu x) ∧
      ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu),
        γ lam mu (QuantumGroup.AUdot.divWord C α h w lam mu hw) =
          U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
            Fact.out w lam mu hw :=
  have : Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1) :=
    ⟨isBubbleCompatible_standardDatum C k hα⟩
  U.exists_linearMap_AUdot_of_free_of_serre C α h hα k (standardDatum k C) (fun _ _ => 1)
    (fun _ => if_pos rfl) Fact.out
    (fun _ _ => U.free_laurent_hom_of_symm C hα (fun _ => if_pos rfl) Fact.out
      (fun i j => standardDatum_swap k C j i)
      (fun _ _ hij => isUnit_coeff_standardDatum k C hij) _ _)
    (fun e i j hij lam mu hw => U.sum_neg_one_pow_smul_divClass k α (standardDatum k C) h
      (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out (standardDatum_swap k C)
      (fun _ _ hst => isUnit_coeff_standardDatum k C hst)
      (fun _ _ hst => standardDatum_support k C hst) e i j hij lam mu hw)

/-- Route: the source cites Webster's non-degeneracy theorem for the injectivity; here the
isomorphism is reduced to finitely many colours and proved there by top-layer tests. The map is that
of `KacMoody.exists_linearMap_AUdot_splitGrothendieck_proved`, and
`KacMoody.bijective_of_divClass_eq` shows that a torsion-free target and the values on signed
sequences make it bijective. The steps, and the lemmas that stand for them: Brundan's isomorphism
identifies the shifted 1-morphisms of `U` with those of Rouquier's `A`
(`KacMoody.exists_shiftedHom_equivalence_U`); a class of `A`, and its vanishing, come from a finite
set of colours (`KacMoody.homExhausted_colourFunctor`, `KTheory.exists_map_eq_of_exhausted`,
`KTheory.exists_map_eq_zero_of_exhausted`); for finitely many colours the classes from a fixed
weight are the direct sum over the weights of a free lattice above the target
(`KacMoody.RouquierBridge.fibreDecomposition`); and over that lattice `γ` is bijective
(`KacMoody.exists_coverClasses`), surjective as in Khovanov and Lauda by sorted sequences
(`Canon.CategorifiedQuantumGroup.surjective_of_dividedPowerSequence`) and by their theorem on the
Grothendieck group of the quiver Hecke algebras (`Canon.KLR.wordsToK0_surjective`, with
`Canon.KLR.isAbsolutelyLocal_of_isLocalRing`) and injective by tests of the top layers
(`Canon.CategorifiedQuantumGroup.injective_of_hasTopTests`,
`Canon.CategorifiedQuantumGroup.hasTopTests`), which stand in place of their argument with Lusztig's
semilinear form; they use actions on modules over cyclotomic quotients in place of Webster's tensor
product algebras. -/
theorem exists_bijective_linearMap_AUdot_splitGrothendieck_proved {I : Type u} {X : Type v}
    [AddCommGroup X] (C : QuantumGroup.CartanDatum I) (α : I → X) (h : I → X →+ ℤ)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (k : Type w) [Field k] :
    haveI : Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1) :=
      ⟨isBubbleCompatible_of_scalars (t := 1) hα
        (fun _ _ hij => coeff_single_standardDatum C k hij) (fun _ => rfl)
        fun _ _ _ => (one_mul _).symm⟩
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    ∃ γ : ∀ lam mu : X, QuantumGroup.AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
        ((SplitGrothendieck.mk (Shifted.mk
            (U.obj k α h (standardDatum k C) (fun _ _ => 1) lam)) :
          SplitGrothendieck (Shifted (U k α h (standardDatum k C) (fun _ _ => 1)))) ⟶
            SplitGrothendieck.mk (Shifted.mk
              (U.obj k α h (standardDatum k C) (fun _ _ => 1) mu))),
      (∀ lam : X, γ lam lam (QuantumGroup.AUdot.one C α h lam) = 𝟙 _) ∧
      (∀ (lam mu nu : X) (x : QuantumGroup.AUdot.Hom C α h mu nu)
          (y : QuantumGroup.AUdot.Hom C α h lam mu),
        γ lam nu (QuantumGroup.AUdot.comp C α h lam mu nu x y) =
          γ lam mu y ≫ γ mu nu x) ∧
      (∀ (ε : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
          (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, a)] = mu),
        γ lam mu (QuantumGroup.AUdot.divWord C α h [(ε, i, a)] lam mu hw) =
          U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
            Fact.out [(ε, i, a)] lam mu hw) ∧
      ∀ lam mu : X, Function.Bijective (γ lam mu) := by
  have : Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1) :=
    ⟨isBubbleCompatible_standardDatum C k hα⟩
  obtain ⟨γ, hone, hcomp, hdiv⟩ := exists_linearMap_AUdot_splitGrothendieck_proved C α h hα k
  refine ⟨γ, hone, hcomp, fun ε i a lam mu hw => hdiv _ lam mu hw, fun lam mu =>
    bijective_of_divClass_eq hα lam mu (γ lam mu) (fun p x hp hx => ?_)
      fun w _ hw => hdiv w lam mu hw⟩
  let := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
  have := U.free_laurent_hom_of_symm C hα (fun _ => if_pos rfl) Fact.out
    (fun i j => standardDatum_swap k C j i)
    (fun _ _ hij => isUnit_coeff_standardDatum k C hij) (c := fun _ _ => 1)
    (SplitGrothendieck.mk (Shifted.mk (U.obj k α h (standardDatum k C) (fun _ _ => 1) lam)))
    (SplitGrothendieck.mk (Shifted.mk (U.obj k α h (standardDatum k C) (fun _ _ => 1) mu)))
  exact (smul_eq_zero.1 hx).resolve_left hp

end KacMoody
