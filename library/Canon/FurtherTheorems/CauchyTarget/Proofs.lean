/-
Signature field theories with values in Cauchy complete linear categories: proof of the
classification.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.BicategoryExists
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Structure
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Proofs.ModularCategory
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Proofs.Values
import Canon.FurtherTheorems.CauchyTarget.Statements

/-!
# Signature field theories with values in `2Vect_k`: proof

The values of a signature field theory in `2Vect_k` are finite semisimple categories.  So it is one
with values in the finite semisimple categories, where field theories correspond to modular
categories with roots of the anomaly.
-/

open CategoryTheory Bicategory TensorCat Bordism HandleCalculus.CompletedTensor
open BordismPresentation.Signature

namespace FurtherTheorems.CauchyTarget

/-- Proof of `FurtherTheorems.CauchyTarget.exists_classification`.

Route: Bartlett–Douglas–Schommer-Pries–Vicary, proof of Theorem 1.  Departure: Theorem A.22, by
which the source moves between `2Vect_k` and the bicategory of bimodules at the fully dualizable
objects, is replaced by a passage to the finite semisimple categories.  The values of field theories
are such categories, as they have duals (`isFiniteSemisimpleCategory_value`); field theories and
their equivalences are those of the restricted target (`exists_restriction`, `exists_extension`,
`FurtherTheorems.CellRelation.isEquivalentTo_iff`), with the same modular categories
(`isModularCategoryOf_iff`).  For the restricted target the bijection is
`exists_isRootedCategoryOf_classification`.  In its proof Corollary 5.15 is
`BordismPresentation.Signature.exists_rootedCat_of_data`, Proposition 6.1 is
`BordismPresentation.Signature.exists_model_of_rootedCat` and Proposition 6.2 is
`BordismPresentation.Signature.isEquivalentTo_of_isEquivalent`.  Departures there: Theorem 3.10,
that the bordism bicategory is free on the modular presentation, is replaced by what is needed of
it: a circle is part of a modular object (`BordismPresentation.Signature.exists_isModular_data`)
whose homomorphism reaches all cells (`BordismPresentation.Signature.reaches_of_circleComparisons`,
`BordismPresentation.Signature.ForwardsData.exists_paragraph_eq`) and identifies no more paragraphs
than every model does (`BordismPresentation.Signature.ForwardsData.paragraph_eq`); Lemma 5.3 is not
used, since all factors of the unit are treated at once. -/
theorem exists_classification_proved (k : Type) [Field k] [IsAlgClosed k] :
    Nonempty ComponentwiseSignatureBordismBicategory ∧ Nonempty (CompletedSymMonBicat k) ∧
      ∀ B : ComponentwiseSignatureBordismBicategory,
        (∀ (V : CompletedSymMonBicat k)
          (Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat)
          (a : B.toSymMonBicat.carrier), IsFiniteSemisimpleCategory (value V Z a).carrier k) ∧
        (∃ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P) ∧
          ∀ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P →
            ∃ D : ModularObjectData B.toSymMonBicat, IsModularObjectOn P D ∧
              ∀ V : CompletedSymMonBicat k,
                (∀ Z, ∃ Q : AnomalyRootedModularCat.{0, 0, 1} k, IsModularCategoryOf V Z D Q) ∧
                (∀ Q : AnomalyRootedModularCat.{0, 0, 1} k, ∃ Z, IsModularCategoryOf V Z D Q) ∧
                ∀ (Z Z' : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat)
                  (Q Q' : AnomalyRootedModularCat.{0, 0, 1} k),
                  IsModularCategoryOf V Z D Q → IsModularCategoryOf V Z' D Q' →
                    (Z.IsEquivalentTo Z' ↔ Q.IsEquivalent Q') := by
  refine ⟨nonempty_componentwiseSignatureBordismBicategory, nonempty_completedSymMonBicat k,
    fun B => ⟨isFiniteSemisimpleCategory_value B, exists_circlePseudomonoid B, fun P hP => ?_⟩⟩
  obtain ⟨D, hD, hP, h⟩ := exists_isRootedCategoryOf_classification hP
  refine ⟨D, ⟨hD, hP⟩, fun V => ?_⟩
  obtain ⟨hcat, htheory, hclass⟩ := h k (restriction V)
  have hrestrict := fun Z => exists_restriction V Z (isFiniteSemisimpleCategory_value B V Z)
  have hiff := fun {Z₀ Z} (hZ : (sameCells V).Homomorphism Z₀ Z) Q =>
    isModularCategoryOf_iff_isRootedCategoryOf V Q hZ hD
  refine ⟨fun Z => ?_, fun Q => ?_, fun Z Z' Q Q' hQ hQ' => ?_⟩
  · obtain ⟨Z₀, hZ⟩ := hrestrict Z
    exact (hcat Z₀).imp fun Q => (hiff hZ Q).2
  · obtain ⟨Z₀, hQ⟩ := htheory Q
    obtain ⟨Z, hZ⟩ := exists_extension V Z₀
    exact ⟨Z, (hiff hZ Q).2 hQ⟩
  · obtain ⟨Z₀, hZ⟩ := hrestrict Z
    obtain ⟨Z₀', hZ'⟩ := hrestrict Z'
    exact ((sameCells V).isEquivalentTo_iff (Z := Z₀) (Y := Z₀')).symm.trans
      (hclass Z₀ Z₀' Q Q' ((hiff hZ Q).1 hQ) ((hiff hZ' Q').1 hQ'))

end FurtherTheorems.CauchyTarget
