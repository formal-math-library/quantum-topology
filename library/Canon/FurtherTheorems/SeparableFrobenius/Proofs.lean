/-
The classification of two-dimensional oriented extended topological field theories: the proof.
-/
import Canon.Bordism.PositivePoint.Proofs
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.Inclusion
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.Proofs.FrobeniusBicategory
import Canon.FurtherTheorems.SeparableFrobenius.Statements

/-!
# Oriented extended field theories and separable symmetric Frobenius algebras: proof

The theories with values in a symmetric monoidal bicategory are its Calabi–Yau objects, and those of
the Morita bicategory are the separable symmetric Frobenius algebras.
-/

open CategoryTheory CategoryTheory.Bicategory Morita

namespace FurtherTheorems.SeparableFrobenius

/-- The classification of oriented extended theories by separable symmetric Frobenius algebras,
proved.

Route: for the presentation of the oriented bordism bicategory and its universal property stands
`BordismB.exists_equivalence_symBicat_calabiYauBicategory_proved`, by which the theories with values
in any symmetric monoidal bicategory are its Calabi–Yau objects; for the lemma that a theory makes
`A` a symmetric Frobenius algebra, `FrobeniusTheories.exists_isSymmetricFrobeniusTriple`; for the
lemma that `A` is separable, `FrobeniusTheories.isSeparableAlgebra_of_isFullyDualizableObject`; for
the morphisms of theories, `FrobeniusTheories.isCompatible_form` and
`FrobeniusTheories.isCompatible_of_form`. Departures: the form comes from the trivialisation of the
Serre automorphism in place of the cup, and the Frobenius element from the form in place of the
saddles, so that the centre of `A` is not used; separability comes from the left adjoint of the
evaluation. That a context which carries the form carries the Frobenius element too is
`FrobeniusTheories.isFrobeniusCompatible_of_isCompatible`. -/
theorem exists_equivalence_symBicat_frob_proved.{u} (k : Type u) [CommRing k] :
    ∃ Φ : Pseudofunctor
        (SymmetricMonoidalHomomorphism (BordismB.BordismBicat 0) (Alg2.symMonBicat k)) (Frob k),
      Φ.IsEquivalence := by
  obtain ⟨-, ⟨P, hP⟩, h⟩ :=
    BordismB.exists_equivalence_symBicat_calabiYauBicategory_proved.{u, u + 1, u + 1}
  obtain ⟨Φ, hΦ, -⟩ := h P hP (Alg2.symMonBicat k)
  have hF := FrobeniusTheories.isBiequivalence_toCalabiYau (k := k)
  have := hF.2
  obtain ⟨E⟩ := Pseudofunctor.nonempty_ends hF Φ
  have hI := FrobeniusTheories.isBiequivalence_inclusion (k := k)
  have := hI.2
  obtain ⟨E'⟩ := Pseudofunctor.nonempty_ends hI E.lift
  exact ⟨E'.lift,
    (E'.isBiequivalence_lift (E.isBiequivalence_lift hΦ.isBiequivalence)).isEquivalence⟩

end FurtherTheorems.SeparableFrobenius
