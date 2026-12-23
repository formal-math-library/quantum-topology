/-
The universal property of the 2-category `U̇` of Khovanov and Lauda.
-/
import Canon.KacMoody.IdempotentCompletion
import Canon.Lemmas.Checks.LocalIdempotentCompletion

/-!
# The universal property of the 2-category `U̇` of Khovanov and Lauda

The universal property of the idempotent completion, for the categorified quantum group: a
pseudofunctor on the 2-category `U` of formal sums of shifted 1-morphisms, to a bicategory in which
idempotent 2-morphisms split, extends to `U̇` (`Checks.CompletedKacMoody.exists_extension`), and a
strong transformation between the restrictions of two pseudofunctors on `U̇` extends in exactly one
way (`Checks.CompletedKacMoody.existsUnique_extension`). The 2-categories are those between which
the completion goes, so their structures are left to unification.
-/

universe u v w w₂ v₂ u₂

namespace Checks.CompletedKacMoody

open CategoryTheory Bicategory KacMoody
open scoped Pseudofunctor.StrongTrans

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))) {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A pseudofunctor on the 2-category `U` to a bicategory in which idempotent 2-morphisms split
extends to the 2-category `U̇`. -/
theorem exists_extension [∀ a b : D, IsIdempotentComplete (a ⟶ b)]
    (F : @Pseudofunctor (FormalSums (Shifted (U k α h Q c))) (_) D _) :
    ∃ (G : @Pseudofunctor _ (_) D _)
      (θ : @Pseudofunctor.comp _ (_) _ (_) _ _ (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1 G ⟶
        F), ∀ a, ∃ e : Bicategory.Equivalence _ _,
      e.hom = @Pseudofunctor.StrongTrans.app _ (_) _ _ _ _ θ a :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  LocalIdempotentCompletion.exists_extension F

/-- A strong transformation between the restrictions to `U` of two pseudofunctors on `U̇` extends
in exactly one way. -/
theorem existsUnique_extension (G G' : @Pseudofunctor _ (_) D _)
    (η : @Pseudofunctor.comp _ (_) _ (_) _ _ (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1 G ⟶
      @Pseudofunctor.comp _ (_) _ (_) _ _ (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1 G') :
    ∃! θ : G ⟶ G', @LocalIdempotentCompletion.restrict _ (_) _ _ G G' θ = η :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  LocalIdempotentCompletion.existsUnique_restrict_eq η

end Checks.CompletedKacMoody
