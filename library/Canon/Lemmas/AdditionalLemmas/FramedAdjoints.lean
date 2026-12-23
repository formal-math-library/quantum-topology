import Canon.Bordism.Higher.BordFrGamma
import Canon.Lemmas.AdditionalLemmas.AdjointsOfCells

/-!
# Adjoints in the category of framed bordisms

The category of framed bordisms is a completion of a replacement of the space of framed bordisms. So
it has adjoints once every framed bordism occurs in 4-simplices of the replacement that present
adjunctions.

## Main results

* `AdditionalLemmas.hasAdjoints_of_isFramedBordismCategory`: adjoints in the category of framed bordisms.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord NUpleSimplicialSpace

namespace AdditionalLemmas

/-- The framed bordisms as tuples of length one, lifted to the same universe. -/
def frTuple (n : ℕ) : PBordFr n n ⟶
    (PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0}).obj (1 : ℕ)
    where
  app K := { app := fun L => ↾fun p => ULift.up ⟨(p.1.1, fun _ => p.1.2), by
    obtain ⟨r, σ, hI, hG⟩ := p.2
    exact ⟨⟨r, fun _ => ⟨σ, hI, hG⟩⟩, fun β β' h => absurd (Subsingleton.elim β β') h⟩⟩ }

/-- A framed bordism is a tuple of length one. -/
theorem isWeakEquivalence_frTuple (n : ℕ) (K) : IsWeakEquivalence ((frTuple n).app K) := by
  have : ∀ L, IsIso (((frTuple n).app K).app L) := fun L =>
    (isIso_iff_bijective _).2 ⟨fun p q h => Subtype.ext (Prod.ext
      (congrArg (fun t => t.down.1.1) h) (congrArg (fun t => t.down.1.2 0) h)), fun q => by
      obtain ⟨⟨r, h⟩, -⟩ := q.down.2
      obtain ⟨σ, hI, hG⟩ := h 0
      exact ⟨⟨(q.down.1.1, q.down.1.2 0), r, σ, hI, hG⟩, ULift.ext _ _ (Subtype.ext (Prod.ext rfl
        (funext fun β => congrArg q.down.1.2 (Subsingleton.elim 0 β))))⟩⟩
  have := NatIso.isIso_of_isIso_app ((frTuple n).app K)
  exact isWeakEquivalence_of_isIso _

/-- The category of framed bordisms has adjoints when in every levelwise Kan replacement of the
space of framed bordisms every framed bordism is, up to a path, the left adjoint of an adjunction
presented by a 4-simplex and the right adjoint of another one. -/
theorem hasAdjoints_of_isFramedBordismCategory {n : ℕ}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}
    (hk : IsFramedBordismCategory k)
    (h : ∀ {P : NUpleSimplicialSpace.{0} n} (j : PBordFr n n ⟶ P),
      (∀ K, IsWeakEquivalence (j.app K)) → IsNFoldSegal P → ∀ m, 0 < m → m < n →
      ∀ f : ((PBordFr n n).obj (op ((cellIndexFunctor m n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
      (∃ ω, AdmitsAdjoints.IsAdjunctionCell (P.cells m) ω ∧
        SSet.π₀.mk (edgeOf (P.cells m) ω 1 2) = SSet.π₀.mk ((j.app _).app (op ⦋0⦌) f)) ∧
      ∃ ω, AdmitsAdjoints.IsAdjunctionCell (P.cells m) ω ∧
        SSet.π₀.mk (edgeOf (P.cells m) ω 2 3) = SSet.π₀.mk ((j.app _).app (op ⦋0⦌) f)) :
    HasAdjoints (B.obj (1 : ℕ)) := by
  obtain ⟨P, j, i, -, hj, hi⟩ := hk
  have hj' : ∀ K, IsWeakEquivalence ((frTuple n ≫ j.app (1 : ℕ)).app K) := fun K =>
    (isWeakEquivalence_frTuple n K).comp (hj _ K)
  exact hasAdjoints_of_isCompletion hj' (hi _) (h _ hj' (hi _).1)

end AdditionalLemmas
