import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.KMonoidal.Sanity
import Canon.HigherCat.LoopGamma.Sanity
import Canon.Lemmas.HigherCat.LoopingCompletion

/-!
# Dwyer–Kan equivalences of monoidal categories

A Dwyer–Kan equivalence between k-monoidal complete n-fold Segal spaces, given as their
deloopings, is a weak equivalence at the levels that carry the underlying n-fold Segal spaces.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- A Dwyer–Kan equivalence between k-monoidal complete n-fold Segal spaces is a weak equivalence
at the levels `(1, …, 1, •)` with `k` ones. -/
theorem IsKMonoidal.isWeakEquivalence_app_loopIndex {k n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} (n + k)} (hX : IsKMonoidal k 0 X) (hY : IsKMonoidal k 0 Y)
    {f : X ⟶ Y} (hf : IsDwyerKanEquivalence f) (x : X.Obj) (K : Fin n → SimplexCategory) :
    IsWeakEquivalence (f.app (op (loopIndex k K))) := by
  have hc {Z : NUpleSimplicialSpace.{u} (n + k)} (hZ : IsKMonoidal k 0 Z) (z : Z.Obj) :
      IsCompleteNFoldSegal (iteratedLooping k Z z) := by
    have h := IsHybrid.iteratedLooping k hZ.1 z
    exact ⟨h.1, h.2.1, fun i => h.2.2.1 i (by omega)⟩
  have hw := (IsDwyerKanEquivalence.iteratedLoopingMap k hf rfl
    ).isWeakEquivalence_app_of_isCompleteNFoldSegal (hc hX x) (hc hY _) (op K)
  exact IsWeakEquivalence.of_comp_left (hX.isWeakEquivalence_toCell x K)
    (LoopGammaSanity.iteratedLoopingMap_toCell k f rfl K ▸ hw.comp (hY.isWeakEquivalence_toCell _ K))

end HigherCat
