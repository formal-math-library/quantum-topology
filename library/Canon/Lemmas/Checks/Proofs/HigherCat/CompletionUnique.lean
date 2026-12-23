import Canon.Bridge.Proofs.HigherCat.Completion.Transfer
import Canon.CobordismLurie.Completion

/-!
# The completion of a `Γ`-object is unique up to equivalence

Two completions of one `Γ`-object, formed with any replacements and any completion maps, are joined
by maps that are weak homotopy equivalences at every level of every value, and these maps commute
with the maps from the object that is completed.

## Main results

* `Checks.CompletionUnique.exists_levelwise_equivalences`
-/

open CategoryTheory HigherCat HigherCat.Bridge CobordismLurie

universe u

namespace Checks.CompletionUnique

variable {n : ℕ}

/-- Every `Γ`-object `A` has a map `r` to a `Γ`-object `R` that serves all its completions: each
completion `k` and `R` have levelwise weak equivalences to one `Γ`-object, compatibly with the maps
from `A`. -/
theorem exists_common_source (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    ∃ (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (r : A ⟶ R),
      ∀ {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {k : A ⟶ B}, IsCompletionOfGamma k →
        ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (b : B ⟶ C) (c : R ⟶ C),
          k ≫ b = r ≫ c ∧ (∀ m K, IsWeakEquivalence ((b.app m).app K)) ∧
            ∀ m K, IsWeakEquivalence ((c.app m).app K) := by
  obtain ⟨L, η, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{u} n
  let W : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n :=
    (Functor.whiskeringRight _ _ _).obj kanReplacement
  let N : 𝟭 (NUpleSimplicialSpace.{u} n) ⟶ W :=
    { app := fun X =>
        { app := fun K => kanReplacementUnit.app (X.obj K)
          naturality := fun _ _ g => kanReplacementUnit.naturality (X.map g) }
      naturality := fun _ _ g => NatTrans.ext (funext fun K =>
        kanReplacementUnit.naturality (g.app K)) }
  have hW : ∀ X K, SSet.KanComplex ((W.obj X).obj K) := fun _ _ => kanComplex_kanReplacement_obj _
  have hN : ∀ X K, IsWeakEquivalence ((N.app X).app K) := fun _ _ =>
    isWeakEquivalence_kanReplacementUnit_app _
  have hη : ∀ X : NUpleSimplicialSpace.{u} n, IsNFoldSegal X →
      (∀ K, SSet.KanComplex (X.obj K)) → IsCompletion (η.app X) := fun X hX kX =>
    have h := Canon.MultiSimplicialSpace.isCompletion_of_completionCells
      (canon_isNFoldSegalSpace hX kX) (hL X).1 (hL X).2
    ⟨hX, isCompleteNFoldSegal_of_canon h.isComplete, isDwyerKanEquivalence_of_universal h⟩
  let θ : 𝟭 (NUpleSimplicialSpace.{u} n) ⟶ W ⋙ L := N ≫ Functor.whiskerLeft W η
  refine ⟨A ⋙ W ⋙ L, Functor.whiskerLeft A θ, ?_⟩
  rintro B k ⟨P, j, i, rfl, hj, hi⟩
  have hc : ∀ m, IsCompletion (W.map (j.app m ≫ i.app m)) := fun m =>
    (hi m).map_kanReplacement (hj m) hW hN
  have hA := fun m => hη (W.obj (A.obj m)) (hc m).1 (hW _)
  have hB := fun m => hη (W.obj (B.obj m)) (hc m).2.1.1 (hW _)
  refine ⟨B ⋙ W ⋙ L, Functor.whiskerLeft B θ, Functor.whiskerRight (j ≫ i) (W ⋙ L), ?_,
    fun m K => (hN _ K).comp ((hB m).2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal
      (hc m).2.1 (hB m).2.1 K), fun m K =>
        (hc m).isWeakEquivalence_app_map_completion η (hA m) (hB m) K⟩
  ext m : 2
  exact θ.naturality ((j ≫ i).app m)

/-- **A completion is unique up to equivalence.**  Two completions `k` and `k'` of one `Γ`-object
are joined by a zigzag of maps that are weak homotopy equivalences at every level of every value,
compatibly with the maps from that object. -/
theorem exists_levelwise_equivalences {A B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {k : A ⟶ B} {k' : A ⟶ B'} (h : IsCompletionOfGamma k) (h' : IsCompletionOfGamma k') :
    ∃ (R C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (r : A ⟶ R) (b : B ⟶ C) (c : R ⟶ C)
      (c' : R ⟶ C') (b' : B' ⟶ C'), k ≫ b = r ≫ c ∧ k' ≫ b' = r ≫ c' ∧
        (∀ m K, IsWeakEquivalence ((b.app m).app K)) ∧
        (∀ m K, IsWeakEquivalence ((c.app m).app K)) ∧
        (∀ m K, IsWeakEquivalence ((c'.app m).app K)) ∧
        ∀ m K, IsWeakEquivalence ((b'.app m).app K) := by
  obtain ⟨R, r, hr⟩ := exists_common_source A
  obtain ⟨C, b, c, e, hb, hc⟩ := hr h
  obtain ⟨C', b', c', e', hb', hc'⟩ := hr h'
  exact ⟨R, C, C', r, b, c, c', b', e, e', hb, hc, hc', hb'⟩

end Checks.CompletionUnique
