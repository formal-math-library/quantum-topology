import Canon.Bridge.Proofs.HigherCat.Completion.Comparison
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.SymmetricMonoidal

/-!
# Completions of replacements share invariant conditions

Let `j : A ⟶ P` be a levelwise weak equivalence and `i : P ⟶ B` a completion value by value.
The Kan replacement of `j ≫ i` is a completion of that of `A`, and the functorial completion of
the library `Canon.MultiSimplicialSpace` turns it into a levelwise weak equivalence. So `B` is
joined, by levelwise weak equivalences of diagrams of Kan complexes, to a diagram that depends
only on `A`, and any two such `B` share the conditions invariant under these maps.

## Main results

* `HigherCat.Bridge.iff_of_isCompletion`
* `HigherCat.Bridge.isSymmetricMonoidalComplete_of_isCompletion`
-/

universe u w v

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}

/-- Between spaces completed by natural maps, the map induced by a completion is a levelwise
weak equivalence. -/
theorem IsCompletion.isWeakEquivalence_app_map_completion {f : X ⟶ Y} (hf : IsCompletion f)
    {L : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n} (η : 𝟭 _ ⟶ L)
    (hX : IsCompletion (η.app X)) (hY : IsCompletion (η.app Y))
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((L.map f).app K) := by
  have e := hf.2.2.comp_of_isNFoldSegal hY.2.2 hY.2.1.1
  rw [show f ≫ η.app Y = η.app X ≫ L.map f from η.naturality f] at e
  exact (IsDwyerKanEquivalence.of_comp_left_of_isCompleteNFoldSegal hX.2.2 e hX.1 hX.2.1
    hY.2.1).isWeakEquivalence_app_of_isCompleteNFoldSegal hX.2.1 hY.2.1 K

namespace Bridge

/-- Completions of replacements of one diagram share every condition invariant under levelwise
weak equivalences of diagrams of Kan complexes. -/
theorem iff_of_isCompletion {J : Type w} [Category.{v} J]
    {H : (J ⥤ NUpleSimplicialSpace.{u} n) → Prop}
    (hH : ∀ {X Y : J ⥤ NUpleSimplicialSpace.{u} n} (f : X ⟶ Y),
      (∀ m K, SSet.KanComplex ((X.obj m).obj K)) → (∀ m K, SSet.KanComplex ((Y.obj m).obj K)) →
        (∀ m K, IsWeakEquivalence ((f.app m).app K)) → (H X ↔ H Y))
    {A P B P' B' : J ⥤ NUpleSimplicialSpace.{u} n} (j : A ⟶ P) (i : P ⟶ B) (j' : A ⟶ P')
    (i' : P' ⟶ B') (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K))
    (hi : ∀ m, IsCompletion (i.app m)) (hj' : ∀ m K, IsWeakEquivalence ((j'.app m).app K))
    (hi' : ∀ m, IsCompletion (i'.app m)) : H B ↔ H B' := by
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
  have key : ∀ {P B : J ⥤ NUpleSimplicialSpace.{u} n} (j : A ⟶ P) (i : P ⟶ B),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) → (∀ m, IsCompletion (i.app m)) →
        (H B ↔ H ((A ⋙ W) ⋙ L)) := by
    intro P B j i hj hi
    have hc : ∀ m, IsCompletion (W.map (j.app m ≫ i.app m)) := fun m =>
      (hi m).map_kanReplacement (hj m) hW hN
    have hB : ∀ m, IsCompleteNFoldSegal (W.obj (B.obj m)) := fun m => (hc m).2.1
    have hcA := fun m => hη (W.obj (A.obj m)) (hc m).1 (hW _)
    have hcB := fun m => hη (W.obj (B.obj m)) (hB m).1 (hW _)
    exact ((hH (Functor.whiskerLeft B N) (fun m K => (hi m).2.1.2.1 K.unop) (fun _ => hW _)
        fun m => hN _).trans
      (hH (Functor.whiskerLeft (B ⋙ W) η) (fun _ => hW _) (fun m K => (hcB m).2.1.2.1 K.unop)
        fun m => (hcB m).2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal (hB m)
          (hcB m).2.1)).trans
      (hH (Functor.whiskerRight (Functor.whiskerRight (j ≫ i) W) L)
        (fun m K => (hcA m).2.1.2.1 K.unop) (fun m K => (hcB m).2.1.2.1 K.unop)
        fun m => (hc m).isWeakEquivalence_app_map_completion η (hcA m) (hcB m)).symm
  exact (key j i hj hi).trans (key j' i' hj' hi').symm

variable {d : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} d} {Y : Canon.GammaSpace.{u} d}

/-- A completion, value by value, of a replacement of a functor with a comparison to a symmetric
monoidal n-fold Segal space is symmetric monoidal, with complete values. -/
theorem isSymmetricMonoidalComplete_of_isCompletion (c : A ⟶ ofGammaSpace Y)
    (hc : ∀ m K, IsWeakEquivalence ((c.app m).app K))
    (hY : Y.IsSymmetricMonoidalNFoldSegalSpace) {P B : SegalGamma ⥤ NUpleSimplicialSpace.{u} d}
    (j : A ⟶ P) (i : P ⟶ B) (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K))
    (hi : ∀ m, IsCompletion (i.app m)) : IsSymmetricMonoidalComplete B := by
  obtain ⟨B₀, η, hη⟩ := Canon.GammaSpace.exists_isCompletion hY.isNFold
  refine ⟨?_, fun m => (hi m).2.1⟩
  exact (iff_of_isCompletion (H := IsSymmetricMonoidal) isSymmetricMonoidal_iff_of_levelwise j i c
    (Functor.whiskerLeft toCanonGamma (Functor.curry.map η)) hj hi hc fun m =>
      ⟨isNFoldSegal_of_canon (hY.isNFold m), isCompleteNFoldSegal_of_canon (hη.level m).isComplete,
        isDwyerKanEquivalence_of_universal (hη.level m)⟩).2
    (isSymmetricMonoidalComplete_ofGammaSpace
      (hη.isSymmetricMonoidalCompleteNFoldSegalSpace hY)).1

end Bridge

end HigherCat
