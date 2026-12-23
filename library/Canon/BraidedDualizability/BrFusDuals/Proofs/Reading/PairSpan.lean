/-
Spans whose two legs are jointly an equivalence to a product.
-/
import Canon.PrTensor.Presentation.Proofs.BrFus.Reading.CompositionFunctor

/-!
# Pair spans

Two maps `α : P ⟶ A` and `β : P ⟶ B` of fold Segal spaces form a pair span when together they
are a levelwise weak equivalence to the product. The composition witnesses over three objects
with their two short sides are the example. Pair spans pass to the spaces of arrows, and their
two legs are an equivalence to pairs on homotopy categories.

* `BraidedDualizability.Reading.IsPairSpan`, `IsPairSpan.homSpace`
* `BraidedDualizability.Reading.isPairSpan_comp`: the witnesses over three objects.
* `BraidedDualizability.Reading.IsPairSpan.isEquivalence`: the equivalence to pairs.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.Reading

/-- The two legs of a span of fold Segal spaces are jointly a levelwise weak equivalence to the
product of two complete spaces. -/
structure IsPairSpan {n : ℕ} {P A B : NUpleSimplicialSpace.{v} n} (α : P ⟶ A) (β : P ⟶ B) :
    Prop where
  /-- The apex satisfies the Segal conditions. -/
  segal : IsNFoldSegal P
  /-- The target of the first leg is complete. -/
  fst_complete : IsCompleteNFoldSegal A
  /-- The target of the second leg is complete. -/
  snd_complete : IsCompleteNFoldSegal B
  /-- The legs are jointly an equivalence at each level. -/
  weak : ∀ k, IsWeakEquivalence ((lift α β).app k)

/-- An equivalence to a product of complete spaces gives one on the spaces of arrows between two
objects. -/
theorem isWeakEquivalence_lift_homSpaceMap {n : ℕ} {P A B : NUpleSimplicialSpace.{v} (n + 1)}
    (hP : IsNFoldSegal P) (hA : IsCompleteNFoldSegal A) (hB : IsCompleteNFoldSegal B)
    (e : P ⟶ A ⊗ B) (he : ∀ k, IsWeakEquivalence (e.app k)) (t t' : P.Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (lift ((homSpaceMap (e ≫ fst A B) t t').app k)
      ((homSpaceMap (e ≫ snd A B) t t').app k)) := by
  have kAB : ∀ k, SSet.KanComplex ((A ⊗ B).obj k) := fun k =>
    have : SSet.KanComplex (A.obj k) := hA.1.kanComplex_level k
    have : SSet.KanComplex (B.obj k) := hB.1.kanComplex_level k
    kanComplex_tensor _ _
  have h₁ := isWeakEquivalence_homSpaceMapOfEq_app e (x := t) (x' := t') rfl rfl hP.kanComplex_level
    kAB he k
  rw [homSpaceMapOfEq_rfl] at h₁
  have : IsIso (lift ((homSpaceMap (fst A B) (objMap e t) (objMap e t')).app k)
      ((homSpaceMap (snd A B) (objMap e t) (objMap e t')).app k)) :=
    isIso_lift_homSpaceMap_app _ _ (isIso_lift_fst_snd_app A B) _ _ _
  have h₂ := h₁.comp (isWeakEquivalence_of_isIso
    (lift ((homSpaceMap (fst A B) (objMap e t) (objMap e t')).app k)
      ((homSpaceMap (snd A B) (objMap e t) (objMap e t')).app k)))
  rw [comp_lift, ← NatTrans.comp_app, ← NatTrans.comp_app, ← homSpaceMap_comp,
    ← homSpaceMap_comp] at h₂
  exact h₂

/-- The spaces of arrows between two objects of the apex of a pair span form a pair span. -/
theorem IsPairSpan.homSpace {n : ℕ} {P A B : NUpleSimplicialSpace.{v} (n + 1)} {α : P ⟶ A}
    {β : P ⟶ B} (h : IsPairSpan α β) (t t' : P.Obj) :
    IsPairSpan (homSpaceMap α t t') (homSpaceMap β t t') := by
  refine ⟨h.segal.homSpace t t', isCompleteNFoldSegal_homSpace h.fst_complete _ _,
    isCompleteNFoldSegal_homSpace h.snd_complete _ _, fun k => ?_⟩
  have key : ∀ (p : P ⟶ A) (q : P ⟶ B), lift α β ≫ fst A B = p → lift α β ≫ snd A B = q →
      IsWeakEquivalence ((lift (homSpaceMap p t t') (homSpaceMap q t t')).app k) := by
    rintro p q rfl rfl
    exact isWeakEquivalence_lift_homSpaceMap h.segal h.fst_complete h.snd_complete (lift α β)
      h.weak t t' k
  exact key α β (lift_fst α β) (lift_snd α β)

/-- The two short sides of the witnesses over three objects form a pair span. -/
theorem isPairSpan_comp {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}
    (hX : IsCompleteNFoldSegal X) (x y z : X.Obj) :
    IsPairSpan (X.compFirst x y z) (X.compSecond x y z) :=
  ⟨hX.1.compSpace x y z, isCompleteNFoldSegal_homSpace hX x y, isCompleteNFoldSegal_homSpace hX y z,
    isWeakEquivalence_compEdges hX x y z⟩

variable {n : ℕ} {P A B : NUpleSimplicialSpace.{v} (n + 1)} {α : P ⟶ A} {β : P ⟶ B}

/-- The functor to pairs of a pair span is an equivalence. -/
theorem IsPairSpan.isEquivalence (h : IsPairSpan α β) :
    (Functor.prod' (hoCat.map α) (hoCat.map β)).IsEquivalence := by
  have h' := isEquivalence_pairFunctor h.segal h.fst_complete h.snd_complete (lift α β) h.weak
  rwa [lift_fst, lift_snd] at h'

end BraidedDualizability.Reading

end
