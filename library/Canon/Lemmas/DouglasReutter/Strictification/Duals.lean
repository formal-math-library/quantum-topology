import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.DouglasReutter.Strictification.Words
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.RibbonDual
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Duals of signed words

The signed words of a braided monoidal category with right duals are braided, a twist of the
category is a twist of the words, and every word has a chosen right dual: the list of its letters
in the opposite order with the opposite signs.  The pairing of a negative letter is the pairing
of the positive one, turned around by the braiding and the twist.

## Main definitions

* `DouglasReutter.SignedWord.twist θ`: the twist on the words.
* `DouglasReutter.SignedWord.dual w`: the dual word.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace DouglasReutter.SignedWord

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The opposite letter: the same object with the other sign. -/
def flipLetter (a : C × Bool) : C × Bool :=
  (a.1, !a.2)

/-- The dual list: the opposite letters in the opposite order. -/
def dualList : List (C × Bool) → List (C × Bool)
  | [] => []
  | a :: l => dualList l ++ [flipLetter a]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The dual of a concatenation is the concatenation of the duals in the opposite order. -/
theorem dualList_append : ∀ l l' : List (C × Bool),
    dualList (l ++ l') = dualList l' ++ dualList l
  | [], l' => (List.append_nil _).symm
  | a :: l, l' => by
    rw [List.cons_append, dualList, dualList, dualList_append l l', List.append_assoc]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Taking the dual list twice gives the list back. -/
theorem dualList_dualList : ∀ l : List (C × Bool), dualList (dualList l) = l
  | [] => rfl
  | a :: l => by
    rw [dualList, dualList_append, dualList_dualList l]
    cases a with
    | mk X b => simp [dualList, flipLetter]

/-- The dual word. -/
def dual (w : SignedWord C) : SignedWord C :=
  ⟨dualList w.letters⟩

/-- The dual of a tensor product of words is the tensor product of the duals in the opposite
order. -/
theorem dual_tensor (w w' : SignedWord C) : dual (w ⊗ w') = dual w' ⊗ dual w :=
  SignedWord.ext (dualList_append _ _)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Taking the dual word twice gives the word back. -/
theorem dual_dual (w : SignedWord C) : dual (dual w) = w :=
  SignedWord.ext (dualList_dualList _)

/-- The pairing of the images of a positive letter and its opposite in the category. -/
@[instance_reducible]
def objPairing (X : C) :
    ExactPairing ((forget C).obj ⟨[(X, true)]⟩) ((forget C).obj ⟨[(X, false)]⟩) :=
  exactPairingCongr (ρ_ X) (ρ_ (Xᘁ : C))

/-- The pairing of a positive letter and its opposite in the words. -/
@[instance_reducible]
noncomputable def positivePairing (X : C) :
    ExactPairing (⟨[(X, true)]⟩ : SignedWord C) ⟨[(X, false)]⟩ :=
  @ExactPairing.ofFullyFaithful _ _ _ _ _ _ (forget C) _ _ _ _ _ (objPairing X)

variable [BraidedCategory C]

noncomputable instance : BraidedCategory (SignedWord C) :=
  BraidedCategory.ofFullyFaithful (forget C)

noncomputable instance : (forget C).Braided where
  braided w w' := by
    have h : (forget C).map (β_ w w').hom =
        δ (forget C) w w' ≫ (β_ ((forget C).obj w) ((forget C).obj w')).hom ≫ μ (forget C) w' w :=
      (forget C).map_preimage _
    rw [h, Functor.Monoidal.μ_δ_assoc]

variable (θ : 𝟭 C ≅ 𝟭 C)

/-- An automorphism of the identity functor of the category acts on the words through the
objects for which they stand. -/
noncomputable def twist : 𝟭 (SignedWord C) ≅ 𝟭 (SignedWord C) :=
  NatIso.ofComponents (fun w => fullyFaithfulForget.preimageIso (θ.app w.obj)) fun f =>
    (forget C).map_injective (θ.hom.naturality f.hom)

omit [BraidedCategory C] in
/-- The underlying morphism of the twist of a word is the twist of its object. -/
@[simp]
theorem twist_hom_app_hom (w : SignedWord C) :
    ((twist θ).hom.app w).hom = θ.hom.app w.obj :=
  rfl

variable {θ}

/-- A twist of the category gives a twist of the words. -/
theorem isTwist_twist (hθ : IsTwist θ) : IsTwist (twist θ) := by
  intro X Y
  refine (forget C).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, Functor.map_braiding, Functor.map_braiding,
    Functor.Monoidal.map_tensor]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  have h := θ.hom.naturality (μ (forget C) X Y)
  have h' := hθ ((forget C).obj X) ((forget C).obj Y)
  change θ.hom.app ((forget C).obj (X ⊗ Y)) =
    δ (forget C) X Y ≫ (β_ ((forget C).obj X) ((forget C).obj Y)).hom ≫
      (β_ ((forget C).obj Y) ((forget C).obj X)).hom ≫
      (θ.hom.app ((forget C).obj X) ⊗ₘ θ.hom.app ((forget C).obj Y)) ≫ μ (forget C) X Y
  simp only [Functor.id_map] at h
  rw [← reassoc_of% h', ← h]
  exact (Functor.Monoidal.δ_μ_assoc (forget C) X Y (θ.hom.app _)).symm

/-- For a ribbon structure the twists of the two members of a pairing of words slide into each
other through the evaluation. -/
theorem twist_whiskerRight_evaluation (hθ : IsRibbon θ) (X Y : SignedWord C) [ExactPairing X Y] :
    (twist θ).hom.app Y ▷ X ≫ ε_ X Y = Y ◁ (twist θ).hom.app X ≫ ε_ X Y := by
  refine (forget C).map_injective ?_
  have h := @IsRibbon.whiskerRight_app_comp_evaluation C _ _ _ _ θ hθ ((forget C).obj X)
    ((forget C).obj Y) (Functor.Monoidal.mapExactPairing (forget C) X Y)
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft, Category.assoc]
  change δ (forget C) Y X ≫ θ.hom.app ((forget C).obj Y) ▷ (forget C).obj X ≫
      μ (forget C) Y X ≫ (forget C).map (ε_ X Y) =
    δ (forget C) Y X ≫ (forget C).obj Y ◁ θ.hom.app ((forget C).obj X) ≫
      μ (forget C) Y X ≫ (forget C).map (ε_ X Y)
  rw [cancel_epi, ← cancel_mono (η (forget C))]
  simp only [Category.assoc]
  exact h

variable (θ)

/-- The pairing of a letter and its opposite: for a negative letter the pairing of the positive
one turned around by the braiding and the twist. -/
@[instance_reducible]
noncomputable def letterPairing : ∀ a : C × Bool,
    ExactPairing (⟨[a]⟩ : SignedWord C) ⟨[flipLetter a]⟩
  | (X, true) => positivePairing X
  | (X, false) =>
    @Pivotal.twistedSwap (SignedWord C) _ _ _ ⟨[(X, true)]⟩ ⟨[(X, false)]⟩ (positivePairing X)
      ((twist θ).app _)

/-- The pairing of a list and its dual list: the tensor product of the pairings of its
letters. -/
@[instance_reducible]
noncomputable def listPairing : ∀ l : List (C × Bool),
    ExactPairing (⟨l⟩ : SignedWord C) ⟨dualList l⟩
  | [] => exactPairingUnit
  | a :: l =>
    @ExactPairing.tensor (SignedWord C) _ _ ⟨[a]⟩ ⟨l⟩ ⟨[flipLetter a]⟩ ⟨dualList l⟩
      (letterPairing θ a) (listPairing l)

/-- The pairing of a word and its dual word. -/
@[instance_reducible]
noncomputable def pairing (w : SignedWord C) : ExactPairing w (dual w) :=
  listPairing θ w.letters

end DouglasReutter.SignedWord
