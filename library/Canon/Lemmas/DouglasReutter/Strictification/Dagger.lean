/-
The signed words of a dagger pivotal category form a strict monoidal category with duals.
-/
import Canon.Lemmas.CategoryTheory.Dagger.Semistrict

/-!
# Signed words in a dagger pivotal category

The signed words of a monoidal category with duals form an equivalent strict monoidal category.  If
the category is dagger pivotal, then the adjoints, and unitary pairings of the letters with their
opposites, make the words a monoidal category with duals in which the equations `x** = x`,
`(x ⊗ y)* = y* ⊗ x*` and `e_x† = i_{x*}` hold.  If the category is dagger tortile, then the words
are a braided monoidal category with duals.

## Main definitions

* `DouglasReutter.SignedWord.daggerPairing`: the unitary pairing of a word with its dual.
* `DouglasReutter.SignedWord.withDuals`: the monoidal category with duals.

## Main results

* `DouglasReutter.SignedWord.isBraidedWithDuals`: braiding and balancing of the words are unitary.
* `DouglasReutter.SignedWord.isPivotal_forget`: the equivalence of the words with the category is
  pivotal.
-/

universe v u

open CategoryTheory MonoidalCategory ExactPairing PivotalCategory TensorCat
open ComplementaryLemmas.DaggerDuals Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.IsUnitaryMonoidal

namespace DouglasReutter.SignedWord

section Pairings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The pairing of a list and its dual list: the tensor product of pairings of its letters. -/
@[instance_reducible]
noncomputable def wordPairing
    (p : ∀ a : C × Bool, ExactPairing (⟨[a]⟩ : SignedWord C) ⟨[flipLetter a]⟩) :
    ∀ l : List (C × Bool), ExactPairing (⟨l⟩ : SignedWord C) ⟨dualList l⟩
  | [] => exactPairingUnit
  | a :: l =>
    @ExactPairing.tensor (SignedWord C) _ _ ⟨[a]⟩ ⟨l⟩ ⟨[flipLetter a]⟩ ⟨dualList l⟩
      (p a) (wordPairing p l)

/-- The pairings of words in a braided category with a twist are of this kind. -/
theorem listPairing_eq_wordPairing [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    ∀ l : List (C × Bool), listPairing θ l = wordPairing (letterPairing θ) l
  | [] => rfl
  | a :: l => congrArg (@ExactPairing.tensor (SignedWord C) _ _ ⟨[a]⟩ ⟨l⟩ ⟨[flipLetter a]⟩
      ⟨dualList l⟩ (letterPairing θ a)) (listPairing_eq_wordPairing θ l)

variable {p : ∀ a : C × Bool, ExactPairing (⟨[a]⟩ : SignedWord C) ⟨[flipLetter a]⟩}

/-- The pairing of a one-letter word is the pairing of its letter. -/
theorem wordPairing_singleton (a : C × Bool) : wordPairing p [a] = p a := by
  apply Pivotal.pairing_ext
  let _ := p a
  refine (Pivotal.tensor_unit_evaluation (D := SignedWord C) (X := (⟨[a]⟩ : SignedWord C))
    (Y := ⟨[flipLetter a]⟩)).trans ?_
  change (𝟙 (⟨[flipLetter a]⟩ : SignedWord C) ⊗ₘ 𝟙 (⟨[a]⟩ : SignedWord C)) ≫ _ = _
  rw [id_tensorHom_id]
  exact Category.id_comp _

/-- The pairing of a concatenation of lists is the tensor product of their pairings. -/
theorem wordPairing_append : ∀ l l' : List (C × Bool),
    wordPairing p (l ++ l') = Pivotal.castPairing rfl (SignedWord.ext (dualList_append l l').symm)
      (@ExactPairing.tensor (SignedWord C) _ _ ⟨l⟩ ⟨l'⟩ ⟨dualList l⟩ ⟨dualList l'⟩
        (wordPairing p l) (wordPairing p l'))
  | [], l' => by
    apply Pivotal.pairing_ext
    rw [Pivotal.castPairing_evaluation]
    let _ := wordPairing p l'
    change ε_ (⟨l'⟩ : SignedWord C) ⟨dualList l'⟩ =
      _ ≫ ε_ (𝟙_ (SignedWord C) ⊗ ⟨l'⟩) ((⟨dualList l'⟩ : SignedWord C) ⊗ 𝟙_ _)
    rw [Pivotal.unit_tensor_evaluation]
    rw [rightUnitor_hom_eq, leftUnitor_hom_eq, eqToHom_tensorHom_eqToHom,
      eqToHom_tensorHom_eqToHom]
    exact ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm
  | a :: l, l' => by
    have ih := wordPairing_append l l'
    change @ExactPairing.tensor (SignedWord C) _ _ ⟨[a]⟩ ⟨l ++ l'⟩ ⟨[flipLetter a]⟩
      ⟨dualList (l ++ l')⟩ (p a) (wordPairing p (l ++ l')) = _
    rw [ih]
    refine (Pivotal.tensor_castPairing rfl rfl rfl _ (p a) _).trans ?_
    refine Eq.trans ?_ (congrArg (Pivotal.castPairing _ _)
      (Pivotal.castPairing_tensor_assoc (p a) (wordPairing p l) (wordPairing p l')
        rfl (SignedWord.ext (List.append_assoc _ _ _)) rfl rfl))
    exact (Pivotal.castPairing_castPairing _ _ _ _ _).symm

end Pairings

section Dagger

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [DaggerCategory C]

/-- The adjoint of a morphism of words is the adjoint of the underlying morphism. -/
instance : DaggerCategory (SignedWord C) where
  dagger f := ⟨f.hom†⟩
  dagger_id w := SignedWord.hom_ext (DaggerCategory.dagger_id w.obj)
  dagger_comp f g := SignedWord.hom_ext (DaggerCategory.dagger_comp f.hom g.hom)
  dagger_dagger f := SignedWord.hom_ext (DaggerCategory.dagger_dagger f.hom)

/-- A morphism of words is unitary if and only if the underlying morphism is. -/
theorem isUnitary_iff {w w' : SignedWord C} {f : w ⟶ w'} : IsUnitary f ↔ IsUnitary f.hom :=
  ⟨fun h => ⟨congrArg Hom.hom h.1, congrArg Hom.hom h.2⟩,
    fun h => ⟨SignedWord.hom_ext h.1, SignedWord.hom_ext h.2⟩⟩

variable [IsDaggerMonoidal C]

/-- The isomorphisms that merge two words are unitary. -/
theorem isUnitary_mergeIso : ∀ l l' : List (C × Bool), IsUnitary (mergeIso l l').hom
  | [], l' => IsDaggerMonoidal.isUnitary_leftUnitor (listObj l')
  | a :: l, l' => (IsDaggerMonoidal.isUnitary_associator _ _ _).comp
      ((isUnitary_mergeIso l l').whiskerLeft (letterObj a))

/-- The signed words of a dagger monoidal category form one. -/
instance : IsDaggerMonoidal (SignedWord C) where
  dagger_tensorHom {u v w x} f g := by
    refine SignedWord.hom_ext ?_
    change ((mergeIso _ _).inv ≫ (f.hom ⊗ₘ g.hom) ≫ (mergeIso _ _).hom)† =
      (mergeIso _ _).inv ≫ (f.hom† ⊗ₘ g.hom†) ≫ (mergeIso _ _).hom
    rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp, IsDaggerMonoidal.dagger_tensorHom,
      (isUnitary_mergeIso _ _).dagger_hom, (isUnitary_mergeIso _ _).dagger_inv, Category.assoc]
  isUnitary_associator _ _ _ := .eqToHom (SignedWord.ext (List.append_assoc _ _ _))
  isUnitary_leftUnitor _ := .eqToHom (SignedWord.ext (List.nil_append _))
  isUnitary_rightUnitor _ := .eqToHom (SignedWord.ext (List.append_nil _))

/-- The pairing of a letter and its opposite: for a negative letter the adjoint of that of the
positive one. -/
@[instance_reducible]
noncomputable def daggerLetterPairing : ∀ a : C × Bool,
    ExactPairing (⟨[a]⟩ : SignedWord C) ⟨[flipLetter a]⟩
  | (X, true) => positivePairing X
  | (X, false) => @ExactPairing.dagger (SignedWord C) _ _ _ _ ⟨[(X, true)]⟩ ⟨[(X, false)]⟩
      (positivePairing X)

/-- The pairing of the opposite of a letter is the adjoint of the pairing of the letter. -/
theorem daggerLetterPairing_flip : ∀ a : C × Bool,
    daggerLetterPairing (flipLetter a) = Pivotal.castPairing rfl
      (congrArg (fun b => (⟨[b]⟩ : SignedWord C)) (flipLetter_flipLetter a).symm)
      (@ExactPairing.dagger (SignedWord C) _ _ _ _ ⟨[a]⟩ ⟨[flipLetter a]⟩ (daggerLetterPairing a))
  | (_, true) => rfl
  | (X, false) => ((Pivotal.castPairing_refl _ _ _).trans
      (ExactPairing.dagger_dagger (positivePairing X))).symm

/-- The pairing of a dual list is the adjoint of the pairing of the list. -/
theorem wordPairing_dualList : ∀ l : List (C × Bool),
    wordPairing daggerLetterPairing (dualList l) = Pivotal.castPairing rfl
      (SignedWord.ext (dualList_dualList l).symm)
      (@ExactPairing.dagger (SignedWord C) _ _ _ _ ⟨l⟩ ⟨dualList l⟩
        (wordPairing daggerLetterPairing l))
  | [] => ((Pivotal.castPairing_refl _ _ _).trans (Pivotal.pairing_ext _ _
      (IsDaggerMonoidal.isUnitary_rightUnitor (𝟙_ (SignedWord C))).dagger_inv)).symm
  | a :: l => by
    have ih := wordPairing_dualList l
    change wordPairing daggerLetterPairing (dualList l ++ [flipLetter a]) = _
    rw [wordPairing_append]
    have key : @ExactPairing.tensor (SignedWord C) _ _ ⟨dualList l⟩ ⟨[flipLetter a]⟩
        ⟨dualList (dualList l)⟩ ⟨[flipLetter (flipLetter a)]⟩
        (wordPairing daggerLetterPairing (dualList l)) (daggerLetterPairing (flipLetter a)) =
      Pivotal.castPairing rfl (congrArg₂ MonoidalCategory.tensorObj
          (congrArg (fun b => (⟨[b]⟩ : SignedWord C)) (flipLetter_flipLetter a).symm)
          (SignedWord.ext (dualList_dualList l).symm))
        (@ExactPairing.dagger (SignedWord C) _ _ _ _ ((⟨[a]⟩ : SignedWord C) ⊗ ⟨l⟩)
          ((⟨dualList l⟩ : SignedWord C) ⊗ ⟨[flipLetter a]⟩)
          (@ExactPairing.tensor (SignedWord C) _ _ ⟨[a]⟩ ⟨l⟩ ⟨[flipLetter a]⟩ ⟨dualList l⟩
            (daggerLetterPairing a) (wordPairing daggerLetterPairing l))) := by
      rw [ih, daggerLetterPairing_flip, Pivotal.tensor_castPairing, ExactPairing.dagger_tensor]
    refine (congrArg (Pivotal.castPairing _ _) (((congrArg _ (wordPairing_singleton _)).trans
      key))).trans ?_
    exact Pivotal.castPairing_castPairing _ _ _ _ _

end Dagger

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [LeftRigidCategory C] [PivotalCategory C] [IsDaggerPivotal C]

variable (C) in
/-- The left duals of a dagger category as right duals. -/
@[instance_reducible]
def daggerRightDuals : RightRigidCategory C where
  rightDual X := { rightDual := ᘁX, exact := adjointPairing X }

attribute [local instance] daggerRightDuals

/-- The isomorphisms that compare tensor products of words with those of their objects are
unitary. -/
instance : (forget C).IsUnitaryMonoidal :=
  ⟨.id (𝟙_ C), fun w w' => isUnitary_mergeIso w.letters w'.letters⟩

/-- The adjoint of the image of a pairing of words is the image of the adjoint. -/
theorem dagger_mapExactPairing {w w' : SignedWord C} (p : ExactPairing w w') :
    @ExactPairing.dagger C _ _ _ _ _ _ (Functor.Monoidal.mapExactPairing (forget C) w w') =
      @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ (forget C) _ w' w
        (ExactPairing.dagger w w') :=
  (forget C).dagger_mapExactPairing (fun _ => rfl) p

/-- The image of the pairing of a positive letter and its opposite. -/
theorem mapExactPairing_positivePairing (X : C) :
    @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ (forget C) _ _ _ (positivePairing X) =
      objPairing X := by
  apply Pivotal.pairing_ext
  let _ := objPairing X
  change μ (forget C) _ _ ≫ (forget C).map ((forget C).preimage (δ (forget C) _ _ ≫ ε_ _ _ ≫
    ε (forget C))) ≫ η (forget C) = _
  rw [Functor.map_preimage]
  simp

/-- The pairing of a positive letter and its opposite is unitary. -/
theorem isUnitary_map_positivePairing (X : C) :
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ (forget C) _ _ _
      (positivePairing X)).IsUnitary := by
  rw [mapExactPairing_positivePairing]
  refine (isUnitary_adjointPairing X).congr (f := (ρ_ X).inv) (g := (ρ_ (ᘁX : C)).hom)
    (IsDaggerMonoidal.isUnitary_rightUnitor X).inv (IsDaggerMonoidal.isUnitary_rightUnitor _) ?_
  let _ := adjointPairing X
  change ((ᘁX : C) ⊗ 𝟙_ C) ◁ (ρ_ X).inv ≫ ((ᘁX : C) ⊗ 𝟙_ C) ◁ (ρ_ X).hom ≫
    (ρ_ (ᘁX : C)).hom ▷ X ≫ ε_ X (ᘁX : C) = (ρ_ (ᘁX : C)).hom ▷ X ≫ ε_ X (ᘁX : C)
  simp

/-- The pairing of a letter and its opposite is unitary. -/
theorem isUnitary_map_daggerLetterPairing : ∀ a : C × Bool,
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ (forget C) _ _ _
      (daggerLetterPairing a)).IsUnitary
  | (X, true) => isUnitary_map_positivePairing X
  | (X, false) => by
    have h := (isUnitary_map_positivePairing X).dagger
    rwa [dagger_mapExactPairing] at h

/-- The pairing of a word and its dual is unitary. -/
theorem isUnitary_map_wordPairing : ∀ l : List (C × Bool),
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ (forget C) _ _ _
      (wordPairing daggerLetterPairing l)).IsUnitary
  | [] => isUnitary_exactPairingUnit.congr (f := ε (forget C)) (g := η (forget C)) isUnitary_ε
      (isUnitary_ε.inv (e := Functor.Monoidal.εIso (forget C)))
      (Functor.Monoidal.areMates_ε (forget C))
  | a :: l => by
    let _ := daggerLetterPairing a
    let _ := wordPairing daggerLetterPairing l
    have h := (isUnitary_map_daggerLetterPairing a).tensor (isUnitary_map_wordPairing l)
    exact h.congr (f := μ (forget C) _ _) (g := δ (forget C) _ _) (isUnitary_μ _ _)
      ((isUnitary_μ _ _).inv (e := Functor.Monoidal.μIso (forget C) _ _))
      (Functor.Monoidal.areMates_μ (forget C))

/-- The pairing of a word and its dual. -/
@[instance_reducible]
noncomputable def daggerPairing (w : SignedWord C) : ExactPairing w (dual w) :=
  wordPairing daggerLetterPairing w.letters

attribute [local instance] daggerPairing

/-- The mates of a morphism of words for the pairings of the words and for their adjoints agree. -/
theorem exists_areMates {w w' : SignedWord C} (f : w ⟶ w') :
    ∃ g : dual w' ⟶ dual w, AreMates f g ∧
      @AreMates (SignedWord C) _ _ (dual w') w' (dual w) w (ExactPairing.dagger w' (dual w'))
        (ExactPairing.dagger w (dual w)) g f := by
  obtain ⟨g, h, h'⟩ := (isUnitary_map_wordPairing w.letters).exists_areMates
    (isUnitary_map_wordPairing w'.letters) f.hom
  refine ⟨⟨g⟩, .of_map (F := forget C) h, ?_⟩
  refine @AreMates.of_map _ _ _ _ _ _ (forget C) _ _ _ _ _ _ (_) (_) _ _ ?_
  rwa [dagger_mapExactPairing, dagger_mapExactPairing] at h'

variable (C) in
/-- The signed words of a dagger pivotal category form a monoidal category with duals. -/
noncomputable def withDuals : MonoidalCategoryWithDuals (SignedWord C) where
  star := dual
  star_star := dual_dual
  dagger f := f†
  dagger_dagger := DaggerCategory.dagger_dagger
  dagger_comp := DaggerCategory.dagger_comp
  star_tensor := dual_tensor
  dagger_tensor := IsDaggerMonoidal.dagger_tensorHom
  unit w := η_ w (dual w)
  counit w := ε_ w (dual w)
  triangle_left w := by
    have h := ExactPairing.evaluation_coevaluation w (dual w)
    rw [reassoc_of% h]
    simp
  triangle_right w := by
    have h := ExactPairing.coevaluation_evaluation w (dual w)
    rw [reassoc_of% h]
    simp
  dagger_counit w := by
    have h : η_ (dual w) (dual (dual w)) = (ε_ w (dual w))† ≫ _ :=
      (congrArg (fun q : ExactPairing (dual w) (dual (dual w)) => q.coevaluation')
        (wordPairing_dualList w.letters)).trans
          (Pivotal.castPairing_coevaluation rfl (dual_dual w).symm (ExactPairing.dagger w (dual w)))
    rw [h, Category.assoc, eqToHom_tensorHom_eqToHom, eqToHom_trans]
    exact (Category.comp_id _).symm
  unit_natural f := by
    obtain ⟨g, h, h'⟩ := exists_areMates f
    exact ⟨g, coevaluation_comp_of_areMates h, h'.symm⟩
  unit_tensor w w' := by
    have h : η_ (w ⊗ w') (dual (w ⊗ w')) = η_ (w ⊗ w') (dual w' ⊗ dual w) ≫ _ :=
      (congrArg (fun q : ExactPairing (w ⊗ w') (dual (w ⊗ w')) => q.coevaluation')
        (wordPairing_append w.letters w'.letters)).trans
          (Pivotal.castPairing_coevaluation rfl (dual_tensor w w').symm ExactPairing.tensor)
    rw [h, eqToHom_tensorHom_eqToHom, ExactPairing.tensor_coevaluation]
    simp [monoidalComp]

instance : IsStrictMonoidal (SignedWord C) where
  tensor_assoc _ _ _ := SignedWord.ext (List.append_assoc _ _ _)
  tensor_unit _ := SignedWord.ext (List.append_nil _)
  unit_tensor _ := SignedWord.ext (List.nil_append _)
  associator_eq _ _ _ := rfl
  unitor_tensor_unit_eq _ := rfl
  unitor_unit_tensor_eq _ := rfl

/-- The equivalence of the words with the category respects duals up to unitary isomorphisms. -/
theorem isUnitary_mapLeftDualIso (w : SignedWord C) :
    letI := (withDuals C).leftRigidCategory
    IsUnitary ((forget C).mapLeftDualIso w).hom := by
  let _ := (withDuals C).leftRigidCategory
  let p := Functor.Monoidal.mapExactPairing (forget C) w (dual w)
  have hp : p.IsUnitary := isUnitary_map_wordPairing w.letters
  let s := adjointPairing ((forget C).obj w)
  have h := areMates_dagger (areMates_rightDualIso_hom p s)
  have hs : ExactPairing.dagger ((forget C).obj w) (ᘁ((forget C).obj w) : C) =
    HasLeftDual.exact := ExactPairing.dagger_dagger _
  rw [DaggerCategory.dagger_id, hp.dagger_hom, dagger_mapExactPairing, hs] at h
  have e := @AreMates.ext _ _ _ _ _ _ _ (_) (_) _ _ _ _ h (areMates_leftDualIso_inv _ _) rfl
  have hi : IsUnitary ((forget C).mapLeftDualIso w).inv := e ▸ CategoryTheory.IsUnitary.inv hp
  exact hi.inv (e := ((forget C).mapLeftDualIso w).symm)

/-- The equivalence of the words with the category is pivotal. -/
theorem isPivotal_forget :
    letI := (withDuals C).leftRigidCategory
    letI := (withDuals C).pivotalCategory
    (forget C).IsPivotal :=
  letI := (withDuals C).leftRigidCategory
  letI := (withDuals C).pivotalCategory
  haveI : IsDaggerPivotal (SignedWord C) := (withDuals C).isDaggerPivotal
  ((forget C).isPivotal_iff_isUnitary fun _ => rfl).2 isUnitary_mapLeftDualIso

end Pivotal

section Tortile

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [LeftRigidCategory C] [PivotalCategory C] [BraidedCategory C] [IsDaggerTortile C]

attribute [local instance] daggerRightDuals daggerPairing

/-- The signed words of a dagger tortile category form a braided monoidal category with duals. -/
theorem isBraidedWithDuals : (withDuals C).IsBraidedWithDuals := by
  refine ⟨fun w w' => ?_, fun w => ?_⟩
  · have h : IsUnitary (β_ w w').hom := by
      refine isUnitary_iff.2 ?_
      change IsUnitary ((forget C).map (β_ w w').hom)
      rw [Functor.map_braiding]
      exact ((isUnitary_μ w w').inv (e := Functor.Monoidal.μIso (forget C) w w')).comp
        ((IsDaggerBraided.isUnitary_braiding _ _).comp (isUnitary_μ w' w))
    exact ⟨h.1, h.2⟩
  · have h : IsUnitary ((withDuals C).balancing w) := by
      refine isUnitary_iff.2 ?_
      have h := Functor.Monoidal.map_curl (forget C) w (dual w) (β_ w w).hom (η_ w (dual w))†
        (Functor.map_braiding _ _ _)
      have e := congrArg (fun p : ExactPairing ((forget C).obj (dual w)) ((forget C).obj w) =>
        p.evaluation') (dagger_mapExactPairing (daggerPairing w))
      have hu : IsUnitary ((forget C).map ((withDuals C).balancing w)) :=
        (h.trans ((congrArg _ e.symm).trans
          (isUnitary_map_wordPairing w.letters).curl_dagger_coevaluation)).symm ▸
            IsDaggerTortile.isUnitary_braidedTwist _
      exact hu
    exact ⟨h.1, h.2⟩

end Tortile

end DouglasReutter.SignedWord
