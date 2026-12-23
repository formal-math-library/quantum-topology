import Canon.CategoryTheory.Bicategory.Semistrict.Spherical
import Canon.Lemmas.DouglasReutter.Strictification.Deloop
import Canon.Lemmas.DouglasReutter.Strictification.Transport

/-!
# The pivotal structure of the 2-category of signed words

For a ribbon structure the 2-category of signed words has a pivotal structure in which the dual
of the object is the object, the folds are empty words and the cusps are identities.  The
right-over twist of a word is the twist of the word.

## Main definitions and results

* `DouglasReutter.Deloop.pivotal hθ`: the pivotal structure.
* `DouglasReutter.Deloop.isTransport_of_isRightOverTwist`: its right-over twists are the twists.
* `DouglasReutter.Deloop.isSpherical_pivotal`: it is spherical.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace DouglasReutter

namespace Deloop

open Bicategory SemistrictMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

variable (C) in
/-- The fold 1-morphisms: empty words. -/
def fold (A X : Deloop C) : A ⟶ X :=
  (𝟙_ (SignedWord C) : SignedWord C)

omit [BraidedCategory C] in
/-- The folds have no letters. -/
@[simp]
theorem letters_fold (A X : Deloop C) : letters (fold C A X) = [] :=
  rfl

/-- The cusp `C`: an identity. -/
noncomputable def cuspC (A : Deloop C) :
    snake (semistrict C) (fun A => A) (fun _ => fold C _ _) (fun _ => fold C _ _) A ≅ 𝟙 A :=
  eqToIso (hom_eq_of_letters_eq rfl)

/-- The cusp `D`: an identity. -/
noncomputable def cuspD (A : Deloop C) :
    𝟙 A ≅ dualSnake (semistrict C) (fun A => A) (fun _ => fold C _ _) (fun _ => fold C _ _) A :=
  eqToIso (hom_eq_of_letters_eq rfl)

/-- The interchange of a word and an empty word is an identification. -/
theorem isIdentification_interchange_hom {A A' X X' : Deloop C} (f : A ⟶ A') (g : X ⟶ X')
    (hg : letters g = []) : IsIdentification ((semistrict C).interchange f g).hom := by
  obtain rfl : g = fold C X X' := hom_eq_of_letters_eq hg
  change IsIdentification (@BraidedCategory.braiding (SignedWord C) _ _ _ (𝟙_ _) f).hom
  rw [braiding_tensorUnit_left]
  exact .comp (.eqToHom (SignedWord.ext (List.nil_append _)))
    (.eqToHom (SignedWord.ext (List.append_nil _).symm))

/-- The inverse of the interchange of a word and an empty word is an identification. -/
theorem isIdentification_interchange_inv {A A' X X' : Deloop C} (f : A ⟶ A') (g : X ⟶ X')
    (hg : letters g = []) : IsIdentification ((semistrict C).interchange f g).inv := by
  obtain ⟨h, hh⟩ := isIdentification_interchange_hom f g hg
  refine ⟨h.symm, ?_⟩
  rw [← cancel_epi ((semistrict C).interchange f g).hom, Iso.hom_inv_id, hh, eqToHom_trans,
    eqToHom_refl]

/-- The cusp `C` is an identification. -/
theorem isIdentification_cuspC_hom (A : Deloop C) : IsIdentification (cuspC (C := C) A).hom :=
  ⟨hom_eq_of_letters_eq rfl, rfl⟩

/-- The cusp `D` is an identification. -/
theorem isIdentification_cuspD_hom (A : Deloop C) : IsIdentification (cuspD (C := C) A).hom :=
  ⟨hom_eq_of_letters_eq rfl, rfl⟩

variable {θ : 𝟭 C ≅ 𝟭 C}

/-- The mate of an identification is an identification. -/
theorem isIdentification_conjugateEquiv {a b : Deloop C} {f g : a ⟶ b} {φ : f ⟶ g}
    (hφ : IsIdentification φ) :
    IsIdentification (conjugateEquiv (adjunction θ g) (adjunction θ f) φ) := by
  obtain ⟨rfl, rfl⟩ := hφ
  rw [eqToHom_refl, Bicategory.conjugateEquiv_id]
  exact .id _

/-- The counit of the adjunction of a word is the evaluation of an equal word. -/
theorem isTransport_adjunction_counit {a b : Deloop C} {f : a ⟶ b} {w : SignedWord C}
    (h : (f : SignedWord C) = w) :
    IsTransport (D := SignedWord C) (adjunction θ f).counit
      (@ExactPairing.evaluation (SignedWord C) _ _ w (SignedWord.dual w)
        (SignedWord.pairing θ w)) := by
  subst h
  exact .refl _

/-- The unit of the adjunction of a dual word is the turned coevaluation of the word. -/
theorem isTransport_adjunction_unit_dual (hθ : IsTwist θ) {a b : Deloop C} (w : SignedWord C) :
    IsTransport (D := SignedWord C)
      (adjunction θ (hom (SignedWord.dual w) : a ⟶ b)).unit
      (@ExactPairing.coevaluation (SignedWord C) _ _ (SignedWord.dual w) w
        (@Pivotal.twistedSwap (SignedWord C) _ _ _ w (SignedWord.dual w)
          (SignedWord.pairing θ w) ((SignedWord.twist θ).app w))) := by
  change IsTransport (D := SignedWord C) (@ExactPairing.coevaluation (SignedWord C) _ _
    (SignedWord.dual w) _ (SignedWord.pairing θ (SignedWord.dual w))) _
  rw [SignedWord.pairing_dual hθ, Pivotal.castPairing_coevaluation,
    SignedWord.eqToHom_tensorHom_eqToHom]
  exact IsTransport.comp_ident (.eqToHom _) (.refl _)

/-- Braidings of equal words are transports of each other. -/
theorem isTransport_braiding {u u' v v' : SignedWord C} (hu : u = u') (hv : v = v') :
    IsTransport (β_ u v).hom (β_ u' v').hom := by
  subst hu hv
  exact .refl _

variable (hθ : IsRibbon θ)

/-- The right mate of a word has the letters of the word. -/
theorem letters_rightMate {A X : Deloop C} (f : A ⟶ X) :
    letters (SemistrictMonoidal.rightMate (semistrict C) (fun A => A) (fun _ => fold C _ _)
      (fun _ => fold C _ _) f) = letters f := by
  change [] ++ (letters f ++ []) = letters f
  simp

/-- The left mate of a word has the letters of the word. -/
theorem letters_leftMate {A X : Deloop C} (f : A ⟶ X) :
    letters (SemistrictMonoidal.leftMate (semistrict C) (fun A => A) (fun _ => fold C _ _)
      (fun _ => fold C _ _) (fun _ => rfl) f) = letters f := by
  change [] ++ (letters f ++ []) = letters f
  simp

include hθ in
/-- The right-over twist of a word is a transport of the twist of the word. -/
theorem isTransport_of_isRightOverTwist {A X : Deloop C} (f : A ⟶ X)
    {τ : SemistrictMonoidal.leftMate (semistrict C) (fun A => A) (fun _ => fold C _ _)
        (fun _ => fold C _ _) (fun _ => rfl) f ⟶
      SemistrictMonoidal.rightMate (semistrict C) (fun A => A) (fun _ => fold C _ _)
        (fun _ => fold C _ _) f}
    (h : IsRightOverTwist (semistrict C) (fun A => A) (fun _ => fold C _ _) (fun _ => fold C _ _)
      (fun _ => rfl) (planar hθ.1) cuspC cuspD f τ) :
    IsTransport (D := SignedWord C) τ ((SignedWord.twist θ).hom.app (f : SignedWord C)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, rfl⟩ := h
  obtain ⟨w, hw⟩ : ∃ w : SignedWord C, w = f := ⟨f, rfl⟩
  let _ := SignedWord.pairing θ w
  let η' := @ExactPairing.coevaluation (SignedWord C) _ _ (SignedWord.dual w) w
    (Pivotal.twistedSwap w (SignedWord.dual w) ((SignedWord.twist θ).app w))
  refine IsTransport.trans (g := ((MonoidalCategoryStruct.whiskerRight η' w ≫
        (MonoidalCategoryStruct.associator (SignedWord.dual w) w w).hom) ≫
      (MonoidalCategoryStruct.whiskerLeft (SignedWord.dual w) (β_ w w).hom) ≫
        ((MonoidalCategoryStruct.associator (SignedWord.dual w) w w).inv ≫
          MonoidalCategoryStruct.whiskerRight (ε_ w (SignedWord.dual w)) w))) ?_ ?_
  swap
  · let _ := SignedWord.rightRigid θ
    subst hw
    rw [← Pivotal.twistedSwap_loop (SignedWord.isRibbon_twist hθ) w (SignedWord.dual w)]
    refine IsTransport.symm ?_
    refine IsTransport.ident_comp (.eqToHom (SignedWord.ext (List.nil_append _).symm)) ?_
    simp only [Category.assoc]
    exact .comp (.refl _) (.comp (.refl _) (.comp (.refl _) (.comp (.refl _)
      (.comp_ident (.eqToHom (SignedWord.ext (List.nil_append _))) (.refl _)))))
  refine IsTransport.ident_comp (.eqToHom _) ?_
  refine IsTransport.ident_comp (.whiskerRight (isIdentification_cuspD_hom _) _) ?_
  refine IsTransport.ident_comp (.eqToHom _) ?_
  refine IsTransport.comp ?_ ?_
  · refine IsTransport.symm (IsTransport.comp_ident
      (.eqToHom (SignedWord.ext (List.append_assoc _ _ _))) (IsTransport.symm ?_))
    refine SignedWord.isTransport_whiskerRight ?_
      ((hom_eq_of_letters_eq (letters_leftMate f)).trans hw.symm)
    refine SignedWord.isTransport_empty_whiskerLeft ?_ rfl
    refine SignedWord.isTransport_empty_whiskerLeft ?_ rfl
    refine SignedWord.isTransport_empty_whiskerLeft ?_ rfl
    refine SignedWord.isTransport_whiskerRight_empty ?_ rfl
    subst hw
    exact isTransport_adjunction_unit_dual (a := X) (b := A) hθ.1 w
  refine IsTransport.ident_comp (.eqToHom _) ?_
  refine IsTransport.ident_comp ?_ ?_
  · repeat' first
      | exact IsIdentification.eqToHom _
      | exact isIdentification_cuspC_hom _
      | exact isIdentification_cuspD_hom _
      | apply IsIdentification.comp
      | apply IsIdentification.whiskerLeft
      | apply IsIdentification.whiskerRight
  refine IsTransport.ident_comp (.eqToHom _) ?_
  refine IsTransport.ident_comp ?_ ?_
  · repeat' first
      | exact IsIdentification.eqToHom _
      | exact isIdentification_cuspC_hom _
      | exact isIdentification_cuspD_hom _
      | apply IsIdentification.comp
      | apply IsIdentification.whiskerLeft
      | apply IsIdentification.whiskerRight
      | exact isIdentification_interchange_hom _ _ rfl
      | exact isIdentification_interchange_inv _ _ rfl
  refine IsTransport.ident_comp (.eqToHom _) ?_
  refine IsTransport.comp ?_ ?_
  · subst hw
    refine SignedWord.isTransport_whiskerLeft ?_ (SignedWord.ext (List.append_nil _))
    refine SignedWord.isTransport_whiskerRight_empty ?_ rfl
    exact isTransport_braiding (SignedWord.ext (List.append_nil _))
      (hom_eq_of_letters_eq (letters_leftMate w))
  refine IsTransport.ident_comp (.eqToHom _) ?_
  refine IsTransport.comp_ident (.eqToHom _) ?_
  refine IsTransport.symm (IsTransport.ident_comp
    (.eqToHom (SignedWord.ext (List.append_assoc _ _ _).symm)) (IsTransport.symm ?_))
  subst hw
  refine SignedWord.isTransport_empty_whiskerLeft ?_ rfl
  refine SignedWord.isTransport_whiskerRight ?_ (SignedWord.ext (List.append_nil _))
  exact isTransport_adjunction_counit (hom_eq_of_letters_eq (letters_leftMate w))

/-- The snake of the folds has no letters. -/
theorem letters_snake (A : Deloop C) :
    letters (snake (semistrict C) (fun A => A) (fun _ => fold C _ _) (fun _ => fold C _ _) A) =
      [] :=
  rfl

/-- The dual snake of the folds has no letters. -/
theorem letters_dualSnake (A : Deloop C) :
    letters (dualSnake (semistrict C) (fun A => A) (fun _ => fold C _ _) (fun _ => fold C _ _)
      A) = [] :=
  rfl

/-- Tensoring with an object on the left does not change the letters of a word. -/
theorem letters_tensorLeft_obj (A : Deloop C) {X Y : Deloop C} (f : X ⟶ Y) :
    letters (((semistrict C).tensorLeft A).obj f) = letters f :=
  rfl

/-- Tensoring with an object on the right does not change the letters of a word. -/
theorem letters_tensorRight_obj (A : Deloop C) {X Y : Deloop C} (f : X ⟶ Y) :
    letters (((semistrict C).tensorRight A).obj f) = letters f :=
  rfl

/-- The letters of the chosen adjoint of a word are those of its dual word. -/
theorem letters_planar_dual (hθ : IsTwist θ) {A X : Deloop C} (f : A ⟶ X) :
    letters ((planar hθ).dual f) = SignedWord.dualList (letters f) :=
  rfl

/-- Every word has a right-over twist. -/
theorem exists_isRightOverTwist {A X : Deloop C} (f : A ⟶ X) :
    ∃ τ, IsRightOverTwist (semistrict C) (fun A => A) (fun _ => fold C _ _) (fun _ => fold C _ _)
      (fun _ => rfl) (planar hθ.1) cuspC cuspD f τ := by
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals
    apply hom_eq_of_letters_eq
    simp only [letters_comp, letters_id, letters_eqToHom, letters_tensorLeft_obj,
      letters_tensorRight_obj, letters_planar_dual, letters_snake, letters_dualSnake,
      letters_rightMate, letters_leftMate, letters_fold, SignedWord.dualList_dualList,
      List.append_nil, List.nil_append, List.append_assoc]

omit [BraidedCategory C] in
/-- Twists of equal words are transports of each other. -/
theorem isTransport_twist {u u' : SignedWord C} (h : u = u') :
    IsTransport ((SignedWord.twist θ).hom.app u) ((SignedWord.twist θ).hom.app u') := by
  subst h
  exact .refl _

include hθ in
/-- The mate of the twist of a dual word is the twist of the word. -/
theorem isTransport_conjugateEquiv_twist {a b : Deloop C} {p q : a ⟶ b} {φ : p ⟶ q}
    {w : SignedWord C}
    (h : IsTransport (D := SignedWord C) φ ((SignedWord.twist θ).hom.app (SignedWord.dual w))) :
    IsTransport (D := SignedWord C) (conjugateEquiv (adjunction θ q) (adjunction θ p) φ)
      ((SignedWord.twist θ).hom.app w) := by
  obtain ⟨hp, hq, rfl⟩ := h
  obtain rfl : p = hom (SignedWord.dual w) := hp
  obtain rfl : q = hom (SignedWord.dual w) := hq.symm
  have e : ((eqToHom rfl : SignedWord.dual w ⟶ SignedWord.dual w) ≫
      (SignedWord.twist θ).hom.app (SignedWord.dual w) ≫ eqToHom rfl) =
      (SignedWord.twist θ).hom.app (SignedWord.dual w) :=
    (Category.id_comp _).trans (Category.comp_id _)
  refine (congrArg (fun φ : (hom (SignedWord.dual w) : a ⟶ b) ⟶ hom (SignedWord.dual w) =>
    IsTransport (D := SignedWord C) (conjugateEquiv (adjunction θ _) (adjunction θ _) φ) _)
    e).mpr ?_
  let _ := SignedWord.rightRigid θ
  let _ := SignedWord.pairing θ (SignedWord.dual w)
  refine (congrArg (IsTransport (D := SignedWord C) · _) ?_).mpr
    (isTransport_twist (SignedWord.dual_dual w))
  exact (conjugateEquiv_adjunction _).trans
    (@IsRibbon.rightMate_app (SignedWord C) _ _ _ _ _ (SignedWord.isRibbon_twist hθ)
      (SignedWord.dual w) (SignedWord.dual (SignedWord.dual w))
      (SignedWord.pairing θ (SignedWord.dual w)))

variable {hθ} in
/-- The right-over twist of a word is the mate of that of its dual word. -/
theorem isRightOverTwist_eq_mate {A X : Deloop C} (f : A ⟶ X) {τ τ'}
    (h : IsRightOverTwist (semistrict C) (fun A => A) (fun _ => fold C _ _) (fun _ => fold C _ _)
      (fun _ => rfl) (planar hθ.1) cuspC cuspD f τ)
    (h' : IsRightOverTwist (semistrict C) (fun A => A) (fun _ => fold C _ _) (fun _ => fold C _ _)
      (fun _ => rfl) (planar hθ.1) cuspC cuspD ((planar hθ.1).dual f) τ') (h₁ : _ = _)
    (h₂ : _ = _) :
    τ = eqToHom h₁ ≫ conjugateEquiv
      ((planar hθ.1).adj (SemistrictMonoidal.rightMate (semistrict C) (fun A => A)
        (fun _ => fold C _ _) (fun _ => fold C _ _) ((planar hθ.1).dual f)))
      ((planar hθ.1).adj (SemistrictMonoidal.leftMate (semistrict C) (fun A => A)
        (fun _ => fold C _ _) (fun _ => fold C _ _) (fun _ => rfl) ((planar hθ.1).dual f))) τ' ≫
      eqToHom h₂ := by
  refine IsTransport.eq (D := SignedWord C) (isTransport_of_isRightOverTwist hθ f h) ?_
  exact IsTransport.ident_comp (.eqToHom h₁) (IsTransport.comp_ident (.eqToHom h₂)
    (isTransport_conjugateEquiv_twist hθ (isTransport_of_isRightOverTwist hθ _ h')))

/-- The pivotal structure of the 2-category of signed words of a ribbon category. -/
noncomputable def pivotal : Pivotal (planar hθ.1) where
  dualObj A := A
  coev _ := fold C _ _
  ev _ := fold C _ _
  cuspC := cuspC
  cuspD := cuspD
  swallowtail_ev A := by
    refine ⟨hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl,
      hom_eq_of_letters_eq rfl, ?_⟩
    refine IsIdentification.eq ?_ (.id _)
    repeat' first
      | exact IsIdentification.eqToHom _
      | exact isIdentification_cuspC_hom _
      | exact isIdentification_cuspD_hom _
      | apply IsIdentification.comp
      | apply IsIdentification.whiskerLeft
      | apply IsIdentification.whiskerRight
      | exact isIdentification_interchange_hom _ _ rfl
  swallowtail_coev A := by
    refine ⟨hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl,
      hom_eq_of_letters_eq rfl, ?_⟩
    refine IsIdentification.eq ?_ (.id _)
    repeat' first
      | exact IsIdentification.eqToHom _
      | exact isIdentification_cuspC_hom _
      | exact isIdentification_cuspD_hom _
      | apply IsIdentification.comp
      | apply IsIdentification.whiskerLeft
      | apply IsIdentification.whiskerRight
      | exact isIdentification_interchange_hom _ _ rfl
  dualObj_unit := rfl
  dualObj_tensorObj _ _ := rfl
  coev_unit := hom_eq_of_letters_eq rfl
  ev_unit := hom_eq_of_letters_eq rfl
  coev_tensorObj _ _ := hom_eq_of_letters_eq rfl
  ev_tensorObj _ _ := hom_eq_of_letters_eq rfl
  cuspC_unit := ⟨hom_eq_of_letters_eq rfl, rfl⟩
  cuspD_unit := ⟨hom_eq_of_letters_eq rfl, rfl⟩
  cuspC_tensorObj A X := by
    refine ⟨hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, ?_⟩
    refine IsIdentification.eq ?_ ?_ <;>
      repeat' first
        | exact IsIdentification.eqToHom _
        | exact isIdentification_cuspC_hom _
        | exact isIdentification_cuspD_hom _
        | apply IsIdentification.comp
        | apply IsIdentification.whiskerLeft
        | apply IsIdentification.whiskerRight
        | exact isIdentification_interchange_hom _ _ rfl
  cuspD_tensorObj A X := by
    refine ⟨hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, ?_⟩
    refine IsIdentification.eq ?_ ?_ <;>
      repeat' first
        | exact IsIdentification.eqToHom _
        | exact isIdentification_cuspC_hom _
        | exact isIdentification_cuspD_hom _
        | apply IsIdentification.comp
        | apply IsIdentification.whiskerLeft
        | apply IsIdentification.whiskerRight
        | exact isIdentification_interchange_hom _ _ rfl
  dualObj_dualObj _ := rfl
  dual_ev _ := hom_eq_of_letters_eq rfl
  mate_cuspD A := by
    refine ⟨hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, ?_⟩
    refine IsIdentification.eq (isIdentification_conjugateEquiv (isIdentification_cuspD_hom A)) ?_
    repeat' first
      | exact IsIdentification.eqToHom _
      | exact isIdentification_cuspC_hom _
      | exact isIdentification_cuspD_hom _
      | apply IsIdentification.comp
  twist_eq {A X} f := by
    obtain ⟨τ, hτ⟩ := exists_isRightOverTwist hθ f
    obtain ⟨τ', hτ'⟩ := exists_isRightOverTwist hθ ((planar hθ.1).dual f)
    refine ⟨τ, τ', hom_eq_of_letters_eq ?_, hom_eq_of_letters_eq ?_, hτ, hτ',
      isRightOverTwist_eq_mate (hθ := hθ) f hτ hτ' _ _⟩
    · rw [letters_leftMate, letters_planar_dual, letters_rightMate, letters_planar_dual,
        SignedWord.dualList_dualList]
    · rw [letters_rightMate, letters_planar_dual, letters_leftMate, letters_planar_dual,
        SignedWord.dualList_dualList]

include hθ in
/-- The right planar trace depends only on the endomorphism up to identifications. -/
theorem rightTrace_congr {a b : Deloop C} {f g : a ⟶ b} {α : f ⟶ f} {β : g ⟶ g} (h : f = g)
    (hαβ : IsTransport α β) : (planar hθ.1).rightTrace α = (planar hθ.1).rightTrace β := by
  subst h
  rw [IsTransport.eq hαβ (.refl β)]

/-- The pivotal structure of the 2-category of signed words is spherical. -/
theorem isSpherical_pivotal : (pivotal hθ).IsSpherical := by
  intro A α
  refine rightTrace_congr hθ (hom_eq_of_letters_eq rfl) ?_
  have hα : IsTransport (D := SignedWord C) α α := .refl _
  exact (SignedWord.isTransport_whiskerRight_empty hα rfl).trans
    (SignedWord.isTransport_whiskerRight_empty hα rfl).symm

end Deloop

end DouglasReutter
