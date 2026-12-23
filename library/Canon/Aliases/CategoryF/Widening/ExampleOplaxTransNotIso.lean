import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Oplax
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Order.BooleanAlgebra.Defs

universe w₁ v₁ w₂ v₂

namespace Aliases.CategoryF

open CategoryTheory CategoryTheory.Bicategory

/-- There are bicategories `B`, `C`, pseudofunctors `F G : B → C` and an oplax transformation
`η : F ⟹ G` (Mathlib's `Oplax.OplaxTrans F.toOplax G.toOplax`, with 2-morphisms
`σ_f : F f ≫ σ_b ⟶ σ_a ≫ G f`) such that some `σ_f` is not invertible, so the naturality
2-morphisms of an oplax transformation need not be isomorphisms. The witness: on `B = Bool`
and `C = Fin 2` the bicategory of booleans (1-morphisms composed by `&&`, 2-morphisms the
inequalities), `F` keeping each 1-morphism, `G` sending each to `true`, component `true`, and
`f = false : false ⟶ true` in `B`, where `σ_f : false ⟶ true`.
Catalogue: qt-def-oplax-transformation. -/
theorem exists_oplaxTrans_not_isIso :
    ∃ (B C : Type) (_ : Bicategory.{w₁, v₁} B) (_ : Bicategory.{w₂, v₂} C)
      (F G : Pseudofunctor B C)
      (η : Oplax.OplaxTrans F.toOplax G.toOplax) (a b : B) (f : a ⟶ b),
      ¬ IsIso (η.naturality f) := by
  have refl : ∀ {p : Bool}, p ≤ p := by decide
  have trans : ∀ {p q r : Bool}, p ≤ q → q ≤ r → p ≤ r := by decide
  have mono : ∀ {p q r s : Bool}, p ≤ q → r ≤ s → (p && r) ≤ (q && s) := by decide
  have as₁ : ∀ {p q r : Bool}, ((p && q) && r) ≤ (p && (q && r)) := by decide
  have as₂ : ∀ {p q r : Bool}, (p && (q && r)) ≤ ((p && q) && r) := by decide
  have lu₁ : ∀ {p : Bool}, (true && p) ≤ p := by decide
  have lu₂ : ∀ {p : Bool}, p ≤ (true && p) := by decide
  have ru₁ : ∀ {p : Bool}, (p && true) ≤ p := by decide
  have ru₂ : ∀ {p : Bool}, p ≤ (p && true) := by decide
  have top : ∀ {p : Bool}, p ≤ true := by decide
  have nle : ¬ (true && true) ≤ (false && true) := by decide
  let up₁ : ∀ {p q : Bool}, p ≤ q → ULift.{w₁} (PLift (p ≤ q)) := fun h => ⟨⟨h⟩⟩
  let dn₁ : ∀ {p q : Bool}, ULift.{w₁} (PLift (p ≤ q)) → p ≤ q := fun h => h.down.down
  let up₂ : ∀ {p q : Bool}, p ≤ q → ULift.{w₂} (PLift (p ≤ q)) := fun h => ⟨⟨h⟩⟩
  let dn₂ : ∀ {p q : Bool}, ULift.{w₂} (PLift (p ≤ q)) → p ≤ q := fun h => h.down.down
  let cat₁ : Category.{w₁} (ULift.{v₁} Bool) :=
    { Hom := fun x y => ULift.{w₁} (PLift (x.down ≤ y.down))
      id := fun _ => up₁ refl
      comp := fun f g => up₁ (trans (dn₁ f) (dn₁ g))
      id_comp := by intros; rfl
      comp_id := by intros; rfl
      assoc := by intros; rfl }
  let cat₂ : Category.{w₂} (ULift.{v₂} Bool) :=
    { Hom := fun x y => ULift.{w₂} (PLift (x.down ≤ y.down))
      id := fun _ => up₂ refl
      comp := fun f g => up₂ (trans (dn₂ f) (dn₂ g))
      id_comp := by intros; rfl
      comp_id := by intros; rfl
      assoc := by intros; rfl }
  let bc₁ : Bicategory.{w₁, v₁} Bool :=
    { Hom := fun _ _ => ULift.{v₁} Bool
      id := fun _ => ⟨true⟩
      comp := fun f g => ⟨f.down && g.down⟩
      homCategory := fun _ _ => cat₁
      whiskerLeft := fun _ _ _ η => up₁ (mono refl (dn₁ η))
      whiskerRight := fun η _ => up₁ (mono (dn₁ η) refl)
      associator := fun _ _ _ =>
        { hom := up₁ as₁, inv := up₁ as₂, hom_inv_id := rfl, inv_hom_id := rfl }
      leftUnitor := fun _ =>
        { hom := up₁ lu₁, inv := up₁ lu₂, hom_inv_id := rfl, inv_hom_id := rfl }
      rightUnitor := fun _ =>
        { hom := up₁ ru₁, inv := up₁ ru₂, hom_inv_id := rfl, inv_hom_id := rfl }
      whiskerLeft_id := by intros; rfl
      whiskerLeft_comp := by intros; rfl
      id_whiskerLeft := by intros; rfl
      comp_whiskerLeft := by intros; rfl
      id_whiskerRight := by intros; rfl
      comp_whiskerRight := by intros; rfl
      whiskerRight_id := by intros; rfl
      whiskerRight_comp := by intros; rfl
      whisker_assoc := by intros; rfl
      whisker_exchange := by intros; rfl
      pentagon := by intros; rfl
      triangle := by intros; rfl }
  let bc₂ : Bicategory.{w₂, v₂} (Fin 2) :=
    { Hom := fun _ _ => ULift.{v₂} Bool
      id := fun _ => ⟨true⟩
      comp := fun f g => ⟨f.down && g.down⟩
      homCategory := fun _ _ => cat₂
      whiskerLeft := fun _ _ _ η => up₂ (mono refl (dn₂ η))
      whiskerRight := fun η _ => up₂ (mono (dn₂ η) refl)
      associator := fun _ _ _ =>
        { hom := up₂ as₁, inv := up₂ as₂, hom_inv_id := rfl, inv_hom_id := rfl }
      leftUnitor := fun _ =>
        { hom := up₂ lu₁, inv := up₂ lu₂, hom_inv_id := rfl, inv_hom_id := rfl }
      rightUnitor := fun _ =>
        { hom := up₂ ru₁, inv := up₂ ru₂, hom_inv_id := rfl, inv_hom_id := rfl }
      whiskerLeft_id := by intros; rfl
      whiskerLeft_comp := by intros; rfl
      id_whiskerLeft := by intros; rfl
      comp_whiskerLeft := by intros; rfl
      id_whiskerRight := by intros; rfl
      comp_whiskerRight := by intros; rfl
      whiskerRight_id := by intros; rfl
      whiskerRight_comp := by intros; rfl
      whisker_assoc := by intros; rfl
      whisker_exchange := by intros; rfl
      pentagon := by intros; rfl
      triangle := by intros; rfl }
  let F : Pseudofunctor Bool (Fin 2) :=
    { obj := fun _ => 0
      map := fun f => (⟨f.down⟩ : ULift.{v₂} Bool)
      map₂ := fun η => up₂ (dn₁ η)
      mapId := fun _ => Iso.refl _
      mapComp := fun _ _ => Iso.refl _
      map₂_id := by intros; rfl
      map₂_comp := by intros; rfl
      map₂_whisker_left := by intros; rfl
      map₂_whisker_right := by intros; rfl
      map₂_associator := by intros; rfl
      map₂_left_unitor := by intros; rfl
      map₂_right_unitor := by intros; rfl }
  let G : Pseudofunctor Bool (Fin 2) :=
    { obj := fun _ => 0
      map := fun _ => (⟨true⟩ : ULift.{v₂} Bool)
      map₂ := fun _ => up₂ refl
      mapId := fun _ => Iso.refl _
      mapComp := fun _ _ => Iso.refl _
      map₂_id := by intros; rfl
      map₂_comp := by intros; rfl
      map₂_whisker_left := by intros; rfl
      map₂_whisker_right := by intros; rfl
      map₂_associator := by intros; rfl
      map₂_left_unitor := by intros; rfl
      map₂_right_unitor := by intros; rfl }
  let η : Oplax.OplaxTrans F.toOplax G.toOplax :=
    { app := fun _ => (⟨true⟩ : ULift.{v₂} Bool)
      naturality := fun _ => up₂ top
      naturality_naturality := by intros; rfl
      naturality_id := by intros; rfl
      naturality_comp := by intros; rfl }
  refine ⟨Bool, Fin 2, bc₁, bc₂, F, G, η, false, true, (⟨false⟩ : ULift.{v₁} Bool),
    fun h => ?_⟩
  exact nle (dn₂ (inv (η.naturality (a := false) (b := true) (⟨false⟩ : ULift.{v₁} Bool))))

/-- The same statement with the universe levels of the two bicategories left implicit: some
oplax transformation between pseudofunctors, taken through `toOplax`, has a non-invertible
naturality 2-morphism `σ_f`.
Catalogue: qt-def-oplax-transformation. -/
example : ∃ (B C : Type) (_ : Bicategory B) (_ : Bicategory C) (F G : Pseudofunctor B C)
    (η : Oplax.OplaxTrans F.toOplax G.toOplax) (a b : B) (f : a ⟶ b),
    ¬ IsIso (η.naturality f) :=
  exists_oplaxTrans_not_isIso

end Aliases.CategoryF
