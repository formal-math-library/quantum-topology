import Canon.Lemmas.DefectTQFT.Gray.Builder.Laws
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The 2-categories of morphisms of coherent Gray operations

For operations satisfying `DefectTQFT.GrayOperations.IsCoherent` the 1-, 2- and 3-morphisms
between two objects form a strict 2-category with linear 2-cells. The instances apply to the
1-morphisms `O.Hom₁ a b` of any operations and read the equations from a `Fact`.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory

namespace DefectTQFT.GrayOperations.IsCoherent

variable {k : Type uk} [Field k] {O : GrayOperations.{w, v, u, u₀} k False}

variable {a b : O.Obj}

instance cellCategoryStruct : CategoryStruct.{v} (O.Hom₁ a b) where
  Hom f g := O.Hom₂ f g
  id f := O.id₂ f
  comp X Y := O.comp₂ X Y

variable [hO : Fact O.IsCoherent]

instance cellCategory {f g : O.Hom₁ a b} : Category.{w} (f ⟶ g) where
  Hom X Y := O.Hom₃ X Y
  id X := O.id₃ X
  comp φ ψ := O.comp₃ φ ψ
  id_comp := hO.out.id_comp₃
  comp_id := hO.out.comp₃_id
  assoc := hO.out.comp₃_assoc

variable {f g h i : O.Hom₁ a b}

theorem hcomp₃_eqToHom_left {X X' : f ⟶ g} (e : X = X') (W : g ⟶ h) :
    O.hcomp₃ (eqToHom e : X ⟶ X') (𝟙 W : W ⟶ W) =
      (eqToHom (by rw [e]) : X ≫ W ⟶ X' ≫ W) := by
  subst e
  exact hO.out.hcomp₃_id_id X W

theorem hcomp₃_eqToHom_right (X : f ⟶ g) {W W' : g ⟶ h} (e : W = W') :
    O.hcomp₃ (𝟙 X : X ⟶ X) (eqToHom e : W ⟶ W') =
      (eqToHom (by rw [e]) : X ≫ W ⟶ X ≫ W') := by
  subst e
  exact hO.out.hcomp₃_id_id X W

/-- Equal 3-morphisms over equal boundaries differ by identifications. -/
theorem eq_conj_of_heq {X Y X' Y' : f ⟶ g} {φ : X ⟶ Y} {ψ : X' ⟶ Y'} (e : X = X') (e' : Y = Y')
    (h : HEq φ ψ) : φ = eqToHom e ≫ ψ ≫ eqToHom e'.symm := by
  subst e e'
  simpa using eq_of_heq h

instance cellBicategory : Bicategory.{w, v} (O.Hom₁ a b) where
  whiskerLeft X _ _ ψ := O.hcomp₃ (O.id₃ X) ψ
  whiskerRight φ W := O.hcomp₃ φ (O.id₃ W)
  associator X Y W := eqToIso (hO.out.comp₂_assoc X Y W)
  leftUnitor X := eqToIso (hO.out.id_comp₂ X)
  rightUnitor X := eqToIso (hO.out.comp₂_id X)
  whiskerLeft_id X Y := hO.out.hcomp₃_id_id X Y
  whiskerLeft_comp := fun {_ _ _} X {_ _ _} ψ ψ' => by
    refine Eq.trans ?_ (hO.out.interchange (O.id₃ X) (O.id₃ X) ψ ψ')
    rw [hO.out.id_comp₃]
    rfl
  id_whiskerLeft φ := eq_conj_of_heq (hO.out.id_comp₂ _) (hO.out.id_comp₂ _) (hO.out.id_hcomp₃ φ)
  comp_whiskerLeft := fun {_ _ _ _} X Y {_ _} φ => by
    refine eq_conj_of_heq (hO.out.comp₂_assoc ..) (hO.out.comp₂_assoc ..) ?_
    show HEq (O.hcomp₃ (O.id₃ (O.comp₂ X Y)) φ) _
    rw [← hO.out.hcomp₃_id_id]
    exact hO.out.hcomp₃_assoc _ _ φ
  id_whiskerRight X W := hO.out.hcomp₃_id_id X W
  comp_whiskerRight φ φ' W := by
    refine Eq.trans ?_ (hO.out.interchange φ φ' (O.id₃ W) (O.id₃ W))
    rw [hO.out.id_comp₃]
    rfl
  whiskerRight_id φ := eq_conj_of_heq (hO.out.comp₂_id _) (hO.out.comp₂_id _) (hO.out.hcomp₃_id φ)
  whiskerRight_comp φ Y W := by
    refine eq_conj_of_heq (hO.out.comp₂_assoc ..).symm (hO.out.comp₂_assoc ..).symm ?_
    show HEq (O.hcomp₃ φ (O.id₃ (O.comp₂ Y W))) _
    rw [← hO.out.hcomp₃_id_id]
    exact (hO.out.hcomp₃_assoc φ _ _).symm
  whisker_assoc := fun {_ _ _ _} X {_ _} φ W =>
    eq_conj_of_heq (hO.out.comp₂_assoc ..) (hO.out.comp₂_assoc ..) (hO.out.hcomp₃_assoc _ φ _)
  whisker_exchange := fun {_ _ _ X X' Y Y'} φ ψ => by
    refine (hO.out.interchange (O.id₃ X) φ ψ (O.id₃ Y')).symm.trans
      (Eq.trans ?_ (hO.out.interchange φ (O.id₃ X') (O.id₃ Y) ψ))
    rw [hO.out.id_comp₃, hO.out.comp₃_id, hO.out.id_comp₃, hO.out.comp₃_id]
  pentagon X Y Z W := by
    dsimp only [eqToIso.hom]
    erw [hcomp₃_eqToHom_left, hcomp₃_eqToHom_right]
    simp
  triangle X Y := by
    dsimp only [eqToIso.hom]
    erw [hcomp₃_eqToHom_left, hcomp₃_eqToHom_right]
    simp

instance cellStrict : Bicategory.Strict (O.Hom₁ a b) where
  id_comp := fun {p q} X => hO.out.id_comp₂ (f := p) (g := q) X
  comp_id := fun {p q} X => hO.out.comp₂_id (f := p) (g := q) X
  assoc := fun {p q r t} X Y W =>
    hO.out.comp₂_assoc (f := p) (g := q) (h := r) (i := t) X Y W
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

instance cellAddCommGroup (X Y : f ⟶ g) : AddCommGroup (X ⟶ Y) := O.addCommGroup X Y

instance cellModule (X Y : f ⟶ g) : Module k (X ⟶ Y) := O.module X Y

instance cellPreadditive : Preadditive (f ⟶ g) where
  homGroup X Y := cellAddCommGroup X Y
  add_comp _ _ _ φ φ' ψ := LinearMap.map_add₂ O.comp₃ φ φ' ψ
  comp_add _ _ _ φ ψ ψ' := map_add (O.comp₃ φ) ψ ψ'

instance cellLinear : Linear k (f ⟶ g) where
  homModule X Y := cellModule X Y
  smul_comp _ _ _ r φ ψ := LinearMap.map_smul₂ O.comp₃ r φ ψ
  comp_smul _ _ _ φ r ψ := map_smul (O.comp₃ φ) r ψ

/-- The left whiskering is the horizontal composite with an identity. -/
theorem whiskerLeft_eq (X : f ⟶ g) {Y Y' : g ⟶ h} (ψ : Y ⟶ Y') :
    X ◁ ψ = O.hcomp₃ (O.id₃ X) ψ := rfl

/-- The right whiskering is the horizontal composite with an identity. -/
theorem whiskerRight_eq {X X' : f ⟶ g} (φ : X ⟶ X') (Y : g ⟶ h) :
    φ ▷ Y = O.hcomp₃ φ (O.id₃ Y) := rfl

end DefectTQFT.GrayOperations.IsCoherent
