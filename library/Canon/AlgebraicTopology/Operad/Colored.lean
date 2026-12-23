import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.Data.Finite.Sigma
import Mathlib.Logic.Equiv.Prod

universe u v

open CategoryTheory

structure ColoredOperad.Structure (C : Type u)
    (Mul : ∀ (I : Type) [Finite I], (I → C) → C → Type v) where
  relabel {I I' : Type} [Finite I] [Finite I'] {X : I' → C} {Y : C} (e : I ≃ I') :
    Mul I' X Y → Mul I (X ∘ e) Y
  id (X : C) : Mul PUnit (fun _ ↦ X) X
  comp {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)] {X : ∀ j, I j → C} {Y : J → C}
    {Z : C} : (∀ j, Mul (I j) (X j) (Y j)) → Mul J Y Z → Mul (Σ j, I j) (fun p ↦ X p.1 p.2) Z
  relabel_refl {I : Type} [Finite I] {X : I → C} {Y : C} (φ : Mul I X Y) :
    relabel (Equiv.refl I) φ = φ
  relabel_trans {I I' I'' : Type} [Finite I] [Finite I'] [Finite I''] {X : I'' → C} {Y : C}
    (e : I ≃ I') (f : I' ≃ I'') (φ : Mul I'' X Y) : relabel e (relabel f φ) = relabel (e.trans f) φ
  id_comp {J : Type} [Finite J] {Y : J → C} {Z : C} (ω : Mul J Y Z) :
    comp (fun j ↦ id (Y j)) ω = relabel (Equiv.sigmaPUnit J) ω
  comp_id {I : Type} [Finite I] {X : I → C} {Z : C} (φ : Mul I X Z) :
    comp (fun _ : PUnit ↦ φ) (id Z) =
      relabel (⟨Sigma.snd, fun i ↦ ⟨⟨⟩, i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ : (Σ _ : PUnit, I) ≃ I) φ
  comp_assoc {K : Type} [Finite K] {J : K → Type} [∀ k, Finite (J k)] {I : ∀ k, J k → Type}
    [∀ k j, Finite (I k j)] {W : ∀ k j, I k j → C} {X : ∀ k, J k → C} {Y : K → C} {Z : C}
    (φ : ∀ k j, Mul (I k j) (W k j) (X k j)) (χ : ∀ k, Mul (J k) (X k) (Y k)) (ω : Mul K Y Z) :
    comp (fun k ↦ comp (φ k) (χ k)) ω =
      relabel (Equiv.sigmaAssoc I).symm (comp (fun q ↦ φ q.1 q.2) (comp χ ω))
  comp_relabel_outer {J J' : Type} [Finite J] [Finite J'] {I : J → Type} [∀ j, Finite (I j)]
    {X : ∀ j, I j → C} {Y : J → C} {Z : C} (e : J' ≃ J) (φ : ∀ j, Mul (I j) (X j) (Y j))
    (ω : Mul J Y Z) :
    comp (fun j' ↦ φ (e j')) (relabel e ω) = relabel (Equiv.sigmaCongrLeft e) (comp φ ω)
  comp_relabel_inner {J : Type} [Finite J] {I I' : J → Type} [∀ j, Finite (I j)]
    [∀ j, Finite (I' j)] {X : ∀ j, I j → C} {Y : J → C} {Z : C} (e : ∀ j, I' j ≃ I j)
    (φ : ∀ j, Mul (I j) (X j) (Y j)) (ω : Mul J Y Z) :
    comp (fun j ↦ relabel (e j) (φ j)) ω = relabel (Equiv.sigmaCongrRight e) (comp φ ω)

structure ColoredOperad where
  Color : Type u
  Mul : ∀ (I : Type) [Finite I], (I → Color) → Color → Type v
  str : ColoredOperad.Structure Color Mul

namespace ColoredOperad

def Underlying (O : ColoredOperad.{u, v}) : Type u := O.Color

instance (O : ColoredOperad.{u, v}) : Category.{v} O.Underlying where
  Hom X Y := O.Mul PUnit (fun _ ↦ X) Y
  id X := O.str.id X
  comp f g := O.str.relabel (Equiv.sigmaPUnit PUnit).symm (O.str.comp (fun _ ↦ f) g)
  id_comp {X Y} f := by
    change O.str.relabel (Equiv.sigmaPUnit PUnit).symm (O.str.comp (fun _ ↦ O.str.id X) f) = f
    erw [O.str.id_comp, O.str.relabel_trans]
    have key : ∀ E : PUnit ≃ PUnit, (O.str.relabel E f : O.Mul PUnit (fun _ ↦ X) Y) = f := by
      intro E; obtain rfl := Subsingleton.elim E (Equiv.refl PUnit); exact O.str.relabel_refl f
    exact key _
  comp_id {X Y} f := by
    change O.str.relabel (Equiv.sigmaPUnit PUnit).symm (O.str.comp (fun _ ↦ f) (O.str.id Y)) = f
    erw [O.str.comp_id, O.str.relabel_trans]
    have key : ∀ E : PUnit ≃ PUnit, (O.str.relabel E f : O.Mul PUnit (fun _ ↦ X) Y) = f := by
      intro E; obtain rfl := Subsingleton.elim E (Equiv.refl PUnit); exact O.str.relabel_refl f
    exact key _
  assoc {W X Y Z} f g h := by
    change O.str.relabel (Equiv.sigmaPUnit PUnit).symm (O.str.comp (fun _ ↦
        O.str.relabel (Equiv.sigmaPUnit PUnit).symm (O.str.comp (fun _ ↦ f) g)) h) =
      O.str.relabel (Equiv.sigmaPUnit PUnit).symm (O.str.comp (fun _ ↦ f)
        (O.str.relabel (Equiv.sigmaPUnit PUnit).symm (O.str.comp (fun _ ↦ g) h)))
    erw [O.str.comp_relabel_inner (fun _ ↦ (Equiv.sigmaPUnit PUnit).symm)
        (fun _ ↦ O.str.comp (fun _ ↦ f) g) h, O.str.comp_assoc (fun _ _ ↦ f) (fun _ ↦ g) h,
      O.str.comp_relabel_outer (Equiv.sigmaPUnit PUnit).symm (fun _ ↦ f) (O.str.comp (fun _ ↦ g) h),
      O.str.relabel_trans, O.str.relabel_trans, O.str.relabel_trans]
    have key : ∀ E₁ E₂ : PUnit ≃ _, (O.str.relabel E₁ (O.str.comp (fun _ ↦ f)
        (O.str.comp (fun _ ↦ g) h)) : O.Mul PUnit (fun _ ↦ W) Z) =
          O.str.relabel E₂ (O.str.comp (fun _ ↦ f) (O.str.comp (fun _ ↦ g) h)) := by
      intro E₁ E₂; obtain rfl := Subsingleton.elim E₁ E₂; rfl
    exact key _ _

def ofCategory (C : Type u) [Category.{v} C] : ColoredOperad.{u, v} where
  Color := C
  Mul I := fun X Y ↦ {f : ∀ i, X i ⟶ Y // Nonempty (Unique I)}
  str :=
    { relabel := fun e g ↦ ⟨fun i ↦ g.1 (e i), g.2.map fun u ↦ @Equiv.unique _ _ u e⟩
      id := fun X ↦ ⟨fun _ ↦ 𝟙 X, ⟨inferInstance⟩⟩
      comp := fun φ ω ↦ ⟨fun p ↦ (φ p.1).1 p.2 ≫ ω.1 p.1, by
        obtain ⟨_⟩ := ω.2; obtain ⟨_⟩ := (φ default).2; exact ⟨(Equiv.uniqueSigma _).unique⟩⟩
      relabel_refl := fun _ ↦ rfl
      relabel_trans := fun _ _ _ ↦ rfl
      id_comp := fun _ ↦ Subtype.ext <| funext fun _ ↦ Category.id_comp _
      comp_id := fun _ ↦ Subtype.ext <| funext fun _ ↦ Category.comp_id _
      comp_assoc := fun _ _ _ ↦ Subtype.ext <| funext fun _ ↦ Category.assoc _ _ _
      comp_relabel_outer := fun _ _ _ ↦ rfl
      comp_relabel_inner := fun _ _ _ ↦ rfl }

@[ext]
structure Hom (O P : ColoredOperad.{u, v}) where
  obj : O.Color → P.Color
  map {I : Type} [Finite I] {X : I → O.Color} {Y : O.Color} :
    O.Mul I X Y → P.Mul I (obj ∘ X) (obj Y)
  map_id (X : O.Color) : map (O.str.id X) = P.str.id (obj X)
  map_relabel {I I' : Type} [Finite I] [Finite I'] {X : I' → O.Color} {Y : O.Color}
    (e : I ≃ I') (φ : O.Mul I' X Y) : map (O.str.relabel e φ) = P.str.relabel e (map φ)
  map_comp {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)] {X : ∀ j, I j → O.Color}
    {Y : J → O.Color} {Z : O.Color} (φ : ∀ j, O.Mul (I j) (X j) (Y j)) (ω : O.Mul J Y Z) :
    map (O.str.comp φ ω) =
      P.str.comp (X := fun j ↦ obj ∘ X j) (Y := obj ∘ Y) (fun j ↦ map (φ j)) (map ω)

def Hom.id (O : ColoredOperad.{u, v}) : Hom O O where
  obj := _root_.id
  map φ := φ
  map_id _ := rfl
  map_relabel _ _ := rfl
  map_comp _ _ := rfl

def Hom.comp {O P Q : ColoredOperad.{u, v}} (f : Hom O P) (g : Hom P Q) : Hom O Q where
  obj := g.obj ∘ f.obj
  map φ := g.map (f.map φ)
  map_id X := by rw [f.map_id, g.map_id]; rfl
  map_relabel e φ := by rw [f.map_relabel, g.map_relabel]
  map_comp φ ω := by rw [f.map_comp, g.map_comp]

instance : Category ColoredOperad.{u, v} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

def underlyingFunctor : ColoredOperad.{u, v} ⥤ Cat.{v, u} where
  obj O := Cat.of O.Underlying
  map {O P} f := Functor.toCatHom
    { obj := f.obj
      map := f.map
      map_id := f.map_id
      map_comp _ _ := (f.map_relabel _ _).trans (congrArg _ (f.map_comp _ _)) }

def ofCategoryFunctor : Cat.{v, u} ⥤ ColoredOperad.{u, v} where
  obj C := ofCategory C
  map F :=
    { obj := F.toFunctor.obj
      map φ := ⟨fun i ↦ F.toFunctor.map (φ.1 i), φ.2⟩
      map_id _ := Subtype.ext <| funext fun _ ↦ F.toFunctor.map_id _
      map_relabel _ _ := rfl
      map_comp _ _ := Subtype.ext <| funext fun _ ↦ F.toFunctor.map_comp _ _ }

end ColoredOperad

structure SingleColoredOperad extends ColoredOperad.{0, v} where
  [uniqueColor : Unique Color]

attribute [instance] SingleColoredOperad.uniqueColor

def SingleColoredOperad.ops (O : SingleColoredOperad.{v}) (n : ℕ) : Type v :=
  O.Mul (Fin n) (fun _ ↦ default) default

structure SimplicialColoredOperad where
  Color : Type u
  Mul : ∀ (I : Type) [Finite I], (I → Color) → Color → SSet.{v}
  level (n : SimplexCategoryᵒᵖ) :
    ColoredOperad.Structure Color fun (I : Type) [Finite I] X Y ↦ (Mul I X Y).obj n
  map_relabel {n m : SimplexCategoryᵒᵖ} {I I' : Type} [Finite I] [Finite I'] {X : I' → Color}
    {Y : Color} (f : n ⟶ m) (e : I ≃ I') (φ : (Mul I' X Y).obj n) :
    (Mul I (X ∘ e) Y).map f ((level n).relabel e φ) = (level m).relabel e ((Mul I' X Y).map f φ)
  map_id {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (X : Color) :
    (Mul PUnit (fun _ ↦ X) X).map f ((level n).id X) = (level m).id X
  map_comp {n m : SimplexCategoryᵒᵖ} {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)]
    {X : ∀ j, I j → Color} {Y : J → Color} {Z : Color} (f : n ⟶ m)
    (φ : ∀ j, (Mul (I j) (X j) (Y j)).obj n) (ω : (Mul J Y Z).obj n) :
    (Mul (Σ j, I j) (fun p ↦ X p.1 p.2) Z).map f ((level n).comp (I := I) (X := X) (Y := Y) φ ω) =
      (level m).comp (I := I) (X := X) (Y := Y) (fun j ↦ (Mul (I j) (X j) (Y j)).map f (φ j))
        ((Mul J Y Z).map f ω)

def SimplicialColoredOperad.IsFibrant (O : SimplicialColoredOperad.{u, v}) : Prop :=
  ∀ (I : Type) [Finite I] (X : I → O.Color) (Y : O.Color), (O.Mul I X Y).KanComplex
