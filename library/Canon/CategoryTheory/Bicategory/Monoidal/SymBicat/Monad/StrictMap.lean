/-
Symmetric monoidal bicategories with the strict homomorphisms, which keep every operation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Strict homomorphisms of symmetric monoidal bicategories

A symmetric monoidal bicategory is an algebraic structure on a 2-globular set: its operations are
the composites and constraints of the bicategory, the tensor product with its constraints, the
unit object, the adjoint equivalences `a`, `l`, `r`, `b` with the inverses chosen for them, and
the invertible 2-cells `π`, `λ`, `μ`, `ρ`, `R`, `S` and the syllepsis.  A strict homomorphism is
a map of 2-globular sets that keeps all of them.

* `ComplementaryLemmas.KeepsOperations F`: the strict pseudofunctor `F` keeps the operations that belong
  to the symmetric monoidal structure.
* `ComplementaryLemmas.StrictSymBicat`: the category of small symmetric monoidal bicategories and strict
  homomorphisms.
* `ComplementaryLemmas.StrictSymBicat.forget`: its forgetful functor to 2-globular sets.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

section Cells

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- A 1-cell of a bicategory together with its source and target. Two 1-cells whose sources and
targets are equal only by a proof are compared in this form. -/
abbrev cell₁ {a b : B} (f : a ⟶ b) : Σ a b : B, a ⟶ b := ⟨a, b, f⟩

/-- A 2-cell of a bicategory together with its boundary. -/
abbrev cell₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : Σ (a b : B) (f g : a ⟶ b), f ⟶ g :=
  ⟨a, b, f, g, η⟩

end Cells

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']

/-- The homomorphism `F` keeps an adjoint equivalence: it carries the components and naturality
2-cells of `e : P ≌ Q` and of its chosen inverse, and the unit and the counit, to those of `e'`.
The objects and 1-cells at which these operations are taken are carried over by `K`. -/
structure KeepsEquivalence {J : Type u₃} [Bicategory.{w₃, v₃} J] {J' : Type u₄}
    [Bicategory.{w₄, v₄} J'] (F : B ⥤ᵖ B') (K : J ⥤q J') {P Q : J ⥤ᵖ B} {P' Q' : J' ⥤ᵖ B'}
    (e : P ≌ Q) (e' : P' ≌ Q') : Prop where
  hom_app (x : J) : cell₁ (F.map (e.hom.app x)) = cell₁ (e'.hom.app (K.obj x))
  hom_naturality {x y : J} (f : x ⟶ y) :
    cell₂ (F.map₂ (e.hom.naturality f).hom) = cell₂ (e'.hom.naturality (K.map f)).hom
  inv_app (x : J) : cell₁ (F.map (e.inv.app x)) = cell₁ (e'.inv.app (K.obj x))
  inv_naturality {x y : J} (f : x ⟶ y) :
    cell₂ (F.map₂ (e.inv.naturality f).hom) = cell₂ (e'.inv.naturality (K.map f)).hom
  unit_app (x : J) :
    cell₂ (F.map₂ (e.unit.hom.as.app x)) = cell₂ (e'.unit.hom.as.app (K.obj x))
  counit_app (x : J) :
    cell₂ (F.map₂ (e.counit.hom.as.app x)) = cell₂ (e'.counit.hom.as.app (K.obj x))

/-- The strict pseudofunctor `F` between the underlying bicategories of two symmetric monoidal
bicategories keeps the operations of the symmetric monoidal structure: the tensor product of
cells of every dimension with its constraints, the unit object, the adjoint equivalences `a`,
`l`, `r` and `b` with their chosen inverses, the pentagonator `π`, the 2-unitors `λ`, `μ`, `ρ`,
the hexagonators `R`, `S` and the syllepsis. -/
structure KeepsOperations {M : SymmetricMonoidalBicat.{w₁, v₁, u₁}}
    {N : SymmetricMonoidalBicat.{w₂, v₂, u₂}} (F : StrictPseudofunctor M.carrier N.carrier) :
    Prop where
  tensorObj (A B : M.carrier) :
    F.obj (M.tensor.tensorObj A B) = N.tensor.tensorObj (F.obj A) (F.obj B)
  tensorHom {A A' B B' : M.carrier} (f : A ⟶ A') (g : B ⟶ B') :
    cell₁ (F.map (M.tensor.tensorHom f g)) = cell₁ (N.tensor.tensorHom (F.map f) (F.map g))
  tensorMap₂ {A A' B B' : M.carrier} {f f' : A ⟶ A'} {g g' : B ⟶ B'} (η : f ⟶ f') (θ : g ⟶ g') :
    cell₂ (F.map₂ (M.tensor.tensor.map₂ (η ×ₘ θ : f ×ₘ g ⟶ f' ×ₘ g'))) =
      cell₂ (N.tensor.tensor.map₂
        (F.map₂ η ×ₘ F.map₂ θ : F.map f ×ₘ F.map g ⟶ F.map f' ×ₘ F.map g'))
  tensorId (A B : M.carrier) : cell₂ (F.map₂ (M.tensor.tensorIdIso A B).hom) =
    cell₂ (N.tensor.tensorIdIso (F.obj A) (F.obj B)).hom
  tensorComp {A A' A'' B B' B'' : M.carrier} (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B')
      (g' : B' ⟶ B'') : cell₂ (F.map₂ (tensorator M.tensor.tensor f f' g g').hom) =
    cell₂ (tensorator N.tensor.tensor (F.map f) (F.map f') (F.map g) (F.map g')).hom
  associator : KeepsEquivalence F.toPseudofunctor
    ((F.toPseudofunctor.prod F.toPseudofunctor).prod F.toPseudofunctor).toPrefunctor
    M.tensor.associator N.tensor.associator
  pentagonator (A B C D : M.carrier) : cell₂ (F.map₂ (M.pentagonator.app A B C D).hom) =
    cell₂ (N.pentagonator.app (F.obj A) (F.obj B) (F.obj C) (F.obj D)).hom
  unit : F.obj M.unit.unit = N.unit.unit
  leftUnitor : KeepsEquivalence F.toPseudofunctor F.toPrefunctor
    M.unit.leftUnitor N.unit.leftUnitor
  rightUnitor : KeepsEquivalence F.toPseudofunctor F.toPrefunctor
    M.unit.rightUnitor N.unit.rightUnitor
  lambda (A B : M.carrier) : cell₂ (F.map₂ (M.unitors.lambda A B).hom) =
    cell₂ (N.unitors.lambda (F.obj A) (F.obj B)).hom
  mu (A B : M.carrier) : cell₂ (F.map₂ (M.unitors.mu A B).hom) =
    cell₂ (N.unitors.mu (F.obj A) (F.obj B)).hom
  rho (A B : M.carrier) : cell₂ (F.map₂ (M.unitors.rho A B).hom) =
    cell₂ (N.unitors.rho (F.obj A) (F.obj B)).hom
  braiding : KeepsEquivalence F.toPseudofunctor
    (F.toPseudofunctor.prod F.toPseudofunctor).toPrefunctor
    M.str.braiding N.str.braiding
  hexR (A B C : M.carrier) : cell₂ (F.map₂ (M.str.hexagonators.hexR A B C).hom) =
    cell₂ (N.str.hexagonators.hexR (F.obj A) (F.obj B) (F.obj C)).hom
  hexS (A B C : M.carrier) : cell₂ (F.map₂ (M.str.hexagonators.hexS A B C).hom) =
    cell₂ (N.str.hexagonators.hexS (F.obj A) (F.obj B) (F.obj C)).hom
  syllepsis (A B : M.carrier) : cell₂ (F.map₂ (M.str.syllepsis.app A B).hom) =
    cell₂ (N.str.syllepsis.app (F.obj A) (F.obj B)).hom

/-- A pseudofunctor carries equal 1-cells to equal 1-cells. -/
theorem cell₁_map (F : B ⥤ᵖ B') {a b a' b' : B} {f : a ⟶ b} {f' : a' ⟶ b'}
    (h : cell₁ f = cell₁ f') : cell₁ (F.map f) = cell₁ (F.map f') :=
  congrArg (fun c => cell₁ (F.map c.2.2)) h

/-- A pseudofunctor carries equal 2-cells to equal 2-cells. -/
theorem cell₂_map₂ (F : B ⥤ᵖ B') {a b a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {η : f ⟶ g}
    {η' : f' ⟶ g'} (h : cell₂ η = cell₂ η') : cell₂ (F.map₂ η) = cell₂ (F.map₂ η') :=
  congrArg (fun c => cell₂ (F.map₂ c.2.2.2.2)) h

/-- A composite of homomorphisms that keep adjoint equivalences keeps them. -/
theorem KeepsEquivalence.comp {B'' : Type*} [Bicategory B''] {J J' J'' : Type*} [Bicategory J]
    [Bicategory J'] [Bicategory J''] {F : B ⥤ᵖ B'} {G : B' ⥤ᵖ B''} {K : J ⥤q J'} {L : J' ⥤q J''}
    {P Q : J ⥤ᵖ B} {P' Q' : J' ⥤ᵖ B'} {P'' Q'' : J'' ⥤ᵖ B''} {e : P ≌ Q} {e' : P' ≌ Q'}
    {e'' : P'' ≌ Q''} (hF : KeepsEquivalence F K e e') (hG : KeepsEquivalence G L e' e'') :
    KeepsEquivalence (F.comp G) (K ⋙q L) e e'' where
  hom_app x := (cell₁_map G (hF.hom_app x)).trans (hG.hom_app _)
  hom_naturality f := (cell₂_map₂ G (hF.hom_naturality f)).trans (hG.hom_naturality _)
  inv_app x := (cell₁_map G (hF.inv_app x)).trans (hG.inv_app _)
  inv_naturality f := (cell₂_map₂ G (hF.inv_naturality f)).trans (hG.inv_naturality _)
  unit_app x := (cell₂_map₂ G (hF.unit_app x)).trans (hG.unit_app _)
  counit_app x := (cell₂_map₂ G (hF.counit_app x)).trans (hG.counit_app _)

/-- The identity keeps every operation. -/
theorem KeepsOperations.id (M : SymmetricMonoidalBicat.{w₁, v₁, u₁}) :
    KeepsOperations (M := M) (N := M) (StrictPseudofunctor.id M.carrier) := by
  constructor <;> intros <;> first | rfl | (constructor <;> intros <;> rfl)

/-- A composite of maps that keep every operation keeps every operation. -/
theorem KeepsOperations.comp {M : SymmetricMonoidalBicat.{w₁, v₁, u₁}}
    {N : SymmetricMonoidalBicat.{w₂, v₂, u₂}} {P : SymmetricMonoidalBicat.{w₃, v₃, u₃}}
    {F : StrictPseudofunctor M.carrier N.carrier} {G : StrictPseudofunctor N.carrier P.carrier}
    (hF : KeepsOperations F) (hG : KeepsOperations G) :
    KeepsOperations (M := M) (N := P) (F.comp G) where
  tensorObj A B := (congrArg G.obj (hF.tensorObj A B)).trans (hG.tensorObj _ _)
  tensorHom f g := (cell₁_map G.toPseudofunctor (hF.tensorHom f g)).trans (hG.tensorHom _ _)
  tensorMap₂ η θ := (cell₂_map₂ G.toPseudofunctor (hF.tensorMap₂ η θ)).trans (hG.tensorMap₂ _ _)
  tensorId A B := (cell₂_map₂ G.toPseudofunctor (hF.tensorId A B)).trans (hG.tensorId _ _)
  tensorComp f f' g g' :=
    (cell₂_map₂ G.toPseudofunctor (hF.tensorComp f f' g g')).trans (hG.tensorComp _ _ _ _)
  associator := hF.associator.comp hG.associator
  pentagonator A B C D := (cell₂_map₂ G.toPseudofunctor (hF.pentagonator A B C D)).trans (hG.pentagonator _ _ _ _)
  unit := (congrArg G.obj hF.unit).trans hG.unit
  leftUnitor := hF.leftUnitor.comp hG.leftUnitor
  rightUnitor := hF.rightUnitor.comp hG.rightUnitor
  lambda A B := (cell₂_map₂ G.toPseudofunctor (hF.lambda A B)).trans (hG.lambda _ _)
  mu A B := (cell₂_map₂ G.toPseudofunctor (hF.mu A B)).trans (hG.mu _ _)
  rho A B := (cell₂_map₂ G.toPseudofunctor (hF.rho A B)).trans (hG.rho _ _)
  braiding := hF.braiding.comp hG.braiding
  hexR A B C := (cell₂_map₂ G.toPseudofunctor (hF.hexR A B C)).trans (hG.hexR _ _ _)
  hexS A B C := (cell₂_map₂ G.toPseudofunctor (hF.hexS A B C)).trans (hG.hexS _ _ _)
  syllepsis A B := (cell₂_map₂ G.toPseudofunctor (hF.syllepsis A B)).trans (hG.syllepsis _ _)

section Globular

variable {B B' B'' : Type} [Bicategory.{0, 0} B] [Bicategory.{0, 0} B'] [Bicategory.{0, 0} B'']

/-- The identity homomorphism is the identity on cells. -/
theorem toGlobularSetMap_id :
    toGlobularSetMap (StrictPseudofunctor.id B).toPseudofunctor = 𝟙 (toGlobularSet B) := by
  ext ⟨⟨k, hk⟩⟩ x
  match k with
  | 0 | 1 | _ + 2 => rfl

/-- A composite of homomorphisms is the composite on cells. -/
theorem toGlobularSetMap_comp (F : StrictPseudofunctor B B') (G : StrictPseudofunctor B' B'') :
    toGlobularSetMap (F.comp G).toPseudofunctor =
      toGlobularSetMap F.toPseudofunctor ≫ toGlobularSetMap G.toPseudofunctor := by
  ext ⟨⟨k, hk⟩⟩ x
  match k with
  | 0 | 1 | _ + 2 => rfl

end Globular

/-- A small symmetric monoidal bicategory, as an object of the category whose maps are the strict
homomorphisms. -/
structure StrictSymBicat where
  /-- The symmetric monoidal bicategory. -/
  of : SymmetricMonoidalBicat.{0, 0, 0}

namespace StrictSymBicat

/-- A strict homomorphism of symmetric monoidal bicategories: a map of the underlying 2-globular
sets that keeps every operation. -/
@[ext]
structure Hom (M N : StrictSymBicat) where
  /-- The map of the underlying 2-globular sets. -/
  map : toGlobularSet M.of.carrier ⟶ toGlobularSet N.of.carrier
  /-- It is the map of cells of a strict pseudofunctor that keeps the operations of the symmetric
  monoidal structure. -/
  isStrict : ∃ F : StrictPseudofunctor M.of.carrier N.of.carrier,
    KeepsOperations F ∧ toGlobularSetMap F.toPseudofunctor = map

instance : Category StrictSymBicat where
  Hom := Hom
  id M := ⟨𝟙 _, StrictPseudofunctor.id _, .id _, toGlobularSetMap_id⟩
  comp φ ψ := ⟨φ.map ≫ ψ.map, by
    obtain ⟨_, F, hF, rfl⟩ := φ
    obtain ⟨_, G, hG, rfl⟩ := ψ
    exact ⟨F.comp G, hF.comp hG, toGlobularSetMap_comp F G⟩⟩

/-- The forgetful functor from symmetric monoidal bicategories and strict homomorphisms to
2-globular sets. -/
def forget : StrictSymBicat ⥤ GlobularSet 2 where
  obj M := toGlobularSet M.of.carrier
  map φ := Hom.map φ

end StrictSymBicat

end ComplementaryLemmas
