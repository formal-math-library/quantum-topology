import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.ModuleFamilies
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Equivariant sheaves on a point are representations

For sheaves of `k`-modules on discrete spaces, the equivariant sheaves on the point for a group `G`
are the `k`-linear representations of `G`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.ModuleFamilies

variable {k : Type u} [CommRing k] {G : Type u} [Group G]

variable (G) in
/-- A group as a group object of the category of types. -/
abbrev groupObj : Grp (Type u) :=
  GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of G)

attribute [local instance] ModObj.trivialAction

variable (k G) in
/-- The `G`-equivariant sheaves of `k`-modules on the point. -/
abbrev PointSheaf : Type _ :=
  ShriekSheafFormalism.EquivariantSheaf (formalism k) (groupObj G).X (Y := PUnit.{u + 1}) ⊤

/-- A representation of `G` as a `G`-equivariant sheaf on the point. -/
def ofRep (V : Rep.{u} k G) : PointSheaf k G where
  obj :=
    { obj := fun _ => LargeModule.of k V
      hom := fun _ g _ _ _ y => LargeModule.ofHom (M := LargeModule.of k V)
        (N := LargeModule.of k V) (V.ρ (show G from g y))
      pullHom_hom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
        subst_vars
        rfl
      hom_one := fun _ _ _ => funext fun _ => LargeModule.hom_ext (map_one V.ρ)
      hom_comp := fun _ _ _ _ _ _ _ _ _ => funext fun _ =>
        LargeModule.hom_ext (map_mul V.ρ _ _).symm }
  property := trivial

/-- The linear map on the stalk of a morphism of equivariant sheaves on the point. -/
def stalkMap {V W : Rep.{u} k G} (f : ofRep V ⟶ ofRep W) : V →ₗ[k] W :=
  LargeModule.hom (M := LargeModule.of k V) (N := LargeModule.of k W) (f.hom.hom PUnit.unit)

/-- A morphism of equivariant sheaves on the point commutes with the action of `G`. -/
lemma stalkMap_comp {V W : Rep.{u} k G} (f : ofRep V ⟶ ofRep W) (g : G) :
    stalkMap f ∘ₗ V.ρ g = W.ρ g ∘ₗ stalkMap f :=
  (congrArg LargeModule.hom (congrFun (f.hom.comm (Y := PUnit.{u + 1}) (↾fun _ => g) (𝟙 _) (𝟙 _)
    (toUnit_unique _ _)) PUnit.unit)).symm

variable (k G) in
/-- The functor from the representations of `G` to the equivariant sheaves on the point. -/
def repFunctor : Rep.{u} k G ⥤ PointSheaf k G where
  obj := ofRep
  map {V W} f := ObjectProperty.homMk
    { hom := fun _ => LargeModule.ofHom (M := LargeModule.of k V) (N := LargeModule.of k W)
        f.hom.toLinearMap
      comm := fun _ g _ _ _ => funext fun y => LargeModule.hom_ext
        (f.hom.isIntertwining' (show G from g y)).symm }

instance : (repFunctor k G).Faithful where
  map_injective {V W _ _} h := Rep.hom_ext (Representation.IntertwiningMap.ext
    (congrArg (fun φ : ofRep V ⟶ ofRep W => stalkMap φ) h))

instance : (repFunctor k G).Full where
  map_surjective {V W} f := ⟨Rep.ofHom (ρ := V.ρ) (σ := W.ρ) ⟨stalkMap f, stalkMap_comp f⟩, rfl⟩

/-- The representation of `G` on the stalk of an equivariant sheaf on the point. -/
def stalkRep (M : PointSheaf k G) : Representation k G (M.obj.obj PUnit.unit).carrier where
  toFun g := LargeModule.hom (M.obj.hom (Y := PUnit.{u + 1}) (↾fun _ => g) (𝟙 _) (𝟙 _)
    (toUnit_unique _ _) PUnit.unit)
  map_one' := congrArg LargeModule.hom (congrFun (M.obj.hom_one (Y := PUnit.{u + 1}) (𝟙 _)
    (toUnit_unique _ _)) PUnit.unit)
  map_mul' g h := congrArg LargeModule.hom (congrFun (M.obj.hom_comp (Y := PUnit.{u + 1})
    (↾fun _ => h) (↾fun _ => g) (𝟙 _) (𝟙 _) (𝟙 _) (toUnit_unique _ _) (toUnit_unique _ _)
    (toUnit_unique _ _)) PUnit.unit).symm

/-- The lifting of a family of group elements is the family of their liftings. -/
lemma hom_apply (M : PointSheaf k G) {Y : Type u} (g : Y ⟶ (groupObj G).X)
    (x₁ x₂ : Y ⟶ PUnit.{u + 1}) (h : g • x₁ = x₂) (y : Y) :
    LargeModule.hom (M.obj.hom g x₁ x₂ h y) = stalkRep M (g y) :=
  congrArg LargeModule.hom (congrFun (M.obj.pullHom_hom (↾fun _ : PUnit.{u + 1} => y) g x₁ x₂ h
    (↾fun _ => g y) (𝟙 _) (𝟙 _) rfl (toUnit_unique _ _) (toUnit_unique _ _)
    (toUnit_unique _ _)) PUnit.unit)

/-- An equivariant sheaf on the point is the one of the representation on its stalk. -/
def stalkRepIso (M : PointSheaf k G) : ofRep (Rep.of (stalkRep M)) ≅ M where
  hom := ObjectProperty.homMk
    { hom := fun _ => 𝟙 _
      comm := fun _ g x₁ x₂ h => funext fun y => LargeModule.hom_ext (hom_apply M g x₁ x₂ h y) }
  inv := ObjectProperty.homMk
    { hom := fun _ => 𝟙 _
      comm := fun _ g x₁ x₂ h => funext fun y =>
        LargeModule.hom_ext (hom_apply M g x₁ x₂ h y).symm }

instance : (repFunctor k G).EssSurj where
  mem_essImage M := ⟨Rep.of (stalkRep M), ⟨stalkRepIso M⟩⟩

/-- The equivariant sheaves on the point are the representations. -/
instance : (repFunctor k G).IsEquivalence where

end ComplementaryLemmas.ModuleFamilies
