/-
The bundled notion of a symmetric monoidal bicategory, with auxiliary constructions.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Globular.Signature
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.CategoryTheory.Skeletal

/-!
# Bundled symmetric monoidal bicategories

`CategoryTheory.Bicategory.SymmetricMonoidalBicat` bundles a symmetric monoidal bicategory with
its carrier, the constituents of the monoidal structure being separate fields.  The file also has
constructions that go with it: whiskerings of the data of monoidal transformations and
modifications, skeletal bicategories, the globular set under a small bicategory, and the
bicategory of equivalences in a bicategory.
-/

universe w v u w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {M''' : Type u₄} [Bicategory.{w₄, v₄} M''']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {S''' : TensorAssociator M'''} {π : Pentagonator S} {π' : Pentagonator S'}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron} {U : TensorUnit S} {U' : TensorUnit S'}
  {U'' : TensorUnit S''} {U''' : TensorUnit S'''} {ν : TwoUnitors U} {ν' : TwoUnitors U'}

namespace MonoidalTransformationData

/-- The comparison with the tensor of a monoidal transformation restricted along `F`. -/
def preWhiskerTensorMod (F : MonoidalHomomorphismData U U') {G G' : MonoidalHomomorphismData U' U''}
    (θ : MonoidalTransformationData G G') (A B : M) :
    S''.tensorHom (θ.app (F.obj A)) (θ.app (F.obj B)) ≫ F.compTensorApp G' A B ≅
      F.compTensorApp G A B ≫ θ.app (F.obj (S.tensorObj A B)) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (θ.tensorMod (F.obj A) (F.obj B)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (θ.naturality (F.χ.hom.app (A, B))).symm ≪≫ (α_ _ _ _).symm

/-- The comparison with the unit of a monoidal transformation restricted along `F`. -/
def preWhiskerUnitMod (F : MonoidalHomomorphismData U U') {G G' : MonoidalHomomorphismData U' U''}
    (θ : MonoidalTransformationData G G') :
    (G.ι.hom ≫ G.map F.ι.hom) ≫ θ.app (F.obj U.unit) ≅ G'.ι.hom ≫ G'.map F.ι.hom :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (θ.naturality F.ι.hom) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso θ.unitMod _

/-- The comparison with the tensor of a monoidal transformation composed with `K`. -/
def postWhiskerTensorMod {G G' : MonoidalHomomorphismData U U'}
    (θ : MonoidalTransformationData G G') (K : MonoidalHomomorphismData U' U'') (A B : M) :
    S''.tensorHom (K.map (θ.app A)) (K.map (θ.app B)) ≫ G'.compTensorApp K A B ≅
      G.compTensorApp K A B ≫ K.map (θ.app (S.tensorObj A B)) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (tensorComparisonNat K.χ.hom (θ.app A) (θ.app B)) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (K.mapSquare (θ.tensorMod A B)) ≪≫ (α_ _ _ _).symm

/-- The comparison with the unit of a monoidal transformation composed with `K`. -/
def postWhiskerUnitMod {G G' : MonoidalHomomorphismData U U'}
    (θ : MonoidalTransformationData G G') (K : MonoidalHomomorphismData U' U'') :
    (K.ι.hom ≫ K.map G.ι.hom) ≫ K.map (θ.app U.unit) ≅ K.ι.hom ≫ K.map G'.ι.hom :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ ((K.mapComp _ _).symm ≪≫ K.map₂Iso θ.unitMod)

end MonoidalTransformationData

/-- The modification underlying a monoidal modification, whiskered by `F` before and `K` after. -/
def MonoidalModification.whisker (F : MonoidalHomomorphismData U U')
    {G G' : MonoidalHomomorphismData U' U''} {θ θ' : MonoidalTransformationData G G'}
    (m : MonoidalModification θ θ') (K : MonoidalHomomorphismData U'' U''') :
    Pseudofunctor.StrongTrans.Modification
      ((Pseudofunctor.StrongTrans.preWhisker F.toPseudofunctor θ.toStrongTrans).postWhisker
        K.toPseudofunctor)
      ((Pseudofunctor.StrongTrans.preWhisker F.toPseudofunctor θ'.toStrongTrans).postWhisker
        K.toPseudofunctor) :=
  Pseudofunctor.StrongTrans.Modification.postWhisker
    (Pseudofunctor.StrongTrans.Modification.preWhisker F.toPseudofunctor m.toModification)
    K.toPseudofunctor

section Skeletal

variable (B : Type u) [Bicategory.{w, v} B]

/-- Isomorphic 1-cells are equal. -/
def IsOneSkeletal : Prop := ∀ x y : B, Skeletal (x ⟶ y)

/-- Equivalent objects are equal. -/
def IsZeroSkeletal : Prop := ∀ x y : B, Equivalent B x y ↔ x = y

/-- Equivalent objects and isomorphic 1-cells are equal. -/
def IsSkeletal : Prop := IsZeroSkeletal B ∧ IsOneSkeletal B

end Skeletal

/-- A *symmetric monoidal bicategory*, bundled with its carrier, the constituents of the monoidal
structure being separate fields: the tensor with its associator, the pentagonator with the
associahedron axiom, the unit with the unitors, the 2-unitors with the two unit axioms (SM2.i) and
(SM2.ii), and the braiding, hexagonators and symmetric syllepsis over them. The same notion as
`SymMonBicat`, which keeps the monoidal part as one `MonoidalBicategory`.

See more: schommer-pries-thesis-2d-extended-tqft p.298
See more: schommer-pries-thesis-2d-extended-tqft p.301
See more: schommer-pries-thesis-2d-extended-tqft p.308
Convention: the unit axioms imposed are (SM2.i) and (SM2.ii), the other two being redundant as p.301 notes; the right unitor is `A ⊗ I → A`, as in the appendix. -/
structure SymmetricMonoidalBicat where
  /-- The type of objects. -/
  carrier : Type u
  [bicategory : Bicategory.{w, v} carrier]
  /-- The tensor product with its associator. -/
  tensor : TensorAssociator carrier
  /-- The pentagonator. -/
  pentagonator : Pentagonator tensor
  /-- The associahedron axiom (SM1). -/
  associahedron : pentagonator.Associahedron
  /-- The unit with the two unitors. -/
  unit : TensorUnit tensor
  /-- The 2-unitors `λ`, `μ`, `ρ` with the two unit axioms (SM2.i) and (SM2.ii), which tie them to
  the pentagonator. -/
  coherentUnitors :
    {ν : TwoUnitors unit // ν.UnitPrism₂ pentagonator ∧ ν.UnitPrism₃ pentagonator}
  /-- The braiding, the hexagonators and the syllepsis, with their axioms. -/
  str : SymmetricMonoidalBicategory tensor pentagonator associahedron unit coherentUnitors.1

attribute [instance] SymmetricMonoidalBicat.bicategory

namespace SymmetricMonoidalBicat

/-- The 2-unitors `λ`, `μ`, `ρ` of a symmetric monoidal bicategory. -/
abbrev unitors (M : SymmetricMonoidalBicat.{w, v, u}) : TwoUnitors M.unit :=
  M.coherentUnitors.1

/-- The unit axiom (SM2.i), tying `λ` and `μ` to the pentagonator. -/
theorem unitPrism₂ (M : SymmetricMonoidalBicat.{w, v, u}) :
    M.unitors.UnitPrism₂ M.pentagonator :=
  M.coherentUnitors.2.1

/-- The unit axiom (SM2.ii), tying `μ` and `ρ` to the pentagonator. -/
theorem unitPrism₃ (M : SymmetricMonoidalBicat.{w, v, u}) :
    M.unitors.UnitPrism₃ M.pentagonator :=
  M.coherentUnitors.2.2

end SymmetricMonoidalBicat

section Globular

variable (B : Type) [Bicategory.{0, 0} B]

/-- The cells of a bicategory in dimension `0`, `1`, and `2` or more. -/
def GlobularCells : ℕ → Type
  | 0 => B
  | 1 => Σ a b : B, a ⟶ b
  | _ => Σ (a b : B) (f g : a ⟶ b), f ⟶ g

/-- The source (`false`) or target (`true`) cells, and identities in higher dimensions. -/
def globularFace : (k j : ℕ) → Bool → GlobularCells B k → GlobularCells B j
  | 1, 0, s, x => if s then x.2.1 else x.1
  | _ + 2, 0, s, x => if s then x.2.1 else x.1
  | _ + 2, 1, s, x => ⟨x.1, x.2.1, if s then x.2.2.2.1 else x.2.2.1⟩
  | _ + 2, _ + 2, _, x => x
  | 1, 1, _, x => x
  | 1, _ + 2, _, x => ⟨x.1, x.2.1, x.2.2, x.2.2, 𝟙 _⟩
  | 0, 0, _, x => x
  | 0, 1, _, x => let a : B := x; ⟨a, a, 𝟙 a⟩
  | 0, _ + 2, _, x => let a : B := x; ⟨a, a, 𝟙 a, 𝟙 a, 𝟙 (𝟙 a)⟩

/-- The action of a map of globes on cells. -/
def globularMap : {a b : GlobeCategory 2} → (a ⟶ b) → GlobularCells B b.dim → GlobularCells B a.dim
  | _, _, .id _ => id
  | _, _, .face _ s => globularFace B _ _ s

/-- The 2-globular set under a small bicategory. -/
def toGlobularSet : GlobularSet 2 where
  obj j := GlobularCells B j.unop.dim
  map f := TypeCat.ofHom (globularMap B f.unop)
  map_id _ := rfl
  map_comp {j k l} f g := by
    obtain ⟨⟨a, ha⟩⟩ := j; obtain ⟨⟨b, hb⟩⟩ := k; obtain ⟨⟨c, hc⟩⟩ := l
    obtain ⟨f⟩ := f; obtain ⟨g⟩ := g
    ext x
    cases g with
    | id => rfl
    | face lt s => cases f with
      | id => rfl
      | face lt' s' =>
        dsimp only at lt lt'
        obtain rfl : c = 0 := by omega
        obtain rfl : b = 1 := by omega
        obtain rfl : a = 2 := by omega
        cases s <;> rfl

variable {B} {B' : Type} [Bicategory.{0, 0} B']

/-- The action of a pseudofunctor on cells. -/
def globularCellMap (F : B ⥤ᵖ B') : (k : ℕ) → GlobularCells B k → GlobularCells B' k
  | 0, x => (F.obj (x : B) : B')
  | 1, x => ⟨F.obj x.1, F.obj x.2.1, F.map x.2.2⟩
  | _ + 2, x => ⟨F.obj x.1, F.obj x.2.1, F.map x.2.2.1, F.map x.2.2.2.1, F.map₂ x.2.2.2.2⟩

/-- The map of globular sets under a pseudofunctor. -/
def toGlobularSetMap (F : B ⥤ᵖ B') : toGlobularSet B ⟶ toGlobularSet B' where
  app j := TypeCat.ofHom (globularCellMap F j.unop.dim)
  naturality {j k} f := by
    obtain ⟨⟨a, ha⟩⟩ := j; obtain ⟨⟨b, hb⟩⟩ := k; obtain ⟨f⟩ := f
    ext x
    cases f with
    | id => rfl
    | face lt s =>
      dsimp only at lt
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
          (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by omega
      all_goals cases s <;> rfl

end Globular

/-- The pseudofunctors from the walking isomorphism into `C`. -/
abbrev PathObject (C : Type u) [Bicategory.{w, v} C] : Type (max u v w) :=
  LocallyDiscrete WalkingIso.{0} ⥤ᵖ C

instance PathObject.instBicategory (C : Type u) [Bicategory.{w, v} C] :
    Bicategory (PathObject C) :=
  inferInstanceAs (Bicategory (LocallyDiscrete WalkingIso.{0} ⥤ᵖ C))

end CategoryTheory.Bicategory
