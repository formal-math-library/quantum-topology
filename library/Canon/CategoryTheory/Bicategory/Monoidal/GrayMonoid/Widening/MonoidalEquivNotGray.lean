import Canon.CategoryTheory.Bicategory.Monoidal.GrayMonoid
import Canon.CategoryTheory.Bicategory.Monoidal.GrayMonoid.Equivalence

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.MonoidalEquivWidening

/-- The hom-categories of the skew word model: 1-cells are
words in `Bool`, with one 2-cell between any two of them (not an instance: it would be read as a
category structure on the objects, which are words too).
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
Catalogue: qt-def-monoidal-2-functor-equivalence. -/
@[instance_reducible]
def skewHom : Category.{0} (FreeMonoid Bool) where
  Hom _ _ := PUnit.{1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- The skew word model as a bicategory: objects and 1-cells
words in `Bool`, composition concatenation, one 2-cell between any two 1-cells.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
Catalogue: qt-def-monoidal-2-functor-equivalence. -/
scoped instance skewBicat : Bicategory.{0, 0} (FreeMonoid Bool) where
  Hom _ _ := FreeMonoid Bool
  id _ := (1 : FreeMonoid Bool)
  comp f g := (f * g : FreeMonoid Bool)
  homCategory _ _ := skewHom
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := @Iso.mk _ skewHom _ _ PUnit.unit PUnit.unit rfl rfl
  leftUnitor _ := @Iso.mk _ skewHom _ _ PUnit.unit PUnit.unit rfl rfl
  rightUnitor _ := @Iso.mk _ skewHom _ _ PUnit.unit PUnit.unit rfl rfl

/-- The skew word model is a strict 2-category: composition
of words is strictly unital and associative, and every unitor and associator is an identity.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.1.1, D1, pdf p. 36.
Catalogue: qt-def-monoidal-2-functor-equivalence. -/
scoped instance skewStrict : Bicategory.Strict (FreeMonoid Bool) where
  id_comp f := _root_.one_mul (M := FreeMonoid Bool) f
  comp_id f := _root_.mul_one (M := FreeMonoid Bool) f
  assoc f g h := _root_.mul_assoc (G := FreeMonoid Bool) f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The tensor of the skew word model: `a ⊗ b = true · a · b`
on objects, concatenation `f ⊗ g = f · g` on 1-cells.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
Catalogue: qt-def-monoidal-2-functor-equivalence. -/
def skewTensor : FreeMonoid Bool × FreeMonoid Bool ⥤ᵖ FreeMonoid Bool where
  obj x := FreeMonoid.of true * x.1 * x.2
  map f := HMul.hMul (α := FreeMonoid Bool) (β := FreeMonoid Bool) f.1 f.2
  map₂ _ := PUnit.unit
  mapId _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  mapComp _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- The strong transformation with empty-word components
between two pseudofunctors into the skew word model.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
Catalogue: qt-def-monoidal-2-functor-equivalence. -/
def skewTrans {X : Type} [Bicategory.{0, 0} X] (F G : X ⥤ᵖ FreeMonoid Bool) : F ⟶ G where
  app _ := (1 : FreeMonoid Bool)
  naturality _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- Any two pseudofunctors into the skew word model are
equivalent, through `skewTrans` both ways.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
Catalogue: qt-def-monoidal-2-functor-equivalence. -/
def skewEquiv {X : Type} [Bicategory.{0, 0} X] (F G : X ⥤ᵖ FreeMonoid Bool) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := skewTrans F G) (g := skewTrans G F)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩) fun _ => rfl)

/-- The skew word model as a monoidal bicategory: tensor
`skewTensor`, associator with empty-word components, unit the empty word, all 2-cells trivial.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
Catalogue: qt-def-monoidal-2-functor-equivalence. -/
def skewM : MonoidalBicategory (FreeMonoid Bool) where
  toTensorAssociator := ⟨skewTensor, skewEquiv _ _⟩
  pentagonator := ⟨fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := ⟨(1 : FreeMonoid Bool), skewEquiv _ _, skewEquiv _ _⟩
  twoUnitors := ⟨fun _ _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩, fun _ _ => rfl,
    fun _ _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩, fun _ _ => rfl,
    fun _ _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The identity monoidal homomorphism of the skew word
model: the identity pseudofunctor, tensor comparison `skewEquiv`, unit comparison the empty word
both ways, all structure 2-cells trivial.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
Catalogue: qt-def-monoidal-2-functor-equivalence. -/
def skewId : MonoidalHomomorphism skewM skewM where
  toPseudofunctor := Pseudofunctor.id _
  χ := skewEquiv _ _
  ι := Bicategory.Equivalence.mkOfAdjointifyCounit (f := (1 : FreeMonoid Bool))
    (g := (1 : FreeMonoid Bool)) ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
    ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  ω _ _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  ω_naturality _ _ _ := rfl
  γ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  γ_naturality _ := rfl
  δ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  δ_naturality _ := rfl
  hta1 _ _ _ _ := rfl
  hta2 _ _ := rfl

/-- Fact (1), the declaration at the instance (degenerate: the model is biequivalent to the
point): the identity monoidal homomorphism of the skew word model is a monoidal 2-functor
equivalence.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
Catalogue: qt-def-monoidal-2-functor-equivalence. -/
theorem isEquivalence_skewId : skewId.IsEquivalence :=
  have e := skewEquiv (Pseudofunctor.id (FreeMonoid Bool))
    ((Pseudofunctor.id (FreeMonoid Bool)).comp (Pseudofunctor.id (FreeMonoid Bool)))
  ⟨Pseudofunctor.id _, ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩,
    ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩⟩

/-- Fact (2), the source's assumption negated at the same instance: source and target of
`skewId` are a Gray monoid (a monoidal 2-category in the source's sense, which every fusion
2-category of the source is) for no pentagonator, unit and 2-unitors: the tensor is not strictly
associative on objects, `(false ⊗ 1) ⊗ 1 = true · true · false` but
`false ⊗ (1 ⊗ 1) = true · false · true`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§2.1, Definitions 2.1.1 and 2.1.6, pdf pp. 36-38.
Catalogue: qt-def-monoidal-2-functor-equivalence. -/
theorem not_isGrayMonoid_skewM (π : Pentagonator skewM.toTensorAssociator)
    {U : TensorUnit skewM.toTensorAssociator} (ν : TwoUnitors U) :
    ¬ IsGrayMonoid skewM.toTensorAssociator π ν := fun h => by
  have e : FreeMonoid.of true * (FreeMonoid.of true * FreeMonoid.of false * 1) * 1 =
      FreeMonoid.of true * FreeMonoid.of false * (FreeMonoid.of true * 1 * 1) :=
    h.tensorObj_assoc (FreeMonoid.of false) 1 1
  simpa using congrArg FreeMonoid.toList e

end CategoryTheory.Bicategory.MonoidalEquivWidening
