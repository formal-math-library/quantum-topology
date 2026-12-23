import Canon.LanglandsSatake.Torus.Convolve

/-!
# Convolution as a monoidal structure on the Satake category of a torus

Convolution of objects has the delta module at the base point as unit, and its associativity
isomorphism compares both bracketings with the threefold twisted product.  Here `k` is any field
and `M` any abelian group; the source has an algebraically closed field and the characters of a
torus, a free group of finite rank.  D-modules stand for its `ℓ`-adic perverse sheaves.

## Main definitions

* `LanglandsSatake.Torus.convolutionMonoidal`: the monoidal category they form.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits LanglandsStatement

namespace LanglandsSatake.Torus

open scoped Classical

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- The stalks of a convolution. -/
def stalksConvolveIso (A B : TorusSatakeCat k M) :
    (stalks k M).obj (convolve A B) ≅
      convolution ((stalks k M).obj A) ((stalks k M).obj B) :=
  (IsTorusSatakeFamily (k := k) (M := M)).ι.mapIso
    ((familyEquivalence k M).unitIso.app ⟨_, isTorusSatakeFamily_convolution A B⟩).symm

/-- The convolution of two maps. -/
def convolveHom {A A' B B' : TorusSatakeCat k M} (f : A ⟶ A') (g : B ⟶ B') :
    convolve A B ⟶ convolve A' B' :=
  (stalksFullyFaithful.{u} (k := k) (M := M)).preimage ((stalksConvolveIso.{u} A B).hom ≫
    convolutionHom.{u} ((stalks k M).map f) ((stalks k M).map g) ≫
      (stalksConvolveIso.{u} A' B').inv)

/-- The stalks of the delta module at the base point. -/
def stalksUnitIso :
    (stalks k M).obj (TorusSatakeCat.delta (k := k) (M := M) 0) ≅ 𝟙_ (Stalks k M) :=
  (IsTorusSatakeFamily (k := k) (M := M)).ι.mapIso
    ((familyEquivalence k M).unitIso.app ⟨_, TorusSatakeCat.isTorusSatakeFamily_single 0⟩).symm

/-- The associativity isomorphism, from the threefold twisted product. -/
def convolveAssociator (A B C : TorusSatakeCat k M) :
    convolve.{u} (convolve.{u} A B) C ≅ convolve.{u} A (convolve.{u} B C) :=
  (stalksFullyFaithful.{u} (k := k) (M := M)).preimageIso
    (stalksConvolveIso.{u} (convolve.{u} A B) C ≪≫
      convolutionMapIso.{u} (stalksConvolveIso.{u} A B) (Iso.refl _) ≪≫
      convolutionAssociator.{u} _ _ _ ≪≫
      convolutionMapIso.{u} (Iso.refl _) (stalksConvolveIso.{u} B C).symm ≪≫
      (stalksConvolveIso.{u} A (convolve.{u} B C)).symm)

/-- The left unit isomorphism. -/
def convolveLeftUnitor (A : TorusSatakeCat k M) :
    convolve.{u} (TorusSatakeCat.delta 0) A ≅ A :=
  (stalksFullyFaithful.{u} (k := k) (M := M)).preimageIso
    (stalksConvolveIso.{u} _ A ≪≫ convolutionMapIso.{u} stalksUnitIso.{u} (Iso.refl _) ≪≫
      convolutionLeftUnitor.{u} _)

/-- The right unit isomorphism. -/
def convolveRightUnitor (A : TorusSatakeCat k M) :
    convolve.{u} A (TorusSatakeCat.delta 0) ≅ A :=
  (stalksFullyFaithful.{u} (k := k) (M := M)).preimageIso
    (stalksConvolveIso.{u} A _ ≪≫ convolutionMapIso.{u} (Iso.refl _) stalksUnitIso.{u} ≪≫
      convolutionRightUnitor.{u} _)

variable (k M) in
/-- The operations of convolution. -/
@[instance_reducible]
def convolutionStruct : MonoidalCategoryStruct (TorusSatakeCat k M) where
  tensorObj := convolve.{u}
  whiskerLeft A _ _ g := convolveHom.{u} (𝟙 A) g
  whiskerRight f B := convolveHom.{u} f (𝟙 B)
  tensorHom := convolveHom.{u}
  tensorUnit := TorusSatakeCat.delta 0
  associator := convolveAssociator
  leftUnitor := convolveLeftUnitor
  rightUnitor := convolveRightUnitor

/-- The stalks of a convolution as a tensor product of graded spaces. -/
def stalksTensorConvolveIso (A B : TorusSatakeCat k M) :
    ((stalks k M).obj A ⊗ (stalks k M).obj B : Stalks k M) ≅
      (stalks k M).obj (convolve.{u} A B) :=
  (stalksConvolveIso.{u} A B ≪≫ convolutionIso.{u} _ _).symm

/-- The stalks of a convolution of maps. -/
theorem stalks_map_convolveHom {A A' B B' : TorusSatakeCat k M} (f : A ⟶ A') (g : B ⟶ B') :
    (stalks k M).map (convolveHom.{u} f g) =
      (stalksTensorConvolveIso.{u} A B).inv ≫
        ((stalks k M).map f ⊗ₘ (stalks k M).map g) ≫
          (stalksTensorConvolveIso.{u} A' B').hom :=
  (Functor.FullyFaithful.map_preimage _ _).trans
    (convolutionHom_conj.{u} ((stalks k M).map f) ((stalks k M).map g)
      (stalksConvolveIso.{u} A B) (stalksConvolveIso.{u} A' B'))

/-- The stalks of a convolution by a map on the left. -/
theorem stalks_map_convolveHom_id_left (A : TorusSatakeCat k M) {B B' : TorusSatakeCat k M}
    (g : B ⟶ B') :
    (stalks k M).map (convolveHom.{u} (𝟙 A) g) =
      (stalksTensorConvolveIso.{u} A B).inv ≫ (stalks k M).obj A ◁ (stalks k M).map g ≫
        (stalksTensorConvolveIso.{u} A B').hom := by
  rw [stalks_map_convolveHom, CategoryTheory.Functor.map_id, id_tensorHom]

/-- The stalks of a convolution by a map on the right. -/
theorem stalks_map_convolveHom_id_right {A A' : TorusSatakeCat k M} (f : A ⟶ A')
    (B : TorusSatakeCat k M) :
    (stalks k M).map (convolveHom.{u} f (𝟙 B)) =
      (stalksTensorConvolveIso.{u} A B).inv ≫ (stalks k M).map f ▷ (stalks k M).obj B ≫
        (stalksTensorConvolveIso.{u} A' B).hom := by
  rw [stalks_map_convolveHom, CategoryTheory.Functor.map_id, tensorHom_id]

/-- The stalks of an isomorphism given on stalks. -/
theorem stalks_map_preimageIso {A B : TorusSatakeCat k M}
    (e : (stalks k M).obj A ≅ (stalks k M).obj B) :
    (stalks k M).map ((stalksFullyFaithful.{u} (k := k) (M := M)).preimageIso e).hom = e.hom :=
  (stalksFullyFaithful.{u} (k := k) (M := M)).map_preimage e.hom

/-- The stalks of the associativity isomorphism of objects. -/
theorem stalks_map_convolveAssociator (A B C : TorusSatakeCat k M) :
    (stalks k M).map (convolveAssociator.{u} A B C).hom =
      (((stalksTensorConvolveIso.{u} (convolve.{u} A B) C).symm ≪≫
          ((stalksTensorConvolveIso.{u} A B).symm ⊗ᵢ Iso.refl _)) ≪≫
        α_ ((stalks k M).obj A) ((stalks k M).obj B) ((stalks k M).obj C) ≪≫
        ((Iso.refl _ ⊗ᵢ stalksTensorConvolveIso.{u} B C) ≪≫
          stalksTensorConvolveIso.{u} A (convolve.{u} B C))).hom := by
  unfold convolveAssociator
  rw [stalks_map_preimageIso.{u}]
  exact convolutionAssociator_conj.{u} (stalksConvolveIso.{u} A B) (stalksConvolveIso.{u} B C)
      (stalksConvolveIso.{u} (convolve.{u} A B) C) (stalksConvolveIso.{u} A (convolve.{u} B C))

/-- The stalks of the left unit isomorphism of objects. -/
theorem stalks_map_convolveLeftUnitor (A : TorusSatakeCat k M) :
    (stalks k M).map (convolveLeftUnitor.{u} A).hom =
      (((stalksTensorConvolveIso.{u} (TorusSatakeCat.delta 0) A).symm ≪≫
        (stalksUnitIso.{u}.symm.symm ⊗ᵢ Iso.refl _)) ≪≫ λ_ ((stalks k M).obj A)).hom := by
  unfold convolveLeftUnitor
  rw [stalks_map_preimageIso.{u}]
  exact convolutionLeftUnitor_conj.{u} stalksUnitIso.{u}
      (stalksConvolveIso.{u} (TorusSatakeCat.delta 0) A)

/-- The stalks of the right unit isomorphism of objects. -/
theorem stalks_map_convolveRightUnitor (A : TorusSatakeCat k M) :
    (stalks k M).map (convolveRightUnitor.{u} A).hom =
      (((stalksTensorConvolveIso.{u} A (TorusSatakeCat.delta 0)).symm ≪≫
        (Iso.refl _ ⊗ᵢ stalksUnitIso.{u}.symm.symm)) ≪≫ ρ_ ((stalks k M).obj A)).hom := by
  unfold convolveRightUnitor
  rw [stalks_map_preimageIso.{u}]
  exact convolutionRightUnitor_conj.{u} stalksUnitIso.{u}
      (stalksConvolveIso.{u} A (TorusSatakeCat.delta 0))

variable (k M) in
/-- The laws of convolution follow from those of the graded tensor product of stalks. -/
def stalksInducingData :
    letI := convolutionStruct k M
    Monoidal.InducingFunctorData (C := Stalks k M) (stalks k M) :=
  letI := convolutionStruct k M
  { μIso := stalksTensorConvolveIso.{u}
    εIso := stalksUnitIso.{u}.symm
    whiskerLeft_eq := fun A _ _ g => stalks_map_convolveHom_id_left.{u} A g
    whiskerRight_eq := fun f B => stalks_map_convolveHom_id_right.{u} f B
    tensorHom_eq := fun f g => stalks_map_convolveHom.{u} f g
    associator_eq := stalks_map_convolveAssociator.{u}
    leftUnitor_eq := stalks_map_convolveLeftUnitor.{u}
    rightUnitor_eq := stalks_map_convolveRightUnitor.{u} }

instance : (stalks k M).Faithful :=
  (stalksFullyFaithful.{u} (k := k) (M := M)).faithful

variable (k M) in
/-- The Satake category of a torus as a monoidal category under convolution: the product is
`convolve`, the unit the delta module at the base point, and the associativity isomorphism is
`convolutionAssociator`, the comparison of both bracketings with the threefold twisted product.
The field is arbitrary and `M` any abelian group, where the source has an algebraically closed
field and a free group of finite rank; D-modules stand for its `ℓ`-adic perverse sheaves.

See more: zhu-intro-affine-grassmannians p.60 -/
@[instance_reducible]
def convolutionMonoidal : MonoidalCategory (TorusSatakeCat k M) :=
  letI := convolutionStruct k M
  Monoidal.induced _ (stalksInducingData k M)

/-- Taking stalks carries convolution to the tensor product of graded spaces. -/
@[instance_reducible]
def stalksMonoidal :
    letI := convolutionMonoidal k M
    (stalks k M).Monoidal :=
  letI := convolutionStruct k M
  Monoidal.fromInducedMonoidal _ (stalksInducingData k M)

end LanglandsSatake.Torus

end
