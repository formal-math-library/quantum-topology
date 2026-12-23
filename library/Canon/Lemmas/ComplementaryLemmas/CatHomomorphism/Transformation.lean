/-
Symmetric monoidal transformations between strict homomorphisms to the bicategory of categories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricWhiskering
import Canon.Lemmas.ComplementaryLemmas.CatHomomorphism.Strict

/-!
# Strict transformations between strict homomorphisms to categories

Let `H₁`, `H₂` be strict symmetric monoidal homomorphisms to the cartesian bicategory of
categories.  Functors `t a : H₁ a ⥤ H₂ a` that commute on the nose with the functors `H₁ f`,
`H₂ f`, with the tensor comparisons and with the unit comparisons are a symmetric monoidal
transformation.

* `ComplementaryLemmas.CatHomomorphism.transformation`: the transformation of such functors.
* `ComplementaryLemmas.CatHomomorphism.IsStrictTransformation`: the transformations whose cells have
  identity components.
-/

universe w₂ v₂ u₂ w₁ v₁ u₁ v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace ComplementaryLemmas.CatHomomorphism

open CatCartesian TensorComparison

variable {M : SymMonBicat.{w₁, v₁, u₁}}
  {H₁ H₂ : SymmetricMonoidalHomomorphism M symMonBicat.{v, u}} [IsStrictHom H₁] [IsStrictHom H₂]

section Axioms

variable (θ : Pseudofunctor.StrongTrans H₁.toPseudofunctor H₂.toPseudofunctor)
  [∀ {a b : M.carrier} (f : a ⟶ b), Cat.Hom₂.IsEqToHom (θ.naturality f).hom]
  (q : ∀ A B, TensorModCell H₁.χ.hom H₂.χ.hom θ A B)
  [∀ A B, Cat.Hom₂.IsEqToHom (q A B).hom]
  (e : UnitModCell H₁.ι.hom H₂.ι.hom θ) [Cat.Hom₂.IsEqToHom e.hom]

/-- The tensor modification with its tensor product split has identity components. -/
instance (A B : M.carrier) : Cat.Hom₂.IsEqToHom (splitTensorMod θ q A B).hom := by
  unfold splitTensorMod
  infer_instance

/-- A tensor modification with identity components is natural. -/
theorem tensorModNatural : TensorModNatural θ q :=
  fun _ _ => Cat.Hom₂.eq_of_isEqToHom _ _

/-- The axiom (BTA1) holds for cells with identity components. -/
theorem braidingCompatible : BraidingCompatible θ q H₁.u H₂.u :=
  fun _ _ => Cat.Hom₂.eq_of_isEqToHom _ _

set_option synthInstance.maxHeartbeats 400000

/-- The axiom (MBTA1) holds for cells with identity components. -/
theorem mbta1 : MBTA1 θ q H₁.ω H₂.ω := by
  intro A B C
  unfold mbta1a mbta1b
  exact Cat.Hom₂.eq_of_isEqToHom _ _

/-- The axiom (MBTA2) holds for cells with identity components. -/
theorem mbta2 : MBTA2 θ q e H₁.γ H₂.γ := by
  intro A
  unfold mbta2a mbta2b
  exact Cat.Hom₂.eq_of_isEqToHom _ _

/-- The axiom (MBTA3) holds for cells with identity components. -/
theorem mbta3 : MBTA3 θ q e H₁.δ H₂.δ := by
  intro A
  unfold mbta3a mbta3b
  exact Cat.Hom₂.eq_of_isEqToHom _ _

end Axioms

/-- A symmetric monoidal transformation between strict homomorphisms to `Cat` is *strict* if its
naturality cells and its tensor and unit constraints have identity components. -/
class IsStrictTransformation (θ : SymmetricMonoidalTransformation H₁ H₂) : Prop where
  naturality {a b : M.carrier} (f : a ⟶ b) : Cat.Hom₂.IsEqToHom (θ.naturality f).hom
  tensorMod (a b : M.carrier) : Cat.Hom₂.IsEqToHom (θ.tensorMod a b).hom
  unitMod : Cat.Hom₂.IsEqToHom θ.unitMod.hom

section Cells

variable (θ : SymmetricMonoidalTransformation H₁ H₂) [h : IsStrictTransformation θ]

/-- The naturality cells of a strict transformation have identity components. -/
instance {a b : M.carrier} (f : a ⟶ b) : Cat.Hom₂.IsEqToHom (θ.naturality f).hom :=
  h.naturality f

/-- The tensor constraint of a strict transformation has identity components. -/
instance (a b : M.carrier) : Cat.Hom₂.IsEqToHom (θ.tensorMod a b).hom :=
  h.tensorMod a b

/-- The unit constraint of a strict transformation has identity components. -/
instance : Cat.Hom₂.IsEqToHom θ.unitMod.hom :=
  h.unitMod

end Cells

section Construction

variable (t : ∀ a : M.carrier, H₁.obj a ⟶ H₂.obj a)
  (ht : ∀ {a b : M.carrier} (f : a ⟶ b), H₁.map f ≫ t b = t a ≫ H₂.map f)
  (tensor : ∀ a b : M.carrier, prodMap (t a) (t b) ≫ H₂.χ.hom.app (a, b) =
    H₁.χ.hom.app (a, b) ≫ t (M.monoidal.tensorObj a b))
  (unit : H₁.ι.hom ≫ t M.monoidal.tensorUnit.unit = H₂.ι.hom)

/-- The transformation of functors `t a` that commute with the functors `H₁ f` and `H₂ f`. -/
@[simps]
def strongTrans : Pseudofunctor.StrongTrans H₁.toPseudofunctor H₂.toPseudofunctor where
  app := t
  naturality f := eqToIso (ht f)
  naturality_naturality _ := Cat.Hom₂.eq_of_isEqToHom _ _
  naturality_id _ := Cat.Hom₂.eq_of_isEqToHom _ _
  naturality_comp _ _ := Cat.Hom₂.eq_of_isEqToHom _ _

/-- The symmetric monoidal transformation of functors `t a : H₁ a ⥤ H₂ a` that commute with the
functors `H₁ f`, `H₂ f` and with the tensor and unit comparisons. -/
def transformation : SymmetricMonoidalTransformation H₁ H₂ :=
  have {a b : M.carrier} (f : a ⟶ b) :
      Cat.Hom₂.IsEqToHom ((strongTrans t ht).naturality f).hom := .eqToIso_hom _
  let q (a b : M.carrier) : TensorModCell H₁.χ.hom H₂.χ.hom (strongTrans t ht) a b :=
    eqToIso (tensor a b)
  let e : UnitModCell H₁.ι.hom H₂.ι.hom (strongTrans t ht) := eqToIso unit
  have (a b : M.carrier) : Cat.Hom₂.IsEqToHom (q a b).hom := .eqToIso_hom _
  have : Cat.Hom₂.IsEqToHom e.hom := .eqToIso_hom _
  { toStrongTrans := strongTrans t ht
    tensorMod := q
    tensorMod_naturality := tensorModNatural _ q
    unitMod := e
    mbta1 := mbta1 _ q
    mbta2 := mbta2 _ q e
    mbta3 := mbta3 _ q e
    bta1 := braidingCompatible _ q }

/-- The transformation of functors that commute with all structure is strict. -/
instance isStrictTransformation_transformation :
    IsStrictTransformation (transformation t ht tensor unit) where
  naturality _ := Cat.Hom₂.IsEqToHom.eqToIso_hom _
  tensorMod _ _ := Cat.Hom₂.IsEqToHom.eqToIso_hom _
  unitMod := Cat.Hom₂.IsEqToHom.eqToIso_hom _

end Construction

section Whiskering

variable {N : SymMonBicat.{w₂, v₂, u₂}} {G G' : SymmetricMonoidalHomomorphism N M}
  (θ : SymmetricMonoidalTransformation G G')
  (K : SymmetricMonoidalHomomorphism M symMonBicat.{v, u}) [IsStrictHom K]

set_option synthInstance.maxHeartbeats 400000 in
/-- The whiskering of a symmetric monoidal transformation with a strict homomorphism after it is
strict. -/
instance : IsStrictTransformation (θ.postWhisker K) where
  naturality f := by
    change Cat.Hom₂.IsEqToHom ((Pseudofunctor.StrongTrans.postWhisker θ.toStrongTrans
      K.toPseudofunctor).naturality f).hom
    unfold Pseudofunctor.StrongTrans.postWhisker
    infer_instance
  tensorMod a b := by
    change Cat.Hom₂.IsEqToHom ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorComparisonNat K.χ.hom (θ.app a) (θ.app b)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (K.mapSquare (θ.tensorMod a b)) ≪≫ (α_ _ _ _).symm).hom
    infer_instance
  unitMod := by
    change Cat.Hom₂.IsEqToHom (α_ _ _ _ ≪≫
      whiskerLeftIso _ ((K.mapComp _ _).symm ≪≫ K.map₂Iso θ.unitMod)).hom
    infer_instance

end Whiskering

/-! ### Modifications -/

/-- Two pastings `η ≫ e'` and `e ≫ θ` of 2-cells of `Cat`, where `e` and `e'` have identity
components, are equal if `η` and `θ` have the same components. -/
theorem comp_eq_comp_of_heq {C D : Cat.{v, u}} {F G G' K : C ⟶ D} (η : F ⟶ G) (e' : G ⟶ K)
    (e : F ⟶ G') (θ : G' ⟶ K) [he' : e'.IsEqToHom] [he : e.IsEqToHom]
    (h : ∀ x, HEq (η.toNatTrans.app x) (θ.toNatTrans.app x)) : η ≫ e' = e ≫ θ := by
  apply Cat.Hom₂.ext
  ext x
  obtain ⟨h₁, h₂⟩ := he'.exists_eq x
  obtain ⟨h₃, h₄⟩ := he.exists_eq x
  rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, h₂, h₄]
  exact eq_of_heq ((comp_eqToHom_heq _ _).trans ((h x).trans (eqToHom_comp_heq _ _).symm))

/-- The modification between two strict transformations `θ`, `θ'` of natural transformations
`m a : θ a ⟶ θ' a` that are compatible with the functors `H₁ f`, `H₂ f` and with the tensor and
unit comparisons. -/
def modification (θ θ' : SymmetricMonoidalTransformation H₁ H₂) [IsStrictTransformation θ]
    [IsStrictTransformation θ'] (m : ∀ a : M.carrier, θ.app a ⟶ θ'.app a)
    (nat : ∀ {a b : M.carrier} (f : a ⟶ b) (x : H₁.obj a),
      HEq ((m b).toNatTrans.app ((H₁.map f).toFunctor.obj x))
        ((H₂.map f).toFunctor.map ((m a).toNatTrans.app x)))
    (tensor : ∀ (a b : M.carrier) (x : H₁.obj a) (y : H₁.obj b),
      HEq ((H₂.χ.hom.app (a, b)).toFunctor.map
          ((m a).toNatTrans.app x ×ₘ (m b).toNatTrans.app y))
        ((m (M.monoidal.tensorObj a b)).toNatTrans.app
          ((H₁.χ.hom.app (a, b)).toFunctor.obj (x, y))))
    (unit : Cat.Hom₂.IsEqToHom (H₁.ι.hom ◁ m M.monoidal.tensorUnit.unit)) :
    θ.Modification θ' where
  app := m
  naturality f := comp_eq_comp_of_heq _ _ _ _ (nat f)
  tensor_comm a b := comp_eq_comp_of_heq _ _ _ _ fun x => tensor a b x.1 x.2
  unit_comm := Cat.Hom₂.eq_of_isEqToHom _ _

end ComplementaryLemmas.CatHomomorphism
