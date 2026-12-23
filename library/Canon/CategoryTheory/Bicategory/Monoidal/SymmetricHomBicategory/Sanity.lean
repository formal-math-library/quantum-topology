/-
Tests for the bicategory of symmetric monoidal homomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomBicategory
import Canon.Lemmas.Bicategory.ChaoticShift
import Canon.Lemmas.Bicategory.DeloopFourComposite
import Canon.Lemmas.Bicategory.IdentitySymmetricHomomorphism
import Canon.Lemmas.Bicategory.IdentityTransformation
import Canon.Lemmas.Bicategory.LocallyDiscreteSymMon
import Canon.Lemmas.Bicategory.ProductModelSign
import Canon.Lemmas.Bicategory.ThinSymmetricBundle

/-!
# Tests for `SymBicat(M, M′)`

* Closure, over arbitrary `M`, `M′` with no strictness or commutativity assumed: the identity
  transformation data of every symmetric monoidal homomorphism and the pasted data of the
  composite of any two symmetric monoidal transformations satisfy (MBTA1)–(MBTA3)
  (`idMTD_isMonoidalTransformation`, `compMTD_isMonoidalTransformation`), so `SymBicat(M, M′)`
  is a bicategory for every pair.
* The composite of transformations: components `θ_a ≫ θ'_a`, the pasted tensor and unit
  constraints; in the double delooping of `ℤ/4` the tensor constraints add.
* The tensor constraints of both factors enter the composite, and the unit constraints do not
  determine them: in the bicategory of integers with multiplied values the transformation with
  unit constraint `1` and tensor constraint `(-1) ^ (a * b)`, composed with the identity
  transformation, keeps the sign, and composed with itself it has tensor constraint `1`.
* The 2-morphisms are monoidal: in the double delooping of `ℤ/4` a 2-morphism between the
  transformations with tensor constraints `q` and `q'` has the value `q - q'`, and there is
  exactly one, while the underlying transformations have four modifications.
* The bicategory: identities, composites, whiskerings, associator and unitors are computed
  componentwise in `M′`, so that evaluation at an object of `M` is a homomorphism
  `SymBicat(M, M′) → M′` with identity constraints (`evalAt`).
* Direction of 1-morphisms: in `SymBicat(thin ℕ, thin ℕ)` there is a 1-morphism from the
  identity to doubling and none from doubling to the identity.
* For monoidal natural transformations `τ`, `τ'` of braided functors, the composite of their
  transformations is isomorphic, in `SymBicat`, to the transformation of `τ ≫ τ'`.
* The order of composition, on transformations that do not commute: for the functor
  `X ↦ (A → X)` of types and the transformations that precompose with maps `f`, `f' : A → A`,
  the composite precomposes with `f` first; for the two constant maps of `Bool` the two orders
  give different composites.
* The composite keeps exactly its two factors: in a bicategory whose identity 1-cells are not
  strictly neutral (the chaotic bicategory of `x ⋆ y = x + y + 1` on the natural numbers) the
  composite of the identity transformation with itself has the component `𝟙 ≫ 𝟙`, the 1-cell
  `0 ⋆ 0 = 1`.
-/

namespace CategoryTheory.Bicategory.SymmetricHomBicategorySanity

universe v₁ u₁ v₂ u₂ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅

open CategoryTheory Bicategory DeloopFour
open scoped Pseudofunctor.StrongTrans

section Closed

variable {M : SymMonBicat.{w₄, v₄, u₄}} {M' : SymMonBicat.{w₅, v₅, u₅}}

/-- Over arbitrary symmetric monoidal bicategories, with no strictness or commutativity
assumed, the identity transformation data of every symmetric monoidal homomorphism satisfy the
axioms (MBTA1)–(MBTA3); they are the data of the identity 1-morphism of `SymBicat(M, M′)`. -/
theorem idMTD_isMonoidalTransformation (H : SymmetricMonoidalHomomorphism M M') :
    (SymBicatGeneral.idMTD H.toMonoidalHomomorphismData).IsMonoidalTransformation ∧
      (𝟙 H : H ⟶ H).toMonoidalTransformationData =
        SymBicatGeneral.idMTD H.toMonoidalHomomorphismData :=
  ⟨SymBicatGeneral.isMonoidalTransformation_idMTD _, rfl⟩

/-- Over arbitrary symmetric monoidal bicategories the pasted data of the composite of two
symmetric monoidal transformations satisfy the axioms (MBTA1)–(MBTA3) again; they are the data
of the composite 1-morphism of `SymBicat(M, M′)`. -/
theorem compMTD_isMonoidalTransformation {H₁ H₂ H₃ : SymmetricMonoidalHomomorphism M M'}
    (θ : SymmetricMonoidalTransformation H₁ H₂) (θ' : SymmetricMonoidalTransformation H₂ H₃) :
    (SymBicatGeneral.compMTD θ.toMonoidalTransformationData
        θ'.toMonoidalTransformationData).IsMonoidalTransformation ∧
      (θ.vcomp θ').toMonoidalTransformationData =
        SymBicatGeneral.compMTD θ.toMonoidalTransformationData
          θ'.toMonoidalTransformationData :=
  ⟨⟨(θ.vcomp θ').mbta1, (θ.vcomp θ').mbta2, (θ.vcomp θ').mbta3⟩, rfl⟩

end Closed

section Composite

open SymBicatGeneral

variable {M : SymMonBicat.{w₄, v₄, u₄}} {M' : SymMonBicat.{w₅, v₅, u₅}}
  {H₁ H₂ H₃ : SymmetricMonoidalHomomorphism M M'}
  (θ : SymmetricMonoidalTransformation H₁ H₂) (θ' : SymmetricMonoidalTransformation H₂ H₃)

/-- The components of the composite: first `θ`, then `θ'`. -/
theorem vcomp_app (a : M.carrier) :
    (SymmetricMonoidalTransformation.vcomp θ θ').app a = θ.app a ≫ θ'.app a :=
  rfl

/-- The underlying transformation of the composite is the composite of the underlying
transformations. -/
theorem vcomp_toStrongTrans :
    (SymmetricMonoidalTransformation.vcomp θ θ').toStrongTrans =
      Pseudofunctor.StrongTrans.vcomp θ.toStrongTrans θ'.toStrongTrans :=
  rfl

/-- The tensor constraint of the composite is pasted from the tensorator and the tensor
constraints of `θ'` and `θ` (Figure 2.16 of the source). -/
theorem vcomp_tensorMod (a b : M.carrier) :
    (SymmetricMonoidalTransformation.vcomp θ θ').tensorMod a b =
      MonoidalTransformationData.compTensorMod θ.toMonoidalTransformationData
        θ'.toMonoidalTransformationData a b :=
  rfl

/-- The unit constraint of the composite is pasted from the unit constraints of `θ` and `θ'`
(Figure 2.17 of the source). -/
theorem vcomp_unitMod :
    (SymmetricMonoidalTransformation.vcomp θ θ').unitMod =
      MonoidalTransformationData.compUnitMod θ.toMonoidalTransformationData
        θ'.toMonoidalTransformationData :=
  rfl

/-- The tensor constraint of the composite, written out: the inverse tensorator, the tensor
constraint of `θ'` and the tensor constraint of `θ`, in this order. -/
theorem vcomp_tensorMod_hom (a b : M.carrier) :
    ((SymmetricMonoidalTransformation.vcomp θ θ').tensorMod a b).hom =
      (tensorator M'.monoidal.tensor (θ.app a) (θ'.app a) (θ.app b) (θ'.app b)).inv ▷
          H₃.χ.hom.app (a, b) ≫ (α_ _ _ _).hom ≫
        M'.monoidal.tensorHom (θ.app a) (θ.app b) ◁ (θ'.tensorMod a b).hom ≫ (α_ _ _ _).inv ≫
        (θ.tensorMod a b).hom ▷ θ'.app (M.monoidal.tensorObj a b) ≫ (α_ _ _ _).hom :=
  rfl

/-- The unit constraint of the composite, written out: the unit constraint of `θ`, then that
of `θ'`. -/
theorem vcomp_unitMod_hom :
    (SymmetricMonoidalTransformation.vcomp θ θ').unitMod.hom =
      (α_ _ _ _).inv ≫ θ.unitMod.hom ▷ θ'.app M.monoidal.tensorUnit.unit ≫ θ'.unitMod.hom :=
  rfl

end Composite

section Deloop

/-- In the double delooping of `ℤ/4` the tensor constraints of composable transformations add:
the composite of `symTrans … q` and `symTrans … q'` has tensor constraint `q + q'`. -/
theorem vcomp_symTrans_tensorMod_val (p m y p' m' y' k g g' g'' q q' : ZMod 4) :
    val ((SymmetricMonoidalTransformation.vcomp (symTrans p m y p' m' y' k g g' q)
      (symTrans p m y p' m' y' k g' g'' q')).tensorMod pt pt).hom = q + q' := by
  show (0 : ZMod 4) + (0 + (q' + (0 + (q + 0)))) = q + q'
  ring

/-- The unit constraints add as well: the composite has unit constraint
`(q + g' - g) + (q' + g'' - g')`. -/
theorem vcomp_symTrans_unitMod_val (p m y p' m' y' k g g' g'' q q' : ZMod 4) :
    val (SymmetricMonoidalTransformation.vcomp (symTrans p m y p' m' y' k g g' q)
      (symTrans p m y p' m' y' k g' g'' q')).unitMod.hom = q + q' + g'' - g := by
  show (0 : ZMod 4) + ((q + g' - g) + (q' + g'' - g')) = q + q' + g'' - g
  ring

/-- Every symmetric monoidal modification from the composite of `symTrans … q` and
`symTrans … q'` to `symTrans … q''` has the value `q + q' - q''`: the composite has the tensor
constraint of `symTrans … (q + q')`. -/
theorem modification_vcomp_symTrans_val (p m y p' m' y' k g g' g'' q q' q'' : ZMod 4)
    (μ : (SymmetricMonoidalTransformation.vcomp (symTrans p m y p' m' y' k g g' q)
        (symTrans p m y p' m' y' k g' g'' q')).Modification
      (symTrans p m y p' m' y' k g g'' q'')) :
    val (μ.app pt) = q + q' - q'' :=
  (monoidalModification_val μ.toMonoidalModification).trans
    (congrArg (· - q'') (vcomp_symTrans_tensorMod_val p m y p' m' y' k g g' g'' q q'))

/-- The identity transformation of `symHom` has tensor constraint `0` and unit constraint
`0`. -/
theorem id_symHom_cells (p m y p' m' y' k g : ZMod 4) :
    val ((SymmetricMonoidalTransformation.id (symHom p m y p' m' y' k g)).tensorMod pt pt).hom =
        0 ∧
      val (SymmetricMonoidalTransformation.id (symHom p m y p' m' y' k g)).unitMod.hom = 0 :=
  ⟨idMTD_tensorMod_val k (k * p - p') g (k * p - p' - k * m + m' - g),
    idMTD_unitMod_val k (k * p - p') g (k * p - p' - k * m + m' - g)⟩

/-- The 2-morphisms of `SymBicat(M, M′)` are the symmetric monoidal modifications, not all the
modifications of the underlying transformations. In the double delooping of `ℤ/4` a
modification between two transformations `symTrans … q` and `symTrans … q'` is an element of
`ℤ/4`; a 2-morphism between them, from the 1-morphism with tensor constraint `q` to the one
with tensor constraint `q'`, has the value `q - q'`. -/
theorem hom₂_symTrans_val (p m y p' m' y' k g g' q q' : ZMod 4)
    (μ : (show symHom p m y p' m' y' k g ⟶ symHom p m y p' m' y' k g' from
        symTrans p m y p' m' y' k g g' q) ⟶ symTrans p m y p' m' y' k g g' q') :
    val (μ.app pt) = q - q' :=
  monoidalModification_symTrans_val p m y p' m' y' k g g' q q' μ.toMonoidalModification

/-- There is such a 2-morphism for all `q`, `q'`. -/
theorem nonempty_hom₂_symTrans (p m y p' m' y' k g g' q q' : ZMod 4) :
    Nonempty ((show symHom p m y p' m' y' k g ⟶ symHom p m y p' m' y' k g' from
      symTrans p m y p' m' y' k g g' q) ⟶ symTrans p m y p' m' y' k g g' q') :=
  ⟨.ofMonoidalModification (symMod p m y p' m' y' k g g' q q')⟩

/-- There is only one: of the four modifications between the underlying transformations of
`symTrans … q` and `symTrans … q'`, the elements of `ℤ/4`, one is a 2-morphism of
`SymBicat`. -/
theorem subsingleton_hom₂_symTrans (p m y p' m' y' k g g' q q' : ZMod 4) :
    Subsingleton ((show symHom p m y p' m' y' k g ⟶ symHom p m y p' m' y' k g' from
      symTrans p m y p' m' y' k g g' q) ⟶ symTrans p m y p' m' y' k g g' q') :=
  ⟨fun μ μ' => SymMonBicat.modification_ext fun _ =>
    (hom₂_symTrans_val p m y p' m' y' k g g' q q' μ).trans
      (hom₂_symTrans_val p m y p' m' y' k g g' q q' μ').symm⟩

end Deloop

section Sign

open ProductModel

/-- In the bicategory of integers with multiplied values let `σ` be the transformation with unit
constraint `1` and tensor constraint `(-1) ^ (a * b)`. Followed by the identity transformation
`σ` keeps this tensor constraint; followed by itself the signs cancel. All these composites
have the same underlying transformation and the unit constraint `1`. -/
theorem vcomp_signTrans_tensorMod_val (A B : PModel) :
    val ((SymmetricMonoidalTransformation.vcomp signTrans idTrans).tensorMod A B).hom =
        parity A.n B.n ∧
      val ((SymmetricMonoidalTransformation.vcomp signTrans signTrans).tensorMod A B).hom = 1 := by
  refine ⟨?_, ?_⟩
  · show (1 : ℤ) * (1 * (1 * (1 * (parity A.n B.n * 1)))) = parity A.n B.n
    simp
  · show (1 : ℤ) * (1 * (parity A.n B.n * (1 * (parity A.n B.n * 1)))) = 1
    simp [parity_mul_self]

/-- The unit constraints of these composites are all `1`. -/
theorem vcomp_signTrans_unitMod_val :
    val (SymmetricMonoidalTransformation.vcomp signTrans idTrans).unitMod.hom = 1 ∧
      val (SymmetricMonoidalTransformation.vcomp signTrans signTrans).unitMod.hom = 1 :=
  ⟨rfl, rfl⟩

/-- Composition sees the tensor constraints and not only the underlying transformation and the
unit constraints: the two composites above are different 1-morphisms of `SymBicat`. -/
theorem vcomp_signTrans_ne :
    SymmetricMonoidalTransformation.vcomp signTrans idTrans ≠
      SymmetricMonoidalTransformation.vcomp signTrans signTrans := fun e => by
  have h₁ := (vcomp_signTrans_tensorMod_val ⟨1⟩ ⟨1⟩).1
  rw [e, (vcomp_signTrans_tensorMod_val ⟨1⟩ ⟨1⟩).2] at h₁
  exact absurd h₁ (by decide)

end Sign

section Bicategory

variable {M : SymMonBicat.{w₄, v₄, u₄}} {M' : SymMonBicat.{w₅, v₅, u₅}}
  {H₁ H₂ H₃ H₄ : SymmetricMonoidalHomomorphism M M'}

/-- The 1-morphisms of `SymBicat(M, M′)` are the symmetric monoidal transformations. -/
theorem hom_eq (H₁ H₂ : SymmetricMonoidalHomomorphism M M') :
    (H₁ ⟶ H₂) = SymmetricMonoidalTransformation H₁ H₂ :=
  rfl

/-- The identity 1-morphism has the identity 1-cells of `M′` as components. -/
theorem id_app (H : SymmetricMonoidalHomomorphism M M') (a : M.carrier) :
    (𝟙 H : H ⟶ H).app a = 𝟙 (H.obj a) :=
  rfl

/-- The identity 1-morphism of `SymBicat(M, M′)` is the identity transformation. -/
theorem id_eq_id (H : SymmetricMonoidalHomomorphism M M') :
    𝟙 H = SymmetricMonoidalTransformation.id H :=
  rfl

/-- `SymBicat(M, M)` has an object for every symmetric monoidal bicategory `M`, with nothing
strict or commutative assumed: the identity homomorphism. Its identity 1-morphism has the
identity 1-cells of `M` as components. -/
theorem id_idHom_app (M : SymMonBicat.{w₄, v₄, u₄}) (a : M.carrier) :
    (𝟙 (SymMonBicat.idHom M) : SymMonBicat.idHom M ⟶ SymMonBicat.idHom M).app a = 𝟙 a :=
  rfl

/-- The tensor constraint of the identity 1-morphism: the unit constraint of the tensor
product of `M′` and the unitors. -/
theorem id_tensorMod_hom (H : SymmetricMonoidalHomomorphism M M') (a b : M.carrier) :
    ((𝟙 H : H ⟶ H).tensorMod a b).hom =
      (M'.monoidal.tensorIdIso (H.obj a) (H.obj b)).hom ▷ H.χ.hom.app (a, b) ≫ (λ_ _).hom ≫
        (ρ_ _).inv :=
  rfl

/-- The composite of 1-morphisms is the composite of transformations. -/
theorem comp_eq (θ : SymmetricMonoidalTransformation H₁ H₂)
    (θ' : SymmetricMonoidalTransformation H₂ H₃) :
    (show H₁ ⟶ H₂ from θ) ≫ (show H₂ ⟶ H₃ from θ') =
      SymmetricMonoidalTransformation.vcomp θ θ' :=
  rfl

/-- The components of a composite 1-morphism: first `θ`, then `θ'`. -/
theorem comp_app (θ : H₁ ⟶ H₂) (θ' : H₂ ⟶ H₃) (a : M.carrier) :
    (θ ≫ θ').app a = θ.app a ≫ θ'.app a :=
  rfl

/-- The 2-morphisms of `SymBicat(M, M′)` are the symmetric monoidal modifications. -/
theorem hom₂_eq (θ θ' : H₁ ⟶ H₂) : (θ ⟶ θ') = θ.Modification θ' :=
  rfl

/-- The identity 2-morphism has identity components. -/
theorem id₂_app (θ : H₁ ⟶ H₂) (a : M.carrier) : (𝟙 θ : θ ⟶ θ).app a = 𝟙 (θ.app a) :=
  rfl

/-- Vertical composition of 2-morphisms is componentwise. -/
theorem comp₂_app {θ θ' θ'' : H₁ ⟶ H₂} (μ : θ ⟶ θ') (μ' : θ' ⟶ θ'') (a : M.carrier) :
    (μ ≫ μ').app a = μ.app a ≫ μ'.app a :=
  rfl

/-- Left whiskering is componentwise. -/
theorem whiskerLeft_app (θ : H₁ ⟶ H₂) {θ' θ'' : H₂ ⟶ H₃} (μ : θ' ⟶ θ'') (a : M.carrier) :
    (θ ◁ μ).app a = θ.app a ◁ μ.app a :=
  rfl

/-- Right whiskering is componentwise. -/
theorem whiskerRight_app {θ θ' : H₁ ⟶ H₂} (μ : θ ⟶ θ') (θ'' : H₂ ⟶ H₃) (a : M.carrier) :
    (μ ▷ θ'').app a = μ.app a ▷ θ''.app a :=
  rfl

/-- The components of the associator are the associators of `M′`. -/
theorem associator_hom_app (θ : H₁ ⟶ H₂) (θ' : H₂ ⟶ H₃) (θ'' : H₃ ⟶ H₄) (a : M.carrier) :
    (α_ θ θ' θ'').hom.app a = (α_ (θ.app a) (θ'.app a) (θ''.app a)).hom :=
  rfl

/-- The components of the left unitor are the left unitors of `M′`. -/
theorem leftUnitor_hom_app (θ : H₁ ⟶ H₂) (a : M.carrier) :
    (λ_ θ).hom.app a = (λ_ (θ.app a)).hom :=
  rfl

/-- The components of the right unitor are the right unitors of `M′`. -/
theorem rightUnitor_hom_app (θ : H₁ ⟶ H₂) (a : M.carrier) :
    (ρ_ θ).hom.app a = (ρ_ (θ.app a)).hom :=
  rfl

/-- Evaluation at an object `a` of `M`: the homomorphism `SymBicat(M, M′) → M′` which sends a
homomorphism, a transformation and a modification to their values and components at `a`, with
identity constraints. -/
def evalAt (a : M.carrier) : Pseudofunctor (SymmetricMonoidalHomomorphism M M') M'.carrier where
  obj H := H.obj a
  map θ := θ.app a
  map₂ μ := μ.app a
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left θ _ _ μ :=
    (whiskerLeft_app θ μ a).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right μ θ :=
    (whiskerRight_app μ θ a).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator θ θ' θ'' :=
    (associator_hom_app θ θ' θ'' a).trans
      (show (α_ (θ.app a) (θ'.app a) (θ''.app a)).hom =
        𝟙 ((θ.app a ≫ θ'.app a) ≫ θ''.app a) ≫ 𝟙 (θ.app a ≫ θ'.app a) ▷ θ''.app a ≫
          (α_ (θ.app a) (θ'.app a) (θ''.app a)).hom ≫ θ.app a ◁ 𝟙 (θ'.app a ≫ θ''.app a) ≫
          𝟙 (θ.app a ≫ θ'.app a ≫ θ''.app a) by simp)
  map₂_left_unitor θ :=
    (leftUnitor_hom_app θ a).trans
      (show (λ_ (θ.app a)).hom =
        𝟙 (𝟙 (_ : M'.carrier) ≫ θ.app a) ≫ 𝟙 (𝟙 _) ▷ θ.app a ≫ (λ_ (θ.app a)).hom by simp)
  map₂_right_unitor θ :=
    (rightUnitor_hom_app θ a).trans
      (show (ρ_ (θ.app a)).hom =
        𝟙 (θ.app a ≫ 𝟙 (_ : M'.carrier)) ≫ θ.app a ◁ 𝟙 (𝟙 _) ≫ (ρ_ (θ.app a)).hom by simp)

/-- `evalAt` on 1-morphisms: the component at `a`. -/
theorem evalAt_map (a : M.carrier) (θ : H₁ ⟶ H₂) :
    (evalAt (M := M) (M' := M') a).map θ = θ.app a :=
  rfl

end Bicategory

section Thin

/-- Direction of 1-morphisms: in `SymBicat(thin ℕ, thin ℕ)` there is a 1-morphism from the
homomorphism of the identity of `ℕ` to that of doubling, since `n ≤ n + n`. -/
theorem nonempty_hom_id_double :
    Nonempty (ThinModel.symHom (OrderAddMonoidHom.id ℕ) ⟶ ThinModel.symHom ThinModel.double) :=
  (ThinModel.nonempty_symTrans_iff _ _).2 fun a => Nat.le_add_right a a

/-- There is no 1-morphism from doubling to the identity. -/
theorem not_nonempty_hom_double_id :
    ¬ Nonempty (ThinModel.symHom ThinModel.double ⟶ ThinModel.symHom (OrderAddMonoidHom.id ℕ)) :=
  ThinModel.not_nonempty_symTrans_double_id

/-- In `SymBicat(thin P, thin Q)` there is a 1-morphism from the homomorphism of `f` to that
of `g` exactly when `f ≤ g` pointwise. -/
theorem nonempty_hom_thin_iff {P Q : Type u₁} [AddCommMonoid P] [PartialOrder P]
    [IsOrderedAddMonoid P] [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q]
    (f g : P →+o Q) :
    Nonempty (ThinModel.symHom f ⟶ ThinModel.symHom g) ↔ ∀ a, f a ≤ g a :=
  ThinModel.nonempty_symTrans_iff f g

end Thin

section LocallyDiscrete

open MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  {F G K : C ⥤ D} [F.Braided] [G.Braided] [K.Braided]

/-- In `SymBicat` of the locally discrete bicategories of two symmetric monoidal categories,
the composite of the transformations of two monoidal natural transformations `τ`, `τ'` has
the components of `τ ≫ τ'`. -/
theorem vcomp_symmetricMonoidalTransformation_app (τ : F ⟶ G) (τ' : G ⟶ K)
    [NatTrans.IsMonoidal τ] [NatTrans.IsMonoidal τ'] (X : C) :
    ((SymmetricMonoidalTransformation.vcomp
      (LocallyDiscrete.symmetricMonoidalTransformation τ)
      (LocallyDiscrete.symmetricMonoidalTransformation τ')).app ⟨X⟩).as = (τ ≫ τ').app X :=
  rfl

/-- The composite of the transformations of `τ` and `τ'` and the transformation of `τ ≫ τ'`
are isomorphic 1-morphisms of `SymBicat`: there are symmetric monoidal modifications in both
directions, and any two parallel modifications are equal. -/
theorem nonempty_modification_vcomp (τ : F ⟶ G) (τ' : G ⟶ K)
    [NatTrans.IsMonoidal τ] [NatTrans.IsMonoidal τ'] :
    Nonempty ((SymmetricMonoidalTransformation.vcomp
        (LocallyDiscrete.symmetricMonoidalTransformation τ)
        (LocallyDiscrete.symmetricMonoidalTransformation τ')).Modification
      (LocallyDiscrete.symmetricMonoidalTransformation (τ ≫ τ'))) :=
  ⟨{ app := fun _ => 𝟙 _
     naturality := fun _ => (LocallyDiscrete.subsingleton2Hom (C := D) _ _).elim _ _
     tensor_comm := fun _ _ => (LocallyDiscrete.subsingleton2Hom (C := D) _ _).elim _ _
     unit_comm := (LocallyDiscrete.subsingleton2Hom (C := D) _ _).elim _ _ }⟩

end LocallyDiscrete

section Order

attribute [local instance] Functor.Braided.ofChosenFiniteProducts

/-- The order of composition. For a type `A` the functor `X ↦ (A → X)` of types preserves
products, and precomposition with a map `f : A → A` is a monoidal natural transformation of it.
The composite of the transformations of `f` and of `f'` precomposes with `f` first and then
with `f'`: its component at `X` sends `g : A → X` to `g ∘ f ∘ f'`. -/
theorem vcomp_coyoneda_app {A : Type u₁} (f f' : A ⟶ A) (X : Type u₁) (g : A ⟶ X) :
    ((SymmetricMonoidalTransformation.vcomp
        (LocallyDiscrete.symmetricMonoidalTransformation (coyoneda.map f.op))
        (LocallyDiscrete.symmetricMonoidalTransformation (coyoneda.map f'.op))).app ⟨X⟩).as g =
      f' ≫ f ≫ g :=
  rfl

/-- The composite depends on the order of its factors. For `A = Bool` and the precompositions
with the constant maps `true` and `false`, the composite in this order sends the identity of
`Bool` to the constant map `true`, and the composite in the other order sends it to the
constant map `false`. -/
theorem vcomp_coyoneda_const_app :
    ((SymmetricMonoidalTransformation.vcomp
          (LocallyDiscrete.symmetricMonoidalTransformation
            (coyoneda.map (↾fun _ : Bool => true).op))
          (LocallyDiscrete.symmetricMonoidalTransformation
            (coyoneda.map (↾fun _ : Bool => false).op))).app ⟨Bool⟩).as (𝟙 Bool) =
        (↾fun _ => true) ∧
      ((SymmetricMonoidalTransformation.vcomp
          (LocallyDiscrete.symmetricMonoidalTransformation
            (coyoneda.map (↾fun _ : Bool => false).op))
          (LocallyDiscrete.symmetricMonoidalTransformation
            (coyoneda.map (↾fun _ : Bool => true).op))).app ⟨Bool⟩).as (𝟙 Bool) =
        (↾fun _ => false) := by
  rw [vcomp_coyoneda_app, vcomp_coyoneda_app]
  exact ⟨rfl, rfl⟩

end Order

section NonStrict

open ChaoticSymmetric

/-- The composite keeps exactly its two factors. In the chaotic bicategory of the natural
numbers under `x ⋆ y = x + y + 1` the identity 1-cell is `0` and is not neutral. There the
identity transformation of the identity homomorphism, composed with itself, has the component
`𝟙 ≫ 𝟙`, the 1-cell `0 ⋆ 0 = 1`: no further identity 1-cell enters the composite. -/
theorem vcomp_id_id_app_shift :
    (elt ((SymmetricMonoidalTransformation.vcomp
        (SymmetricMonoidalTransformation.id (SymMonBicat.idHom shiftSym))
        (SymmetricMonoidalTransformation.id (SymMonBicat.idHom shiftSym))).app
      (MonoidalSingleObj.star (ChaoticMonoid ShiftNat)))).as = 1 :=
  rfl

end NonStrict

end CategoryTheory.Bicategory.SymmetricHomBicategorySanity
