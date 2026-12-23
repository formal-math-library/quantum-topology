/-
Tests for the natural transformation under a morphism of `Fun^{⊗,sym}(F, C)`.
-/
import Canon.CategoryTheory.Monoidal.Free.Presentation.Widening.ExampleFreeOnEmpty
import Canon.Lemmas.CategoryTheory.Monoidal.FreeSymmetric.Universal
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for `StrongBraidedFunctor.toNatTrans`

* Symmetric monoidal functors of `(Type, ×)`: the identity and the squaring functor `X ↦ X × X`.
  The diagonal, the first projection and the exchange of the two coordinates are morphisms of
  `Fun^{⊗,sym}(Type, Type)`; their components are computed, and the composite of the diagonal
  and the projection has identity components.
* The transformation under an identity is the identity, and under a composite the composite.
* A morphism is determined by its transformation, the transformation is monoidal (unit and
  tensor squares), and every monoidal transformation comes from exactly one morphism.
* The functors are strong: the unit and the tensor products go to isomorphic objects, by
  isomorphisms that fit the unit and tensor squares.
* Non-example: on the one-object category `B(ℕ, +)` the morphism `1` is a natural
  transformation of the identity functor, and not monoidal: no morphism of
  `Fun^{⊗,sym}` has it as component.
* Out of the free symmetric monoidal category on the empty set the component at the unit object
  is the only datum, and it is forced.
* Out of the free symmetric monoidal category on the two signs a morphism is the same as its
  components at the one-letter words `(+)` and `(−)`; the component at the word `(+, −)` is
  computed from them, and the component at the empty word is forced.
-/

namespace CategoryTheory.StrongBraidedFunctorSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

/-- The identity functor of `Type` as a symmetric monoidal functor: its unit and tensor
comparison maps are identities. -/
def idType : StrongBraidedFunctor Type Type :=
  ⟨{ toFunctor := 𝟭 Type }, show IsIso (𝟙 _) from inferInstance,
    fun _ _ => show IsIso (𝟙 _) from inferInstance⟩

/-- The squaring functor `X ↦ X × X` of `Type`. -/
def sqFunctor : Type ⥤ Type where
  obj X := X × X
  map f := ↾(Prod.map f f)

/-- The squaring functor is lax braided for the cartesian product: the unit comparison is
`* ↦ (*, *)` and the tensor comparison is `((x, x'), (y, y')) ↦ ((x, y), (x', y'))`. -/
instance : sqFunctor.LaxBraided where
  ε := ↾(fun _ => (PUnit.unit, PUnit.unit))
  μ X Y := ↾(fun p : (X × X) × (Y × Y) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))

/-- The squaring functor `X ↦ X × X` of `Type` as a symmetric monoidal functor: its comparison
maps are bijections. -/
def sq : StrongBraidedFunctor Type Type :=
  ⟨{ toFunctor := sqFunctor },
    (isIso_iff_bijective _).2 ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩,
    fun X Y => (isIso_iff_bijective _).2
      ⟨fun p q h => by
        obtain ⟨⟨a, b⟩, c, d⟩ := p
        obtain ⟨⟨a', b'⟩, c', d'⟩ := q
        have h' : ((a, c), (b, d)) = ((a', c'), (b', d')) := h
        simp only [Prod.mk.injEq] at h'
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h'
        rfl,
      fun p => ⟨((p.1.1, p.2.1), (p.1.2, p.2.2)), rfl⟩⟩⟩

/-- The diagonal `x ↦ (x, x)`, a monoidal transformation from the identity to squaring. -/
def diag : idType ⟶ sq :=
  let η : idType.obj.toFunctor ⟶ sq.obj.toFunctor := { app := fun X => ↾(fun x : X => (x, x)) }
  have : NatTrans.IsMonoidal η := ⟨rfl, fun _ _ => rfl⟩
  ObjectProperty.homMk (LaxBraidedFunctor.homMk η)

/-- The first projection `(x, y) ↦ x`, a monoidal transformation from squaring to the
identity. -/
def fstSq : sq ⟶ idType :=
  let η : sq.obj.toFunctor ⟶ idType.obj.toFunctor := { app := fun X => ↾(fun p : X × X => p.1) }
  have : NatTrans.IsMonoidal η := ⟨rfl, fun _ _ => rfl⟩
  ObjectProperty.homMk (LaxBraidedFunctor.homMk η)

/-- The exchange `(x, y) ↦ (y, x)`, a monoidal transformation from squaring to itself. -/
def swapSq : sq ⟶ sq :=
  let η : sq.obj.toFunctor ⟶ sq.obj.toFunctor := { app := fun X => ↾(fun p : X × X => (p.2, p.1)) }
  have : NatTrans.IsMonoidal η := ⟨rfl, fun _ _ => rfl⟩
  ObjectProperty.homMk (LaxBraidedFunctor.homMk η)

section Types

/-- The components of the diagonal: `x ↦ (x, x)`. -/
theorem natTrans_diag_apply (X : Type) (x : X) :
    ((StrongBraidedFunctor.toNatTrans diag).app X : X ⟶ X × X) x = (x, x) :=
  rfl

/-- The components of the exchange of coordinates on the squaring functor: `(x, y) ↦ (y, x)`,
which at `Bool` is not the identity. -/
theorem natTrans_swapSq_apply :
    ((StrongBraidedFunctor.toNatTrans swapSq).app Bool : Bool × Bool ⟶ Bool × Bool) (true, false) =
      (false, true) :=
  rfl

/-- The exchange is an endomorphism of the squaring functor whose transformation is not the
identity. -/
theorem natTrans_swapSq_ne_id :
    StrongBraidedFunctor.toNatTrans swapSq ≠ 𝟙 sq.obj.toFunctor := fun h => by
  have h' := congrArg (fun η : sq.obj.toFunctor ⟶ sq.obj.toFunctor =>
    (η.app Bool : Bool × Bool ⟶ Bool × Bool) (true, false)) h
  exact absurd (congrArg (fun p : Bool × Bool => p.1) h') (by decide)

/-- The transformation under a composite, computed: the diagonal followed by the first
projection has identity components. -/
theorem natTrans_diag_comp_fstSq_apply (X : Type) (x : X) :
    ((StrongBraidedFunctor.toNatTrans (diag ≫ fstSq)).app X : X ⟶ X) x = x :=
  rfl

/-- The other composite is not the identity: its component at `Bool` sends `(true, false)` to
`(true, true)`. -/
theorem natTrans_fstSq_comp_diag_apply :
    ((StrongBraidedFunctor.toNatTrans (fstSq ≫ diag)).app Bool : Bool × Bool ⟶ Bool × Bool)
      (true, false) = (true, true) :=
  rfl

/-- A monoidal transformation from the identity functor of `Type` to itself is the identity:
each point of `X` is the image of the point of `PUnit`. -/
theorem natTrans_app_apply_of_idType (θ : idType ⟶ idType) (X : Type) (x : X) :
    ((StrongBraidedFunctor.toNatTrans θ).app X : X ⟶ X) x = x := by
  have hn := (StrongBraidedFunctor.toNatTrans θ).naturality
    (↾(fun _ : PUnit => x) : (PUnit : Type) ⟶ X)
  exact congrArg (fun f : (PUnit : Type) ⟶ X => f PUnit.unit) hn

/-- The functors are strong at the unit, for `Type`: the image of the one-point type is in
bijection with the one-point type, by a bijection that the component at the one-point type
carries to the unit comparison of the target. -/
theorem exists_unit_iso_type (Φ Ψ : StrongBraidedFunctor Type Type) (θ : Φ ⟶ Ψ) :
    ∃ i : (PUnit : Type) ≅ Φ.obj.obj PUnit,
      i.hom ≫ (StrongBraidedFunctor.toNatTrans θ).app PUnit = ε Ψ.obj.toFunctor :=
  have := Φ.property.1
  ⟨asIso (ε Φ.obj.toFunctor), θ.hom.hom.isMonoidal.unit⟩

end Types

section General

universe v u v' u'

variable {F : Type u} [Category.{v} F] [MonoidalCategory F] [BraidedCategory F]
  {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [BraidedCategory C]
  {Φ Ψ Χ : StrongBraidedFunctor F C}

/-- The transformation under the identity morphism is the identity transformation. -/
theorem natTrans_id (Φ : StrongBraidedFunctor F C) :
    StrongBraidedFunctor.toNatTrans (𝟙 Φ) = 𝟙 Φ.obj.toFunctor :=
  rfl

/-- The components of the transformation under a composite are the composites of the
components. -/
theorem natTrans_comp_app (θ : Φ ⟶ Ψ) (θ' : Ψ ⟶ Χ) (X : F) :
    (StrongBraidedFunctor.toNatTrans (θ ≫ θ')).app X =
      (StrongBraidedFunctor.toNatTrans θ).app X ≫ (StrongBraidedFunctor.toNatTrans θ').app X :=
  rfl

/-- A morphism of `Fun^{⊗,sym}(F, C)` is determined by its natural transformation. -/
theorem natTrans_injective :
    Function.Injective (StrongBraidedFunctor.toNatTrans : (Φ ⟶ Ψ) → _) := fun θ θ' h => by
  ext X
  exact congrArg (fun η : Φ.obj.toFunctor ⟶ Ψ.obj.toFunctor => η.app X) h

/-- The transformation under a morphism is monoidal, unit square: it carries the unit
comparison of the source to that of the target. -/
theorem unit_comp_natTrans_app (θ : Φ ⟶ Ψ) :
    ε Φ.obj.toFunctor ≫ (StrongBraidedFunctor.toNatTrans θ).app (𝟙_ F) = ε Ψ.obj.toFunctor :=
  θ.hom.hom.isMonoidal.unit

/-- The transformation under a morphism is monoidal, tensor square. -/
theorem tensor_comp_natTrans_app (θ : Φ ⟶ Ψ) (X Y : F) :
    μ Φ.obj.toFunctor X Y ≫ (StrongBraidedFunctor.toNatTrans θ).app (X ⊗ Y) =
      ((StrongBraidedFunctor.toNatTrans θ).app X ⊗ₘ (StrongBraidedFunctor.toNatTrans θ).app Y) ≫
        μ Ψ.obj.toFunctor X Y :=
  θ.hom.hom.isMonoidal.tensor X Y

/-- The morphisms of `Fun^{⊗,sym}(F, C)` are exactly the monoidal natural transformations:
each one is the transformation under exactly one morphism. -/
theorem existsUnique_natTrans_eq (η : Φ.obj.toFunctor ⟶ Ψ.obj.toFunctor)
    (hη : NatTrans.IsMonoidal η) : ∃! θ : Φ ⟶ Ψ, StrongBraidedFunctor.toNatTrans θ = η :=
  ⟨ObjectProperty.homMk (LaxBraidedFunctor.homMk η), rfl, fun _ h => natTrans_injective h⟩

/-- The functors are strong at the unit: the unit object goes to an object isomorphic to the
unit object, by an isomorphism that the component at the unit carries to the unit comparison of
the target. -/
theorem exists_unit_iso (θ : Φ ⟶ Ψ) :
    ∃ i : 𝟙_ C ≅ Φ.obj.obj (𝟙_ F),
      i.hom ≫ (StrongBraidedFunctor.toNatTrans θ).app (𝟙_ F) = ε Ψ.obj.toFunctor :=
  have := Φ.property.1
  ⟨asIso (ε Φ.obj.toFunctor), unit_comp_natTrans_app θ⟩

/-- The functors are strong at tensor products: a tensor product goes to an object isomorphic to
the tensor product of the images, by an isomorphism that fits the tensor square. -/
theorem exists_tensor_iso (θ : Φ ⟶ Ψ) (X Y : F) :
    ∃ i : Φ.obj.obj X ⊗ Φ.obj.obj Y ≅ Φ.obj.obj (X ⊗ Y),
      i.hom ≫ (StrongBraidedFunctor.toNatTrans θ).app (X ⊗ Y) =
        ((StrongBraidedFunctor.toNatTrans θ).app X ⊗ₘ (StrongBraidedFunctor.toNatTrans θ).app Y) ≫
          μ Ψ.obj.toFunctor X Y :=
  have := Φ.property.2 X Y
  ⟨asIso (μ Φ.obj.toFunctor X Y), tensor_comp_natTrans_app θ X Y⟩

end General

section NonExample

open FreeEndUnitExample

/-- The morphism `1` of `B(ℕ, +)` is the component of a natural transformation from the identity
functor to itself. -/
theorem exists_natTrans_app_eq_one :
    ∃ η : 𝟭 BN ⟶ 𝟭 BN, η.app BM.pt = homBN 1 :=
  ⟨{ app := fun _ => homBN 1
     naturality := fun _ _ _ => BM.hom_ext (mul_comm _ _) }, rfl⟩

/-- Non-example: that transformation is not monoidal. No morphism of
`Fun^{⊗,sym}(B(ℕ, +), B(ℕ, +))` from the identity functor to itself has the component `1`: the
component at the unit object is the identity `0`. -/
theorem not_exists_natTrans_app_eq_one :
    ¬ ∃ θ : idSBF BN ⟶ idSBF BN, (StrongBraidedFunctor.toNatTrans θ).app BM.pt = homBN 1 := by
  rintro ⟨θ, h⟩
  have h₁ : (StrongBraidedFunctor.toNatTrans θ).app BM.pt = 𝟙 (BM.pt : BN) :=
    (Category.id_comp _).symm.trans (unit_comp_natTrans_app θ)
  rw [h] at h₁
  exact absurd (congrArg (fun f => Multiplicative.toAdd (BM.elt f)) h₁) (by decide)

/-- Out of the free symmetric monoidal category `D1` on the empty set, a morphism of
`Fun^{⊗,sym}(D1, C)` has one component, and it is forced: the inverse of the unit comparison of
the source followed by the unit comparison of the target; so there is exactly one morphism
between any two symmetric monoidal functors. -/
theorem existsUnique_hom_of_d1 {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] (Φ Ψ : StrongBraidedFunctor D1 C) :
    ∃! θ : Φ ⟶ Ψ, ε Φ.obj.toFunctor ≫ (StrongBraidedFunctor.toNatTrans θ).app (𝟙_ D1) =
      ε Ψ.obj.toFunctor :=
  ⟨homD1 Φ Ψ, ε_natTrans_app _, fun _ _ => Subsingleton.elim _ _⟩

end NonExample

section Signs

open FreeSymmetricMonoidalCategory

universe v u

/-- The symmetric monoidal functor from the free symmetric monoidal category on the two signs
(`true` for `+`, `false` for `−`) to `(Type, ×)` that sends both one-letter words to `Bool`. -/
def signs : StrongBraidedFunctor (FreeSymmetricMonoidalCategory Bool) Type :=
  projectStrong fun _ => Bool

/-- Out of the free symmetric monoidal category on the two signs, a morphism of `Fun^{⊗,sym}` is
the same as its two components at the one-letter words `(+)` and `(−)`: each pair of components
comes from exactly one morphism. -/
theorem existsUnique_natTrans_app_of_sign {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (Φ Ψ : StrongBraidedFunctor (FreeSymmetricMonoidalCategory Bool) C)
    (a : ∀ s : Bool, Φ.obj.obj (of s) ⟶ Ψ.obj.obj (of s)) :
    ∃! θ : Φ ⟶ Ψ, ∀ s : Bool, (StrongBraidedFunctor.toNatTrans θ).app (of s) = a s :=
  ⟨extendHom Φ Ψ a, natTrans_extendHom_app_of Φ Ψ a, fun _ h =>
    hom_ext fun s => (h s).trans (natTrans_extendHom_app_of Φ Ψ a s).symm⟩

/-- A computed value at a word of two signs. If the components of an endomorphism of `signs` at
`(+)` and `(−)` are the identity and the negation of `Bool`, then its component at the word
`(+, −)` is `(x, y) ↦ (x, !y)`. -/
theorem natTrans_app_tensor_signs (θ : signs ⟶ signs)
    (hp : ∀ x : Bool, ((StrongBraidedFunctor.toNatTrans θ).app (of true) : Bool ⟶ Bool) x = x)
    (hm : ∀ x : Bool, ((StrongBraidedFunctor.toNatTrans θ).app (of false) : Bool ⟶ Bool) x = !x)
    (x y : Bool) :
    ((StrongBraidedFunctor.toNatTrans θ).app (of true ⊗ of false) : Bool × Bool ⟶ Bool × Bool)
      (x, y) = (x, !y) := by
  have h := tensor_comp_natTrans_app θ (of true) (of false)
  have h' := congrArg (fun f : (Bool × Bool : Type) ⟶ Bool × Bool => f (x, y)) h
  exact h'.trans (Prod.ext (hp x) (hm y))

/-- There is an endomorphism of `signs` with these components, and its transformation is not the
identity: at the word `(+, −)` it sends `(true, true)` to `(true, false)`. -/
theorem exists_natTrans_signs_apply :
    ∃ θ : signs ⟶ signs,
      ((StrongBraidedFunctor.toNatTrans θ).app (of true ⊗ of false) : Bool × Bool ⟶ Bool × Bool)
        (true, true) = (true, false) := by
  obtain ⟨θ, hθ, -⟩ := existsUnique_natTrans_app_of_sign signs signs fun s =>
    match s with
    | true => 𝟙 (Bool : Type)
    | false => ↾fun b : Bool => !b
  exact ⟨θ, natTrans_app_tensor_signs θ
    (fun x => congrArg (fun f : (Bool : Type) ⟶ Bool => f x) (hθ true))
    (fun x => congrArg (fun f : (Bool : Type) ⟶ Bool => f x) (hθ false)) true true⟩

/-- At the empty word the component of every endomorphism of `signs` is the identity of the
one-point set. -/
theorem natTrans_app_unit_signs (θ : signs ⟶ signs) :
    (StrongBraidedFunctor.toNatTrans θ).app (𝟙_ (FreeSymmetricMonoidalCategory Bool)) =
      𝟙 (PUnit : Type) :=
  (Category.id_comp _).symm.trans (unit_comp_natTrans_app θ)

end Signs

end CategoryTheory.StrongBraidedFunctorSanity
