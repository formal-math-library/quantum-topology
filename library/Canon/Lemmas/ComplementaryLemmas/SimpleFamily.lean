/-
Families of simple objects of a monoidal category.
-/
import Canon.ModifiedTrace

/-!
# Families of simple objects

The endomorphisms of the unit object of a monoidal category act on every object, by the tensor
product with the identity. An object is simple when this gives each of its endomorphisms exactly
once. In a linear category whose unit object is simple this is the same as for the scalars of the
category.

## Main definitions

* `ComplementaryLemmas.IsSimpleFamily`: the objects of a family are simple, and there are no non-zero
  morphisms between two that are not isomorphic.

## Main results

* `ComplementaryLemmas.bijective_unitScalar_iff`: a simple object of a linear category.
* `ComplementaryLemmas.isSimpleFamily_iff`: such families in a linear category.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The objects `V i` of a monoidal category are simple: every endomorphism of `V i` is the tensor
product of its identity with exactly one endomorphism of the unit object. Between two of them that
are not isomorphic there is at most one morphism, the zero morphism of an additive category. -/
class IsSimpleFamily {I : Type*} (V : I → C) : Prop where
  /-- The endomorphisms of `V i` are the endomorphisms of the unit object. -/
  bijective_unitScalar : ∀ i, Function.Bijective fun c : 𝟙_ C ⟶ 𝟙_ C =>
    (λ_ (V i)).inv ≫ c ▷ V i ≫ (λ_ (V i)).hom
  /-- There is at most one morphism between two objects that are not isomorphic. -/
  subsingleton_hom : ∀ i j, IsEmpty (V i ≅ V j) → Subsingleton (V i ⟶ V j)

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- In a linear category with simple unit object the endomorphisms of an object `J` are those of the
unit object exactly when they are the scalars. -/
theorem bijective_unitScalar_iff (h : ModifiedTrace.IsSimple k (𝟙_ C)) (J : C) :
    (Function.Bijective fun c : 𝟙_ C ⟶ 𝟙_ C => (λ_ J).inv ≫ c ▷ J ≫ (λ_ J).hom) ↔
      ModifiedTrace.IsSimple k J := by
  have e : (fun a : k => a • 𝟙 J) =
      (fun c : 𝟙_ C ⟶ 𝟙_ C => (λ_ J).inv ≫ c ▷ J ≫ (λ_ J).hom) ∘ fun a : k => a • 𝟙 (𝟙_ C) :=
    funext fun a => by simp
  rw [ModifiedTrace.IsSimple, e, Function.Bijective.of_comp_iff _ h]

/-- A family of a linear category with simple unit object: its members are simple, and every
morphism between two that are not isomorphic is zero. -/
theorem isSimpleFamily_iff (h : ModifiedTrace.IsSimple k (𝟙_ C)) {I : Type*} {V : I → C} :
    IsSimpleFamily V ↔ (∀ i, ModifiedTrace.IsSimple k (V i)) ∧
      ∀ i j, IsEmpty (V i ≅ V j) → ∀ f : V i ⟶ V j, f = 0 :=
  ⟨fun hV => ⟨fun i => (bijective_unitScalar_iff h _).1 (hV.bijective_unitScalar i),
    fun i j hij f => (hV.subsingleton_hom i j hij).elim f 0⟩,
    fun hV => ⟨fun i => (bijective_unitScalar_iff h _).2 (hV.1 i),
      fun i j hij => ⟨fun f g => (hV.2 i j hij f).trans (hV.2 i j hij g).symm⟩⟩⟩

end ComplementaryLemmas
