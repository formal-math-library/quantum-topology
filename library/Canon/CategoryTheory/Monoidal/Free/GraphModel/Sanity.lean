/-
Tests for the category `F^{G₀,G₁}(C)`.
-/
import Canon.CategoryTheory.Monoidal.Free.Presentation.Widening.ExampleFreeOnEmpty
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for `GraphModel` and `GraphModel.Hom`

* Objects of `F^{G₀,G₁}(Type)` over the identity functor of `Type`, with generators `ℕ → ℕ`
  indexed by `Bool`: the pair (successor, doubling); the function `H` is part of the datum.
* The image of a generator goes from the image of its source to the image of its target: over
  the identity functor of `Type` a generator from the empty type to the one-point type has an
  image, and a generator from the one-point type to the empty type has none.
* Morphisms between the objects over the identity functor: there is one exactly when the images
  of the generators agree, and it is the identity transformation.
* The source's setting: the one-object discrete category `D1` is a free symmetric monoidal
  category on the empty set.  With one generating morphism `e : 𝟙 → 𝟙` over it, every
  endomorphism of the unit object of a symmetric monoidal category `C` is named by an object of
  `F^{∅,{e}}(C)`, two objects are isomorphic exactly when they name the same endomorphism, there
  is a morphism between them exactly then, and it is unique.  In `B(ℕ, +)` the objects naming `0`
  and `1` have no morphism between them.
* The functor of an object is strong and respects the braidings.
-/

namespace CategoryTheory.GraphModelSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

/-- The identity of a braided monoidal category `D` as a symmetric monoidal functor: its unit and
tensor comparison maps are identities. -/
def idFunctor (D : Type*) [Category D] [MonoidalCategory D] [BraidedCategory D] :
    StrongBraidedFunctor D D :=
  ⟨{ toFunctor := 𝟭 D }, show IsIso (𝟙 _) from inferInstance,
    fun _ _ => show IsIso (𝟙 _) from inferInstance⟩

/-- An object of `F^{G₀,G₁}(Type)` over the base `Type`: `Φ` is the identity functor of `Type`,
the generating morphisms are indexed by `Bool` with source and target `ℕ`, and `H b` is the
function `h b`. -/
def natModel (h : Bool → ℕ → ℕ) :
    GraphModel (fun _ : Bool => (ℕ : Type)) (fun _ : Bool => (ℕ : Type)) Type :=
  ⟨idFunctor Type, fun b => ↾(h b)⟩

/-- The model with `H true` the successor and `H false` the doubling. -/
def succDouble : GraphModel (fun _ : Bool => (ℕ : Type)) (fun _ : Bool => (ℕ : Type)) Type :=
  natModel fun b n => if b then n + 1 else 2 * n

/-- The images of the generators are the data given: values at `3`. -/
theorem succDouble_gen_apply :
    (succDouble.gen true : (ℕ : Type) ⟶ (ℕ : Type)) (3 : ℕ) = (4 : ℕ) ∧
      (succDouble.gen false : (ℕ : Type) ⟶ (ℕ : Type)) (3 : ℕ) = (6 : ℕ) :=
  ⟨rfl, rfl⟩

/-- The functor of the model is the identity of `Type` on objects and on maps. -/
theorem succDouble_fn_map {X Y : Type} (f : X ⟶ Y) :
    succDouble.fn.obj.obj X = X ∧ succDouble.fn.obj.map f = f :=
  ⟨rfl, rfl⟩

/-- Two objects with the same functor and different images of a generator are different: the
function `H` is part of the datum. -/
theorem natModel_injective : Function.Injective natModel := by
  intro h h' e
  simp only [natModel, GraphModel.mk.injEq, heq_eq_eq, true_and] at e
  funext b n
  exact congrArg (fun f : (ℕ : Type) ⟶ (ℕ : Type) => f (n : ℕ)) (congrFun e b)

/-- There are objects of `F^{G₀,G₁}(Type)` with the same functor that differ. -/
theorem exists_fn_eq_and_ne :
    ∃ P Q : GraphModel (fun _ : Bool => (ℕ : Type)) (fun _ : Bool => (ℕ : Type)) Type,
      P.fn = Q.fn ∧ P ≠ Q := by
  refine ⟨natModel fun _ n => n, natModel fun _ n => n + 1, rfl, fun e => ?_⟩
  have := congrFun (congrFun (natModel_injective e) true) 0
  omega

/-- A natural transformation from the identity functor of `Type` to itself is the identity:
each point of `X` is the image of the point of `PUnit`. -/
theorem natTrans_app_eq_id {h h' : Bool → ℕ → ℕ} (φ : natModel h ⟶ natModel h') (X : Type)
    (x : X) : ((StrongBraidedFunctor.toNatTrans φ.nat).app X : X ⟶ X) x = x := by
  have hn := (StrongBraidedFunctor.toNatTrans φ.nat).naturality
    (↾(fun _ : PUnit => x) : (PUnit : Type) ⟶ X)
  exact congrArg (fun f : (PUnit : Type) ⟶ X => f PUnit.unit) hn

/-- Identity and composition of `F^{G₀,G₁}(C)` are those of monoidal natural
transformations. -/
theorem id_nat_and_comp_nat {F₀ : Type} [Category.{0} F₀] [MonoidalCategory F₀]
    [BraidedCategory F₀] {G₁ : Type} {s t : G₁ → F₀} {P Q R : GraphModel s t Type}
    (φ : P ⟶ Q) (ψ : Q ⟶ R) : (𝟙 P : P ⟶ P).nat = 𝟙 P.fn ∧ (φ ≫ ψ).nat = φ.nat ≫ ψ.nat :=
  ⟨rfl, rfl⟩

/-- A morphism commutes with the images of the generators. -/
theorem hom_comm_apply {h h' : Bool → ℕ → ℕ} (φ : natModel h ⟶ natModel h') (b : Bool)
    (n : ℕ) : h b n = h' b n := by
  have hc := congrArg (fun f : (ℕ : Type) ⟶ (ℕ : Type) => f (n : ℕ)) (φ.natTrans_comm b)
  have h1 := natTrans_app_eq_id φ ℕ (h b n)
  have h2 := natTrans_app_eq_id φ ℕ n
  change ((StrongBraidedFunctor.toNatTrans φ.nat).app ℕ : (ℕ : Type) ⟶ ℕ) (h b n) =
    h' b (((StrongBraidedFunctor.toNatTrans φ.nat).app ℕ : (ℕ : Type) ⟶ ℕ) n) at hc
  rw [h1, h2] at hc
  exact hc

/-- Between two of the models over the identity functor of `Type` there is a morphism exactly
when the images of the generators agree. -/
theorem nonempty_hom_iff (h h' : Bool → ℕ → ℕ) :
    Nonempty (natModel h ⟶ natModel h') ↔ h = h' := by
  constructor
  · rintro ⟨φ⟩
    funext b n
    exact hom_comm_apply φ b n
  · rintro rfl
    exact ⟨𝟙 _⟩

/-- The identity transformation is a morphism of the model (successor, doubling) to itself, and
the only one. -/
theorem hom_succDouble_unique (φ : succDouble ⟶ succDouble) : φ = 𝟙 succDouble := by
  apply GraphModel.Hom.ext
  ext X x
  exact natTrans_app_eq_id φ X x

/-- Non-example: no monoidal transformation is a morphism from (successor, doubling) to
(identity, identity): the identity transformation does not commute with the generators. -/
theorem isEmpty_hom_succDouble : IsEmpty (succDouble ⟶ natModel fun _ n => n) := by
  refine ⟨fun φ => ?_⟩
  have := hom_comm_apply φ true 0
  simp at this

/-- The image of a generator goes from the image of its source: over the identity functor of
`Type`, a generator from the empty type to the one-point type has an image. -/
theorem exists_of_source_empty :
    ∃ P : GraphModel (fun _ : Unit => (PEmpty : Type)) (fun _ : Unit => (PUnit : Type)) Type,
      P.fn = idFunctor Type :=
  ⟨⟨idFunctor Type, fun _ => ↾(fun x : PEmpty => x.elim)⟩, rfl⟩

/-- The image of a generator goes to the image of its target: over the identity functor of
`Type`, a generator from the one-point type to the empty type has no image. -/
theorem not_exists_of_target_empty :
    ¬ ∃ P : GraphModel (fun _ : Unit => (PUnit : Type)) (fun _ : Unit => (PEmpty : Type)) Type,
      P.fn = idFunctor Type := by
  rintro ⟨⟨Φ, g⟩, h⟩
  obtain rfl : Φ = idFunctor Type := h
  exact ((g () : (PUnit : Type) ⟶ (PEmpty : Type)) PUnit.unit).elim

section FreeBase

open FreeEndUnitExample

universe v' u'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The source's setting: the base `D1` of the objects below is a free symmetric monoidal
category on a set, the empty one, and every endomorphism `g` of the unit object of a symmetric
monoidal category `C` is named by an object `(Φ, H)` of `F^{∅,{e}}(C)`, where `e : 𝟙 → 𝟙` is the
one generating morphism: `H e`, carried to the unit object along the unit comparison of `Φ`,
is `g`. -/
theorem exists_over_free_empty (g : End (𝟙_ C)) :
    IsFreeSymmetricMonoidal.{0, 0, 0, v', u'} PEmpty.{1} D1 ιD1 ∧
      ∃ P : GraphModel sD1 sD1 C, genEnd P = g :=
  ⟨isFreeSymmetricMonoidal_d1, endModel g, genEnd_endModel g⟩

/-- Over the free symmetric monoidal category `D1` on the empty set there is a morphism between
two objects of `F^{∅,{e}}(C)` exactly when they name the same endomorphism of the unit object. -/
theorem nonempty_hom_iff_genEnd_eq (P Q : GraphModel sD1 sD1 C) :
    Nonempty (P ⟶ Q) ↔ genEnd P = genEnd Q :=
  ⟨fun ⟨φ⟩ => genEnd_eq_of_hom φ, fun h => ⟨(isoOfGenEndEq h).hom⟩⟩

/-- Two objects of `F^{∅,{e}}(C)` are isomorphic exactly when they name the same endomorphism of
the unit object: the isomorphism classes of `F^{∅,{e}}(C)` are the endomorphisms of `𝟙_ C`. -/
theorem nonempty_iso_iff_genEnd_eq (P Q : GraphModel sD1 sD1 C) :
    Nonempty (P ≅ Q) ↔ genEnd P = genEnd Q :=
  ⟨fun ⟨e⟩ => genEnd_eq_of_hom e.hom, fun h => ⟨isoOfGenEndEq h⟩⟩

/-- A morphism of `F^{∅,{e}}(C)` is determined by its source and target: a monoidal
transformation between symmetric monoidal functors out of `D1` is forced by the unit
comparisons. -/
theorem hom_subsingleton (P Q : GraphModel sD1 sD1 C) (φ ψ : P ⟶ Q) : φ = ψ :=
  GraphModel.Hom.ext (Subsingleton.elim _ _)

/-- The component of a morphism of `F^{∅,{e}}(C)` at the unit object is the inverse of the unit
comparison of the source followed by the unit comparison of the target. -/
theorem unit_comp_natTrans_app {P Q : GraphModel sD1 sD1 C} (φ : P ⟶ Q) :
    ε P.fn.obj.toFunctor ≫ (StrongBraidedFunctor.toNatTrans φ.nat).app (𝟙_ D1) =
      ε Q.fn.obj.toFunctor :=
  ε_natTrans_app φ.nat

/-- Non-example of a morphism, in the symmetric monoidal category `B(ℕ, +)`: the objects of
`F^{∅,{e}}(B(ℕ, +))` sending the generating morphism to `1` and to `0` have no morphism between
them, in either direction. -/
theorem isEmpty_hom_endModel_one_zero :
    IsEmpty (endModel (C := BN) (homBN 1) ⟶ endModel (homBN 0)) ∧
      IsEmpty (endModel (C := BN) (homBN 0) ⟶ endModel (homBN 1)) := by
  have h : (homBN 1 : End (𝟙_ BN)) ≠ homBN 0 := fun h => by
    have := congrArg (fun f => Multiplicative.toAdd (BM.elt f)) h
    simp at this
  refine ⟨⟨fun φ => h ?_⟩, ⟨fun φ => h ?_⟩⟩
  · rw [← genEnd_endModel (homBN 1), ← genEnd_endModel (homBN 0)]
    exact genEnd_eq_of_hom φ
  · rw [← genEnd_endModel (homBN 1), ← genEnd_endModel (homBN 0)]
    exact (genEnd_eq_of_hom φ).symm

end FreeBase

section Strong

universe w₁ v₀ u₀ v' u'

variable {F₀ : Type u₀} [Category.{v₀} F₀] [MonoidalCategory F₀] [BraidedCategory F₀]
  {G₁ : Type w₁} {s t : G₁ → F₀} {C : Type u'} [Category.{v'} C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The functor of an object of `F^{G₀,G₁}(C)` is strong: it carries the unit object to an object
isomorphic to the unit object, and tensor products to objects isomorphic to the tensor
products of the images. -/
theorem fn_strong (P : GraphModel s t C) (X Y : F₀) :
    Nonempty (𝟙_ C ≅ P.fn.obj.obj (𝟙_ F₀)) ∧
      Nonempty (P.fn.obj.obj X ⊗ P.fn.obj.obj Y ≅ P.fn.obj.obj (X ⊗ Y)) :=
  have := P.fn.property.1
  have := P.fn.property.2 X Y
  ⟨⟨asIso (ε P.fn.obj.toFunctor)⟩, ⟨asIso (μ P.fn.obj.toFunctor X Y)⟩⟩

/-- The functor of an object of `F^{G₀,G₁}(C)` respects the braidings. -/
theorem fn_map_braiding (P : GraphModel s t C) (X Y : F₀) :
    μ P.fn.obj.toFunctor X Y ≫ P.fn.obj.map (β_ X Y).hom =
      (β_ (P.fn.obj.obj X) (P.fn.obj.obj Y)).hom ≫ μ P.fn.obj.toFunctor Y X :=
  (Functor.LaxBraided.braided X Y)

end Strong

end CategoryTheory.GraphModelSanity
