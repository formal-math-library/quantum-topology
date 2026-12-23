import Canon.Burnside.Correspondence
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Bicategory.Span.Basic
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for finite sets and correspondences

Examples and non-examples of objects, the matrix of a correspondence (the number of its
elements over every pair of points), the matrix of the identity correspondence and of a
composite, and morphisms of correspondences: they preserve the matrix, there is none between
correspondences with different matrices, and two parallel elements have two automorphisms.
Morphisms have identities, composites and inverses, and the composition of correspondences
is unital and associative up to the bijections `(y, a) ↦ a`, `(a, x) ↦ a` and
`((c, b), a) ↦ (c, (b, a))`.
The identity correspondence of `n` points has `n` elements, it is not isomorphic to the
transposition of two points, its only automorphism is the identity, and the correspondences
isomorphic to it are those with bijective source map equal to the target map.
The finite sets are linked with Mathlib's `Finite` and with the objects of `FintypeCat`.

The last part links the correspondences with Mathlib's spans `CategoryTheory.Span`: a
correspondence is a span of types with finite apex and nothing more, a morphism of
correspondences is an isomorphism of spans, and the identity and the composite agree with
those of spans.
-/

namespace Burnside

namespace CorrespondenceSanity

universe u

/-- Example. The set `{0, …, n - 1}` as an object of the Burnside category. -/
def ofFin (n : ℕ) : FiniteSet.{0} :=
  ⟨Fin n, inferInstance⟩

/-- Value. The object `ofFin n` has `n` elements. -/
theorem card_ofFin (n : ℕ) : Nat.card (ofFin n).carrier = n := by
  simp [ofFin]

/-- Example. The empty set is an object of the Burnside category. -/
theorem exists_isEmpty : ∃ X : FiniteSet.{0}, IsEmpty X.carrier :=
  ⟨ofFin 0, Fin.isEmpty⟩

/-- Non-example. The set of natural numbers is not an object of the Burnside category. -/
theorem isEmpty_equiv_nat (X : FiniteSet.{0}) : IsEmpty (X.carrier ≃ ℕ) :=
  ⟨fun e =>
    have := X.finite
    have : Finite ℕ := Finite.of_equiv _ e
    not_finite ℕ⟩

/-- Link with Mathlib. A type is the underlying set of a finite set exactly when it is finite
in the sense of Mathlib's `Finite`. -/
theorem exists_carrier_eq_iff (α : Type u) :
    (∃ X : FiniteSet.{u}, X.carrier = α) ↔ Finite α :=
  ⟨fun ⟨X, h⟩ => h ▸ X.finite, fun h => ⟨⟨α, h⟩, rfl⟩⟩

/-- Property. A finite set has no other datum than its underlying set: two finite sets with
the same underlying set are equal. -/
theorem eq_of_carrier_eq {X Y : FiniteSet.{u}} (h : X.carrier = Y.carrier) : X = Y := by
  obtain ⟨α, hα⟩ := X
  obtain ⟨β, hβ⟩ := Y
  obtain rfl : α = β := h
  rfl

/-- Link with Mathlib. The finite sets are the objects of Mathlib's category `FintypeCat` of
finite types, with the same underlying type. -/
def equivFintypeCat : FiniteSet.{u} ≃ FintypeCat.{u} where
  toFun X := ⟨X.carrier, X.finite⟩
  invFun X := ⟨X.obj, X.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection `equivFintypeCat` keeps the underlying type. -/
theorem equivFintypeCat_obj (X : FiniteSet.{u}) : (equivFintypeCat X).obj = X.carrier :=
  rfl

/-- Link with Mathlib. The maps of finite sets are the morphisms of Mathlib's category
`FintypeCat`: a morphism between the finite types of two finite sets is a function between
their underlying sets, and every such function is one. -/
def fintypeCatHomEquiv (X Y : FiniteSet.{u}) :
    (equivFintypeCat X ⟶ equivFintypeCat Y) ≃ (X.carrier → Y.carrier) where
  toFun f := f.hom
  invFun f := FintypeCat.homMk f
  left_inv _ := rfl
  right_inv _ := rfl

open CategoryTheory in
/-- The identity of `FintypeCat` is the identity map. -/
theorem fintypeCatHomEquiv_id (X : FiniteSet.{u}) :
    fintypeCatHomEquiv X X (𝟙 (equivFintypeCat X)) = fun x => x :=
  rfl

open CategoryTheory in
/-- The composition of `FintypeCat` is the composition of maps. -/
theorem fintypeCatHomEquiv_comp {X Y Z : FiniteSet.{u}}
    (f : equivFintypeCat X ⟶ equivFintypeCat Y) (g : equivFintypeCat Y ⟶ equivFintypeCat Z) :
    fintypeCatHomEquiv X Z (f ≫ g) =
      fun x => fintypeCatHomEquiv Y Z g (fintypeCatHomEquiv X Y f x) :=
  rfl

/-- Property. A correspondence has finitely many elements. -/
theorem finite_carrier {X Y : FiniteSet.{u}} (A : Correspondence X Y) : Finite A.carrier :=
  A.finite

/-- Non-example. The set of natural numbers, with any source and target maps, is not a finite
correspondence: the underlying set of a correspondence is never in bijection with `ℕ`. -/
theorem isEmpty_carrier_equiv_nat {X Y : FiniteSet.{0}} (A : Correspondence X Y) :
    IsEmpty (A.carrier ≃ ℕ) :=
  ⟨fun e =>
    have := A.finite
    have : Finite ℕ := Finite.of_equiv _ e
    not_finite ℕ⟩

/-- The matrix of a correspondence: the number of its elements with source `x` and
target `y`. -/
noncomputable def count {X Y : FiniteSet.{u}} (A : Correspondence X Y) (x : X.carrier)
    (y : Y.carrier) : ℕ :=
  Nat.card { a : A.carrier // A.source a = x ∧ A.target a = y }

/-- Value. The identity correspondence has exactly one element from `x` to `x`. -/
theorem count_id_self (X : FiniteSet.{u}) (x : X.carrier) :
    count (Correspondence.id X) x x = 1 := by
  have : Unique { a : (Correspondence.id X).carrier //
      (Correspondence.id X).source a = x ∧ (Correspondence.id X).target a = x } :=
    { default := ⟨x, rfl, rfl⟩
      uniq := fun a => Subtype.ext a.2.1 }
  exact Nat.card_unique

/-- Value. The identity correspondence has no element from `x` to `y ≠ x`. -/
theorem count_id_of_ne (X : FiniteSet.{u}) {x y : X.carrier} (h : x ≠ y) :
    count (Correspondence.id X) x y = 0 := by
  have : IsEmpty { a : (Correspondence.id X).carrier //
      (Correspondence.id X).source a = x ∧ (Correspondence.id X).target a = y } :=
    ⟨fun a => h (a.2.1.symm.trans a.2.2)⟩
  exact Nat.card_of_isEmpty

/-- Value. The source and the target of an element `(b, a)` of a composite. -/
theorem comp_source_target {X Y Z : FiniteSet.{u}} (B : Correspondence Y Z) (A : Correspondence X Y)
    (b : B.carrier) (a : A.carrier) (h : A.target a = B.source b) :
    (B.comp A).source ⟨(b, a), h⟩ = A.source a ∧ (B.comp A).target ⟨(b, a), h⟩ = B.target b :=
  ⟨rfl, rfl⟩

/-- The elements of a composite from `x` to `z` are the pairs of an element of `A` from `x` to
some `y` and an element of `B` from `y` to `z`. -/
def compFibreEquiv {X Y Z : FiniteSet.{u}} (B : Correspondence Y Z) (A : Correspondence X Y)
    (x : X.carrier) (z : Z.carrier) :
    { c : (B.comp A).carrier // (B.comp A).source c = x ∧ (B.comp A).target c = z } ≃
      Σ y : Y.carrier, { a : A.carrier // A.source a = x ∧ A.target a = y } ×
        { b : B.carrier // B.source b = y ∧ B.target b = z } where
  toFun c := ⟨A.target c.1.1.2, ⟨c.1.1.2, c.2.1, rfl⟩, ⟨c.1.1.1, c.1.2.symm, c.2.2⟩⟩
  invFun p := ⟨⟨(p.2.2.1, p.2.1.1), p.2.1.2.2.trans p.2.2.2.1.symm⟩, p.2.1.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨y, ⟨a, ha, rfl⟩, ⟨b, hb, hz⟩⟩
    rfl

/-- Property. The matrix of a composite is the product of the matrices:
`(B ∘ A)(x, z) = ∑_y A(x, y) B(y, z)`. -/
theorem count_comp {X Y Z : FiniteSet.{u}} (B : Correspondence Y Z) (A : Correspondence X Y)
    (x : X.carrier) (z : Z.carrier) :
    count (B.comp A) x z = ∑ᶠ y, count A x y * count B y z := by
  have := Y.finite
  have := A.finite
  have := B.finite
  have := Fintype.ofFinite Y.carrier
  unfold count
  rw [Nat.card_congr (compFibreEquiv B A x z), Nat.card_sigma, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun y _ => Nat.card_prod _ _

/-- Property. Composing with the identity correspondence does not change the number of
elements. -/
theorem card_comp_id {X Y : FiniteSet.{u}} (A : Correspondence X Y) :
    Nat.card ((Correspondence.id Y).comp A).carrier = Nat.card A.carrier :=
  Nat.card_congr
    { toFun := fun p => p.1.2
      invFun := fun a => ⟨(A.target a, a), rfl⟩
      left_inv := by
        rintro ⟨⟨y, a⟩, h⟩
        exact Subtype.ext (Prod.ext h rfl)
      right_inv := fun _ => rfl }

/-- Property. Isomorphic correspondences have the same matrix. -/
theorem count_eq_of_hom {X Y : FiniteSet.{u}} {A B : Correspondence X Y}
    (f : Correspondence.Hom A B)
    (x : X.carrier) (y : Y.carrier) : count A x y = count B x y :=
  Nat.card_congr
    { toFun := fun a => ⟨f.toEquiv a.1, (f.source_comm a.1).trans a.2.1,
        (f.target_comm a.1).trans a.2.2⟩
      invFun := fun b => ⟨f.toEquiv.symm b.1,
        by rw [← f.source_comm, Equiv.apply_symm_apply]; exact b.2.1,
        by rw [← f.target_comm, Equiv.apply_symm_apply]; exact b.2.2⟩
      left_inv := fun a => Subtype.ext (f.toEquiv.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (f.toEquiv.apply_symm_apply b.1) }

/-- Example. The correspondence from `{0}` to `{0, 1}` with `n` elements, all with
target `i`. -/
def parallel (n : ℕ) (i : Fin 2) : Correspondence (ofFin 1) (ofFin 2) where
  carrier := Fin n
  finite := inferInstance
  source _ := (0 : Fin 1)
  target _ := i

/-- Value. The correspondence `parallel n i` has `n` elements from `0` to `i`. -/
theorem count_parallel (n : ℕ) (i : Fin 2) : count (parallel n i) (0 : Fin 1) i = n := by
  have e : { a : (parallel n i).carrier //
      (parallel n i).source a = (0 : Fin 1) ∧ (parallel n i).target a = i } ≃ Fin n :=
    { toFun := fun a => a.1
      invFun := fun a => ⟨a, rfl, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold count
  rw [Nat.card_congr e, Nat.card_fin]

/-- Non-example. There is no morphism between correspondences with different targets. -/
theorem isEmpty_hom_of_target_ne : IsEmpty (Correspondence.Hom (parallel 1 0) (parallel 1 1)) :=
  ⟨fun f => absurd (f.target_comm (0 : Fin 1)) (by decide : ¬((1 : Fin 2) = 0))⟩

/-- Example. The correspondence from `{0, 1}` to `{0}` with one element, of source `i`. -/
def single (i : Fin 2) : Correspondence (ofFin 2) (ofFin 1) where
  carrier := Fin 1
  finite := inferInstance
  source _ := i
  target _ := (0 : Fin 1)

/-- Non-example. There is no morphism between correspondences with different sources. -/
theorem isEmpty_hom_of_source_ne : IsEmpty (Correspondence.Hom (single 0) (single 1)) :=
  ⟨fun f => absurd (f.source_comm (0 : Fin 1)) (by decide : ¬((1 : Fin 2) = 0))⟩

/-- Non-example. There is no morphism between correspondences with different numbers of
elements. -/
theorem isEmpty_hom_of_card_ne : IsEmpty (Correspondence.Hom (parallel 1 0) (parallel 2 0)) :=
  ⟨fun f => absurd (Nat.card_congr f.toEquiv) (by simp [parallel])⟩

/-- The morphisms from `parallel n i` to itself are the permutations of its elements. -/
def homParallelEquiv (n : ℕ) (i : Fin 2) :
    Correspondence.Hom (parallel n i) (parallel n i) ≃ Equiv.Perm (Fin n) where
  toFun f := f.toEquiv
  invFun e := ⟨e, fun _ => rfl, fun _ => rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Value. Two parallel elements have exactly two automorphisms. -/
theorem card_hom_parallel_two (i : Fin 2) :
    Nat.card (Correspondence.Hom (parallel 2 i) (parallel 2 i)) = 2 := by
  rw [Nat.card_congr (homParallelEquiv 2 i), Nat.card_eq_fintype_card, Fintype.card_perm]
  rfl

/-- Property. The identity bijection is a morphism from a correspondence to itself. -/
theorem exists_hom_refl {X Y : FiniteSet.{u}} (A : Correspondence X Y) :
    ∃ f : Correspondence.Hom A A, ∀ a, f.toEquiv a = a :=
  ⟨⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

/-- Property. Morphisms of correspondences compose: the composite of the bijections of two
morphisms is a morphism. -/
theorem exists_hom_trans {X Y : FiniteSet.{u}} {A B C : Correspondence X Y}
    (f : Correspondence.Hom A B) (g : Correspondence.Hom B C) :
    ∃ h : Correspondence.Hom A C, ∀ a, h.toEquiv a = g.toEquiv (f.toEquiv a) :=
  ⟨⟨f.toEquiv.trans g.toEquiv, fun a => (g.source_comm _).trans (f.source_comm a),
    fun a => (g.target_comm _).trans (f.target_comm a)⟩, fun _ => rfl⟩

/-- Property. Every morphism of correspondences is invertible: the inverse bijection is a
morphism. -/
theorem exists_hom_symm {X Y : FiniteSet.{u}} {A B : Correspondence X Y}
    (f : Correspondence.Hom A B) :
    ∃ g : Correspondence.Hom B A, ∀ b, g.toEquiv b = f.toEquiv.symm b :=
  ⟨⟨f.toEquiv.symm,
    fun b => by rw [← f.source_comm (f.toEquiv.symm b), Equiv.apply_symm_apply],
    fun b => by rw [← f.target_comm (f.toEquiv.symm b), Equiv.apply_symm_apply]⟩, fun _ => rfl⟩

/-- Property. The identity correspondence is a unit for the composition on the side of the
target, up to isomorphism: `(y, a) ↦ a` is a morphism from `id ∘ A` to `A`. -/
theorem exists_hom_id_comp {X Y : FiniteSet.{u}} (A : Correspondence X Y) :
    ∃ f : Correspondence.Hom ((Correspondence.id Y).comp A) A, ∀ p, f.toEquiv p = p.1.2 :=
  ⟨⟨{ toFun := fun p => p.1.2
      invFun := fun a => ⟨(A.target a, a), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext p.2 rfl)
      right_inv := fun _ => rfl }, fun _ => rfl, fun p => p.2⟩, fun _ => rfl⟩

/-- Property. The identity correspondence is a unit for the composition on the side of the
source, up to isomorphism: `(a, x) ↦ a` is a morphism from `A ∘ id` to `A`. -/
theorem exists_hom_comp_id {X Y : FiniteSet.{u}} (A : Correspondence X Y) :
    ∃ f : Correspondence.Hom (A.comp (Correspondence.id X)) A, ∀ p, f.toEquiv p = p.1.1 :=
  ⟨⟨{ toFun := fun p => p.1.1
      invFun := fun a => ⟨(a, A.source a), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.2.symm)
      right_inv := fun _ => rfl }, fun p => p.2.symm, fun _ => rfl⟩, fun _ => rfl⟩

/-- Property. The composition of correspondences is associative up to isomorphism:
`((c, b), a) ↦ (c, (b, a))` is a morphism from `(C ∘ B) ∘ A` to `C ∘ (B ∘ A)`. -/
theorem exists_hom_comp_assoc {W X Y Z : FiniteSet.{u}} (C : Correspondence Y Z)
    (B : Correspondence X Y) (A : Correspondence W X) :
    ∃ f : Correspondence.Hom ((C.comp B).comp A) (C.comp (B.comp A)),
      ∀ p, (f.toEquiv p).1.1 = p.1.1.1.1 ∧ (f.toEquiv p).1.2.1.1 = p.1.1.1.2 ∧
        (f.toEquiv p).1.2.1.2 = p.1.2 :=
  ⟨⟨{ toFun := fun p => ⟨(p.1.1.1.1, ⟨(p.1.1.1.2, p.1.2), p.2⟩), p.1.1.2⟩
      invFun := fun p => ⟨(⟨(p.1.1, p.1.2.1.1), p.2⟩, p.1.2.1.2), p.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- Value. The identity correspondence of a set with `n` elements has `n` elements. -/
theorem card_id_ofFin (n : ℕ) : Nat.card (Correspondence.id (ofFin n)).carrier = n := by
  simp [Correspondence.id, ofFin]

/-- Example. The transposition of `{0, 1}` as a correspondence: two elements, the element `a`
with source `a` and target the other point. -/
def swap : Correspondence (ofFin 2) (ofFin 2) where
  carrier := Fin 2
  finite := inferInstance
  source a := a
  target a := Fin.rev a

/-- Non-example. The transposition of `{0, 1}` has as many elements as the identity
correspondence, and the same source map, and there is no morphism from the identity
correspondence to it: a correspondence is not determined by its set and its source map. -/
theorem isEmpty_hom_id_swap : IsEmpty (Correspondence.Hom (Correspondence.id (ofFin 2)) swap) :=
  ⟨fun f => by
    have h1 : swap.source (f.toEquiv (0 : Fin 2)) = (0 : Fin 2) := f.source_comm (0 : Fin 2)
    have h2 : swap.target (f.toEquiv (0 : Fin 2)) = (0 : Fin 2) := f.target_comm (0 : Fin 2)
    have h3 : swap.target (f.toEquiv (0 : Fin 2)) = Fin.rev (swap.source (f.toEquiv (0 : Fin 2))) :=
      rfl
    rw [h1, h2] at h3
    exact absurd (show (0 : Fin 2) = Fin.rev (0 : Fin 2) from h3) (by decide)⟩

/-- Property. The identity correspondence has no automorphism other than the identity: a
morphism from it to itself fixes every element. -/
theorem hom_id_id_apply (X : FiniteSet.{u})
    (f : Correspondence.Hom (Correspondence.id X) (Correspondence.id X))
    (a : (Correspondence.id X).carrier) : f.toEquiv a = a :=
  f.source_comm a

/-- Property. The correspondences isomorphic to the identity correspondence of `X` are those
whose source map is bijective and equal to the target map. -/
theorem nonempty_hom_id_iff {X : FiniteSet.{u}} (A : Correspondence X X) :
    Nonempty (Correspondence.Hom A (Correspondence.id X)) ↔
      Function.Bijective A.source ∧ ∀ a, A.source a = A.target a := by
  constructor
  · rintro ⟨f⟩
    have hs : A.source = f.toEquiv := funext fun a => (f.source_comm a).symm
    exact ⟨hs ▸ f.toEquiv.bijective, fun a => (f.source_comm a).symm.trans (f.target_comm a)⟩
  · rintro ⟨hb, h⟩
    exact ⟨⟨Equiv.ofBijective A.source hb, fun _ => rfl, fun a => h a⟩⟩

open CategoryTheory Limits

/-- The span of types, in the sense of Mathlib's `CategoryTheory.Span` with no condition on
the two legs, that underlies a correspondence. -/
def toSpan {X Y : FiniteSet.{u}} (A : Correspondence X Y) :
    CategoryTheory.Span (⊤ : MorphismProperty (Type u)) ⊤ X.carrier Y.carrier where
  apex := A.carrier
  l := TypeCat.ofHom A.source
  r := TypeCat.ofHom A.target
  wl := trivial
  wr := trivial

/-- Link with Mathlib. Every span of types between finite sets whose apex is finite comes
from a correspondence. -/
theorem exists_toSpan_eq {X Y : FiniteSet.{u}}
    (S : CategoryTheory.Span (⊤ : MorphismProperty (Type u)) ⊤ X.carrier Y.carrier)
    (h : Finite S.apex) : ∃ A : Correspondence X Y, toSpan A = S :=
  ⟨⟨S.apex, h, S.l, S.r⟩, rfl⟩

/-- Property. A correspondence has no other datum than its set and its two maps: two
correspondences with the same underlying span are equal. -/
theorem toSpan_injective {X Y : FiniteSet.{u}} :
    Function.Injective (toSpan : Correspondence X Y → _) := by
  rintro ⟨a, fa, sa, ta⟩ ⟨b, fb, sb, tb⟩ h
  obtain rfl : a = b := congrArg Span.apex h
  unfold toSpan at h
  injection h with _ hl hr
  obtain rfl : sa = sb := funext fun x => congrArg (fun φ : a ⟶ X.carrier => φ x) hl
  obtain rfl : ta = tb := funext fun x => congrArg (fun φ : a ⟶ Y.carrier => φ x) hr
  rfl

/-- Link with Mathlib. The morphisms of correspondences are the isomorphisms of the
underlying spans. -/
def homEquivIso {X Y : FiniteSet.{u}} (A B : Correspondence X Y) :
    Correspondence.Hom A B ≃ (toSpan A ≅ toSpan B) where
  toFun f :=
    Span.mkIso
      { hom := TypeCat.ofHom f.toEquiv
        inv := TypeCat.ofHom f.toEquiv.symm
        hom_inv_id := by ext a; exact f.toEquiv.symm_apply_apply a
        inv_hom_id := by ext a; exact f.toEquiv.apply_symm_apply a }
      (by ext a; exact f.source_comm a)
      (by ext a; exact f.target_comm a)
  invFun e :=
    { toEquiv :=
        { toFun := e.hom.hom
          invFun := e.inv.hom
          left_inv := fun a =>
            congrArg (fun φ : A.carrier ⟶ A.carrier => φ a)
              (congrArg Span.Hom.hom e.hom_inv_id)
          right_inv := fun b =>
            congrArg (fun φ : B.carrier ⟶ B.carrier => φ b)
              (congrArg Span.Hom.hom e.inv_hom_id) }
      source_comm := fun a =>
        congrArg (fun φ : A.carrier ⟶ X.carrier => φ a) e.hom.hom_l
      target_comm := fun a =>
        congrArg (fun φ : A.carrier ⟶ Y.carrier => φ a) e.hom.hom_r }
  left_inv f := by
    cases f
    rfl
  right_inv e := by
    ext a
    rfl

/-- Link with Mathlib. The identity correspondence is the identity span. -/
theorem toSpan_id (X : FiniteSet.{u}) :
    toSpan (Correspondence.id X) = CategoryTheory.Span.id X.carrier :=
  rfl

/-- The fibre product of the composite, with the factors in the order of Mathlib. -/
def compEquivPullbackObj {X Y Z : FiniteSet.{u}} (B : Correspondence Y Z)
    (A : Correspondence X Y) :
    (B.comp A).carrier ≃
      Types.PullbackObj (TypeCat.ofHom A.target) (TypeCat.ofHom B.source) where
  toFun p := ⟨(p.1.2, p.1.1), p.2⟩
  invFun q := ⟨(q.1.2, q.1.1), q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Link with Mathlib. The composite of correspondences is, up to isomorphism of spans, the
composite `Span.comp` of the underlying spans, a pullback of types. -/
noncomputable def toSpanCompIso {X Y Z : FiniteSet.{u}} (B : Correspondence Y Z)
    (A : Correspondence X Y) : toSpan (B.comp A) ≅ (toSpan A).comp (toSpan B) :=
  Span.mkIso ((compEquivPullbackObj B A).toIso ≪≫
      (Types.pullbackIsoPullback (TypeCat.ofHom A.target) (TypeCat.ofHom B.source)).symm)
    (by
      ext p
      exact congrArg A.source (Types.pullbackIsoPullback_inv_fst_apply (TypeCat.ofHom A.target)
        (TypeCat.ofHom B.source) (compEquivPullbackObj B A p)))
    (by
      ext p
      exact congrArg B.target (Types.pullbackIsoPullback_inv_snd_apply (TypeCat.ofHom A.target)
        (TypeCat.ofHom B.source) (compEquivPullbackObj B A p)))

end CorrespondenceSanity

end Burnside
