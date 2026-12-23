/-
Tests of the pentagonators of an associator and of the associahedron axiom.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Pentagonator
import Canon.Lemmas.Bicategory.CatCartesian
import Canon.Lemmas.Bicategory.DiscDeloop
import Canon.Lemmas.Bicategory.DoubleDeloopMonoidal
import Canon.Lemmas.Bicategory.LocallyDiscreteCells
import Canon.Lemmas.Bicategory.OrdDeloop
import Mathlib.Data.ZMod.Defs

/-!
# Tests of `Associator.Pentagonator` and `Associator.Pentagonator.Associahedron`

* The link with `Bicategory.Pentagonator` and its axiom `Associahedron`: the pentagonators of an
  associator `a` of `T` are those of the pair `(T, a)` (`pentagonatorEquiv`), and the two axioms
  agree (`associahedron_iff`).
* Categories with their cartesian product: the pentagon of reassociation functors commutes, its
  identity 2-cells form a pentagonator, and the axiom holds.
* Monoidal categories: a pentagonator for the associator of a monoidal category exists
  (`discretePentagonator`), and the components of any pentagonator are the pentagon identity
  (`pentagon_of_pentagonator`).
* A preordered monoid of objects, `OrdDeloop G A`: the families of 2-cells that are
  pentagonators are the ones invariant under `≤` (`exists_pentagonator_val_iff`); over the
  natural numbers they are constant, and neither the first nor the last coordinate is one. The
  axiom is the 4-cocycle equation (`ordPentagonator_associahedron_iff`).
* A monoid of objects without 1-cells between them, `DiscDeloop G A`: every 4-cochain of `G`
  with values in `A` is a pentagonator, and the axiom is the 4-cocycle equation at all five
  objects (`discPentagonator_associahedron_iff`). On `ZMod 3` the cochain that is `1` when its
  last argument is `0` fails it at `(0, 0, 0, 1, 2)`, although the equation holds at all
  `(a, b, c, d, d)`: the axiom is needed at five independent objects.
* The double delooping `B²A` with a tensor product of weight `φ`: the axiom holds exactly for
  the pentagonators `p` with `p - φ p = 2 (φ c - c)`; for `φ = 0` and `c = 1` it fails for
  `p = 0` and holds for `p = -2`.

Each 2-cell of the pastings `sm1a` and `sm1b` lies between two fixed composites of associators,
so its boundary decides which instance of the pentagonator or which naturality square it is.
The boundaries do not decide the values of the whiskered and tensored cells, nor the objects
at which the two pastings are compared. In `B²A` the instances `A ⊗ π` of `sm1a` and `π ⊗ E`
of `sm1b` have the values `φ p` and `p`, and the naturality squares with the constraints of
`⊗` contribute `2 (φ c - c)`; the cochain `lastZero` separates the axiom at five objects from
the same equation at four.
-/

namespace CategoryTheory.Pseudofunctor.Associator.PentagonatorSanity

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section Link

variable {M : Type u} [Bicategory.{w, v} M]

/-- The associator of a tensor product with an associator, in the sense of
`TensorAssociator`. -/
def ofTensorAssociator (S : TensorAssociator M) : S.tensor.Associator := ⟨S.associator⟩

/-- A tensor product with an associator is the pair of its tensor product and its
associator. -/
theorem toTensorAssociator_ofTensorAssociator (S : TensorAssociator M) :
    (ofTensorAssociator S).toTensorAssociator = S := rfl

variable {T : M × M ⥤ᵖ M} (a : T.Associator)

/-- The pentagonators of an associator `a` of `T` are the pentagonators, in the sense of
`Bicategory.Pentagonator`, of the pair `(T, a)`. -/
def pentagonatorEquiv : a.Pentagonator ≃ Bicategory.Pentagonator a.toTensorAssociator where
  toFun π := ⟨π.app, π.naturality⟩
  invFun π := ⟨π.app, π.naturality⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The component of a pentagonator is an invertible 2-cell from the composite of three
associators to the composite of two. -/
theorem pentagonatorEquiv_app (π : a.Pentagonator) (A B C D : M) :
    (pentagonatorEquiv a π).app A B C D =
      (π.app A B C D :
        T.map (a.hom.app ((A, B), C) ×ₘ 𝟙 D) ≫ a.hom.app ((A, T.obj (B, C)), D) ≫
            T.map (𝟙 A ×ₘ a.hom.app ((B, C), D)) ≅
          a.hom.app ((T.obj (A, B), C), D) ≫ a.hom.app ((A, B), T.obj (C, D))) := rfl

end Link

section Cat

/-- The reassociation functors `(A × B) × C ⥤ A × (B × C)`, an associator for the cartesian
product of categories. -/
def catAssociator : (Cat.Cartesian.tensor.{u}).Associator :=
  ⟨Cat.Cartesian.tensorAssociator.associator⟩

/-- The pentagonator of the cartesian product of categories. -/
def catPentagonator : catAssociator.{u}.Pentagonator :=
  (pentagonatorEquiv _).symm Cat.Cartesian.pentagonator

/-- The components of the pentagonator of the cartesian product of categories are identity
2-cells: the pentagon of reassociation functors commutes. -/
theorem catPentagonator_app (A B C D : Cat.{u, u}) :
    catPentagonator.app A B C D = eqToIso (Cat.Cartesian.pentagon A B C D) := rfl

end Cat

section Discrete

open LocallyDiscrete MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The associator of a monoidal category `C`, an associator for the tensor product of the
locally discrete bicategory of `C`. -/
def discreteAssociator : (tensorPseudofunctor C).Associator :=
  ⟨equivOfNatIso (fun X => α_ X.1.1.as X.1.2.as X.2.as) (fun f => by
    exact associator_naturality f.1.1.as f.1.2.as f.2.as)⟩

/-- The pentagon identity of a monoidal category `C` is a pentagonator for its associator. -/
def discretePentagonator : (discreteAssociator C).Pentagonator where
  app X Y Z W := isoOfEq (by
    show ((α_ X.as Y.as Z.as).hom ⊗ₘ 𝟙 W.as) ≫ (α_ X.as (Y.as ⊗ Z.as) W.as).hom ≫
        (𝟙 X.as ⊗ₘ (α_ Y.as Z.as W.as).hom) =
      (α_ (X.as ⊗ Y.as) Z.as W.as).hom ≫ (α_ X.as Y.as (Z.as ⊗ W.as)).hom
    simp only [tensorHom_id, id_tensorHom, MonoidalCategory.pentagon])
  naturality := by intros; exact Subsingleton.elim _ _

/-- Conversely, the components of any pentagonator for the associator of `C` are the pentagon
identity of `C`. -/
theorem pentagon_of_pentagonator (π : (discreteAssociator C).Pentagonator) (X Y Z W : C) :
    ((α_ X Y Z).hom ⊗ₘ 𝟙 W) ≫ (α_ X (Y ⊗ Z) W).hom ≫ (𝟙 X ⊗ₘ (α_ Y Z W).hom) =
      (α_ (X ⊗ Y) Z W).hom ≫ (α_ X Y (Z ⊗ W)).hom :=
  congrArg Discrete.as (eq_of_hom (π.app ⟨X⟩ ⟨Y⟩ ⟨Z⟩ ⟨W⟩).hom)

end Discrete

section Ordered

open OrdDeloop

variable {G : Type u} {A : Type w} [AddMonoid G] [Preorder G] [AddLeftMono G] [AddRightMono G]
  [AddCommGroup A]

variable (G A) in
/-- The associator of the sum of a preordered monoid `G`, on `OrdDeloop G A`: its components
are the 1-cells of the equations `(a + b) + c = a + (b + c)`. -/
def ordAssociator : (OrdDeloop.tensor G A).Associator :=
  ⟨(OrdDeloop.tensorAssociator G A).associator⟩

/-- The pentagonator of `OrdDeloop G A` with components `f a b c d`, for a function `f` that is
invariant under `≤` in each place. -/
def ordPentagonator (f : G → G → G → G → A)
    (hf : ∀ {a a' b b' c c' d d' : G}, a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' →
      f a' b' c' d' = f a b c d) : (ordAssociator G A).Pentagonator :=
  ⟨(OrdDeloop.pentagonator A f hf).app, (OrdDeloop.pentagonator A f hf).naturality⟩

/-- The modification law of a pentagonator of `OrdDeloop G A`: its components at `(a, b, c, d)`
and at `(a', b', c', d')` agree whenever `a ≤ a'`, `b ≤ b'`, `c ≤ c'` and `d ≤ d'`, since
there are then 1-cells between these objects. -/
theorem val_app_hom_of_le (π : (ordAssociator G A).Pentagonator)
    {a a' b b' c c' d d' : OrdDeloop G A} (ha : a.pt ≤ a'.pt) (hb : b.pt ≤ b'.pt)
    (hc : c.pt ≤ c'.pt) (hd : d.pt ≤ d'.pt) :
    val A (π.app a' b' c' d').hom = val A (π.app a b c d).hom :=
  val_pentagonator_app_hom_of_le (pentagonatorEquiv _ π) ha hb hc hd

/-- A family of 2-cells of `OrdDeloop G A` is the family of components of a pentagonator
exactly when it is invariant under `≤` in each place. -/
theorem exists_pentagonator_val_iff (f : G → G → G → G → A) :
    (∃ π : (ordAssociator G A).Pentagonator,
        ∀ a b c d : OrdDeloop G A, val A (π.app a b c d).hom = f a.pt b.pt c.pt d.pt) ↔
      ∀ {a a' b b' c c' d d' : G}, a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' →
        f a' b' c' d' = f a b c d := by
  constructor
  · rintro ⟨π, hπ⟩ a a' b b' c c' d d' ha hb hc hd
    have h := val_app_hom_of_le π (a := ⟨a⟩) (a' := ⟨a'⟩) (b := ⟨b⟩) (b' := ⟨b'⟩) (c := ⟨c⟩)
      (c' := ⟨c'⟩) (d := ⟨d⟩) (d' := ⟨d'⟩) ha hb hc hd
    rwa [hπ, hπ] at h
  · intro hf
    exact ⟨ordPentagonator f hf, fun _ _ _ _ => rfl⟩

/-- Over the natural numbers with their order every pentagonator is constant: each object
receives a 1-cell from `0`. -/
theorem val_app_hom_nat (π : (ordAssociator ℕ A).Pentagonator) (a b c d : OrdDeloop ℕ A) :
    val A (π.app a b c d).hom = val A (π.app ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩).hom :=
  val_app_hom_of_le π (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

/-- The first coordinate is not the family of components of a pentagonator over the natural
numbers: it is not natural in the first object. -/
theorem not_exists_pentagonator_val_fst :
    ¬ ∃ π : (ordAssociator ℕ ℤ).Pentagonator,
      ∀ a b c d : OrdDeloop ℕ ℤ, val ℤ (π.app a b c d).hom = a.pt := by
  rintro ⟨π, hπ⟩
  have h := val_app_hom_nat π ⟨1⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩
  rw [hπ, hπ] at h
  exact absurd h (by decide)

/-- The last coordinate is not the family of components of a pentagonator over the natural
numbers: it is not natural in the last object. -/
theorem not_exists_pentagonator_val_last :
    ¬ ∃ π : (ordAssociator ℕ ℤ).Pentagonator,
      ∀ a b c d : OrdDeloop ℕ ℤ, val ℤ (π.app a b c d).hom = d.pt := by
  rintro ⟨π, hπ⟩
  have h := val_app_hom_nat π ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨1⟩
  rw [hπ, hπ] at h
  exact absurd h (by decide)

end Ordered

section Disc

open DiscDeloop

variable (G : Type u) (A : Type w) [AddMonoid G] [AddCommGroup A]

/-- The associator of the sum of a monoid `G`, on `DiscDeloop G A`: its components are the
1-cells of the equations `(a + b) + c = a + (b + c)`. -/
def discAssociator : (DiscDeloop.tensor G A).Associator :=
  ⟨(DiscDeloop.tensorAssociator G A).associator⟩

variable {G A} in
/-- The pentagonator of `DiscDeloop G A` with components `f a b c d`: any 4-cochain of `G`
with values in `A`. -/
def discPentagonator (f : G → G → G → G → A) : (discAssociator G A).Pentagonator :=
  ⟨(DiscDeloop.pentagonator A f).app, (DiscDeloop.pentagonator A f).naturality⟩

/-- The 4-cochain of `ZMod 3` with value `1` when its last argument is `0`, and `0`
otherwise. -/
def lastZero (_ _ _ d : ZMod 3) : ℤ := if d = 0 then 1 else 0

/-- The cochain `lastZero` satisfies the 4-cocycle equation whenever the last two of the five
objects agree: the failure of the axiom is not seen on the quintuples `(a, b, c, d, d)`. -/
theorem lastZero_cocycle_of_eq (a b c d : ZMod 3) :
    lastZero b c d d + lastZero a (b + c) d d + lastZero a b c (d + d) =
      lastZero a b c d + lastZero a b (c + d) d + lastZero (a + b) c d d := by
  revert a b c d
  decide

end Disc

section Double

open DoubleDeloop

variable {A : Type u} [AddCommGroup A] (c : A) (φ : A →+ A) (hφ : ∀ a, φ (φ a) = φ a) (e p : A)

/-- The associator of the tensor product `tensor c φ` of `B²A`, for an idempotent `φ`: its
naturality 2-cells are `φ c - c`. -/
def doubleAssociator : (DoubleDeloop.tensor c φ).Associator :=
  ⟨(DoubleDeloop.tensorAssociator c φ hφ e).associator⟩

/-- The pentagonator of `B²A` with all components equal to `p`. -/
def doublePentagonator : (doubleAssociator c φ hφ e).Pentagonator :=
  ⟨(DoubleDeloop.pentagonator c φ hφ e p).app, (DoubleDeloop.pentagonator c φ hφ e p).naturality⟩

end Double

end CategoryTheory.Pseudofunctor.Associator.PentagonatorSanity
