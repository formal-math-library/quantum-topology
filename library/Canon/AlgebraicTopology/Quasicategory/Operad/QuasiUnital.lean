import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Quasi-units and algebras over ∞-operads

Non-unital monoid objects of a monoidal category and their quasi-units, and the simplicial sets of
algebra objects over an ∞-operad: the non-unital commutative ones and the augmented ones.
-/

universe u v

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace CategoryTheory

namespace FinPointed

instance : surjective.IsMultiplicative where
  id_mem _ y := ⟨y, rfl⟩
  comp_mem f g hf hg z := by
    obtain ⟨y, rfl⟩ := hg z
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, rfl⟩

/-- The category of finite pointed sets and surjective pointed maps. -/
abbrev Surj : Type := WideSubcategory surjective

end FinPointed

variable (D : Type u) [Category.{v} D] [MonoidalCategory D]

/-- An object of a monoidal category with an associative multiplication. -/
structure NonUnitalMon where
  /-- The underlying object. -/
  X : D
  /-- The multiplication. -/
  mul : X ⊗ X ⟶ X
  mul_assoc : mul ▷ X ≫ mul = (α_ X X X).hom ≫ X ◁ mul ≫ mul

namespace NonUnitalMon

variable {D}

/-- A morphism of the underlying objects that commutes with the multiplications. -/
@[ext] structure Hom (A B : NonUnitalMon D) where
  /-- The underlying morphism. -/
  hom : A.X ⟶ B.X
  mul_hom : A.mul ≫ hom = (hom ⊗ₘ hom) ≫ B.mul

instance : Category (NonUnitalMon D) where
  Hom := Hom
  id A := ⟨𝟙 A.X, by
    simp only [Category.comp_id, id_tensorHom_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [← Category.assoc, f.mul_hom, Category.assoc, g.mul_hom, ← tensorHom_comp_tensorHom,
      Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

variable (A : NonUnitalMon D) (u : 𝟙_ D ⟶ A.X)

/-- Multiplication with `u` on the left is the identity. -/
def IsLeftUnit : Prop := (λ_ A.X).inv ≫ u ▷ A.X ≫ A.mul = 𝟙 A.X

/-- Multiplication with `u` on the right is the identity. -/
def IsRightUnit : Prop := (ρ_ A.X).inv ≫ A.X ◁ u ≫ A.mul = 𝟙 A.X

/-- The morphism `u` is a quasi-unit: a left unit and a right unit. -/
def IsQuasiUnit : Prop := A.IsLeftUnit u ∧ A.IsRightUnit u

/-- The non-unital monoid object has a quasi-unit. -/
def IsQuasiUnital : Prop := ∃ u, A.IsQuasiUnit u

/-- The homomorphism carries some quasi-unit of `A` to a quasi-unit of `B`. -/
def Hom.IsQuasiUnital {A B : NonUnitalMon D} (f : Hom A B) : Prop :=
  ∃ u, A.IsQuasiUnit u ∧ B.IsQuasiUnit (u ≫ f.hom)

end NonUnitalMon

end CategoryTheory

namespace SSet

variable {C O X : SSet.{u}} {D : Type u} [Category.{u} D] [MonoidalCategory D]

/-- The largest subcomplex of `X` all of whose edges are sent by `σ` to quasi-unital homomorphisms.
-/
def quasiUnitalAlgebras (σ : X ⟶ nerve (NonUnitalMon D)) : X.Subcomplex :=
  Subcomplex.largestWith X 1 fun e =>
    NonUnitalMon.Hom.IsQuasiUnital (ComposableArrows.hom (σ.app _ e))

/-- The non-unital commutative algebras of `q`: the maps to `C` over `N(Fin∗)` from the subcomplex
of `N(Fin∗)` with surjective edges, all vertices of which preserve inert edges. -/
def nonunitalCommAlgebras (q : C ⟶ finPointedNerve.{u}) :=
  nonunitalAlgebras (𝟙 finPointedNerve.{u}) q (𝟙 _)

/-- The `O`-algebra objects of `C`: the simplicial set of the sections `O ⟶ C` of `q` that preserve
inert edges. -/
def algebraObjects (q : C ⟶ O) (pO : O ⟶ finPointedNerve.{u}) :
    (relativeFunctorSpace (𝟙 O) q).Subcomplex :=
  edgePreservingFunctors (𝟙 O) q (IsInertOver pO) (IsInertOver (q ≫ pO))

/-- The map `A` sends every edge that starts over `⟨0⟩` to a `q`-coCartesian edge. -/
def IsTrivialAlgebra (q : C ⟶ O) (pO : O ⟶ finPointedNerve.{u}) (A : O ⟶ C) : Prop :=
  ∀ e : O _⦋1⦌, pO.app _ (O.δ 1 e) = finStarVertex 0 → IsCocartesianEdge q (A.app _ e)

/-- The augmented algebras: the arrows of algebra objects whose target is a trivial algebra, as a
simplicial set. -/
def augmentedAlgebras (q : C ⟶ O) (pO : O ⟶ finPointedNerve.{u}) :
    ((ihom Δ[1]).obj (algebraObjects q pO : SSet.{u})).Subcomplex :=
  fullSubcomplex _ fun f => IsTrivialAlgebra q pO (relativeFunctorSpace.toHom
    ((algebraObjects q pO).ι.app _ ((evalArrow _ 1).app _ f)))

end SSet
