import Canon.LanglandsSatake.ExternalProduct
import Canon.LanglandsSatake.GraphLift
import Canon.LanglandsSatake.PairingAssociativity
import Canon.LanglandsStatement.Satake.SatakeCategory
import Canon.Lemmas.LanglandsSatake.GraphComposition.Laws
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Data.Set.Function

/-!
# Convolution pairings

The torsors of loops modulo congruence arcs over bounded parts of the affine Grassmannian sit in
the graph ambients, and a D-module `A` of the Satake category gives modules `L A` on them, the lifts `graphLift`.  The
multiplication `μ` of these torsors lifts the convolution map, so the convolution `A ⋆ B` is the
object with `L (A ⋆ B)` the lowest direct image of `L A ⊠ L B` along `μ`.  In adjoint form this is
a universal family of classes `μ^* L (A ⋆ B) → L A ⊠ L B`, and the associativity of convolution is
the one under which these classes agree on the threefold product.

## Main definitions

* `LanglandsSatake.IsConvolutionPairing`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- The product of two graph ambients is smooth. -/
theorem smooth_graphAmbient_prod (a b c e : ℕ) :
    Smooth (graphAmbient ρ a b ⨯ graphAmbient ρ c e).hom := by
  have := isMultiplicative_smooth.{u}
  have h := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @Smooth.{u}
  exact ObjectProperty.prop_prod (MorphismProperty.overObj @Smooth.{u}) _ _
    (smooth_graphAmbient ρ a b) (smooth_graphAmbient ρ c e)

attribute [local instance] smooth_graphAmbient_prod

/-- A module at level `c` has level `N` when it vanishes off finitely many Schubert varieties of
cocharacters of level `N`. -/
def VanishesOffLevel (N c : ℕ)
    (Y : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))) : Prop :=
  ∃ S : Finset (X →+ ℤ), (∀ l ∈ S, ρ.IsBounded N (P.loopPoint l)) ∧
    ∀ O : (ρ.latticeAmbient c k).left.Opens,
      Disjoint (O : Set (ρ.latticeAmbient c k).left) (⋃ l ∈ S, ρ.schubertVariety P c l) →
        IsZeroOn Y O

/-- The lifts `L A ⊠ L B` of the members of two objects to the graph ambients of the windows
`b < c` and `a < b`. -/
abbrev liftPair (A B : ρ.SatakeCategory P) (a b c : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ a b)) :=
  ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
    ((graphLift ρ b c).obj (StableSystem.obj A.obj c))).obj ((graphLift ρ a b).obj (StableSystem.obj B.obj b))

variable [MonoidalCategory (ρ.SatakeCategory P)]
  (ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n)

/-- The classes `ψ` are natural: for the representatives of maps they commute with them from some
gap between the levels on. -/
def IsNaturalPairing : Prop :=
  ∀ (A A' B B' : ρ.SatakeCategory P) (f : A ⟶ A') (g : B ⟶ B')
    (fs : StableSystem.compatibleFamilies k A.obj A'.obj)
    (gs : StableSystem.compatibleFamilies k B.obj B'.obj)
    (hs : StableSystem.compatibleFamilies k (A ⊗ B).obj (A' ⊗ B').obj),
    StableSystem.Hom.mk fs = f.hom → StableSystem.Hom.mk gs = g.hom →
    StableSystem.Hom.mk hs = (f ⊗ₘ g).hom →
    ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ →
      gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map (hs.1 c)))
          (ψ A' B' a b c) =
        gradedPost (ψ A B a b c)
          (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).map ((graphLift ρ b c).map (fs.1 c))).app _ ≫
            ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj _).map ((graphLift ρ a b).map (gs.1 b)))

/-- The classes `ψ` are universal: from some gap between the levels on they live in the right
codimensions, and following them is a bijection from the maps `Y ⟶ A ⊗ B` at level `c`, `Y` an
object of the Satake category of level `c - a`, to the classes `μ^* L Y → L A ⊠ L B`. -/
def IsUniversalPairing : Prop :=
  ∀ A B : ρ.SatakeCategory P, ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ →
    ∀ Y, ρ.IsSatakeModule P c Y → VanishesOffLevel ρ P (c - a) c Y →
      Set.BijOn
        (fun f : Y ⟶ StableSystem.obj (A ⊗ B).obj c =>
          gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f)) (ψ A B a b c))
        Set.univ
        (codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b)) ((graphLift ρ a c).obj Y)
          (liftPair ρ P A B a b c) : Set _)

/-- The associativity constraint of the product is the one given by the threefold product: the
classes of the two bracketings agree on the product of three graph ambients along it. -/
def IsAssociativePairing : Prop :=
  ∀ (A B C : ρ.SatakeCategory P)
    (αs : StableSystem.compatibleFamilies k ((A ⊗ B) ⊗ C).obj (A ⊗ (B ⊗ C)).obj),
    StableSystem.Hom.mk αs = (α_ A B C).hom.hom →
    ∃ n₀, ∀ a b c e, b ≥ a + n₀ → c ≥ b + n₀ → e ≥ c + n₀ →
      IsAssociatedPairings externalProduct (fun U V => externalPairing U V) (graphComp ρ b c e) (graphComp ρ a b e)
        (graphComp ρ a b c) (graphComp ρ a c e) (graphComp_assoc ρ a b c e).symm
        (ψ A B b c e) (ψ (A ⊗ B) C a b e) (ψ B C a b c) (ψ A (B ⊗ C) a c e)
        ((graphLift ρ a e).map (αs.1 e))

/-- The classes `ψ` exhibit the product of the monoidal category as convolution with its
associativity: they are natural classes `μ^* L (A ⊗ B) → L A ⊠ L B` along the multiplications `μ`
of the loop torsors, universal among such classes in the codimensions of `μ`, and the
associativity constraint carries those of one bracketing to those of the other on the threefold
product.

See more: zhu-intro-affine-grassmannians p.58, zhu-intro-affine-grassmannians p.60
Convention: G is reductive in the source, else a stated default; levels a ≤ b ≤ c far apart stand for the ind-scheme; A ⋆ B = m_!(A ⊠~ B) = m_* is read by adjunction as the universal class μ^* L(A ⋆ B) → L A ⊠ L B on torsors, tested on perverse sheaves; associativity: equal composite classes on three torsors. -/
def IsConvolutionPairing : Prop :=
  IsNaturalPairing ρ P ψ ∧ IsUniversalPairing ρ P ψ ∧
    IsAssociativePairing ρ P ψ

end LanglandsSatake

end
