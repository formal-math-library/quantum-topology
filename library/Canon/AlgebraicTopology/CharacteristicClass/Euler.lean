/-
The pair of a vector bundle and its nonzero vectors, and ordinary cohomology with cup products.
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Topology.Category.TopPair
import Mathlib.Topology.VectorBundle.Basic
import Canon.AlgebraicTopology.GeneralizedCohomology.Basic

/-!
# The Thom pair of a bundle, and ordinary cohomology with cup products

For a bundle `E` over `B` with a zero in every fibre, the deleted total space `E₀` is the set of
the nonzero vectors.  The Thom pair is `(E, E₀)`, and the pair of a fibre is the fibre with its
nonzero vectors.

An ordinary cohomology theory with cup products is one with products of absolute classes and of
an absolute with a relative class, compatible with the connecting homomorphisms.

## Main definitions

* `Bundle.nonzeroVectors`, `Bundle.nonzeroVectorsFiber`: the nonzero vectors of a bundle and of one
  fibre.
* `Bundle.thomPair`, `Bundle.fiberPair`: the pairs of the total space and of a fibre with their
  nonzero vectors.
* `Bundle.fiberPairIncl`: the inclusion of the pair of a fibre into the Thom pair.
* `OrdinaryCohomologyWithCup M`: an ordinary cohomology theory with cup products.
-/

universe u

open CategoryTheory Opposite Bundle TopPair

namespace Bundle

variable {B : Type u} (F : Type u) (E : B → Type u)

/-- The deleted total space: the vectors of the total space that are not the zero of their
fibre. -/
def nonzeroVectors [∀ b, Zero (E b)] : Set (TotalSpace F E) :=
  {x | x.2 ≠ 0}

/-- The nonzero vectors of the fibre over `b`. -/
def nonzeroVectorsFiber [∀ b, Zero (E b)] (b : B) : Set (TotalSpace F E) :=
  TotalSpace.proj ⁻¹' {b} ∩ nonzeroVectors F E

/-- The Thom pair: the total space with the deleted total space. -/
abbrev thomPair [∀ b, Zero (E b)] [TopologicalSpace (TotalSpace F E)] : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (TotalSpace F E)) (nonzeroVectors F E)

/-- The pair of the fibre over `b`, with the topology of the total space, and its nonzero
vectors. -/
abbrev fiberPair [∀ b, Zero (E b)] [TopologicalSpace (TotalSpace F E)] (b : B) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of ↥(TotalSpace.proj ⁻¹' {b} : Set (TotalSpace F E)))
    {x | x.1 ∈ Set.range (thomPair F E).map}

/-- The inclusion of the pair of the fibre over `b` into the Thom pair `(E, E₀)`.

See more: standard textbooks -/
def fiberPairIncl [∀ b, Zero (E b)] [TopologicalSpace (TotalSpace F E)] (b : B) :
    fiberPair F E b ⟶ thomPair F E :=
  TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun x => ⟨x.1.1, by
        obtain ⟨a, ha⟩ := x.2
        rw [← ha]
        exact a.2⟩,
      Topology.IsInducing.subtypeVal.continuous_iff.2 (by
        show Continuous fun x : (fiberPair F E b).snd => (x.1.1 : TotalSpace F E)
        exact continuous_subtype_val.comp continuous_subtype_val)⟩) (by ext; rfl)

end Bundle

/-- An ordinary cohomology theory `A` with coefficients `M` and with cup products: products of the
classes of a space, which make `A*(X)` a graded-commutative ring, and products `x ∪ y` in
`Aᵏ⁺ⁿ(X, Y)` of an absolute class `x` in `Aᵏ(X)` with a relative class `y` in `Aⁿ(X, Y)`.  The
relative products are natural, unital and associative, restrict to the absolute ones, and are
compatible with the connecting homomorphism `δ : Aⁿ(Y) → Aⁿ⁺¹(X, Y)`: `δ(i* x ∪ y) = (-1)ᵏ x ∪ δ y`
for `x` in `Aᵏ(X)`, `y` in `Aⁿ(Y)` and the inclusion `i : Y → X`.

See more: standard textbooks
Convention: theory and products by axioms, singular cohomology with the cup product of cochains being one (a test); the absolute class stands first, so that δ(i* x ∪ y) = (-1)ᵏ x ∪ δ y; any coefficients M, which the products make a ring. -/
structure OrdinaryCohomologyWithCup (M : Type u) [AddCommGroup M]
    extends OrdinaryCohomologyTheory.{u} M, MultiplicativeCohomologyTheory.{u} where
  /-- The product `Aᵏ(X) × Aⁿ(X, Y) → Aᵐ(X, Y)`, where `m = k + n`. -/
  relCup (P : TopPair.{u}) {k n m : ℤ} (h : k + n = m) :
    (incl.op ⋙ A k).obj (op P.fst) →+ (A n).obj (op P) →+ (A m).obj (op P)
  /-- Naturality: `f*(x ∪ y) = f* x ∪ f* y`. -/
  map_relCup {P Q : TopPair.{u}} (f : P ⟶ Q) {k n m : ℤ} (h : k + n = m) (x y) :
    ((A m).map f.op).hom (relCup Q h x y) =
      relCup P h (((incl.op ⋙ A k).map (Hom.fst f).op).hom x) (((A n).map f.op).hom y)
  /-- `1 ∪ y = y`. -/
  one_relCup (P : TopPair.{u}) {n : ℤ} (h : 0 + n = n) (y : (A n).obj (op P)) :
    relCup P h (one P.fst) y = y
  /-- `(x ∪ y) ∪ z = x ∪ (y ∪ z)`. -/
  mul_relCup (P : TopPair.{u}) {k l n kl ln m : ℤ} (h₁ : k + l = kl) (h₂ : kl + n = m)
    (h₃ : l + n = ln) (h₄ : k + ln = m) (x y z) :
    relCup P h₂ (mul P.fst h₁ x y) z = relCup P h₄ x (relCup P h₃ y z)
  /-- The restriction of `x ∪ y` to `A*(X)` is the product of `x` and the restriction of `y`. -/
  relCup_restrict (P : TopPair.{u}) {k n m : ℤ} (h : k + n = m) (x y) :
    ((A m).map (j P).op).hom (relCup P h x y) = mul P.fst h x (((A n).map (j P).op).hom y)
  /-- Compatibility with the connecting homomorphism: `x ∪ δ y = (-1)ᵏ δ(i* x ∪ y)`. -/
  relCup_δ (P : TopPair.{u}) {k n m : ℤ} (h : k + n = m) (h' : k + (n + 1) = m + 1) (x)
    (y : (incl.op ⋙ A n).obj (op P.snd)) :
    relCup P h' x (((δ n).app (op P)).hom y) =
      (k.negOnePow : ℤ) • ((δ m).app (op P)).hom
        (mul P.snd h (((incl.op ⋙ A k).map P.map.op).hom x) y)
