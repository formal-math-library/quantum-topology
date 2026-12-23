import Canon.AlgebraicGroup.RepresentationRingSL
import Canon.Comodule.Monoidal
import Canon.GroupCohomology.Cocycle3
import Canon.QuantumGroup.OqSL
import Canon.QuantumGroup.OqSL.CenterGrading
import Canon.TensorCat.Basic
import Canon.TensorCat.Categorification
import Canon.TensorCat.CocycleTwist
import Canon.TensorCat.Functor
import Canon.TensorCat.Grothendieck
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# The Kazhdan–Wenzl theorem

The statement `KazhdanWenzl.categorifications_of_representation_ring` classifies the
categorifications over `ℂ` of the representation ring of `SL_n`: they are the categories of
finite-dimensional comodules over the quantized coordinate rings `O_q(SL_n)`, with the
associativity constraint twisted by a 3-cocycle on the group `ℤ/n` of characters of the centre.
-/

universe v u

namespace KazhdanWenzl

open CategoryTheory TensorCat QuantumGroup groupCohomology AlgebraicGroup

/-- The Kazhdan–Wenzl theorem. Let `n ≥ 2`. The representation ring of `SL_n` over `ℂ` is taken
with its basis of the classes of the irreducible representations,
`AlgebraicGroup.SLn.irreducibleClasses n`. For a nonzero complex number `q` the category of
finite-dimensional comodules over `O_q(SL_n)` is graded by the group `ℤ/n` of characters of the
centre of `SL_n`, and for a normalized 3-cocycle `ω` on `ℤ/n` with values in `ℂˣ` its twist by
`ω` has the same tensor product and the associativity isomorphisms multiplied by the values of
`ω`.

* If `q` is not a root of unity, then for every `ω` the twist is a categorification of the
  representation ring of `SL_n`: a semisimple tensor category over `ℂ` (abelian, rigid, with
  finite-dimensional spaces of morphisms and bilinear tensor product, and with scalar
  endomorphisms of the unit object) whose Grothendieck ring is isomorphic to the
  representation ring by an isomorphism that matches the classes of the simple objects with
  the classes of the simple representations. The same holds for the category of comodules
  itself, which is the case of the trivial cocycle.
* Conversely every categorification over `ℂ` of the representation ring of `SL_n` is equivalent,
  by a `ℂ`-linear monoidal equivalence, to such a twist, for some `q` that is not a root of
  unity or satisfies `q ^ 2 = 1` and some normalized 3-cocycle `ω`.

Convention: the representations of `SL_n` are the comodules over its coordinate ring `OqSL ℂ 1 n`; the character group of the centre is `ℤ/n`, the vector comodule having degree `1`, so highest weight `λ` has degree `|λ|` mod `n`; a class in `H³` is given by a normalized cocycle representing it.

Catalogue: qt-thm-kazhdan-wenzl-theorem
First proved or stated (we believe): Kazhdan, Wenzl (1993), Reconstructing monoidal categories. -/
theorem categorifications_of_representation_ring (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (∀ q : ℂˣ, ¬ IsOfFinOrder q →
      (IsTensor ℂ (FDComod ℂ (OqSL ℂ q n).1) ∧
        ∃ i : SLn.RepresentationRing n ≃+*
            GrothendieckRing (FDComod ℂ (OqSL ℂ q n).1),
          IsSemisimpleCategorification ℂ (FDComod ℂ (OqSL ℂ q n).1)
            (SLn.irreducibleClasses n) i) ∧
      ∀ (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → ℂˣ)
        (hω : IsNormalizedMulCocycle₃ ω),
        IsTensor ℂ ((OqSL.centerGrading q n).Twist ω hω.1).1 ∧
          ∃ i : SLn.RepresentationRing n ≃+*
              GrothendieckRing ((OqSL.centerGrading q n).Twist ω hω.1).1,
            IsSemisimpleCategorification ℂ ((OqSL.centerGrading q n).Twist ω hω.1).1
              (SLn.irreducibleClasses n) i) ∧
    ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C],
      IsTensor ℂ C →
      (∃ i : SLn.RepresentationRing n ≃+* GrothendieckRing C,
        IsSemisimpleCategorification ℂ C (SLn.irreducibleClasses n) i) →
      ∃ (q : ℂˣ)
        (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → ℂˣ)
        (hω : IsNormalizedMulCocycle₃ ω),
        (¬ IsOfFinOrder q ∨ q ^ 2 = 1) ∧
          IsTensorEquivalent ℂ C ((OqSL.centerGrading q n).Twist ω hω.1).1 :=
  sorry

end KazhdanWenzl
