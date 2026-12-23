/-
The maps induced by the quantum Frobenius on framed and closed character varieties.
-/
import Canon.ChainFactorization.ClassicalCharacterVariety
import Canon.ChainFactorization.ClassicalFunctions
import Canon.ChainFactorization.HamiltonianReduction
import Canon.QuantumGroup.FrobeniusPullback

/-!
# The quantum Frobenius on character varieties

Factorisation homology of the surface turns the functor `Fr^* : Rep(G) → Rep_q(G)` into a map
from the functions on the framed character variety to the moduli algebra, and into one from the
functions on the character variety of the closed surface to the quantised character variety.  The
first is fixed by its values on the entries of the tautological matrices, the second by the first.

## Main definitions

* `ChainFactorization.IsFrobeniusMap D g Fr`: `Fr` is the map of the surface with boundary.
* `ChainFactorization.IsReducedFrobeniusMap D g FrS`: `FrS` is the map of the closed surface.
-/

noncomputable section

open CategoryTheory QuantumGroup TensorProduct

namespace ChainFactorization

open ClassicalCharacterVariety

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

variable (D g) in
/-- The algebra map `Fr` from `O(G ^ (2 g))` to the moduli algebra of `S°` **is induced by the
quantum Frobenius**: for a representation `V` of `G`, the coefficient `φ (x v)` of the `n`-th
points `x_n`, `y_n` goes to the entry at `(v, φ)` of the matrix of `b n`, respectively of the
inverse of `a n`, on the pull-back `Fr^* V`.  At most one map has these values
(`StatementNotions.SmallHopf.eq_of_isFrobeniusMap`), and it is injective
(`ShortProofs.CharacterVariety.Model.injective_of_isFrobeniusMap`).

The functor `Fr^*` is braided when the root of `q` that the braiding uses has `ℓ`-th power `1`, for
the order `ℓ` of `q`.  Then these are the values of the map that the functor induced by `Fr^*` on
factorisation homology gives: `FurtherNotions.CoefficientChange.isFrobeniusMap_iff`.  In this case there
is such a map, and its values are central: `StatementNotions.SmallHopf.range_le_center`.

See more: ganev-jordan-safronov p.38
Convention: (4.1) on coefficients, which span `O(G)` in each factor (proved: `Fr^*`, if braided, induces it); `x_n`, `y_n` are `b n` and the inverse of `a n`, so that the moment maps correspond; the order of `q` is asserted to be one at which Lusztig's `Fr` exists (odd, above `1`, prime to the symmetrisers). -/
def IsFrobeniusMap (Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g) : Prop :=
  ∃ hq : G.IsFrobeniusOrder q,
    ∀ (V : ClassicalRep G ℂ) (hV : Module.Finite ℂ V.V) (n : Fin g) (v : V.V)
      (φ : Module.Dual ℂ V.V),
      haveI := hV
      let W : FreeLusztigRep G ℂ q :=
        ⟨((ReductiveDatum.frobeniusPullback hq).obj V).obj, hV, Module.Free.of_divisionRing ℂ V.V⟩
      let ξ : Module.Dual ℂ (Module.End ℂ W.obj.V) := φ ∘ₗ LinearMap.applyₗ (R := ℂ) v
      Fr ((universalPoint (ClassicalFunctions G) g (.inl n)).hom
          (ClassicalFunctions.coeff V v φ)) = entriesOf (loopMatrix D g (.b n) W) ξ ∧
        Fr ((universalPoint (ClassicalFunctions G) g (.inr n)).hom
          (ClassicalFunctions.coeff V v φ)) = entriesOf (loopMatrix D g (.aInv n) W) ξ

variable (D g) in
/-- The algebra map `FrS` from the functions on the character variety of the closed surface to
the quantised character variety **is induced by the quantum Frobenius**: it is the one to which
the map `Fr` of the surface with boundary descends along the two Hamiltonian reductions.  An
invariant function, the restriction of a function `f` on `G ^ (2 g)`, goes to the class of `Fr f`.
At a root of unity of the source's kind exactly one map is induced so, for every group and every
genus (`ChainFactorization.existsUnique_isReducedFrobeniusMap`).  The functor that `Fr^*` induces on
the factorisation homology of the closed surface takes the endomorphism of the distinguished object
that an invariant function `f` gives to the one that `Fr f` gives:
`FurtherNotions.CoefficientChange.exists_changeEnd_reducedFrobenius`.

See more: ganev-jordan-safronov p.38
See more: ganev-jordan-safronov p.39
See more: ganev-jordan-safronov p.41
Convention: the source's pointed functor of the closed surface on endomorphisms of the distinguished objects, read through their identification with the reductions: a function goes to the class of `Fr f` in `A / I`; that this class is invariant is thereby asserted. -/
def IsReducedFrobeniusMap
    (FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g) : Prop :=
  ∃ Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g, IsFrobeniusMap D g Fr ∧
    ∀ f : FramedRing (ClassicalFunctions G) g,
      ∀ hf : RepRing.mk (ClassicalFunctions G) g f ∈ CoordinateRing (ClassicalFunctions G) g,
        (FrS ⟨RepRing.mk (ClassicalFunctions G) g f, hf⟩).1 = Submodule.Quotient.mk (Fr f)

end ChainFactorization

end
