/-
The regular functions of a projective variety.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.ComplexVariety
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Quotient

/-!
# The regular functions of a projective variety

A complex projective variety is given in this library as a Zariski closed set of pairs of subspaces.
Its regular functions are locally the quotients of polynomials in the Plücker coordinates.

## Main definitions

* `FurtherNotions.pairFunctions Z`: the Zariski topology and the regular functions of such a set `Z`.
-/

open Module MvPolynomial Module.Grassmannian Topology TopologicalSpace

noncomputable section

namespace FurtherNotions

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}

variable (V a b) in
/-- The **Zariski topology** of a product of two Grassmannians: the closed sets are given by
polynomials in the Plücker coordinates. -/
@[instance_reducible]
def zariskiPairTopology : TopologicalSpace (Grassmannian ℂ V a × Grassmannian ℂ V b) :=
  .ofClosed {C | IsZariskiClosedPair C} ⟨{1}, by simp⟩
    (fun C hC => by
      rw [Set.sInter_eq_iInter]
      exact WeightFiltration.isZariskiClosedPair_iInter fun k => hC k.2)
    fun _ h _ h' => WeightFiltration.isZariskiClosedPair_union h h'

/-- The **regular functions** of a projective variety `Z`, with its Zariski topology: a function on
a Zariski open set is regular when near every point it is a quotient of two polynomials in the
Plücker coordinates, with a denominator that is nowhere zero there. For subspaces of `ℂ^n` they are
the functions on complex points given by sections of a reduced closed subscheme of the product of
the two Grassmannian schemes (`FurtherNotions.exists_homeomorph_pred_pairFunctions_iff`).

See more: standard textbooks
Convention: the variety is a Zariski closed subset of a product of two Grassmannians, which contains every projective space and is closed in one by the Plücker and Segre embeddings; it need not be irreducible. -/
def pairFunctions (Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)) : SpaceWithFunctions Z :=
  ⟨.induced (↑) (zariskiPairTopology V a b), TopCat.PrelocalPredicate.sheafify
    { pred := fun {T} z => ∃ P Q : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ, ∀ (y : T) φ ψ,
        y.1.1.1.IsCoframe φ → y.1.1.2.IsCoframe ψ →
          eval (pairCoord φ ψ) Q ≠ 0 ∧ z y = eval (pairCoord φ ψ) P / eval (pairCoord φ ψ) Q
      res := fun i _ ⟨P, Q, h⟩ => ⟨P, Q, fun y => h ⟨y, i.le y.2⟩⟩ }⟩

end FurtherNotions
