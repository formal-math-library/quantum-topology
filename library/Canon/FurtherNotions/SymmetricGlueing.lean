/-
Modular functors whose glueing isomorphisms do not depend on the order of the two points.
-/
import Canon.Bordism.ModularFunctor
import Canon.FurtherNotions.ExchangedGlueing

/-!
# Symmetric glueing

A surface glued at the points `(p, q)` is also glued at `(q, p)`, by the inverse glueing map.  The
axioms of a modular functor do not compare the glueing isomorphisms for the two orders, and
multiplying the glueing isomorphisms by one scalar for each label keeps these axioms.  When the
two orders are asked to agree, the scalars of a label and of its dual are tied to each other.

## Main definition

* `FurtherNotions.HasSymmetricGlueing`: the modular functors with symmetric glueing.
-/

open BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped Manifold

namespace FurtherNotions

/-- The modular functor `V` has **symmetric glueing**: its glueing isomorphisms do not depend on
which of the two points of a glueing comes first.  The component with the label `μ` at `p` and
`μ̂` at `q` of a vector on the glued surface is the same for the glueing at `(p, q)` and for the
glueing at `(q, p)` with the points exchanged.  Only when `μ` is its own dual may the two
components differ, by a sign `ε μ` which depends on `μ` alone.  Bakalov and Kirillov compare the two
glueings through a symmetric structure of the glueing object: `V` satisfies their axiom exactly if a
rescaling of `V` has symmetric glueing (`FurtherNotions.exists_hasExchangeScalars_iff`).  The sign
cannot be avoided: every modular functor of the vacua of `sl(2)` has the sign `-1` at the label of
weight one (`FurtherNotions.glueIso_eq_neg`).

See more: standard textbooks
Convention: the axiom of symmetric glueing in Bakalov and Kirillov's definition of a modular functor, here a property, since the axioms MF1 to MF5 do not compare the two orders; two exchanges cancel, so for a self-dual label the exchange may be a sign, which no choice of the glueing isomorphisms removes. -/
def HasSymmetricGlueing {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ) :
    Prop :=
  ∃ ε : Λ → ℤˣ, (∀ μ, LabelSet.dual μ ≠ μ → ε μ = 1) ∧
    ∀ ⦃S S' : MarkedSurface⦄ ⦃p q : S.points⦄
      ⦃c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))⦄
      ⦃c' : Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))⦄
      (G : S.Glueing p q c S') (G' : S.Glueing q p c' S'), IsExchangedGlueing G G' →
      ∀ (l : S'.points → Λ) (μ : Λ)
        (ι : Labeled.mk S (G.label l μ) ⟶ Labeled.mk S (G'.label l (LabelSet.dual μ))),
        ι.toMorphism = Morphism.id S → ∀ x : V.obj (Labeled.mk S' l),
          V.map ι (V.glueIso G l x μ) = ε μ • V.glueIso G' l x (LabelSet.dual μ)

end FurtherNotions
