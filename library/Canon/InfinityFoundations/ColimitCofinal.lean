import Canon.InfinityCat.Colimit
import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# Functors that do not change colimits

A functor `f : C ⟶ D` of ∞-categories is cofinal, in the sense of colimits, when restricting a
diagram on `D` along `f` changes neither the existence nor the value of its colimit: a colimit
cocone stays one when restricted along `f`, so that its vertex is also the colimit of the
restricted diagram.

## Main definitions

* `InfinityFoundations.IsCofinalForColimits f`: restriction along `f` preserves and detects the
  existence of colimits, and carries colimit cocones to colimit cocones.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace InfinityFoundations

variable {C D : SSet.{u}}

/-- A functor `f : C ⟶ D` is *cofinal for colimits* if, for every ∞-category `E` and every
diagram `p : D ⟶ E`, the diagram `p` has a colimit exactly when `f ≫ p` has one, and the
restriction along `f` of every colimit cocone of `p` is a colimit cocone of `f ≫ p`.  For every map
of simplicial sets this is the same as being cofinal in the sense of right fibrations, which is
`InfinityCat.IsCofinal` (`InfinityFoundations.isCofinalForColimits_iff_isCofinal`).

The canonical map from the colimit of `f ≫ p` to that of `p`, which is induced by that restricted
cocone, is then an equivalence.

See more: lurie-htt p.244 ; lurie-htt p.254
Convention: E ranges over the ∞-categories in the universe of C and D; besides condition (3) of p.244, existence of colimits is asked in both directions, as p.254's colim(p ∘ f) ≃ colim(p) means, and follows from the equivalent condition (2). -/
def IsCofinalForColimits (f : C ⟶ D) : Prop :=
  ∀ (E : SSet.{u}) [E.Quasicategory] (p : D ⟶ E),
    ((∃ (h : D ⊗ Δ[1] ⟶ E) (x : E _⦋0⦌), SSet.ι₀ ≫ h = p ∧ InfinityCat.IsColimitCocone h x) ↔
      ∃ (h' : C ⊗ Δ[1] ⟶ E) (x' : E _⦋0⦌),
        SSet.ι₀ ≫ h' = f ≫ p ∧ InfinityCat.IsColimitCocone h' x') ∧
    ∀ (h : D ⊗ Δ[1] ⟶ E) (x : E _⦋0⦌), SSet.ι₀ ≫ h = p → InfinityCat.IsColimitCocone h x →
      InfinityCat.IsColimitCocone ((f ▷ Δ[1]) ≫ h) x

end InfinityFoundations
