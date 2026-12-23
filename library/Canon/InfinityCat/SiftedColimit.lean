import Canon.InfinityCat.Cofinal
import Canon.InfinityCat.Colimit
import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# Sifted colimits

A sifted colimit in a quasi-category is a colimit of a diagram whose indexing simplicial set is
sifted, that is, nonempty with cofinal diagonal (`InfinityCat.IsSifted`).
-/

namespace InfinityCat

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

/-- A vertex `x` of a quasi-category `C` is a *sifted colimit* of a diagram `p : K ⟶ C` if the
indexing simplicial set `K` is sifted and `x` is a colimit of `p`: some colimit cocone with
vertex `x` restricts to `p`.

See more: gepner-haugseng-enriched p.7
See more: gepner-haugseng-enriched p.7 -/
def IsSiftedColimit {K C : SSet.{u}} [Quasicategory C] (p : K ⟶ C) (x : C _⦋0⦌) : Prop :=
  IsSifted K ∧ ∃ h : K ⊗ Δ[1] ⟶ C, ι₀ ≫ h = p ∧ IsColimitCocone h x

end InfinityCat
