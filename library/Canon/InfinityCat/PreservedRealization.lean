/-
Geometric realisations and totalisations of one object that a functor preserves.
-/
import Canon.AlgebraicTopology.Quasicategory.Limit
import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.SplitSimplicialObject

/-!
# Simplicial objects with a colimit that a functor preserves

For a functor `G` and a simplicial object `V` of its domain: `V` has a colimit, its geometric
realisation, and `G` carries it to a colimit.  Dually for cosimplicial objects and limits.

## Main definitions

* `InfinityCat.HasPreservedRealization G V`.
* `InfinityCat.HasPreservedTotalization F V`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- The simplicial object `V` of `X` *has a colimit that `G : X ⟶ Y` preserves*: some colimit
cocone on `V` is carried by `G` to a colimit cocone on `V ≫ G`.

See more: lurie-ha p.685 ; lurie-htt p.65
Convention: one colimit cocone is asked for, colimits being unique up to equivalence; stated for any simplicial sets, the ∞-categories being the quasicategories. -/
def HasPreservedRealization (G : X ⟶ Y) (V : SimplicialObjectIn X) : Prop :=
  ∃ (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌),
    ι₀ ≫ h = V ∧ IsColimitCocone h x ∧ IsColimitCocone (h ≫ G) (G.app _ x)

/-- The cosimplicial object `V` of `X` *has a limit that `F : X ⟶ Y` preserves*: some limit cone
over `V` is carried by `F` to a limit cone over `V ≫ F`.

See more: lurie-ha p.685 ; lurie-htt p.65
Convention: the dual of the source's condition; one limit cone is asked for, limits being unique up to equivalence; cones are the vertices of the fat cone space; stated for any simplicial sets, the ∞-categories being the quasicategories. -/
def HasPreservedTotalization (F : X ⟶ Y) (V : CosimplicialObjectIn X) : Prop :=
  ∃ c : SSet.ConeOver V, SSet.IsLimitOfDiagram V c ∧ SSet.MapsToLimit F c

end InfinityCat
