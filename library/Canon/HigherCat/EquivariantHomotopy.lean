/-
Equivariant homotopy of maps between simplicial sets with an action of a simplicial monoid.
-/
import Canon.Lemmas.HigherCat.Equivariant
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Equivariantly homotopic maps

Two equivariant maps between simplicial sets with an action of a simplicial monoid are
equivariantly homotopic when they lie in one path component of the simplicial set
`HigherCat.equivariantHom` of equivariant maps. The product of two simplicial sets with an
action carries the diagonal action; its projections are equivariant, so that equivariant maps
out of the two factors can be compared on the product.

## Main definitions

* `HigherCat.tensorModObj G P Q`: the diagonal action on the product `P × Q`.
* `HigherCat.IsEquivariantlyHomotopic G W K a b`: the vertices `a`, `b` of the internal hom
  from `W` to `K` are equivariant maps in one path component of the equivariant maps.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

/-- The diagonal action of a simplicial monoid `G` on the product of two simplicial sets on
which it acts: a simplex `g` sends the pair `(p, q)` of simplices of its dimension to
`(g • p, g • q)`. -/
abbrev tensorModObj (G : SSet.{u}) [MonObj G] (P Q : SSet.{u}) [ModObj G P] [ModObj G Q] :
    ModObj G (P ⊗ Q) where
  smul :=
    { app := fun c => ↾fun x => (smulApp G P x.1 x.2.1, smulApp G Q x.1 x.2.2)
      naturality := fun c c' θ => by
        ext x
        exact Prod.ext (map_smulApp G P θ x.1 x.2.1).symm (map_smulApp G Q θ x.1 x.2.2).symm }
  one_smul := by
    refine NatTrans.ext (funext fun c => ?_)
    ext x
    exact Prod.ext (oneApp_smulApp G P x.2.1) (oneApp_smulApp G Q x.2.2)
  mul_smul := by
    refine NatTrans.ext (funext fun c => ?_)
    ext x
    exact Prod.ext (mulApp_smulApp G P x.1.1 x.1.2 x.2.1) (mulApp_smulApp G Q x.1.1 x.1.2 x.2.2)

/-- Two maps from `W` to `K`, simplicial sets with an action of a simplicial monoid `G`, given
as vertices `a`, `b` of the internal hom, are equivariantly homotopic: both are equivariant,
and as vertices of the simplicial set of equivariant maps from `W` to `K` they lie in one
path component. -/
def IsEquivariantlyHomotopic (G W K : SSet.{u}) [MonObj G] [ModObj G W] [ModObj G K]
    (a b : ((ihom W).obj K) _⦋0⦌) : Prop :=
  ∃ (ha : a ∈ (equivariantHom G W K).obj (op ⦋0⦌)) (hb : b ∈ (equivariantHom G W K).obj (op ⦋0⦌)),
    SSet.π₀.mk (X := (equivariantHom G W K).toSSet) ⟨a, ha⟩ =
      SSet.π₀.mk (X := (equivariantHom G W K).toSSet) ⟨b, hb⟩

end HigherCat
