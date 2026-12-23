import Canon.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.Equivariant

/-!
# The conjugation action on a mapping space

A simplicial group acting on two simplicial sets acts on the mapping space between them by
conjugation.

## Main definitions

* `CobordismLurie.mappingSpaceModObj G P Y`: the conjugation action on `Map(P, Y)`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismLurie

variable (G : SSet.{u}) [GrpObj G] (P Y : SSet.{u}) [ModObj G P] [ModObj G Y]

/-- The translate of a simplex `a` of the mapping space by a simplex `g` of the group of the same
dimension: at a simplicial operator `b` it is `p ↦ (b g) • a_b ((b g)⁻¹ • p)`. -/
def conjugate {n : SimplexCategoryᵒᵖ} (g : G.obj n) (a : ((ihom P).obj Y).obj n) :
    ((ihom P).obj Y).obj n where
  app c b := ↾fun p => smulApp G Y (G.map b g) (a.app c b (smulApp G P (invApp G (G.map b g)) p))
  naturality {c d} θ b := by
    ext p
    change smulApp G Y (G.map (b ≫ θ) g)
        (a.app d (b ≫ θ) (smulApp G P (invApp G (G.map (b ≫ θ) g)) (P.map θ p))) =
      Y.map θ (smulApp G Y (G.map b g) (a.app c b (smulApp G P (invApp G (G.map b g)) p)))
    rw [Functor.map_comp_apply, ← map_invApp, ← map_smulApp, map_smulApp G Y θ]
    exact congrArg (smulApp G Y (G.map θ (G.map b g)))
      (congrArg (fun φ => φ (smulApp G P (invApp G (G.map b g)) p)) (a.naturality θ b))

/-- The action of a simplicial group `G` on the mapping space `Map(P, Y)` of two simplicial sets
on which it acts, by conjugation: an element `g` sends a map `f` to `p ↦ g • f (g⁻¹ • p)`. On a
simplex of dimension `n` of the mapping space, a family of maps indexed by the simplicial
operators `b` out of `[n]`, the simplex `g` acts on the member at `b` through `b g`.

See more: standard textbooks
Convention: a left action, `(g • f)(p) = g • f (g⁻¹ • p)`, whose fixed maps are the equivariant maps. -/
abbrev mappingSpaceModObj : ModObj G ((ihom P).obj Y) where
  smul :=
    { app := fun n => ↾fun x => conjugate G P Y x.1 x.2
      naturality := fun n m θ => by
        ext x
        refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
        ext p
        exact congrArg
          (fun g => smulApp G Y g (x.2.app c (θ ≫ b) (smulApp G P (invApp G g) p)))
          (Functor.map_comp_apply G θ b x.1).symm }
  one_smul := by
    refine NatTrans.ext (funext fun n => ?_)
    ext x
    refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
    ext p
    change smulApp G Y (G.map b (oneApp G n))
      (x.2.app c b (smulApp G P (invApp G (G.map b (oneApp G n))) p)) = x.2.app c b p
    rw [map_oneApp, invApp_oneApp, oneApp_smulApp, oneApp_smulApp]
  mul_smul := by
    refine NatTrans.ext (funext fun n => ?_)
    ext x
    refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
    ext p
    have h : G.map b (mulApp G x.1.1 x.1.2) = mulApp G (G.map b x.1.1) (G.map b x.1.2) :=
      (congrArg (fun f => f (x.1.1, x.1.2)) ((MonObj.mul (X := G)).naturality b)).symm
    change smulApp G Y (G.map b (mulApp G x.1.1 x.1.2))
        (x.2.app c b (smulApp G P (invApp G (G.map b (mulApp G x.1.1 x.1.2))) p)) =
      smulApp G Y (G.map b x.1.1) (smulApp G Y (G.map b x.1.2)
        (x.2.app c b (smulApp G P (invApp G (G.map b x.1.2))
          (smulApp G P (invApp G (G.map b x.1.1)) p))))
    rw [h, invApp_mulApp_rev, mulApp_smulApp, mulApp_smulApp]

end CobordismLurie
