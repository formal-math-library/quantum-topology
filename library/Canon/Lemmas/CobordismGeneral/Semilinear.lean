import Canon.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.FixedPointMap
import Canon.Lemmas.HigherCat.FreeEquivariantLift

/-!
# Maps along a change of simplicial groups

Let `φ : H ⟶ G` be a map of simplicial groups. A map from a space with an action of `H` to one
with an action of `G` that carries the one action to the other along `φ` induces a map of
orbits and restricts equivariant maps.

## Main definitions

* `CobordismGeneral.IsSemilinear φ q`: `q` carries the action of `H` to that of `G` along `φ`.
* `CobordismGeneral.semilinearOrbitMap q hq`: the map of orbits.
* `CobordismGeneral.restrictAlong q hq hY`: restriction of equivariant maps.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial HigherCat

namespace CobordismGeneral

variable {H G P L Y : SSet.{u}} [GrpObj H] [GrpObj G] [ModObj H P] [ModObj G L]

/-- A map from a simplicial set with an action of `H` to one with an action of `G` is semilinear
along `φ : H ⟶ G` when it sends the translate by a simplex of `H` to the translate by its image
in `G`. -/
def IsSemilinear (φ : H ⟶ G) (q : P ⟶ L) : Prop :=
  ∀ (c : SimplexCategoryᵒᵖ) (h : H.obj c) (p : P.obj c),
    q.app c (smulApp H P h p) = smulApp G L (φ.app c h) (q.app c p)

variable {φ : H ⟶ G}

/-- The map of orbits induced by a semilinear map. -/
def semilinearOrbitMap (q : P ⟶ L) (hq : IsSemilinear φ q) : orbitSSet H P ⟶ orbitSSet G L where
  app c := ↾Quot.map (q.app c) fun p _ ⟨h, hh⟩ =>
    ⟨φ.app c h, (hq c h p).symm.trans (congrArg (q.app c) hh)⟩
  naturality c d θ := by
    ext x
    induction x using Quot.ind with
    | _ p => exact congrArg (Quot.mk (orbitRel G L d)) (congrArg (fun f => f p) (q.naturality θ))

variable [ModObj H Y] [ModObj G Y]

/-- Restriction along a semilinear map of the equivariant maps into a simplicial set on which
`H` acts through `φ`. -/
def restrictAlong (q : P ⟶ L) (hq : IsSemilinear φ q) (hY : IsSemilinear φ (𝟙 Y)) :
    (equivariantHom G L Y).toSSet ⟶ (equivariantHom H P Y).toSSet :=
  SSet.Subcomplex.lift ((equivariantHom G L Y).ι ≫ ihomPrecomp q Y) (by
    rintro n _ ⟨a, rfl⟩ c b h p
    exact (congrArg (a.1.app c b) (hq c h p)).trans
      ((a.2 c b (φ.app c h) (q.app c p)).trans (hY c h (a.1.app c b (q.app c p))).symm))

end CobordismGeneral
