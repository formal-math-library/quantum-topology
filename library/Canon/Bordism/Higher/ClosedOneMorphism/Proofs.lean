/-
Tori detect invertibility of once-extended field theories: proofs.
-/
import Canon.Bordism.Higher.ClosedOneMorphism.Statements
import Canon.Lemmas.Bordism.Torus.SmallTarget
import Canon.Lemmas.StandardForms.AnySize.Proofs.InvertiblePieces
import Canon.Lemmas.StandardForms.AnySize.Proofs.PicardValues

/-!
# Tori and invertibility of once-extended field theories: proofs

The easy direction: a theory equivalent to one with values in the maximal Picard subgroupoid of
its target has invertible values at the tori, because an equivalence of symmetric monoidal
functors has invertible components, so that invertibility of the value at a 1-morphism passes
from one functor to the other.

The converse: a theory with a target of any universe comes from one with a small target that still
has invertible values at the structured tori.  Such a theory has invertible values at the handles,
hence at all 2-morphisms, and so at all 1-morphisms and objects.
-/

universe w

open CategoryTheory Bundle HigherCat CobordismLurie StandardForms.AnySize

namespace HigherBord

-- `hk` belongs to the statement.
set_option linter.unusedVariables false in
/-- **Invertible once-extended field theories have invertible torus values** (Schommer-Pries, the
easy direction of torus detection).

Route: the source proves only the converse direction and takes this one as immediate from the
definition of invertibility. Here the value of the composite with the inclusion of the Picard
subgroupoid is invertible by the definition of that subgroupoid, and invertibility passes to the
equivalent functor by `HigherCat.symmMonoidalFun.isInvertible_evalAt_of_isEquivalentObj`, which uses
the components of the equivalence
(`HigherCat.symmMonoidalFun.exists_invertible_component_of_isEquivalentObj`) and two out of three in
the Segal space of 1-morphisms (`HigherCat.isInvertible_δ_zero_of_triangle`); together this is
`StandardForms.AnySize.isInvertible_evalAt_of_factorsThroughPicard`. Neither the torus nor the
symmetric monoidal structure enters. -/
theorem hasInvertibleTorusValues_of_factorsThroughPicard_proved {k : ℕ} (hk : 1 ≤ k)
    (ξ : TangentialType (1 + k))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E
      (1 + k) (1 + 1))) C).Obj)
    (hZ : symmMonoidalFun.FactorsThroughPicard Z) :
    HasInvertibleTorusValues hC Z :=
  fun p _ _ _ => isInvertible_evalAt_of_factorsThroughPicard hC hZ (ULift.up p)

/-- **An invertible torus value implies invertibility** (Schommer-Pries), for `d = 1 + k ≥ 3` and,
with a spherophilic structure, for `d = 2`.

Route: for `d = 2` the source's base case shows that caps, pants and saddles take invertible values
and passes from the elbows to the points and from there to everything. Here the circles give the
discs and the spherophilic structure the saddles
(`HigherBord.Torus.saddleInvertible_of_isSpherophilic`), so all handles of surfaces
(`HigherBord.hasInvertibleHandles_of_isSpherophilic`). For `d ≥ 3` the source inducts on the
dimension by dimensional reduction along circles from that base case and then shows invariance of
closed manifolds under surgery. Here, as the hypothesis holds for all structures on the tori, there
is no induction on the dimension and no use of spherophilia. A saddle over `B × ℝ²`, `B` with a
circle factor, is a factor of two invertible composites on `B` times a hyperboloid, whose structure
turns through the circle direction, so these objects are invertible
(`HigherBord.Torus.objectInvertible_of_closedInvertible`); induction on the dimensions of the
spheres gives the closed products of spheres and from them the handles
(`HigherBord.hasInvertibleHandles_of_hasInvertibleTorusValues`). In every dimension Morse slabs give
every 2-morphism from the handles, and these give all 1-morphisms and objects
(`HigherBord.isInvertibleTheory_of_hasInvertibleHandles`), in place of the source's adjoints of
bordisms, connected sums with duals and lemma that moves invertibility up from points and bordisms
of low dimension. Departure: all this is done for small targets
(`HigherBord.isInvertibleTheory_of_hasInvertibleTorusValues_small`); a theory with a target of any
universe comes from one with a small target, along a map under which only invertible morphisms
become invertible (`StandardForms.AnySize.exists_liftTheory_eq`), and it is invertible when that one
is (`StandardForms.AnySize.isInvertibleTheory_liftTheory`). -/
theorem isInvertibleTheory_of_hasInvertibleTorusValues_proved {k : ℕ} (hk : 1 ≤ k)
    (ξ : TangentialType (1 + k))
    (hd : 2 ≤ k ∨ IsSpherophilic (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E
      (1 + k) (1 + 1))) C).Obj)
    (hZ : HasInvertibleTorusValues hC Z) :
    symmMonoidalFun.IsInvertibleTheory Z := by
  obtain ⟨B, G, W, hB, rfl, hG⟩ := exists_liftTheory_eq hC Z
  exact isInvertibleTheory_liftTheory (hB.2 _) G
    (isInvertibleTheory_of_hasInvertibleTorusValues_small hk ξ hd hB W
      fun p M hM hp => hG 1 _ (hZ p M hM hp))

end HigherBord
