import Canon.Lemmas.HigherCat.LiftedLoops

/-!
# The lift of a small space to its own universe

A small multiple simplicial space is its own lift to the same universe, and so are its spaces of
arrows.

* `HigherFusion.TruncationInCatCSanity.lower`: the map from the lift to the space itself.
* `HigherFusion.TruncationInCatCSanity.homSpaceOfLift_lower`: it is the same map on spaces of
  arrows.
-/

noncomputable section

namespace HigherFusion.TruncationInCatCSanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

/-- The map from the lift of a small simplicial set to its own universe. -/
def lowerSSet (Z : SSet.{0}) : SSet.uliftFunctor.{0}.obj Z ⟶ Z where
  app _ := ↾ULift.down

/-- On paths it is the same map. -/
theorem ofLift_lowerSSet (Z : SSet.{0}) :
    pathSpace.ofLift (lowerSSet Z) = lowerSSet (pathSpace Z) := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.ofLift, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
  ext q p
  change ((ihom.ev Δ[1]).app Z).app q
    (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.1), ULift.down p.2) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- On homotopy fibre products it is the same map. -/
theorem hoPullback_ofLift_lowerSSet {X Y Z : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {β : SSet.uliftFunctor.{0}.obj Y ⟶ Y} (hβ : β = lowerSSet Y)
    (hf : SSet.uliftFunctor.{0}.map f ≫ lowerSSet Z = lowerSSet X ≫ f)
    (hg : SSet.uliftFunctor.{0}.map g ≫ lowerSSet Z = β ≫ g) :
    hoPullback.ofLift (lowerSSet X) β (lowerSSet Z) hf hg = lowerSSet (hoPullback f g) := by
  subst hβ
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [hoPullback.ofLift, hoPullback.mk_fst]
    rfl
  · rw [hoPullback.ofLift, hoPullback.mk_snd]
    rfl
  · rw [hoPullback.ofLift, hoPullback.mk_path, ofLift_lowerSSet]
    rfl

/-- The map from the lift of a small multiple simplicial space to its own universe. -/
def lower {n : ℕ} (X : NUpleSimplicialSpace.{0} n) : X ⋙ SSet.uliftFunctor.{0} ⟶ X where
  app K := lowerSSet (X.obj K)

/-- On spaces of arrows it is the same map. -/
theorem homSpaceOfLift_lower {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1)) (x y : X.Obj) :
    homSpaceOfLift (lower X) (x := x) (y := y) rfl rfl = lower (X.homSpace x y) :=
  have h {X Y : SSet.{0}} (g : X ⟶ Y) : SSet.uliftFunctor.{0}.map g ≫ lowerSSet Y =
      lowerSSet X ≫ g := rfl
  have e : SSet.stdSimplex.isTerminalObj₀.from _ = lowerSSet Δ[0] :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  NatTrans.ext (funext fun _ => hoPullback_ofLift_lowerSSet e (h _) (e ▸ h _))

/-- The same for a map that is equal to it. -/
theorem homSpaceOfLift_eq_lower {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    {φ : X ⋙ SSet.uliftFunctor.{0} ⟶ X} (hφ : φ = lower X) {x y : X.Obj}
    (hx : objMap φ (ULift.up x) = x) (hy : objMap φ (ULift.up y) = y) :
    homSpaceOfLift φ hx hy = lower (X.homSpace x y) := by
  subst hφ
  exact homSpaceOfLift_lower X x y

end HigherFusion.TruncationInCatCSanity

end
