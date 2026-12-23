import Canon.AlgebraicGeometry.Group.Action.Hyperbolic

/-!
# The maps between a space, its fixed points, its attractor and its repeller

The maps `p^± : Z^± → Z` and `i^± : Z⁰ → Z^±` of an action of `𝔾ₘ` are equivariant, and `p^± ∘ i^±`
is the inclusion of the fixed points.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace ComplementaryLemmas

universe w u₀

variable {k : Type u₀} [CommRing k] {Z : CommAlgCat.{u₀} k ⥤ Type w} (a : GmAction Z) (n : ℤ)
  {R : CommAlgCat.{u₀} k} (t : Rˣ)

/-- The map from the attractor or the repeller to the space is equivariant. -/
theorem attractorToSpace_smul (z : (a.weightedAttractor n).toFunctor.obj R) :
    (a.attractorToSpace n).app R ((a.weightedAttractorAction n).smul t z) =
      a.smul t ((a.attractorToSpace n).app R z) :=
  (a.map_smul _ _ _).trans (congrArg (fun u => a.smul u _) (Units.ext (by
    change Polynomial.aeval (1 : R) (Polynomial.C (t : R)) = t
    simp)))

/-- Fixed points are fixed in the attractor and in the repeller. -/
theorem smul_fixedPointsToAttractor (z : a.fixedPoints.toFunctor.obj R) :
    (a.weightedAttractorAction n).smul t ((a.fixedPointsToAttractor n).app R z) =
      (a.fixedPointsToAttractor n).app R z :=
  Subtype.ext <| by
    have h := z.2 R (𝟙 R) t
    rw [Functor.map_id_apply] at h
    change a.smul _ (Z.map _ z.1) = Z.map _ z.1
    conv_rhs => rw [← h]
    exact ((a.map_smul (GmAction.polyC R) t z.1).trans
      (congrArg (fun u => a.smul u _) (Units.ext rfl))).symm

/-- The constant map at a fixed point takes the value `z` at `1`. -/
theorem fixedPointsToAttractor_attractorToSpace :
    a.fixedPointsToAttractor n ≫ a.attractorToSpace n = a.fixedPoints.ι := by
  ext R z
  have e : GmAction.polyC R ≫ GmAction.polyEval (1 : R) = 𝟙 R :=
    CommAlgCat.hom_ext (AlgHom.ext fun x => by
      change Polynomial.aeval (1 : R) (Polynomial.C x) = x
      simp)
  exact (Functor.map_comp_apply _ _ _ _).symm.trans
    ((congrArg (fun g => Z.map g z.1) e).trans (Functor.map_id_apply _ _ _))

/-- The action of `𝔾ₘ` that fixes every point. -/
def trivialGmAction (Z : CommAlgCat.{u₀} k ⥤ Type w) : GmAction Z where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  map_smul _ _ _ := rfl

end ComplementaryLemmas
