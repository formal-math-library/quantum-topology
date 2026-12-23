/-
The 3-torus as the product of the torus with the circle.
-/
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Manifold3.Models.Standard

/-!
# The 3-torus as a product with the circle

The 3-torus `S¹ × S¹ × S¹` of `Canon.Manifold3.Models.Standard` as a closed extended bordism,
and its identification with the product of the torus and the circle.

* `BordismB.CircleWitness.threeTorusBordism`: the 3-torus as a bordism from the empty surface to
  itself.
* `BordismB.CircleWitness.threeTorusProd`, `BordismB.CircleWitness.preserves_threeTorusProd`: the
  identification `(a, b, c) ↦ ((a, b), c)` of the 3-torus with the product of the torus and the
  circle, which preserves orientation.
* `BordismB.CircleWitness.threeTorus n`: the 3-torus with the weight `n`, a closed extended
  bordism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace CircleWitness

/-- The 3-torus, a closed 3-manifold, as a bordism from the empty surface to itself. -/
def threeTorusBordism :
    BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2) :=
  ofClosed Manifold3.ThreeTorus Manifold3.ThreeTorus.orientation

/-- The 3-torus is connected. -/
instance : ConnectedSpace threeTorusBordism.carrier :=
  Manifold3.ThreeTorus.connectedSpace

/-- The identification of the 3-torus with the product of the torus and the circle: the point
with coordinates `(a, b, c)` goes to `((a, b), c)`. -/
def threeTorusProd : threeTorusBordism.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ (1 + 1)).prod (𝓡 1)⟯
    torusBordism.carrier × Circle :=
  (Manifold3.ThreeTorus.ofProd.symm.trans
    (Diffeomorph.prodAssoc (𝓡 1) (𝓡 1) (𝓡 1) Circle Circle Circle ∞).symm).trans
    (Manifold.prodCongrDiffeomorph Manifold.TorusOverHalfSpace.ofProd
      (Diffeomorph.refl (𝓡 1) Circle ∞))

/-- The identification of the 3-torus with the product of the torus and the circle preserves
orientation. -/
theorem preserves_threeTorusProd :
    threeTorusBordism.orientation.Preserves
      (torusBordism.orientation.prod Surface.circleOrientation) threeTorusProd := by
  have h1 : Manifold3.ThreeTorus.orientation.Preserves
      (Surface.circleOrientation.prod Surface.torusOrientation)
      Manifold3.ThreeTorus.ofProd.symm :=
    Manifold3.ThreeTorus.preserves_ofProd.diffeomorph_symm
  have h2 : ((Surface.circleOrientation.prod Surface.circleOrientation).prod
      Surface.circleOrientation).Preserves
      (Surface.circleOrientation.prod Surface.torusOrientation)
      (Diffeomorph.prodAssoc (𝓡 1) (𝓡 1) (𝓡 1) Circle Circle Circle ∞) :=
    Manifold.Orientation.preserves_prodAssoc _ _ _
  have h3 : ((Surface.circleOrientation.prod Surface.circleOrientation).prod
      Surface.circleOrientation).Preserves
      (Manifold.TorusOverHalfSpace.orientation.prod Surface.circleOrientation)
      (Manifold.prodCongrDiffeomorph Manifold.TorusOverHalfSpace.ofProd
        (Diffeomorph.refl (𝓡 1) Circle ∞)) :=
    Manifold.Orientation.Preserves.prodMap Manifold.TorusOverHalfSpace.preserves_ofProd
      (Manifold.Orientation.preserves_diffeomorph_refl _)
      (Manifold.TorusOverHalfSpace.ofProd.mdifferentiable (by simp))
      ((Diffeomorph.refl (𝓡 1) Circle ∞).mdifferentiable (by simp))
  exact Manifold.Orientation.Preserves.diffeomorph_trans
    (Manifold.Orientation.Preserves.diffeomorph_trans h1 h2.diffeomorph_symm) h3

/-- The 3-torus with the weight `n`, a closed extended bordism. -/
def threeTorus (n : ℤ) : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty where
  toBordismB := threeTorusBordism
  weight := n

end CircleWitness

end BordismB
