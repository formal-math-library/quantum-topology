/-
The cylinder over a product with the circle is the product of a cylinder with the circle.
-/
import Canon.Surface.Torus
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Bordism.Cylinder

/-!
# The cylinder over a product with the circle

For a closed oriented surface `S` identified with `M × S¹` by a diffeomorphism `e`, the cylinder
`[0, 1] × S` is identified with the product of the cylinder `[0, 1] × M` with the circle, by
`(t, p) ↦ ((t, x), z)` for `e p = (x, z)`.  This identification preserves orientation when `e`
does, and it carries the collars of the first cylinder to the collars of the second times the
circle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace BordismB

variable {M : ClosedOrientedManifold 1} {S : ClosedOrientedManifold 2}

/-- The identification of the cylinder over `S` with the product of the cylinder over `M` and the
circle, for an identification `e` of `S` with `M × S¹`: the point `(t, p)` goes to `((t, x), z)`
if `e p = (x, z)`. -/
def cylinderCircleProd (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle) :
    (cylinder S).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ (1 + 1)).prod (𝓡 1)⟯ (cylinder M).carrier × Circle :=
  ((cylinderDiffeomorph S).trans
    (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞) e)).trans
    ((Diffeomorph.prodAssoc (𝓡∂ 1) (𝓡 1) (𝓡 1) (Icc (0 : ℝ) 1) M.carrier Circle ∞).symm.trans
      (Manifold.prodCongrDiffeomorph (cylinderDiffeomorph M).symm
        (Diffeomorph.refl (𝓡 1) Circle ∞)))

/-- The identification of the cylinder over `S` with the product of the cylinder over `M` and the
circle preserves orientation when the identification of `S` with `M × S¹` does. -/
theorem preserves_cylinderCircleProd
    {e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle}
    (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e) :
    (cylinder S).orientation.Preserves
      ((cylinder M).orientation.prod Surface.circleOrientation) (cylinderCircleProd e) := by
  have h1 := preserves_cylinderDiffeomorph S
  have h2 : ((Manifold.Orientation.icc 0 1).prod S.orientation).Preserves
      ((Manifold.Orientation.icc 0 1).prod (M.orientation.prod Surface.circleOrientation))
      (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞) e) :=
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.preserves_diffeomorph_refl _) he
      ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).mdifferentiable (by simp))
      (e.mdifferentiable (by simp))
  have h3 : (((Manifold.Orientation.icc 0 1).prod M.orientation).prod
      Surface.circleOrientation).Preserves
      ((Manifold.Orientation.icc 0 1).prod (M.orientation.prod Surface.circleOrientation))
      (Diffeomorph.prodAssoc (𝓡∂ 1) (𝓡 1) (𝓡 1) (Icc (0 : ℝ) 1) M.carrier Circle ∞) :=
    Manifold.Orientation.preserves_prodAssoc _ _ _
  have h4 : (((Manifold.Orientation.icc 0 1).prod M.orientation).prod
      Surface.circleOrientation).Preserves
      ((cylinder M).orientation.prod Surface.circleOrientation)
      (Manifold.prodCongrDiffeomorph (cylinderDiffeomorph M).symm
        (Diffeomorph.refl (𝓡 1) Circle ∞)) :=
    Manifold.Orientation.Preserves.prodMap (preserves_cylinderDiffeomorph_symm M)
      (Manifold.Orientation.preserves_diffeomorph_refl _)
      ((cylinderDiffeomorph M).symm.mdifferentiable (by simp))
      ((Diffeomorph.refl (𝓡 1) Circle ∞).mdifferentiable (by simp))
  exact (h1.diffeomorph_trans h2).diffeomorph_trans (h3.diffeomorph_symm.diffeomorph_trans h4)

/-- The identification carries the collar of the incoming end of the cylinder over `S` to the
collar of the incoming end of the cylinder over `M`, times the circle. -/
theorem cylinderCircleProd_inCollar
    (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle) (t : EuclideanHalfSpace 1)
    (p : S.carrier) :
    cylinderCircleProd e ((cylinder S).inCollar (t, p)) =
      ((cylinder M).inCollar (t, (e p).1), (e p).2) :=
  rfl

/-- The identification carries the collar of the outgoing end of the cylinder over `S` to the
collar of the outgoing end of the cylinder over `M`, times the circle. -/
theorem cylinderCircleProd_outCollar
    (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle) (t : EuclideanHalfSpace 1)
    (p : S.carrier) :
    cylinderCircleProd e ((cylinder S).outCollar (t, p)) =
      ((cylinder M).outCollar (t, (e p).1), (e p).2) :=
  rfl

end BordismB
