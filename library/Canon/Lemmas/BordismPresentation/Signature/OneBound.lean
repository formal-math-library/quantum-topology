/-
Closed oriented 1-manifolds bound, component by component.
-/
import Canon.Bordism.Relabel
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.SignatureDisjointUnion
import Canon.Lemmas.Bordism.SignatureEmpty
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.BordismPresentation.Signature.Componentwise
import Canon.Lemmas.Manifold.OneManifold.Oriented

/-!
# Closed oriented 1-manifolds bound, component by component

A closed connected oriented 1-manifold is the circle, so it bounds the disc.  A closed oriented
1-manifold is the disjoint union of its components, so it bounds a disjoint union of discs, one
for each component.

## Main results

* `BordismB.CSig.Obj.exists_manifold_eq`: every closed oriented 1-manifold is the 1-manifold of
  an object of the componentwise-signature bordism bicategory.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB.CSig

open ClosedOrientedManifold (empty)

/-- An object carried along an orientation-preserving diffeomorphism of its 1-manifold: the
bounding surface is the same, with the collar of its boundary read through the diffeomorphism. -/
theorem Obj.exists_manifold_eq_of_diffeomorph (A : Obj) {N : ClosedOrientedManifold 1}
    (φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hφ : A.manifold.orientation.Preserves N.orientation φ) : ∃ B : Obj, B.manifold = N :=
  ⟨⟨N, A.bounding.relabelOut φ hφ,
    IsComponentwise.comp_homeomorph A.componentwise φ.toHomeomorph.symm (Homeomorph.refl _)⟩, rfl⟩

/-- **Every closed oriented 1-manifold has a componentwise bounding surface**: a disc for each
of its circles. -/
theorem Obj.exists_manifold_eq (M : ClosedOrientedManifold 1) : ∃ A : Obj, A.manifold = M := by
  refine ClosedOrientedManifold.induction_on_components
    (P := fun M => ∃ A : Obj, A.manifold = M) ?_ ⟨Obj.empty, rfl⟩ ?_ M
  · rintro _ N φ hφ ⟨A, rfl⟩
    exact A.exists_manifold_eq_of_diffeomorph φ hφ
  · rintro C _ hC ⟨B, rfl⟩
    have := connectedSpace_circle
    have := connectedSpace_disc
    let D : Obj := ⟨circle, disc,
      ⟨fun w => ⟨Classical.arbitrary _, by
        rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _⟩,
      fun x y _ => by
        rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _⟩⟩
    obtain ⟨φ, hφ⟩ := Manifold.exists_diffeomorph_circle_preserves finrank_euclideanSpace_fin
      C.orientation
    obtain ⟨A, rfl⟩ := D.exists_manifold_eq_of_diffeomorph φ hφ
    exact ⟨A.sum B, rfl⟩

end BordismB.CSig

end
