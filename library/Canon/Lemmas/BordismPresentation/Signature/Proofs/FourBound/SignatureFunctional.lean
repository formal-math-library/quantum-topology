/-
The signature is the only additive invariant of closed oriented 4-manifolds up to bordism.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.ClosedParam
import Canon.Lemmas.BordismPresentation.Signature.FourBound.IsotopicRename
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Tripod
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.MorseDecomposition
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Assembly
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates

/-!
# The signature generates the functionals on four-dimensional bordism

By Cerf's `Γ₄ = 0` a twisted sphere is the sphere, so the twist classes vanish.  As they and one
class generate the bordism group of closed oriented 4-manifolds, every class is the multiple of a
class of signature one by its signature, and an additive invariant is the multiple of the
signature by its value on such a class.

## Main results

* `BordismPresentation.Signature.Filling.twistClasses_eq_bot`: twisted spheres bound.
* `BordismPresentation.Signature.signatureHom_eq_zero_iff`: the signature is injective.
* `BordismPresentation.Signature.eq_signatureHom_zsmul`: a class is a multiple of any class of
  signature one by its signature.
* `BordismPresentation.Signature.map_eq_signatureHom_zsmul`: the same for a functional.
-/

open scoped Manifold ContDiff
open Set Function BordismB

noncomputable section

namespace BordismPresentation.Signature

/-- An orientation-preserving diffeomorphism of the three-sphere is isotopic to the identity. -/
theorem isIsotopicToIdIn_sphere_three
    (φ : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (ClosedOrientedManifold.sphere 3).carrier)
    (hφ : (ClosedOrientedManifold.sphere 3).orientation.Preserves
      (ClosedOrientedManifold.sphere 3).orientation φ) :
    Canon.IsIsotopicToIdIn (𝓡 3) univ φ := by
  have : ConnectedSpace (ClosedOrientedManifold.sphere 3).carrier := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  exact HandleCalculus.Gamma4.isIsotopicToIdIn_of_space_add_point
    (fun _ hk hb => HandleCalculus.Gamma4.markingEquiv_refl hk hb)
    (ClosedOrientedManifold.sphere 3).orientation.toOther
    Canon.isLocalDiffeomorphAt_toSphereThree Canon.toSphereThree_injective
    Canon.range_toSphereThree φ ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hφ)

namespace Filling

/-- **Twisted spheres bound.**  The subgroup of their classes is trivial. -/
theorem twistClasses_eq_bot : twistClasses = ⊥ := by
  refine (AddSubgroup.closure_eq_bot_iff).2 ?_
  rintro _ ⟨φ, hφ, rfl⟩
  have : Nonempty (ClosedOrientedManifold.sphere 3).carrier := ⟨Canon.SphereThree.northPole⟩
  obtain ⟨Φ, hΦ, hΦs, h0, h1, -⟩ := isIsotopicToIdIn_sphere_three φ hφ
  obtain rfl : Φ 1 = φ := DFunLike.coe_injective h1
  obtain ⟨F⟩ := nonempty_iso_map_of_isotopy ball Φ hΦ hΦs h0 hφ
  rw [mem_singleton_iff, ← delta_congr_right _ F, delta_self]

end Filling

/-- **A class of signature zero bounds.** -/
theorem signatureHom_eq_zero_iff {θ : BordismGroup 4} : signatureHom θ = 0 ↔ θ = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  obtain ⟨_, hgen⟩ := exists_forall_mk_mem_sup_zmultiples
  have hθ := mem_twistClasses_of_signatureHom_eq_zero hgen h
  rwa [Filling.twistClasses_eq_bot, AddSubgroup.mem_bot] at hθ

/-- **A class is its signature times a class of signature one.** -/
theorem eq_signatureHom_zsmul {P : ClosedOrientedManifold 4}
    (hP : signatureHom (BordismGroup.mk P) = 1) (x : BordismGroup 4) :
    x = signatureHom x • BordismGroup.mk P := by
  rw [← sub_eq_zero, ← signatureHom_eq_zero_iff, map_sub, map_zsmul, hP, smul_eq_mul, mul_one,
    sub_self]

/-- **An additive invariant is a multiple of the signature**: its value is the signature times
its value on a manifold of signature one. -/
theorem map_eq_signatureHom_zsmul {P : ClosedOrientedManifold 4}
    (hP : signatureHom (BordismGroup.mk P) = 1) {A : Type*} [AddCommGroup A]
    (f : BordismGroup 4 →+ A) (x : BordismGroup 4) :
    f x = signatureHom x • f (BordismGroup.mk P) := by
  conv_lhs => rw [eq_signatureHom_zsmul hP x]
  exact map_zsmul f _ _

end BordismPresentation.Signature

end
