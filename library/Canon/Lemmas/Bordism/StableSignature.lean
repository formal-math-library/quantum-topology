/-
The signature of stably diffeomorphic closed four-manifolds.
-/
import Canon.Bordism.StablyDiffeomorphic
import Canon.Lemmas.Bordism.PlaneSumSignature
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The signature under stable diffeomorphism

The product of two 2-spheres has a diffeomorphism reversing its orientation, so its signature is
zero, and connected sums with it keep the signature.

## Main results

* `BordismB.IsStablyDiffeomorphic.isSignature_eq`: stably diffeomorphic closed four-manifolds have
  the same signature.
* `BordismB.not_isStablyDiffeomorphic_projectivePlane`: the complex projective plane is not stably
  diffeomorphic to itself with the opposite orientation.
-/

open Metric
open Kirby (ProjectivePlane)
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The product of two 2-spheres has signature zero. -/
theorem IsSignature.eq_zero_of_sphere_prod {s : ℤ}
    (h : IsSignature 1 ((sphereOrientation 2).prod (sphereOrientation 2)) s) : s = 0 := by
  have := fact_finrank_euclideanSpace_succ 2
  let A := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))
  let r : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { sphereDiffeomorph (n := 2) A with
      contMDiff_toFun := (contMDiff_sphereEquiv A).of_le le_top
      contMDiff_invFun := (contMDiff_sphereEquiv A.symm).of_le le_top }
  have hA : (sphereOrientation 2).Preserves (-sphereOrientation 2) r := by
    refine (reverses_sphereEquiv_iff 2 A).2 ?_
    have e : (A.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (-1 : ℝ) • LinearMap.id := by ext; simp [A]
    rw [e, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num
  have h' := h.map_diffeomorph (r.prodCongr (.refl _ _ _))
    (hA.prodMap (Orientation.Preserves.id _) (r.mdifferentiable (by simp)) mdifferentiable_id) rfl
  rw [Orientation.neg_prod] at h'
  have := h'.eq_of_compactSpace h.neg_orientation
  omega

end Manifold

namespace BordismB

variable {W W' : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}

/-- A sum with `S² × S²` keeps the signature. -/
theorem IsSphereProductSum.isSignature_eq (h : W.IsSphereProductSum W') {s s' : ℤ}
    (hs : Manifold.IsSignature 1 W.orientation s)
    (hs' : Manifold.IsSignature 1 W'.orientation s') : s = s' := by
  obtain ⟨S, ψ, hψ, hsum⟩ := h
  obtain ⟨t, ht⟩ := exists_isSignature_closed S
  have h0 := (ht.map_diffeomorph ψ hψ (by simp)).eq_zero_of_sphere_prod
  rw [hsum.isSignature_eq_add hs ht hs', h0, add_zero]

/-- Stabilisations keep the signature. -/
theorem IsStabilisation.isSignature_eq :
    ∀ {n : ℕ} {W V : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)},
      IsStabilisation n W V → ∀ {s s' : ℤ}, Manifold.IsSignature 1 W.orientation s →
        Manifold.IsSignature 1 V.orientation s' → s = s'
  | 0, _, _, h, _, _, hs, hs' => (Equiv.isSignature h hs).eq_of_compactSpace hs'
  | _ + 1, _, _, ⟨U, hU, hUV⟩, _, _, hs, hs' => by
    obtain ⟨u, hu⟩ := exists_isSignature_closed U
    exact (IsStabilisation.isSignature_eq hU hs hu).trans (hUV.isSignature_eq hu hs')

/-- **Stably diffeomorphic closed four-manifolds have the same signature.** -/
theorem IsStablyDiffeomorphic.isSignature_eq (h : W.IsStablyDiffeomorphic W') {s s' : ℤ}
    (hs : Manifold.IsSignature 1 W.orientation s)
    (hs' : Manifold.IsSignature 1 W'.orientation s') : s = s' := by
  obtain ⟨n, V, V', hV, hV', he⟩ := h
  obtain ⟨v, hv⟩ := exists_isSignature_closed V
  exact (hV.isSignature_eq hs hv).trans (hV'.isSignature_eq hs' (he.isSignature hv)).symm

/-- The complex projective plane is not stably diffeomorphic to itself with the opposite
orientation. -/
theorem not_isStablyDiffeomorphic_projectivePlane :
    ¬ (projectivePlaneModel ProjectivePlane.orientation).IsStablyDiffeomorphic
      (projectivePlaneModel (-ProjectivePlane.orientation)) := fun h => by
  have hp := ProjectivePlane.isSignature_orientation
  have := h.isSignature_eq (isSignature_projectivePlaneModel hp)
    (isSignature_projectivePlaneModel hp.neg_orientation)
  omega

end BordismB
