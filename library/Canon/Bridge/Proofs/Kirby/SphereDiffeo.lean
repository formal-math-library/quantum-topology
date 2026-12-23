import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Skein.SphereRotation

/-!
# Orientation-preserving diffeomorphisms of the 3-sphere and isotopy of links

A rotation through rotations takes the image of the pole back to the pole; what is left is, in
the stereographic chart, a diffeomorphism of space with positive Jacobian determinant, and such a
diffeomorphism carries every link to an isotopic one.

## Main results

* `Knot.Link.isotopicB_mapDiffeo_sphere`: an orientation-preserving diffeomorphism of the sphere
  carries every link to an isotopic link.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Function

namespace Knot

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A diffeomorphism of the sphere that fixes the pole, read in the stereographic chart. -/
def stereoConj (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (hΦ : Φ spherePole = spherePole) :
    E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
  have hne : ∀ x, Φ (stereoInv x) ≠ spherePole := fun x h =>
    stereoInv_ne_spherePole x (Φ.injective (h.trans hΦ.symm))
  have hne' : ∀ x, Φ.symm (stereoInv x) ≠ spherePole := fun x h =>
    stereoInv_ne_spherePole x (by
      rw [← Φ.apply_symm_apply (stereoInv x), h, hΦ])
  { toFun := fun x => stereoProj (Φ (stereoInv x) : EuclideanSpace ℝ (Fin 4))
    invFun := fun x => stereoProj (Φ.symm (stereoInv x) : EuclideanSpace ℝ (Fin 4))
    left_inv := fun x => by
      simp only [stereoInv_stereoProj_of_ne_spherePole (hne x), Φ.symm_apply_apply,
        stereoProj_stereoInv]
    right_inv := fun x => by
      simp only [stereoInv_stereoProj_of_ne_spherePole (hne' x), Φ.apply_symm_apply,
        stereoProj_stereoInv]
    contMDiff_toFun :=
      contMDiffOn_stereoProj_coe.comp_contMDiff (Φ.contMDiff.comp contMDiff_stereoInv) hne
    contMDiff_invFun :=
      contMDiffOn_stereoProj_coe.comp_contMDiff (Φ.symm.contMDiff.comp contMDiff_stereoInv) hne' }

/-- The diffeomorphism of space commutes with the chart. -/
theorem stereoInv_stereoConj (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (hΦ : Φ spherePole = spherePole)
    (x : E3) : stereoInv (stereoConj Φ hΦ x) = Φ (stereoInv x) :=
  stereoInv_stereoProj_of_ne_spherePole fun h =>
    stereoInv_ne_spherePole x (Φ.injective (h.trans hΦ.symm))

/-- In the stereographic chart an orientation-preserving diffeomorphism of the sphere has positive
Jacobian determinant. -/
theorem det_fderiv_stereoConj_pos (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (hΦ : Φ spherePole = spherePole)
    (h : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ) (x : E3) :
    0 < (fderiv ℝ (stereoConj Φ hΦ) x).det := by
  set g := stereoConj Φ hΦ
  have hcomp : (stereoInv ∘ g : E3 → S3) = Φ ∘ stereoInv :=
    funext (stereoInv_stereoConj Φ hΦ)
  have h1 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
      (stereoInv ∘ g) x := by
    rw [hcomp]
    exact Manifold.Orientation.PreservesAt.comp (h _) (preserves_stereoInv x)
      (Φ.mdifferentiable (by simp) _) ((contMDiff_stereoInv.mdifferentiable (by simp)) x)
  have h2 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      g x :=
    Manifold.Orientation.PreservesAt.of_comp_left (preserves_stereoInv _) h1
      ((contMDiff_stereoInv.mdifferentiable (by simp)) _) (g.mdifferentiable (by simp) x)
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at h2
  have h3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det_comp
    (fderiv ℝ g x : E3 →ₗ[ℝ] E3) (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [Module.Basis.det_self, mul_one] at h3
  show 0 < LinearMap.det (fderiv ℝ g x : E3 →ₗ[ℝ] E3)
  rw [← h3]
  convert h2 using 2
  funext j
  simp

namespace Link

variable {n : ℕ}

/-- **An orientation-preserving diffeomorphism of the sphere carries every link to an isotopic
link.** -/
theorem isotopicB_mapDiffeo_sphere (L : Link (𝓡 3) S3 n) (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (h : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ) :
    (L.mapDiffeo Φ).IsotopicB L := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  refine ((hk.mapDiffeo Φ).trans ?_).trans hk.symm
  obtain ⟨R, hR0, hR1, hRs⟩ := Skein.exists_rotation_path_pole (Φ spherePole)
  have hAsm : ∀ A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv A) := fun A =>
    (Manifold.contMDiff_sphereEquiv A).of_le le_top
  let D : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
    { toEquiv := Manifold.sphereEquiv (R 1)
      contMDiff_toFun := hAsm _
      contMDiff_invFun := hAsm _ }
  let Ψ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := Φ.trans D
  have hΨ : Ψ spherePole = spherePole := by
    refine Subtype.ext (hR1.trans ?_)
    simp [spherePole]
  have hD : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) D :=
    Skein.preserves_sphereEquiv_of_det_pos _ _ (Skein.det_pos_of_path hR0 hRs 1)
  have hΨo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ψ :=
    fun x => by
    show (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) (D ∘ Φ) x
    exact Manifold.Orientation.PreservesAt.comp (hD _) (h x) (D.mdifferentiable (by simp) _)
      (Φ.mdifferentiable (by simp) x)
  have h1 : (k.toSphere.mapDiffeo Φ).IsotopicB (k.toSphere.mapDiffeo Ψ) := by
    refine ⟨fun u => (k.toSphere.mapDiffeo Φ).rotate (R u),
      IsSmoothFamily.rotate (isSmoothFamily_const _) hRs, ?_, ?_⟩
    · show (k.toSphere.mapDiffeo Φ).rotate (R 0) = _
      rw [hR0, rotate_refl]
    · exact Link.ext fun i t => rfl
  have h2 : (k.mapDiffeo (stereoConj Ψ hΨ)).toSphere = k.toSphere.mapDiffeo Ψ :=
    Link.ext fun i t => stereoInv_stereoConj Ψ hΨ _
  refine h1.trans ?_
  rw [← h2]
  exact isotopic_toSphere_iff.2
    (isotopic_mapDiffeo_of_det_pos k _ (det_fderiv_stereoConj_pos Ψ hΨ hΨo))

end Link

end Knot
