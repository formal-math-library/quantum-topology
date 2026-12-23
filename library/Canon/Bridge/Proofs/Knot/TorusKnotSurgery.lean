/-
Surgery on the torus knots `T(2, 2n+1)` of the 3-sphere, read in the other part of the library.
-/
import Canon.Bridge.Proofs.Knot.Families.TorusKnot
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surgery.OrientedDehnSurgery
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Diffeomorph
import Canon.Other.Proofs.Lemmas.Knot.Tube.SmoothSurgeryTransport

/-!
# Surgery on torus knots in the two parts of the library

Surgery on the torus knot of the Clifford torus is surgery, with the same coefficient, on the
standard torus knot of the other part of the library: the exchange of the indices is a rotation of the sphere
and the bending of one torus onto the other is an isotopy, so an orientation preserving
diffeomorphism of the sphere carries the one knot onto the other.

## Main results

* `Manifold3.exists_diffeomorph_torusKnot`
* `Manifold3.IsOrientedDehnSurgery.isSmoothRationalSurgery_torusKnot`
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Canon

/-- Smooth surgery is carried along an orientation preserving diffeomorphism of the sphere. -/
theorem IsSmoothRationalSurgery.image_diffeomorph {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : ManifoldOrientation (𝓡 3) N} {K : Set SphereThree} {p q : ℤ}
    (h : IsSmoothRationalSurgery o K p q) (D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (hD : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      D) : IsSmoothRationalSurgery o (D '' K) p q :=
  let ⟨τ, σ, ψ, h⟩ := h
  ⟨D ∘ τ, σ, ψ ∘ D.symm, h.comp_diffeomorph D hD⟩

end Canon

namespace Manifold3

/-- The exchange of the two complex coordinates of `ℝ⁴` has determinant one. -/
theorem det_swapPairs : LinearMap.det (Manifold.swapPairs.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    show LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (Manifold.swapPairs.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) =
      !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Manifold.swapPairs_apply]]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The exchange of the two complex coordinates, a diffeomorphism of the sphere that preserves the
orientation, carries the torus knot `T(a, b)` onto `T(b, a)`. -/
theorem exists_diffeomorph_torusKnot {a b : ℤ} (h : Int.gcd a b = 1) (h' : Int.gcd b a = 1) :
    ∃ D : Canon.SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree,
      Canon.IsOrientationPreserving (Canon.ManifoldOrientation.sphere 3)
        (Canon.ManifoldOrientation.sphere 3) D ∧
      D '' (Knot.torusKnot a b h).carrier = (Knot.torusKnot b a h').carrier := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  refine ⟨{ toEquiv := Manifold.sphereEquiv Manifold.swapPairs
            contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le (by simp)
            contMDiff_invFun := (Manifold.contMDiff_sphereEquiv Manifold.swapPairs.symm).of_le
              (by simp) }, ?_, ?_⟩
  · rw [← Manifold.toOther_sphereOrientation, Manifold.Orientation.preserves_toOther_iff]
    exact (Manifold.preserves_sphereEquiv_iff 3 _).2 (det_swapPairs ▸ one_pos)
  · rw [Knot.Link.carrier, Knot.Link.carrier, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← range_comp]
    refine congrArg range (funext fun t => Subtype.ext ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine (Manifold.swapPairs_apply _).trans ?_
    rw [Knot.coe_torusKnot, Knot.coe_torusKnot]
    ext k
    fin_cases k <;> simp

/-- Oriented surgery along a zero-framed tube of the torus knot `T(p, q)` is smooth surgery on
the standard torus link of type `(p, q)` of the other part of the library. -/
theorem IsOrientedDehnSurgery.isSmoothRationalSurgery_torusKnot {a b p q : ℤ}
    {h : Int.gcd a b = 1} {T : Knot.Tube (Knot.torusKnot a b h)} (h0 : T.IsZeroFramed)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) :
    Canon.IsSmoothRationalSurgery oM.toOther (Canon.Link.torusLink a b).sphereImage p q := by
  have h' : Int.gcd b a = 1 := Int.gcd_comm a b ▸ h
  obtain ⟨k, hk, e, ψ, r, H⟩ := Knot.exists_torusKnot_eq_toSphere h'
  obtain ⟨D, hD, hDK⟩ := exists_diffeomorph_torusKnot h h'
  obtain ⟨g, hg, hgv⟩ := ψ.exists_preserving_sphereDiffeomorph k.toPeriodOne.isCompact_image
  have hgK : g '' k.toPeriodOne.sphereImage = (Canon.Link.torusLink a b).sphereImage := by
    rw [Canon.Link.sphereImage, Canon.Link.sphereImage, image_image,
      ← Canon.Link.image_eq_of_isotopy e ψ r H, image_image]
    exact image_congr hgv
  have h₁ := ((hM.isSmoothRationalSurgery h0).image_diffeomorph D hD).image_diffeomorph g hg
  rwa [hDK, ← hk, ← Knot.Link.sphereImage_toPeriodOne, hgK] at h₁

end Manifold3
