/-
Tests for the mirror image of a link in the 3-sphere.
-/
import Canon.Knot.SphereMirror
import Canon.Knot.Standard
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for `Knot.Link.sphereMirror`

* The formula: the coordinate `x₂` of every point changes sign; the pole `(0, 0, 0, 1)` is fixed.
* The mirror image is an involution, it keeps distances, and it is compatible with isotopy.
* Agreement with the mirror image in `ℝ³`: `Knot.Link.toSphere` carries `Knot.Link.mirror` to
  `Knot.Link.sphereMirror`.  So the unknot is its own mirror image, the left trefoil goes to the
  right trefoil, and the mirror image of the Hopf link is the Hopf link with one circle reversed.
* Linking numbers change sign, so that the Hopf link is not isotopic to its mirror image; the
  identity and the reversal of all components, which keep linking numbers, are not the mirror
  image.
-/

namespace Knot

namespace SphereMirrorSanity

open scoped Manifold ContDiff
open Metric

variable {n : ℕ}

/-- The points of the mirror image: the coordinate `x₂` changes sign. -/
theorem sphereMirror_apply (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (i : Fin n) (t : ℝ) :
    (L.sphereMirror i t : EuclideanSpace ℝ (Fin 4)) =
      !₂[(L i t : EuclideanSpace ℝ (Fin 4)) 0, (L i t : EuclideanSpace ℝ (Fin 4)) 1,
        -(L i t : EuclideanSpace ℝ (Fin 4)) 2, (L i t : EuclideanSpace ℝ (Fin 4)) 3] :=
  sphereMirrorMap_apply _

/-- The reflection fixes the pole `(0, 0, 0, 1)` and the point `(0, 0, 0, -1)` opposite to it,
and it exchanges the points `(0, 0, 1, 0)` and `(0, 0, -1, 0)`. -/
theorem sphereMirrorMap_values :
    sphereMirrorMap !₂[0, 0, 0, 1] = !₂[0, 0, 0, 1] ∧
      sphereMirrorMap !₂[0, 0, 0, -1] = !₂[0, 0, 0, -1] ∧
      sphereMirrorMap !₂[0, 0, 1, 0] = !₂[0, 0, -1, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [sphereMirrorMap_apply] <;> ext i <;> fin_cases i <;> simp

/-- The mirror image of the mirror image is the link itself. -/
theorem sphereMirror_sphereMirror (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    L.sphereMirror.sphereMirror = L := by
  refine Link.ext fun i t => Subtype.ext ?_
  rw [sphereMirror_apply, sphereMirror_apply]
  ext j
  fin_cases j <;> simp

/-- The mirror image moves no distance: the reflection is an isometry. -/
theorem dist_sphereMirror (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (i j : Fin n) (s t : ℝ) :
    dist (L.sphereMirror i s) (L.sphereMirror j t) = dist (L i s) (L j t) := by
  rw [Subtype.dist_eq, Subtype.dist_eq]
  exact sphereMirrorMap.dist_map _ _

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- The mirror images of isotopic links are isotopic. -/
theorem sphereMirror_isotopic
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    L.sphereMirror.IsotopicB L'.sphereMirror :=
  h.map (Manifold.sphereEquiv sphereMirrorMap)
    ((Manifold.contMDiff_sphereEquiv sphereMirrorMap).of_le le_top)
    (Manifold.sphereEquiv sphereMirrorMap).injective
    (Link.injective_mfderiv_sphereEquiv sphereMirrorMap)

/-- The mirror image of a link is isotopic to that of another one exactly when the links are
isotopic: the mirror image is a bijection on isotopy classes. -/
theorem sphereMirror_isotopic_iff
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} :
    L.sphereMirror.IsotopicB L'.sphereMirror ↔ L.IsotopicB L' := by
  refine ⟨fun h => ?_, sphereMirror_isotopic⟩
  have h' := sphereMirror_isotopic h
  rwa [sphereMirror_sphereMirror, sphereMirror_sphereMirror] at h'

/-- Agreement with the mirror image in `ℝ³`: the image in the 3-sphere of the mirror image of a
link of `ℝ³` is the mirror image of its image. -/
theorem toSphere_mirror (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    K.mirror.toSphere = K.toSphere.sphereMirror := by
  refine Link.ext fun i t => Subtype.ext ?_
  rw [sphereMirror_apply, Link.toSphere_apply, Link.toSphere_apply, stereoInv_apply,
    stereoInv_apply]
  have hm : K.mirror i t = !₂[K i t 0, K i t 1, -K i t 2] := mirrorMap_apply _
  have hn : ‖K.mirror i t‖ ^ 2 = ‖K i t‖ ^ 2 := by
    rw [norm_sq_eq_sum_three, norm_sq_eq_sum_three, hm]
    simp
  rw [hn, hm]
  ext j
  fin_cases j <;> simp [neg_div]

/-- The unknot of the 3-sphere, the great circle `t ↦ (cos t, sin t, 0, 0)`, is its own mirror
image. -/
theorem sphereMirror_unknot : unknot.toSphere.sphereMirror = unknot.toSphere := by
  rw [← toSphere_mirror]
  congr 1
  refine Link.ext fun i t => ?_
  have hm : unknot.mirror i t = !₂[unknot i t 0, unknot i t 1, -unknot i t 2] := mirrorMap_apply _
  rw [hm]
  ext j
  fin_cases j
  · rfl
  · rfl
  · show -(0 : ℝ) = 0
    exact neg_zero

/-- The mirror image of the left trefoil of the 3-sphere is the right trefoil. -/
theorem sphereMirror_leftTrefoil :
    leftTrefoil.toSphere.sphereMirror = rightTrefoil.toSphere :=
  (toSphere_mirror leftTrefoil).symm

/-- The mirror image changes the sign of the linking number of any two components. -/
theorem sphereLinkingNumber_sphereMirror
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i j : Fin n) :
    L.sphereMirror.sphereLinkingNumber i j = -L.sphereLinkingNumber i j := by
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  have h1 : L.sphereMirror.IsotopicB k.mirror.toSphere := by
    rw [toSphere_mirror]
    exact sphereMirror_isotopic hk
  rw [Link.sphereLinkingNumber_eq_of_isotopic_toSphere h1,
    Link.sphereLinkingNumber_eq_of_isotopic_toSphere hk, Link.linkingNumber_mirror]

/-- The two circles of the Hopf link of the 3-sphere have linking number `-1`, and those of its
mirror image have linking number `1`. -/
theorem sphereLinkingNumber_sphereMirror_hopfLink :
    hopfLink.toSphere.sphereLinkingNumber 0 1 = -1 ∧
      hopfLink.toSphere.sphereMirror.sphereLinkingNumber 0 1 = 1 := by
  have h : hopfLink.toSphere.sphereLinkingNumber 0 1 = -1 := by
    rw [Link.sphereLinkingNumber_toSphere]
    exact Link.linkingNumber_hopfLink (by decide)
  refine ⟨h, ?_⟩
  rw [sphereLinkingNumber_sphereMirror, h, neg_neg]

/-- The mirror image is not the identity up to isotopy: the Hopf link of the 3-sphere, with its
circles ordered and oriented, is not isotopic to its mirror image. -/
theorem sphereMirror_hopfLink_not_isotopic :
    ¬ hopfLink.toSphere.sphereMirror.IsotopicB hopfLink.toSphere := fun h => by
  have h1 := h.sphereLinkingNumber_eq 0 1
  rw [sphereLinkingNumber_sphereMirror_hopfLink.1, sphereLinkingNumber_sphereMirror_hopfLink.2]
    at h1
  norm_num at h1

/-- The mirror image is not the reversal of all components either: reversing both circles of the
Hopf link keeps their linking number `-1`, the mirror image has `1`. -/
theorem sphereMirror_hopfLink_not_isotopic_reverse :
    ¬ hopfLink.toSphere.sphereMirror.IsotopicB hopfLink.reverse.toSphere := fun h => by
  have h1 := h.sphereLinkingNumber_eq 0 1
  rw [sphereLinkingNumber_sphereMirror_hopfLink.2, Link.sphereLinkingNumber_toSphere] at h1
  have h2 : hopfLink.reverse.linkingNumber 0 1 = -1 := by
    have h3 := Link.linkingNumber_reverse hopfLink 0 1
    rw [h3]
    exact Link.linkingNumber_hopfLink (by decide)
  rw [h2] at h1
  norm_num at h1

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- The choice of the hyperplane does not matter: the image of a link under the reflection of
another coordinate `x_k` is isotopic to its mirror image. -/
theorem rotate_coordReflection_isotopic_sphereMirror
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (k : Fin 4) (hk : k ≠ 2)
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hA : ∀ x j, A x j = if j = k then -x j else x j) :
    (L.rotate A).IsotopicB L.sphereMirror := by
  set R := InnerProductGeometry.coordRotation (2 : Fin 4) k hk.symm (Real.pi / 2) with hR
  have hR' : ∀ x j, R x j = if j = 2 then -x k else if j = k then x 2 else x j := by
    intro x j
    rw [hR, InnerProductGeometry.coordRotation_apply]
    simp
  have hRs : ∀ x j, R.symm x j = if j = 2 then x k else if j = k then -x 2 else x j := by
    intro x j
    have h1 : R (R.symm x) = x := R.apply_symm_apply x
    have h2 := hR' (R.symm x) 2
    have hk' := hR' (R.symm x) k
    rw [h1] at h2 hk'
    simp only [if_true, if_neg hk] at h2 hk'
    by_cases hj2 : j = 2
    · subst hj2
      rw [if_pos rfl, hk']
    · by_cases hjk : j = k
      · subst hjk
        rw [if_neg hj2, if_pos rfl, h2, neg_neg]
      · rw [if_neg hj2, if_neg hjk]
        have hj := hR' (R.symm x) j
        rw [h1, if_neg hj2, if_neg hjk] at hj
        exact hj.symm
  have e : L.rotate A = ((L.rotate R.symm).sphereMirror).rotate R := by
    refine Link.ext fun i t => Subtype.ext ?_
    show A (L i t) = R (sphereMirrorMap (R.symm (L i t)))
    ext j
    rw [hA, hR', sphereMirrorMap_apply]
    by_cases hj2 : j = 2
    · subst hj2
      rw [if_neg hk.symm, if_pos rfl]
      have hk3 : ∀ y : EuclideanSpace ℝ (Fin 4),
          (!₂[y 0, y 1, -y 2, y 3] : EuclideanSpace ℝ (Fin 4)) k = y k := by
        intro y
        fin_cases k <;> first | rfl | exact absurd rfl hk
      rw [hk3, hRs, if_neg hk, if_pos rfl, neg_neg]
    · by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, if_neg hj2, if_pos rfl]
        show -(L i t : EuclideanSpace ℝ (Fin 4)) j = -(R.symm (L i t) 2)
        rw [hRs, if_pos rfl]
      · rw [if_neg hjk, if_neg hj2, if_neg hjk]
        have hj3 : ∀ y : EuclideanSpace ℝ (Fin 4),
            (!₂[y 0, y 1, -y 2, y 3] : EuclideanSpace ℝ (Fin 4)) j = y j := by
          intro y
          fin_cases j <;> first | rfl | exact absurd rfl hj2
        rw [hj3, hRs, if_neg hj2, if_neg hjk]
  rw [e]
  have h1 : (L.rotate R.symm).IsotopicB L := by
    have h := Link.isotopic_rotate_coordRotation (L.rotate R.symm) hk.symm (Real.pi / 2)
    rw [← hR, Link.rotate_symm_rotate] at h
    exact h
  have h2 : ((L.rotate R.symm).sphereMirror).IsotopicB
      (((L.rotate R.symm).sphereMirror).rotate R) :=
    Link.isotopic_rotate_coordRotation _ hk.symm (Real.pi / 2)
  exact h2.symm.trans (sphereMirror_isotopic h1)

end SphereMirrorSanity

end Knot
