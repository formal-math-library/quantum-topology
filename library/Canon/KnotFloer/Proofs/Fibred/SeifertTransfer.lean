/-
A Seifert surface of the three-sphere read in space.
-/
import Canon.Bridge.Proofs.Knot.Genus
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Lemmas.Knot.SeifertInvariance

/-!
# Seifert surfaces of the sphere as surfaces of space

A rotation of the sphere isotopic to the identity carries a point off a Seifert surface to the
pole, and what is left is stereographically a surface of space, of a knot isotopic to the given
one.

## Main results

* `FarFloer.FibredDetection.exists_seifertSurface_of_isSeifertSurface`
-/

open scoped Manifold ContDiff
open Metric Set Knot
open Canon (SeifertSurface)

noncomputable section

namespace FarFloer.FibredDetection

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {g : ℕ}

/-- A Seifert surface of the sphere is carried by a rotation onto the image of a surface of
space. -/
theorem exists_seifertSurface_of_isSeifertSurface (hS : IsSeifertSurface K S)
    (hg : Surface.IsOfType S g 1 0) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : SeifertSurface k.toPeriodOneKnot.1)
      (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      K.IsotopicB k.toSphere ∧ k.toPeriodOneKnot.1.HasSeifertGenus (genus K) ∧ F.HasGenus g ∧
        L.carrier = k.toPeriodOneKnot.1.sphereImage ∧
        K.carrier = Φ '' L.carrier ∧ S = Φ '' (Canon.toSphereThree '' F.carrier) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨q, hq⟩ : ∃ q, q ∉ S := by
    by_contra hall
    push Not at hall
    exact hS.ne_univ (eq_univ_of_forall hall)
  obtain ⟨B, hB, hiso⟩ := Link.exists_isometry_pole_forall_isotopic
    (q : EuclideanSpace ℝ (Fin 4)) (by simp)
  set L := K.rotate B.symm with hL
  obtain ⟨K', hK', hK'iso⟩ := hiso 1 L
  rw [show K' = K from Link.ext fun i t => Subtype.ext (by
    rw [hK', hL, Link.coe_rotate_apply, LinearIsometryEquiv.apply_symm_apply])] at hK'iso
  set Φ := Manifold.sphereDiffeomorph (n := 3) B.symm with hΦ
  have hcar : L.carrier = Φ '' K.carrier := Link.carrier_map _ _ _ _ _
  have hpole : spherePole ∉ Φ '' S := by
    rintro ⟨x, hx, hxp⟩
    have h1 : (B.symm (x : EuclideanSpace ℝ (Fin 4))) = EuclideanSpace.single 3 1 := by
      rw [← Manifold.coe_sphereDiffeomorph (n := 3), ← hΦ, hxp]
      rfl
    have h2 : (x : EuclideanSpace ℝ (Fin 4)) = q := by
      rw [← B.symm.injective.eq_iff, h1, ← hB, LinearIsometryEquiv.symm_apply_apply]
    rw [Subtype.ext h2] at hx
    exact hq hx
  have hLS : IsSeifertSurface L (Φ '' S) := hS.image Φ (by simp) hcar
  obtain ⟨k, hk, hki⟩ := Link.exists_toSphere_eq_sphereImage_eq L (fun hp =>
    hpole (spherePole_eq_northPole ▸ hLS.carrier_subset hp))
  rw [← hk] at hLS
  obtain ⟨F, hF, hFg⟩ := Link.exists_other_of_isSeifertSurface (hLS.of_toSphere hpole)
    (isOfType_preimage_stereoInv hpole (hg.of_homeomorph (Φ.toHomeomorph.image S)))
  have hKL : K.IsotopicB k.toSphere := hk ▸ hK'iso
  refine ⟨k, F, Φ.symm, L, hKL, (Link.hasSeifertGenus_iff_genus_of_isotopicB hKL).2 rfl, hFg,
    hki.symm, ?_, ?_⟩
  · rw [hcar, image_image]
    simp
  · rw [hF, toSphereThree_eq_stereoInv, image_preimage_eq_of_subset, image_image]
    · simp
    · rw [range_stereoInv_eq_compl_pole]
      exact fun y hy hyp => hpole (hyp ▸ hy)

end FarFloer.FibredDetection

end
