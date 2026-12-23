/-
An oriented Dehn surgery on a knot is a solid torus glued to the exterior of the knot.
-/
import Canon.Lemmas.Manifold3.DehnSurgeryTube
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryLink

/-!
# Oriented Dehn surgery on a knot as a glued space

The library describes an oriented Dehn surgery by open pieces: the complement of the link and
open solid tori cover the new manifold.  Other sources remove an open tube and glue a closed solid
torus `D² × S¹` to the exterior of the knot, by a homeomorphism of the boundary tori which carries
the meridian `∂D² × {1}` to the surgery curve.  The two constructions have the same results.

## Main results

* `Checks.DehnSurgery.isDehnSurgery`: the space beneath an oriented Dehn surgery is a Dehn filling
  of the exterior of the link.
* `Checks.DehnSurgery.nonempty_homeomorph_gluedSpace_iff`: a space is homeomorphic to the glued
  space exactly if it is homeomorphic to an oriented 3-manifold obtained by the surgery.
-/

open Manifold3 Set Topology
open scoped Manifold ContDiff

universe u v

namespace Checks.DehnSurgery

/-- The space beneath an oriented Dehn surgery on a link in a second countable manifold is
obtained from the exterior of the link by Dehn filling along the surgery curves. -/
theorem isDehnSurgery {Y : Type*} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {n : ℕ}
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
    {p q : Fin n → ℤ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} (h : IsOrientedDehnSurgery oY T p q oN) :
    IsDehnSurgery T p q N := by
  obtain ⟨hN, -, e, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue⟩ := h
  exact SurgeryData.isDehnSurgery he.isEmbedding hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue

/-- Let `T` be a tube of a knot in an oriented 3-manifold which preserves orientation, and let `φ`
be a homeomorphism from the torus `∂D² × S¹` onto the boundary of the tube which carries the
meridian `∂D² × {1}` to the curve that winds `p` times around the knot and `q` times along it.
A space is homeomorphic to the space glued from the exterior of the knot and the solid torus
`D² × S¹` along `φ` exactly if it is homeomorphic to an oriented 3-manifold obtained by oriented
Dehn surgery with coefficient `p / q`. -/
theorem nonempty_homeomorph_gluedSpace_iff {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (oY : Manifold.Orientation (𝓡 3) Y) {K : Knot.Link (𝓡 3) Y 1} (T : Knot.Tube K)
    (hT : T.PreservesOrientation oY) (p q : ℤ) (φ : Circle × Circle → T.exterior)
    (hφ : IsEmbedding φ) (hrange : range φ = Subtype.val ⁻¹' T.boundaryTorus 0)
    (hcurve : ∀ z, (φ (z, 1) : Y) = tubeCurve T 0 p q z) (W : Type v) [TopologicalSpace W] :
    Nonempty (GluedSpace φ torusToSolidTorus ≃ₜ W) ↔
      ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
        (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N),
        IsOrientedDehnSurgery oY T (fun _ => p) (fun _ => q) oN ∧ Nonempty (N ≃ₜ W) := by
  have key {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
      (hN : IsOrientedDehnSurgery oY T (fun _ => p) (fun _ => q) oN) :
      Nonempty (GluedSpace φ torusToSolidTorus ≃ₜ N) :=
    (isDehnSurgery hN).nonempty_homeomorph_gluedSpace hφ hrange hcurve
  constructor
  · rintro ⟨e⟩
    obtain ⟨r, s, hdet⟩ := exists_det_eq_one_of_isCoprime
      ((isDehnSurgery_iff_nonempty_homeomorph_gluedSpace T p q φ hφ hrange hcurve W).2
        ⟨e⟩).isCoprime
    obtain ⟨oN, hN⟩ := exists_isOrientedDehnSurgery oY T hT hdet
    obtain ⟨f⟩ := key hN
    exact ⟨_, _, _, inferInstance, oN, hN, ⟨f.symm.trans e⟩⟩
  · rintro ⟨N, _, _, _, oN, hN, ⟨e⟩⟩
    obtain ⟨f⟩ := key hN
    exact ⟨f.trans e⟩

end Checks.DehnSurgery
