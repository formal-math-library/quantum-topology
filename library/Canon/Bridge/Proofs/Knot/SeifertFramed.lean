import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Knot.SolidTorus
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Lemmas.Knot.Longitude
import Canon.Other.Proofs.Lemmas.Knot.Tube.Rigidity

/-!
# Preferred tubes of knots of the 3-sphere

A zero-framed orientation preserving `Knot.Tube` of a knot gives a Seifert-framed orientation
preserving tube of the kind of the other part of the library, with the same exterior and boundary torus.
Conversely every such tube, even a tame one, has its exterior carried onto that of any zero-framed
orientation preserving `Knot.Tube` of the knot, each boundary point to the one with the same
coordinates, or each to the one with both coordinates inverted.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The image of a knot is the image of its only component. -/
theorem range_eq_carrier : range (K 0) = K.carrier := by
  ext x
  simp [Link.carrier, Fin.exists_fin_one]

/-- A zero-framed orientation preserving tube of a knot is a Seifert-framed oriented tube. -/
theorem isSeifertFramedTube_sphere (T : Tube K) (h0 : T.IsZeroFramed)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    Canon.IsSeifertFramedTube (Canon.ManifoldOrientation.sphere 3) K.carrier (T.circleTube 0) := by
  rw [← Manifold.toOther_sphereOrientation, ← range_eq_carrier]
  exact T.isSeifertFramedTube_circleTube hT h0 0

/-- The core of the solid torus of a tube is the knot. -/
theorem tubeCore_solidTorus (T : Tube K) : Canon.tubeCore T.solidTorus = K.carrier :=
  (T.range_circleTube_core 0).trans range_eq_carrier

/-- The solid torus of an orientation preserving tube preserves orientation. -/
theorem isOrientationPreservingTube_solidTorus (T : Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    Canon.IsOrientationPreservingTube T.solidTorus :=
  Canon.IsOrientedTube.isOrientationPreservingTube_restrict
    (Manifold.toOther_sphereOrientation 3 ▸ T.isOrientedTube_circleTube hT 0)

/-- The solid torus of a zero-framed orientation preserving tube is Seifert framed. -/
theorem isSeifertFramed_solidTorus (T : Tube K) (h0 : T.IsZeroFramed)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    Canon.IsSeifertFramed T.solidTorus :=
  (T.isSeifertFramedTube_sphere h0 hT).isSeifertFramed_restrict.1

/-- The boundary parametrisation of the solid torus is the tube on the unit circle bundle. -/
theorem solidTorus_boundaryMap (T : Tube K) (p : Canon.Torus) :
    T.solidTorus (Canon.SolidTorus.boundaryMap p) =
      T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ)) :=
  rfl

/-- Every zero-framed orientation preserving tube of a knot gives a preferred tube with the same
core, exterior and boundary torus. -/
theorem isPreferred_solidTorus (T : Tube K) (h0 : T.IsZeroFramed)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    Canon.IsOrientationPreservingTube T.solidTorus ∧ Canon.IsSeifertFramed T.solidTorus ∧
      Canon.tubeCore T.solidTorus = K.carrier :=
  ⟨T.isOrientationPreservingTube_solidTorus hT, T.isSeifertFramed_solidTorus h0 hT,
    T.tubeCore_solidTorus⟩

/-- The exterior of a preferred tame tube of a knot is carried onto that of a zero-framed
orientation preserving tube, with the boundary coordinates kept or both inverted. -/
theorem exists_exteriorHomeomorph_of_preferred (T : Tube K) (h0 : T.IsZeroFramed)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {τ : Canon.SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hτ : Canon.IsTube τ)
    (ho : Canon.IsOrientationPreservingTube τ) (hS : Canon.IsSeifertFramed τ)
    (hK : Canon.tubeCore τ = K.carrier) :
    ∃ (s : ℤ) (e : Canon.knotExterior τ ≃ₜ ↥T.exterior), (s = 1 ∨ s = -1) ∧
      ∀ p : Canon.Torus, (e (hτ.isTubeFamily.boundaryTorus () p) : sphere _ _) =
        T 0 (Complex.arg ((p.1 ^ s : Circle) : ℂ), ((p.2 ^ s : Circle) : ℂ)) := by
  obtain ⟨R, hR, hR', e, he⟩ :=
    hτ.exists_exteriorHomeomorph_smooth ho hS hK (T.isSeifertFramedTube_sphere h0 hT)
  have hboundary : ∀ p : Canon.Torus,
      (e (hτ.isTubeFamily.boundaryTorus () p) : sphere _ _) = R (p.1, (p.2 : ℂ)) :=
    fun p => congrArg Subtype.val (he p)
  rcases hR with rfl | rfl
  · exact ⟨1, e.trans (Homeomorph.setCongr T.knotExterior_solidTorus), Or.inl rfl,
      fun p => (hboundary p).trans (by simp [circleTube])⟩
  · have hext : Canon.knotExterior (Canon.closedUnitTube (T.circleTube 0 ∘ Canon.tubeReversal)) =
        T.exterior := by
      rw [← T.knotExterior_solidTorus]
      simp only [Canon.knotExterior, Canon.tubeExterior, iUnion_const]
      refine congrArg compl (Set.ext fun x => ⟨?_, ?_⟩) <;> rintro ⟨p, hp, rfl⟩ <;>
        exact ⟨(p.1⁻¹, ⟨(starRingEnd ℂ) p.2, mem_closedBall_zero_iff.2
          ((Complex.norm_conj _).trans_le (mem_closedBall_zero_iff.1 p.2.2))⟩),
          (Complex.norm_conj _).trans_lt hp,
          by simp [solidTorus, Canon.closedUnitTube, Canon.tubeReversal_apply]⟩
    refine ⟨-1, e.trans (Homeomorph.setCongr hext), Or.inr rfl, fun p => (hboundary p).trans ?_⟩
    simp [circleTube, Canon.tubeReversal_apply, ← Circle.coe_inv_eq_conj]

/-- Every knot of the 3-sphere has a zero-framed orientation preserving tube onto whose exterior
that of any given preferred tame tube is carried. -/
theorem exists_exteriorHomeomorph_preferred
    {τ : Canon.SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hτ : Canon.IsTube τ)
    (ho : Canon.IsOrientationPreservingTube τ) (hS : Canon.IsSeifertFramed τ)
    (hK : Canon.tubeCore τ = K.carrier) :
    ∃ T : Tube K, T.IsZeroFramed ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∃ (s : ℤ) (e : Canon.knotExterior τ ≃ₜ ↥T.exterior), (s = 1 ∨ s = -1) ∧
        ∀ p : Canon.Torus, (e (hτ.isTubeFamily.boundaryTorus () p) : sphere _ _) =
          T 0 (Complex.arg ((p.1 ^ s : Circle) : ℂ), ((p.2 ^ s : Circle) : ℂ)) := by
  obtain ⟨T, h0, hT, -⟩ :=
    exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (subset_univ _)
  exact ⟨T, h0, hT, T.exists_exteriorHomeomorph_of_preferred h0 hT hτ ho hS hK⟩

end Knot.Tube
