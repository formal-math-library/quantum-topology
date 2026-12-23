/-
Twisted tubes and the integral surgeries on a knot in the three-sphere.
-/
import Canon.DehnSurgery.Knot
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.RationalSurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryRationalHomologySphere
import Canon.Lemmas.Manifold3.UnitFramedBracket

/-!
# Shifting the framing of a surgery

Along a tube twisted `k` times the surgery with coefficient `a` is the surgery with coefficient
`a + k` along the tube itself, so the longitudes `0` and `μ + λ` of twisted tubes give the pairs
of consecutive integral surgeries.  The integral surgeries on a knot in the three-sphere with
non-zero slope are rational homology spheres with first homology of the order of the slope.

## Main results

* `FloerAnalysis.Surgery.isOrientedDehnSurgery_twist_iff`: the shift of the coefficient.
* `FloerAnalysis.Surgery.exists_isOrientedDehnSurgery_int`: integral surgeries exist, closed.
* `FloerAnalysis.Surgery.exists_diffeomorph_of_isKnotFilling`: a filling has a model in the lowest
  universe.
* `FloerAnalysis.Surgery.isRationalHomologySphere_and_firstHomologyOrder`: their homology.
-/

open scoped Manifold ContDiff
open Metric Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- Surgery with coefficients `p / q` along a tube twisted `k` times is surgery with coefficients
`(p + k q) / q` along the tube. -/
theorem isOrientedDehnSurgery_of_twist {k p q : Fin 1 → ℤ}
    (h : IsOrientedDehnSurgery oY (T.twist k) p q oM) :
    IsOrientedDehnSurgery oY T (fun i => p i + k i * q i) q oM := by
  obtain ⟨hM, hT, e, g, r, s, he, hes, hor, hgs, hgo, hcov, hdet, hglue⟩ := h
  refine ⟨hM, fun i => (Knot.Tube.twist_preserves_iff k).1 (hT i), e, g,
    fun i => r i + k i * s i, s, he, hes, hor, hgs, hgo, hcov, fun i => ?_,
    (SurgeryData.glue_twist_iff T k p q r s).1 hglue⟩
  have := hdet i
  simp only
  linarith

/-- **The shift of an integral coefficient.**  Surgery with coefficient `a` along a tube twisted
`k` times is surgery with coefficient `a + k` along the tube. -/
theorem isOrientedDehnSurgery_twist_iff (a k : ℤ) :
    IsOrientedDehnSurgery oY (T.twist fun _ => k) (fun _ => a) (fun _ => 1) oM ↔
      IsOrientedDehnSurgery oY T (fun _ => a + k) (fun _ => 1) oM := by
  refine ⟨fun h => by simpa using isOrientedDehnSurgery_of_twist h, fun h => ?_⟩
  exact IsOrientedDehnSurgery.twist (k := fun _ => k) (p := fun _ => a) (by simpa using h)

/-- On a closed oriented manifold every integral surgery along a positively oriented tube is a
closed oriented manifold. -/
theorem exists_isOrientedDehnSurgery_int {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
    (hT : T.PreservesOrientation oY) (a : ℤ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N),
      IsOrientedDehnSurgery oY T (fun _ => a) (fun _ => 1) oN := by
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery ⟨Y, oY⟩ T hT
    (p := fun _ => a) (q := fun _ => 1) fun _ => isCoprime_one_right
  exact ⟨N.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    N.orientation, hN⟩

variable {J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {U : Knot.Tube J}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- An integral filling of a knot in the three-sphere is diffeomorphic, orientations kept, to a
closed oriented surgery in the lowest universe. -/
theorem exists_diffeomorph_of_isKnotFilling {a : ℤ} (h : DehnSurgery.IsKnotFilling U a 1 N) :
    ∃ (N' : Type) (_ : TopologicalSpace N') (_ : T2Space N') (_ : CompactSpace N')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N') (_ : IsManifold (𝓡 3) ∞ N')
      (oN' : Manifold.Orientation (𝓡 3) N') (oN : Manifold.Orientation (𝓡 3) N)
      (e : N' ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => a) (fun _ => 1) oN' ∧
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => a) (fun _ => 1) oN ∧
        oN'.Preserves oN e := by
  obtain ⟨-, oN, hN⟩ := h
  obtain ⟨N', i₁, i₂, i₃, i₄, i₅, oN', hN'⟩ := exists_isOrientedDehnSurgery_int hN.2.1 a
  obtain ⟨e, he⟩ := hN'.exists_diffeomorph hN
  exact ⟨N', i₁, i₂, i₃, i₄, i₅, oN', oN, e, hN', hN, he⟩

/-- **The homology of an integral surgery.**  On a knot in the three-sphere, along a zero-framed
tube, the surgery with slope `a ≠ 0` is a rational homology sphere, and its first homology has
order `|a|`. -/
theorem isRationalHomologySphere_and_firstHomologyOrder {oN : Manifold.Orientation (𝓡 3) N}
    {a : ℤ} (hz : U.IsZeroFramed) (ha : a ≠ 0)
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => a) (fun _ => 1) oN) :
    IsRationalHomologySphere (𝓡 3) N ∧ firstHomologyOrder N = a.natAbs := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  refine ⟨h.isRationalHomologySphere hz ha, ?_⟩
  rw [h.firstHomologyOrder_eq_natAbs_det, Matrix.det_fin_one, surgeryRelationMatrix_apply,
    if_pos rfl, Knot.Link.linkingMatrix_apply_self, U.isZeroFramed_iff_corePair.1 hz 0, mul_zero,
    add_zero]

end FloerAnalysis.Surgery
