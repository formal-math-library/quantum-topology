/-
Planar models of bordisms of dimension two: placements, disjoint unions, the cylinder.
-/
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.PlanarDomain.Annulus
import Canon.Lemmas.PlanarDomain.Diffeo.Scale

/-!
# Planar models of bordisms

A planar embedding of a bordism of dimension two (`BordismB.IsPlanarEmbedding`) can be moved by
an orientation-preserving diffeomorphism of the plane, and two planar embeddings with disjoint
images make up a planar embedding of the disjoint union.  The cylinder over the circle has a
planar model, a round annulus.  These are the pieces from which relations between the disc, the
pair of pants and the cylinder are read off in the plane
(`BordismB.IsGluing.exists_of_isSmoothDomain`).

## Main results

* `BordismB.IsPlanarEmbedding.comp_isOrientedDiffeo`, `BordismB.IsPlanarEmbedding.sum`: placements
  and disjoint unions of planar embeddings.
* `BordismB.exists_isPlanarEmbedding_cylinder`: the cylinder over the circle as a round annulus
  between the radii `ρ₀` and `1`, with polar collars near the two boundary circles.
* `BordismB.IsStandardDisc.outCollar_eq_polar`, `BordismB.IsStandardPants.inCollar_inl_eq_polar`,
  `BordismB.IsStandardPants.inCollar_inr_eq_polar`, `BordismB.IsStandardPants.outCollar_eq_polar`:
  the collars of the standard disc and pair of pants as polar collars.
-/

open Set Filter Function
open scoped ContDiff Topology Manifold

noncomputable section

namespace PlaneDiffeo

/-- An orientation-preserving diffeomorphism of the plane is a local diffeomorphism. -/
theorem IsOrientedDiffeo.isLocalDiffeomorph {F : ℂ ≃ₜ ℂ} (hF : IsOrientedDiffeo F) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F :=
  (⟨F.toEquiv, contMDiff_iff_contDiff.mpr hF.contDiff,
    contMDiff_iff_contDiff.mpr hF.contDiff_symm⟩ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ).isLocalDiffeomorph

end PlaneDiffeo

namespace PlanarDomain

/-- An affine image of a polar collar about the origin is a polar collar. -/
theorem add_smul_polar (b : ℂ) (c r : ℝ) (p : ℝ × Circle) :
    b + c • polar 0 r p = polar b (c * r) p := by
  simp only [polar, zero_add, Complex.real_smul]
  push_cast
  ring

/-- The polar collar at height `0`. -/
theorem polar_zero_right (a : ℂ) (r : ℝ) (w : Circle) : polar a r (0, w) = a + (r : ℂ) * w := by
  simp [polar, kappa_zero]

end PlanarDomain

namespace BordismB

section General

variable {M N M' N' : ClosedOrientedManifold 1} {W : BordismB M N} {ι : W.carrier → ℂ}
  {W' : BordismB M' N'} {ι' : W'.carrier → ℂ}

/-- A planar embedding followed by an orientation-preserving diffeomorphism of the plane is a
planar embedding. -/
theorem IsPlanarEmbedding.comp_isOrientedDiffeo (h : W.IsPlanarEmbedding ι) {F : ℂ ≃ₜ ℂ}
    (hF : PlaneDiffeo.IsOrientedDiffeo F) : W.IsPlanarEmbedding (F ∘ ι) := by
  refine isPlanarEmbedding_iff.2
    ⟨h.isSmoothDomain.comp_homeomorph F hF.contDiff hF.contDiff_symm, fun x => ?_⟩
  exact Manifold.Orientation.PreservesAt.ofModel_comp PlanarDomain.complexOrientation
    (h.preserves x) (hF.det_pos _) (hF.contDiff.differentiable (by simp) _)
    (h.2.1.mdifferentiable (by simp) _)

/-- Planar embeddings of two bordisms with disjoint images make up a planar embedding of their
disjoint union. -/
theorem IsPlanarEmbedding.sum (h : W.IsPlanarEmbedding ι) (h' : W'.IsPlanarEmbedding ι')
    (hd : Disjoint (range ι) (range ι')) : (W.sum W').IsPlanarEmbedding (Sum.elim ι ι') := by
  refine isPlanarEmbedding_iff.2 ⟨h.isSmoothDomain.sumElim h'.isSmoothDomain hd
    (isCompact_range h.continuous).isClosed (isCompact_range h'.continuous).isClosed, ?_⟩
  exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨h.preserves, h'.preserves⟩

end General

/-- The cylinder over the circle has a planar model: the round annulus between the radii `ρ₀`
and `1` about the origin, with the polar collars of its two boundary circles near the ends. -/
theorem exists_isPlanarEmbedding_cylinder {ρ₀ : ℝ} (h0 : 0 < ρ₀) (h1 : ρ₀ ≤ 1 / 6) :
    ∃ ι : (cylinder circle).carrier → ℂ, (cylinder circle).IsPlanarEmbedding ι ∧
      range ι = {z : ℂ | ρ₀ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ∧
      (∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 ≤ 1 / 2 →
        ι ((cylinder circle).inCollar p) =
          PlanarDomain.polar 0 ρ₀ (Manifold.halfLineCoord p.1, p.2)) ∧
      ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 ≤ 1 / 2 →
        ι ((cylinder circle).outCollar p) =
          PlanarDomain.polar 0 1 (-Manifold.halfLineCoord p.1, p.2) := by
  obtain ⟨ρ, hρ, hd, hin, hout⟩ := PlanarDomain.exists_annulusProfile h0 h1
  have hρ0 : ρ 0 = ρ₀ := by
    rw [hin 0 (by norm_num)]
    simp [collarProfileInv, PlanarDomain.kappa_zero]
  have hρ1 : ρ 1 = 1 := by
    rw [hout 1 (by norm_num)]
    simp [collarProfileInv, PlanarDomain.kappa_zero]
  have hpos : 0 < ρ 0 := hρ0 ▸ h0
  refine ⟨fun x => PlanarDomain.annulusMap ρ (cylinderDiffeomorph circle x), ?_, ?_, ?_, ?_⟩
  · refine isPlanarEmbedding_iff.2 ⟨?_, ?_⟩
    · exact (PlanarDomain.isSmoothDomain_annulusMap hρ hd hpos).comp_diffeomorph
        (cylinderDiffeomorph circle)
    · intro x
      exact Manifold.Orientation.PreservesAt.comp
        (PlanarDomain.preserves_annulusMap hρ hd hpos _) (preserves_cylinderDiffeomorph circle x)
        ((PlanarDomain.contMDiff_annulusMap hρ).mdifferentiable (by simp) _)
        ((cylinderDiffeomorph circle).mdifferentiable (by simp) _)
  · have hs : Function.Surjective (cylinderDiffeomorph circle) :=
      (cylinderDiffeomorph circle).surjective
    have h : range (fun x => PlanarDomain.annulusMap ρ (cylinderDiffeomorph circle x)) =
        range (PlanarDomain.annulusMap ρ) := hs.range_comp (PlanarDomain.annulusMap ρ)
    rw [h, PlanarDomain.range_annulusMap hρ hd hpos, hρ0, hρ1]
  · intro p hp
    exact PlanarDomain.annulusMap_cylinderInCollar hin p hp
  · intro p hp
    exact PlanarDomain.annulusMap_cylinderOutCollar hout p hp

section Polar

open PlanarDomain

variable {W : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : W.carrier → ℂ}

/-- The collar of the standard disc is the reflected polar collar of the unit circle. -/
theorem IsStandardDisc.outCollar_eq_polar (h : IsStandardDisc W ι)
    (p : EuclideanHalfSpace 1 × Circle) :
    ι (W.outCollar p) = polar 0 1 (-Manifold.halfLineCoord p.1, p.2) := by
  rw [h.2.2 p]
  simp only [polar, kappa, Manifold.halfLineCoord, Real.arctan_neg, zero_add, one_mul]
  congr 2
  ring

variable {V : BordismB (circle.sum circle) circle} {κ : V.carrier → ℂ}

/-- The collar of the first leg of the standard pair of pants is a polar collar. -/
theorem IsStandardPants.inCollar_inl_eq_polar (h : IsStandardPants V κ)
    (p : EuclideanHalfSpace 1 × Circle) :
    κ (V.inCollar (p.1, Sum.inl p.2)) =
      polar (-1 / 4) (1 / 12) (Manifold.halfLineCoord p.1, p.2) := by
  rw [h.2.2.1 p]
  simp only [polar, kappa, Manifold.halfLineCoord]
  congr 3
  ring

/-- The collar of the second leg of the standard pair of pants is a polar collar. -/
theorem IsStandardPants.inCollar_inr_eq_polar (h : IsStandardPants V κ)
    (p : EuclideanHalfSpace 1 × Circle) :
    κ (V.inCollar (p.1, Sum.inr p.2)) =
      polar (1 / 4) (1 / 12) (Manifold.halfLineCoord p.1, p.2) := by
  rw [h.2.2.2.1 p]
  simp only [polar, kappa, Manifold.halfLineCoord]
  congr 3
  ring

/-- The collar of the waist of the standard pair of pants is the reflected polar collar of the
unit circle. -/
theorem IsStandardPants.outCollar_eq_polar (h : IsStandardPants V κ)
    (p : EuclideanHalfSpace 1 × Circle) :
    κ (V.outCollar p) = polar 0 1 (-Manifold.halfLineCoord p.1, p.2) := by
  rw [h.2.2.2.2 p]
  simp only [polar, kappa, Manifold.halfLineCoord, Real.arctan_neg, zero_add, one_mul]
  congr 2
  ring

end Polar

end BordismB
