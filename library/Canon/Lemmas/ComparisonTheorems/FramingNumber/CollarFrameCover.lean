/-
Frames of the tangent bundle of a bounding four-manifold for the collapse of its boundary.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollapsedBundleCore
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollarPositive

/-!
# Frames for the collapse of a framed boundary
-/

open Bundle Module Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (W : BordismB.Bounding (𝓡 3) M o)
  (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)

open Classical in
/-- The outward normal and the frame along the collar, as an isomorphism of `ℝ⁴` with each tangent
space; off the collar some isomorphism. -/
def collarFrameEquiv (x : W.carrier) :
    EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] TangentSpace boundingCorners x :=
  if h : x ∈ range W.collar then
    (fourEquiv.trans (productEquiv τ h.choose)).trans (collarDifferential W h.choose)
  else fourEquiv

/-- The frame at a point of the collar. -/
theorem collarFrameEquiv_collar (p : EuclideanHalfSpace 1 × M) :
    collarFrameEquiv W τ (W.collar p) =
      (fourEquiv.trans (productEquiv τ p)).trans (collarDifferential W p) := by
  have h : W.collar p ∈ range W.collar := mem_range_self p
  have hp : h.choose = p := W.injective_collar h.choose_spec
  refine (dif_pos h).trans ?_
  rw [hp]
  rfl

/-- In the frame along the collar a vector is the combination of the outward normal and the fields
of the framing. -/
theorem collarFrameEquiv_apply {x : W.carrier} (hx : x ∈ range W.collar)
    (v : EuclideanSpace ℝ (Fin 4)) :
    collarFrameEquiv W τ x v = ∑ i, v i • collarVectorField τ W i x := by
  obtain ⟨p, rfl⟩ := hx
  have hv : fourEquiv v = ∑ i, v i • boundingBasis i := by
    have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
    conv_lhs => rw [← h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    exact congrArg (v i • ·) ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv_apply i
      boundingBasis (Equiv.refl _))
  rw [collarFrameEquiv_collar]
  change collarDifferential W p (productEquiv τ p (fourEquiv v)) = _
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, collarVectorField_collar]
  refine congrArg (v i • ·) ?_
  have h : productEquiv τ p (boundingBasis i) = collarFrame τ p i :=
    Manifold3.KKT.productFrameMap_boundingBasis τ p i
  rw [h]
  exact DFunLike.congr_fun
    ((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv_coe (by simp)) _

/-- The frame along the collar is continuous. -/
theorem continuousOn_collarFrameEquiv
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) (v : EuclideanSpace ℝ (Fin 4)) :
    ContinuousOn (fun x => (TotalSpace.mk' BoundingModel x (collarFrameEquiv W τ x v) :
      TangentBundle boundingCorners W.carrier)) (range W.collar) := by
  rintro _ ⟨p, rfl⟩
  have h : ContMDiffAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun x => (TotalSpace.mk' BoundingModel x (∑ i, v i • collarVectorField τ W i x) :
        TangentBundle boundingCorners W.carrier)) (W.collar p) :=
    ContMDiffAt.sum_section fun i _ =>
      (contMDiffAt_collarVectorField τ W hτ i p).const_smul_section
  refine (h.continuousAt.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [(Manifold3.KKT.isOpen_range_collar W).mem_nhds (mem_range_self p)] with x hx
  rw [collarFrameEquiv_apply W τ hx]

/-- **Frames for the collapse of a framed boundary.**  The tangent bundle of a bounding manifold has
positive continuous frames over an open cover, one of them the frame along the collar and the others
off the boundary. -/
theorem exists_frameCover (hτ : IsFraming o τ)
    (hτ' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) :
    ∃ c : FrameCover ℝ (boundingCorners.boundary W.carrier) BoundingModel
        (TangentSpace boundingCorners : W.carrier → Type) (EuclideanSpace ℝ (Fin 4)),
      c.U none = range W.collar ∧ c.g none = collarFrameEquiv W τ ∧
      ∀ i, ∀ x ∈ c.U i, _root_.Orientation.map (Fin (finrank ℝ BoundingModel)) (c.g i x)
        fourBasis.orientation = W.orientation.toFun x := by
  have hcl : IsClosed (boundingCorners.boundary W.carrier) :=
    ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  choose U g hUo hxU hgc hgp using fun x₀ : W.carrier =>
    exists_positive_frame W.orientation (by simp) fourBasis x₀
  refine ⟨⟨fun i => i.elim (range W.collar) fun x => U x \ boundingCorners.boundary W.carrier,
    fun i => i.elim (collarFrameEquiv W τ) g, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  · rintro (_ | x)
    · exact Manifold3.KKT.isOpen_range_collar W
    · exact (hUo x).sdiff hcl
  · rw [W.boundary_eq]
    exact image_subset_range _ _
  · exact fun x a ha h => h.2 ha
  · exact fun x hx => ⟨hxU x, hx⟩
  · rintro (_ | x) v
    · exact continuousOn_collarFrameEquiv W τ hτ' v
    · exact (hgc x v).mono sdiff_subset
  · rintro (_ | x) y hy
    · obtain ⟨p, rfl⟩ := hy
      exact (congrArg (fun e => _root_.Orientation.map (Fin (finrank ℝ BoundingModel)) e
        fourBasis.orientation) (collarFrameEquiv_collar W τ p)).trans
          (map_collar_orientation W τ hτ p)
    · exact hgp x y hy.1

end ComparisonTheorems.FramingNumber
