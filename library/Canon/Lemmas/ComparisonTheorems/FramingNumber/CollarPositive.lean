/-
The frame of a bounding four-manifold along its collar.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.PositiveFrames
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Collar

/-!
# The frame along the collar is positive
-/

open Bundle Module Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (W : BordismB.Bounding (𝓡 3) M o)
  (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)

/-- The model space of a bounding manifold has dimension four. -/
theorem finrank_boundingModel : finrank ℝ BoundingModel = 4 := by
  simp

/-- The standard basis of `ℝ⁴`, numbered like a basis of the model space of a bounding
manifold. -/
def fourBasis : Basis (Fin (finrank ℝ BoundingModel)) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex (finCongr finrank_boundingModel.symm)

/-- The isomorphism of `ℝ⁴` with the model space of a bounding manifold that matches the standard
bases. -/
def fourEquiv : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] BoundingModel :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv boundingBasis (Equiv.refl _)

/-- The outward normal and the frame, as an isomorphism of the model space. -/
def productEquiv (p : EuclideanHalfSpace 1 × M) : BoundingModel ≃ₗ[ℝ] BoundingModel :=
  (LinearEquiv.neg ℝ).prodCongr
    (show EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from τ p.2)

/-- The differential of the collar, as an isomorphism of the model space. -/
def collarDifferential (p : EuclideanHalfSpace 1 × M) : BoundingModel ≃ₗ[ℝ] BoundingModel :=
  ((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv

/-- The identification with the model space carries the standard basis to the standard basis. -/
theorem fourEquiv_fourBasis (k : Fin (finrank ℝ BoundingModel)) :
    fourEquiv (fourBasis k) = boundingBasis (finCongr finrank_boundingModel k) := by
  rw [fourBasis, Basis.reindex_apply, fourEquiv, Basis.equiv_apply]
  rfl

/-- The identification with the model space carries the standard orientation to the product of the
standard orientations. -/
theorem map_fourEquiv_orientation :
    _root_.Orientation.map (Fin (finrank ℝ BoundingModel)) fourEquiv fourBasis.orientation =
      _root_.Orientation.prod
        ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation := by
  rw [_root_.Orientation.prod_basis_orientation, ← Basis.orientation_map]
  congr 1
  refine Basis.eq_of_apply_eq fun k => ?_
  rw [Basis.map_apply, fourEquiv_fourBasis, boundingBasis, Basis.reindex_apply]
  obtain ⟨s, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 3))).surjective k
  rw [Basis.reindex_apply, Equiv.symm_apply_apply]
  rcases s with i | j
  · have h : (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm (finCongr finrank_boundingModel
        (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 3)) (Sum.inl i))) =
        Sum.inl (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) i) := by
      rw [Equiv.symm_apply_eq]
      exact Fin.ext rfl
    rw [h, Basis.prod_apply, Basis.prod_apply]
    simp
  · have h : (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm (finCongr finrank_boundingModel
        (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 3)) (Sum.inr j))) =
        Sum.inr (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) j) := by
      rw [Equiv.symm_apply_eq]
      refine Fin.ext ?_
      change finrank ℝ (EuclideanSpace ℝ (Fin 1)) + (j : ℕ) = 1 + (j : ℕ)
      rw [finrank_euclideanSpace_fin]
    rw [h, Basis.prod_apply, Basis.prod_apply]
    simp

/-- The outward normal and a positive frame carry the product orientation of the model space to the
opposite of the orientation of the half-line times the manifold. -/
theorem map_productEquiv_orientation (hτ : IsFraming o τ) (p : EuclideanHalfSpace 1 × M) :
    _root_.Orientation.map (Fin (finrank ℝ BoundingModel)) (productEquiv τ p)
        (_root_.Orientation.prod
          ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation
          ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation) =
      -(BordismB.halfLine.prod o).toFun p := by
  have h1 : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))),
      _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) (LinearEquiv.neg ℝ) x =
        -x := fun x => by
    rw [_root_.Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _)]
    have h : ((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) = (-1 : ℝ) • LinearMap.id := by
      ext
      simp
    rw [h, LinearMap.det_smul, LinearMap.det_id]
    simp
  have h3 := hτ.2 p.2
  refine (_root_.Orientation.map_prodCongr_prod _ _ _ _).trans ?_
  rw [h1, _root_.Orientation.prod_neg_left]
  refine congrArg Neg.neg (congrArg (_root_.Orientation.prod
    (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) from BordismB.halfLine.toFun p.1)) ?_)
  exact (congrArg _ (Basis.orientation_reindex _ _)).trans h3

/-- **The frame along the collar is positive.**  The outward normal and a positive frame, carried by
the collar, form positive bases of the tangent spaces of the bounding manifold. -/
theorem map_collar_orientation (hτ : IsFraming o τ) (p : EuclideanHalfSpace 1 × M) :
    _root_.Orientation.map (Fin (finrank ℝ BoundingModel))
        ((fourEquiv.trans (productEquiv τ p)).trans (collarDifferential W p))
        fourBasis.orientation = W.orientation.toFun (W.collar p) := by
  rw [_root_.Manifold.Orientation.map_trans_apply, _root_.Manifold.Orientation.map_trans_apply,
    map_fourEquiv_orientation, map_productEquiv_orientation τ hτ]
  obtain ⟨A, hA, h⟩ := ((_root_.Manifold.Orientation.preserves_iff _ _ _).1 W.reverses_collar) p
  have hAD : (show BoundingModel ≃ₗ[ℝ] BoundingModel from A) = collarDifferential W p :=
    LinearEquiv.ext fun v => (hA v).trans (DFunLike.congr_fun
      ((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv_coe (by simp)) v).symm
  rw [← hAD]
  refine (_root_.Orientation.map_neg _ _).trans ((congrArg Neg.neg h).trans ?_)
  exact _root_.Orientation.neg_neg_eq _

end ComparisonTheorems.FramingNumber
