/-
The vector bundle over a four-manifold with collapsed framed boundary.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollarFrameCover
import Canon.Topology.VectorBundle.Oriented

/-!
# The tangent bundle descends when the framed boundary is collapsed

Let `W` be a compact oriented four-manifold with boundary `M`, and `τ` a smooth positive framing of
`M`.  The outward normal and `τ` give a positive frame of the tangent bundle of `W` over the collar.
With it and positive frames near the interior points the tangent bundle descends to an oriented
vector bundle of rank four over `W/M`.

## Main results

* `ComparisonTheorems.FramingNumber.exists_collapsedBundle`: the bundle exists.
-/

open Bundle Module Set Manifold KTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (W : BordismB.Bounding (𝓡 3) M o)
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The boundary of a bounding manifold is closed. -/
theorem isClosed_boundary : IsClosed (boundingCorners.boundary W.carrier) :=
  ModelWithCorners.isClosed_boundary (n := ∞) (by simp)

/-- The points of the collar of coordinate zero lie in the boundary. -/
theorem collar_zero_mem_boundary (p : M) :
    W.collar (halfLineMk 0, p) ∈ boundingCorners.boundary W.carrier := by
  rw [W.boundary_eq]
  exact ⟨_, by simp [halfLineMk], rfl⟩

/-- Reindexing an orientation and carrying it along a linear isomorphism commute. -/
theorem reindex_map_orientation {V₁ V₂ ι ι' : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (f : V₁ ≃ₗ[ℝ] V₂) (e : ι ≃ ι')
    (x : _root_.Orientation ℝ V₁ ι) :
    _root_.Orientation.reindex ℝ V₂ e (_root_.Orientation.map ι f x) =
      _root_.Orientation.map ι' f (_root_.Orientation.reindex ℝ V₁ e x) := by
  induction x using Module.Ray.ind with
  | h v hv => rfl

/-- **The tangent bundle descends.**  When the boundary `M` of `W` is collapsed, the tangent bundle
of `W` descends by the outward normal and a smooth positive framing of `M` to an oriented vector
bundle of rank four. -/
theorem exists_collapsedBundle (hτ : IsFraming o τ)
    (hτ' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) :
    ∃ (X : VectorBundleOfRank ℝ (Collapse W.carrier (boundingCorners.boundary W.carrier)) 4)
      (θ : VectorBundleOrientation (EuclideanSpace ℝ (Fin 4)) X.E)
      (φ : ∀ x : W.carrier, TangentSpace boundingCorners x ≃ₗ[ℝ] X.E (collapseIncl _ x)),
      (Continuous fun v : TangentBundle boundingCorners W.carrier =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (collapseIncl _ v.proj) (φ v.proj v.2)) ∧
      (∀ (p q : M) (i : Fin 4),
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) _ (φ _ (mfderiv boundingCorners boundingCorners
          W.collar (halfLineMk 0, p) (collarFrame τ (halfLineMk 0, p) i))) =
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) _ (φ _ (mfderiv boundingCorners boundingCorners
          W.collar (halfLineMk 0, q) (collarFrame τ (halfLineMk 0, q) i)))) ∧
      ∀ x : W.carrier, _root_.Orientation.reindex ℝ _ (finCongr (by simp))
        (_root_.Orientation.map (Fin (finrank ℝ BoundingModel)) (φ x) (W.orientation.toFun x)) =
          θ.orientation (collapseIncl _ x) := by
  obtain ⟨c, hU, hg, hpos⟩ := exists_frameCover W τ hτ hτ'
  have hA := isClosed_boundary W
  have hfin : finrank ℝ BoundingModel = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  have hsymm : ∀ i, ∀ x ∈ c.U i, _root_.Orientation.map (Fin (finrank ℝ BoundingModel))
      (c.g i x).symm (W.orientation.toFun x) = fourBasis.orientation := fun i x hx => by
    rw [← hpos i x hx, ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]
  -- the changes of frames preserve the orientation
  have hchange : ∀ {i : Option W.carrier} (b : Collapse W.carrier _), b ∈ c.baseSet i →
      ∀ f : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4),
      (∀ v, f v = (c.core hA).coordChange (collapseIndex b) i b v) →
      _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) f
        (fourBasis.reindex (finCongr hfin)).orientation =
          (fourBasis.reindex (finCongr hfin)).orientation := by
    intro i
    have hid : ∀ f : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4), (∀ v, f v = v) →
        _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) f
          (fourBasis.reindex (finCongr hfin)).orientation =
            (fourBasis.reindex (finCongr hfin)).orientation := fun f hf => by
      rw [show f = LinearEquiv.refl ℝ _ from LinearEquiv.ext hf, _root_.Orientation.map_refl]
      rfl
    refine collapse_cases (fun x hx f hf => ?_) fun _ f hf => hid f hf
    by_cases hxA : x ∈ boundingCorners.boundary W.carrier
    · refine hid f fun v => (hf v).trans ?_
      change (collapseIndex (collapseIncl _ x)).elim (ContinuousLinearMap.id ℝ _) _ v = v
      rw [collapseIndex_of_mem hxA]
      rfl
    · have hf' : f = (c.g (some x) x).trans (c.g i x).symm := LinearEquiv.ext fun v => by
        refine (hf v).trans ?_
        change (collapseIndex (collapseIncl _ x)).elim (ContinuousLinearMap.id ℝ _)
          (c.change (collapseIndex (collapseIncl _ x)) i) v = _
        rw [collapseIndex_of_notMem hxA]
        rfl
      rw [hf', Basis.orientation_reindex, ← reindex_map_orientation,
        _root_.Manifold.Orientation.map_trans_apply, hpos _ _ (c.mem_some x hxA),
        hsymm _ _ (c.collapseIncl_mem_baseSet.1 hx)]
  refine ⟨{ E := (c.core hA).Fiber },
    ⟨fun _ => (fourBasis.reindex (finCongr hfin)).orientation, fun b₀ =>
      ⟨(c.core hA).localTriv (collapseIndex b₀), inferInstance, (c.core hA).mem_baseSet_at b₀,
        fourBasis.reindex (finCongr hfin), fun b hb => ?_⟩⟩,
    c.fiberEquiv hA, c.continuous_fiberEquiv hA, fun p q i => ?_, fun x => ?_⟩
  · exact hchange b hb _ fun v => rfl
  · have h1 : ∀ p : M, c.fiberEquiv hA (W.collar (halfLineMk 0, p)) (mfderiv boundingCorners
        boundingCorners W.collar (halfLineMk 0, p) (collarFrame τ (halfLineMk 0, p) i)) =
          (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 4)) := fun p => by
      have hr : W.collar (halfLineMk 0, p) ∈ range W.collar := mem_range_self _
      change (c.g (collapseIndex (collapseIncl _ (W.collar (halfLineMk 0, p)))) _).symm _ = _
      rw [collapseIndex_of_mem (collar_zero_mem_boundary W p), hg, LinearEquiv.symm_apply_eq,
        collarFrameEquiv_apply W τ hr,
        Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), collarVectorField_collar]
      simp
    have h2 : ∀ (b b' : Collapse W.carrier _) (v : EuclideanSpace ℝ (Fin 4)), b = b' →
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (E := (c.core hA).Fiber) b v =
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (E := (c.core hA).Fiber) b' v := by
      rintro b _ v rfl
      rfl
    exact (congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) _) (h1 p)).trans
      ((h2 _ _ _ ((collapseIncl_of_mem (collar_zero_mem_boundary W p)).trans
        (collapseIncl_of_mem (collar_zero_mem_boundary W q)).symm)).trans
        (congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) _) (h1 q)).symm)
  · have h1 : x ∈ c.U (collapseIndex (collapseIncl _ x)) :=
      c.collapseIncl_mem_baseSet.1 ((c.core hA).mem_baseSet_at (collapseIncl _ x))
    exact (congrArg _ (hsymm _ x h1)).trans
      (Basis.orientation_reindex fourBasis (finCongr hfin)).symm

end ComparisonTheorems.FramingNumber
