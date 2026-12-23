import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold.Orientation.ModelChange

/-!
# Homeomorphisms and the change from the half-space model

A manifold without boundary charted over the half-space is, charted over `ℝ^m`, the same space
with the same chart maps. So its orientations have the same values in both models, and a
homeomorphism preserves orientation in one model exactly when it does in the other.
-/

open scoped Manifold Topology ContDiff
open Set Filter Module

noncomputable section

namespace Manifold.OverEuclidean

variable {m : ℕ} [NeZero m] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace m) M] [BoundarylessManifold (𝓡∂ m) M] [IsManifold (𝓡∂ m) 1 M]

omit [NeZero m] in
/-- An equation between the images of orientations holds for equal orientations too. -/
theorem reindex_map_eq_of_eq {A : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)}
    {e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))) ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))}
    {p p' q q' : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin m))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))))} (h₁ : p = p') (h₂ : q = q')
    (hA : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin m)) e
      (_root_.Orientation.map _ A p) = q) :
    _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin m)) e
      (_root_.Orientation.map _ A p') = q' := by
  subst h₁ h₂
  exact hA

/-- The differential of the identity from the Euclidean model back to the half-space model is the
identity. -/
theorem mfderiv_equiv_symm (x : OverEuclidean m M) (v : EuclideanSpace ℝ (Fin m)) :
    mfderiv (𝓡 m) (𝓡∂ m)
      (ModelChange.equiv _ M (chartAt_mem_source_halfSpaceInterior m M)).symm x v = v := by
  set f := (ModelChange.equiv _ M (chartAt_mem_source_halfSpaceInterior m M)).symm
  have hd : MDifferentiableAt (𝓡 m) (𝓡∂ m) f x :=
    (OverEuclidean.diffeomorph m M 1).symm.mdifferentiable one_ne_zero x
  have hev : ∀ᶠ y in 𝓝[range (𝓡 m)] (extChartAt (𝓡 m) x x),
      writtenInExtChartAt (𝓡 m) (𝓡∂ m) x f y = id y := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with y hy
    exact (extChartAt (𝓡 m) x).right_inv hy
  rw [hd.mfderiv, Filter.EventuallyEq.fderivWithin_eq hev ((extChartAt (𝓡 m) x).right_inv
      ((extChartAt (𝓡 m) x).map_source (mem_extChartAt_source x)))]
  have hu : UniqueDiffWithinAt ℝ (range (𝓡 m)) (extChartAt (𝓡 m) x x) :=
    (𝓡 m).uniqueDiffWithinAt_image
  exact congrArg (fun T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) => T v)
    (fderivWithin_id (𝕜 := ℝ) hu)

/-- The orientation of the manifold in the Euclidean model has the values of the original. -/
theorem orientation_toFun (o : Orientation (𝓡∂ m) M) (x : OverEuclidean m M) :
    (OverEuclidean.orientation m o).toFun x =
      o.toFun ((ModelChange.equiv _ M (chartAt_mem_source_halfSpaceInterior m M)).symm x) := by
  set f := (ModelChange.equiv _ M (chartAt_mem_source_halfSpaceInterior m M)).symm
  obtain ⟨A, hA, hor⟩ := ModelChange.preserves_equiv_symm (contMDiffOn_halfSpaceInterior m 1)
    (contMDiffOn_halfSpaceInterior_symm m 1) o x
  have hid : A = LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)) :=
    LinearEquiv.ext fun v => (hA v).trans (mfderiv_equiv_symm x v)
  subst hid
  refine Eq.trans ?_ hor
  refine Eq.trans ?_ (congrArg (fun z => _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin m))
    (finCongr rfl) z) (DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
    (M := EuclideanSpace ℝ (Fin m)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))))
    ((OverEuclidean.orientation m o).toFun x)).symm)
  exact (DFunLike.congr_fun (_root_.Orientation.reindex_refl ℝ (EuclideanSpace ℝ (Fin m))) _).symm

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace m) M']
  [BoundarylessManifold (𝓡∂ m) M'] [IsManifold (𝓡∂ m) 1 M']

/-- A homeomorphism preserves orientation in the half-space model exactly when it does in the
Euclidean model. -/
theorem homeomorphPreserves_iff {o : Orientation (𝓡∂ m) M} {o' : Orientation (𝓡∂ m) M'}
    {h : M ≃ₜ M'} {h' : OverEuclidean m M ≃ₜ OverEuclidean m M'} (hh : ∀ x, h' x = h x) :
    (OverEuclidean.orientation m o).HomeomorphPreserves (OverEuclidean.orientation m o') h' ↔
      o.HomeomorphPreserves o' h := by
  obtain rfl : h = h' := Homeomorph.ext fun x => (hh x).symm
  constructor
  · intro H x _
    obtain ⟨A, U, G, hA, hU, hUs, hUm, hG, hv⟩ := H x (BoundarylessManifold.isInteriorPoint)
    have hA' := reindex_map_eq_of_eq (orientation_toFun o x) (orientation_toFun o' (h x)) hA
    refine ⟨A, U ∩ ((extChartAt (𝓡∂ m) x).source ∩ h ⁻¹' (extChartAt (𝓡∂ m) (h x)).source), G,
      hA', inter_mem hU (inter_mem (extChartAt_source_mem_nhds x)
        (h.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (h x)))),
      fun y hy => hy.2.1, fun y hy => hy.2.2, hG.mono (prod_mono inter_subset_left subset_rfl),
      fun y hy => hv y hy.1⟩
  · intro H x _
    obtain ⟨A, U, G, hA, hU, hUs, hUm, hG, hv⟩ := H x (BoundarylessManifold.isInteriorPoint)
    refine ⟨A, U ∩ ((extChartAt (𝓡 m) (M := OverEuclidean m M) x).source ∩
        h ⁻¹' (extChartAt (𝓡 m) (M := OverEuclidean m M') (h x)).source), G, ?_,
      inter_mem hU (inter_mem (extChartAt_source_mem_nhds (I := 𝓡 m) (M := OverEuclidean m M) x)
        (h.continuous.continuousAt.preimage_mem_nhds
          (extChartAt_source_mem_nhds (I := 𝓡 m) (M := OverEuclidean m M') (h x)))),
      fun y hy => hy.2.1, fun y hy => hy.2.2, hG.mono (prod_mono inter_subset_left subset_rfl),
      fun y hy => hv y hy.1⟩
    exact reindex_map_eq_of_eq (orientation_toFun o x).symm (orientation_toFun o' (h x)).symm hA

end Manifold.OverEuclidean
