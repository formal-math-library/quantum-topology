/-
The standard orientation of spheres in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Manifold.Orientation.Sphere
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# The orientation of spheres in the two parts of the library

Both parts of the library orient the unit sphere with the outward normal first: `Manifold.sphereOrientation`
by a volume form, `Canon.ManifoldOrientation.sphere` by the map that puts the normal in front of
a tangent frame.

## Main result

* `Manifold.toOther_sphereOrientation`: the two orientations of the sphere agree.
-/

open Module Metric
open scoped Manifold Topology ContDiff

noncomputable section

namespace Manifold

/-- With the orientation of the sphere on the tangent space, the normal followed by a tangent
frame carries the product orientation to that of the ambient space. -/
theorem preservesOrientation_sphereNormalMap_sphereOrientation (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Canon.PreservesOrientation (Canon.sphereNormalMap x).toLinearMap
      (Canon.prodOrientation Canon.realOrientation
        (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) from (sphereOrientation n).toFun x))
      (Canon.euclideanOrientation (n + 1)) := by
  set w : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm) with hw
  set v : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm) with hv
  set e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm) with he
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) =
      finrank ℝ (ℝ × EuclideanSpace ℝ (Fin n)) := by
    simp [add_comm]
  suffices key : ∀ (f : EuclideanSpace ℝ (Fin n)
      [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))]→ₗ[ℝ] ℝ) (hf : f ≠ 0),
      e.det (Canon.frameMap (Canon.sphereNormalMap x).toLinearMap hdim
        (Canon.prodFrame (⇑v) (⇑w))) = f (⇑w) →
      Canon.PreservesOrientation (Canon.sphereNormalMap x).toLinearMap
        (Canon.prodOrientation (rayOfNeZero ℝ v.det v.det_ne_zero) (rayOfNeZero ℝ f hf))
        (rayOfNeZero ℝ e.det e.det_ne_zero) by
    refine key (sphereForm n x) (sphereForm_ne_zero n x) ?_
    rw [he, Basis.det_reindex]
    change (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det _ =
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Matrix.vecCons (x : EuclideanSpace ℝ (Fin (n + 1))) fun j =>
          mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x (w (finCongr finrank_euclideanSpace_fin.symm j)))
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 : Fin.cast hdim (finCongr finrank_euclideanSpace_fin.symm 0) =
          Canon.prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin n))
            (Sum.inl (finCongr (finrank_self ℝ).symm 0)) := by
        apply Fin.ext; simp [Canon.prodFrameEquiv]
      change Canon.sphereNormalMap x (Canon.prodFrame (⇑v) (⇑w) (Fin.cast hdim
        (finCongr finrank_euclideanSpace_fin.symm 0))) = _
      rw [h0, Canon.prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
      simp [Canon.sphereNormalMap, hv]
    · have h1 : Fin.cast hdim (finCongr finrank_euclideanSpace_fin.symm j.succ) =
          Canon.prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin n))
            (Sum.inr (finCongr finrank_euclideanSpace_fin.symm j)) := by
        apply Fin.ext; simp [Canon.prodFrameEquiv, add_comm]
      change Canon.sphereNormalMap x (Canon.prodFrame (⇑v) (⇑w) (Fin.cast hdim
        (finCongr finrank_euclideanSpace_fin.symm j.succ))) = _
      rw [h1, Canon.prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
      simp [Canon.sphereNormalMap]
      rfl
  intro f hf key
  rw [Canon.prodOrientation_rayOfNeZero,
    Canon.preservesOrientation_rayOfNeZero_iff _ _ hdim
      ((v.prod w).reindex (Canon.prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin n))))]
  have hB : ⇑((v.prod w).reindex (Canon.prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin n)))) =
      Canon.prodFrame (⇑v) (⇑w) := by
    funext i
    rw [Basis.reindex_apply, Canon.prodFrame, Function.comp_apply]
    cases (Canon.prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin n))).symm i <;> ext <;> simp
  rw [hB, Canon.prodForm_apply, Basis.det_self, one_mul, key]
  exact mul_self_pos.2 ((AlternatingMap.map_basis_ne_zero_iff w f).2 hf)

/-- The two standard orientations of the sphere agree. -/
theorem toOther_sphereOrientation (n : ℕ) :
    (sphereOrientation n).toOther = Canon.ManifoldOrientation.sphere n := by
  ext1
  funext x
  have h := preservesOrientation_sphereNormalMap_sphereOrientation n x
  have h' := Canon.preservesOrientation_sphereNormalMap (n := n) x
  by_contra hne
  have hneg := (_root_.Orientation.ne_iff_eq_neg _ _ (by simp)).1 hne
  refine h'.not_neg ?_
  refine Canon.preservesOrientation_neg_iff.1 ?_
  rw [← Canon.prodOrientation_neg_right]
  have hneg' : -Canon.sphereTangentOrientation x =
      (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) from (sphereOrientation n).toFun x) :=
    hneg.symm
  convert h using 1
  · rw [hneg']
  · exact neg_neg (Canon.euclideanOrientation (n + 1))

end Manifold
