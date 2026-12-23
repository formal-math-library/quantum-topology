/-
Lemmas only: homotopies of loops of frames of open parts of three-space.
-/
import Canon.Lemmas.BareCurves.Linear.ThreefoldFrames
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.FurtherProofs.SkeinCount.ImmersedThreefold

/-!
# Homotopies of frames

Two families of positive frames of an open part of three-space are homotopic if they are joined by
families of points and of independent vectors.

## Main results

* `LinearMap.det_segment_ne_zero`: linear maps that are joined by a segment of isomorphisms.
* `Manifold.OrientedFrameBundle.homotopic_of_linearIndependent`: the homotopy.
-/

open Function Module Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

/-- Two positive linear maps of a three-dimensional space that agree on two independent vectors, up
to positive factors, are joined by a segment of isomorphisms. -/
theorem LinearMap.det_segment_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin 3) ℝ V) {A B : V →ₗ[ℝ] V} (hA : 0 < LinearMap.det A) (hB : 0 < LinearMap.det B)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hi : B (e i) = α • A (e i)) (hj : B (e j) = γ • A (e j)) {t : ℝ} (ht : t ∈ unitInterval) :
    LinearMap.det ((1 - t) • A + t • B) ≠ 0 := by
  have := e.finiteDimensional_of_finite
  let eA := e.map (A.equivOfDetNeZero hA.ne')
  let eB := e.map (B.equivOfDetNeZero hB.ne')
  have h (C : V →ₗ[ℝ] V) (hC : 0 < LinearMap.det C) :
      (e.map (C.equivOfDetNeZero hC.ne')).orientation = e.orientation :=
    (Basis.orientation_map e _).trans ((Orientation.map_eq_iff_det_pos e.orientation _
      (by simp [finrank_eq_card_basis e])).2 hC)
  have h2 := eA.det_segment_pos eB ((h A hA).trans (h B hB).symm) hij hik hjk (by omega) hα hγ
    (δ := 0) hi (by rwa [zero_smul, add_zero]) ht.1 ht.2
  have h3 := eA.det_comp ((1 - t) • A + t • B) e
  intro h4
  rw [h4, zero_mul] at h3
  exact h2.ne' h3

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

namespace Manifold.OrientedFrameBundle

variable {U : Opens (EuclideanSpace ℝ (Fin 3))} {Y : Type*} [TopologicalSpace Y]

/-- The vectors of a frame of an open part of three-space. -/
theorem spaceVec_subtypeVal (p : OrientedFrameBundle ((Orientation.euclidean 3).restrictOpens U))
    (k : Fin 3) : spaceVec Subtype.val p k =
      (vec p (finCongr finrank_euclideanSpace_fin.symm k) : EuclideanSpace ℝ (Fin 3)) :=
  DFunLike.congr_fun (mfderiv_opens_subtype_val U p.1.1) _

/-- The vectors of a frame are independent. -/
theorem linearIndependent_spaceVec
    (p : OrientedFrameBundle ((Orientation.euclidean 3).restrictOpens U)) :
    LinearIndependent ℝ fun k => spaceVec Subtype.val p k := by
  obtain ⟨b, -, hb⟩ := p.2
  have h (k : Fin 3) : spaceVec Subtype.val p k = b (finCongr finrank_euclideanSpace_fin.symm k) :=
    (spaceVec_subtypeVal p k).trans (by
      change (p.1.2 _).2 = b _
      rw [hb])
  simp only [h]
  exact b.linearIndependent.comp _ (finCongr finrank_euclideanSpace_fin.symm).injective

/-- **Homotopies of frames.** Two families of frames of an open part of three-space are homotopic if
they are joined by families of points and of independent vectors. -/
theorem homotopic_of_linearIndependent
    {c c' : C(Y, OrientedFrameBundle ((Orientation.euclidean 3).restrictOpens U))}
    {p : unitInterval × Y → R3} (hp : Continuous p) (hpU : ∀ x, p x ∈ U)
    {v : Fin 3 → unitInterval × Y → R3} (hv : ∀ k, Continuous (v k))
    (hi : ∀ x, LinearIndependent ℝ fun k => v k x)
    (h0 : ∀ y, p (0, y) = (c y).1.1 ∧ ∀ k, v k (0, y) = spaceVec Subtype.val (c y) k)
    (h1 : ∀ y, p (1, y) = (c' y).1.1 ∧ ∀ k, v k (1, y) = spaceVec Subtype.val (c' y) k) :
    c.Homotopic c' := by
  let b (x) : Basis (Fin 3) ℝ R3 := basisOfLinearIndependentOfCardEqFinrank (hi x) (by simp)
  have hb (x k) : b x k = v k x := by simp [b]
  have hd (x) : (Matrix.of fun l k => v k x l).det ≠ 0 := by
    have h := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det (b x)).ne_zero
    rw [Basis.det_apply] at h
    convert h using 2
    ext l k
    simp [Basis.toMatrix_apply, hb]
  have hpos (x : unitInterval × Y) : 0 < (Matrix.of fun l k => v k x l).det := by
    have hc : Continuous fun t : unitInterval => (Matrix.of fun l k => v k (t, x.2) l).det :=
      Continuous.matrix_det (continuous_matrix fun l k =>
        (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp ((hv k).comp (by fun_prop)))
    by_contra hx
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨x.1, not_lt.1 hx⟩ ⟨0, by
      simp only [(h0 x.2).2]
      exact (det_spaceVec_pos ((Orientation.euclidean 3).restrictOpens_preserves U) (c x.2)).le⟩
    exact hd _ ht
  have hF (x) : IsOrientedFrame ((Orientation.euclidean 3).restrictOpens U)
      (⟨p x, hpU x⟩, fun k => ⟨⟨p x, hpU x⟩, v (finCongr finrank_euclideanSpace_fin k) x⟩) := by
    let b' : Basis (Fin (finrank ℝ R3)) ℝ R3 :=
      (b x).reindex (finCongr finrank_euclideanSpace_fin.symm)
    have hb' (k) : b' k = v (finCongr finrank_euclideanSpace_fin k) x := by
      simp [b', Basis.reindex_apply, hb]
    refine ⟨b', (orientation_eq_euclidean_iff b' (p x)).2 ?_, fun k =>
      congrArg (Bundle.TotalSpace.mk _) (hb' k).symm⟩
    simpa [hb'] using hpos x
  have hc : Continuous fun x => (⟨_, hF x⟩ :
      OrientedFrameBundle ((Orientation.euclidean 3).restrictOpens U)) := by
    refine Continuous.subtype_mk ((hp.subtype_mk hpU).prodMk (continuous_pi fun k => ?_)) _
    refine (BareCurves.isInducing_tangentMap (I := 𝓡 3) (I' := 𝓡 3) (M := U)
      IsInducing.subtypeVal contMDiff_subtype_val fun x => ?_).continuous_iff.2 ?_
    · rw [mfderiv_opens_subtype_val]
      exact injective_id
    · refine ((tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
        (hp.prodMk (hv (finCongr finrank_euclideanSpace_fin k)))).congr fun x => ?_
      refine congrArg (Bundle.TotalSpace.mk _) ?_
      exact (DFunLike.congr_fun (mfderiv_opens_subtype_val U ⟨p x, hpU x⟩) _).symm
  refine ⟨⟨⟨_, hc⟩, fun y => ?_, fun y => ?_⟩⟩
  · exact eq_of_forall_vec_eq _ _ (Subtype.ext (h0 y).1) fun k =>
      ((h0 y).2 _).trans (spaceVec_subtypeVal _ _)
  · exact eq_of_forall_vec_eq _ _ (Subtype.ext (h1 y).1) fun k =>
      ((h1 y).2 _).trans (spaceVec_subtypeVal _ _)

end Manifold.OrientedFrameBundle
