/-
Oriented surfaces without boundary are covered by embedded planes.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Connected.Clopen
import Canon.Lemmas.FactorizationHomology.PlanePoints
import Canon.Lemmas.FactorizationHomology.PlaneShrink
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Planes in an oriented surface without boundary

At a point of an oriented surface without boundary, the inverse of the chart, preceded by an
embedding of the plane onto a small square and possibly by a reflection of the plane, is an
oriented embedding of the plane.

## Main results

* `FactorizationHomology.Surface.exists_hom_plane_mem_range`: every point lies in an embedded
  plane.
* `FactorizationHomology.Surface.planePoints_eq_top_of_boundaryless`: all points lie in embedded
  planes.
-/

universe u

open CategoryTheory Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FactorizationHomology.Surface

variable {M : Surface.{u} false}

/-- The reflection of the plane reverses its orientation. -/
theorem preservesAt_neg_reflection (x : Surface.plane.{u} false) :
    (Surface.plane.{u} false).orientation.PreservesAt (-(Surface.plane.{u} false).orientation)
      (ModelDisk.planeMap.{u} (PlaneMap.prod id Neg.neg)) x := by
  have hb := ModelDisk.bijective_of_det_ne_zero
    (fderiv ℝ (PlaneMap.prod id Neg.neg) (ModelDisk.toPlane x))
    (by rw [PlaneMap.det_fderiv_reflection]; norm_num)
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective (fderiv ℝ (PlaneMap.prod id Neg.neg) (ModelDisk.toPlane x) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hb
  refine ⟨A, fun v => ?_, ?_⟩
  · exact (congrArg (fun L => L v)
      (ModelDisk.mfderiv_planeMap PlaneMap.contDiff_reflection x)).symm
  · refine (_root_.Orientation.map_eq_neg_iff_det_neg
      ((Manifold.Orientation.euclidean 2).toFun 0) A ?_).2 ?_
    · exact (Fintype.card_fin _).trans rfl
    · change LinearMap.det (fderiv ℝ (PlaneMap.prod id Neg.neg) (ModelDisk.toPlane x) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) < 0
      rw [PlaneMap.det_fderiv_reflection]
      norm_num

/-- Around a point of a surface without boundary there is an embedding of the plane as a
manifold. -/
theorem exists_isEmbedding_plane_mem_range [BoundarylessManifold M.corners M] (x : M) :
    ∃ h : C(Surface.plane.{u} false, M), IsEmbedding (Surface.plane.{u} false) M h ∧
      x ∈ range h := by
  let φ := extChartAt M.corners x
  let z := φ x
  have hint : z ∈ interior (range M.corners) :=
    BoundarylessManifold.isInteriorPoint (I := M.corners)
  have htgt : φ.target ∈ 𝓝 z := by
    have h := extChartAt_target_mem_nhdsWithin (I := M.corners) x
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)] at h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 htgt
  have hr : 0 < ε / 4 := by positivity
  let a := IncreasingMap.arctanBox (z 0) hr
  let b := IncreasingMap.arctanBox (z 1) hr
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := PlaneMap.prod a b
  have hF : ContDiff ℝ ∞ F := PlaneMap.contDiff_prod a.contDiff b.contDiff
  have hdet : ∀ p, LinearMap.det
      (fderiv ℝ F p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun p => by
    rw [PlaneMap.det_fderiv_prod a.differentiable b.differentiable]
    exact (mul_pos (a.deriv_pos _) (b.deriv_pos _)).ne'
  have hmem : ∀ p, F p ∈ φ.target := fun p => by
    refine hball ?_
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      Real.sqrt_lt' hε]
    have h₀ := abs_lt.1 (IncreasingMap.abs_arctanBox_sub_lt (z 0) hr (p 0))
    have h₁ := abs_lt.1 (IncreasingMap.abs_arctanBox_sub_lt (z 1) hr (p 1))
    simp only [sq_abs, F, a, b, PlaneMap.prod_apply_zero, PlaneMap.prod_apply_one]
    nlinarith
  let g : ModelDisk.{u} (Orthant ∅) → EuclideanSpace ℝ (Fin 2) := fun p => F (ModelDisk.toPlane p)
  have hg : ContMDiff (orthantCorners ∅) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ g :=
    hF.contMDiff.comp (ModelDisk.contMDiff_toPlane ∞)
  let h : ModelDisk.{u} (Orthant ∅) → M := fun p => φ.symm (g p)
  have hh : ContMDiff (orthantCorners ∅) M.corners ∞ h :=
    (contMDiffOn_extChartAt_symm x).comp_contMDiff hg fun p => hmem _
  have hinj : Function.Injective h := fun p q hpq => by
    have := congrArg φ hpq
    simp only [h] at this
    rw [φ.right_inv (hmem _), φ.right_inv (hmem _)] at this
    have h' := PlaneMap.injective_prod a.injective b.injective this
    exact (ModelDisk.ofPlane_toPlane p).symm.trans
      ((congrArg _ h').trans (ModelDisk.ofPlane_toPlane q))
  have hbij : ∀ p, Function.Bijective (mfderiv (orthantCorners ∅) M.corners h p) := fun p => by
    have hφ : MDifferentiableAt M.corners 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ (h p) :=
      mdifferentiableAt_extChartAt (by
        have := φ.map_target (hmem (ModelDisk.toPlane p))
        rwa [extChartAt_source] at this)
    have hd : MDifferentiableAt (orthantCorners ∅) M.corners h p :=
      (hh p).mdifferentiableAt (by simp)
    have hcomp : φ ∘ h = g := funext fun q => φ.right_inv (hmem _)
    have hinjd : Function.Injective (mfderiv (orthantCorners ∅) M.corners h p) := by
      have key : Function.Injective (mfderiv (orthantCorners ∅)
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g p) := by
        have hgF : mfderiv (orthantCorners ∅) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g p =
            fderiv ℝ F (ModelDisk.toPlane p) := by
          rw [((hg p).mdifferentiableAt (by simp)).mfderiv]
          have hw : writtenInExtChartAt (orthantCorners ∅) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p g =
              F := funext fun y => by
            change F (ModelDisk.toPlane (ModelDisk.up.{u} ((orthantCorners ∅).symm y))) = F y
            rw [ModelDisk.orthantCorners_symm_apply]
            rfl
          rw [hw, (orthantCorners ∅).range_eq_univ, fderivWithin_univ]
          rfl
        intro v v' hv
        have hv' : fderiv ℝ F (ModelDisk.toPlane p) v = fderiv ℝ F (ModelDisk.toPlane p) v' :=
          (DFunLike.congr_fun hgF v).symm.trans (hv.trans (DFunLike.congr_fun hgF v'))
        exact (ModelDisk.bijective_of_det_ne_zero _ (hdet _)).injective hv'
      rw [← hcomp, mfderiv_comp p hφ hd] at key
      exact fun v v' hv => key
        (congrArg (mfderiv M.corners 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ (h p)) hv)
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (orthantCorners ∅) M.corners h p).toLinearMap
    exact ⟨hinjd, LinearMap.injective_iff_surjective (f := L) |>.1 hinjd⟩
  refine ⟨⟨h, hh.continuous⟩, ⟨hinj, fun p => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (by simp) ?_ (Filter.Eventually.of_forall fun q => hh q) (hbij p)⟩,
    ⟨ModelDisk.ofPlane 0, ?_⟩⟩
  · exact BoundarylessManifold.isInteriorPoint (I := orthantCorners ∅)
      (M := ModelDisk.{u} (Orthant ∅))
  · change φ.symm (F (ModelDisk.toPlane (ModelDisk.ofPlane 0))) = x
    have hz : F (ModelDisk.toPlane (ModelDisk.ofPlane.{u} 0)) = z := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [F, a, b, IncreasingMap.arctanBox]
    rw [hz]
    exact extChartAt_to_inv x

/-- Every point of an oriented surface without boundary lies in an embedded plane. -/
theorem exists_hom_plane_mem_range [BoundarylessManifold M.corners M] (x : M) :
    ∃ f : Surface.plane.{u} false ⟶ M, x ∈ range (Hom.toContinuousMap f) := by
  obtain ⟨h, he, hx⟩ := exists_isEmbedding_plane_mem_range x
  have := preconnectedSpace_plane.{u} false
  let o := (Surface.plane.{u} false).orientation
  let S := {p : Surface.plane.{u} false | o.PreservesAt M.orientation h p}
  have hsm : ∀ p, ContMDiffAt (Surface.plane.{u} false).corners M.corners 1 h p := fun p =>
    (he.2 p).contMDiffAt.of_le (by simp)
  have hcompl : Sᶜ = {p | o.PreservesAt (-M.orientation) h p} := Set.ext fun p =>
    ⟨fun hp => (Manifold.Orientation.preservesAt_or_neg o M.orientation
        ((he.2 p).mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_left hp,
      fun hp hp' => hp'.not_neg hp⟩
  have hopen : IsOpen S := isOpen_iff_eventually.2 fun p hp => hp.eventually (hsm p)
  have hopen' : IsOpen Sᶜ := by
    rw [hcompl]
    exact isOpen_iff_eventually.2 fun p hp => hp.eventually (hsm p)
  rcases isClopen_iff.1 ⟨isOpen_compl_iff.1 hopen', hopen⟩ with hS | hS
  · have hneg : ∀ p, o.PreservesAt (-M.orientation) h p := fun p => by
      have hp : p ∈ Sᶜ := by rw [hS]; exact notMem_empty p
      rwa [hcompl] at hp
    let R : Surface.plane.{u} false → Surface.plane.{u} false :=
      ModelDisk.planeMap.{u} (PlaneMap.prod id Neg.neg)
    have hR : IsLocalDiffeomorph (Surface.plane.{u} false).corners
        (Surface.plane.{u} false).corners ∞ R :=
      ModelDisk.isLocalDiffeomorph_planeMap PlaneMap.contDiff_reflection fun p => by
        rw [PlaneMap.det_fderiv_reflection]; norm_num
    let h' : C(Surface.plane.{u} false, M) :=
      h.comp ⟨R, ModelDisk.continuous_planeMap
        (PlaneMap.contDiff_reflection (n := ∞)).continuous⟩
    have he' : IsEmbedding (Surface.plane.{u} false) M h' :=
      ⟨he.1.comp (ModelDisk.planeMap_injective PlaneMap.injective_reflection),
        fun p => (hR p).comp M.corners M (he.2 (R p))⟩
    have hpres : o.Preserves M.orientation h' := fun p => by
      refine Manifold.Orientation.PreservesAt.comp (o' := -o) (f := R) (g := h) ?_
        (preservesAt_neg_reflection p)
        (he.mdifferentiableAt _) ((hR p).mdifferentiableAt (by simp))
      have := Manifold.Orientation.preservesAt_neg_neg_iff.2 (hneg (R p))
      rwa [Manifold.Orientation.neg_neg] at this
    refine ⟨(⟨h', he', hpres⟩ : OrientedEmbedding _ M), ?_⟩
    obtain ⟨p, hp⟩ := hx
    refine ⟨R p, ?_⟩
    change h (R (R p)) = x
    have hRR : R (R p) = p := by
      refine (congrArg ModelDisk.ofPlane (PiLp.ext fun i => ?_)).trans (ModelDisk.ofPlane_toPlane p)
      change PlaneMap.prod id Neg.neg (PlaneMap.prod id Neg.neg (ModelDisk.toPlane p)) i = _
      fin_cases i <;> simp
    rw [hRR, hp]
  · exact ⟨(⟨h, he, fun p => (hS ▸ mem_univ p : p ∈ S)⟩ : OrientedEmbedding _ M), hx⟩

/-- All points of an oriented surface without boundary lie in embedded planes. -/
theorem planePoints_eq_top_of_boundaryless [BoundarylessManifold M.corners M] :
    M.planePoints = ⊤ :=
  top_unique fun x _ => mem_planePoints_iff.2 <| by
    obtain ⟨f, p, hp⟩ := exists_hom_plane_mem_range x
    exact ⟨f, p, hp⟩

end FactorizationHomology.Surface

end
