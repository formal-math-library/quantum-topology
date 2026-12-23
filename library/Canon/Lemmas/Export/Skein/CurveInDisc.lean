/-
Smooth simple closed curves inside a coordinate disc of a surface bound smooth discs.
-/
import Canon.Lemmas.Skein.ClosedDomain.HomotopicClass
import Canon.Lemmas.SurfaceDiagram.SmoothDisc
import Canon.Lemmas.SurfaceDiagram.PuncturedPlane
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Curves inside a coordinate disc

A smooth simple closed curve of a surface whose points all lie in the preimage of the closed unit
disc under smooth plane coordinates bounds a smooth disc.  The surface need not be orientable:
the domain of the coordinates is, and in it the curve is contracted radially.

## Main results

* `Export.boundsSmoothDisk_of_image_val_opens`: a smooth disc of an open subset is one of the
  surface.
* `Export.boundsSmoothDisk_range_of_subset_disc`: the curve inside a coordinate disc.
-/

open scoped Manifold ContDiff Topology
open Set Surface Skein.SurfaceDiagram

noncomputable section

namespace Export

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A curve of an open subset of a surface which bounds a smooth disc there bounds a smooth disc
in the surface. -/
theorem boundsSmoothDisk_of_image_val_opens {V : TopologicalSpace.Opens F} {K : Set V}
    (h : BoundsSmoothDisk K) : BoundsSmoothDisk (Subtype.val '' K : Set F) := by
  obtain ⟨e, he, he', hball, rfl⟩ := h
  have hne : Nonempty V := ⟨e.symm 0⟩
  set φ := V.openPartialHomeomorphSubtypeCoe hne with hφ
  have hφsm : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ φ.symm φ.target := by
    intro x hx
    refine (ContMDiffWithinAt.subtypeVal_comp_iff V _ _ _).1 ?_
    refine (contMDiffWithinAt_id.congr (fun y hy => φ.right_inv hy) (φ.right_inv hx))
  refine ⟨φ.symm.trans e, ?_, ?_, ?_, ?_⟩
  · exact he.comp (hφsm.mono fun x hx => hx.1) fun x hx => hx.2
  · exact (contMDiff_subtype_val.comp_contMDiffOn he').mono fun v hv => hv.1
  · intro v hv
    exact ⟨hball hv, by simp [hφ]⟩
  · rw [image_image]
    rfl

/-- **A curve inside a coordinate disc bounds a smooth disc.** -/
theorem boundsSmoothDisk_range_of_subset_disc
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hball : Metric.closedBall 0 1 ⊆ e.target) {γ : ℝ → F}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hper : ∀ t, γ (t + 1) = γ t)
    (himm : ∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t))
    (hsimple : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hsub : range γ ⊆ e.symm '' Metric.closedBall 0 1) : BoundsSmoothDisk (range γ) := by
  classical
  let V : TopologicalSpace.Opens F := ⟨e.source, e.open_source⟩
  have hmem : ∀ t, γ t ∈ V := fun t => by
    obtain ⟨v, hv, hvt⟩ := hsub ⟨t, rfl⟩
    exact hvt ▸ e.map_target (hball hv)
  have hdisc : ∀ t, e (γ t) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun t => by
    obtain ⟨v, hv, hvt⟩ := hsub ⟨t, rfl⟩
    rwa [← hvt, e.right_inv (hball hv)]
  -- the domain of the coordinates is oriented by them
  let g : V → EuclideanSpace ℝ (Fin 2) := fun x => e x.1
  have hg : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ g := fun x =>
    ((he.1.contMDiffAt (e.open_source.mem_nhds x.2)).comp x contMDiff_subtype_val.contMDiffAt)
  have hg' : ∀ x : V, Function.Bijective (mfderiv (𝓡∂ 2) (𝓡 2) g x) := fun x => by
    have h1 : Function.Bijective (mfderiv (𝓡∂ 2) (𝓡 2) e x.1) :=
      (((he.isLocalDiffeomorphAt x.2).mfderivToContinuousLinearEquiv (by simp))).bijective
    have h2 := mfderiv_comp (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (I'' := 𝓡 2) (g := e)
      (f := (Subtype.val : V → F)) x
      ((he.isLocalDiffeomorphAt x.2).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    rw [show g = e ∘ (Subtype.val : V → F) from rfl, h2]
    rw [Manifold.mfderiv_opens_subtype_val]
    exact h1
  let w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  let o : Manifold.Orientation (𝓡∂ 2) V :=
    (Manifold.Orientation.ofModel (𝓡 2) w).comap g (hg.of_le (by simp)) hg'
  -- the curve in the domain
  let δ : ℝ → V := fun t => ⟨γ t, hmem t⟩
  have hδ : IsCurveSystem fun _ : Fin 1 => δ := by
    refine ⟨fun _ t => ?_, fun _ t => Subtype.ext (hper t), fun _ t h0 => ?_,
      fun i j t t' h => ⟨Subsingleton.elim i j, hsimple t t' (congrArg Subtype.val h)⟩,
      fun _ t => ?_⟩
    · exact ((ContMDiffWithinAt.subtypeVal_comp_iff V _ _ _).1
        ((hγ t).contMDiffWithinAt (s := univ))).contMDiffAt Filter.univ_mem
    · have hδt : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) δ t :=
        (((ContMDiffWithinAt.subtypeVal_comp_iff V _ _ _).1
          ((hγ t).contMDiffWithinAt (s := univ))).contMDiffAt Filter.univ_mem).mdifferentiableAt
            (by simp)
      have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) (I'' := 𝓡∂ 2)
        (g := (Subtype.val : V → F)) (f := δ) t
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)) hδt
      have h2 := himm t
      rw [show γ = (Subtype.val : V → F) ∘ δ from rfl, h1, h0] at h2
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (h2 (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ))
        (((mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : V → F) (δ t))).map_zero.trans
          ((mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : V → F) (δ t))).map_zero.symm))
    · refine (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val).2 ?_
      exact isInteriorPoint_of_isSmoothChart he (hmem t)
  -- the radial contraction
  let r : ℝ → ℝ := fun u => 1 - max 0 (min u 1)
  have hr : ∀ u t, r u • e (γ t) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro u t
    have h0 : 0 ≤ r u := by
      have : max 0 (min u 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      simp only [r]; linarith
    have h1 : r u ≤ 1 := by
      have : 0 ≤ max 0 (min u 1) := le_max_left _ _
      simp only [r]; linarith
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_one₀ h1 (norm_nonneg _) (mem_closedBall_zero_iff.1 (hdisc t))
  have hnull : ∃ x, LoopHomotopic δ fun _ => x := by
    refine ⟨⟨e.symm 0, e.map_target (hball (Metric.mem_closedBall_self zero_le_one))⟩,
      fun q => ⟨e.symm (r q.1 • e (γ q.2)), e.map_target (hball (hr _ _))⟩, ?_, fun t => ?_,
      fun t => ?_, fun u t => ?_⟩
    · refine Continuous.subtype_mk
        (e.continuousOn_symm.comp_continuous ?_ fun q => hball (hr _ _)) _
      have h1 : Continuous fun t => e (γ t) :=
        e.continuousOn.comp_continuous hγ.continuous hmem
      exact (by fun_prop : Continuous fun q : ℝ × ℝ => r q.1).smul (h1.comp continuous_snd)
    · refine Subtype.ext ?_
      show e.symm (r 0 • e (γ t)) = γ t
      rw [show r 0 = 1 by simp [r], one_smul, e.left_inv (hmem t)]
    · refine Subtype.ext ?_
      show e.symm (r 1 • e (γ t)) = e.symm 0
      rw [show r 1 = 0 by simp [r], zero_smul]
    · refine Subtype.ext ?_
      show e.symm (r u • e (γ (t + 1))) = e.symm (r u • e (γ t))
      rw [hper]
  have h := boundsSmoothDisk_of_image_val_opens ((hδ.boundsSmoothDisk_range_iff o 0).2 hnull)
  rwa [show (Subtype.val : V → F) '' range δ = range γ from (range_comp _ _).symm] at h

end Export
