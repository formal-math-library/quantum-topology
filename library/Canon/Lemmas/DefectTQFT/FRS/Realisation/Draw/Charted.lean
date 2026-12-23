/-
Curves and squares of a surface drawn through a map of the plane.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.DefectTQFT.FRS.Net.Disc
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Drawings through maps of the plane

A network is drawn inside one disc by plane curves and plane squares, carried to the surface by an
immersion of a convex part of the plane.  Their derivatives are those of the plane composed with
the differential of the map, and a pair of image vectors is positive exactly when the area of the
pair has one sign, the same at all points.

## Main definitions

* `DefectTQFT.FRS.IsDrawingMap Φ U`: injective immersions of a convex part of the plane.
* `DefectTQFT.FRS.drawDeriv Φ U z`: their differential.

## Main results

* `DefectTQFT.FRS.IsDrawingMap.exists_sign`: the sign of a drawing map.
* `DefectTQFT.FRS.IsDrawingMap.curveVelocity_eq`, `DefectTQFT.FRS.IsDrawingMap.squareDeriv_eq`.
-/

open Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- An injective immersion of a convex part with interior points of the plane. -/
structure IsDrawingMap (Φ : Plane → X) (U : Set Plane) : Prop where
  convex : Convex ℝ U
  nonempty_interior : (interior U).Nonempty
  smooth : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Φ U
  injOn : InjOn Φ U
  injective_deriv : ∀ z ∈ U, Function.Injective (mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) Φ U z)

/-- The differential of a map of the plane, read in the preferred chart at the image. -/
def drawDeriv (Φ : Plane → X) (U : Set Plane) (z : Plane) : Plane →L[ℝ] Plane :=
  mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) Φ U z

namespace IsDrawingMap

variable {Φ : Plane → X} {U : Set Plane} (h : IsDrawingMap Φ U)
include h

theorem uniqueDiffOn : UniqueDiffOn ℝ U :=
  uniqueDiffOn_convex h.convex h.nonempty_interior

theorem injective_drawDeriv {z : Plane} (hz : z ∈ U) : Function.Injective (drawDeriv Φ U z) :=
  h.injective_deriv z hz

theorem hasMFDerivWithinAt {z : Plane} (hz : z ∈ U) :
    HasMFDerivWithinAt 𝓘(ℝ, Plane) (𝓡∂ 2) Φ U z (drawDeriv Φ U z) :=
  ((h.smooth z hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt

/-- A square drawn through the map has the derivative of the plane square, carried over. -/
theorem squareDeriv_eq {g : ℝ × ℝ → Plane} (hg : ContDiff ℝ ∞ g)
    (hgU : MapsTo g RibbonGraphB.unitSquare U) {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare)
    (v : ℝ × ℝ) : squareDeriv (Φ ∘ g) q v = drawDeriv Φ U (g q) (fderiv ℝ g q v) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) RibbonGraphB.unitSquare q :=
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq).uniqueMDiffWithinAt
  have hd := ((hg.differentiable (by simp) q).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    (s := RibbonGraphB.unitSquare))
  have := (h.hasMFDerivWithinAt (hgU hq)).comp q hd hgU
  unfold squareDeriv
  rw [this.mfderivWithin hu]
  rfl

/-- A curve of the slice drawn through the map has the velocity of the plane curve, carried
over. -/
theorem curveVelocity_eq {γ : ℝ → Plane} (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1))
    (hγU : MapsTo γ (Icc 0 1) U) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity (fun s => (Φ (γ s), (0 : ℝ))) s =
      (drawDeriv Φ U (γ s) (derivWithin γ (Icc 0 1) s), 0) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
    (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt
  have hd := ((hγ.differentiableOn (by simp) s hs).hasFDerivWithinAt).hasMFDerivWithinAt
  have h1 := (h.hasMFDerivWithinAt (hγU hs)).comp s hd hγU
  unfold curveVelocity
  erw [(h1.prodMk (hasMFDerivWithinAt_const (0 : ℝ) _ s)).mfderivWithin hu]
  refine Prod.ext ?_ rfl
  show drawDeriv Φ U (γ s) (fderivWithin ℝ γ (Icc 0 1) s 1) = _
  rw [fderivWithin_derivWithin]

variable [IsManifold (𝓡∂ 2) ∞ X]

/-- **The sign of a drawing map.** Which pairs of plane vectors go to positive pairs is told by
one sign of their area, the same at all points. -/
theorem exists_sign (o : Manifold.Orientation (𝓡∂ 2) X) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ U, ∀ u v : Plane,
      IsPositivePair o (Φ z) (drawDeriv Φ U z u) (drawDeriv Φ U z v) ↔ 0 < σ * area u v := by
  classical
  -- a linear map multiplies areas by a constant
  have key : ∀ (L : Plane →L[ℝ] Plane) (u v : Plane),
      area (L u) (L v) = area (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) *
        area u v := by
    intro L u v
    have hd : ∀ w : Plane, w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 :=
      fun w => by ext i; fin_cases i <;> simp
    conv_lhs => rw [hd u, hd v]
    simp only [area, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  set e₀ : Plane := EuclideanSpace.single 0 1 with he₀
  set e₁ : Plane := EuclideanSpace.single 1 1 with he₁
  have hne : ∀ z ∈ U, area (drawDeriv Φ U z e₀) (drawDeriv Φ U z e₁) ≠ 0 := by
    intro z hz hzero
    have hinj := h.injective_drawDeriv hz
    have hsurj : Function.Surjective (drawDeriv Φ U z) :=
      (LinearMap.injective_iff_surjective (f := (drawDeriv Φ U z).toLinearMap)).1 hinj
    obtain ⟨u, hu⟩ := hsurj e₀
    obtain ⟨v, hv⟩ := hsurj e₁
    have := key (drawDeriv Φ U z) u v
    rw [hu, hv, hzero, zero_mul] at this
    simp [area, he₀, he₁] at this
  set p : Plane → Prop :=
    fun z => IsPositivePair o (Φ z) (drawDeriv Φ U z e₀) (drawDeriv Φ U z e₁) with hp
  have hloc : ∀ z₀ ∈ U, ∀ᶠ z in 𝓝[U] z₀, p z ↔ p z₀ := by
    intro z₀ hz₀
    set x₀ := Φ z₀ with hx₀
    set F : Plane → Plane := extChartAt (𝓡∂ 2) x₀ ∘ Φ with hF
    have hcont := h.smooth.continuousOn z₀ hz₀
    obtain ⟨V, hVo, hzV, hV⟩ := mem_nhdsWithin.1 (hcont.preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source (I := 𝓡∂ 2) x₀)))
    have hVU : UniqueDiffOn ℝ (U ∩ V) := h.uniqueDiffOn.inter hVo
    have hFs : ContDiffOn ℝ ∞ F (U ∩ V) := by
      refine contMDiffOn_iff_contDiffOn.1 ?_
      exact (contMDiffOn_extChartAt (I := 𝓡∂ 2) (n := ∞) (x := x₀)).comp (h.smooth.mono
        inter_subset_left) fun z hz => by
          have := hV ⟨hz.2, hz.1⟩
          rwa [mem_preimage, extChartAt_source] at this
    have hD : ∀ z ∈ U ∩ V, fderivWithin ℝ F (U ∩ V) z =
        (tangentCoordChange (𝓡∂ 2) (Φ z) x₀ (Φ z) : Plane →L[ℝ] Plane).comp
          (drawDeriv Φ U z) := by
      intro z hz
      have hsrc : Φ z ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
        have := hV ⟨hz.2, hz.1⟩
        rwa [mem_preimage, extChartAt_source] at this
      have h1 := (hasMFDerivAt_extChartAt (I := 𝓡∂ 2) hsrc).comp_hasMFDerivWithinAt z
        ((h.hasMFDerivWithinAt hz.1).mono (inter_subset_left : U ∩ V ⊆ U))
      rw [mfderiv_chartAt_eq_tangentCoordChange hsrc] at h1
      refine HasFDerivWithinAt.fderivWithin ?_ (hVU z hz)
      have h2 := h1.2
      simp only [F, writtenInExtChartAt, Function.comp_def, mfld_simps] at h2 ⊢
      exact h2
    set P : Plane → ℝ := fun z =>
      area (fderivWithin ℝ F (U ∩ V) z e₀) (fderivWithin ℝ F (U ∩ V) z e₁) with hP
    have hPc : ContinuousOn P (U ∩ V) := by
      have hc : ∀ (w : Plane) (i : Fin 2),
          ContinuousOn (fun z => fderivWithin ℝ F (U ∩ V) z w i) (U ∩ V) := fun w i =>
        ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp_continuousOn
          (((hFs.continuousOn_fderivWithin hVU (by simp)).clm_apply continuousOn_const)))
      exact ((hc e₀ 0).mul (hc e₁ 1)).sub ((hc e₀ 1).mul (hc e₁ 0))
    obtain ⟨σ₀, hσ₀, hsign⟩ := exists_sign_isPositivePair o x₀
    have hev : ∀ᶠ z in 𝓝[U] z₀, z ∈ U ∩ V ∧ (p z ↔ 0 < σ₀ * P z) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hzV),
        hcont.eventually (o.locally_const x₀)] with z hzU hzV' hA
      obtain ⟨A, hA, ho⟩ := hA
      refine ⟨⟨hzU, hzV'⟩, ?_⟩
      have e : ∀ w, A (drawDeriv Φ U z w) =
          (fderivWithin ℝ F (U ∩ V) z w : TangentSpace (𝓡∂ 2) x₀) := fun w => by
        refine (hA (drawDeriv Φ U z w)).trans ?_
        rw [hD z ⟨hzU, hzV'⟩]
        rfl
      show p z ↔ 0 < σ₀ * area (fderivWithin ℝ F (U ∩ V) z e₀) (fderivWithin ℝ F (U ∩ V) z e₁)
      rw [← show tangentCoord (A (drawDeriv Φ U z e₀)) = _ from e e₀,
        ← show tangentCoord (A (drawDeriv Φ U z e₁)) = _ from e e₁, ← hsign]
      constructor
      · rintro ⟨b, hb, hbo⟩
        refine ⟨b.map A, fun i => ?_, ?_⟩
        · rw [Module.Basis.map_apply, hb]
          generalize Fin.cast finrank_euclideanSpace_fin i = j
          fin_cases j <;> rfl
        · rw [Module.Basis.orientation_map, hbo, ho]
      · rintro ⟨b, hb, hbo⟩
        refine ⟨b.map A.symm, fun i => ?_, ?_⟩
        · rw [Module.Basis.map_apply, hb]
          generalize Fin.cast finrank_euclideanSpace_fin i = j
          fin_cases j <;> exact A.symm_apply_apply _
        · rw [Module.Basis.orientation_map, hbo, ← ho, ← Orientation.map_symm]
          exact Equiv.symm_apply_apply _ _
    have hP0 : ∀ z ∈ U ∩ V, P z ≠ 0 := by
      intro z hz hzero
      obtain ⟨σz, hσz, hsz⟩ := exists_sign_isPositivePair o (Φ z)
      have hA0 : P z = area (tangentCoordChange (𝓡∂ 2) (Φ z) x₀ (Φ z) e₀)
          (tangentCoordChange (𝓡∂ 2) (Φ z) x₀ (Φ z) e₁) *
            area (drawDeriv Φ U z e₀) (drawDeriv Φ U z e₁) := by
        show area _ _ = _
        rw [hD z hz]
        exact key (tangentCoordChange (𝓡∂ 2) (Φ z) x₀ (Φ z) : Plane →L[ℝ] Plane)
          (drawDeriv Φ U z e₀) (drawDeriv Φ U z e₁)
      rw [hA0] at hzero
      refine (mul_eq_zero.1 hzero).elim (fun h' => ?_) (hne z hz.1)
      have hsrc : Φ z ∈ (extChartAt (𝓡∂ 2) x₀).source := hV ⟨hz.2, hz.1⟩
      have hself := mem_extChartAt_source (I := 𝓡∂ 2) (Φ z)
      set T : Plane →L[ℝ] Plane := tangentCoordChange (𝓡∂ 2) (Φ z) x₀ (Φ z) with hT
      set S : Plane →L[ℝ] Plane := tangentCoordChange (𝓡∂ 2) x₀ (Φ z) (Φ z) with hS
      have hST : ∀ w, S (T w) = w := fun w => by
        rw [hT, hS, tangentCoordChange_comp ⟨⟨hself, hsrc⟩, hself⟩,
          tangentCoordChange_self hself]
      have h2 := key S (T e₀) (T e₁)
      rw [hST, hST, show area (T e₀) (T e₁) = 0 from h', mul_zero] at h2
      simp [area, he₀, he₁] at h2
    have hmem : z₀ ∈ U ∩ V := ⟨hz₀, hzV⟩
    have h0 := (hev.self_of_nhdsWithin hz₀).2
    have hUV : 𝓝[U ∩ V] z₀ = 𝓝[U] z₀ :=
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hzV))
    have hsame : ∀ᶠ z in 𝓝[U] z₀, (0 < σ₀ * P z ↔ 0 < σ₀ * P z₀) := by
      have ht : Tendsto (fun z => σ₀ * P z) (𝓝[U] z₀) (𝓝 (σ₀ * P z₀)) := by
        rw [← hUV]
        exact ((continuousOn_const.mul hPc) z₀ hmem)
      rcases lt_or_gt_of_ne (mul_ne_zero hσ₀ (hP0 z₀ hmem)) with hlt | hgt
      · filter_upwards [ht.eventually_lt_const hlt] with z hz
        exact iff_of_false hz.not_gt hlt.not_gt
      · filter_upwards [ht.eventually_const_lt hgt] with z hz
        exact iff_of_true hz hgt
    filter_upwards [hev, hsame] with z hz hz'
    rw [hz.2, hz', h0]
  obtain ⟨z₁, hz₁⟩ : U.Nonempty := h.nonempty_interior.mono interior_subset
  have hconst : ∀ z ∈ U, p z ↔ p z₁ := by
    intro z hz
    refine h.convex.isPreconnected.induction₂' (fun a b => p a ↔ p b) ?_
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) hz hz₁
    intro x hx
    filter_upwards [hloc x hx] with y hy
    exact ⟨hy.symm, hy⟩
  refine ⟨if p z₁ ↔ True then 1 else -1, by split_ifs <;> simp, fun z hz u v => ?_⟩
  obtain ⟨σz, hσz, hsz⟩ := exists_sign_isPositivePair o (Φ z)
  have h1 : ∀ a b, IsPositivePair o (Φ z) (drawDeriv Φ U z a) (drawDeriv Φ U z b) ↔
      0 < σz * (area (drawDeriv Φ U z e₀) (drawDeriv Φ U z e₁) * area a b) := fun a b => by
    exact (hsz _ _).trans
      (iff_of_eq (congrArg (fun r => 0 < σz * r) (key (drawDeriv Φ U z) a b)))
  have h2 : p z ↔ 0 < σz * area (drawDeriv Φ U z e₀) (drawDeriv Φ U z e₁) := by
    rw [hp]
    dsimp only
    rw [h1]
    simp [area, he₀, he₁]
  have hne' := mul_ne_zero hσz (hne z hz)
  rw [h1, ← mul_assoc]
  have hc := hconst z hz
  split_ifs with hs
  · have hpos := h2.1 (hc.2 (hs.2 trivial))
    rw [one_mul, mul_pos_iff_of_pos_left hpos]
  · have hneg : σz * area (drawDeriv Φ U z e₀) (drawDeriv Φ U z e₁) < 0 := by
      refine lt_of_le_of_ne (not_lt.1 fun hpos => hs (iff_true_intro (hc.1 (h2.2 hpos)))) hne'
    constructor <;> intro hh <;> nlinarith

end IsDrawingMap

end DefectTQFT.FRS

end
