import Canon.Bridge.Proofs.Skein.Ribbon.GraphDrawing

/-!
# Change of chart along a strand

Curves, velocities and band vectors of a graph are read smoothly in any chart of space near the
parameters at which it serves, and fields of vectors smooth in one chart are smooth in another.

## Main results

* `RibbonSkein.OtherBridge.SpaceChart.pull_push_eq_fderiv`: the differential of a change of chart.
* `RibbonSkein.OtherBridge.contDiffWithinAt_push`: fields in one chart read in another.
* `RibbonSkein.OtherBridge.exists_Icc_point`: parameters in the unit interval suffice.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}

namespace SpaceChart

variable (φ ψ : SpaceChart o) {p : ℝ × ℝ × ℝ}

/-- The change between two charts is smooth where both serve. -/
theorem contDiffAt_transition (hp : p ∈ φ.nhd) (hx : φ.chart p ∈ ψ.image) :
    ContDiffAt ℝ ∞ (ψ.inv ∘ φ.chart) p :=
  contMDiffAt_iff_contDiffAt.1 ((ψ.contMDiffOn_inv.contMDiffAt
    (ψ.isOpen_image.mem_nhds hx)).comp p
      (φ.contMDiffOn.contMDiffAt (φ.isOpen_nhd.mem_nhds hp)))

/-- The differential of the change between two charts. -/
theorem pull_push_eq_fderiv (hp : p ∈ φ.nhd) (hx : φ.chart p ∈ ψ.image) (v : ℝ × ℝ × ℝ) :
    ψ.pull (φ.chart p) (φ.push p v) = fderiv ℝ (ψ.inv ∘ φ.chart) p v := by
  have h := mfderiv_comp p (ψ.mdifferentiableAt_inv hx) (φ.mdifferentiableAt_chart hp)
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).symm

end SpaceChart

variable (φ : SpaceChart o)

/-- A strand read in a chart is smooth where the chart serves. -/
theorem contDiffWithinAt_inv_curve (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e)
    (hx : T.1.curve e t ∈ φ.image) :
    ContDiffWithinAt ℝ ∞ (fun s => φ.inv (T.1.curve e s)) (T.1.domain e) t :=
  contMDiffWithinAt_iff_contDiffWithinAt.1
    ((φ.contMDiffOn_inv.contMDiffAt (φ.isOpen_image.mem_nhds hx)).comp_contMDiffWithinAt t
      (contMDiffOn_curve e t ht))

/-- The band read in a chart is smooth where the chart serves. -/
theorem contDiffWithinAt_pull_band (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e)
    (hx : T.1.curve e t ∈ φ.image) :
    ContDiffWithinAt ℝ ∞ (fun s => φ.pull (T.1.curve e s) (T.1.band e s).2) (T.1.domain e) t := by
  have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' φ.image : Set (TangentBundle (𝓡 3) M)) :=
    φ.isOpen_image.preimage (FiberBundle.continuous_proj _ _)
  have h : ContDiffWithinAt ℝ ∞ (φ.read ∘ T.1.band e) (T.1.domain e) t :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((φ.contMDiffOn_read.contMDiffAt (hopen.mem_nhds hx)).comp_contMDiffWithinAt t
        (contMDiffOn_band e t ht))
  exact contDiff_snd.contDiffAt.comp_contDiffWithinAt t h

/-- Parameters near one at which the chart serves are of this kind. -/
theorem eventually_curve_mem_image (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e)
    (hx : T.1.curve e t ∈ φ.image) : ∀ᶠ s in 𝓝[T.1.domain e] t, T.1.curve e s ∈ φ.image :=
  (contMDiffOn_curve e t ht).continuousWithinAt.preimage_mem_nhdsWithin
    (φ.isOpen_image.mem_nhds hx)

variable {φ} {ψ : SpaceChart o}

/-- The velocity read in a chart is smooth where the chart serves, if the graph lies in some
chart. -/
theorem contDiffWithinAt_pull_velocity (hψ : T.1.image ⊆ ψ.image) (e : T.1.Strand) {t : ℝ}
    (ht : t ∈ T.1.domain e) (hx : T.1.curve e t ∈ φ.image) :
    ContDiffWithinAt ℝ ∞ (fun s => φ.pull (T.1.curve e s) (T.1.velocity e s))
      (T.1.domain e) t := by
  obtain ⟨L⟩ := exists_lift (φ := ψ) hψ
  have hkey : ∀ s ∈ T.1.domain e, T.1.curve e s ∈ φ.image →
      φ.pull (T.1.curve e s) (T.1.velocity e s) =
        fderiv ℝ (φ.inv ∘ ψ.chart) (L.strand e s) (deriv (L.strand e) s) := fun s hs hsx => by
    have hp : L.strand e s ∈ ψ.nhd := by
      rw [L.strand_eq e s hs]
      exact ψ.inv_mem (hψ (curve_mem_image e hs))
    rw [← ψ.pull_push_eq_fderiv φ hp (by rw [L.curve_eq_chart hψ e hs]; exact hsx),
      L.curve_eq_chart hψ e hs, L.deriv_strand hψ e hs]
    congr 1
    rw [L.strand_eq e s hs, ψ.push_pull (hψ (curve_mem_image e hs))]
  have hp : L.strand e t ∈ ψ.nhd := by
    rw [L.strand_eq e t ht]
    exact ψ.inv_mem (hψ (curve_mem_image e ht))
  have hτ := ψ.contDiffAt_transition φ hp (by rw [L.curve_eq_chart hψ e ht]; exact hx)
  have h : ContDiffWithinAt ℝ ∞
      (fun s => fderiv ℝ (φ.inv ∘ ψ.chart) (L.strand e s) (deriv (L.strand e) s))
      (T.1.domain e) t :=
    (((hτ.fderiv_right (m := ∞) (by simp)).comp t (L.strand_contDiff e).contDiffAt).clm_apply
      (contDiff_infty_iff_deriv.1 (L.strand_contDiff e)).2.contDiffAt).contDiffWithinAt
  refine h.congr_of_eventuallyEq ?_ (hkey t ht hx)
  filter_upwards [eventually_curve_mem_image φ e ht hx, self_mem_nhdsWithin] with s hsx hs
  exact hkey s hs hsx

/-- **A field smooth in one chart** is smooth read in another. -/
theorem contDiffWithinAt_push (hψ : T.1.image ⊆ ψ.image) (e : T.1.Strand) {t : ℝ}
    (ht : t ∈ T.1.domain e) (hx : T.1.curve e t ∈ φ.image) {W : ℝ → ℝ × ℝ × ℝ}
    (hW : ContDiffWithinAt ℝ ∞ W (T.1.domain e) t) :
    ContDiffWithinAt ℝ ∞
      (fun s => ψ.pull (T.1.curve e s) (φ.push (φ.inv (T.1.curve e s)) (W s)))
      (T.1.domain e) t := by
  have hkey : ∀ s ∈ T.1.domain e, T.1.curve e s ∈ φ.image →
      ψ.pull (T.1.curve e s) (φ.push (φ.inv (T.1.curve e s)) (W s)) =
        fderiv ℝ (ψ.inv ∘ φ.chart) (φ.inv (T.1.curve e s)) (W s) := fun s hs hsx => by
    rw [← φ.pull_push_eq_fderiv ψ (φ.inv_mem hsx)
      (by rw [φ.chart_inv hsx]; exact hψ (curve_mem_image e hs)), φ.chart_inv hsx]
  have hτ := φ.contDiffAt_transition ψ (φ.inv_mem hx)
    (by rw [φ.chart_inv hx]; exact hψ (curve_mem_image e ht))
  have h : ContDiffWithinAt ℝ ∞
      (fun s => fderiv ℝ (ψ.inv ∘ φ.chart) (φ.inv (T.1.curve e s)) (W s)) (T.1.domain e) t :=
    ((hτ.fderiv_right (m := ∞) (by simp)).comp_contDiffWithinAt t
      (contDiffWithinAt_inv_curve φ e ht hx)).clm_apply hW
  refine h.congr_of_eventuallyEq ?_ (hkey t ht hx)
  filter_upwards [eventually_curve_mem_image φ e ht hx, self_mem_nhdsWithin] with s hsx hs
  exact hkey s hs hsx

/-- Every point of a strand has a parameter in the unit interval, with the same band and
velocity. -/
theorem exists_Icc_point (hψ : T.1.image ⊆ ψ.image) (e : T.1.Strand) {t : ℝ}
    (ht : t ∈ T.1.domain e) :
    ∃ s ∈ Icc (0 : ℝ) 1, T.1.band e t = T.1.band e s ∧
      (T.1.velocity e t : EuclideanSpace ℝ (Fin 3)) = T.1.velocity e s := by
  obtain ⟨L⟩ := exists_lift (φ := ψ) hψ
  obtain ⟨s, hs, hband, -, hd, -⟩ := L.exists_mem_Icc e ht
  have hc : T.1.curve e t = T.1.curve e s := congrArg Bundle.TotalSpace.proj hband
  refine ⟨s, hs, hband, ψ.injective_pull (hψ (curve_mem_image e ht)) ?_⟩
  rw [← L.deriv_strand hψ e ht, hd, L.deriv_strand hψ e (Icc_subset_domain e hs), hc]

/-- The velocity of a closed strand is periodic. -/
theorem velocity_periodic (hψ : T.1.image ⊆ ψ.image) (i : Fin T.1.numLoops) :
    Function.Periodic (fun t => (T.1.velocity (Sum.inl i) t : EuclideanSpace ℝ (Fin 3))) 1 := by
  intro t
  obtain ⟨L⟩ := exists_lift (φ := ψ) hψ
  have ht : t ∈ T.1.domain (Sum.inl i) := mem_univ t
  have ht1 : t + 1 ∈ T.1.domain (Sum.inl i) := mem_univ _
  have hc : T.1.curve (Sum.inl i) (t + 1) = T.1.curve (Sum.inl i) t :=
    congrArg Bundle.TotalSpace.proj (T.1.isFramedLinkBand.periodic i t)
  refine ψ.injective_pull (hψ (curve_mem_image _ ht)) ?_
  rw [← L.deriv_strand hψ _ ht, ← L.periodic_deriv_strand i t, L.deriv_strand hψ _ ht1, hc]

end RibbonSkein.OtherBridge
