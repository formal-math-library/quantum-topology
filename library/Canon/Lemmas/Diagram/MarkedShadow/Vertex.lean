/-
The order of the heights over a vertex, from coordinates of the three-manifold adapted to the
fibres.
-/
import Canon.Lemmas.Skein.Fibred.HalfTwist

/-!
# Heights over a vertex in fibred coordinates

Let `p : M → F` be a map from an oriented three-manifold to a surface, and let `Ψ : ℝ³ → M` be a
smooth map which sends vertical lines into fibres of `p` and preserves orientation along the
vertical segment from `(0, 0, 0)` to `(0, 0, 1)`.  Such maps are the coordinates about a vertex
in the definition of the framed link of a marked diagram.  This file compares them with a fibre
chart `ψ` over a chart `e` of the surface: read in the chart `e`, the determinant of the
velocities at the origin of the shadows of the first and of the second coordinate axis has the
sign of the difference of the heights in `ψ` of the points `Ψ (0, 0, 1)` and `Ψ (0, 0, 0)`.

The map `Ψ` read in the fibre chart has the form `(x, y, z) ↦ (u (x, y), f (x, y, z))` near the
segment, so its Jacobian determinant is the determinant of the horizontal block times `∂f/∂z`.
It is positive along the segment and the horizontal block does not depend on `z`, so the height
`f (0, 0, z)` is strictly monotone, increasing exactly if the horizontal block has positive
determinant.

## Main result

* `Skein.Fibred.IsFibreChart.planeDet_mul_chartHeight_sub_pos_of_fibred`: the sign rule.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open Diagram Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ Ψ : EuclideanSpace ℝ (Fin 3) → M}

namespace IsFibreChart

/-- A smooth map of space into `M`, read in a fibre chart, is smooth at the points which it maps
into the image of the chart. -/
theorem contDiffAt_fibreInv_comp_space (h : IsFibreChart o p e ψ)
    (hΨ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ Ψ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : Ψ q ∈ range ψ) : ContDiffAt ℝ ∞ (fun q => fibreInv ψ (Ψ q)) q :=
  contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_fibreInv hq).comp q hΨ.contMDiffAt)

/-- The velocity of the shadow, read in the base chart, and of the height along a straight line
of space mapped into `M` by a smooth map: they are the horizontal part and the third coordinate
of the image of the direction of the line under the derivative of the map read in the fibre
chart. -/
theorem deriv_comp_line (h : IsFibreChart o p e ψ)
    (hΨ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ Ψ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : Ψ q ∈ range ψ) (w : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun x : ℝ => e (p (Ψ (q + x • w))))
        (shadowL (fderiv ℝ (fun q => fibreInv ψ (Ψ q)) q w)) 0 ∧
      HasDerivAt (fun x : ℝ => chartHeight ψ (Ψ (q + x • w)))
        (fderiv ℝ (fun q => fibreInv ψ (Ψ q)) q w 2) 0 := by
  set f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => fibreInv ψ (Ψ q)
    with hf
  have hline : HasDerivAt (fun x : ℝ => q + x • w) w 0 := by
    have h1 : HasDerivAt (fun x : ℝ => x • w) ((1 : ℝ) • w) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const w
    simpa using h1.const_add q
  have hd : HasFDerivAt f (fderiv ℝ f q) (q + (0 : ℝ) • w) := by
    have h1 : HasFDerivAt f (fderiv ℝ f q) q :=
      ((h.contDiffAt_fibreInv_comp_space hΨ hq).differentiableAt (by simp)).hasFDerivAt
    simpa using h1
  have hc := hd.comp_hasDerivAt (0 : ℝ) hline
  have hev : ∀ᶠ x : ℝ in 𝓝 0, Ψ (q + x • w) ∈ range ψ := by
    have hcont : ContinuousAt (fun x : ℝ => Ψ (q + x • w)) 0 :=
      hΨ.continuous.continuousAt.comp hline.continuousAt
    have hmem : Ψ (q + (0 : ℝ) • w) ∈ range ψ := by simpa using hq
    exact hcont.preimage_mem_nhds (h.isOpen_range.mem_nhds hmem)
  constructor
  · refine (shadowL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).congr_of_eventuallyEq ?_
    filter_upwards [hev] with x hx
    exact h.chart_proj_fibreInv hx
  · refine ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      hc).congr_of_eventuallyEq ?_
    filter_upwards [hev] with x hx
    exact h.chartHeight_eq hx

/-- A smooth map of space into `M` which sends vertical lines into fibres of `p`, read in a fibre
chart, has a derivative which maps the vertical direction to itself. -/
theorem shadowL_fderiv_fibreInv_comp_vertical (h : IsFibreChart o p e ψ)
    (hΨ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ Ψ)
    (hfib : ∀ q, p (Ψ q) = p (Ψ !₂[q 0, q 1, 0])) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : Ψ q ∈ range ψ) :
    shadowL (fderiv ℝ (fun q => fibreInv ψ (Ψ q)) q (EuclideanSpace.single 2 1)) = 0 := by
  have h1 := (h.deriv_comp_line hΨ hq (EuclideanSpace.single 2 1)).1
  have h2 : (fun x : ℝ => e (p (Ψ (q + x • EuclideanSpace.single 2 (1 : ℝ))))) =
      fun _ => e (p (Ψ q)) := by
    funext x
    rw [hfib (q + x • EuclideanSpace.single 2 (1 : ℝ)), hfib q]
    simp
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const (0 : ℝ) _)

/-- A smooth map of space into `M` which sends vertical lines into fibres of `p` and preserves
orientation at a point, read in a fibre chart: the determinant of the horizontal block of its
derivative there and its vertical stretch have the same sign. -/
theorem planeDet_mul_fderiv_fibreInv_comp_pos (h : IsFibreChart o p e ψ)
    (hΨ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ Ψ)
    (hfib : ∀ q, p (Ψ q) = p (Ψ !₂[q 0, q 1, 0])) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : Ψ q ∈ range ψ) (hpres : (Manifold.Orientation.euclidean 3).PreservesAt o Ψ q) :
    0 < planeDet
          (shadowL (fderiv ℝ (fun q => fibreInv ψ (Ψ q)) q (EuclideanSpace.single 0 1)))
          (shadowL (fderiv ℝ (fun q => fibreInv ψ (Ψ q)) q (EuclideanSpace.single 1 1))) *
        fderiv ℝ (fun q => fibreInv ψ (Ψ q)) q (EuclideanSpace.single 2 1) 2 := by
  set τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => fibreInv ψ (Ψ q)
    with hτdef
  have hτ : ContDiffAt ℝ ∞ τ q := h.contDiffAt_fibreInv_comp_space hΨ hq
  have hpres' : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) τ q := by
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := ψ) (o'' := o)
      (h.preserves (τ q)) ?_ (h.contMDiff.mdifferentiable (by simp) (τ q))
      (hτ.differentiableAt (by simp)).mdifferentiableAt
    refine hpres.congr_of_eventuallyEq ?_
    filter_upwards [hΨ.continuous.continuousAt.preimage_mem_nhds
      (h.isOpen_range.mem_nhds hq)] with q' hq'
    exact (h.apply_fibreInv hq').symm
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at hpres'
  rwa [det_of_shadowL_vertical_eq_zero
    (h.shadowL_fderiv_fibreInv_comp_vertical hΨ hfib hq)] at hpres'

/-- **Heights over a vertex.**  Let `Ψ : ℝ³ → M` be a smooth map which sends vertical lines into
fibres of `p` and preserves orientation along the segment from `(0, 0, 0)` to `(0, 0, 1)`, and
let `ψ` be a fibre chart over a chart `e` about the shadow of the segment.  Read in `e`, the
determinant of the velocities at the origin of the shadows of the line `(x, 0, 1)` and of the line
`(0, y, 0)` has the sign of the difference of the heights in `ψ` of `Ψ (0, 0, 1)` and
`Ψ (0, 0, 0)`. -/
theorem planeDet_mul_chartHeight_sub_pos_of_fibred (h : IsFibreChart o p e ψ)
    (hΨ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ Ψ)
    (hfib : ∀ q, p (Ψ q) = p (Ψ !₂[q 0, q 1, 0]))
    (hpres : ∀ z ∈ Icc (0 : ℝ) 1, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[0, 0, z])
    (hsrc : p (Ψ !₂[0, 0, 0]) ∈ e.source) :
    0 < planeDet (deriv (fun x : ℝ => e (p (Ψ !₂[x, 0, 1]))) 0)
          (deriv (fun y : ℝ => e (p (Ψ !₂[0, y, 0]))) 0) *
        (chartHeight ψ (Ψ !₂[0, 0, 1]) - chartHeight ψ (Ψ !₂[0, 0, 0])) := by
  set f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => fibreInv ψ (Ψ q)
    with hf
  set ℓ : ℝ → EuclideanSpace ℝ (Fin 3) := fun z => !₂[0, 0, z] with hℓ
  -- the segment lies in the image of the fibre chart
  have hmem : ∀ z ∈ Icc (0 : ℝ) 1, Ψ (ℓ z) ∈ range ψ := fun z hz => by
    have hint : I.IsInteriorPoint (Ψ (ℓ z)) := by
      obtain ⟨B, hB, -⟩ := hpres z hz
      refine (hΨ.mdifferentiable (by simp) (ℓ z)).isInteriorPoint_of_surjective_mfderiv
        (fun w => ?_) BoundarylessManifold.isInteriorPoint
      obtain ⟨v, hv⟩ := B.surjective w
      exact ⟨v, (hB v).symm.trans hv⟩
    refine h.mem_range _ hint ?_
    rw [hfib (ℓ z)]
    simpa [hℓ] using hsrc
  -- the horizontal block along the segment
  have hcol0 : ∀ z ∈ Icc (0 : ℝ) 1, shadowL (fderiv ℝ f (ℓ z) (EuclideanSpace.single 0 1)) =
      deriv (fun x : ℝ => e (p (Ψ !₂[x, 0, 1]))) 0 := fun z hz => by
    have h1 := (h.deriv_comp_line hΨ (hmem z hz) (EuclideanSpace.single 0 1)).1
    have h2 : (fun x : ℝ => e (p (Ψ (ℓ z + x • EuclideanSpace.single 0 (1 : ℝ))))) =
        fun x : ℝ => e (p (Ψ !₂[x, 0, 1])) := by
      funext x
      rw [hfib (ℓ z + x • EuclideanSpace.single 0 (1 : ℝ)), hfib !₂[x, 0, 1]]
      simp [hℓ]
    rw [h2] at h1
    exact h1.deriv.symm
  have hcol1 : ∀ z ∈ Icc (0 : ℝ) 1, shadowL (fderiv ℝ f (ℓ z) (EuclideanSpace.single 1 1)) =
      deriv (fun y : ℝ => e (p (Ψ !₂[0, y, 0]))) 0 := fun z hz => by
    have h1 := (h.deriv_comp_line hΨ (hmem z hz) (EuclideanSpace.single 1 1)).1
    have h2 : (fun x : ℝ => e (p (Ψ (ℓ z + x • EuclideanSpace.single 1 (1 : ℝ))))) =
        fun y : ℝ => e (p (Ψ !₂[0, y, 0])) := by
      funext x
      rw [hfib (ℓ z + x • EuclideanSpace.single 1 (1 : ℝ))]
      simp [hℓ]
    rw [h2] at h1
    exact h1.deriv.symm
  -- the height along the segment
  set g : ℝ → ℝ := fun z => chartHeight ψ (Ψ (ℓ z)) with hg
  have hgd : ∀ z ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (fderiv ℝ f (ℓ z) (EuclideanSpace.single 2 1) 2) z := fun z hz => by
    have h1 := (h.deriv_comp_line hΨ (hmem z hz) (EuclideanSpace.single 2 1)).2
    have h2 : (fun x : ℝ => chartHeight ψ (Ψ (ℓ z + x • EuclideanSpace.single 2 (1 : ℝ)))) =
        fun x : ℝ => g (z + x) := by
      funext x
      simp only [hg, hℓ]
      congr 2
      ext k
      fin_cases k <;> simp
    rw [h2] at h1
    have h3 : HasDerivAt (fun x : ℝ => g (z + x)) (fderiv ℝ f (ℓ z) (EuclideanSpace.single 2 1) 2)
        (z - z) := by simpa using h1
    have h4 := HasDerivAt.comp_sub_const z z (f := fun x : ℝ => g (z + x)) h3
    simpa using h4
  have hsign : ∀ z ∈ Icc (0 : ℝ) 1,
      0 < planeDet (deriv (fun x : ℝ => e (p (Ψ !₂[x, 0, 1]))) 0)
        (deriv (fun y : ℝ => e (p (Ψ !₂[0, y, 0]))) 0) * deriv g z := fun z hz => by
    have h1 := h.planeDet_mul_fderiv_fibreInv_comp_pos hΨ hfib (hmem z hz) (hpres z hz)
    rw [hcol0 z hz, hcol1 z hz] at h1
    rwa [(hgd z hz).deriv]
  -- the mean value theorem
  have hcont : ContinuousOn g (Icc 0 1) := fun z hz => (hgd z hz).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Ioo 0 1) := fun z hz =>
    (hgd z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g (by norm_num : (0 : ℝ) < 1) hcont hdiff
  have h5 := hsign ξ (Ioo_subset_Icc_self hξ)
  rw [hslope] at h5
  simpa [hg, hℓ] using h5

end IsFibreChart

end Skein.Fibred
