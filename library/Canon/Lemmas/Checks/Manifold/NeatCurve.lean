/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.ChartPath
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfSpaceAffineChart
import Canon.Lemmas.Manifold.InteriorInfinite
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Curves that meet the boundary in their end points

Mathlib's `Manifold.IsImmersion` asks for charts in which the map is a linear inclusion.  For a
curve in a manifold with boundary that meets the boundary in its end points only, this means that
its differential vanishes nowhere and that it is not tangent to the boundary at its end points.

At a point where the first coordinate of a chart has non-zero derivative along the curve, this
coordinate is a parameter of the curve, and the curve is the graph of a function of it; a shear of
the half-space straightens the graph and keeps the boundary.

## Main results

* `Checks.NeatCurve.isImmersionAtOfComplement_of_graph`: graphs over the first axis are
  immersions.
* `Checks.NeatCurve.isImmersion_iff`: the criterion.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

open Manifold

namespace Checks.NeatCurve

/-! ### The half-space as a line times a hyperplane -/

section Model

variable (n : ℕ) [NeZero n]

/-- The first coordinate, as a vector of the line. -/
def firstCoord : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin n)) (EuclideanSpace.single 0 1)

/-- The inclusion of the line as the first axis. -/
def firstAxis : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 1)) (EuclideanSpace.single 0 1)

variable {n}

/-- The component of `firstCoord n v` is the first coordinate of `v`. -/
@[simp] theorem firstCoord_apply_zero (v : EuclideanSpace ℝ (Fin n)) : firstCoord n v 0 = v 0 := by
  simp [firstCoord]

/-- The first coordinate of a point of the first axis is the point of the line it comes from. -/
theorem firstCoord_firstAxis (s : EuclideanSpace ℝ (Fin 1)) : firstCoord n (firstAxis n s) = s := by
  ext i
  rw [Subsingleton.elim i 0, firstCoord_apply_zero]
  simp [firstAxis]

/-- The vectors of the hyperplane have first coordinate zero. -/
theorem ker_firstCoord_apply_zero (v : (firstCoord n).ker) :
    (v : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  rw [← firstCoord_apply_zero, show firstCoord n v = 0 from v.2]
  rfl

variable (n) in
/-- The space is the product of the first axis and the hyperplane. -/
def lineProdHyperplane :
    (EuclideanSpace ℝ (Fin 1) × (firstCoord n).ker) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearEquiv.equivOfRightInverse (firstCoord n) (firstAxis n) firstCoord_firstAxis).symm

/-- A map into the half-space is smooth if it is smooth as a map into the space. -/
theorem contMDiffOn_of_val {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    {k : WithTop ℕ∞} {f : M' → EuclideanHalfSpace n} {s : Set M'}
    (h : ContMDiffOn I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k (fun x => (f x).1) s) :
    ContMDiffOn I' (𝓡∂ n) k f s :=
  ((𝓡∂ n).contMDiffOn_symm.comp h fun _ _ => mem_range_self _).congr
    fun _ _ => ((𝓡∂ n).left_inv _).symm

/-- The first coordinate of a point of the half-space, as a point of the half-line. -/
def firstPoint (y : EuclideanHalfSpace n) : EuclideanHalfSpace 1 :=
  ⟨firstCoord n y.1, (firstCoord_apply_zero y.1).symm ▸ y.2⟩

/-- The first coordinate is a smooth map from the half-space to the half-line. -/
theorem contMDiff_firstPoint {k : WithTop ℕ∞} : ContMDiff (𝓡∂ n) (𝓡∂ 1) k (firstPoint (n := n)) :=
  contMDiffOn_univ.1 (contMDiffOn_of_val (contMDiffOn_univ.2
    ((firstCoord n).contMDiff.comp (𝓡∂ n).contMDiff)))

/-- Add a vector of the hyperplane that depends on the first coordinate. -/
def addHyperplane (g : EuclideanHalfSpace 1 → (firstCoord n).ker) (y : EuclideanHalfSpace n) :
    EuclideanHalfSpace n :=
  ⟨y.1 + g (firstPoint y), by simpa [ker_firstCoord_apply_zero] using y.2⟩

/-- Adding vectors of the hyperplane does not change the first coordinate. -/
theorem firstPoint_addHyperplane (g : EuclideanHalfSpace 1 → (firstCoord n).ker)
    (y : EuclideanHalfSpace n) : firstPoint (addHyperplane g y) = firstPoint y :=
  Subtype.ext ((map_add _ _ _).trans (by
    rw [show firstCoord n (g (firstPoint y) : EuclideanSpace ℝ (Fin n)) = 0 from (g _).2, add_zero]
    rfl))

/-- Adding a vector that depends smoothly on the first coordinate is a smooth map. -/
theorem contMDiffOn_addHyperplane {k : WithTop ℕ∞} {g : EuclideanHalfSpace 1 → (firstCoord n).ker}
    {W : Set (EuclideanHalfSpace 1)}
    (hg : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k (fun s => (g s).1) W) :
    ContMDiffOn (𝓡∂ n) (𝓡∂ n) k (addHyperplane g) (firstPoint ⁻¹' W) :=
  contMDiffOn_of_val ((𝓡∂ n).contMDiff.contMDiffOn.add
    (hg.comp contMDiff_firstPoint.contMDiffOn fun _ hy => hy))

/-- The shear of the half-space that moves the graph of `g` to the first axis. -/
def shear (g : EuclideanHalfSpace 1 → (firstCoord n).ker) {W : Set (EuclideanHalfSpace 1)}
    (hW : IsOpen W)
    (hg : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun s => (g s).1) W) :
    OpenPartialHomeomorph (EuclideanHalfSpace n) (EuclideanHalfSpace n) where
  toFun := addHyperplane (-g)
  invFun := addHyperplane g
  source := firstPoint ⁻¹' W
  target := firstPoint ⁻¹' W
  map_source' y hy := by rwa [mem_preimage, firstPoint_addHyperplane]
  map_target' y hy := by rwa [mem_preimage, firstPoint_addHyperplane]
  left_inv' y _ := Subtype.ext (by
    change y.1 + ((-g) (firstPoint y)).1 + (g (firstPoint (addHyperplane (-g) y))).1 = y.1
    rw [firstPoint_addHyperplane]
    simp)
  right_inv' y _ := Subtype.ext (by
    change y.1 + (g (firstPoint y)).1 + ((-g) (firstPoint (addHyperplane g y))).1 = y.1
    rw [firstPoint_addHyperplane]
    simp)
  open_source := hW.preimage (contMDiff_firstPoint (k := 0)).continuous
  open_target := hW.preimage (contMDiff_firstPoint (k := 0)).continuous
  continuousOn_toFun := (contMDiffOn_addHyperplane
    (contDiff_neg.contMDiff.comp_contMDiffOn hg)).continuousOn
  continuousOn_invFun := (contMDiffOn_addHyperplane hg).continuousOn

end Model

variable {n : ℕ} [NeZero n] {X M : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 1) X] [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-! ### Coordinates of a chart -/

/-- A chart is a local diffeomorphism on its source. -/
theorem isLocalDiffeomorphAt_chart {φ : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M) {y : M} (hy : y ∈ φ.source) :
    IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ φ y :=
  ⟨{ toPartialEquiv := φ.toPartialEquiv
     open_source := φ.open_source
     open_target := φ.open_target
     contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hφ
     contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hφ }, hy, fun _ _ => rfl⟩

/-- The coordinates of a chart are smooth. -/
theorem contMDiffOn_chart_apply {ψ : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M) (i : Fin n) :
    ContMDiffOn (𝓡∂ n) 𝓘(ℝ) ∞ (fun y => (ψ y).1 i) ψ.source :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contMDiff.comp
    (𝓡∂ n).contMDiff).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hψ)

/-- In the preferred chart at `f x` the differential of a coordinate of `f` is a coordinate of the
differential of `f`. -/
theorem mfderiv_chartAt_apply {f : X → M} {x : X} (hf : MDifferentiableAt (𝓡∂ 1) (𝓡∂ n) f x)
    (i : Fin n) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p => (chartAt (EuclideanHalfSpace n) (f x) (f p)).1 i) x =
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
        (mfderiv (𝓡∂ 1) (𝓡∂ n) f x) := by
  have h := hf.hasMFDerivAt
  let π : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have h1 : ContinuousAt (fun p => extChartAt (𝓡∂ n) (f x) (f p)) x :=
    (continuousAt_extChartAt (f x)).comp h.1
  exact HasMFDerivAt.mfderiv ⟨π.continuous.continuousAt.comp h1,
    π.hasFDerivAt.comp_hasFDerivWithinAt _ h.2⟩

/-- A change of parameter with non-zero derivative keeps a differential different from zero. -/
theorem mfderiv_comp_ne_zero {g : X → ℝ} {x : X} {T : ℝ → ℝ} {T' : ℝ} (hT : HasDerivAt T T' (g x))
    (hT' : T' ≠ 0) (hg : mfderiv (𝓡∂ 1) 𝓘(ℝ) g x ≠ 0) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (T ∘ g) x ≠ 0 := by
  have hg' : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) g x := by
    by_contra h
    exact hg (mfderiv_zero_of_not_mdifferentiableAt h)
  rw [(hT.hasFDerivAt.hasMFDerivAt.comp x hg'.hasMFDerivAt).mfderiv]
  refine fun h => hg ?_
  ext1 v
  have h1 : @HMul.hMul ℝ ℝ ℝ _ (mfderiv (𝓡∂ 1) 𝓘(ℝ) g x v) T' = 0 := DFunLike.congr_fun h v
  exact (mul_eq_zero.1 h1).resolve_right hT'

/-- A non-zero endomorphism of a line is bijective. -/
theorem bijective_of_ne_zero {A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    (hA : A ≠ 0) : Bijective A := by
  have : IsSimpleModule ℝ (EuclideanSpace ℝ (Fin 1)) :=
    isSimpleModule_iff_finrank_eq_one.2 (by simp)
  exact (LinearMap.bijective_or_eq_zero A.toLinearMap).resolve_right fun h =>
    hA (ContinuousLinearMap.coe_injective h)

variable [IsManifold (𝓡∂ n) ∞ M]

/-- **Graphs are immersions.**  If the first coordinate of a curve in a chart is a parameter of the
curve, the curve is an immersion: a shear of the half-space straightens it. -/
theorem isImmersionAtOfComplement_of_graph {f : X → M} {x : X}
    {φ : OpenPartialHomeomorph X (EuclideanHalfSpace 1)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ X)
    {ψ : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M) (hx : x ∈ φ.source)
    (hf : ContMDiffOn (𝓡∂ 1) (𝓡∂ n) ∞ f φ.source) (hs : MapsTo f φ.source ψ.source)
    (h0 : ∀ p ∈ φ.source, firstPoint (ψ (f p)) = φ p) :
    IsImmersionAtOfComplement (firstCoord n).ker (𝓡∂ 1) (𝓡∂ n) ∞ f x := by
  let P := (firstCoord n).projKerOfRightInverse (firstAxis n) firstCoord_firstAxis
  let g : EuclideanHalfSpace 1 → (firstCoord n).ker := fun s => P (ψ (f (φ.symm s))).1
  have hψf : ContMDiffOn (𝓡∂ 1) (𝓡∂ n) ∞ (fun s => ψ (f (φ.symm s))) φ.target :=
    (contMDiffOn_of_mem_maximalAtlas hψ).comp (hf.comp (contMDiffOn_symm_of_mem_maximalAtlas hφ)
      fun _ hs => φ.map_target hs) fun _ hs' => hs (φ.map_target hs')
  have hg : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun s => (g s).1) φ.target :=
    ((firstCoord n).ker.subtypeL.comp P).contMDiff.comp_contMDiffOn
      ((𝓡∂ n).contMDiff.comp_contMDiffOn hψf)
  let e := shear g φ.open_target hg
  refine IsImmersionAtOfComplement.mk_of_continuousAt (hf.continuousOn.continuousAt
    (φ.open_source.mem_nhds hx)) (lineProdHyperplane n) φ (ψ.trans e) hx ⟨hs hx, ?_⟩ hφ ?_ ?_
  · change firstPoint (ψ (f x)) ∈ φ.target
    rw [h0 x hx]
    exact φ.map_source hx
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_addHyperplane (contDiff_neg.contMDiff.comp_contMDiffOn hg)).comp
        ((contMDiffOn_of_mem_maximalAtlas hψ).mono fun _ hy => hy.1) fun _ hy => hy.2
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hψ).comp
        ((contMDiffOn_addHyperplane hg).mono fun _ hy => hy.1) fun _ hy => hy.2
  · intro s hs'
    rw [OpenPartialHomeomorph.extend_target] at hs'
    obtain ⟨hs₁, z, rfl⟩ := hs'
    rw [mem_preimage, ModelWithCorners.left_inv] at hs₁
    have hz : firstPoint (ψ (f (φ.symm z))) = z :=
      (h0 _ (φ.map_target hs₁)).trans (φ.right_inv hs₁)
    have hz' : firstCoord n (ψ (f (φ.symm z))).1 = z.1 := congrArg Subtype.val hz
    have hsymm : (φ.extend (𝓡∂ 1)).symm ((𝓡∂ 1) z) = φ.symm z :=
      congrArg φ.symm ((𝓡∂ 1).left_inv z)
    change (e (ψ (f ((φ.extend (𝓡∂ 1)).symm ((𝓡∂ 1) z))))).1 = firstAxis n z.1 + 0
    rw [hsymm, add_zero]
    change (ψ (f (φ.symm z))).1 + -(g (firstPoint (ψ (f (φ.symm z))))).1 = firstAxis n z.1
    rw [hz]
    change (ψ (f (φ.symm z))).1 +
      -((ψ (f (φ.symm z))).1 - firstAxis n (firstCoord n (ψ (f (φ.symm z))).1)) = firstAxis n z.1
    rw [hz']
    abel

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- In a chart the boundary points are the points with first coordinate zero. -/
theorem isBoundaryPoint_iff_chart_apply_zero {φ : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M) {y : M} (hy : y ∈ φ.source) :
    (𝓡∂ n).IsBoundaryPoint y ↔ (φ y).1 0 = 0 :=
  ((isLocalDiffeomorphAt_chart hφ hy).isBoundaryPoint_iff (by simp)).trans
    (mem_boundary_euclideanHalfSpace_iff _)

/-- The first coordinate of a chart, cut off outside the chart. -/
theorem exists_contMDiff_eventually_eq_chart_zero [T2Space M]
    {ψ : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M) {q : M} (hq : q ∈ ψ.source) :
    ∃ h : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ h ∧ (∀ y, 0 ≤ h y) ∧
      (∀ y ∈ (𝓡∂ n).boundary M, h y = 0) ∧ ∀ᶠ y in 𝓝 q, h y = (ψ y).1 0 := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ n) q).mem_iff.1
    (ψ.open_source.mem_nhds hq)
  refine ⟨fun y => χ y * (ψ y).1 0, contMDiff_of_tsupport fun y hy => ?_, fun y =>
    mul_nonneg χ.nonneg (ψ y).2, fun y hy => ?_, ?_⟩
  · exact χ.contMDiffAt.smul ((contMDiffOn_chart_apply hψ 0).contMDiffAt
      (ψ.open_source.mem_nhds (hχ (tsupport_mul_subset_left hy))))
  · by_cases hys : y ∈ ψ.source
    · exact mul_eq_zero_of_right _ ((isBoundaryPoint_iff_chart_apply_zero hψ hys).1 hy)
    · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h => hys (hχ h)) _
  · filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_mul]

/-- The differential of a function that vanishes on the boundary vanishes on the tangent vectors of
the boundary. -/
theorem mfderiv_apply_eq_zero_of_boundary {u : M → ℝ} {q : M}
    (hu : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ) u q) (hub : ∀ y ∈ (𝓡∂ n).boundary M, u y = 0)
    (hq : (𝓡∂ n).IsBoundaryPoint q) {v : EuclideanSpace ℝ (Fin n)} (hv : v 0 = 0) :
    mfderiv (𝓡∂ n) 𝓘(ℝ) u q v = 0 := by
  obtain ⟨ε, hε, p, hp, hpb, rfl, hpv⟩ := exists_boundary_path hq hv
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hp0 : MDifferentiableAt 𝓘(ℝ) (𝓡∂ n) p 0 :=
    (hp.contMDiffAt (isOpen_Ioo.mem_nhds h0)).mdifferentiableAt (by simp)
  have h1 : u ∘ p =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    exact hub _ (hpb t ht)
  have h2 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (u ∘ p) 0 = 0 := h1.mfderiv_eq.trans mfderiv_const
  rw [← hpv]
  exact (DFunLike.congr_fun (mfderiv_comp (0 : ℝ) hu hp0) (1 : ℝ)).symm.trans
    (DFunLike.congr_fun h2 (1 : ℝ))

variable [IsManifold (𝓡∂ 1) ∞ X]

/-! ### Immersions -/

/-- A smooth non-negative function on a one-manifold with non-zero differential at `x`, which
vanishes at the boundary points near `x`, is the coordinate of a chart. -/
theorem exists_chart_halfLineCoord {u : X → ℝ} (hu : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ u)
    (h0 : ∀ p, 0 ≤ u p) {x : X} (hx : mfderiv (𝓡∂ 1) 𝓘(ℝ) u x ≠ 0)
    (hb : ∀ᶠ p in 𝓝 x, (𝓡∂ 1).IsBoundaryPoint p → u p = 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ X, x ∈ φ.source ∧
      ∀ p ∈ φ.source, halfLineCoord (φ p) = u p := by
  set f : X → EuclideanHalfSpace 1 := fun p => halfLineMk (u p)
  have hf : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ f := contMDiff_halfLineMk_comp hu h0
  have hfu : (fun p => halfLineCoord (f p)) = u := funext fun p => halfLineCoord_mk_of_nonneg (h0 p)
  have hne : mfderiv (𝓡∂ 1) (𝓡∂ 1) f x ≠ 0 := fun h => hx (by
    rw [← hfu]
    refine (mfderiv_comp x (contMDiff_halfLineCoord (n := ∞).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))).trans ?_
    rw [h]
    exact ContinuousLinearMap.comp_zero _)
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hf
    (bijective_of_ne_zero hne) (by
      filter_upwards [hb] with p hp hpb
      rw [mem_boundary_euclideanHalfSpace_iff]
      exact (halfLineCoord_mk_of_nonneg (h0 p)).trans (hp hpb))
  refine ⟨Φ.toOpenPartialHomeomorph, Φ.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    Φ.contMDiffOn_toFun Φ.contMDiffOn_invFun, hxΦ, fun p hp => ?_⟩
  exact (congrArg halfLineCoord (hΦ hp).symm).trans (halfLineCoord_mk_of_nonneg (h0 p))

variable [T2Space M]

/-- A curve is an immersion at a point where the first coordinate of a chart has non-zero
derivative along it. -/
theorem isImmersionAtOfComplement_of_mfderiv_ne_zero {f : X → M}
    (hf : ContMDiff (𝓡∂ 1) (𝓡∂ n) ∞ f) {x : X}
    (hb : ∀ᶠ p in 𝓝 x, (𝓡∂ 1).IsBoundaryPoint p → (𝓡∂ n).IsBoundaryPoint (f p))
    {ψ : OpenPartialHomeomorph M (EuclideanHalfSpace n)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M) (hx : f x ∈ ψ.source)
    (hd : mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p => (ψ (f p)).1 0) x ≠ 0) :
    IsImmersionAtOfComplement (firstCoord n).ker (𝓡∂ 1) (𝓡∂ n) ∞ f x := by
  obtain ⟨h, hh, hh0, hhb, hhe⟩ := exists_contMDiff_eventually_eq_chart_zero hψ hx
  have hev : ∀ᶠ p in 𝓝 x, h (f p) = (ψ (f p)).1 0 ∧ f p ∈ ψ.source :=
    hf.continuous.continuousAt.eventually (hhe.and (ψ.open_source.mem_nhds hx))
  have he : h ∘ f =ᶠ[𝓝 x] fun p => (ψ (f p)).1 0 := hev.mono fun p hp => hp.1
  obtain ⟨φ, hφ, hxφ, hφu⟩ := exists_chart_halfLineCoord (hh.comp hf) (fun p => hh0 (f p))
    (he.mfderiv_eq.trans_ne hd) (hb.mono fun p hp hpb => hhb _ (hp hpb))
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 hev
  have hUφ : ∀ p ∈ (φ.restr U).source, p ∈ φ.source ∧ p ∈ U := fun p hp => by
    rwa [φ.restr_source' U hUo] at hp
  refine isImmersionAtOfComplement_of_graph (φ := φ.restr U) (restr_mem_maximalAtlas _ hφ hUo) hψ
    (by rw [φ.restr_source' U hUo]; exact ⟨hxφ, hxU⟩) hf.contMDiffOn
    (fun p hp => (hU (hUφ p hp).2).2) fun p hp => ?_
  refine halfLine_ext ((firstCoord_apply_zero _).trans ?_)
  exact (hU (hUφ p hp).2).1.symm.trans (hφu p (hUφ p hp).1).symm

/-- A curve that is not tangent to the boundary at an end point is an immersion there. -/
theorem isImmersionAtOfComplement_of_transverse {f : X → M}
    (hf : ContMDiff (𝓡∂ 1) (𝓡∂ n) ∞ f) {x : X}
    (hb : ∀ᶠ p in 𝓝 x, (𝓡∂ 1).IsBoundaryPoint p → (𝓡∂ n).IsBoundaryPoint (f p))
    (hx : (𝓡∂ 1).IsBoundaryPoint x) {u : M → ℝ} (hu : ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ u)
    (hub : ∀ y ∈ (𝓡∂ n).boundary M, u y = 0) (hd : mfderiv (𝓡∂ 1) 𝓘(ℝ) (u ∘ f) x ≠ 0) :
    IsImmersionAtOfComplement (firstCoord n).ker (𝓡∂ 1) (𝓡∂ n) ∞ f x := by
  refine isImmersionAtOfComplement_of_mfderiv_ne_zero hf hb
    (IsManifold.chart_mem_maximalAtlas (f x)) (mem_chart_source _ (f x)) fun h0 => hd ?_
  rw [mfderiv_chartAt_apply (hf.mdifferentiableAt (by simp))] at h0
  rw [mfderiv_comp x (hu.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  ext1 v
  exact mfderiv_apply_eq_zero_of_boundary (hu.mdifferentiableAt (by simp)) hub
    (hb.self_of_nhds hx) (DFunLike.congr_fun h0 v)

/-- A curve with non-zero differential is an immersion at an interior point that it maps to the
interior. -/
theorem isImmersionAtOfComplement_of_isInteriorPoint {f : X → M}
    (hf : ContMDiff (𝓡∂ 1) (𝓡∂ n) ∞ f) {x : X} (hx : (𝓡∂ 1).IsInteriorPoint x)
    (hfx : (𝓡∂ n).IsInteriorPoint (f x)) (hd : mfderiv (𝓡∂ 1) (𝓡∂ n) f x ≠ 0) :
    IsImmersionAtOfComplement (firstCoord n).ker (𝓡∂ 1) (𝓡∂ n) ∞ f x := by
  set ψ := chartAt (EuclideanHalfSpace n) (f x)
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M := IsManifold.chart_mem_maximalAtlas (f x)
  have hfψ : f x ∈ ψ.source := mem_chart_source _ (f x)
  obtain ⟨i, hi⟩ : ∃ i, mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p => (ψ (f p)).1 i) x ≠ 0 := by
    by_contra! h
    refine hd ?_
    ext1 v
    refine PiLp.ext fun i => ?_
    have h1 := h i
    rw [mfderiv_chartAt_apply (hf.mdifferentiableAt (by simp))] at h1
    exact DFunLike.congr_fun h1 v
  have h0 : 0 < (ψ (f x)).1 0 := lt_of_le_of_ne (ψ (f x)).2 fun h =>
    ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint _).1 hfx
      ((isBoundaryPoint_iff_chart_apply_zero hψ hfψ).2 h.symm)
  -- exchange the coordinates `0` and `i`, and make the new first coordinate positive
  let R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 i)).toContinuousLinearEquiv
  have hR : ∀ v : EuclideanSpace ℝ (Fin n), R v 0 = v i := fun v => by
    simp [R, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  let c : ℝ := 1 - (ψ (f x)).1 i
  obtain ⟨φ, hφ, hxφ, -, hφe⟩ := exists_chart_affine hψ R (EuclideanSpace.single 0 c) hfψ h0
    (by simp [hR, c])
  refine isImmersionAtOfComplement_of_mfderiv_ne_zero hf ?_ hφ hxφ ?_
  · filter_upwards [((𝓡∂ 1).isOpen_interior (n := ∞) (by simp)).mem_nhds hx] with p hp hpb
    exact absurd hpb (((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).1 hp)
  · have he : (fun p => (φ (f p)).1 0) =ᶠ[𝓝 x] (fun r : ℝ => r + c) ∘ fun p => (ψ (f p)).1 i := by
      filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hxφ)]
        with p hp
      rw [hφe _ hp]
      simp [hR]
    exact fun h => mfderiv_comp_ne_zero ((hasDerivAt_id _).add_const c) one_ne_zero hi
      (he.mfderiv_eq.symm.trans h)

/-- An immersion that meets the boundary in the end points of the curve only is not tangent to the
boundary. -/
theorem exists_transverse_of_isImmersionAtOfComplement {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : X → M} {x : X}
    (h : IsImmersionAtOfComplement F (𝓡∂ 1) (𝓡∂ n) ∞ f x)
    (hb : ∀ᶠ p in 𝓝 x, (𝓡∂ n).IsBoundaryPoint (f p) → (𝓡∂ 1).IsBoundaryPoint p) :
    ∃ u : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ u ∧ (∀ y ∈ (𝓡∂ n).boundary M, u y = 0) ∧
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (u ∘ f) x ≠ 0 := by
  obtain ⟨u, hu, -, hub, hue⟩ := exists_contMDiff_eventually_eq_chart_zero
    h.codChart_mem_maximalAtlas h.mem_codChart_source
  refine ⟨u, hu, hub, ?_⟩
  set φ := h.domChart
  set ψ := h.codChart
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ X := h.domChart_mem_maximalAtlas
  have hxφ : x ∈ φ.source := h.mem_domChart_source
  -- the first coordinate of the target is a multiple of the coordinate of the source
  let c : ℝ := h.equiv (EuclideanSpace.single 0 1, 0) 0
  have hc : ∀ p ∈ φ.source, (ψ (f p)).1 0 = c * (φ p).1 0 := fun p hp => by
    have hps : p ∈ (φ.extend (𝓡∂ 1)).source := by rwa [φ.extend_source]
    have h1 : (ψ (f ((φ.extend (𝓡∂ 1)).symm (φ.extend (𝓡∂ 1) p)))).1 = h.equiv ((φ p).1, 0) :=
      h.writtenInCharts ((φ.extend (𝓡∂ 1)).map_source hps)
    rw [(φ.extend (𝓡∂ 1)).left_inv hps] at h1
    have h2 : ((φ p).1, (0 : F)) = (φ p).1 0 • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0) := by
      refine Prod.ext (PiLp.ext fun i => ?_) (smul_zero _).symm
      rw [Subsingleton.elim i 0]
      simp
    rw [h1, h2, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  have hc0 : c ≠ 0 := fun h0 => by
    obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (hb.and (φ.open_source.mem_nhds hxφ))
    obtain ⟨p, hpU, hp⟩ := ((𝓡∂ 1).dense_interior (M := X)).inter_open_nonempty U hUo ⟨x, hxU⟩
    refine ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint p).1 hp ((hU hpU).1 ?_)
    rw [isBoundaryPoint_iff_chart_apply_zero h.codChart_mem_maximalAtlas
      (h.source_subset_preimage_source (hU hpU).2)]
    exact (hc p (hU hpU).2).trans (by rw [h0, zero_mul])
  have he : u ∘ f =ᶠ[𝓝 x] (fun r : ℝ => c * r) ∘ fun p => (φ p).1 0 := by
    filter_upwards [h.continuousAt.eventually hue, φ.open_source.mem_nhds hxφ] with p hp hpφ
    exact hp.trans (hc p hpφ)
  have hd : mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p => (φ p).1 0) x ≠ 0 := fun h0 => by
    have hφx := isLocalDiffeomorphAt_chart hφ hxφ
    have h1 := (mfderiv_chartAt_apply (hφx.mdifferentiableAt (by simp)) 0).symm.trans h0
    obtain ⟨v, hv⟩ := (hφx.mfderivToContinuousLinearEquiv (by simp)).surjective
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have h2 : mfderiv (𝓡∂ 1) (𝓡∂ 1) φ x v = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      rw [← hφx.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact hv
    have h3 : (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (mfderiv (𝓡∂ 1) (𝓡∂ 1) φ x v) = 0 := DFunLike.congr_fun h1 v
    rw [h2] at h3
    simp at h3
  exact fun h0 => mfderiv_comp_ne_zero ((hasDerivAt_id _).const_mul c) (by simpa using hc0) hd
    (he.mfderiv_eq.symm.trans h0)

/-- **The criterion.**  Let a curve `f` in a manifold with boundary meet the boundary in its end
points only.  It is an immersion exactly when its differential vanishes nowhere and it is not
tangent to the boundary at its end points: some smooth function that vanishes on the boundary has
non-zero derivative along the curve there. -/
theorem isImmersion_iff {f : X → M} (hf : ContMDiff (𝓡∂ 1) (𝓡∂ n) ∞ f)
    (hb : ∀ x, (𝓡∂ n).IsBoundaryPoint (f x) ↔ (𝓡∂ 1).IsBoundaryPoint x) :
    IsImmersion (𝓡∂ 1) (𝓡∂ n) ∞ f ↔ (∀ x, mfderiv (𝓡∂ 1) (𝓡∂ n) f x ≠ 0) ∧
      ∀ x, (𝓡∂ 1).IsBoundaryPoint x → ∃ u : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ u ∧
        (∀ y ∈ (𝓡∂ n).boundary M, u y = 0) ∧ mfderiv (𝓡∂ 1) 𝓘(ℝ) (u ∘ f) x ≠ 0 := by
  constructor
  · rintro ⟨F, _, _, h⟩
    refine ⟨fun x h0 => ?_, fun x _ => exists_transverse_of_isImmersionAtOfComplement (h x)
      (Eventually.of_forall fun p => (hb p).1)⟩
    have hinj := (h x).mfderiv_injective (by simp)
    rw [h0] at hinj
    obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
    exact hw (hinj (a₁ := w) (a₂ := 0) rfl)
  · rintro ⟨hd, ht⟩
    refine ⟨(firstCoord n).ker, inferInstance, inferInstance, fun x => ?_⟩
    by_cases hx : (𝓡∂ 1).IsBoundaryPoint x
    · obtain ⟨u, hu, hub, hud⟩ := ht x hx
      exact isImmersionAtOfComplement_of_transverse hf (Eventually.of_forall fun p => (hb p).2) hx
        hu hub hud
    · exact isImmersionAtOfComplement_of_isInteriorPoint hf
        (((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint x).2 hx)
        (((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint _).2 ((hb x).not.2 hx)) (hd x)

end Checks.NeatCurve
