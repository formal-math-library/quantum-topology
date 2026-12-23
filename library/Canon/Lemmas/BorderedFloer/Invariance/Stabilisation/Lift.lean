/-
Lifting changes of structures along a partial diffeomorphism.
-/
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Agreement
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Transfer
import Canon.Lemmas.FloerAnalysis.CONT.Pullback
import Canon.Lemmas.FloerAnalysis.HS.CompositionLimit
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Lifting changes of structures

Let a partial diffeomorphism of the surfaces of two diagrams be holomorphic on a set `V` and let a
cutoff be one on the image of a compact set.  A structure `J` split over `V` is pushed along it
and transferred by the cutoff from a fixed structure on the target to a fixed structure `B` split
over the image of `V`.  The result is split over it, agrees with `J` on the compact set, depends
continuously on `J`, and is `B` where it started.

## Main definitions

* `BorderedFloer.SplitMap`: the partial diffeomorphisms.
* `BorderedFloer.liftStructure`: the lift.

## Main results

* `BorderedFloer.liftStructure_mem`: the lift is a split structure.
* `BorderedFloer.continuous_liftStructure`: it is continuous.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace BorderedFloer

open FloerAnalysis FloerAnalysis.Scaling

/-- A derivative read in the model planes. -/
def derivAt {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
    [ChartedSpace ℂ Y] (f : X → Y) (a : X) : ℂ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f a

/-- The chain rule in the model planes. -/
theorem derivAt_comp {X Y W : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [TopologicalSpace W] [ChartedSpace ℂ W] {g : Y → W} {f : X → Y} {a : X}
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f a))
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f a) :
    derivAt (g ∘ f) a = derivAt g (f a) * derivAt f a :=
  mfderiv_comp a hg hf

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- A diffeomorphism between open sets of two surfaces, preserving orientation and holomorphic
on `V`. -/
structure SplitMap (f : OpenPartialHomeomorph H.Surface H'.Surface) (V : Set H.Surface) : Prop where
  /-- The set lies in the domain. -/
  subset : V ⊆ f.source
  /-- The map is smooth. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source
  /-- So is its inverse. -/
  smooth_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target
  /-- It preserves orientation. -/
  positive : ∀ a ∈ f.source, 0 < (derivAt f a).det
  /-- On the set its derivative commutes with `i`. -/
  mul_I : ∀ a ∈ V, derivAt f a * mulI ℂ = mulI ℂ * derivAt f a

variable {f : OpenPartialHomeomorph H.Surface H'.Surface} {V : Set H.Surface}

namespace SplitMap

/-- The derivative after that of the inverse is the identity. -/
theorem derivAt_mul_symm (hf : SplitMap f V) {b : H'.Surface} (hb : b ∈ f.target) :
    derivAt f (f.symm b) * derivAt f.symm b = 1 := by
  rw [← derivAt_comp
    ((hf.smooth.contMDiffAt (f.open_source.mem_nhds (f.map_target hb))).mdifferentiableAt (by simp))
    ((hf.smooth_symm.contMDiffAt (f.open_target.mem_nhds hb)).mdifferentiableAt (by simp))]
  show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ f.symm) b = _
  rw [Filter.EventuallyEq.mfderiv_eq (f₁ := f ∘ f.symm) (f := id)
    ((f.open_target.eventually_mem hb).mono fun c hc => f.right_inv hc), mfderiv_id]
  rfl

/-- The derivative of the inverse after it is the identity. -/
theorem derivAt_symm_mul (hf : SplitMap f V) {a : H.Surface} (ha : a ∈ f.source) :
    derivAt f.symm (f a) * derivAt f a = 1 := by
  rw [← derivAt_comp
    ((hf.smooth_symm.contMDiffAt (f.open_target.mem_nhds (f.map_source ha))).mdifferentiableAt
      (by simp))
    ((hf.smooth.contMDiffAt (f.open_source.mem_nhds ha)).mdifferentiableAt (by simp))]
  show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f.symm ∘ f) a = _
  rw [Filter.EventuallyEq.mfderiv_eq (f₁ := f.symm ∘ f) (f := id)
    ((f.open_source.eventually_mem ha).mono fun c hc => f.left_inv hc), mfderiv_id]
  rfl

/-- The inverse is such a map on the image of the set. -/
theorem symm (hf : SplitMap f V) : SplitMap (H := H') (H' := H) f.symm (f '' V) where
  subset := by
    rintro _ ⟨a, ha, rfl⟩
    exact f.map_source (hf.subset ha)
  smooth := hf.smooth_symm
  smooth_symm := by simpa using hf.smooth
  positive b hb := by
    have h : (derivAt f (f.symm b)).det * (derivAt f.symm b).det = 1 := by
      show LinearMap.det _ * LinearMap.det _ = 1
      rw [← map_mul]
      exact (congrArg (fun g : ℂ →L[ℝ] ℂ => LinearMap.det (g : ℂ →ₗ[ℝ] ℂ))
        (hf.derivAt_mul_symm hb)).trans (map_one LinearMap.det)
    exact pos_of_mul_pos_right (h ▸ one_pos) (hf.positive _ (f.map_target hb)).le
  mul_I := by
    rintro _ ⟨a, ha, rfl⟩
    have h1 := hf.derivAt_symm_mul (hf.subset ha)
    have h2 := hf.derivAt_mul_symm (f.map_source (hf.subset ha))
    rw [f.left_inv (hf.subset ha)] at h2
    calc derivAt f.symm (f a) * mulI ℂ
        = derivAt f.symm (f a) * mulI ℂ * (derivAt f a * derivAt f.symm (f a)) := by
          rw [h2, mul_one]
      _ = derivAt f.symm (f a) * (mulI ℂ * derivAt f a) * derivAt f.symm (f a) := by noncomm_ring
      _ = (derivAt f.symm (f a) * derivAt f a) * mulI ℂ * derivAt f.symm (f a) := by
          rw [← hf.mul_I a ha]; noncomm_ring
      _ = mulI ℂ * derivAt f.symm (f a) := by rw [h1, one_mul]

end SplitMap

/-- The values of a split structure are positive. -/
theorem isPositiveStructure_of_mem {J : H.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (a : H.Surface) : IsPositiveStructure (modelMap (J s a)) :=
  ⟨ContinuousLinearMap.ext fun v => hJ.1.1 s hs a v, fun v hv => (hJ.2 s hs).1 a v hv⟩

/-- On the set they are multiplication by `i`. -/
theorem eq_mulI_of_mem {J : H.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {a : H.Surface} (ha : a ∈ V) : modelMap (J s a) = mulI ℂ :=
  ContinuousLinearMap.ext fun v => (hJ.2 s hs).2 a ha v

/-- Positive values have positive coefficients. -/
theorem isPositiveStructure_coefficients {J : H.StructureFamily} (x₀ : H.Surface) {q : ℝ × ℂ}
    (hq : q.2 ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).target)
    (hJ : IsPositiveStructure (modelMap (J q.1 ((extChartAt 𝓘(ℝ, ℂ) x₀).symm q.2)))) :
    IsPositiveStructure (coefficients J x₀ q) := by
  obtain ⟨u, hu, hcoef⟩ := exists_chartUnit x₀ hq
  rw [show q = (q.1, q.2) from rfl, hcoef]
  exact hJ.conj u.mul_inv u.inv_mul (det_pos_of_commute u hu)

variable (f) in
/-- The structure pushed along the map. -/
def pushAlong (J : H.StructureFamily) : H'.StructureFamily := fun s b =>
  (derivAt f (f.symm b) * modelMap (J s (f.symm b)) * derivAt f.symm b : ℂ →L[ℝ] ℂ)

/-- The pushed values are positive. -/
theorem SplitMap.isPositiveStructure_push (hf : SplitMap f V) {J : H.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {b : H'.Surface} (hb : b ∈ f.target) :
    IsPositiveStructure (modelMap (pushAlong f J s b)) := by
  have h := hf.symm.derivAt_mul_symm (b := f.symm b) (f.map_target hb)
  have h' : derivAt f.symm b * derivAt f (f.symm b) = 1 := by
    simpa [f.right_inv hb] using h
  exact (isPositiveStructure_of_mem hJ hs (f.symm b)).conj (hf.derivAt_mul_symm hb) h'
    (hf.positive _ (f.map_target hb))

/-- On the image of the set they are multiplication by `i`. -/
theorem SplitMap.push_eq_mulI (hf : SplitMap f V) {J : H.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {b : H'.Surface} (hb : b ∈ f '' V) :
    modelMap (pushAlong f J s b) = mulI ℂ := by
  obtain ⟨a, ha, rfl⟩ := hb
  have h2 := hf.derivAt_mul_symm (f.map_source (hf.subset ha))
  show derivAt f (f.symm (f a)) * modelMap (J s (f.symm (f a))) * derivAt f.symm (f a) = _
  rw [f.left_inv (hf.subset ha)] at h2 ⊢
  rw [eq_mulI_of_mem hJ hs ha, hf.mul_I a ha, mul_assoc, h2, mul_one]

/-- The map read from the chart at `x₁` back to the chart at `x₀`. -/
def chartPull (f : OpenPartialHomeomorph H.Surface H'.Surface) (x₁ : H'.Surface) (x₀ : H.Surface)
    (y : ℂ) : ℂ :=
  extChartAt 𝓘(ℝ, ℂ) x₀ (f.symm ((extChartAt 𝓘(ℝ, ℂ) x₁).symm y))

/-- Its domain. -/
def chartPullDomain (f : OpenPartialHomeomorph H.Surface H'.Surface) (x₁ : H'.Surface)
    (x₀ : H.Surface) : Set ℂ :=
  (extChartAt 𝓘(ℝ, ℂ) x₁).target ∩ (extChartAt 𝓘(ℝ, ℂ) x₁).symm ⁻¹'
    (f.target ∩ f.symm ⁻¹' (extChartAt 𝓘(ℝ, ℂ) x₀).source)

/-- The domain is open. -/
theorem isOpen_chartPullDomain (f : OpenPartialHomeomorph H.Surface H'.Surface) (x₁ : H'.Surface)
    (x₀ : H.Surface) : IsOpen (chartPullDomain f x₁ x₀) :=
  (continuousOn_extChartAt_symm x₁).isOpen_inter_preimage (isOpen_extChartAt_target x₁)
    (f.symm.isOpen_inter_preimage (isOpen_extChartAt_source x₀))

/-- The point that is read has the opposite coordinates in the opposite domain. -/
theorem chartPull_mem {x₁ : H'.Surface} {x₀ : H.Surface} {y : ℂ}
    (hy : y ∈ chartPullDomain f x₁ x₀) :
    (extChartAt 𝓘(ℝ, ℂ) x₀).symm (chartPull f x₁ x₀ y) =
        f.symm ((extChartAt 𝓘(ℝ, ℂ) x₁).symm y) ∧
      chartPull f x₁ x₀ y ∈ chartPullDomain (H := H') (H' := H) f.symm x₀ x₁ := by
  obtain ⟨hy1, hbt, hba⟩ := hy
  have hl := (extChartAt 𝓘(ℝ, ℂ) x₀).left_inv hba
  refine ⟨hl, (extChartAt 𝓘(ℝ, ℂ) x₀).map_source hba, ?_⟩
  show (extChartAt 𝓘(ℝ, ℂ) x₀).symm (chartPull f x₁ x₀ y) ∈
    f.symm.target ∩ f.symm.symm ⁻¹' (extChartAt 𝓘(ℝ, ℂ) x₁).source
  rw [chartPull, hl]
  refine ⟨f.map_target hbt, ?_⟩
  show f (f.symm ((extChartAt 𝓘(ℝ, ℂ) x₁).symm y)) ∈ (extChartAt 𝓘(ℝ, ℂ) x₁).source
  rw [f.right_inv hbt]
  exact (extChartAt 𝓘(ℝ, ℂ) x₁).map_target hy1

/-- It is smooth. -/
theorem contDiffOn_chartPull (hf : SplitMap f V) (x₁ : H'.Surface) (x₀ : H.Surface) :
    ContDiffOn ℝ ∞ (chartPull f x₁ x₀) (chartPullDomain f x₁ x₀) :=
  contMDiffOn_iff_contDiffOn.1 <| (contMDiffOn_extChartAt (x := x₀)).comp
    (hf.smooth_symm.comp ((contMDiffOn_extChartAt_symm x₁).mono inter_subset_left)
      fun _ hy => hy.2.1)
    fun _ hy => by rw [← extChartAt_source 𝓘(ℝ, ℂ)]; exact hy.2.2

/-- Its derivative is that of the inverse map between those of the charts. -/
theorem fderiv_chartPull (hf : SplitMap f V) {x₁ : H'.Surface} {x₀ : H.Surface} {y : ℂ}
    (hy : y ∈ chartPullDomain f x₁ x₀) :
    fderiv ℝ (chartPull f x₁ x₀) y =
      derivAt (extChartAt 𝓘(ℝ, ℂ) x₀) (f.symm ((extChartAt 𝓘(ℝ, ℂ) x₁).symm y)) *
        (derivAt f.symm ((extChartAt 𝓘(ℝ, ℂ) x₁).symm y) *
          derivAt (extChartAt 𝓘(ℝ, ℂ) x₁).symm y) := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 H.Surface := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₁).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₁).contMDiffAt
      ((isOpen_extChartAt_target x₁).mem_nhds hy.1)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm ((extChartAt 𝓘(ℝ, ℂ) x₁).symm y) :=
    (hf.smooth_symm.contMDiffAt (f.open_target.mem_nhds hy.2.1)).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀)
      (f.symm ((extChartAt 𝓘(ℝ, ℂ) x₁).symm y)) :=
    mdifferentiableAt_extChartAt (by rw [← extChartAt_source 𝓘(ℝ, ℂ)]; exact hy.2.2)
  rw [← mfderiv_eq_fderiv]
  show derivAt (extChartAt 𝓘(ℝ, ℂ) x₀ ∘ f.symm ∘ (extChartAt 𝓘(ℝ, ℂ) x₁).symm) y = _
  rw [derivAt_comp (g := extChartAt 𝓘(ℝ, ℂ) x₀) (f := f.symm ∘ (extChartAt 𝓘(ℝ, ℂ) x₁).symm)
    h3 (h2.comp y h1), derivAt_comp h2 h1]
  rfl

/-- **The coefficients of a pushed structure.** -/
theorem coefficients_pushAlong (hf : SplitMap f V) (J : H.StructureFamily) {x₁ : H'.Surface}
    {x₀ : H.Surface} {q : ℝ × ℂ} (hq : q.2 ∈ chartPullDomain f x₁ x₀) :
    coefficients (pushAlong f J) x₁ q =
      fderiv ℝ (chartPull (H := H') (H' := H) f.symm x₀ x₁) (chartPull f x₁ x₀ q.2) *
        coefficients J x₀ (q.1, chartPull f x₁ x₀ q.2) * fderiv ℝ (chartPull f x₁ x₀) q.2 := by
  obtain ⟨hl, hmem⟩ := chartPull_mem hq
  have hbt : (extChartAt 𝓘(ℝ, ℂ) x₁).symm q.2 ∈ f.target := hq.2.1
  rw [fderiv_chartPull hf hq, fderiv_chartPull hf.symm hmem]
  set b := (extChartAt 𝓘(ℝ, ℂ) x₁).symm q.2
  have hval : modelMap (J q.1 (f.symm b)) =
      derivAt (extChartAt 𝓘(ℝ, ℂ) x₀).symm (chartPull f x₁ x₀ q.2) *
        (coefficients J x₀ (q.1, chartPull f x₁ x₀ q.2) *
          derivAt (extChartAt 𝓘(ℝ, ℂ) x₀) (f.symm b)) :=
    PathSpace.apply_eq_coefficients J q.1 hq.2.2
  rw [hl]
  show derivAt (extChartAt 𝓘(ℝ, ℂ) x₁) b *
      (derivAt f (f.symm b) * modelMap (J q.1 (f.symm b)) * derivAt f.symm b *
        derivAt (extChartAt 𝓘(ℝ, ℂ) x₁).symm q.2) =
    derivAt (extChartAt 𝓘(ℝ, ℂ) x₁) (f (f.symm b)) *
      (derivAt f (f.symm b) * derivAt (extChartAt 𝓘(ℝ, ℂ) x₀).symm (chartPull f x₁ x₀ q.2)) *
      coefficients J x₀ (q.1, chartPull f x₁ x₀ q.2) *
      (derivAt (extChartAt 𝓘(ℝ, ℂ) x₀) (f.symm b) *
        (derivAt f.symm b * derivAt (extChartAt 𝓘(ℝ, ℂ) x₁).symm q.2))
  rw [f.right_inv hbt, hval]
  noncomm_ring

/-- The linear map that reads coefficients at the point with coordinates `y`. -/
def chartPullLinear (f : OpenPartialHomeomorph H.Surface H'.Surface) (x₁ : H'.Surface)
    (x₀ : H.Surface) (y : ℂ) : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ
      (fderiv ℝ (chartPull (H := H') (H' := H) f.symm x₀ x₁) (chartPull f x₁ x₀ y))).comp
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip (fderiv ℝ (chartPull f x₁ x₀) y))

/-- It is smooth. -/
theorem contDiffOn_chartPullLinear (hf : SplitMap f V) (x₁ : H'.Surface) (x₀ : H.Surface) :
    ContDiffOn ℝ ∞ (chartPullLinear f x₁ x₀) (chartPullDomain f x₁ x₀) :=
  ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).contDiff.comp_contDiffOn
    (((contDiffOn_chartPull hf.symm x₀ x₁).fderiv_of_isOpen
      (isOpen_chartPullDomain (H := H') (H' := H) f.symm x₀ x₁) (m := ∞) le_rfl).comp
        (contDiffOn_chartPull hf x₁ x₀) fun _ hy => (chartPull_mem hy).2)).clm_comp
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip.contDiff.comp_contDiffOn
      ((contDiffOn_chartPull hf x₁ x₀).fderiv_of_isOpen (isOpen_chartPullDomain f x₁ x₀)
        (m := ∞) le_rfl))

/-- Its values. -/
theorem chartPullLinear_apply (x₁ : H'.Surface) (x₀ : H.Surface) (y : ℂ) (L : ℂ →L[ℝ] ℂ) :
    chartPullLinear f x₁ x₀ y L =
      fderiv ℝ (chartPull (H := H') (H' := H) f.symm x₀ x₁) (chartPull f x₁ x₀ y) * L *
        fderiv ℝ (chartPull f x₁ x₀) y := rfl

/-- The coordinates in the chart at `x₁` of the values of the map. -/
def chartTarget (f : OpenPartialHomeomorph H.Surface H'.Surface) (x₁ : H'.Surface) : Set ℂ :=
  (extChartAt 𝓘(ℝ, ℂ) x₁).target ∩ (extChartAt 𝓘(ℝ, ℂ) x₁).symm ⁻¹' f.target

/-- Structures on the values of the map, split over the image of the set. -/
structure IsTargetStructure (f : OpenPartialHomeomorph H.Surface H'.Surface) (V : Set H.Surface)
    (A : H'.StructureFamily) : Prop where
  /-- They are positive. -/
  positive : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b ∈ f.target, IsPositiveStructure (modelMap (A s b))
  /-- They are smooth. -/
  smooth : ∀ x₁, ContDiffOn ℝ ∞ (coefficients A x₁) (Icc (0 : ℝ) 1 ×ˢ chartTarget f x₁)
  /-- They are split. -/
  split : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b ∈ f '' V, modelMap (A s b) = mulI ℂ

/-- A split structure of the second diagram is such a structure. -/
theorem isTargetStructure_of_mem {B : H'.StructureFamily}
    (hB : (B : EndomorphismPath 𝓘(ℝ, ℂ) H'.Surface) ∈ H'.structuresSplitOver (f '' V)) :
    IsTargetStructure f V B :=
  ⟨fun _ hs b _ => isPositiveStructure_of_mem hB hs b,
    fun x₁ => (contDiffOn_coefficients hB.1.2 x₁).mono (prod_mono Subset.rfl inter_subset_left),
    fun _ hs _ hb => eq_mulI_of_mem hB hs hb⟩

/-- A pushed structure is such a structure. -/
theorem SplitMap.isTargetStructure_push (hf : SplitMap f V) {J : H.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    IsTargetStructure f V (pushAlong f J) := by
  refine ⟨fun s hs b hb => hf.isPositiveStructure_push hJ hs hb, fun x₁ q hq => ?_,
    fun s hs b hb => hf.push_eq_mulI hJ hs hb⟩
  set x₀ := f.symm ((extChartAt 𝓘(ℝ, ℂ) x₁).symm q.2) with hx₀
  set T := chartPullDomain f x₁ x₀
  have hqT : q.2 ∈ T := ⟨hq.2.1, hq.2.2, by simp [hx₀]⟩
  have hsub : T ⊆ chartTarget f x₁ := fun y hy => ⟨hy.1, hy.2.1⟩
  have h : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => chartPullLinear f x₁ x₀ p.2
      (coefficients J x₀ (p.1, chartPull f x₁ x₀ p.2))) (Icc (0 : ℝ) 1 ×ˢ T) :=
    ((contDiffOn_chartPullLinear hf x₁ x₀).comp contDiff_snd.contDiffOn fun p hp => hp.2).clm_apply
      ((contDiffOn_coefficients hJ.1.2 x₀).comp
        (contDiff_fst.contDiffOn.prodMk ((contDiffOn_chartPull hf x₁ x₀).comp
          contDiff_snd.contDiffOn fun p hp => hp.2))
        fun p hp => ⟨hp.1, (chartPull_mem hp.2).2.1⟩)
  have hn : Icc (0 : ℝ) 1 ×ˢ T ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ chartTarget f x₁] q := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (((isOpen_chartPullDomain f x₁ x₀).preimage continuous_snd).mem_nhds hqT)] with p hp hp'
    exact ⟨hp.1, hp'⟩
  refine ((h q ⟨hq.1, hqT⟩).congr (fun p hp => ?_) ?_).mono_of_mem_nhdsWithin hn
  · exact (coefficients_pushAlong hf J hp.2).trans
      (chartPullLinear_apply x₁ x₀ _ _).symm
  · exact (coefficients_pushAlong hf J hqT).trans
      (chartPullLinear_apply x₁ x₀ _ _).symm

/-- A cutoff that is one on the image of `C`, with support among the values of the map. -/
structure IsCutoff (f : OpenPartialHomeomorph H.Surface H'.Surface) (C : Set H.Surface)
    (ρ : H'.Surface → ℝ) : Prop where
  /-- It is smooth. -/
  smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ
  /-- Its values. -/
  mem_Icc : ∀ b, ρ b ∈ Icc (0 : ℝ) 1
  /-- It is one on the image. -/
  one : ∀ b ∈ f '' C, ρ b = 1
  /-- Its support. -/
  support : tsupport ρ ⊆ f.target

/-- Compact sets in the domain have cutoffs. -/
theorem exists_isCutoff {C : Set H.Surface} (hC : IsCompact C) (hCs : C ⊆ f.source) :
    ∃ ρ, IsCutoff f C ρ := by
  have : T2Space H'.Surface := RiemannSurface.toT2Space
  have hK : IsCompact (f '' C) := hC.image_of_continuousOn (f.continuousOn.mono hCs)
  obtain ⟨W, hW, hKW, hWt⟩ := normal_exists_closure_subset hK.isClosed f.open_target
    (fun _ ⟨a, ha, he⟩ => he ▸ f.map_source (hCs ha))
  obtain ⟨ρ, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, ℂ)
    hW.isClosed_compl hK.isClosed (disjoint_left.2 fun b hb hb' => hb (hKW hb'))
  refine ⟨ρ, ρ.contMDiff, h01, h1, (closure_mono fun b hb => ?_).trans hWt⟩
  exact not_not.1 fun h => hb (h0 h)

open Classical in
/-- The structure pushed along and transferred from `A` to `B` by the cutoff; outside `[0, 1]` it
is `B`. -/
def liftStructure (f : OpenPartialHomeomorph H.Surface H'.Surface) (ρ : H'.Surface → ℝ)
    (B A : H'.StructureFamily) (J : H.StructureFamily) : H'.StructureFamily := fun s b =>
  if s ∈ Icc (0 : ℝ) 1 then
    transferStructure (ρ b) (modelMap (B s b)) (modelMap (A s b)) (modelMap (pushAlong f J s b))
  else B s b

/-- Its values on `[0, 1]`. -/
theorem liftStructure_of_mem (f : OpenPartialHomeomorph H.Surface H'.Surface)
    (ρ : H'.Surface → ℝ) (B A : H'.StructureFamily) (J : H.StructureFamily) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {b : H'.Surface} :
    liftStructure f ρ B A J s b =
      transferStructure (ρ b) (modelMap (B s b)) (modelMap (A s b))
        (modelMap (pushAlong f J s b)) :=
  if_pos hs

section Lift

variable {C : Set H.Surface} {ρ : H'.Surface → ℝ} {B A : H'.StructureFamily}
  (hf : SplitMap f V) (hρ : IsCutoff f C ρ)
  (hB : (B : EndomorphismPath 𝓘(ℝ, ℂ) H'.Surface) ∈ H'.structuresSplitOver (f '' V))
  (hA : IsTargetStructure f V A)
include hf hρ hB hA

omit hf hρ hA in
/-- Off the support of the cutoff it is the structure transferred to. -/
theorem liftStructure_of_notMem (J : H.StructureFamily) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {b : H'.Surface} (hb : b ∉ tsupport ρ) :
    modelMap (liftStructure f ρ B A J s b) = modelMap (B s b) := by
  rw [show modelMap (liftStructure f ρ B A J s b) = _ from liftStructure_of_mem _ _ _ _ _ hs,
    image_eq_zero_of_notMem_tsupport hb,
    transferStructure_zero (isPositiveStructure_of_mem hB hs b)]

variable {J : H.StructureFamily}
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include hJ

/-- The values are positive. -/
theorem isPositiveStructure_lift {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (b : H'.Surface) :
    IsPositiveStructure (modelMap (liftStructure f ρ B A J s b)) := by
  by_cases hb : b ∈ tsupport ρ
  · rw [show modelMap (liftStructure f ρ B A J s b) = _ from liftStructure_of_mem _ _ _ _ _ hs]
    exact (isPositiveStructure_of_mem hB hs b).transfer (hA.positive s hs b (hρ.support hb))
      (hf.isPositiveStructure_push hJ hs (hρ.support hb)) (hρ.mem_Icc b)
  · rw [liftStructure_of_notMem hB J hs hb]
    exact isPositiveStructure_of_mem hB hs b

/-- Where the map is defined the coefficients are transferred. -/
theorem coefficients_lift {x₁ : H'.Surface} {x₀ : H.Surface} {q : ℝ × ℂ}
    (hs : q.1 ∈ Icc (0 : ℝ) 1) (hq : q.2 ∈ chartPullDomain f x₁ x₀) :
    coefficients (liftStructure f ρ B A J) x₁ q =
        transferStructure (ρ ((extChartAt 𝓘(ℝ, ℂ) x₁).symm q.2)) (coefficients B x₁ q)
          (coefficients A x₁ q)
          (chartPullLinear f x₁ x₀ q.2 (coefficients J x₀ (q.1, chartPull f x₁ x₀ q.2))) ∧
      (ρ ((extChartAt 𝓘(ℝ, ℂ) x₁).symm q.2), coefficients B x₁ q, coefficients A x₁ q,
          chartPullLinear f x₁ x₀ q.2 (coefficients J x₀ (q.1, chartPull f x₁ x₀ q.2))) ∈
        transferDomain := by
  have hbt : (extChartAt 𝓘(ℝ, ℂ) x₁).symm q.2 ∈ f.target := hq.2.1
  set b := (extChartAt 𝓘(ℝ, ℂ) x₁).symm q.2
  have hPB := isPositiveStructure_of_mem hB hs b
  have hPA := hA.positive _ hs b hbt
  have hPJ := hf.isPositiveStructure_push hJ hs hbt
  rw [chartPullLinear_apply, ← coefficients_pushAlong hf J hq]
  refine ⟨?_, mem_transferDomain (isPositiveStructure_coefficients x₁ hq.1 hPB)
    (isPositiveStructure_coefficients x₁ hq.1 hPA) (isPositiveStructure_coefficients x₁ hq.1 hPJ)
    (hρ.mem_Icc b)⟩
  obtain ⟨u, hu, hcoef⟩ := exists_chartUnit x₁ hq.1
  rw [show q = (q.1, q.2) from rfl, hcoef, hcoef, hcoef, hcoef,
    transferStructure_conj u hu hPB hPA hPJ (hρ.mem_Icc b)]
  rw [show modelMap (liftStructure f ρ B A J q.1 b) = _ from liftStructure_of_mem _ _ _ _ _ hs]

omit hJ in
/-- The data of the transfer in the chart at `x₁`. -/
theorem contDiffOn_liftData (x₁ : H'.Surface) (x₀ : H.Surface) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => (ρ ((extChartAt 𝓘(ℝ, ℂ) x₁).symm q.2), coefficients B x₁ q,
      coefficients A x₁ q, chartPullLinear f x₁ x₀ q.2))
      (Icc (0 : ℝ) 1 ×ˢ chartPullDomain f x₁ x₀) := by
  have hr : ContDiffOn ℝ ∞ (fun y : ℂ => ρ ((extChartAt 𝓘(ℝ, ℂ) x₁).symm y))
      (extChartAt 𝓘(ℝ, ℂ) x₁).target :=
    contMDiffOn_iff_contDiffOn.1 (hρ.smooth.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₁))
  exact (hr.comp contDiff_snd.contDiffOn fun q hq => hq.2.1).prodMk
    (((contDiffOn_coefficients hB.1.2 x₁).mono fun q hq => ⟨hq.1, hq.2.1⟩).prodMk
      (((hA.smooth x₁).mono fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩).prodMk
        ((contDiffOn_chartPullLinear hf x₁ x₀).comp contDiff_snd.contDiffOn fun q hq => hq.2)))

omit hf hρ hB hA hJ in
/-- The transfer applied to data and coefficients. -/
theorem contDiffOn_transferData : ContDiffOn ℝ ∞
    (fun p : (ℝ × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) × ((ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ))) ×
        (ℂ →L[ℝ] ℂ) =>
      transferStructure p.1.1 p.1.2.1 p.1.2.2.1 (p.1.2.2.2 p.2))
    {p | (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2 p.2) ∈ transferDomain} := fun p hp =>
  (ContDiffAt.comp p (contDiffAt_transferStructure hp)
    ((contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk (contDiff_fst.snd.snd.fst.prodMk
      (contDiff_fst.snd.snd.snd.clm_apply contDiff_snd)))).contDiffAt)).contDiffWithinAt

omit hf hA hJ in
/-- Near a point of the chart the lift has the coefficients of the structure transferred to or
those of the transfer. -/
theorem liftStructure_cases (x₁ : H'.Surface) {y : ℂ} (hy : y ∈ (extChartAt 𝓘(ℝ, ℂ) x₁).target) :
    (∃ U : Set ℂ, IsOpen U ∧ y ∈ U ∧ U ⊆ (extChartAt 𝓘(ℝ, ℂ) x₁).target ∧
      ∀ J : H.StructureFamily,
        EqOn (coefficients (liftStructure f ρ B A J) x₁) (coefficients B x₁)
          (Icc (0 : ℝ) 1 ×ˢ U)) ∨
      ∃ x₀, y ∈ chartPullDomain f x₁ x₀ := by
  by_cases hb : (extChartAt 𝓘(ℝ, ℂ) x₁).symm y ∈ tsupport ρ
  · exact Or.inr ⟨f.symm ((extChartAt 𝓘(ℝ, ℂ) x₁).symm y), hy, hρ.support hb, by simp⟩
  · refine Or.inl ⟨_, (continuousOn_extChartAt_symm x₁).isOpen_inter_preimage
      (isOpen_extChartAt_target x₁) (isClosed_tsupport ρ).isOpen_compl, ⟨hy, hb⟩,
      inter_subset_left, fun J q hq => ?_⟩
    obtain ⟨u, -, hcoef⟩ := exists_chartUnit x₁ hq.2.1
    rw [show q = (q.1, q.2) from rfl, hcoef, hcoef,
      liftStructure_of_notMem hB J hq.1 hq.2.2]

/-- **The lift is a split structure.** -/
theorem liftStructure_mem :
    (liftStructure f ρ B A J : EndomorphismPath 𝓘(ℝ, ℂ) H'.Surface) ∈
      H'.structuresSplitOver (f '' V) := by
  refine ⟨isAlmostComplexPath_iff_contDiffOn_coefficients.2
    ⟨fun s hs b v => ContinuousLinearMap.ext_iff.1
      (isPositiveStructure_lift hf hρ hB hA hJ hs b).1 v, fun x₁ q hq => ?_⟩,
    fun s hs => ⟨(fun b v hv => (isPositiveStructure_lift hf hρ hB hA hJ hs b).2 v hv),
      fun b hb v => ?_⟩⟩
  · rcases liftStructure_cases hρ hB x₁ hq.2 with ⟨U, hU, hqU, hUs, heq⟩ | ⟨x₀, hqT⟩
    · have hn : Icc (0 : ℝ) 1 ×ˢ U ∈ 𝓝[PathSpace.chartDomain ℂ x₁] q := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds ((hU.preimage continuous_snd).mem_nhds hqU)] with p hp hp'
        exact ⟨hp.1, hp'⟩
      exact (((contDiffOn_coefficients hB.1.2 x₁).mono (prod_mono Subset.rfl hUs)).congr
        (heq J) q ⟨hq.1, hqU⟩).mono_of_mem_nhdsWithin hn
    · set T := chartPullDomain f x₁ x₀
      have hn : Icc (0 : ℝ) 1 ×ˢ T ∈ 𝓝[PathSpace.chartDomain ℂ x₁] q := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (((isOpen_chartPullDomain f x₁ x₀).preimage continuous_snd).mem_nhds hqT)] with p hp hp'
        exact ⟨hp.1, hp'⟩
      have h := contDiffOn_transferData.comp
        ((contDiffOn_liftData hf hρ hB hA x₁ x₀).prodMk
          ((contDiffOn_coefficients hJ.1.2 x₀).comp
            (contDiff_fst.contDiffOn.prodMk ((contDiffOn_chartPull hf x₁ x₀).comp
              contDiff_snd.contDiffOn fun p hp => hp.2))
            fun p hp => ⟨hp.1, (chartPull_mem hp.2).2.1⟩))
        fun p hp => (coefficients_lift hf hρ hB hA hJ hp.1 hp.2).2
      exact ((h.congr fun p hp => (coefficients_lift hf hρ hB hA hJ hp.1 hp.2).1)
        q ⟨hq.1, hqT⟩).mono_of_mem_nhdsWithin hn
  · intro w
    have hbt : b ∈ f.target := hf.symm.subset hb
    show modelMap (liftStructure f ρ B A J s b) v = Complex.I * v
    rw [show modelMap (liftStructure f ρ B A J s b) = _ from liftStructure_of_mem _ _ _ _ _ hs,
      hA.split s hs b hb, hf.push_eq_mulI hJ hs hb,
      transferStructure_self (isPositiveStructure_of_mem hB hs b) isPositiveStructure_mulI,
      eq_mulI_of_mem hB hs hb]
    rfl

omit hB in
/-- It agrees with the given structure where the cutoff is one and the fixed structures agree. -/
theorem structuresAgreeOn_lift (hCs : C ⊆ f.source)
    (hAB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b ∈ f '' C, modelMap (A s b) = modelMap (B s b)) :
    StructuresAgreeOn f C J (liftStructure f ρ B A J) := by
  intro s hs a ha v
  have hbt := f.map_source (hCs ha)
  have hb := mem_image_of_mem f ha
  have hlift : modelMap (liftStructure f ρ B A J s (f a)) =
      modelMap (pushAlong f J s (f a)) := by
    rw [show modelMap (liftStructure f ρ B A J s (f a)) = _ from
      liftStructure_of_mem _ _ _ _ _ hs, hρ.one _ hb, ← hAB s hs _ hb,
      transferStructure_one (hA.positive s hs _ hbt) (hf.isPositiveStructure_push hJ hs hbt)]
  refine Eq.trans ?_ (ContinuousLinearMap.ext_iff.1 hlift.symm _)
  show derivAt f a (modelMap (J s a) v) =
    (derivAt f (f.symm (f a)) * modelMap (J s (f.symm (f a))) * derivAt f.symm (f a))
      (derivAt f a v)
  rw [f.left_inv (hCs ha)]
  exact congrArg (fun w => derivAt f a (modelMap (J s a) w))
    (ContinuousLinearMap.ext_iff.1 (hf.derivAt_symm_mul (hCs ha)) v).symm

end Lift

/-- The derivatives within the chart domain near a point are those within a smaller one. -/
theorem tendsto_iteratedFDerivWithin_restrict {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ι : Type*} {l : Filter ι} {W U : Set ℂ} (hU : IsOpen U) (hUW : U ⊆ W) {x : ℝ × ℂ}
    (hx : x.1 ∈ Icc (0 : ℝ) 1) (hxU : x.2 ∈ U) {F F' : ι → ℝ × ℂ → G} {F₀ F₀' : ℝ × ℂ → G}
    (hF : ∀ i, EqOn (F i) (F' i) (Icc (0 : ℝ) 1 ×ˢ U))
    (hF₀ : EqOn F₀ F₀' (Icc (0 : ℝ) 1 ×ˢ U)) (j : ℕ)
    (h : Tendsto (fun p : ι × (ℝ × ℂ) =>
        iteratedFDerivWithin ℝ j (F' p.1) (Icc (0 : ℝ) 1 ×ˢ U) p.2)
      (l ×ˢ 𝓝[Icc (0 : ℝ) 1 ×ˢ U] x)
      (𝓝 (iteratedFDerivWithin ℝ j F₀' (Icc (0 : ℝ) 1 ×ˢ U) x))) :
    Tendsto (fun p : ι × (ℝ × ℂ) =>
        iteratedFDerivWithin ℝ j (F p.1) (Icc (0 : ℝ) 1 ×ˢ W) p.2)
      (l ×ˢ 𝓝[Icc (0 : ℝ) 1 ×ˢ W] x)
      (𝓝 (iteratedFDerivWithin ℝ j F₀ (Icc (0 : ℝ) 1 ×ˢ W) x)) := by
  have hle : 𝓝[Icc (0 : ℝ) 1 ×ˢ W] x ≤ 𝓝[Icc (0 : ℝ) 1 ×ˢ U] x := by
    refine le_of_eq_of_le (nhdsWithin_inter_of_mem ?_).symm
      (nhdsWithin_mono x (s := univ ×ˢ U ∩ Icc (0 : ℝ) 1 ×ˢ W)
        fun p hp => ⟨hp.2.1, hp.1.2⟩)
    exact nhdsWithin_le_nhds ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hxU⟩)
  rw [← iteratedFDerivWithin_Icc_prod_of_subset hU hUW F₀ j hxU,
    iteratedFDerivWithin_congr hF₀ (⟨hx, hxU⟩ : x ∈ Icc (0 : ℝ) 1 ×ˢ U)]
  refine (h.mono_left (Filter.prod_mono le_rfl hle)).congr' ?_
  filter_upwards [tendsto_snd.eventually (hle self_mem_nhdsWithin)] with p hp
  rw [← iteratedFDerivWithin_Icc_prod_of_subset hU hUW (F p.1) j hp.2,
    iteratedFDerivWithin_congr (hF p.1) hp]

set_option maxSynthPendingDepth 3 in
/-- The derivatives of the coefficients of the lifts converge at a point of the chart over which
the map is defined. -/
theorem tendsto_coefficients_lift (hf : SplitMap f V) {C : Set H.Surface} {ρ : H'.Surface → ℝ}
    (hρ : IsCutoff f C ρ) {B A : H'.StructureFamily}
    (hB : (B : EndomorphismPath 𝓘(ℝ, ℂ) H'.Surface) ∈ H'.structuresSplitOver (f '' V))
    (hA : IsTargetStructure f V A) (J₀ : H.structuresSplitOver V) {x₁ : H'.Surface}
    {x₀ : H.Surface} {x : ℝ × ℂ} (hxs : x ∈ Icc (0 : ℝ) 1 ×ˢ chartPullDomain f x₁ x₀) (j : ℕ) :
    Tendsto (fun p : H.structuresSplitOver V × (ℝ × ℂ) =>
        iteratedFDerivWithin ℝ j (coefficients (liftStructure f ρ B A p.1.1) x₁)
          (PathSpace.chartDomain ℂ x₁) p.2)
      (𝓝 J₀ ×ˢ 𝓝[PathSpace.chartDomain ℂ x₁] x)
      (𝓝 (iteratedFDerivWithin ℝ j (coefficients (liftStructure f ρ B A J₀.1) x₁)
        (PathSpace.chartDomain ℂ x₁) x)) := by
  have huI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  set T := chartPullDomain f x₁ x₀
  have hT : IsOpen T := isOpen_chartPullDomain f x₁ x₀
  set s := Icc (0 : ℝ) 1 ×ˢ T
  have hus : UniqueDiffOn ℝ s := huI.prod hT.uniqueDiffOn
  have hut : UniqueDiffOn ℝ (PathSpace.chartDomain ℂ x₀) :=
    huI.prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  set h : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, chartPull f x₁ x₀ q.2)
  have hh : ContDiffOn ℝ ∞ h s := contDiff_fst.contDiffOn.prodMk
    ((contDiffOn_chartPull hf x₁ x₀).comp contDiff_snd.contDiffOn fun q hq => hq.2)
  have hhm : MapsTo h s (PathSpace.chartDomain ℂ x₀) := fun q hq =>
    ⟨hq.1, (chartPull_mem hq.2).2.1⟩
  have hJs : ∀ J : H.structuresSplitOver V,
      ContDiffOn ℝ ∞ (coefficients J.1 x₀) (PathSpace.chartDomain ℂ x₀) :=
    fun J => contDiffOn_coefficients J.2.1.2 x₀
  have hJl : ∀ i : ℕ, Tendsto (fun p : H.structuresSplitOver V × (ℝ × ℂ) =>
      iteratedFDerivWithin ℝ i (coefficients p.1.1 x₀) (PathSpace.chartDomain ℂ x₀) p.2)
      (𝓝 J₀ ×ˢ 𝓝[PathSpace.chartDomain ℂ x₀] h x)
      (𝓝 (iteratedFDerivWithin ℝ i (coefficients J₀.1 x₀)
        (PathSpace.chartDomain ℂ x₀) (h x))) := by
    intro i
    obtain ⟨r, hr, hrT⟩ := nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target x₀).mem_nhds (hhm hxs).2)
    have hKn : Icc (0 : ℝ) 1 ×ˢ closedBall (h x).2 r ∈ 𝓝[PathSpace.chartDomain ℂ x₀] h x := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hr))] with p hp hp'
      exact ⟨hp.1, hp'⟩
    exact tendsto_prod_nhdsWithin_of_tendstoUniformlyOn hKn
      (((hJs J₀).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hut) _ (hhm hxs))
      (PathSpace.tendsto_nhds_iff.1 continuous_subtype_val.continuousAt x₀ i _
        (isCompact_Icc.prod (isCompact_closedBall _ _)) (prod_mono Subset.rfl hrT))
  have hcl := tendsto_iteratedFDerivWithin_comp hus hut (fun _ : H.structuresSplitOver V => hh)
    hh hJs (hJs J₀) (fun _ => hhm) hhm hxs
    (fun i => tendsto_iteratedFDerivWithin_self hus hh hxs i) hJl
  have hd := contDiffOn_liftData hf hρ hB hA x₁ x₀
  have hcs : ∀ J : H.structuresSplitOver V, ContDiffOn ℝ ∞ (coefficients J.1 x₀ ∘ h) s :=
    fun J => (hJs J).comp hh hhm
  have hpl := fun i => tendsto_iteratedFDerivWithin_prodMk (j := i) hus
    (fun _ : H.structuresSplitOver V => hd) hd hcs (hcs J₀) hxs
    (tendsto_iteratedFDerivWithin_self hus hd hxs i) (hcl i)
  set O := {p : (ℝ × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) × ((ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ))) ×
        (ℂ →L[ℝ] ℂ) |
      (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2 p.2) ∈ transferDomain}
  have hO : IsOpen O := isOpen_transferDomain.preimage
    (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk (continuous_fst.snd.snd.fst.prodMk
      (continuous_fst.snd.snd.snd.clm_apply continuous_snd))))
  have hm : ∀ J : H.structuresSplitOver V, MapsTo (fun q : ℝ × ℂ =>
      ((ρ ((extChartAt 𝓘(ℝ, ℂ) x₁).symm q.2), coefficients B x₁ q, coefficients A x₁ q,
        chartPullLinear f x₁ x₀ q.2), (coefficients J.1 x₀ ∘ h) q)) s O :=
    fun J q hq => (coefficients_lift hf hρ hB hA J.2 hq.1 hq.2).2
  set g := fun p : (ℝ × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) × ((ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ))) ×
      (ℂ →L[ℝ] ℂ) => transferStructure p.1.1 p.1.2.1 p.1.2.2.1 (p.1.2.2.2 p.2)
  have hg : ContDiffOn ℝ ∞ g O := contDiffOn_transferData
  set d := fun q : ℝ × ℂ => (ρ ((extChartAt 𝓘(ℝ, ℂ) x₁).symm q.2), coefficients B x₁ q,
    coefficients A x₁ q, chartPullLinear f x₁ x₀ q.2)
  set Φ := fun (J : H.structuresSplitOver V) (q : ℝ × ℂ) => (d q, (coefficients J.1 x₀ ∘ h) q)
  have heq : ∀ J : H.structuresSplitOver V,
      EqOn (coefficients (liftStructure f ρ B A J.1) x₁) (g ∘ Φ J) s :=
    fun J q hq => (coefficients_lift hf hρ hB hA J.2 hq.1 hq.2).1
  have huO : UniqueDiffOn ℝ O := hO.uniqueDiffOn
  have hgs := fun i => tendsto_iteratedFDerivWithin_self (ι := H.structuresSplitOver V)
    (l := 𝓝 J₀) (f₀ := g) huO hg (hm J₀ hxs) i
  have hgl : Tendsto (fun p : H.structuresSplitOver V × (ℝ × ℂ) =>
      iteratedFDerivWithin ℝ j (g ∘ Φ p.1) s p.2) (𝓝 J₀ ×ˢ 𝓝[s] x)
      (𝓝 (iteratedFDerivWithin ℝ j (g ∘ Φ J₀) s x)) :=
    tendsto_iteratedFDerivWithin_comp (f := Φ) (f₀ := Φ J₀) (g := fun _ => g) (g₀ := g) hus
      huO (fun J => hd.prodMk (hcs J)) (hd.prodMk (hcs J₀)) (fun _ => hg) hg hm (hm J₀) hxs hpl
      hgs j
  exact tendsto_iteratedFDerivWithin_restrict
    (F := fun J : H.structuresSplitOver V => coefficients (liftStructure f ρ B A J.1) x₁)
    (F' := fun J => g ∘ Φ J) (F₀' := g ∘ Φ J₀) hT inter_subset_left hxs.1 hxs.2 heq (heq J₀) j hgl

/-- **The lift is continuous.** -/
theorem continuous_liftStructure (hf : SplitMap f V) {C : Set H.Surface} {ρ : H'.Surface → ℝ}
    (hρ : IsCutoff f C ρ) {B A : H'.StructureFamily}
    (hB : (B : EndomorphismPath 𝓘(ℝ, ℂ) H'.Surface) ∈ H'.structuresSplitOver (f '' V))
    (hA : IsTargetStructure f V A) :
    Continuous fun J : H.structuresSplitOver V =>
      (⟨liftStructure f ρ B A J.1, liftStructure_mem hf hρ hB hA J.2⟩ :
        H'.structuresSplitOver (f '' V)) := by
  refine continuous_iff_continuousAt.2 fun J₀ => tendsto_subtype_rng.2
    (PathSpace.tendsto_nhds_iff.2 fun x₁ j K hK hKs => ?_)
  have huI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hu : UniqueDiffOn ℝ (PathSpace.chartDomain ℂ x₁) :=
    huI.prod (isOpen_extChartAt_target x₁).uniqueDiffOn
  refine tendstoUniformlyOn_of_tendsto_prod_nhdsWithin hK hKs
    ((contDiffOn_coefficients (liftStructure_mem hf hρ hB hA J₀.2).1.2
      x₁).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hu) fun x hxK => ?_
  obtain ⟨hx1, hx2⟩ := hKs hxK
  rcases liftStructure_cases hρ hB x₁ hx2 with ⟨U, hU, hxU, hUs, heq⟩ | ⟨x₀, hxT⟩
  · exact tendsto_iteratedFDerivWithin_restrict
      (F := fun J : H.structuresSplitOver V => coefficients (liftStructure f ρ B A J.1) x₁)
      (F' := fun _ => coefficients B x₁) hU hUs hx1 hxU (fun J => heq J.1) (heq J₀.1) j
      (tendsto_iteratedFDerivWithin_self (huI.prod hU.uniqueDiffOn)
        ((contDiffOn_coefficients hB.1.2 x₁).mono (prod_mono Subset.rfl hUs)) ⟨hx1, hxU⟩ j)
  · exact tendsto_coefficients_lift hf hρ hB hA J₀ ⟨hx1, hxT⟩ j

end BorderedFloer
