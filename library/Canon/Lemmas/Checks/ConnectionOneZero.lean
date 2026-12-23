/-
Connections of type (1, 0) on the tangent bundle, as operators and by their symbols.
-/
import Canon.Lemmas.Checks.SmoothFields

/-!
# Connections of type `(1, 0)` as operators

A smooth connection of type `(1, 0)` on the holomorphic tangent bundle `T` of a complex manifold is
an additive operator `∇` from the smooth vector fields to the smooth forms of type `(1, 0)` with
values in `T` such that `∇ (f Y) = ∂f ⊗ Y + f ∇ Y` for smooth functions `f`.  The library gives such
a connection by its symbols, with a condition on them in every chart.  The two are the same.

## Main results

* `Checks.ConnectionOneZero.IsOperatorOneZero`: the connections as operators.
* `Checks.ConnectionOneZero.covariant_inChart`: the covariant derivative in any chart.
* `Checks.ConnectionOneZero.IsOperatorOneZero.existsUnique`: every operator of this kind is the
  covariant derivative of a unique family of symbols.
* `Checks.ConnectionOneZero.isConnectionOneZero_iff`: the families of symbols whose covariant
  derivative is an operator of this kind are those of the library.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Checks.SmoothFields

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.ConnectionOneZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The chain rule for `∂` with a holomorphic map before `f`. -/
theorem dholAt_comp_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : E → V}
    {h : E → E} {w : E} (hh : DifferentiableAt ℂ h w) (hf : DifferentiableAt ℝ f (h w)) (u : E) :
    dholAt (fun y => f (h y)) w u = dholAt f (h w) (fderiv ℂ h w u) := by
  rw [dholAt, fderiv_fun_comp w hf (hh.restrictScalars ℝ), hh.fderiv_restrictScalars ℝ,
    linearPart_comp_right]
  rfl

/-- The product rule for `∂` of the value of a holomorphic family of linear maps. -/
theorem dholAt_clm_apply {J : E → E →L[ℂ] E} {f : E → E} {z : E} (hJ : DifferentiableAt ℂ J z)
    (hf : DifferentiableAt ℝ f z) (u : E) :
    dholAt (fun y => J y (f y)) z u = fderiv ℂ J z u (f z) + J z (dholAt f z u) := by
  have hΨ := (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := E)).hasFDerivAt (J z, f z)
  have h := dholAt_comp_left (Ψ := fun p : (E →L[ℂ] E) × E => p.1 p.2) (f := fun y => (J y, f y))
    hΨ.differentiableAt ((hJ.restrictScalars ℝ).prodMk hf) u
  rw [h, hΨ.fderiv, dholAt_prodMk (hJ.restrictScalars ℝ) hf, dholAt_eq_fderiv hJ, add_comm]
  rfl

/-- The derivative `∂f` along a smooth field is smooth. -/
theorem contDiffOn_dholAt_apply {f g : E → E} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun z => dholAt f z (g z)) s := by
  have h := hf.fderiv_of_isOpen (m := ∞) hs (by simp)
  exact ((h.clm_apply hg).sub ((h.clm_apply (hg.const_smul Complex.I)).const_smul
    Complex.I)).const_smul (2 : ℂ)⁻¹

/-- The value of a smooth family of complex linear maps on a smooth family of vectors. -/
theorem contDiffOn_clm_apply_complex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {T : E → E →L[ℂ] V} {g : E → E} {s : Set E} (hT : ContDiffOn ℝ ∞ T s)
    (hg : ContDiffOn ℝ ∞ g s) : ContDiffOn ℝ ∞ (fun z => T z (g z)) s :=
  ((ContinuousLinearMap.restrictScalarsL ℂ E V ℝ ℝ).contDiff.comp_contDiffOn hT).clm_apply hg

/-- A family of complex linear maps is smooth when its values on a basis are. -/
theorem contDiffAt_of_basis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ E] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ E) {T : E → E →L[ℂ] V}
    {z : E} (h : ∀ i, ContDiffAt ℝ ∞ (fun y => T y (b i)) z) : ContDiffAt ℝ ∞ T z := by
  let c (i) : E →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord i)
  have e : T = fun y => ∑ i, ContinuousLinearMap.smulRightL ℂ E V (c i) (T y (b i)) := by
    ext y v
    have h1 := congrArg (T y) (b.sum_repr v).symm
    simp only [map_sum, map_smul] at h1
    rw [h1, sum_apply]
    rfl
  rw [e]
  exact ContDiffAt.sum fun i _ => ((ContinuousLinearMap.smulRightL ℂ E V (c i)).restrictScalars
    ℝ).contDiff.contDiffAt.comp z (h i)

/-- `∂f` in the chart at the point. -/
theorem linearPart_mfderiv {f : X → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (x : X) :
    linearPart (show E →L[ℝ] ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x) =
      dholAt (fun z => f ((extChartAt 𝓘(ℂ, E) x).symm z)) (extChartAt 𝓘(ℂ, E) x x) := by
  have h := MDifferentiableAt.mfderiv (hf.mdifferentiableAt (x := x) (by simp))
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ] at h
  exact congrArg linearPart h

variable [IsManifold 𝓘(ℂ, E) ω X]

/-- The change of a vector field to another chart. -/
theorem fieldInChart_chartChange (Y : X → E) {a b : X} {z : E}
    (hz : z ∈ chartOverlap (E := E) a b) :
    fieldInChart b Y (chartChange a b z) = chartChangeDeriv a b z (fieldInChart a Y z) := by
  rw [fieldInChart, symm_chartChange hz, fieldInChart, chartChangeDeriv,
    tangentCoordChange_comp
      ⟨⟨mem_extChartAt_source _, (extChartAt 𝓘(ℂ, E) a).map_target hz.1⟩, hz.2⟩]

/-- A vector of the tangent space, from its coordinates in a chart. -/
theorem chartChangeDeriv_fieldInChart (Y : X → E) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) :
    chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z (fieldInChart a Y z) =
      Y ((extChartAt 𝓘(ℂ, E) a).symm z) := by
  have h := (extChartAt 𝓘(ℂ, E) a).map_target hz
  rw [chartChangeDeriv, fieldInChart, tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, h⟩,
    mem_extChartAt_source _⟩, tangentCoordChange_self (mem_extChartAt_source _)]

/-! ### The covariant derivative -/

/-- The covariant derivative of type `(1, 0)` with the symbols `Γ`: at `x`, in the chart at `x`, it
is `u ↦ ∂_u Y + Γ x (u, Y)`. -/
def covariant (Γ : X → E →L[ℂ] E →L[ℂ] E) (Y : X → E) (x : X) : E →L[ℂ] E :=
  dholAt (fieldInChart x Y) (extChartAt 𝓘(ℂ, E) x x) + (Γ x).flip (Y x)

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The covariant derivative in the coordinates of any chart. -/
theorem covariant_inChart (Γ : X → E →L[ℂ] E →L[ℂ] E) {Y : X → E} (hY : IsSmoothField Y) {a : X}
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) (u : E) :
    tangentCoordChange 𝓘(ℂ, E) ((extChartAt 𝓘(ℂ, E) a).symm z) a ((extChartAt 𝓘(ℂ, E) a).symm z)
        (covariant Γ Y ((extChartAt 𝓘(ℂ, E) a).symm z)
          (chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z u)) =
      dholAt (fieldInChart a Y) z u + christoffelInChart Γ a z u (fieldInChart a Y z) := by
  obtain ⟨x, hx⟩ : ∃ x, (extChartAt 𝓘(ℂ, E) a).symm z = x := ⟨_, rfl⟩
  have hax : z ∈ chartOverlap a x := hx ▸ mem_chartOverlap_self hz
  have hxa : x ∈ (extChartAt 𝓘(ℂ, E) a).source := hx ▸ (extChartAt 𝓘(ℂ, E) a).map_target hz
  rw [christoffelInChart_apply, hx]
  have hfx : chartChange a x z = extChartAt 𝓘(ℂ, E) x x := congrArg (extChartAt 𝓘(ℂ, E) x) hx
  have hYx : DifferentiableAt ℝ (fieldInChart x Y) (chartChange a x z) :=
    hfx ▸ hY.differentiableAt (mem_extChartAt_target x)
  have hJ := (contDiffAt_chartDeriv hax).differentiableAt (by simp)
  have h1 : dholAt (fieldInChart x Y) (extChartAt 𝓘(ℂ, E) x x) (chartChangeDeriv a x z u) =
      fderiv ℂ (fderiv ℂ (chartChange a x)) z u (fieldInChart a Y z) +
        chartChangeDeriv a x z (dholAt (fieldInChart a Y) z u) := by
    rw [← hfx, ← fderiv_chartChange hax,
      ← dholAt_comp_right (hasFDerivAt_chartChange hax).differentiableAt hYx]
    have h2 : (fun y => fieldInChart x Y (chartChange a x y)) =ᶠ[𝓝 z]
        fun y => chartChangeDeriv a x y (fieldInChart a Y y) :=
      eventually_of_mem ((isOpen_chartOverlap a x).mem_nhds hax) fun y hy =>
        fieldInChart_chartChange Y hy
    have h3 : fderiv ℂ (fderiv ℂ (chartChange a x)) z = fderiv ℂ (chartChangeDeriv a x) z :=
      EventuallyEq.fderiv_eq (eventually_of_mem ((isOpen_chartOverlap a x).mem_nhds hax)
        fun _ hy => fderiv_chartChange hy)
    rw [h2.dholAt_eq, dholAt_clm_apply hJ (hY.differentiableAt hz), h3, fderiv_chartChange hax]
  have h2 : Y x = chartChangeDeriv a x z (fieldInChart a Y z) := by
    rw [← fieldInChart_chartChange Y hax, hfx, fieldInChart_self]
  have h3 : ∀ v, tangentCoordChange 𝓘(ℂ, E) x a x (chartChangeDeriv a x z v) = v := fun v => by
    rw [chartChangeDeriv, hx, tangentCoordChange_comp ⟨⟨hxa, mem_extChartAt_source x⟩, hxa⟩,
      tangentCoordChange_self hxa]
  rw [covariant, add_apply, h1, ContinuousLinearMap.flip_apply, h2, map_add, map_add, map_add, h3]
  abel

/-! ### Connections as operators -/

/-- A smooth connection of type `(1, 0)` on the holomorphic tangent bundle, as an operator: it takes
smooth vector fields to smooth forms of type `(1, 0)` with values in the tangent bundle, is additive
and satisfies `∇ (f Y) = ∂f ⊗ Y + f ∇ Y` for smooth complex functions `f`. -/
structure IsOperatorOneZero (D : (X → E) → X → E →L[ℂ] E) : Prop where
  smooth : ∀ Y Z, IsSmoothField Y → IsSmoothField Z → IsSmoothField fun x => D Y x (Z x)
  add : ∀ Y Z, IsSmoothField Y → IsSmoothField Z → ∀ x, D (fun x => Y x + Z x) x = D Y x + D Z x
  leibniz : ∀ f : X → ℂ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f → ∀ Y, IsSmoothField Y → ∀ x u,
    D (fun x => f x • Y x) x u =
      linearPart (show E →L[ℝ] ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x) u • Y x + f x • D Y x u

/-- The covariant derivative with smooth symbols is a connection of type `(1, 0)`. -/
theorem isOperatorOneZero_covariant {Γ : X → E →L[ℂ] E →L[ℂ] E} (hΓ : IsConnectionOneZero Γ) :
    IsOperatorOneZero (covariant Γ) where
  smooth Y Z hY hZ := isSmoothField_iff.2 fun a => by
    have hYa := isSmoothField_iff.1 hY a
    have hZa := isSmoothField_iff.1 hZ a
    have hC : ContDiffOn ℝ ∞ (christoffelInChart Γ a) (extChartAt 𝓘(ℂ, E) a).target := hΓ a
    refine ((contDiffOn_dholAt_apply (isOpen_extChartAt_target a) hYa hZa).add (f := fun z =>
      dholAt (fieldInChart a Y) z (fieldInChart a Z z)) (g := fun z => christoffelInChart Γ a z
        (fieldInChart a Z z) (fieldInChart a Y z)) ?_).congr fun z hz => ?_
    · exact contDiffOn_clm_apply_complex (contDiffOn_clm_apply_complex hC hZa) hYa
    · rw [fieldInChart, ← chartChangeDeriv_fieldInChart Z hz, covariant_inChart Γ hY hz]
  add Y Z hY hZ x := by
    have hx := mem_extChartAt_target (I := 𝓘(ℂ, E)) x
    have e : fieldInChart x (fun x => Y x + Z x) =
        fun z => fieldInChart x Y z + fieldInChart x Z z := funext fun z => map_add _ _ _
    ext u
    simp only [covariant, e, add_apply, dholAt_apply,
      fderiv_fun_add (hY.differentiableAt hx) (hZ.differentiableAt hx), map_add,
      ContinuousLinearMap.flip_apply]
    module
  leibniz f hf Y hY x u := by
    have h := hY.differentiableAt (mem_extChartAt_target x)
    have hf' := (((contMDiffOn_iff_comp_symm (a := x)).1 hf.contMDiffOn).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).differentiableAt (by simp)
    have e : fieldInChart x (fun x => f x • Y x) =
        fun z => f ((extChartAt 𝓘(ℂ, E) x).symm z) • fieldInChart x Y z :=
      funext fun z => map_smul _ _ _
    simp only [covariant, linearPart_mfderiv hf, e, add_apply, dholAt_apply, fderiv_fun_smul hf' h,
      map_smul, ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      fieldInChart_self, extChartAt_to_inv]
    module

namespace IsOperatorOneZero

variable {D : (X → E) → X → E →L[ℂ] E} (hD : IsOperatorOneZero D)

include hD

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- Multiplication by a function that is constant near the point. -/
theorem smul_of_eventually_const {f : X → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) {x : X} {c : ℂ}
    (hc : ∀ᶠ y in 𝓝 x, f y = c) {Y : X → E} (hY : IsSmoothField Y) :
    D (fun y => f y • Y y) x = c • D Y x := by
  ext u
  have h1 : (fun z => f ((extChartAt 𝓘(ℂ, E) x).symm z)) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) x x)]
      fun _ => c := by
    have h2 := continuousAt_extChartAt_symm (I := 𝓘(ℂ, E)) x
    rw [ContinuousAt, extChartAt_to_inv] at h2
    exact h2.eventually hc
  rw [hD.leibniz f hf Y hY, linearPart_mfderiv hf, h1.dholAt_eq, hc.self_of_nhds, dholAt_apply]
  simp

/-- The value on a finite sum. -/
theorem sum {ι : Type*} (s : Finset ι) {Y : ι → X → E} (hY : ∀ i, IsSmoothField (Y i)) (x : X) :
    IsSmoothField (fun y => ∑ i ∈ s, Y i y) ∧
      D (fun y => ∑ i ∈ s, Y i y) x = ∑ i ∈ s, D (Y i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : IsSmoothField fun _ : X => (0 : E) := isSmoothField_iff.2 fun a =>
      (contDiffOn_const (c := (0 : E))).congr fun z _ => map_zero _
    refine ⟨by simpa using h, ?_⟩
    have h1 := hD.add _ _ h h x
    simp only [add_zero] at h1
    simpa using h1
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(hY i).add ih.1, by rw [hD.add _ _ (hY i) ih.1, ih.2]⟩

variable [FiniteDimensional ℂ E] [T2Space X]

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- The value at a point depends on the vector field near the point only. -/
theorem congr {Y Z : X → E} (hY : IsSmoothField Y) (hZ : IsSmoothField Z) {x : X}
    (h : ∀ᶠ y in 𝓝 x, Y y = Z y) : D Y x = D Z x := by
  obtain ⟨χ, hχ, h1, hs⟩ := exists_cutOff (E := E) h
  have hχ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ fun y => (χ y : ℂ) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hχ
  have h2 : ∀ᶠ y in 𝓝 x, (χ y : ℂ) = 1 := h1.mono fun y hy => by simp [hy]
  have h3 : (fun y => (χ y : ℂ) • Y y) = fun y => (χ y : ℂ) • Z y := funext fun y => by
    by_cases hy : y ∈ tsupport χ
    · rw [show Y y = Z y from hs hy]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have h4 := hD.smul_of_eventually_const hχ' h2 hY
  rw [h3, hD.smul_of_eventually_const hχ' h2 hZ, one_smul, one_smul] at h4
  exact h4.symm

/-- Every connection of type `(1, 0)` has Christoffel symbols. -/
theorem exists_eq_covariant : ∃ Γ : X → E →L[ℂ] E →L[ℂ] E,
    ∀ Y, IsSmoothField Y → D Y = covariant Γ Y := by
  choose W hW hWx using fun (x : X) (v : E) => exists_field (E := E) (a := x) (x₀ := x)
    (mem_extChartAt_source x) (F := fun _ => v) contDiffOn_const
  let L (x : X) : E →ₗ[ℂ] E →L[ℂ] E :=
    { toFun := fun v => D (W x v) x
      map_add' := fun v w => by
        rw [← hD.add _ _ (hW x v) (hW x w)]
        refine hD.congr (hW _ _) ((hW _ _).add (hW _ _)) ?_
        filter_upwards [hWx x v, hWx x w, hWx x (v + w)] with y h1 h2 h3
        rw [h1, h2, h3, map_add]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← hD.smul_of_eventually_const (f := fun _ => c) contMDiff_const
          (.of_forall fun _ => rfl) (hW x v)]
        refine hD.congr (hW _ _) ((hW _ _).smul contMDiff_const) ?_
        filter_upwards [hWx x v, hWx x (c • v)] with y h1 h2
        rw [h1, h2, map_smul] }
  refine ⟨fun x => (LinearMap.toContinuousLinearMap (L x)).flip, fun Y hY => funext fun x => ?_⟩
  let b := Module.finBasis ℂ E
  let c (i) : E →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord i)
  have hY' := isSmoothField_iff.1 hY x
  choose f hf hfx using fun i => exists_function (E := E) (a := x) (x₀ := x)
    (mem_extChartAt_source x) (F := fun z => c i (fieldInChart x Y z))
    (((c i).restrictScalars ℝ).contDiff.comp_contDiffOn hY')
  have hfW := fun i => (hW x (b i)).smul (hf i)
  have hsum := hD.sum Finset.univ hfW x
  have hWv : ∀ v, W x v x = v := fun v => by
    rw [(hWx x v).self_of_nhds, tangentCoordChange_self (mem_extChartAt_source x)]
  have hb : ∀ v : E, ∑ i, c i v • b i = v := b.sum_repr
  have h1 : ∀ᶠ y in 𝓝 x, Y y = ∑ i, f i y • W x (b i) y := by
    filter_upwards [eventually_all.2 hfx, eventually_all.2 fun i => hWx x (b i),
      (isOpen_extChartAt_source (I := 𝓘(ℂ, E)) x).mem_nhds (mem_extChartAt_source x)]
      with y h2 h3 hy
    have h4 := congrArg (tangentCoordChange 𝓘(ℂ, E) x y y)
      (hb (fieldInChart x Y (extChartAt 𝓘(ℂ, E) x y)))
    simp only [map_sum, map_smul, ← h2, ← h3] at h4
    rw [h4, fieldInChart, (extChartAt 𝓘(ℂ, E) x).left_inv hy,
      tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
      tangentCoordChange_self (I := 𝓘(ℂ, E)) (mem_extChartAt_source y)]
  have h2 : ∀ i, (fun z => f i ((extChartAt 𝓘(ℂ, E) x).symm z)) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) x x)]
      fun z => c i (fieldInChart x Y z) := fun i => by
    have h3 := continuousAt_extChartAt_symm (I := 𝓘(ℂ, E)) x
    rw [ContinuousAt, extChartAt_to_inv] at h3
    filter_upwards [h3.eventually (hfx i),
      (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with z h4 hz
    rw [h4, (extChartAt 𝓘(ℂ, E) x).right_inv hz]
  have h3 : ∀ i u, D (fun y => f i y • W x (b i) y) x u =
      c i (dholAt (fieldInChart x Y) (extChartAt 𝓘(ℂ, E) x x) u) • b i +
        c i (Y x) • L x (b i) u := fun i u => by
    rw [hD.leibniz _ (hf i) _ (hW x (b i)), linearPart_mfderiv (hf i), (h2 i).dholAt_eq, hWv,
      (hfx i).self_of_nhds, fieldInChart_self,
      dholAt_comp_left (c i).differentiableAt (hY.differentiableAt (mem_extChartAt_target x)),
      (c i).fderiv]
    rfl
  ext u
  have h4 := congrArg (fun T : E →L[ℂ] E => T u) (congrArg (L x) (hb (Y x)))
  simp only [map_sum, map_smul, sum_apply, smul_apply] at h4
  rw [hD.congr hY hsum.1 h1, hsum.2, sum_apply, Finset.sum_congr rfl fun i _ => h3 i u,
    Finset.sum_add_distrib, hb, h4]
  rfl

/-- The symbols of a connection of type `(1, 0)` are smooth. -/
theorem isConnectionOneZero {Γ : X → E →L[ℂ] E →L[ℂ] E}
    (hΓ : ∀ Y, IsSmoothField Y → D Y = covariant Γ Y) : IsConnectionOneZero Γ := fun a z hz => by
  refine ContDiffAt.contDiffWithinAt ?_
  have hz' := (extChartAt 𝓘(ℂ, E) a).map_target hz
  let b := Module.finBasis ℂ E
  choose W hW hWx using fun i => exists_field (E := E) hz' (F := fun _ => b i) contDiffOn_const
  have h1 : ∀ᶠ y in 𝓝 z, ∀ i, fieldInChart a (W i) y = b i := by
    refine eventually_all.2 fun i => ?_
    have h2 := (continuousAt_extChartAt_symm'' (I := 𝓘(ℂ, E)) hz).eventually (hWx i)
    filter_upwards [h2, (isOpen_extChartAt_target a).mem_nhds hz] with y h3 hy
    have hy' := (extChartAt 𝓘(ℂ, E) a).map_target hy
    rw [fieldInChart, h3, tangentCoordChange_comp ⟨⟨hy', mem_extChartAt_source _⟩, hy'⟩,
      tangentCoordChange_self hy']
  refine contDiffAt_of_basis b fun i => contDiffAt_of_basis b fun j => ?_
  refine ((isSmoothField_iff.1 (hD.smooth _ _ (hW j) (hW i)) a).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)).congr_of_eventuallyEq ?_
  filter_upwards [h1.eventually_nhds, (isOpen_extChartAt_target a).mem_nhds hz] with y h2 hy
  have h3 : dholAt (fieldInChart a (W j)) y = 0 := by
    have h4 : fieldInChart a (W j) =ᶠ[𝓝 y] fun _ => b j := h2.mono fun _ h => h j
    ext u
    rw [h4.dholAt_eq, dholAt_apply]
    simp
  have h4 := covariant_inChart Γ (hW j) hy (fieldInChart a (W i) y)
  rw [chartChangeDeriv_fieldInChart (W i) hy, h3, h2.self_of_nhds i, h2.self_of_nhds j,
    zero_apply, zero_add] at h4
  rw [fieldInChart, hΓ _ (hW j), h4]

end IsOperatorOneZero

/-- Connections with the same covariant derivative have the same symbols. -/
theorem covariant_injective [FiniteDimensional ℂ E] [T2Space X] {Γ Δ : X → E →L[ℂ] E →L[ℂ] E}
    (h : ∀ Y, IsSmoothField Y → covariant Γ Y = covariant Δ Y) : Γ = Δ := by
  ext x u v
  obtain ⟨W, hW, hWx⟩ := exists_field (E := E) (a := x) (x₀ := x) (mem_extChartAt_source x)
    (F := fun _ => v) contDiffOn_const
  have h1 := congrArg (fun T : E →L[ℂ] E => T u) (congrFun (h W hW) x)
  simp only [covariant, add_apply, ContinuousLinearMap.flip_apply, hWx.self_of_nhds,
    tangentCoordChange_self (mem_extChartAt_source x)] at h1
  exact add_left_cancel h1

/-- Every connection of type `(1, 0)` on the holomorphic tangent bundle is the covariant derivative
of a unique family of symbols as in `Manifold.IsConnectionOneZero`. -/
theorem IsOperatorOneZero.existsUnique [FiniteDimensional ℂ E] [T2Space X]
    {D : (X → E) → X → E →L[ℂ] E} (hD : IsOperatorOneZero D) :
    ∃! Γ : X → E →L[ℂ] E →L[ℂ] E, IsConnectionOneZero Γ ∧
      ∀ Y, IsSmoothField Y → D Y = covariant Γ Y := by
  obtain ⟨Γ, hΓ⟩ := hD.exists_eq_covariant
  exact ⟨Γ, ⟨hD.isConnectionOneZero hΓ, hΓ⟩, fun Δ hΔ =>
    covariant_injective fun Y hY => (hΔ.2 Y hY).symm.trans (hΓ Y hY)⟩

/-- A family of symbols is a connection in the sense of `Manifold.IsConnectionOneZero` exactly when
its covariant derivative is a connection of type `(1, 0)`. -/
theorem isConnectionOneZero_iff [FiniteDimensional ℂ E] [T2Space X]
    {Γ : X → E →L[ℂ] E →L[ℂ] E} : IsConnectionOneZero Γ ↔ IsOperatorOneZero (covariant Γ) :=
  ⟨isOperatorOneZero_covariant, fun h => h.isConnectionOneZero fun _ _ => rfl⟩

end Checks.ConnectionOneZero
