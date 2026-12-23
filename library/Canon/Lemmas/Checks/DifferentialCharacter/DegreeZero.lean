/-
Differential characters of degree zero are smooth functions to the circle.
-/
import Canon.Lemmas.Checks.DifferentialCharacter.Curvature
import Canon.Lemmas.Checks.OneFormIntegral

/-!
# Differential characters of degree zero

A character of degree zero is a function on the points with values in `ℝ / ℤ`.  It is a differential
character exactly when it is smooth as a function to the circle, and its curvature is the angular
form of that function.

## Main results

* `Checks.DifferentialCharacter.isIntegral_toFun`: the curvature.
* `Checks.DifferentialCharacter.mem_zero_iff`: the characters are the smooth functions.
* `Checks.DifferentialCharacter.existsUnique_toFun`: one character for every function.
-/

open CategoryTheory MeasureTheory Set Filter
open scoped Manifold ContDiff Topology Real

universe u

noncomputable section

namespace Checks.DifferentialCharacter

open Manifold FibredForm

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The integral of a one-form over the simplex of a smooth curve. -/
theorem integral_curve {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (Ω : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    ((SmoothSimplex.standard 1).map (hc.comp (contDiff_apply ℝ ℝ (0 : Fin 1)).contMDiff)).integral
      I Ω = ∫ t in (0 : ℝ)..1, speed I Ω c t := by
  have h1 := chainIntegral_standard (k := 1)
    (pullback 𝓘(ℝ, Fin 1 → ℝ) I (c ∘ fun x : Fin 1 → ℝ => x 0) Ω)
  rw [chainIntegral_single, Int.cast_one, one_mul] at h1
  rw [SmoothSimplex.integral_map, h1]
  refine (AffineSimplex.setIntegral_fin_one _).trans (intervalIntegral.integral_congr fun t _ => ?_)
  let p : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  have h2 : mfderiv 𝓘(ℝ, Fin 1 → ℝ) I (c ∘ p) (fun _ => t) = (mfderiv 𝓘(ℝ) I c t).comp p := by
    rw [mfderiv_comp (fun _ => t) (hc.mdifferentiableAt (by simp))
      p.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, p.fderiv]
    rfl
  refine congrArg (Ω (c t)) (funext fun l => ?_)
  rw [Subsingleton.elim l 0]
  exact (congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] E => L (Pi.single 0 1)) h2).trans
    (congrArg (mfderiv 𝓘(ℝ) I c t) (Pi.single_eq_same (M := fun _ : Fin 1 => ℝ) 0 1))

variable [IsManifold I ∞ M]

/-- Near every point a point is joined to it by a short smooth curve. -/
theorem eventually_exists_curve (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ c : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ c ∧ c 0 = x ∧ c 1 = y ∧ ∀ t, c t ∈ U := by
  set e := extChartAt I x with he
  have h1 : e.target ∩ e.symm ⁻¹' U ∈ 𝓝[range I] e x := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
    refine (continuousAt_extChartAt_symm x).continuousWithinAt.preimage_mem_nhdsWithin ?_
    rwa [extChartAt_to_inv]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    (continuousAt_extChartAt (I := I) x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)]
    with y hy hy'
  have hc : Convex ℝ (Metric.ball (e x) r ∩ range I) := (convex_ball _ _).inter I.convex_range
  let s : ℝ → E := fun t => e x + Real.smoothTransition t • (e y - e x)
  have hs : ContDiff ℝ ∞ s :=
    contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  have hst : ∀ t, s t ∈ e.target ∩ e.symm ⁻¹' U := fun t => hball
    (hc.add_smul_sub_mem ⟨Metric.mem_ball_self hr, mem_range_self _⟩ ⟨hy', mem_range_self _⟩
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩)
  refine ⟨e.symm ∘ s, (contMDiffOn_extChartAt_symm x).comp_contMDiff hs.contMDiff
    fun t => (hst t).1, ?_, ?_, fun t => (hst t).2⟩
  · simp [s, e]
  · simp [s, e.left_inv hy]

/-- The point `x` as a cycle. -/
def pointCycle (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (x : M) :
    ((smoothSingularChainComplex I M).cycles 0 : ModuleCat.{u} ℤ) :=
  (smoothSingularChainComplex.exists_iCycles_eq_zero I M
    (Finsupp.single (SmoothSimplex.const I M 0 x) 1)).choose

/-- The chain of a point. -/
theorem iCycles_pointCycle (x : M) : ((smoothSingularChainComplex I M).iCycles 0).hom
    (pointCycle I x) = Finsupp.single (SmoothSimplex.const I M 0 x) 1 :=
  (smoothSingularChainComplex.exists_iCycles_eq_zero I M
    (Finsupp.single (SmoothSimplex.const I M 0 x) 1)).choose_spec

/-- The boundary of a path is its end less its start. -/
theorem toCycles_single (σ : SmoothSimplex I M 1) :
    ((smoothSingularChainComplex I M).toCycles 1 0).hom (Finsupp.single σ 1) =
      pointCycle I (σ.1 (stdSimplex.vertex 1)) - pointCycle I (σ.1 (stdSimplex.vertex 0)) :=
  smoothSingularChainComplex.iCycles_injective I M 0 (by
    rw [smoothSingularChainComplex.iCycles_toCycles, map_sub, iCycles_pointCycle,
      iCycles_pointCycle]
    exact smoothSingularChainComplex.d_hom_single_one I M σ)

omit [IsManifold I ∞ M] in
/-- The end of the simplex of a curve. -/
theorem vertex_one {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I ∞ c) :
    ((SmoothSimplex.standard 1).map (hc.comp (contDiff_apply ℝ ℝ (0 : Fin 1)).contMDiff)).1
      (stdSimplex.vertex 1) = c 1 :=
  congrArg c (Pi.single_eq_same (M := fun _ : Fin 2 => ℝ) 1 1)

omit [IsManifold I ∞ M] in
/-- The start of the simplex of a curve. -/
theorem vertex_zero {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I ∞ c) :
    ((SmoothSimplex.standard 1).map (hc.comp (contDiff_apply ℝ ℝ (0 : Fin 1)).contMDiff)).1
      (stdSimplex.vertex 0) = c 0 :=
  congrArg c (Pi.single_eq_of_ne (M := fun _ : Fin 2 => ℝ) (i := 0) (i' := 1) (by simp) 1)

/-- The values of a character at the ends of a curve differ by the integral of the curvature. -/
theorem apply_sub_apply
    {α : ((smoothSingularChainComplex I M).cycles 0 : ModuleCat.{u} ℤ) →+ AddCircle (1 : ℝ)}
    {Ω : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : ∀ B : SmoothSimplex I M 1 →₀ ℤ,
      α (((smoothSingularChainComplex I M).toCycles 1 0).hom B) =
        (chainIntegral I Ω B : AddCircle (1 : ℝ))) {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I ∞ c) :
    α (pointCycle I (c 1)) - α (pointCycle I (c 0)) =
      ((∫ t in (0 : ℝ)..1, speed I Ω c t : ℝ) : AddCircle (1 : ℝ)) := by
  have h1 := h (Finsupp.single ((SmoothSimplex.standard 1).map
    (hc.comp (contDiff_apply ℝ ℝ (0 : Fin 1)).contMDiff)) 1)
  rwa [toCycles_single, map_sub, chainIntegral_single, Int.cast_one, one_mul, vertex_one hc,
    vertex_zero hc, integral_curve hc] at h1

/-- The function of a character of degree zero. -/
def toFun (α : ((smoothSingularChainComplex I M).cycles 0 : ModuleCat.{u} ℤ) →+ AddCircle (1 : ℝ))
    (x : M) : Circle :=
  AddCircle.toCircle (α (pointCycle I x))

/-- The curvature of a character is the angular form of its function. -/
theorem isIntegral_toFun
    {α : ((smoothSingularChainComplex I M).cycles 0 : ModuleCat.{u} ℤ) →+ AddCircle (1 : ℝ)}
    {Ω : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hΩ : IsSmoothForm I Ω)
    (h : ∀ B : SmoothSimplex I M 1 →₀ ℤ,
      α (((smoothSingularChainComplex I M).toCycles 1 0).hom B) =
        (chainIntegral I Ω B : AddCircle (1 : ℝ))) : IsIntegral I Ω (toFun α) := fun x => by
  obtain ⟨f, hf⟩ := exists_isPrimitiveAt hΩ (extDeriv_curvature hΩ h) x
  refine ⟨f, hf, ?_⟩
  filter_upwards [eventually_exists_curve (I := I) x hf] with y ⟨c, hc, h0, h1, hcU⟩
  have h2 := apply_sub_apply h hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ c)
    (fun t _ => hasDerivAt_comp hc (hcU t))
    ((continuous_speed (fun z => exists_isPrimitiveAt hΩ (extDeriv_curvature hΩ h) z)
      hc).intervalIntegrable _ _), Function.comp_apply, Function.comp_apply, h0, h1] at h2
  rw [toFun, toFun, sub_eq_iff_eq_add'.1 h2, AddCircle.toCircle_add, AddCircle.toCircle_apply_mk,
    div_one]

/-- A map to the circle is smooth when it is smooth as a complex function. -/
theorem contMDiff_circle_iff {g : M → Circle} :
    ContMDiff I (𝓡 1) ∞ g ↔ ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (g x : ℂ) :=
  have := finrank_real_complex_fact'
  ⟨fun h => (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp h,
    fun h => h.codRestrict_sphere fun x => mem_sphere_zero_iff_norm.2 (Circle.norm_coe (g x))⟩

/-- **The characters of degree zero are the smooth functions to the circle.** -/
theorem mem_zero_iff
    (α : ((smoothSingularChainComplex I M).cycles 0 : ModuleCat.{u} ℤ) →+ AddCircle (1 : ℝ)) :
    α ∈ differentialCharacters I M 0 ↔ ContMDiff I (𝓡 1) ∞ (toFun α : M → Circle) := by
  rw [contMDiff_circle_iff]
  constructor
  · intro h
    obtain ⟨Ω, hΩ, h⟩ := ((mem_iff_existsUnique_curvature α).1 h).exists
    exact (isIntegral_toFun hΩ h).contMDiff
  · intro h
    refine AddSubgroup.subset_closure ⟨angularForm I fun x => (toFun α x : ℂ),
      (CircleLattice.smooth_closed_angularForm h fun x => Circle.norm_coe _).1, fun B => ?_⟩
    let L := α.comp ((smoothSingularChainComplex I M).toCycles 1 0).hom.toAddMonoidHom
    let L' : (SmoothSimplex I M 1 →₀ ℤ) →+ AddCircle (1 : ℝ) :=
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
        (chainIntegral I (angularForm I fun x => (toFun α x : ℂ))).toAddMonoidHom
    refine DFunLike.congr_fun (?_ : L = L') B
    refine Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int ?_
    obtain ⟨f, hf, rfl⟩ := σ.exists_eq_map_standard
    have hc : ContMDiff 𝓘(ℝ) I ∞ fun t => f fun _ => t :=
      hf.comp (contDiff_pi.2 fun _ => contDiff_id).contMDiff
    have e : (SmoothSimplex.standard 1).map hf = (SmoothSimplex.standard 1).map
        (hc.comp (contDiff_apply ℝ ℝ (0 : Fin 1)).contMDiff) :=
      Subtype.ext (funext fun u => congrArg f (funext fun i => by rw [Subsingleton.elim i 0]))
    have h1 := (isIntegral_angularForm h).apply_eq hc 1
    refine AddCircle.injective_toCircle one_ne_zero ?_
    show AddCircle.toCircle (α (((smoothSingularChainComplex I M).toCycles 1 0).hom
      (Finsupp.single _ 1))) = AddCircle.toCircle ((chainIntegral I _ (Finsupp.single _ 1) : ℝ) :
        AddCircle (1 : ℝ))
    rw [e, toCycles_single, vertex_one hc, vertex_zero hc, map_sub, chainIntegral_single,
      Int.cast_one, one_mul, integral_curve hc, AddCircle.toCircle_apply_mk, div_one,
      sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg]
    exact mul_inv_eq_iff_eq_mul.2 (h1.trans (mul_comm _ _))

/-- **Every smooth function to the circle is the function of exactly one character.** -/
theorem existsUnique_toFun {g : M → Circle} (hg : ContMDiff I (𝓡 1) ∞ g) :
    ∃! α : ((smoothSingularChainComplex I M).cycles 0 : ModuleCat.{u} ℤ) →+ AddCircle (1 : ℝ),
      α ∈ differentialCharacters I M 0 ∧ toFun α = g := by
  let p : SmoothSimplex I M 0 → M := fun σ => σ.1 (stdSimplex.vertex 0)
  let e : (SmoothSimplex I M 0 →₀ ℤ) →ₗ[ℤ] ((smoothSingularChainComplex I M).cycles 0) :=
    Finsupp.linearCombination ℤ fun σ => pointCycle I (p σ)
  have h1 : ∀ σ, e (Finsupp.single σ 1) = pointCycle I (p σ) := fun σ =>
    (Finsupp.linearCombination_single ℤ 1 σ).trans (@one_smul ℤ _ _
      ((smoothSingularChainComplex I M).cycles 0).isModule.toMulAction _)
  have hi : ((smoothSingularChainComplex I M).iCycles 0).hom ∘ₗ e = LinearMap.id :=
    Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (by
      refine (congrArg ((smoothSingularChainComplex I M).iCycles 0).hom (h1 σ)).trans ?_
      exact (iCycles_pointCycle (p σ)).trans (congrArg (Finsupp.single · 1) σ.eq_const_zero.symm))
  have he : ∀ z, e (((smoothSingularChainComplex I M).iCycles 0).hom z) = z := fun z =>
    smoothSingularChainComplex.iCycles_injective I M 0 (LinearMap.congr_fun hi _)
  let θ := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm
  have hθ : ∀ w, AddCircle.toCircle (θ w) = w :=
    fun w => (AddCircle.homeomorphCircle_apply one_ne_zero _).symm.trans
      ((AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).apply_symm_apply w)
  let L : (SmoothSimplex I M 0 →₀ ℤ) →ₗ[ℤ] AddCircle (1 : ℝ) :=
    Finsupp.linearCombination ℤ fun σ => θ (g (p σ))
  let α := L.toAddMonoidHom.comp ((smoothSingularChainComplex I M).iCycles 0).hom.toAddMonoidHom
  have hα : toFun α = g := funext fun x => by
    refine (congrArg AddCircle.toCircle ?_).trans (hθ (g x))
    exact (congrArg L (iCycles_pointCycle x)).trans
      ((Finsupp.linearCombination_single ℤ 1 _).trans (one_smul ℤ _))
  refine ⟨α, ⟨(mem_zero_iff α).2 (hα ▸ hg), hα⟩, fun β hβ => ?_⟩
  have h : β.comp e.toAddMonoidHom = α.comp e.toAddMonoidHom :=
    Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int (by
      refine (congrArg β (h1 σ)).trans (Eq.trans ?_ (congrArg α (h1 σ)).symm)
      exact AddCircle.injective_toCircle one_ne_zero (congrFun (hβ.2.trans hα.symm) (p σ)))
  refine AddMonoidHom.ext fun z => ?_
  rw [← he z]
  exact DFunLike.congr_fun h _

end Checks.DifferentialCharacter
