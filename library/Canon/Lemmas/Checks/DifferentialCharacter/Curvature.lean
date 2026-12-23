/-
The curvature of a differential character is determined by the character.
-/
import Canon.Geometry.Manifold.DifferentialCharacter
import Canon.Geometry.Manifold.SmoothSingularChains.IntegralCohomology
import Canon.Lemmas.FurtherTheory.ChernSimons.SimplexVolume
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The curvature of a differential character

Hopkins and Singer (p. 26) take a differential character to be a pair of a homomorphism of the
cycles and a form.  Here the form is shown to be determined by the homomorphism, so that the pairs
are the elements of `Manifold.differentialCharacters`.  It is closed, the forms that occur are those
with integral periods, and the characters with form zero are the homomorphisms of the homology
group to `ℝ / ℤ`.

## Main results

* `Checks.DifferentialCharacter.eq_zero_of_forall_integral`: a form with integral integrals is zero.
* `Checks.DifferentialCharacter.mem_iff_existsUnique_curvature`: pairs and characters.
* `Checks.DifferentialCharacter.extDeriv_curvature`: the form is closed.
* `Checks.DifferentialCharacter.exists_curvature_iff`: the forms that occur.
* `Checks.DifferentialCharacter.curvature_eq_zero_iff`: the flat characters.
-/

open CategoryTheory MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

universe u

noncomputable section

namespace Checks.DifferentialCharacter

open Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {k : ℕ}

/-- A form whose integrals over all simplices are integers pulls back to zero by every smooth map
of a vector space of its degree. -/
theorem pullback_apply_eq_zero {Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hΩ : IsSmoothForm I Ω) (h : ∀ σ : SmoothSimplex I M (k + 1), ∃ m : ℤ, σ.integral I Ω = m)
    {f : (Fin (k + 1) → ℝ) → M} (hf : ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) I ∞ f)
    (p : Fin (k + 1) → ℝ) :
    pullback 𝓘(ℝ, Fin (k + 1) → ℝ) I f Ω p (fun j => Pi.single j (1 : ℝ)) = 0 := by
  set G : (Fin (k + 1) → ℝ) → ℝ := fun x =>
    pullback 𝓘(ℝ, Fin (k + 1) → ℝ) I f Ω x (fun j => Pi.single j (1 : ℝ)) with hG
  have hGc : Continuous G := by
    have h1 := continuousOn_pullback hΩ isOpen_univ hf.contMDiffOn
    rw [continuousOn_univ] at h1
    exact (ContinuousAlternatingMap.apply ℝ (Fin (k + 1) → ℝ) ℝ
      (fun j => Pi.single j (1 : ℝ))).continuous.comp h1
  let a : ℝ → (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ := fun t x => p + t • x
  have ha : ∀ t x, HasFDerivAt (a t) (t • ContinuousLinearMap.id ℝ (Fin (k + 1) → ℝ)) x :=
    fun t x => ((hasFDerivAt_id x).const_smul t).const_add p
  have has : ∀ t, ContDiff ℝ ∞ (a t) := fun t => contDiff_const.add (contDiff_id.const_smul t)
  let Φ : ℝ → ℝ := fun t => ∫ x in affineSimplex (k + 1), G (a t x)
  have hΦ : Continuous Φ := by
    refine continuous_parametric_integral_of_continuous (f := fun t x => G (a t x)) ?_
      (AffineSimplex.isCompact (k + 1))
    exact hGc.comp (continuous_const.add (continuous_fst.smul continuous_snd))
  have hval : ∀ t, ((SmoothSimplex.standard (k + 1)).map (hf.comp (has t).contMDiff)).integral I Ω =
      t ^ (k + 1) * Φ t := fun t => by
    rw [SmoothSimplex.integral_map]
    have h1 := chainIntegral_standard (k := k + 1)
      (pullback 𝓘(ℝ, Fin (k + 1) → ℝ) I (f ∘ a t) Ω)
    rw [chainIntegral_single, Int.cast_one, one_mul] at h1
    rw [h1, ← integral_const_mul]
    refine setIntegral_congr_fun (AffineSimplex.isCompact (k + 1)).measurableSet fun x _ => ?_
    have h2 : mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) I (f ∘ a t) x =
        (mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) I f (a t x)).comp
          (t • ContinuousLinearMap.id ℝ (Fin (k + 1) → ℝ)) := by
      rw [mfderiv_comp x (hf.mdifferentiableAt (by simp))
        (ha t x).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, (ha t x).fderiv]
      rfl
    show Ω (f (a t x)) (fun l => mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) I (f ∘ a t) x (Pi.single l 1)) =
      t ^ (k + 1) * Ω (f (a t x)) fun l => mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) I f (a t x) (Pi.single l 1)
    rw [h2]
    refine (congrArg (Ω (f (a t x))) (funext fun l => ?_)).trans
      (((Ω (f (a t x))).map_smul_univ (fun _ => t) fun l =>
        mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) I f (a t x) (Pi.single l 1)).trans ?_)
    · exact (mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) I f (a t x)).map_smul t (Pi.single l 1)
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hF : ∀ t, t ^ (k + 1) * Φ t = 0 := by
    choose n hn using fun t => h ((SmoothSimplex.standard (k + 1)).map (hf.comp (has t).contMDiff))
    have hc : Continuous n := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
      (((continuous_pow (k + 1)).mul hΦ).congr fun t => (hval t).symm.trans (hn t))
    intro t
    have h0 : n t = n 0 := PreconnectedSpace.constant inferInstance hc
    rw [← hval, hn, h0, ← hn, hval, zero_pow k.succ_ne_zero, zero_mul]
  have h0 : Φ = fun _ => 0 := hΦ.ext_on (dense_compl_singleton 0) continuous_const fun t ht =>
    (mul_eq_zero.1 (hF t)).resolve_left (pow_ne_zero _ ht)
  have h1 : volume.real (affineSimplex (k + 1)) * G p = 0 := by
    have h2 : Φ 0 = 0 := congrFun h0 0
    simpa [Φ, a] using h2
  refine (mul_eq_zero.1 h1).resolve_left ?_
  rw [FurtherTheory.volume_affineSimplex]
  positivity

/-- A form whose integrals over all simplices are integers vanishes at the inner points of a
chart. -/
theorem formInChartB_apply_eq_zero {Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hΩ : IsSmoothForm I Ω) (h : ∀ σ : SmoothSimplex I M (k + 1), ∃ m : ℤ, σ.integral I Ω = m)
    (x₀ : M) {y : E} (hy : y ∈ interior (extChartAt I x₀).target) (v : Fin (k + 1) → E) :
    formInChartB I x₀ Ω y v = 0 := by
  set e := extChartAt I x₀ with he
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ∑ j, ‖v j‖ < r := by
    refine ⟨r / (∑ j, ‖v j‖ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  let s : (Fin (k + 1) → ℝ) → E := fun x => y + ∑ j, (δ * Real.sin (x j / δ)) • v j
  have hs : ContDiff ℝ ∞ s := by
    refine contDiff_const.add (ContDiff.sum fun j _ => ContDiff.smul ?_ contDiff_const)
    exact contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_apply ℝ ℝ j).div_const δ))
  have hst : ∀ x, s x ∈ interior e.target := fun x => hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    refine (norm_sum_le _ _).trans_lt (hδr.trans_le' ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, norm_mul, Real.norm_of_nonneg hδ.le]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_of_le_one_right hδ.le (Real.abs_sin_le_one _))
  have hf : ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) I ∞ (e.symm ∘ s) :=
    (contMDiffOn_extChartAt_symm x₀).comp_contMDiff hs.contMDiff fun x => interior_subset (hst x)
  have hs0 : s 0 = y := by simp [s]
  have hd : HasFDerivAt s (∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ)
      j).smulRight (v j)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => δ * Real.sin (t / δ)) 1 0 := by
      have h2 := (((hasDerivAt_id (0 : ℝ)).div_const δ).sin).const_mul δ
      simpa [hδ.ne'] using h2
    refine (HasFDerivAt.fun_sum fun j _ => ?_).const_add y
    have h2 := (h1.comp_hasFDerivAt (0 : Fin (k + 1) → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) j).hasFDerivAt).smul_const
        (v j)
    simpa using h2
  have hy' : y ∈ e.target := interior_subset hy
  have hm : mfderiv 𝓘(ℝ, E) I e.symm y = tangentCoordChange I x₀ (e.symm y) (e.symm y) := by
    have h1 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) (x₀ := x₀)
      (x := e.symm y) (extChartAt_source (I := I) x₀ ▸ e.map_target hy')
    rw [e.right_inv hy', mfderivWithin_of_mem_nhds] at h1
    · exact h1
    · exact mem_interior_iff_mem_nhds.1 (interior_mono (extChartAt_target_subset_range x₀) hy)
  refine Eq.trans ?_ (pullback_apply_eq_zero hΩ h hf 0)
  have hc : ∀ j, mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) I (e.symm ∘ s) 0 (Pi.single j 1) =
      tangentCoordChange I x₀ (e.symm y) (e.symm y) (v j) := fun j => by
    have h1 : MDifferentiableAt 𝓘(ℝ, E) I e.symm (s 0) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        (mem_interior_iff_mem_nhds.1 (hst 0))).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp (0 : Fin (k + 1) → ℝ) h1 hd.differentiableAt.mdifferentiableAt
    have h3 : (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ)
        i).smulRight (v i)) (Pi.single j 1) = v j := by
      rw [sum_apply, Finset.sum_eq_single j] <;> simp +contextual
    rw [h2, mfderiv_eq_fderiv, hd.fderiv]
    refine (congrArg (mfderiv 𝓘(ℝ, E) I e.symm (s 0)) h3).trans ?_
    rw [hs0, hm]
    rfl
  exact (form_apply_congr_point Ω (congrArg e.symm hs0.symm) _).trans
    (congrArg (Ω ((e.symm ∘ s) 0)) (funext fun j => (hc j).symm))

/-- **A form whose integrals over all simplices are integers is zero.** -/
theorem eq_zero_of_forall_integral {Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hΩ : IsSmoothForm I Ω)
    (h : ∀ σ : SmoothSimplex I M (k + 1), ∃ m : ℤ, σ.integral I Ω = m) : Ω = 0 := by
  funext x₀
  refine ContinuousAlternatingMap.ext fun (v : Fin (k + 1) → E) => ?_
  have hcont : ContinuousOn (fun y => formInChartB I x₀ Ω y v) (extChartAt I x₀).target :=
    (ContinuousAlternatingMap.apply ℝ E ℝ v).continuous.comp_continuousOn (hΩ x₀).continuousOn
  have h1 := EqOn.of_subset_closure (fun y hy => formInChartB_apply_eq_zero hΩ h x₀ hy v) hcont
    continuousOn_const interior_subset extChartAt_target_subset_closure_interior
    (mem_extChartAt_target x₀)
  exact (formInChart_self x₀ Ω v).symm.trans h1

/-- Two forms with the same integrals modulo one are equal. -/
theorem eq_of_forall_chainIntegral {Ω Ω' : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hΩ : IsSmoothForm I Ω) (hΩ' : IsSmoothForm I Ω')
    (h : ∀ B : SmoothSimplex I M (k + 1) →₀ ℤ,
      (chainIntegral I Ω B : AddCircle (1 : ℝ)) = (chainIntegral I Ω' B : AddCircle (1 : ℝ))) :
    Ω = Ω' := by
  have h1 : Ω + -Ω' = 0 := eq_zero_of_forall_integral (hΩ.add hΩ'.neg) fun σ => by
    have h2 := h (Finsupp.single σ 1)
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h2
    obtain ⟨m, hm⟩ := h2
    refine ⟨m, ?_⟩
    rw [chainIntegral_single, chainIntegral_single] at hm
    rw [SmoothSimplex.integral_add σ hΩ hΩ'.neg, SmoothSimplex.integral_neg]
    simpa [sub_eq_add_neg] using hm.symm
  exact eq_of_sub_eq_zero ((sub_eq_add_neg Ω Ω').trans h1)

/-- **The curvature is determined by the character**: the characters are the pairs of a
homomorphism and a form that gives its values on boundaries. -/
theorem mem_iff_existsUnique_curvature
    (α : ((smoothSingularChainComplex I M).cycles k : ModuleCat.{u} ℤ) →+ AddCircle (1 : ℝ)) :
    α ∈ differentialCharacters I M k ↔
      ∃! Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ, IsSmoothForm I Ω ∧
        ∀ B : SmoothSimplex I M (k + 1) →₀ ℤ,
          α (((smoothSingularChainComplex I M).toCycles (k + 1) k).hom B) =
            (chainIntegral I Ω B : AddCircle (1 : ℝ)) := by
  refine ⟨fun h => existsUnique_of_exists_of_unique ?_ fun Ω Ω' h₁ h₂ =>
    eq_of_forall_chainIntegral h₁.1 h₂.1 fun B => (h₁.2 B).symm.trans (h₂.2 B),
    fun h => AddSubgroup.subset_closure h.exists⟩
  induction h using AddSubgroup.closure_induction with
  | mem α hα => exact hα
  | zero => exact ⟨0, isSmoothForm_zero, fun B => by rw [chainIntegral_zero]; rfl⟩
  | add α β _ _ hα hβ =>
    obtain ⟨Ω₁, h₁, hα⟩ := hα
    obtain ⟨Ω₂, h₂, hβ⟩ := hβ
    exact ⟨Ω₁ + Ω₂, h₁.add h₂, fun B => by
      rw [AddMonoidHom.add_apply, hα B, hβ B, chainIntegral_add h₁ h₂, AddCircle.coe_add]⟩
  | neg α _ hα =>
    obtain ⟨Ω, h, hα⟩ := hα
    exact ⟨-Ω, h.neg, fun B => by
      rw [AddMonoidHom.neg_apply, hα B, chainIntegral_neg, AddCircle.coe_neg]⟩

/-- **The curvature of a character is closed.** -/
theorem extDeriv_curvature
    {α : ((smoothSingularChainComplex I M).cycles k : ModuleCat.{u} ℤ) →+ AddCircle (1 : ℝ)}
    {Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hΩ : IsSmoothForm I Ω)
    (h : ∀ B : SmoothSimplex I M (k + 1) →₀ ℤ,
      α (((smoothSingularChainComplex I M).toCycles (k + 1) k).hom B) =
        (chainIntegral I Ω B : AddCircle (1 : ℝ))) : extDeriv I Ω = 0 := by
  refine eq_zero_of_forall_integral hΩ.extDeriv fun σ => ?_
  have h1 := h (chainBoundary (k + 1) (Finsupp.single σ 1))
  have h2 : ((smoothSingularChainComplex I M).toCycles (k + 1) k).hom
      (chainBoundary (k + 1) (Finsupp.single σ 1)) = 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((smoothSingularChainComplex I M).d_toCycles (k + 2) (k + 1) k)) (Finsupp.single σ 1)
  rw [h2, map_zero, ← chainIntegral_extDeriv hΩ, chainIntegral_single] at h1
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h1.symm
  exact ⟨m, by simpa using hm.symm⟩

/-- **The curvatures are the forms with integral periods.** -/
theorem exists_curvature_iff {Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hΩ : IsSmoothForm I Ω) :
    (∃ α ∈ differentialCharacters I M k, ∀ B : SmoothSimplex I M (k + 1) →₀ ℤ,
      α (((smoothSingularChainComplex I M).toCycles (k + 1) k).hom B) =
        (chainIntegral I Ω B : AddCircle (1 : ℝ))) ↔ HasIntegralPeriods I Ω := by
  have hz : ∀ B : SmoothSimplex I M (k + 1) →₀ ℤ, chainBoundary k B = 0 ↔
      ((smoothSingularChainComplex I M).toCycles (k + 1) k).hom B = 0 := fun B => by
    have h1 : ((smoothSingularChainComplex I M).iCycles k).hom
        (((smoothSingularChainComplex I M).toCycles (k + 1) k).hom B) = chainBoundary k B :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((smoothSingularChainComplex I M).toCycles_i (k + 1) k)) B
    have h2 : Function.Injective ((smoothSingularChainComplex I M).iCycles k).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    rw [← h1, ← h2.eq_iff (b := 0), map_zero]
    rfl
  constructor
  · rintro ⟨α, -, h⟩ B hB
    have h1 := h B
    rw [(hz B).1 hB, map_zero] at h1
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h1.symm
    exact ⟨m, by simpa using hm.symm⟩
  · intro h
    let d := ((smoothSingularChainComplex I M).toCycles (k + 1) k).hom.toAddMonoidHom
    let g : (SmoothSimplex I M (k + 1) →₀ ℤ) →+ AddCircle (1 : ℝ) :=
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
        (chainIntegral I Ω).toAddMonoidHom
    obtain ⟨β, hβ⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℝ))).extension_property_addMonoidHom
      (QuotientAddGroup.kerLift d) (QuotientAddGroup.kerLift_injective d)
      (QuotientAddGroup.lift d.ker g fun B hB => by
        obtain ⟨m, hm⟩ := h B ((hz B).2 hB)
        exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simp [hm]⟩)
    have h1 : ∀ B, β (d B) = (chainIntegral I Ω B : AddCircle (1 : ℝ)) := fun B =>
      DFunLike.congr_fun hβ (B : (SmoothSimplex I M (k + 1) →₀ ℤ) ⧸ d.ker)
    exact ⟨β, AddSubgroup.subset_closure ⟨Ω, hΩ, h1⟩, h1⟩

/-- **The characters with curvature zero are the classes in `H^k (M, ℝ / ℤ)`**, the homomorphisms
of the homology group. -/
theorem curvature_eq_zero_iff
    (α : ((smoothSingularChainComplex I M).cycles k : ModuleCat.{u} ℤ) →+ AddCircle (1 : ℝ)) :
    (∀ B : SmoothSimplex I M (k + 1) →₀ ℤ,
      α (((smoothSingularChainComplex I M).toCycles (k + 1) k).hom B) = 0) ↔
      ∃ β : ((smoothSingularChainComplex I M).homology k : ModuleCat.{u} ℤ) →+ AddCircle (1 : ℝ),
        ∀ z, α z = β (((smoothSingularChainComplex I M).homologyπ k).hom z) := by
  have h0 : ∀ B : SmoothSimplex I M (k + 1) →₀ ℤ, ((smoothSingularChainComplex I M).homologyπ k).hom
      (((smoothSingularChainComplex I M).toCycles (k + 1) k).hom B) = 0 := fun B =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((smoothSingularChainComplex I M).toCycles_comp_homologyπ (k + 1) k)) B
  constructor
  · intro h
    have hs : Function.Surjective ((smoothSingularChainComplex I M).homologyπ k).hom :=
      (ModuleCat.epi_iff_surjective _).1 inferInstance
    let p := ((smoothSingularChainComplex I M).homologyπ k).hom.toAddMonoidHom
    have hex := ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _
      ((smoothSingularChainComplex I M).toCycles_comp_homologyπ (k + 1) k))
      ((smoothSingularChainComplex I M).homologyIsCokernel (k + 1) k (by simp))
    have hp : p.ker ≤ α.ker := fun z hz => by
      obtain ⟨B, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex z hz
      exact h B
    exact ⟨p.liftOfSurjective hs ⟨α, hp⟩, fun z => (DFunLike.congr_fun (congrArg Subtype.val
      ((p.liftOfSurjective hs).symm_apply_apply ⟨α, hp⟩)) z).symm⟩
  · rintro ⟨β, hβ⟩ B
    rw [hβ, h0, map_zero]

end Checks.DifferentialCharacter
