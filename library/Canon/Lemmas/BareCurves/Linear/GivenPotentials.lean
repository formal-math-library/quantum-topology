/-
Terms of order zero along a curve with given values on two fields.
-/
import Canon.Lemmas.BareCurves.Linear.FlatIndex

/-!
# Terms of order zero with given values

Let two fields along a curve be linearly independent on the support of a form.  Then a term of order
zero carries the first field to the form, and the second one to zero.

## Main results

* `BareCurves.exists_covector_apply_eq`: covectors with given values on two fields.
* `BareCurves.exists_bundlePotential_apply_eq`: terms of order zero with given values.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **Covectors with given values on two fields**, on a closed set on which the fields are linearly
independent. -/
theorem exists_covector_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [SigmaCompactSpace N]
    [T2Space N]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {e e' : N → V}
    (he : ContMDiff I 𝓘(ℝ, V) ∞ e) (he' : ContMDiff I 𝓘(ℝ, V) ∞ e') {B : Set N} (hB : IsClosed B)
    (h : ∀ p ∈ B, LinearIndependent ℝ ![e p, e' p]) :
    ∃ μ : N → V →L[ℝ] ℝ, ContMDiff I 𝓘(ℝ, V →L[ℝ] ℝ) ∞ μ ∧
      ∀ p ∈ B, μ p (e p) = 1 ∧ μ p (e' p) = 0 := by
  let t : N → Set (V →L[ℝ] ℝ) := fun p => {μ | p ∈ B → μ (e p) = 1 ∧ μ (e' p) = 0}
  have ht (p) : Convex ℝ (t p) := fun μ hμ ν hν s t _ _ hst hp => by
    change s * μ (e p) + t * ν (e p) = 1 ∧ s * μ (e' p) + t * ν (e' p) = 0
    rw [(hμ hp).1, (hμ hp).2, (hν hp).1, (hν hp).2, mul_one, mul_one, mul_zero, mul_zero, add_zero]
    exact ⟨hst, rfl⟩
  obtain ⟨μ, hμ⟩ := exists_contMDiffMap_forall_mem_convex_of_local I (n := ⊤) ht fun p₀ => by
    by_cases hp : p₀ ∈ B
    · obtain ⟨θ, hθ⟩ := (Fintype.linearCombination ℝ ![e p₀, e' p₀]).exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.2 (h p₀ hp).fintypeLinearCombination_injective)
      let θ' (k : Fin 2) : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((LinearMap.proj k).comp θ)
      have h2 (j k) : θ' j ((![e p₀, e' p₀] : Fin 2 → V) k) = (Pi.single k 1 : Fin 2 → ℝ) j := by
        have := congrFun (LinearMap.congr_fun hθ (Pi.single k 1)) j
        rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at this
        exact this
      have hs {g : N → V} (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) (k) :
          ContMDiff I 𝓘(ℝ) ∞ fun p => θ' k (g p) := (θ' k).contDiff.contMDiff.comp hg
      let c : N → ℝ := fun p => θ' 1 (e' p) * θ' 0 (e p) - θ' 0 (e' p) * θ' 1 (e p)
      have hc : ContMDiff I 𝓘(ℝ) ∞ c := ((hs he' 1).mul (hs he 0)).sub ((hs he' 0).mul (hs he 1))
      have hc0 : c p₀ ≠ 0 := by
        have e1 := h2 1 1
        have e2 := h2 0 0
        have e3 := h2 0 1
        simp at e1 e2 e3
        simp [c, e1, e2, e3]
      refine ⟨{p | c p ≠ 0}, (isOpen_ne_fun hc.continuous continuous_const).mem_nhds hc0,
        fun p => (c p)⁻¹ • (θ' 1 (e' p) • θ' 0 - θ' 0 (e' p) • θ' 1), fun p hp => ?_,
        fun p hp _ => ⟨inv_mul_cancel₀ hp, ?_⟩⟩
      · exact (((hc p).inv₀ hp).smul (((hs he' 1 p).smul contMDiffAt_const).sub
          ((hs he' 0 p).smul contMDiffAt_const))).contMDiffWithinAt
      · change (c p)⁻¹ * (θ' 1 (e' p) * θ' 0 (e' p) - θ' 0 (e' p) * θ' 1 (e' p)) = 0
        rw [mul_comm (θ' 1 _), sub_self, mul_zero]
    · exact ⟨Bᶜ, hB.isOpen_compl.mem_nhds hp, 0, contMDiffOn_const, fun p hp h => absurd h hp⟩
  exact ⟨μ, μ.contMDiff, hμ⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {π : S → E →L[ℝ] E} {w w' : S → E}

/-- A vector and its image under an almost complex structure are linearly independent. -/
theorem linearIndependent_structureAt (hJ : IsAlmostComplexStructure J) (x : X) {e : E}
    (he : e ≠ 0) : LinearIndependent ℝ ![e, structureAt J x e] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have h1 : s • structureAt J x e - t • e = 0 := by
    simpa [structureAt_structureAt hJ, sub_eq_add_neg] using congrArg (structureAt J x) h
  have h2 : (s * s + t * t) • e =
      s • (s • e + t • structureAt J x e) - t • (s • structureAt J x e - t • e) := by module
  rw [h, h1, smul_zero, smul_zero, sub_zero] at h2
  have h3 := (smul_eq_zero.1 h2).resolve_right he
  exact ⟨by nlinarith, by nlinarith⟩

variable [BorderedRiemannSurface S] [CompactSpace S] [FiniteDimensional ℝ E]

/-- **Covectors along a curve with given values on two fields**, on a closed set on which the fields
are linearly independent. -/
theorem exists_fieldCovector_apply_eq (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hw : IsSmoothAlong u w) (hw' : IsSmoothAlong u w') {C : Set S} (hC : IsClosed C)
    (h : ∀ p ∈ C, LinearIndependent ℝ ![π p (w p), π p (w' p)]) :
    ∃ θ : S → E →L[ℝ] ℝ, (∀ z, IsSmoothAlong u z → ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ fun p => θ p (z p)) ∧
      ∀ p ∈ C, θ p (w p) = 1 ∧ θ p (w' p) = 0 := by
  obtain ⟨n, a, b, ha, -, hab, -, -⟩ := exists_isSummand hu hπ
  obtain ⟨μ, hμ, hμa⟩ := exists_covector_apply_eq (ha w hw) (ha w' hw') hC fun p hp => by
    have h1 : LinearIndependent ℝ ((b p).toLinearMap ∘ ![a p (w p), a p (w' p)]) := by
      convert! h p hp using 1
      exact funext (Fin.forall_fin_two.2 ⟨(hab p _).1, (hab p _).1⟩)
    exact h1.of_comp
  exact ⟨fun p => (μ p).comp (a p), fun z hz => hμ.clm_apply (ha z hz), hμa⟩

/-- Two sections are linearly independent on an open set. -/
theorem isOpen_linearIndependent_apply (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (w w' : sectionSpace hu π) : IsOpen {p | LinearIndependent ℝ ![w.1 p, w'.1 p]} := by
  obtain ⟨n, a, b, ha, -, hab, -, -⟩ := exists_isSummand hu hπ
  have h1 (p) : (b p).toLinearMap ∘ ![a p (w.1 p), a p (w'.1 p)] = ![w.1 p, w'.1 p] :=
    funext (Fin.forall_fin_two.2 ⟨(hab p _).1.trans (w.2.2.1 p), (hab p _).1.trans (w'.2.2.1 p)⟩)
  have h2 (p) : (a p).toLinearMap ∘ ![w.1 p, w'.1 p] = ![a p (w.1 p), a p (w'.1 p)] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h3 : {p | LinearIndependent ℝ ![w.1 p, w'.1 p]} =
      (fun p => ![a p (w.1 p), a p (w'.1 p)]) ⁻¹' {f | LinearIndependent ℝ f} :=
    ext fun p => ⟨fun h => .of_comp (b p).toLinearMap ((h1 p).symm ▸ h),
      fun h => .of_comp (a p).toLinearMap ((h2 p).symm ▸ h)⟩
  rw [h3]
  exact isOpen_setOfPred_linearIndependent.preimage
    (continuous_pi (Fin.forall_fin_two.2 ⟨(ha _ w.2.1).continuous, (ha _ w'.2.1).continuous⟩))

/-- **Terms of order zero with given values on two fields**: one field is carried to a given form,
the other one to zero. -/
theorem exists_bundlePotential_apply_eq (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hw : IsSmoothAlong u w) (hw' : IsSmoothAlong u w')
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hf : f ∈ bundleForms J u π)
    (h : ∀ p ∈ tsupport f, LinearIndependent ℝ ![π p (w p), π p (w' p)]) :
    ∃ R ∈ bundlePotentials J u π, tsupport R ⊆ tsupport f ∧
      ∀ p, R p (w p) = f p ∧ R p (w' p) = 0 := by
  obtain ⟨θ, hθ, hθf⟩ := exists_fieldCovector_apply_eq hu hπ hw hw' (isClosed_tsupport f) h
  refine ⟨fun p => (θ p).smulRight (f p), fun z hz => (mulForm hu (hθ z hz) ⟨f, hf⟩).2,
    closure_mono (Function.support_subset_iff'.2 fun p hp => ?_), fun p => ?_⟩
  · rw [Function.notMem_support.1 hp, ContinuousLinearMap.smulRight_zero]
  · by_cases hp : p ∈ tsupport f
    · exact ⟨(congrArg (· • f p) (hθf p hp).1).trans (one_smul ℝ _),
        (congrArg (· • f p) (hθf p hp).2).trans (zero_smul ℝ _)⟩
    · have h1 := image_eq_zero_of_notMem_tsupport hp
      simp only [ContinuousLinearMap.smulRight_apply, h1, smul_zero, and_self]

end BareCurves
