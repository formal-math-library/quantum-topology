/-
The ends of a holomorphic curve in a symplectisation are determined by its image.
-/
import Canon.Lemmas.EmbeddedContact.CurveImage
import Canon.Lemmas.EmbeddedContact.End
import Canon.Lemmas.EmbeddedContact.Reparametrisation.Sign
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# The ends of a curve and its image

Two somewhere injective curves with the same image differ by a biholomorphism of their surfaces that
carries punctures to punctures.  Near a puncture it carries small circles nearly to circles, turned
by a constant angle, so the curves have the same ends.  A holomorphic current thus determines the
orbit sets that it joins.

## Main results

* `EmbeddedContact.Parametrisation.IsEnd.of_hasMFDerivAt`: ends and holomorphic changes of
  parameter.
* `EmbeddedContact.hasEnds_of_image_eq`: curves with the same image have the same ends.
* `EmbeddedContact.IsCurrent.ends_unique`: the orbit sets that a current joins are determined.
-/

open scoped Manifold ContDiff Topology Uniformity
open Set Filter

noncomputable section

namespace EmbeddedContact

universe u

/-- A closed curve in a uniform space is uniformly continuous. -/
theorem uniformContinuous_of_periodic {X : Type*} [UniformSpace X] {γ : ℝ → X} {T : ℝ} (hT : 0 < T)
    (hγ : Continuous γ) (hp : Function.Periodic γ T) : UniformContinuous γ := by
  have : Fact (0 < T) := ⟨hT⟩
  have h1 : UniformContinuous hp.lift :=
    CompactSpace.uniformContinuous_of_continuous (continuous_coinduced_dom.2 hγ)
  exact h1.comp (uniformContinuous_addMonoidHom_of_continuous
    (f := QuotientAddGroup.mk' (AddSubgroup.zmultiples T)) continuous_quotient_mk')

/-- Two families of circles approach each other uniformly in the angle. -/
theorem tendsto_uniformity_iff {X : Type*} [UniformSpace X] [CompactSpace X] {f g : ℝ × ℝ → X} :
    Tendsto (fun q => (f q, g q)) (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓤 X) ↔
      ∀ W ∈ 𝓝ˢ (diagonal X), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ, (f (r, t), g (r, t)) ∈ W := by
  rw [← nhdsSet_diagonal_eq_uniformity, ← principal_univ, tendsto_def]
  refine forall₂_congr fun W hW => eventually_prod_principal_iff.trans ?_
  simp

/-- The circles round the origin shrink to it with their radius. -/
theorem tendsto_circle_zero (σ : ℤˣ) : Tendsto (fun q : ℝ × ℝ => (q.1 : ℂ) *
    Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I))
      (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝[≠] 0) := by
  have h1 : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝[>] 0) := tendsto_fst
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_zero_iff_norm_tendsto_zero.2 ?_, ?_⟩
  · have h2 := (h1.mono_right nhdsWithin_le_nhds).abs
    rw [abs_zero] at h2
    refine h2.congr fun q => ?_
    have e : -((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) =
      ((-((σ : ℤ) : ℝ) * (2 * Real.pi * q.2) : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · filter_upwards [h1.eventually self_mem_nhdsWithin] with q hq
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt hq)) (Complex.exp_ne_zero _)

/-- A map of the plane with derivative `c ≠ 0` carries small circles nearly to circles, turned by
the argument of `c`. -/
theorem exists_polar_of_ne_zero {f : ℂ → ℂ} {c w : ℂ} (hf : HasDerivAt f c w) (hc : c ≠ 0) (σ : ℤˣ) :
    ∃ (ρ s : ℝ × ℝ → ℝ) (s₀ : ℝ), Tendsto ρ (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝[>] 0) ∧
      Tendsto s (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝 s₀) ∧ ∀ q : ℝ × ℝ,
        f (w + q.1 * Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I)) =
          f w + ρ q *
            Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * (q.2 + s q) : ℝ) * Complex.I) := by
  let h : ℝ × ℝ → ℂ := fun q =>
    q.1 * Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I)
  have h1 : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝[>] 0) := tendsto_fst
  let D : ℝ × ℝ → ℂ := fun q => (h q)⁻¹ * (f (w + h q) - f w)
  have hD : Tendsto D (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝 c) :=
    (hasDerivAt_iff_tendsto_slope_zero.1 hf).comp (tendsto_circle_zero σ)
  have hD1 : Tendsto (fun q => D q / c) (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝 1) := by
    have := hD.div_const c
    rwa [div_self hc] at this
  refine ⟨fun q => q.1 * ‖D q‖, fun q => -((σ : ℤ) : ℝ) * (Complex.arg c + Complex.arg (D q / c)) /
    (2 * Real.pi), -((σ : ℤ) : ℝ) * (Complex.arg c + Complex.arg 1) / (2 * Real.pi),
    tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, ?_, fun q => ?_⟩
  · exact ((h1.mono_right nhdsWithin_le_nhds).mul hD.norm).trans_eq (by rw [zero_mul])
  · filter_upwards [h1.eventually self_mem_nhdsWithin, hD.eventually_ne hc] with q hq hq'
    exact mul_pos hq (norm_pos_iff.2 hq')
  · exact ((((Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hD1).const_add
      _).const_mul _).div_const _
  show f (w + h q) = _
  have hσ : ((σ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have h2 : (‖D q‖ : ℂ) * Complex.exp ((Complex.arg c + Complex.arg (D q / c)) * Complex.I) =
      D q := by
    have h3 : ‖D q‖ = ‖c‖ * ‖D q / c‖ := by rw [← norm_mul, mul_div_cancel₀ _ hc]
    rw [h3, add_mul, Complex.exp_add, Complex.ofReal_mul, mul_mul_mul_comm,
      Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I, mul_div_cancel₀ _ hc]
  have h3 : h q * D q = f (w + h q) - f w := by
    rcases eq_or_ne (h q) 0 with h0 | h0
    · rw [h0, zero_mul, add_zero, sub_self]
    · exact mul_inv_cancel_left₀ h0 _
  have h4 : -((σ : ℤ) : ℂ) * (2 * Real.pi * (q.2 + -((σ : ℤ) : ℝ) *
      (Complex.arg c + Complex.arg (D q / c)) / (2 * Real.pi)) : ℝ) * Complex.I =
      -((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I +
        (Complex.arg c + Complex.arg (D q / c)) * Complex.I := by
    rw [mul_add (2 * Real.pi), mul_div_cancel₀ _ Real.two_pi_pos.ne']
    push_cast
    linear_combination (Complex.arg c + Complex.arg (D q / c)) * Complex.I * hσ
  rw [h4, Complex.exp_add, Complex.ofReal_mul, eq_add_of_sub_eq' h3.symm]
  nth_rewrite 1 [← h2]
  ring

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {u v : Parametrisation M}

namespace Parametrisation

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The small circles round a puncture shrink to it. -/
theorem tendsto_endPoint (v : Parametrisation M) (p : v.Domain) (σ : ℤˣ) :
    Tendsto (v.endPoint p σ) (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝[≠] p) := by
  set φ := chartAt ℂ p
  have hp : p ∈ φ.source := mem_chart_source ℂ p
  obtain ⟨h1, h2⟩ := tendsto_nhdsWithin_iff.1 (tendsto_circle_zero σ)
  have h3 := h1.const_add (φ p)
  rw [add_zero] at h3
  refine tendsto_nhdsWithin_iff.2 ⟨(φ.tendsto_symm hp).comp h3, ?_⟩
  filter_upwards [h2, h3.eventually (φ.open_target.mem_nhds (φ.map_source hp))] with q hq hq' h
  exact hq (add_eq_left.1 ((φ.right_inv hq').symm.trans (congrArg φ h)))

/-- **Ends and changes of parameter.**  An end is carried along a change of parameter that is
holomorphic at the puncture. -/
theorem IsEnd.of_hasMFDerivAt [T2Space M] [CompactSpace M] {F : v.Domain → u.Domain} {p : v.Domain}
    {c : ℂ} (hc : c ≠ 0) (hF : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F p (c • ContinuousLinearMap.id ℝ ℂ))
    (hm : ∀ᶠ z in 𝓝[≠] p, u.map (F z) = v.map z) {σ : ℤˣ} {C : Set M} {m : ℕ}
    (h : u.IsEnd α (F p) σ C m) : v.IsEnd α p σ C m := by
  set φ := chartAt ℂ p
  set χ := chartAt ℂ (F p)
  have hf : HasDerivAt (χ ∘ F ∘ φ.symm) c (φ p) := by
    have h1 : HasFDerivWithinAt (χ ∘ F ∘ φ.symm) (c • ContinuousLinearMap.id ℝ ℂ)
      (range 𝓘(ℝ, ℂ)) (φ p) := hF.2
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h1
    exact hasFDerivAt_of_restrictScalars ℝ h1 (ContinuousLinearMap.ext fun z => by simp [mul_comm])
  obtain ⟨ρ, s, s₀, hρ, hs, hρs⟩ := exists_polar_of_ne_zero hf hc σ
  have hpt : ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ ⊤,
      u.map (u.endPoint (F p) σ (ρ q, q.2 + s q)) = v.map (v.endPoint p σ q) := by
    have h1 := v.tendsto_endPoint p σ
    filter_upwards [h1.eventually hm, (hF.1.tendsto.comp (h1.mono_right
      nhdsWithin_le_nhds)).eventually (χ.open_source.mem_nhds (mem_chart_source ℂ (F p)))]
      with q hq hq'
    have h2 := hρs q
    simp only [Function.comp_apply, φ.left_inv (mem_chart_source ℂ p)] at h2
    rw [← hq]
    exact congrArg u.map ((congrArg χ.symm h2).symm.trans (χ.left_inv hq'))
  have hΛ : Tendsto (fun q : ℝ × ℝ => (ρ q, q.2 + s q)) (𝓝[>] (0 : ℝ) ×ˢ ⊤)
    (𝓝[>] (0 : ℝ) ×ˢ ⊤) := hρ.prodMk tendsto_top
  obtain ⟨hm0, γ, T, b, hγ, hC, ht, hW⟩ := h
  refine ⟨hm0, γ, T, b + m * T * s₀, hγ, hC,
    (ht.comp hΛ).congr' (hpt.mono fun q hq =>
      congrArg (fun x : ℝ × M => ((σ : ℤ) : ℝ) * x.1) hq), ?_⟩
  let _ : UniformSpace M := uniformSpaceOfCompactR1
  have h1 := ((tendsto_uniformity_iff (f := fun q => (u.map (u.endPoint (F p) σ q)).2)
    (g := fun q => γ (b + m * T * q.2))).2 hW).comp hΛ
  have h2 := ((hs.sub_const s₀).const_mul (m * T)).abs
  rw [sub_self, mul_zero, abs_zero] at h2
  have h3 : Tendsto (fun q : ℝ × ℝ => (b + m * T * (q.2 + s q), b + m * T * s₀ + m * T * q.2))
      (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓤 ℝ) := tendsto_uniformity_iff_dist_tendsto_zero.2 (h2.congr fun q => by
    rw [Real.dist_eq]
    congr 1
    ring)
  refine (tendsto_uniformity_iff (f := fun q => (v.map (v.endPoint p σ q)).2)
    (g := fun q => γ (b + m * T * s₀ + m * T * q.2))).1 ((h1.congr' (hpt.mono fun q hq =>
      show _ = ((v.map (v.endPoint p σ q)).2, γ (b + m * T * (q.2 + s q))) by
        rw [← hq]; rfl)).uniformity_trans (Tendsto.comp
          (uniformContinuous_of_periodic hγ.1 ?_ hγ.2.2.1) h3))
  exact continuous_iff_continuousAt.2 fun t => (hγ.2.1.1 t).continuousAt

end Parametrisation

/-- **Curves with the same image have the same ends.** -/
theorem hasEnds_of_image_eq [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) (hv : v.IsCurve α J)
    (him : u.image = v.image) {P N : Set M →₀ ℕ} (h : u.HasEnds α P N) : v.HasEnds α P N := by
  classical
  obtain ⟨Φ, Ψ, hΦ⟩ := exists_isPuncturedReparametrisation hα hJ hu hv him
  have ⟨hc, hT, _, hD, _⟩ := hu
  have ⟨hc', hT', _, hD', _⟩ := hv
  have : RiemannSurface u.Domain := { toIsManifold := hD, toT2Space := hT }
  have : RiemannSurface v.Domain := { toIsManifold := hD', toT2Space := hT' }
  obtain ⟨e, he, hee⟩ := StableMappingClass.Moduli.exists_biholomorph_extend
    v.punctures.finite_toSet u.punctures.finite_toSet hΦ.mdifferentiableAt hΦ.mdifferentiableAt'
    hΦ.mem hΦ.mem' hΦ.left_inv hΦ.right_inv
  have hm : ∀ z, e.toEquiv z ∈ u.punctures ↔ z ∈ v.punctures := fun z => by
    rw [← Finset.mem_coe, ← hee, e.toEquiv.injective.mem_set_image, Finset.mem_coe]
  obtain ⟨σ, C, k, hE, rfl, rfl⟩ := h
  refine ⟨σ ∘ e.toEquiv, C ∘ e.toEquiv, k ∘ e.toEquiv, fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨c, hc, hd⟩ := exists_hasMFDerivAt_smul_of_leftInverse (e.mdifferentiable_toFun z)
      (e.mdifferentiable_invFun _) (.of_forall e.toEquiv.left_inv)
    refine (hE _ ((hm z).2 hz)).of_hasMFDerivAt hc hd ?_
    have h1 : v.interior ∈ 𝓝[≠] z := mem_nhdsWithin.2 ⟨(v.punctures \ {z} : Set v.Domain)ᶜ,
      (v.punctures.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl, fun h => h.2 rfl,
      fun y hy hyv => hy.1 ⟨hyv, hy.2⟩⟩
    filter_upwards [h1] with y hy
    exact (congrArg u.map (he hy)).trans (hΦ.map_eq y hy)
  · exact (Finset.sum_equiv e.toEquiv (fun z => by simp [hm]) fun z _ => rfl).symm
  · exact (Finset.sum_equiv e.toEquiv (fun z => by simp [hm]) fun z _ => rfl).symm

/-- **A current determines the orbit sets that it joins.** -/
theorem IsCurrent.ends_unique [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {p m p' m' : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}
    (h : IsCurrent α J p m 𝒞) (h' : IsCurrent α J p' m' 𝒞) : p = p' ∧ m = m' := by
  obtain ⟨u, hu, hi, P, N, hPN, rfl, rfl⟩ := h
  obtain ⟨u', hu', hi', P', N', hPN', rfl, rfl⟩ := h'
  have key := fun k => (hasEnds_of_image_eq hα hJ (hu k) (hu' k) ((hi k).trans (hi' k).symm)
    (hPN k)).unique (hPN' k)
  exact ⟨Finset.sum_congr rfl fun k _ => by rw [(key k).1],
    Finset.sum_congr rfl fun k _ => by rw [(key k).2]⟩

end EmbeddedContact
