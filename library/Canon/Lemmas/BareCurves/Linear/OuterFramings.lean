/-
Complex framings of operators along a curve by forms and functions off a part of the curve.
-/
import Canon.Lemmas.BareCurves.Linear.Continuation
import Canon.Lemmas.BareCurves.Linear.PointRange
import Canon.Lemmas.BareCurves.Linear.RotationPath
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ComplexBorders
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SpanningFraming

/-!
# Framings off a part of a curve

An operator on the normal planes of a curve that commutes with a rotation has a complex framing
whose forms vanish on a given part of the curve and whose functions depend on the values of the
sections at other points only.

## Main results

* `BareCurves.eq_zero_of_bundleOperator_eq_zero`: solutions over a part of a curve that are zero off
  it are zero.
* `BareCurves.exists_ofComplex_isFraming`: the framings.
-/

open Manifold Set SkeinCount SingularInstanton FloerAnalysis.Orientation Topology
open FarTopology.InstantonClosed.Cylinder (divNat_finProdFinEquiv)
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : S → X}
  {D : Set S}

/-- **Unique continuation.**  A field that solves the equation on a part of the curve and is zero
off it is zero, if every component of the curve has other points. -/
theorem eq_zero_of_bundleOperator_eq_zero {π : S → E →L[ℝ] E}
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hu : IsBorderedCurve J i u)
    (hπ : IsSubbundle J i u π) (hA : A ∈ bundlePotentials J u π)
    (hD : ∀ p, (connectedComponent p ∩ (closure D)ᶜ).Nonempty) {z : S → E}
    (hz : IsSmoothAlong u z) (hzπ : ∀ p, π p (z p) = z p)
    (h0 : ∀ p ∈ D, bundleOperator J u π A z p = 0) (h1 : ∀ p ∉ D, z p = 0) : z = 0 := by
  have h2 (p) : bundleOperator J u π A z p = 0 := by
    by_cases hp : p ∈ closure D
    · have hps := mem_extChartAt_source (I := 𝓡∂ 2) p
      have h3 := bundleOperator_mem hu hπ hA hz
      have h4 := eq_zero_of_frequently_eq_zero ((h3.1.contMDiffAt).comp p (contMDiffAt_inward hps))
        ((mem_closure_iff_frequently.1 hp).mono fun q hq => by
          rw [h0 q hq]
          rfl)
      ext v
      rw [eq_inward hps v, map_add, map_smul, map_smul, (h3.2 p _).2]
      simp [h4]
    · have h3 : z =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp] with r hr using
          h1 r fun h => hr (subset_closure h)
      have h4 : alongDeriv u (fun _ : S => (0 : E)) p = 0 :=
        (Filter.EventuallyEq.mfderiv_eq (f₁ := fun _ : S => (0 : E))
          (.of_forall fun q => (map_zero _).symm)).symm.trans mfderiv_const
      rw [bundleOperator_congr h3]
      simp [bundleOperator, linearisedEquation, h4]
  funext p
  obtain ⟨q, hq, hqD⟩ := hD p
  have h3 : ∀ᶠ r in 𝓝 q, z r = 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hqD] with r hr using
      h1 r fun h => hr (subset_closure h)
  exact eq_zero_of_eventually_eq_zero hu hπ hA finite_empty (fun p _ => hz p)
    (fun p _ => hzπ p) (fun p _ => h2 p) (h3.mono fun r hr _ => hr) p
      (connectedComponent_eq hq ▸ mem_connectedComponent) (notMem_empty p)

/-- **Complex framings by forms and functions off a part of the curve**, for an operator that
commutes with a rotation of the normal planes. -/
theorem exists_ofComplex_isFraming {I : S → E →L[ℝ] E}
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hu : IsBorderedCurve J i u)
    (hI : IsBoundaryRotation J i u I) (hA : A ∈ bundlePotentials J u fun p => -(I p).comp (I p))
    (hc : ∀ w ∈ normalSections u i I, ∀ p,
      bundleOperator J u (fun p => -(I p).comp (I p)) A (fun q => I q (w q)) p =
        (I p).comp (bundleOperator J u (fun p => -(I p).comp (I p)) A w p))
    (hD : ∀ p, (connectedComponent p ∩ (closure D)ᶜ).Nonempty) :
    ∃ (k l : ℕ) (ψ : Fin k → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (Q : (S → E) → Fin l → ℂ)
      (N : Matrix (Fin l) (Fin k) ℂ), (∀ j, ∀ p ∈ D, ψ j p = 0) ∧
        (∀ w w', (∀ p ∉ D, w p = w' p) → Q w = Q w') ∧
        (∀ w ∈ normalSections u i I, ∀ j, Q (fun p => I p (w p)) j = Complex.I * Q w j) ∧
        (Border.ofComplex (fun h p => (I p).comp (h p)) k l ψ Q N).IsFraming
          (bundleOperator J u (fun p => -(I p).comp (I p)) A) (normalSections u i I)
          (bundleForms J u fun p => -(I p).comp (I p)) (pointForms S E) := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI.1
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, -⟩ := exists_bundleRealisation hu hπ
  replace hU : (U0 : Set _) = normalSections u i I := hU.trans hsec.symm
  have hU' (w) : w ∈ U0 ↔ w ∈ normalSections u i I := Set.ext_iff.1 hU w
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms J u fun p => -(I p).comp (I p) := Set.ext_iff.1 hT f
  obtain ⟨hR, hF⟩ := hR ⟨A, hA⟩
  obtain ⟨T1, hT1⟩ : ∃ T1 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      ∀ f, f ∈ T1 ↔ f ∈ T0 ∧ ∀ p ∈ D, f p = 0 :=
    ⟨T0 ⊓ ⨅ p ∈ D, LinearMap.ker (LinearMap.proj p), fun f => by simp⟩
  obtain ⟨Q1, hQ1⟩ : ∃ Q1 : Set ((S → E) → ℝ),
      ∀ q, q ∈ Q1 ↔ ∃ p ∉ D, ∃ a : E →L[ℝ] ℝ, q = fun w => a (w p) := ⟨_, fun _ => Iff.rfl⟩
  have hQ : Q1 ⊆ pointForms S E := fun q hq => by
    obtain ⟨p, -, a, rfl⟩ := (hQ1 q).1 hq
    exact ⟨p, a, rfl⟩
  have hsep (w) (hw : w ∈ U0) (h1 : bundleOperator J u (fun p => -(I p).comp (I p)) A w ∈ T1)
      (h2 : ∀ q ∈ Q1, q w = 0) : w = 0 := by
    have hw' := (hU' w).1 hw
    exact eq_zero_of_bundleOperator_eq_zero hu hπ hA hD hw'.1
      (fun p => by rw [neg_apply, ContinuousLinearMap.comp_apply, hw'.2.1, neg_neg])
      ((hT1 _).1 h1).2 fun p hp => SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
        fun a => h2 _ ((hQ1 _).2 ⟨p, hp, a, rfl⟩)
  obtain ⟨b, hb, hbT, hbQ⟩ := R.exists_framing_of_span hR hF hQ (T1 := T1) (fun f hf => by
    obtain ⟨w, hw, h, hh, hO, hwh⟩ := exists_bundleOperator_add_eq hu hπ hA
      isClosed_closure.isOpen_compl hD ((hT' f).1 hf)
    have h1 : f - bundleOperator J u (fun p => -(I p).comp (I p)) A w = h := by
      rw [sub_eq_iff_eq_add']
      exact (funext hwh).symm
    refine ⟨w, (hU' w).2 (hsec ▸ hw), h1 ▸ (hT1 h).2 ⟨(hT' h).2 hh, fun p hp => ?_⟩⟩
    by_contra hp'
    exact hO (subset_tsupport _ hp') (subset_closure hp))
    fun w hw h => hsep w hw (h ▸ T1.zero_mem)
  have h1 : ∃ g : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      g.IsComplexFraming (bundleOperator J u (fun p => -(I p).comp (I p)) A) (fun w p => I p (w p))
        (fun h p => (I p).comp (h p)) U0 T0 (pointForms S E) ∧ (∀ j, g.ψ j ∈ T1) ∧
          ∀ i, (fun w => g.Q w i) ∈ Q1 := by
    refine exists_isComplexFraming_of_separating hb hbT hbQ (fun f hf => ((hT1 f).1 hf).1) hQ
      hR.isLinearMap
      ⟨fun _ _ => funext fun _ => map_add _ _ _, fun _ _ => funext fun _ => map_smul _ _ _⟩
      (fun w hw => (hU' _).2 (hI.2 w ((hU' w).1 hw))) (fun w hw => funext ((hU' w).1 hw).2.1)
      ⟨fun _ _ => funext fun _ => ContinuousLinearMap.comp_add _ _ _,
        fun _ _ => funext fun _ => ContinuousLinearMap.comp_smul _ _ _⟩ (fun f hf => ?_)
      (fun f hf => ?_) (fun w hw => funext (hc w ((hU' w).1 hw))) (fun q hq => ?_) hsep
      fun q hq => ?_
    · obtain ⟨h1, h2⟩ := (hT1 f).1 hf
      exact (hT1 _).2 ⟨(hT' _).2 (comp_mem_bundleForms hu.contMDiff hI.1 (fun _ _ => rfl)
        ((hT' f).1 h1)), fun p hp => by rw [h2 p hp, ContinuousLinearMap.comp_zero]⟩
    · exact funext fun p => ContinuousLinearMap.ext fun v =>
        neg_eq_iff_eq_neg.1 (((hT' f).1 ((hT1 f).1 hf).1).2 p v).1
    · obtain ⟨p, -, a, rfl⟩ := (hQ1 q).1 hq
      exact ⟨fun _ _ => map_add _ _ _, fun _ _ => map_smul _ _ _⟩
    · obtain ⟨p, hp, a, rfl⟩ := (hQ1 q).1 hq
      exact (hQ1 _).2 ⟨p, hp, -a.comp (I p), rfl⟩
  obtain ⟨g, hg, hgT, hgQ⟩ := h1
  obtain ⟨k, l, ψ, Q, N, rfl, hQ, hg⟩ := hg
  rw [hU, hT] at hg
  refine ⟨k, l, ψ, Q, N, fun j => ?_, fun w w' hw => funext fun j => ?_,
    fun w hw => hQ w ((hU' w).2 hw), hg⟩
  · have h1 : ψ j ∈ T1 := by
      simpa [Border.ofComplex, Border.ψ, divNat_finProdFinEquiv] using hgT (finProdFinEquiv (j, 0))
    exact ((hT1 _).1 h1).2
  · have h1 (q) (hq : q ∈ Q1) : q w = q w' := by
      obtain ⟨p, hp, a, rfl⟩ := (hQ1 q).1 hq
      exact congrArg a (hw p hp)
    refine Complex.ext (h1 (fun w => (Q w j).re) ?_) (h1 (fun w => (Q w j).im) ?_)
    · simpa [Border.ofComplex, Border.Q, divNat_finProdFinEquiv] using hgQ (finProdFinEquiv (j, 0))
    · simpa [Border.ofComplex, Border.Q, divNat_finProdFinEquiv] using hgQ (finProdFinEquiv (j, 1))

end BareCurves
