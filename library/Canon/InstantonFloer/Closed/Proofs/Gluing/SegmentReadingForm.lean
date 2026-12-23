/-
Forms to read the moduli space of a contraction with.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ReadingForm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GradientFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParametrisedReading

/-!
# Forms to read the moduli space of a contraction with

At a point of the moduli space of a contraction the vectors of sign one are a ray.  If the
parameter moves along it, the parameter reads the point.  If not, the vector of the ray is a
kernel vector of the linearisation in the path alone.  As the start is irreducible so is every
time, so this vector is not pure gauge at some time, and a form orthogonal to the orbit there is
positive on it.

## Main results

* `FarTopology.InstantonClosed.isIrreducible_of_contraction_start`: every time is irreducible.
* `FarTopology.InstantonClosed.exists_readingForm_segment`: the parameter and the form at each
  point, as `FarTopology.InstantonClosed.exists_parameterReading` asks for.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {F : ℝ → ℝ → OrientedFrame o}

/-- **A solution of a contraction which starts irreducible is irreducible at every time.** -/
theorem isIrreducible_of_contraction_start {r R N : ℝ} {ρ : ℝ → P.Element}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F r t) x a b)
    (hFe : ∀ t, R ≤ |t| → F r t = e) (hρ : ∀ t, c r t = (ρ t).1) (hN : ∀ t, P.norm (ρ t) ≤ N)
    {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β) (hirr : IsIrreducible e α)
    {A : ℝ → Form M} (hA : IsPathSolution e (F r) (contractionGradient H K T c r) α β A)
    (t : ℝ) : IsIrreducible (F r t) (A t) := fun k hk hfix => by
  have hsol : ∀ {α β : Form M} {Z : ℝ → Form M},
      IsPathSolution e (F r) (contractionGradient H K T c r) α β Z →
        IsMovingSolution e (F r) (contractionGradient H K T c r) Z := fun h =>
    isMovingSolution_of_pathField (isSmoothFramePath_of_smooth hF) h.2.1 h.1
      fun s => funext fun a => funext fun x => h.2.2.1 s a x
  have hk' := isPathSolution_gaugeTransform hF hFe hk
    (fun s B hB => contractionGradient_gaugeTransform H K T c hk r s hB) hα hβ hA
  obtain ⟨C, hC⟩ := exists_l2_contractionGradient_sub_le (T := T) H K hρ hN
  have heq := eq_of_movingSolution_of_eq (isSmoothFramePath_of_smooth hF)
    (fun s _ hB => continuous_contractionGradient H K hρ s hB) hC (hsol hk') (hsol hA) hfix
  exact hirr k hk (funext fun a => funext fun x => tendsto_nhds_unique
    (tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop (heq ▸ hk').2.2.2.1 a x)
    (tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hA.2.2.2.1 a x))

variable [ConnectedSpace M] {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}

/-- **The forms to read the moduli space of a contraction with**: at each point a combination of
the parameter and a product with a form orthogonal to the orbit that is positive on the vectors of
sign one. -/
theorem exists_readingForm_segment (hsw : HasSwitchableSolutions H K T c F d a z) {R : ℝ}
    {ρ : ℝ → ℝ → P.Element}
    (hF : ∀ r a b, IsSmoothFamily fun t x => e.transition (F r t) x a b)
    (hFe : ∀ r t, R ≤ |t| → F r t = e) (hρ : ∀ r t, c r t = (ρ r t).1)
    (hN : ∀ r, ∃ N, ∀ t, P.norm (ρ r t) ≤ N) (x : parametrisedModuli H K T c F d a z) :
    ∃ (b t : ℝ) (h : Form M), IsConnection h ∧
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (fun i y => covDeriv (F x.1.1 t) (pathForm x.1.2 t) ψ i y) h = 0) ∧
      ∀ τ k, IsPositiveParameterTangent H K T c F d a z x.1 τ k →
        0 < b * τ + l2Inner e (k t).2 h := by
  by_cases hex : ∃ τ k, IsPositiveParameterTangent H K T c F d a z x.1 τ k
  swap
  · exact ⟨0, 0, 0, fun _ => ⟨contMDiff_const, fun _ => rfl⟩, fun _ _ => by simp [l2Inner],
      fun τ k hk => absurd ⟨τ, k, hk⟩ hex⟩
  obtain ⟨τ, k, hk⟩ := hex
  by_cases hτ : τ = 0
  swap
  · refine ⟨τ, 0, 0, fun _ => ⟨contMDiff_const, fun _ => rfl⟩, fun _ _ => by simp [l2Inner],
      fun τ' k' hk' => ?_⟩
    obtain ⟨s, hs, rfl, rfl⟩ := hk.exists_pos_eq_smul hsw hk'
    rw [show τ * (s * τ) = s * (τ * τ) by ring]
    simp only [l2Inner, Pi.zero_apply, inner_zero_right, Finset.sum_const_zero, integral_zero,
      add_zero]
    exact mul_pos hs (mul_self_pos.2 hτ)
  subst hτ
  obtain ⟨hks, hz, g, hg, hA, Q, m, hfr, hpos, -⟩ := id hk
  have hne : k ≠ 0 := fun h0 => by
    rw [h0, mul_zero, add_zero] at hpos
    exact absurd (congrFun (hfr.2.Q_zero (Submodule.zero_mem _)) (1 : Fin 2)) hpos.ne'
  rw [parametrisedLinearization_zero] at hz
  obtain ⟨N, hN⟩ := hN x.1.1
  have hir := isIrreducible_of_contraction_start (hF _) (hFe _) (hρ _) hN (isConnection_rep d a)
    (isConnection_gaugeTransform e hg (isConnection_rep d z)) (isIrreducible_rep d a) hA
  have hR : ∀ t, max R 0 ≤ |t| → F x.1.1 t = e := fun t ht =>
    hFe _ t ((le_max_left _ _).trans ht)
  have h0 : (0 : ℝ) ≤ max R 0 := le_max_right _ _
  obtain ⟨t, ht⟩ : ∃ t, ¬∃ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ ∧
      (∀ y, (ψ y).re = 0) ∧ (k t).2 = covDeriv (F x.1.1 t) (pathForm x.1.2 t) ψ := by
    by_contra hall
    push Not at hall
    refine hne (eq_zero_of_forms_pureGauge (hF _)
      (hasChainRule_contractionGradient H K (hρ _) _)
      (fun _ hg t _ hB => contractionGradient_gaugeTransform H K T c hg _ t hB) h0
      (fun t ht => ?_) (fun t ht => ?_) hA
      (fun t₀ => eventually_mul_le_integral_covDeriv e (hF _) hA.2.1 hA.1 (hir t₀)) hks hz hall)
    · rw [hR t (by rw [abs_of_nonpos (by linarith)]; linarith),
        hR _ (by rw [abs_neg, abs_of_nonneg h0])]
    · rw [hR t (ht.trans (le_abs_self t)), hR _ (le_abs_self _)]
  obtain ⟨h, hh, horth, hpos'⟩ := exists_form_pos e (F x.1.1 t) (hA.1 t)
    (fun i => ⟨contMDiff_slice (F := fun r y => (k r).2 i y) (hks.2.1 i) t,
      fun y => (hks.2.2.1 t y).2 i⟩) ht
  refine ⟨0, t, h, hh, horth, fun τ' k' hk' => ?_⟩
  obtain ⟨s, hs, -, rfl⟩ := hk.exists_pos_eq_smul hsw hk'
  rw [zero_mul, zero_add]
  simp only [Pi.smul_apply, Prod.smul_snd, l2Inner, real_inner_smul_left, ← Finset.mul_sum,
    integral_const_mul]
  exact mul_pos hs hpos'

end FarTopology.InstantonClosed

end
