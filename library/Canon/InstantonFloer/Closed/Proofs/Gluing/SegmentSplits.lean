/-
The pieces of broken limits along a regular segment of coefficients.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContractionPieces
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentDecay
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPotentials
import Canon.InstantonFloer.Closed.Proofs.Grading.ParameterReducibleValue

/-!
# Broken limits along a segment

Along a regular contraction at fixed frames with no negative value where it rests, a solution from
an irreducible into a reducible point has no negative value and one of value minus one between
irreducible points has no kernel with the parameter.  So a limit of points broken into a moving
trajectory and a solution consists of a trajectory of index one and an exceptional solution.

## Main results

* `FarTopology.InstantonClosed.pieces_of_broken_segment`: the pieces, broken before and after.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {F : ℝ → OrientedFrame o}
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π) {δ : ℝ}
  (hδ : IsShift P π δ) {f : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hT : 1 ≤ T) (hF : IsSmoothFramePath e F) (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
  {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ) (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0)
  (hreg : IsRegularContraction H K T (fun r t => (σ (r, t)).1) fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => σ (s, t)) r = 0)
  (hleast : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) p q w →
      -1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hnonneg : ∀ r ∈ Icc (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ p ∈ criticalSet P π,
    ∀ q ∈ criticalSet P π, ∀ w,
      IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) p q w →
        0 ≤ pathValue P π f p q)

include hM hπ hδ hinv hadd hT hF hFe hσ hσout hreg hrest hleast hnonneg

/-- **The pieces of limits broken along a regular segment**: the hypotheses of
`exists_brokenHalfLines` on limits broken before and after. -/
theorem pieces_of_broken_segment (d : OrientationData P π) (a z : IrreducibleCriticalClass P π)
    (u : ℕ → parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z)
    (S : ℕ → ℝ) (L L' : ℝ → Form M) :
    ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ k ∈ gaugeGroup M,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
      ((∃ t, L t ≠ d.rep a) → InstantonFloer.Closed.IsFlowLine P π (d.rep a) η L →
        IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r₀) η
          (gaugeTransform e k (d.rep z)) L' →
        (∀ j v, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv v
          (formVelocity^[j] (fun t i y => (u n).1.2 (t, y) i) t i) y -
            e.iteratedDeriv v (formVelocity^[j]
              (fun q => preglue η L L' (S n / 2) (q + S n / 2)) t i) y‖ ≤ ε) →
        ∃ b, ∃ h ∈ gaugeGroup M, η = gaugeTransform e h (d.rep b) ∧ HasIndexOne P π L ∧
          (r₀, fun t => gaugeTransform (F t) (fun y => star (h y)) (L' t)) ∈
            exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b z) ∧
      ((∃ t, L' t ≠ gaugeTransform e k (d.rep z)) →
        IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r₀) (d.rep a) η L →
        InstantonFloer.Closed.IsFlowLine P π η (gaugeTransform e k (d.rep z)) L' →
        (∀ j v, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv v
          (formVelocity^[j] (fun t i y => (u n).1.2 (t, y) i) t i) y -
            e.iteratedDeriv v (formVelocity^[j]
              (fun q => preglue η L L' (S n / 2) (q - S n / 2)) t i) y‖ ≤ ε) →
        ∃ b, ∃ h ∈ gaugeGroup M, η = gaugeTransform e h (d.rep b) ∧
          (r₀, L) ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a b ∧
          HasIndexOne P π fun t => gaugeTransform e (fun y => star (h y)) (L' t)) := by
  have hindex : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ g ∈ gaugeGroup M, ∀ B,
      IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) (d.rep a)
          (gaugeTransform e g (d.rep z)) B →
        (∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
          parametrisedLinearization e (fun _ => F)
            (contractionGradient H K T fun r t => (σ (r, t)).1) r B τ₀ v₀ = 0 ∧
          ∀ τ, ∀ u ∈ sections e, parametrisedLinearization e (fun _ => F)
              (contractionGradient H K T fun r t => (σ (r, t)).1) r B τ u = 0 →
            ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀) →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 :=
    fun r hr g hg B hB hline => pathValue_nonpos_of_line hF.smooth hT hσ (fun _ _ _ => rfl) hσout
      hFe hB hδ hM hπ.1 hadd ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
      ⟨gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z),
        isIrreducible_gaugeTransform (isIrreducible_rep d z) hg⟩ hreg hrest hr hline
  have hkernel : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ p ∈ criticalSet P π, IsIrreducible e p →
      ∀ q ∈ criticalSet P π, IsIrreducible e q → ∀ B,
        IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) p q B →
        pathValue P π f p q = -1 → ∀ τ, ∀ u ∈ sections e,
          parametrisedLinearization e (fun _ => F)
              (contractionGradient H K T fun r t => (σ (r, t)).1) r B τ u = 0 →
            τ = 0 ∧ u = 0 := fun r hr p hp hpi q hq hqi B hB hval => by
    have hmid : r ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
      by_contra hmid
      linarith [hnonneg r (Ioo_subset_Icc_self hr) hmid p hp q hq B hB]
    exact (parameterKernel_contraction_value hF.smooth hT hσ (fun _ _ _ => rfl) hσout hFe hB hδ hM
      hπ.1 hadd ⟨hp, hpi⟩ ⟨hq, hqi⟩ (isRegularPair_contraction hF.smooth hσ (fun _ _ _ => rfl)
        hσout hFe hB ⟨hp, hpi⟩ ⟨hq, hqi⟩ hreg hmid)).2.1.2 hval
  have hred : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ p ∈ criticalSet P π, IsIrreducible e p →
      ∀ q ∈ criticalSet P π, ¬ IsIrreducible e q → ∀ w,
        IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) r) p q w →
          0 ≤ pathValue P π f p q := fun r hr p hp hpi q hq hqi w hw => by
    by_cases hmid : r ∈ Ioo (1 / 4 : ℝ) (3 / 4)
    swap
    · exact hnonneg r (Ioo_subset_Icc_self hr) hmid p hp q hq w hw
    obtain ⟨N, hN⟩ := (HasCompactSupport.intro (isCompact_Icc (a := -(T + 1)) (b := T + 1))
      fun t ht => hσout r t (le_of_lt (lt_of_not_ge fun h => ht (abs_le.1 h)))
        : HasCompactSupport fun t => σ (r, t)).exists_bound_of_continuous
          (hσ.continuous.comp (by fun_prop))
    have hpair := hreg r hmid p hp q hq w hw ⟨0, isIrreducible_of_contraction_start
      (F := fun _ => F) hF.smooth hFe (fun t => funext fun _ => rfl) hN hp.1 hq.1 hpi hw 0⟩
    obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ :=
      exists_twoGradient_contraction (H := H) (K := K) hT hσ
        (c := fun r t => (σ (r, t)).1) (fun _ _ _ => rfl) hσout
    obtain ⟨hcol, -⟩ := parameterColumn_contraction_mem_sections hF.smooth hT hσ
      (c := fun r t => (σ (r, t)).1) (fun _ _ _ => rfl) hσout hFe hw hp.1 hq.1
    have hslice : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (Ψ : ℝ × ℝ → X) (x : X),
        ContDiff ℝ ∞ Ψ → (∀ t, T + 1 < |t| → Ψ (r, t) = x) →
          ∀ j, IsBddSmooth j fun t => Ψ (r, t) := fun {X} _ _ Ψ x hΨ hx j => by
      simpa using isBddSmooth_add_of_support x ((hΨ.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
        (r, t))).sub contDiff_const) (a := T + 2)
        (fun t ht => sub_eq_zero.2 (hx t (by linarith))) j
    refine (show (0 : ℝ) ≤ 2 by norm_num).trans (two_le_twoGradient_value_of_reducible hF.smooth
      (by linarith : 0 ≤ T + 2) (fun t ht => hFe t (by linarith)) (hG r)
      (hslice Φ π hΦ fun t ht => (hfar r t ht).1) (hslice Φ' 0 hΦ' fun t ht => (hfar r t ht).2)
      (fun t ht => (hfar r t (by linarith)).1) (fun t ht => (hfar r t (by linarith)).2) hw hM hδ
      hπ.1 (hasOnlyTrivialReducible_of_isAdmissible hπ) hp hq (hπ.2.1 p hp) (hπ.2.1 q hq) hadd hpi
      hqi hcol fun v hv => ?_)
    obtain ⟨τ, v', hv', h⟩ := hpair v hv
    refine ⟨τ, v', hv', fun t => ?_⟩
    rw [← h t, parametrisedLinearization_eq_add_column]
    rfl
  have hone := one_le_value_of_isAdmissible hπ hδ hadd
  have hindexOne : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
      IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
        pathValue P π f p q = 1 → HasIndexOne P π w :=
    fun p hp hpi q hq hqi w hw h => (hasIndexOne_iff_value hδ hadd hp hpi hq hqi hw).2 h
  have hleast' := fun r hr => hleast r (Ioo_subset_Icc_self hr)
  intro r₀ hr₀ η hη k hk hu hS
  refine ⟨fun h₁ h₂ h₃ h₄ => ?_, fun h₁ h₂ h₃ h₄ => ?_⟩
  · exact pieces_of_leftBroken_contraction hinv hindex hone hleast' hindexOne hkernel
      (fun _ => hF.smooth) (fun _ t ht => hFe t ht)
      (fun p hp hpi q hq hqi w hw => (show (2 : ℝ) ≤ 4 by norm_num).trans
        (four_le_potential_drop_of_reducible P π (hasOnlyTrivialReducible_of_isAdmissible hπ) hδ hp
          hpi hq hqi (hπ.2.1 q hq) hw (hπ.2.2 p hp q hq w hw) hadd))
      u S L L' r₀ hr₀ η hη k hk hu hS h₁ h₂ h₃ h₄
  · exact pieces_of_rightBroken_contraction hinv hindex hone hleast' hindexOne hkernel hred
      u S L L' r₀ hr₀ η hη k hk hu hS h₁ h₂ h₃ h₄

end FarTopology.InstantonClosed

end
