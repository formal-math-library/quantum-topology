/-
Solutions of equations on a punctured surface that are near an equation with one solution.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.SmallEnds
import Canon.Lemmas.EmbeddedContact.Nearby.SolutionLimit
import Canon.Lemmas.EmbeddedContact.Nearby.WeakJet

/-!
# Solutions of nearby equations

On a punctured surface let `df(Y) + i df(i Y) = R (z, f, df)` have only one small solution `f`.
Then the small solutions of the equations that converge to it are near `f`.

## Main results

* `EmbeddedContact.exists_forall_eventually_norm_sub_le`: they are near `f` with their derivatives.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter MeasureTheory Metric Set
open FurtherProofs.InstantonKnot
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ}

/-- Neighbourhoods of the punctures cover the surface off a compact set. -/
theorem exists_isCompact_of_punctures [CompactSpace v.Domain] {N : v.Domain → Set v.Domain}
    (hN : ∀ p ∈ v.punctures, N p ∈ 𝓝[≠] p) :
    ∃ Q ⊆ v.interior, IsCompact Q ∧ ∀ z ∈ v.interior \ Q, ∃ p ∈ v.punctures, z ∈ N p := by
  choose! U hUo hpU hUN using fun p hp => mem_nhdsWithin.1 (hN p hp)
  have ho : IsOpen (⋃ p ∈ v.punctures, U p) := isOpen_biUnion hUo
  refine ⟨(⋃ p ∈ v.punctures, U p)ᶜ, fun z hz hzp => hz (mem_biUnion hzp (hpU z hzp)),
    ho.isClosed_compl.isCompact, fun z hz => ?_⟩
  obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (not_not.1 hz.2)
  exact ⟨p, hp, hUN p hp ⟨hzp, fun h => hz.1 (h ▸ hp)⟩⟩

variable [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] (hY : IsSurfaceField v σ l Y)
  {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ}
  (hS : ∀ p ∈ v.punctures, Continuous (fun x : ℝ × ℝ => S p x.1 x.2) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    IsSymmetricLoop (S p s) ∧ IsNondegeneratePotential (S p s))
  {θ : v.Domain → ℂ} (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior)

include hY hS hθ hθs

/-- **Solutions of nearby equations are near the only solution.** -/
theorem exists_forall_eventually_norm_sub_le : ∃ η₀ ε₀ : ℝ, 0 < η₀ ∧ 0 < ε₀ ∧
    ∀ {K ε η r r₁ : ℝ} {R : v.Domain → ℂ × ℂ × ℂ → ℂ} {R' : ℕ → v.Domain → ℂ × ℂ × ℂ → ℂ}
      {f : v.Domain → ℂ} {s : v.Domain → ℝ}, ε ≤ ε₀ → η < η₀ → 0 < r → r < r₁ →
      (∀ p ∈ v.punctures, s p ∈ Icc (0 : ℝ) 1) →
      IsThinLimit hY (fun p => S p (s p)) K ε r₁ η R R' f → IsOnlySolution hY θ r R f →
      (∃ η' < η₀, ∀ p ∈ v.punctures, ∀ κ > 0, ∃ N ∈ 𝓝[≠] p,
        IsNearlyLinear v σ l (S p) p N r₁ η' ε κ R) →
      ∀ κ > 0, ∀ᶠ n in atTop, ∀ f', IsTermSolution v Y (R' n) f' →
        (∀ z ∈ v.interior, ‖fieldJet Y f' z‖ ≤ r) →
        ∫ z : surface v, (θ z * f' z).re ∂(surfaceMetric hY).volume = 0 →
          ∀ z ∈ v.interior, ‖fieldJet Y f' z - fieldJet Y f z‖ ≤ κ := by
  obtain ⟨ε₁, hε₁, H₁⟩ := exists_subseq_tendstoUniformlyOn hY
  obtain ⟨η₀, ε₂, hη₀, hε₂, H₂⟩ := exists_forall_norm_fieldJet_le_of_isNearlyLinear hY hS
  refine ⟨η₀, min ε₁ ε₂, hη₀, lt_min hε₁ hε₂, fun {K ε η r r₁ R R' f s} hε hη hr hr₁ hs hR hf hend
    κ hκ => ?_⟩
  by_contra hcon
  obtain ⟨φ, hφ, hcon⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push Not at hcon
  choose f' hf' hr' hθ' z hz hzκ using hcon
  obtain ⟨δ, γ, hδ, -, -, hb⟩ := hR.exists_bound
  have hδR (n : ℕ) (z : v.Domain) (hz : z ∈ v.interior) (q : ℂ × ℂ × ℂ) (hq : ‖q‖ < r₁) :
      ‖R' n z q - R z q‖ ≤ δ n := (((hb z hz).2 n q hq).1).trans (min_le_left _ _)
  -- the limit of a subsequence
  obtain ⟨ψ, g, hψ, hg, hgr, hlim⟩ := H₁ hr₁ (hR.isTameTerm.mono (hε.trans (min_le_left _ _)))
    (fun n => (hR.isTameTerm_of_nat (φ n)).mono (hε.trans (min_le_left _ _)))
    (hδ.comp hφ.tendsto_atTop) (fun n => hδR (φ n)) hf' hr'
  have hpt (z : v.Domain) (hz : z ∈ v.interior) :
      Tendsto (fun n => fieldJet Y (f' (ψ n)) z) atTop (𝓝 (fieldJet Y g z)) :=
    (hlim {z} (singleton_subset_iff.2 hz) isCompact_singleton).tendsto_at rfl
  have hgθ : ∫ z : surface v, (θ z * g z).re ∂(surfaceMetric hY).volume = 0 := by
    have hi := (memLp_one_iff_integrable.1 (memLp_of_tsupport_subset hY hθ hθs 1)).norm.mul_const r
    refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _
      (F := fun n (z : surface v) => (θ z * f' (ψ n) z).re) (fun n => ?_) hi
      (fun n => .of_forall fun z => ?_) (.of_forall fun z => ?_)) ?_
    · have hc : Continuous fun z : surface v => f' (ψ n) z :=
        (hf' (ψ n)).contMDiffOn.continuousOn.comp_continuous continuous_subtype_val fun z => z.2
      exact (continuous_re.comp ((hθ.comp continuous_subtype_val).mul hc)).aestronglyMeasurable
    · refine (abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hr' (ψ n) z z.2)) (norm_nonneg _)
    · exact (continuous_re.tendsto _).comp
        (((continuous_fst.tendsto _).comp (hpt z z.2)).const_mul _)
    · simp only [hθ', tendsto_const_nhds]
  have hgf : ∀ z ∈ v.interior, fieldJet Y g z = fieldJet Y f z := fun z hz => by
    have h1 : g =ᶠ[𝓝 z] f := by
      filter_upwards [(surface v).2.mem_nhds hz] with w hw
      exact hf.eq_of_isTermSolution g hg hgr hgθ w hw
    rw [fieldJet, fieldJet, h1.eq_of_nhds, h1.mfderiv_eq]
  -- the ends
  have hε' : ε ≤ ε₂ := hε.trans (min_le_right _ _)
  obtain ⟨κ', hκ', H₂⟩ := H₂ K r r₁ hr hr₁ (κ / 2) (half_pos hκ)
  obtain ⟨η₁, hη₁, n₀, hn⟩ := hR.exists_isNearlyLinear hs hη hend
  obtain ⟨η₂, hη₂, hend⟩ := hend
  have hN : ∀ p ∈ v.punctures, ∃ N ∈ 𝓝[≠] p, ∀ z ∈ N, ‖fieldJet Y f z‖ ≤ κ / 2 ∧
      ∀ n, n₀ ≤ φ n → ‖fieldJet Y (f' n) z‖ ≤ κ / 2 := fun p hp => by
    obtain ⟨N₁, hN₁, h1⟩ := hn p hp κ' hκ'
    obtain ⟨N₂, hN₂, h2⟩ := hend p hp κ' hκ'
    obtain ⟨N₁', hN₁', h1'⟩ := H₂ p hp N₁ hN₁
    obtain ⟨N₂', hN₂', h2'⟩ := H₂ p hp N₂ hN₂
    exact ⟨N₁' ∩ N₂', inter_mem hN₁' hN₂', fun z hz =>
      ⟨h2' R (hR.isTameTerm.mono hε') (h2.mono hη₂.le hε' le_rfl) f hf.toIsTermSolution
        (fun z hz => (hf.exists_lt.choose_spec.2 z hz).trans hf.exists_lt.choose_spec.1.le) z hz.2,
      fun n hn => h1' _ ((hR.isTameTerm_of_nat _).mono hε') ((h1 _ hn).mono hη₁.le hε' le_rfl) _
        (hf' n) (hr' n) z hz.1⟩⟩
  choose! N hN hNκ using hN
  obtain ⟨Q, hQ, hQc, hQN⟩ := exists_isCompact_of_punctures hN
  obtain ⟨n, hnQ, hn⟩ := ((Metric.tendstoUniformlyOn_iff.1 (hlim Q hQ hQc) κ hκ).and
    (eventually_ge_atTop n₀)).exists
  refine (hzκ (ψ n)).not_ge ?_
  by_cases hzQ : z (ψ n) ∈ Q
  · have h1 := (hnQ _ hzQ).le
    rwa [hgf _ (hz _), dist_comm, dist_eq_norm] at h1
  · obtain ⟨p, hp, hzp⟩ := hQN _ ⟨hz (ψ n), hzQ⟩
    have hφn : n₀ ≤ φ (ψ n) := hn.trans ((hψ.id_le n).trans (hφ.id_le _))
    obtain ⟨h1, h2⟩ := hNκ p hp _ hzp
    have h3 := h2 (ψ n) hφn
    linarith [norm_sub_le (fieldJet Y (f' (ψ n)) (z (ψ n))) (fieldJet Y f (z (ψ n)))]

end EmbeddedContact
