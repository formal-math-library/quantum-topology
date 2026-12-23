/-
Continuous functions of the branches that separate branches with different labels.
-/
import Canon.Lemmas.BareCurves.AreaLimit
import Canon.Lemmas.BareCurves.Exact.CarriedLabels
import Canon.Lemmas.BareCurves.ImmersedArea
import Canon.Lemmas.BareCurves.Labels
import Canon.Lemmas.BareCurves.Sheets.Unordered

/-!
# Numbers that separate branches

The mean of a function of the labels depends continuously on the map and the branch.  Finitely many
such means separate the branches of an immersed map that have different labels.

## Main results

* `BareCurves.Labels.isContinuous_integral`: the means of functions of the labels are continuous.
* `BareCurves.Labels.exists_isContinuous`: numbers that separate branches with different labels.
-/

open Filter Function Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Labels

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} {V : Type} [NormedAddCommGroup V] {w : X → V} {N : ℕ} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The means of a function of the labels** depend continuously on the map and the branch. -/
theorem isContinuous_integral {L : Set X} (D : Labels σ J L N F)
    {μ : ℝ → ∀ u : BareMap L, Measure u.carrier} (hμ : HasLimits σ J μ) (hw : Continuous w)
    {Φ : V × F → ℝ} (hΦ : UniformContinuous Φ) {B : ℝ} (hB : ∀ x, |Φ x| ≤ B) :
    D.IsContinuous fun t v k => ∫ p, Φ (w (v.toFun p), D.label t v k p) ∂μ t v := by
  intro t u k P
  have hc (t) (v : BareMap L) (l : Fin N) :
      Continuous fun p => Φ (w (v.toFun p), D.label t v l p) :=
    hΦ.continuous.comp ((hw.comp v.continuous_toFun).prodMk (D.contMDiff t v l).continuous)
  have h1 : Tendsto Prod.fst (D.near t u k P) (𝓝 t ×ˢ nearly (σ t) (J t) u P) :=
    tendsto_fst.mono_left inf_le_left
  refine hμ.tendsto_integral h1 (fun x => hc _ x.1.2.1 x.2) (.of_forall fun x p => hB _) (hc t u k)
    fun O hO hP ε hε => ?_
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuous_iff.1 hΦ ε hε
  have hU : IsOpen {x : u.carrier × X | ‖w x.2 - w (u.toFun x.1)‖ < δ} :=
    isOpen_lt ((hw.comp continuous_snd).sub
      (hw.comp (u.continuous_toFun.comp continuous_fst))).norm continuous_const
  have h3 : ∀ᶠ q in u.exactApproach P,
      BareMap.IsExactOff O {x : u.carrier × X | ‖w x.2 - w (u.toFun x.1)‖ < δ} q.2 :=
    eventually_isCloseOff tendsto_id hO hP hU fun p => by simpa using hδ
  have h4 : ∀ᶠ x in D.near t u k P, ∀ p ∉ O,
      ‖D.label x.1.1 x.1.2.1 x.2 (x.1.2.2 p) - D.label t u k p‖ ≤ δ / 2 :=
    mem_near.2 ⟨O, hO, hP, δ / 2, half_pos hδ, .of_forall fun _ _ h => h⟩
  filter_upwards [(tendsto_snd.comp h1).eventually (h3.filter_mono inf_le_left), h4]
    with x h5 h6 p hp
  rw [← Real.dist_eq]
  refine (h2 ?_).le
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨h5.2.1 p hp, (h6 p hp).trans_lt (half_lt_self hδ)⟩

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- **Numbers that separate branches**: they depend continuously on the map and the branch, and
branches of the immersed map `u` with different labels have different numbers. -/
theorem exists_isContinuous (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (D : Labels σ J (range i) N F) {t : ℝ} {u : BareMap (range i)}
    (hu : IsNearlyHolomorphic (σ t) (J t) u)
    (hu' : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {S : Set u.carrier} (hS : S.Finite)
    (huS : ∀ p ∉ S, ∀ q, u.toFun q = u.toFun p → q = p) :
    ∃ (m : ℕ) (I : ℝ → BareMap (range i) → Fin N → Fin m → ℝ), D.IsContinuous I ∧
      ∀ k k', I t u k = I t u k' → D.label t u k = D.label t u k' := by
  obtain ⟨μ, hμ, hμ'⟩ := exists_areaMeasures hw hJ hσ hσ' hi hc
  have hJt := (hJ t).isAlmostComplexStructure
  have := hμ.1 t u
  have : (μ t u).IsOpenPosMeasure := (hμ' t u hu.1
    (hu.areaDensity_nonneg hJt (hσ t))).isOpenPosMeasure hu hJt (hσ t) fun p _ => .of_forall hu'
  have := u.neBot_punctured
  -- a function for two branches
  have h1 (k : Fin N × Fin N) : ∃ (Φ : V × F → ℝ) (r : ℝ), UniformContinuous Φ ∧ (∀ x, |Φ x| ≤ r) ∧
      (∫ p, Φ (w (u.toFun p), D.label t u k.1 p) ∂μ t u =
        ∫ p, Φ (w (u.toFun p), D.label t u k.2 p) ∂μ t u →
          D.label t u k.1 = D.label t u k.2) := by
    by_cases h : D.label t u k.1 = D.label t u k.2
    · exact ⟨0, 0, uniformContinuous_const, by simp, fun _ => h⟩
    obtain ⟨p₀, hp₀, -, hS₀⟩ := (dense_univ.sdiff_finite hS).inter_open_nonempty _
      (isOpen_ne_fun (D.contMDiff t u k.1).continuous (D.contMDiff t u k.2).continuous)
      (Function.ne_iff.1 h)
    have hf (l : Fin N) : Continuous fun p => (w (u.toFun p), D.label t u l p) :=
      (hw.contMDiff.continuous.comp u.continuous_toFun).prodMk (D.contMDiff t u l).continuous
    have h2 : (w (u.toFun p₀), D.label t u k.1 p₀) ∈
        (range fun p => (w (u.toFun p), D.label t u k.2 p))ᶜ := by
      rintro ⟨p, hp⟩
      obtain rfl := huS p₀ hS₀ p (hw.isEmbedding.injective (congrArg Prod.fst hp))
      exact hp₀ (congrArg Prod.snd hp).symm
    obtain ⟨r, hr, h3⟩ := Metric.isOpen_iff.1 (isCompact_range (hf k.2)).isClosed.isOpen_compl _ h2
    have hΦ : UniformContinuous fun x => max 0 (r - dist x (w (u.toFun p₀), D.label t u k.1 p₀)) :=
      (((LipschitzWith.const r).sub (LipschitzWith.dist_left _)).const_max 0).uniformContinuous
    refine ⟨_, r, hΦ, fun x => ?_, fun h4 => (ne_of_gt ?_ h4).elim⟩
    · rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le hr.le (sub_le_self _ dist_nonneg)
    · exact (integral_eq_zero_of_ae (.of_forall fun p => max_eq_left (sub_nonpos.2 (le_of_not_gt
        fun h5 => h3 h5 ⟨p, rfl⟩)))).trans_lt
          ((hΦ.continuous.comp (hf k.1)).integral_pos_of_hasCompactSupport_nonneg_nonzero
            (HasCompactSupport.of_compactSpace _) (fun p => le_max_left _ _) (x := p₀)
              (by simpa using hr))
  choose Φ r hΦ hr h1 using h1
  refine ⟨N * N, fun t v k j => ∫ p, Φ (finProdFinEquiv.symm j) (w (v.toFun p), D.label t v k p)
    ∂μ t v, fun t v k P => tendsto_pi_nhds.2 fun j => ?_, fun k k' h => h1 (k, k') ?_⟩
  · exact D.isContinuous_integral hμ hw.contMDiff.continuous (hΦ _) (hr _) t v k P
  · simpa using congrFun h (finProdFinEquiv (k, k'))

end BareCurves.Labels
