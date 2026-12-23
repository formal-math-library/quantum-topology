/-
Signs of normal forms along potentials whose two ends move together.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Flip

/-!
# Signs along potentials with moving ends

The two ends of a potential on the strip move with the time; the second is the first one, or the
first one turned.  If the signs of a border are constant near a time along one family of potentials
with these ends, they are so along all of them.  Where the ends are the same there are the constant
potentials, whose operators are invertible.  The insertion of a zero turns the second end once and
keeps the signs.  So a system of signs is transported along the path, as it is for fixed ends.

## Main results

* `FloerAnalysis.Orientation.value_eq_mul_of_transportSign`: values that are locally constant and
  change by the relative signs are transported.
* `FloerAnalysis.Orientation.continuousOn_modelMap`: the operators of potentials with moving ends
  are continuous.
* `FloerAnalysis.Orientation.IsSignSystem.eventually_eq_of_eventually_eq`: one family decides.
* `FloerAnalysis.Orientation.IsSignSystem.transport_of_moving`: the transport of signs between
  equal ends.
* `FloerAnalysis.Orientation.IsSignSystem.transport_of_shift`: the transport of signs where the
  second end is the first one turned.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

/-- A value of borders that changes at each time by the relative signs and is locally constant
changes along a path of operators by the transported sign. -/
theorem value_eq_mul_of_transportSign {U T : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] {D : ℝ → U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}
    {val : ℝ → Border U T → ℤ}
    (hrel : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ f g : Border U T, f.IsFraming (D τ) U0 T0 Q0 →
      g.IsFraming (D τ) U0 T0 Q0 → val τ g = val τ f * relSign (D τ) U0 T0 Q0 f g)
    (hloc : ∀ τ₀ ∈ Icc (0 : ℝ) 1, ∀ f : Border U T, f.IsFraming (D τ₀) U0 T0 Q0 →
      ∀ᶠ τ in 𝓝[Icc 0 1] τ₀, val τ f = val τ₀ f)
    {f g : Border U T} {σ : ℤ} (hf : f.IsFraming (D 0) U0 T0 Q0) (hg : g.IsFraming (D 1) U0 T0 Q0)
    (hσ : TransportSign D U0 T0 Q0 f g σ) : val 1 g = σ * val 0 f := by
  obtain ⟨-, N, r, b, r0, r1, hm, hfr, -, rfl⟩ := hσ
  have hr := mem_Icc_of_subdivision r0 r1 hm
  have hle : ∀ n : Fin (N + 1), r n.castSucc ≤ r n.succ := fun n =>
    hm.monotone Fin.castSucc_lt_succ.le
  have hseg : ∀ n, val (r n.succ) (b n) = val (r n.castSucc) (b n) := fun n => by
    have hsub : Icc (r n.castSucc) (r n.succ) ⊆ Icc 0 1 := Icc_subset_Icc (hr _).1 (hr _).2
    have hc : ContinuousOn (fun τ => val τ (b n)) (Icc (r n.castSucc) (r n.succ)) := fun τ hτ =>
      continuousWithinAt_const.congr_of_eventuallyEq
        (nhdsWithin_mono τ hsub (hloc τ (hsub hτ) _ (hfr n τ hτ))) rfl
    exact isPreconnected_Icc.constant hc (right_mem_Icc.2 (hle n)) (left_mem_Icc.2 (hle n))
  have hstep : ∀ n : Fin N, val (r n.succ.castSucc) (b n.succ) =
      val (r n.castSucc.castSucc) (b n.castSucc) *
        relSign (D (r n.succ.castSucc)) U0 T0 Q0 (b n.castSucc) (b n.succ) := fun n => by
    rw [← hseg n.castSucc, Fin.succ_castSucc]
    refine hrel _ (hr _) _ _ ?_ (hfr n.succ _ (left_mem_Icc.2 (hle _)))
    have := hfr n.castSucc _ (right_mem_Icc.2 (hle _))
    rwa [Fin.succ_castSucc] at this
  have hlast := hseg (Fin.last N)
  have h0 : (b 0).IsFraming (D 0) U0 T0 Q0 := by
    have := hfr 0 _ (left_mem_Icc.2 (hle 0))
    rwa [Fin.castSucc_zero, r0] at this
  have h1 : (b (Fin.last N)).IsFraming (D 1) U0 T0 Q0 := by
    have := hfr (Fin.last N) _ (right_mem_Icc.2 (hle _))
    rwa [Fin.succ_last, r1] at this
  rw [Fin.succ_last, r1] at hlast
  rw [hrel 1 (right_mem_Icc.2 zero_le_one) _ _ h1 hg, hlast,
    eq_mul_prod_of_step (P := fun n => val (r n.castSucc) (b n)) hstep]
  simp only [Fin.castSucc_zero, r0]
  rw [hrel 0 (left_mem_Icc.2 zero_le_one) _ _ hf h0]
  ring

variable {d : ℕ}

/-- The normal forms depend continuously on the potential, for moving ends, too. -/
theorem continuousOn_modelMap {P : Type*} [TopologicalSpace P] {K : Set P} {a b : P → Fin d → ℝ}
    {S : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : ∀ z ∈ K, IsPotential (a z) (b z) (S z))
    (hc : IsSupContinuous S K) : ContinuousOn (fun z => modelMap d (S z)) K := by
  refine continuousOn_linOperator_of_isSupContinuous (A := fun _ _ => Gauge.mulI d)
    (fun _ _ => continuousOn_const) (fun z hz => (hS z hz).contDiffOn.continuousOn)
    (fun z hz => ?_) (isSupContinuous_const _) hc
  obtain ⟨C, hC⟩ := (hS z hz).exists_bound
  exact ⟨max ‖Gauge.mulI d‖ C, fun x hx => ⟨le_max_left _ _, (hC x hx).trans (le_max_right _ _)⟩⟩

/-- The constant potentials depend continuously on the ends. -/
theorem continuous_diagI : Continuous (diagI : (Fin d → ℝ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := by
  refine continuous_clm_apply.2 fun v => continuous_pi fun k => ?_
  simp only [diagI, CR.diagTerm_apply]
  fun_prop

variable {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
  (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **One family decides.**  If the sign of a border is constant near a time along one family of
potentials, it is so along all families with the same ends. -/
theorem IsSignSystem.eventually_eq_of_eventually_eq (hsgn : IsSignSystem sgn)
    {a b : ℝ → Fin d → ℝ} {K : Set ℝ} (hK : Convex ℝ K) (ha : ∀ τ ∈ K, IsGeneric (a τ))
    (hb : ∀ τ ∈ K, IsGeneric (b τ)) {S S' : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ∀ τ ∈ K, IsPotential (a τ) (b τ) (S τ)) (hS' : ∀ τ ∈ K, IsPotential (a τ) (b τ) (S' τ))
    (hc : IsSupContinuous S K) (hc' : IsSupContinuous S' K) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ K)
    {f f' : StripBorder d} (hf : IsModelFraming f (S τ₀)) (hf' : IsModelFraming f' (S' τ₀))
    (h : ∀ᶠ τ in 𝓝[K] τ₀, sgn (a τ) (b τ) (S' τ) f' = sgn (a τ₀) (b τ₀) (S' τ₀) f') :
    ∀ᶠ τ in 𝓝[K] τ₀, sgn (a τ) (b τ) (S τ) f = sgn (a τ₀) (b τ₀) (S τ₀) f := by
  have hev {S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d}
      (hS : ∀ τ ∈ K, IsPotential (a τ) (b τ) (S τ)) (hc : IsSupContinuous S K)
      (hf : IsModelFraming f (S τ₀)) : ∀ᶠ τ in 𝓝[K] τ₀, IsModelFraming f (S τ) :=
    (realisation d).eventually_isFraming
      (fun τ hτ => (stripModel d).realises _ _ _ (ha τ hτ) (hb τ hτ) (hS τ hτ))
      (fun τ hτ => (stripModel d).isFredholm _ _ _ (ha τ hτ) (hb τ hτ) (hS τ hτ))
      (continuousOn_modelMap hS hc) hτ₀ hf
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hev hS hc hf).and ((hev hS' hc' hf').and h))
  refine Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, fun τ hτ => ?_⟩
  -- the segment from `τ₀` to `τ`
  let γ (s : ℝ) : ℝ := τ₀ + s • (τ - τ₀)
  have hγ : Continuous γ := by fun_prop
  have hγm : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Metric.ball τ₀ ε ∩ K := fun s hs =>
    ((convex_ball τ₀ ε).inter hK).add_smul_sub_mem ⟨Metric.mem_ball_self hε, hτ₀⟩ hτ hs
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- along it the one family is moved to the other
  let H (z p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (1 - z.2) • S (γ z.1) p + z.2 • S' (γ z.1) p
  have hH : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsPotential (a (γ z.1)) (b (γ z.1)) (H z) :=
    fun z hz => convex_isPotential _ _ (hS _ (hγm _ hz.1).2) (hS' _ (hγm _ hz.1).2)
      (sub_nonneg.2 hz.2.2) hz.2.1 (sub_add_cancel 1 z.2)
  have hHc : IsSupContinuous H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    IsSupContinuous.combination (u := fun z : ℝ × ℝ => 1 - z.2) (v := fun z => z.2)
      (S := fun z => S (γ z.1)) (S' := fun z => S' (γ z.1)) (by fun_prop) (by fun_prop)
      (hc.comp (by fun_prop) fun z hz => (hγm _ hz.1).2)
      (hc'.comp (by fun_prop) fun z hz => (hγm _ hz.1).2)
      (fun z hz => (hS _ (hγm _ hz.1).2).exists_bound)
      fun z hz => (hS' _ (hγm _ hz.1).2).exists_bound
  have e0 (x : ℝ) : H (x, 0) = S (γ x) := funext fun p => by simp only [H]; module
  have e1 (x : ℝ) : H (x, 1) = S' (γ x) := funext fun p => by simp only [H]; module
  have hR : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (realisation d).Realises (modelOperator (H z)) (modelMap d (H z)) := fun z hz =>
    (stripModel d).realises _ _ _ (ha _ (hγm _ hz.1).2) (hb _ (hγm _ hz.1).2) (hH z hz)
  have hL : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsFredholm (modelMap d (H z)) := fun z hz =>
    (stripModel d).isFredholm _ _ _ (ha _ (hγm _ hz.1).2) (hb _ (hγm _ hz.1).2) (hH z hz)
  have hLc := continuousOn_modelMap hH hHc
  have hf0 : ∀ x ∈ Icc (0 : ℝ) 1, IsModelFraming f (H (x, 0)) := fun x hx =>
    (e0 x).symm ▸ (hball (hγm x hx)).1
  have hf1 : ∀ x ∈ Icc (0 : ℝ) 1, IsModelFraming f' (H (x, 1)) := fun x hx =>
    (e1 x).symm ▸ (hball (hγm x hx)).2.1
  have hrow {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ∃ s, TransportSign
      (fun t => modelOperator (H (x, t))) (stripSections d) (stripTargets d) (stripForms d) f f' s ∧
        sgn (a (γ x)) (b (γ x)) (S' (γ x)) f' = s * sgn (a (γ x)) (b (γ x)) (S (γ x)) f := by
    have hx' : MapsTo (fun t : ℝ => (x, t)) (Icc 0 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      fun t ht => ⟨hx, ht⟩
    obtain ⟨s, hs⟩ := (realisation d).exists_transportSign (fun t ht => hR _ (hx' ht))
      (fun t ht => hL _ (hx' ht)) (hLc.comp (by fun_prop) hx') f f'
    refine ⟨s, hs, ?_⟩
    have := (hsgn.isModelSign _ _ (ha _ (hγm x hx).2) (hb _ (hγm x hx).2)).transport
      (fun t => H (x, t)) f f' s (fun t ht => hH _ (hx' ht)) (hHc.comp (by fun_prop) hx')
      (hf0 x hx) (hf1 x hx) hs
    rwa [e0, e1] at this
  obtain ⟨s, hs, k0⟩ := hrow h0
  obtain ⟨s', hs', k1⟩ := hrow h1
  obtain rfl := (realisation d).transportSign_eq_of_square (D := fun z => modelOperator (H z)) hR hL
    hLc hf0 hf1 hs hs'
  have g0 : γ 0 = τ₀ := by simp [γ]
  have g1 : γ 1 = τ := by simp [γ]
  rw [g0] at k0
  rw [g1] at k1
  have hs0 : s ≠ 0 := fun h => by
    rcases (hsgn.isModelSign _ _ (ha _ hτ₀) (hb _ hτ₀)).eq_one_or _ _ (hS' _ hτ₀) hf' with e | e <;>
      simp [e, h] at k0
  exact mul_left_cancel₀ hs0 (by rw [← k1, ← k0, (hball hτ).2.2])

/-- The turned ends depend continuously on the ends. -/
theorem continuous_shiftEnd (k : ℤ) : Continuous (shiftEnd k : (Fin d → ℝ) → Fin d → ℝ) :=
  continuous_pi fun i => by
    simp only [shiftEnd]
    split_ifs <;> fun_prop

/-- The diagonal potentials depend continuously on the ends. -/
theorem isSupContinuous_stdPotential {K : Set ℝ} {a b : ℝ → Fin d → ℝ} (ha : ContinuousOn a K)
    (hb : ContinuousOn b K) : IsSupContinuous (fun τ => stdPotential (a τ) (b τ)) K := by
  intro τ₀ hτ₀ ε hε
  have key {c : ℝ → Fin d → ℝ} (hc : ContinuousOn c K) : ∀ᶠ τ in 𝓝[K] τ₀,
      ‖diagI (c τ) - diagI (c τ₀)‖ < ε :=
    (Metric.continuousWithinAt_iff'.1 (continuous_diagI.comp_continuousOn hc τ₀ hτ₀) ε hε).mono
      fun τ h => (dist_eq_norm _ _).symm.trans_lt h
  filter_upwards [key ha, key hb] with τ h1 h2 q _
  set c := Real.smoothTransition q.2
  have hc0 : 0 ≤ c := Real.smoothTransition.nonneg _
  have hc1 : 0 ≤ 1 - c := sub_nonneg.2 (Real.smoothTransition.le_one _)
  calc ‖stdPotential (a τ) (b τ) q - stdPotential (a τ₀) (b τ₀) q‖
      = ‖(1 - c) • (diagI (a τ) - diagI (a τ₀)) + c • (diagI (b τ) - diagI (b τ₀))‖ := by
        simp only [stdPotential, c]
        congr 1
        module
    _ ≤ (1 - c) * ε + c * ε := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc1, Real.norm_of_nonneg hc0]
        gcongr
    _ = ε := by ring

/-- Near each time there are two families of potentials, the second with one more turn at the
right end, and borders of them with equal signs. -/
theorem exists_turned_potentials [NeZero d] (hins : FarFloer.Signs.IsNormalised sgn) (k : ℤ)
    {a : ℝ → Fin d → ℝ} {K : Set ℝ} (ha : ContinuousOn a K) (hag : ∀ τ ∈ K, IsGeneric (a τ))
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ K) :
    ∃ (S S' : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f f' : StripBorder d),
      (∀ τ, IsPotential (a τ) (shiftEnd k (a τ)) (S τ)) ∧
      (∀ τ, IsPotential (a τ) (shiftEnd (k + 1) (a τ)) (S' τ)) ∧ IsSupContinuous S K ∧
      IsSupContinuous S' K ∧ IsModelFraming f (S τ₀) ∧ IsModelFraming f' (S' τ₀) ∧
      ∀ᶠ τ in 𝓝[K] τ₀, sgn (a τ) (shiftEnd (k + 1) (a τ)) (S' τ) f' =
        sgn (a τ) (shiftEnd k (a τ)) (S τ) f := by
  set p : ℝ × ℝ := (1 / 2, 0)
  have hp : p.1 ∈ Ioo (0 : ℝ) 1 := by norm_num [p]
  have hbg : ∀ τ ∈ K, IsGeneric (shiftEnd k (a τ)) := fun τ hτ => (hag τ hτ).shiftEnd k
  have hI (τ : ℝ) := isInsertion_normal (a τ) (shiftEnd k (a τ)) hp
  have hc := isSupContinuous_stdPotential ha ((continuous_shiftEnd k).comp_continuousOn ha)
  obtain ⟨f, q, ℓ, hf, hq⟩ := exists_framing_avoiding (hag τ₀ hτ₀) (hbg τ₀ hτ₀) (hI τ₀).potential
    (finite_range fun _ : Fin 1 => p)
  have hQ := (hI τ₀).isLift_liftForms hq
  have he (τ : ℝ) : shiftEnd ((1 : ℕ) : ℤ) (shiftEnd k (a τ)) = shiftEnd (k + 1) (a τ) := by
    rw [shiftEnd_add, Nat.cast_one, add_comm]
  refine ⟨_, fun τ => normalPotential (a τ) (shiftEnd k (a τ)) p, f, _, fun τ => (hI τ).potential,
    fun τ => he τ ▸ (hI τ).potential', hc, fun σ hσ ε hε => ?_, hf,
    (hI τ₀).isFraming_of_isLift (hag τ₀ hτ₀) (hbg τ₀ hτ₀) hf hQ, ?_⟩
  · simpa [normalPotential] using hc σ hσ ε hε
  · filter_upwards [self_mem_nhdsWithin, (realisation d).eventually_isFraming
      (fun τ hτ => (stripModel d).realises _ _ _ (hag τ hτ) (hbg τ hτ) (hI τ).potential)
      (fun τ hτ => (stripModel d).isFredholm _ _ _ (hag τ hτ) (hbg τ hτ) (hI τ).potential)
      (continuousOn_modelMap (fun τ _ => (hI τ).potential) hc) hτ₀ hf] with τ hτ hfτ
    have := hins _ _ (hag τ hτ) (hbg τ hτ) 1 _ _ _ _ _ (hI τ) f _ hfτ hQ
    rwa [he, one_mul] at this

/-- Where the two ends are the same, the sign of a border is constant near each time. -/
theorem IsSignSystem.eventually_eq (hsgn : IsSignSystem sgn) {a : ℝ → Fin d → ℝ} {K : Set ℝ}
    (hK : Convex ℝ K) (ha : ContinuousOn a K) (hag : ∀ τ ∈ K, IsGeneric (a τ))
    {S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : ∀ τ ∈ K, IsPotential (a τ) (a τ) (S τ))
    (hc : IsSupContinuous S K) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ K) {f : StripBorder d}
    (hf : IsModelFraming f (S τ₀)) :
    ∀ᶠ τ in 𝓝[K] τ₀, sgn (a τ) (a τ) (S τ) f = sgn (a τ₀) (a τ₀) (S τ₀) f := by
  refine hsgn.eventually_eq_of_eventually_eq hK hag hag hS (fun τ _ => isPotential_diagI (a τ)) hc
    (fun σ hσ ε hε => ?_) hτ₀ hf (isModelFraming_noBorder (hag τ₀ hτ₀)) ?_
  · filter_upwards [Metric.continuousWithinAt_iff'.1 (continuous_diagI.comp_continuousOn ha σ hσ)
      ε hε] with τ hτ p _
    exact (dist_eq_norm _ _).symm.trans_le hτ.le
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [FarFloer.Signs.sign_noBorder_eq_one hsgn (hag τ hτ),
      FarFloer.Signs.sign_noBorder_eq_one hsgn (hag τ₀ hτ₀)]

/-- **A sign system is transported** along potentials whose two ends move together. -/
theorem IsSignSystem.transport_of_moving (hsgn : IsSignSystem sgn) {a : ℝ → Fin d → ℝ}
    (ha : ContinuousOn a (Icc 0 1)) (hag : ∀ τ ∈ Icc (0 : ℝ) 1, IsGeneric (a τ))
    {S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential (a τ) (a τ) (S τ)) (hc : IsSupContinuous S (Icc 0 1))
    {f g : StripBorder d} {σ : ℤ} (hf : IsModelFraming f (S 0)) (hg : IsModelFraming g (S 1))
    (hσ : TransportSign (fun τ => modelOperator (S τ)) (stripSections d) (stripTargets d)
      (stripForms d) f g σ) :
    sgn (a 1) (a 1) (S 1) g = σ * sgn (a 0) (a 0) (S 0) f :=
  value_eq_mul_of_transportSign (val := fun τ => sgn (a τ) (a τ) (S τ))
    (fun τ hτ f g => (hsgn.isModelSign _ _ (hag τ hτ) (hag τ hτ)).mul_relSign _ f g (hS τ hτ))
    (fun _ hτ _ => hsgn.eventually_eq (convex_Icc 0 1) ha hag hS hc hτ) hf hg hσ

/-- Where the second end is the first one turned, the sign of a border is constant near each
time. -/
theorem IsSignSystem.eventually_eq_shift (hsgn : IsSignSystem sgn)
    (hins : FarFloer.Signs.IsNormalised sgn) (k : ℤ) {a : ℝ → Fin d → ℝ} {K : Set ℝ}
    (hK : Convex ℝ K) (ha : ContinuousOn a K) (hag : ∀ τ ∈ K, IsGeneric (a τ))
    {S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ∀ τ ∈ K, IsPotential (a τ) (shiftEnd k (a τ)) (S τ)) (hc : IsSupContinuous S K) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ K) {f : StripBorder d} (hf : IsModelFraming f (S τ₀)) :
    ∀ᶠ τ in 𝓝[K] τ₀, sgn (a τ) (shiftEnd k (a τ)) (S τ) f =
      sgn (a τ₀) (shiftEnd k (a τ₀)) (S τ₀) f := by
  rcases d.eq_zero_or_pos with rfl | hd
  · have e (τ : ℝ) : shiftEnd k (a τ) = a τ := Subsingleton.elim _ _
    simp only [e] at hS ⊢
    exact hsgn.eventually_eq hK ha hag hS hc hτ₀ hf
  have := NeZero.mk hd.ne'
  induction k generalizing S f with
  | zero =>
    simp only [shiftEnd_zero] at hS ⊢
    exact hsgn.eventually_eq hK ha hag hS hc hτ₀ hf
  | succ n ih =>
    obtain ⟨S₁, S₂, f₁, f₂, h₁, h₂, hc₁, hc₂, hf₁, hf₂, he⟩ :=
      exists_turned_potentials hins n ha hag hτ₀
    refine hsgn.eventually_eq_of_eventually_eq hK hag (fun τ hτ => (hag τ hτ).shiftEnd _) hS
      (fun τ _ => h₂ τ) hc hc₂ hτ₀ hf hf₂ ?_
    filter_upwards [he, ih (fun τ _ => h₁ τ) hc₁ hf₁] with τ h h'
    rw [h, h', he.self_of_nhdsWithin hτ₀]
  | pred n ih =>
    obtain ⟨S₁, S₂, f₁, f₂, h₁, h₂, hc₁, hc₂, hf₁, hf₂, he⟩ :=
      exists_turned_potentials hins (-n - 1) ha hag hτ₀
    refine hsgn.eventually_eq_of_eventually_eq hK hag (fun τ hτ => (hag τ hτ).shiftEnd _) hS
      (fun τ _ => h₁ τ) hc hc₁ hτ₀ hf hf₁ ?_
    simp only [sub_add_cancel] at h₂ he
    filter_upwards [he, ih (fun τ _ => h₂ τ) hc₂ hf₂] with τ h h'
    rw [← h, h', he.self_of_nhdsWithin hτ₀]

/-- **A sign system is transported** along potentials whose two ends move together, the second
being the first one turned. -/
theorem IsSignSystem.transport_of_shift (hsgn : IsSignSystem sgn)
    (hins : FarFloer.Signs.IsNormalised sgn) (k : ℤ) {a : ℝ → Fin d → ℝ}
    (ha : ContinuousOn a (Icc 0 1)) (hag : ∀ τ ∈ Icc (0 : ℝ) 1, IsGeneric (a τ))
    {S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential (a τ) (shiftEnd k (a τ)) (S τ))
    (hc : IsSupContinuous S (Icc 0 1)) {f g : StripBorder d} {σ : ℤ}
    (hf : IsModelFraming f (S 0)) (hg : IsModelFraming g (S 1))
    (hσ : TransportSign (fun τ => modelOperator (S τ)) (stripSections d) (stripTargets d)
      (stripForms d) f g σ) :
    sgn (a 1) (shiftEnd k (a 1)) (S 1) g = σ * sgn (a 0) (shiftEnd k (a 0)) (S 0) f :=
  value_eq_mul_of_transportSign (val := fun τ => sgn (a τ) (shiftEnd k (a τ)) (S τ))
    (fun τ hτ f g => (hsgn.isModelSign _ _ (hag τ hτ) ((hag τ hτ).shiftEnd k)).mul_relSign _ f g
      (hS τ hτ))
    (fun _ hτ _ => hsgn.eventually_eq_shift hins k (convex_Icc 0 1) ha hag hS hc hτ) hf hg hσ

end FloerAnalysis.Orientation
