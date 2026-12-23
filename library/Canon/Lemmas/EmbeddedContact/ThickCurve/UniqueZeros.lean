/-
The uniqueness of the limits of thick curves.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.FlatDiscs
import Canon.Lemmas.EmbeddedContact.ThickCurve.UnitFactor
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates

/-!
# Uniqueness of the limit functions

A sequence of thick curves for the standard structure tends to the zeros of a holomorphic function.
The integrals over small discs determine how often this function turns on their boundaries. So two
such functions have the same zeros with the same orders on each line, and they differ by a unit.

## Main results

* `EmbeddedContact.TendstoZeros.eventually_nonempty`: zeros are limits of points.
* `EmbeddedContact.TendstoZeros.exists_eventuallyEq_mul`: the limit is unique up to units.
* `EmbeddedContact.TendstoZeros.comp`: limits in other coordinates.
* `EmbeddedContact.boxDeriv_comp_of_injective`: the chain rule for a change of coordinates.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace EmbeddedContact

/-- Holomorphic functions that turn equally often on small circles have the same order. -/
theorem analyticOrderAt_eq_of_hasWinding {F G : ℂ → ℂ} {a : ℂ} (hF : AnalyticAt ℂ F a)
    (hG : AnalyticAt ℂ G a) (hF0 : ¬∀ᶠ z in 𝓝 a, F z = 0) (hG0 : ¬∀ᶠ z in 𝓝 a, G z = 0)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ m m' : ℤ,
      Ends.HasWinding (fun t => F (a + r * exp (2 * π * t * I))) 1 m →
        Ends.HasWinding (fun t => G (a + r * exp (2 * π * t * I))) 1 m' → m = m') :
    analyticOrderAt F a = analyticOrderAt G a := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (mt analyticOrderAt_eq_top.1 hF0)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (mt analyticOrderAt_eq_top.1 hG0)
  obtain ⟨r, hr, hr1, hr2⟩ := (h.and ((eventually_hasWinding_of_analyticOrderAt hF hn.symm).and
    (eventually_hasWinding_of_analyticOrderAt hG hm.symm))).exists
  rw [← hn, ← hm, Nat.cast_inj]
  exact_mod_cast hr _ _ hr1 hr2

variable {W V : Set (ℂ × ℂ)} {Z Z' : ℕ → Set (ℂ × ℂ)}
  {τ τ' : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {f f' : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

/-- Limits on a smaller set. -/
theorem TendstoZeros.mono (h : TendstoZeros W Z τ f) (hV : V ⊆ W) : TendstoZeros V Z τ f where
  analyticOnNhd := h.analyticOnNhd.mono hV
  frequently_ne p hp := h.frequently_ne p (hV hp)
  eventually_notMem K hK hKV := h.eventually_notMem K hK (hKV.trans hV)
  eventually_eq D m hD hDV := h.eventually_eq D m hD (hDV.mono_right hV)

/-- **Zeros are limits** of points of the thick curves. -/
theorem TendstoZeros.eventually_nonempty (hW : IsOpen W) (h : TendstoZeros W Z τ f)
    (hτ : ∀ n, ∀ q ∈ W \ Z n, τ n q = 0) (hp : p ∈ W) (h0 : f p = 0) {U : Set (ℂ × ℂ)}
    (hU : U ∈ 𝓝 p) : ∀ᶠ n in atTop, (U ∩ Z n).Nonempty := by
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds hp)
  obtain ⟨q, hfq, hq⟩ := ((h.frequently_ne p hp).and_eventually (ball_mem_nhds p hρ)).exists
  -- a disc through `p` and `q`
  let L : ℂ →L[ℂ] ℂ × ℂ := ContinuousLinearMap.toSpanSingleton ℂ (q - p)
  have hL (z : ℂ) : L z = z • (q - p) := rfl
  have hLW (z : ℂ) (hz : z ∈ closedBall 0 1) : p + L z ∈ ball p ρ := by
    rw [mem_ball, dist_self_add_left, hL, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 hz)).trans_lt
      (dist_eq_norm q p ▸ hq)
  have h1 : AnalyticOnNhd ℂ (fun z => f (p + L z)) (closedBall 0 1) := fun z hz =>
    AnalyticAt.fun_comp (f := fun z => p + L z) (h.analyticOnNhd _ (hρW (hLW z hz)))
      (analyticAt_const.fun_add (L.analyticAt z))
  have h2 : analyticOrderAt (fun z => f (p + L z)) 0 ≠ ⊤ := fun h2 => by
    have h3 := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall 0 1).isPreconnected (mem_closedBall_self zero_le_one)
      (analyticOrderAt_eq_top.1 h2) (mem_closedBall_zero_iff.2 norm_one.le)
    exact hfq (by simpa [hL] using h3)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h2
  have h3 := h1 0 (mem_closedBall_self zero_le_one)
  have hm0 : m ≠ 0 := fun h4 => by
    rw [h4, Nat.cast_zero, eq_comm, h3.analyticOrderAt_eq_zero] at hm
    exact hm (by simpa)
  have h4 : ∀ᶠ z in 𝓝 0, p + L z ∈ U :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp) : Tendsto (fun z => p + L z) (𝓝 0) (𝓝 p)) hU
  obtain ⟨η, hη, hηU⟩ := Metric.eventually_nhds_iff_ball.1 h4
  obtain ⟨r, hr, hr0⟩ := ((eventually_hasWinding_of_analyticOrderAt h3 hm.symm).and
    (Ioo_mem_nhdsGT (lt_min one_pos hη))).exists
  have hr1 := lt_min_iff.1 hr0.2
  have h5 (z : ℂ) (hz : z ∈ closedBall 0 r) : p + L z ∈ W :=
    hρW (hLW z (closedBall_subset_closedBall hr1.1.le hz))
  filter_upwards [h.eventually_setIntegral_eq (L := L.restrictScalars ℝ) hr0.1 h5 hr] with n hn
  by_contra h6
  refine hm0 (Int.natCast_eq_zero.1 (Int.cast_eq_zero.1 (hn.symm.trans ?_)) : m = 0)
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
  have h7 : τ n (p + L z) = 0 := hτ n _ ⟨h5 z (ball_subset_closedBall hz), fun h7 =>
    h6 ⟨_, hηU z (ball_subset_ball hr1.2.le hz), h7⟩⟩
  exact congrArg (fun T => T ![L 1, L I]) h7

/-- **The limit function** of a sequence of thick curves is unique up to units. -/
theorem TendstoZeros.exists_eventuallyEq_mul (hW : IsOpen W) (h : TendstoZeros W Z τ f)
    (h' : TendstoZeros W Z τ f') (hp : p ∈ W) :
    ∃ u : ℂ × ℂ → ℂ, AnalyticAt ℂ u p ∧ u p ≠ 0 ∧ f' =ᶠ[𝓝 p] u * f := by
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds hp)
  have ho {g : ℂ × ℂ → ℂ} (hg : AnalyticOnNhd ℂ g W) : IsOpen (ball p ρ ∩ g ⁻¹' {0}ᶜ) :=
    (hg.continuousOn.mono hρW).isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  -- a point `q` where both functions are not zero; coordinates in which it lies above `p`
  obtain ⟨q₁, hq₁, hf₁⟩ := ((h.frequently_ne p hp).and_eventually (ball_mem_nhds p hρ)).exists
  obtain ⟨q₂, hq₂, hf₂⟩ := ((h'.frequently_ne q₁ (hρW hf₁)).and_eventually
    ((ho h.analyticOnNhd).mem_nhds ⟨hf₁, hq₁⟩)).exists
  obtain ⟨q, ⟨hq, hq'⟩, hqp⟩ := (dense_compl_singleton p).inter_open_nonempty _
    ((ho h.analyticOnNhd).inter (ho h'.analyticOnNhd)) ⟨q₂, hf₂, hf₂.1, hq₂⟩
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℂ)
    (x := ((0 : ℂ), (1 : ℂ))) (by simp) (sub_ne_zero.2 hqp)
  let Θ : ℂ × ℂ → ℂ × ℂ := fun x => p + A x
  have hΘ (x : ℂ × ℂ) : AnalyticAt ℂ Θ x :=
    analyticAt_const.fun_add ((A : ℂ × ℂ →L[ℂ] ℂ × ℂ).analyticAt x)
  have hΘ0 : Θ 0 = p := by simp [Θ]
  have hl {g : ℂ × ℂ → ℂ} (hg : AnalyticOnNhd ℂ g W) {x : ℂ × ℂ} (hx : Θ x ∈ W) :
      AnalyticAt ℂ (fun w => g (Θ (x.1, w))) x.2 :=
    ((hg _ hx).fun_comp (hΘ x)).fun_comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have h0 {g : ℂ × ℂ → ℂ} (hg : AnalyticOnNhd ℂ g W) (hgq : g q ≠ 0) :
      ∀ᶠ x : ℂ × ℂ in 𝓝 0, ¬∀ᶠ w in 𝓝 x.2, g (Θ (x.1, w)) = 0 := by
    have h1 : Tendsto (fun x : ℂ × ℂ => Θ (x.1, 1)) (𝓝 0) (𝓝 q) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [Θ, hA])
    have h2 : Tendsto Θ (𝓝 0) (𝓝 p) := Continuous.tendsto' (by fun_prop) _ _ hΘ0
    filter_upwards [h1.eventually ((ho hg).mem_nhds ⟨hq.1, hgq⟩),
      h2.eventually (ball_mem_nhds p hρ)] with x h3 h4 h5
    have h6 : Convex ℝ {w : ℂ | Θ (x.1, w) ∈ ball p ρ} := fun w hw w' hw' a b ha hb hab => by
      have h7 : (x.1, a • w + b • w') = a • (x.1, w) + b • (x.1, w') :=
        Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, ← add_smul, hab, one_smul]) rfl
      have h8 : Θ (x.1, a • w + b • w') = a • Θ (x.1, w) + b • Θ (x.1, w') := by
        simp only [Θ, h7, map_add, smul_add, map_real_smul A A.continuous]
        rw [add_add_add_comm, ← add_smul, hab, one_smul]
      exact mem_ofPred_eq ▸ h8 ▸ convex_ball p ρ hw hw' ha hb hab
    exact h3.2 (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun w hw => hl hg (x := (x.1, w)) (hρW hw)) h6.isPreconnected h4 h5 h3.1)
  have h1 : ∀ᶠ x : ℂ × ℂ in 𝓝 0, analyticOrderAt (fun w => f' (Θ (x.1, w))) x.2 =
      analyticOrderAt (fun w => f (Θ (x.1, w))) x.2 := by
    have h2 : ∀ᶠ x : ℂ × ℂ in 𝓝 0, Θ x ∈ W :=
      (hΘ 0).continuousAt.eventually_mem (hW.mem_nhds (hΘ0.symm ▸ hp))
    filter_upwards [h0 h.analyticOnNhd hq.2, h0 h'.analyticOnNhd hq'.2, h2] with x h3 h4 h5
    refine analyticOrderAt_eq_of_hasWinding (hl h'.analyticOnNhd h5) (hl h.analyticOnNhd h5) h4 h3
      ?_
    obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.1 ((hΘ x).continuousAt.preimage_mem_nhds
      (hW.mem_nhds h5))
    filter_upwards [Ioo_mem_nhdsGT hη] with r hr m m' hm hm'
    have hD : ContDiff ℝ ∞ fun z : ℂ => Θ (x.1, x.2 + r * z) := contDiff_const.add
      (((A : ℂ × ℂ →L[ℂ] ℂ × ℂ).contDiff.restrict_scalars ℝ).comp (by fun_prop))
    have hDW : MapsTo (fun z : ℂ => Θ (x.1, x.2 + r * z)) (closedBall 0 1) W := fun y hy => hηW (by
      have h6 : |r| * ‖y‖ < η := by
        rw [abs_of_pos hr.1]
        exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hy)).trans_lt hr.2
      rw [mem_ball, Prod.dist_eq]
      simpa using ⟨hη, h6⟩)
    obtain ⟨n, h6, h7⟩ := ((h.eventually_eq _ m' hD hDW hm').and
      (h'.eventually_eq _ m hD hDW hm)).exists
    exact_mod_cast h7.symm.trans h6
  obtain ⟨u, hu, hu0, he⟩ := exists_eventuallyEq_mul_of_analyticOrderAt_eq
    (f := f' ∘ Θ) (g := f ∘ Θ) (p := 0) ((h'.analyticOnNhd _ (hΘ0.symm ▸ hp)).comp (hΘ 0))
    ((h.analyticOnNhd _ (hΘ0.symm ▸ hp)).comp (hΘ 0))
    (fun h2 => (h0 h.analyticOnNhd hq.2).self_of_nhds (h2.mono fun w hw => not_not.1 hw)) h1
  refine ⟨fun x => u (A.symm (x - p)), ?_, ?_, ?_⟩
  · refine AnalyticAt.fun_comp_of_eq hu ?_ (by simp)
    exact ((A.symm : ℂ × ℂ →L[ℂ] ℂ × ℂ).analyticAt _).fun_comp
      (analyticAt_id.fun_sub analyticAt_const)
  · simpa
  · have h1 : Tendsto (fun x => A.symm (x - p)) (𝓝 p) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [h1.eventually he] with x hx
    simpa [Θ] using hx

/-- **Limits in other coordinates.** -/
theorem TendstoZeros.comp (hV : IsOpen V) (h : TendstoZeros W Z τ f)
    {Θ : ℂ × ℂ → ℂ × ℂ} (hΘ : AnalyticOnNhd ℂ Θ V) (hΘV : MapsTo Θ V W)
    (hΘi : ∀ p ∈ V, Function.Injective (fderiv ℂ Θ p)) (hZ : ∀ n, ∀ p ∈ V, p ∈ Z' n → Θ p ∈ Z n)
    (hτ : ∀ n, ∀ p ∈ V, ∀ u v,
      τ' n p ![u, v] = τ n (Θ p) ![fderiv ℝ Θ p u, fderiv ℝ Θ p v]) :
    TendstoZeros V Z' τ' (f ∘ Θ) where
  analyticOnNhd := fun p hp => (h.analyticOnNhd _ (hΘV hp)).comp (hΘ p hp)
  frequently_ne p hp := by
    have h1 : map Θ (𝓝 p) = 𝓝 (Θ p) := by
      refine (hΘ p hp).hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 ?_)
      exact LinearMap.injective_iff_surjective.1 (hΘi p hp)
    have h2 := h.frequently_ne _ (hΘV hp)
    rwa [← h1, frequently_map] at h2
  eventually_notMem K hK hKV hf := by
    filter_upwards [h.eventually_notMem (Θ '' K) (hK.image_of_continuousOn
      (hΘ.continuousOn.mono hKV)) (hΘV.mono_left hKV).image_subset (forall_mem_image.2 hf)]
      with n hn p hp hpZ
    exact hn _ (mem_image_of_mem Θ hp) (hZ n p (hKV hp) hpZ)
  eventually_eq D m hD hDV hm := by
    obtain ⟨g, hg, hgV, hge⟩ := exists_contDiff_eventuallyEq_id (hV.preimage hD.continuous) hDV
    have h1 : ContDiff ℝ ∞ fun z => Θ (D (g z)) := contDiff_iff_contDiffAt.2 fun z =>
      ((hΘ _ (hgV z)).contDiffAt.restrict_scalars ℝ).fun_comp z (hD.comp hg).contDiffAt
    have h2 (z : ℂ) (hz : ‖z‖ ≤ 1) : Θ (D (g z)) = Θ (D z) := by
      rw [(hge z hz).self_of_nhds, id]
    have h3 := h.eventually_eq (fun z => Θ (D (g z))) m h1 (fun z _ => hΘV (hgV z)) (by
      have h4 (t : ℝ) : ‖exp (2 * π * t * I)‖ ≤ 1 := by simp [norm_exp]
      simp only [h2 _ (h4 _)]
      exact hm)
    filter_upwards [h3] with n hn
    rw [← hn]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have h4 : fderiv ℝ (fun z => Θ (D (g z))) z = (fderiv ℝ Θ (D z)).comp (fderiv ℝ D z) := by
      have h5 : (fun z => Θ (D (g z))) =ᶠ[𝓝 z] Θ ∘ D := by
        filter_upwards [hge z (mem_ball_zero_iff.1 hz).le] with y hy
        rw [hy, id, Function.comp_apply]
      have h6 := (hΘ _ (hDV (ball_subset_closedBall hz))).differentiableAt
      rw [h5.fderiv_eq]
      exact fderiv_comp z (h6.restrictScalars ℝ) (hD.differentiable (by simp) z)
    rw [h4, h2 z (mem_ball_zero_iff.1 hz).le]
    exact hτ n (D z) (hDV (ball_subset_closedBall hz)) _ _

/-- The chain rule for a change of coordinates, for maps that need not be differentiable. -/
theorem mfderiv_comp_of_hasStrictFDerivAt {E F H N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
    (g : E → N) {Θ : E → E} {L : E ≃L[ℝ] E} {p : E} (hΘ : HasStrictFDerivAt Θ (L : E →L[ℝ] E) p) :
    mfderiv 𝓘(ℝ, E) J (g ∘ Θ) p = (mfderiv 𝓘(ℝ, E) J g (Θ p)).comp (L : E →L[ℝ] E) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Θ p :=
    hΘ.hasFDerivAt.differentiableAt.mdifferentiableAt
  by_cases h : MDifferentiableAt 𝓘(ℝ, E) J g (Θ p)
  · rw [mfderiv_comp p h h1, mfderiv_eq_fderiv, hΘ.hasFDerivAt.fderiv]
    rfl
  · rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt]
    · exact (ContinuousLinearMap.zero_comp _).symm
    · intro h2
      have h3 := hΘ.localInverse_apply_image
      have h4 : MDifferentiableAt 𝓘(ℝ, E) J ((g ∘ Θ) ∘ hΘ.localInverse Θ L p) (Θ p) :=
        MDifferentiableAt.comp (Θ p) (by rwa [h3])
          hΘ.to_localInverse.hasFDerivAt.differentiableAt.mdifferentiableAt
      refine h (h4.congr_of_eventuallyEq ?_)
      filter_upwards [hΘ.eventually_right_inverse] with y hy
      simp only [Function.comp_apply, hy]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The chain rule for a holomorphic change of coordinates, for maps that need not be
differentiable. -/
theorem boxDeriv_comp_of_injective (Φ : ℂ × ℂ → ℝ × M) {Θ : ℂ × ℂ → ℂ × ℂ} {p : ℂ × ℂ}
    (hΘ : AnalyticAt ℂ Θ p) (hi : Function.Injective (fderiv ℂ Θ p)) :
    boxDeriv (Φ ∘ Θ) p = (boxDeriv Φ (Θ p)).comp (fderiv ℝ Θ p) := by
  have h0 : fderiv ℝ Θ p = (fderiv ℂ Θ p).restrictScalars ℝ :=
    (hΘ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  obtain ⟨L, hL⟩ : ∃ L : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ, (L : ℂ × ℂ →L[ℝ] ℂ × ℂ) = fderiv ℝ Θ p :=
    ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ Θ p : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)
      (by rw [h0]; exact hi)).toContinuousLinearEquiv, rfl⟩
  have hs : HasStrictFDerivAt Θ (L : ℂ × ℂ →L[ℝ] ℂ × ℂ) p := by
    rw [hL, h0]
    exact hΘ.hasStrictFDerivAt.restrictScalars ℝ
  have h1 := mfderiv_comp_of_hasStrictFDerivAt (J := 𝓘(ℝ, ℝ)) (fun q => (Φ q).1) hs
  have h2 := mfderiv_comp_of_hasStrictFDerivAt (J := 𝓡 3) (fun q => (Φ q).2) hs
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at h1
  rw [← hL]
  exact ContinuousLinearMap.ext fun x => Prod.ext (congrArg (fun L => L x) h1)
    (congrArg (fun L => L x) h2)

end EmbeddedContact
