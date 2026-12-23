/-
A family of links held still outside small discs about the events of its projection.
-/
import Canon.Lemmas.Diagram.EventFreeze

/-!
# Localising the events of a family

Near a time `e` of an event over a point `x` of the plane a family of links is held still over
the complement of a small disc round `x`: the point read at the time `u` is the one of the time
`e + (u - e) χ`, for a bump `χ` at `x`.  Windows in time about finitely many events do this for all
of them at once.  The new family has the shadow of the old one changed in the same way, so two
families with one shadow give two with one shadow; it is joined to the old one by links, it is in
general position where the old one is, and near an event it has the same germ.

## Main definitions

* `Diagram.timeBump`: a bump of a window in time;
* `Diagram.frozen`: the family held still outside the discs, with the parameter `v` of the homotopy.

## Main results

* `Diagram.eventually_frozen_injective`, `Diagram.eventually_isGenericOn_frozen`;
* `Diagram.IsTangencyTime.congr_germ`, `Diagram.IsTripleTime.congr_germ`.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Diagram

/-- A function of time that is `1` up to `δ` from `0` and `0` from `2 δ` on. -/
def timeBump (δ u : ℝ) : ℝ :=
  Real.smoothTransition ((4 * δ ^ 2 - u ^ 2) / (3 * δ ^ 2))

theorem timeBump_mem (δ u : ℝ) : timeBump δ u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem timeBump_eq_one {δ u : ℝ} (hδ : 0 < δ) (h : |u| ≤ δ) : timeBump δ u = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by positivity)]
  nlinarith [sq_abs u, abs_nonneg u]

theorem timeBump_eq_zero {δ u : ℝ} (hδ : 0 ≤ δ) (h : 2 * δ ≤ |u|) : timeBump δ u = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  nlinarith [sq_abs u, abs_nonneg u]

theorem contDiff_timeBump (δ : ℝ) : ContDiff ℝ ∞ (timeBump δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

variable {n : ℕ} {F F' : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
  {E : Finset ℝ} {χ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {δ : ℝ}

/-- The family `F` held still, within `δ` of each time `e` of `E`, over the region where `χ e`
vanishes; `v` joins it to `F`, which it is for `v = 0`. -/
def frozen (F : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (E : Finset ℝ)
    (χ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (δ v u : ℝ) (i : Fin n) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  F (u - v * ∑ e ∈ E, timeBump δ (u - e) * (u - e) * (1 - χ e (vertProj (F e i τ)))) i τ

/-- Without the parameter the family is not changed. -/
@[simp] theorem frozen_zero (u : ℝ) : frozen F E χ δ 0 u = F u := by
  funext i τ
  simp [frozen]

/-- Away from the windows the family is not changed. -/
theorem frozen_of_far (hδ : 0 ≤ δ) {u : ℝ} (h : ∀ e ∈ E, 2 * δ ≤ |u - e|) (v : ℝ) :
    frozen F E χ δ v u = F u := by
  funext i τ
  rw [frozen, Finset.sum_eq_zero fun e he => by rw [timeBump_eq_zero hδ (h e he), zero_mul, zero_mul]]
  simp

/-- In the window of one event the family is frozen there. -/
theorem frozen_of_near (hδ : 0 ≤ δ) (hsep : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → 4 * δ ≤ |e - e'|)
    {e : ℝ} (he : e ∈ E) {u : ℝ} (hu : |u - e| ≤ 2 * δ) (v : ℝ) (i : Fin n) (τ : ℝ) :
    frozen F E χ δ v u i τ = freeze F e (χ e) i ((e, u, 1 - v * timeBump δ (u - e)), τ) := by
  have h0 : ∀ e' ∈ E, e' ≠ e →
      timeBump δ (u - e') * (u - e') * (1 - χ e' (vertProj (F e' i τ))) = 0 := fun e' he' hne => by
    have h1 := hsep e he e' he' hne.symm
    have h2 := abs_sub_le e u e'
    rw [abs_sub_comm e u] at h2
    rw [timeBump_eq_zero hδ (by linarith), zero_mul, zero_mul]
  rw [frozen, Finset.sum_eq_single e h0 fun h => absurd he h, freeze]
  congr 1
  simp only
  ring

/-- At an event the family is not changed. -/
theorem frozen_of_mem (hδ : 0 ≤ δ) (hsep : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → 4 * δ ≤ |e - e'|)
    {e : ℝ} (he : e ∈ E) (v : ℝ) : frozen F E χ δ v e = F e := by
  funext i τ
  rw [frozen_of_near hδ hsep he (by simpa using hδ) v, freeze]
  simp

/-- Within `δ` of an event the family rests over the region where the bump vanishes and is the old
one over the region where it is `1`. -/
theorem frozen_one_of_near (hδ : 0 < δ) (hsep : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → 4 * δ ≤ |e - e'|)
    {e : ℝ} (he : e ∈ E) {u : ℝ} (hu : |u - e| ≤ δ) (i : Fin n) (τ : ℝ) :
    frozen F E χ δ 1 u i τ = F (e + (u - e) * χ e (vertProj (F e i τ))) i τ := by
  rw [frozen_of_near hδ.le hsep he (by linarith) 1 i τ, timeBump_eq_one hδ hu, one_mul, sub_self,
    freeze_zero]

/-- Near a point over the inner disc of an event the family has the germ of the old one. -/
theorem frozen_eventuallyEq (hδ : 0 < δ) (hsep : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → 4 * δ ≤ |e - e'|)
    {e : ℝ} (he : e ∈ E) {i : Fin n} (hc : Continuous (F e i)) {s : ℝ}
    (h1 : ∀ᶠ y in 𝓝 (vertProj (F e i s)), χ e y = 1) :
    (fun q : ℝ × ℝ => frozen F E χ δ 1 q.1 i q.2) =ᶠ[𝓝 (e, s)] fun q => F q.1 i q.2 := by
  have hc' : Continuous fun q : ℝ × ℝ => vertProj (F e i q.2) :=
    vertProjL.continuous.comp (hc.comp continuous_snd)
  have hu : ∀ᶠ q : ℝ × ℝ in 𝓝 (e, s), |q.1 - e| ≤ δ :=
    (continuous_fst.sub continuous_const).abs.continuousAt.eventually
      (ge_mem_nhds (by simpa using hδ))
  filter_upwards [hu, (hc'.tendsto (e, s)).eventually h1] with q hq hq'
  rw [frozen_one_of_near hδ hsep he hq, hq', mul_one, add_sub_cancel]

/-- Families with one shadow give families with one shadow. -/
theorem vertProj_frozen_congr (h : ∀ u i τ, vertProj (F' u i τ) = vertProj (F u i τ))
    (v u : ℝ) (i : Fin n) (τ : ℝ) :
    vertProj (frozen F' E χ δ v u i τ) = vertProj (frozen F E χ δ v u i τ) := by
  simp only [frozen, h]

/-- The frozen family is smooth in all variables. -/
theorem contDiff_frozen (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hχ : ∀ e ∈ E, ContDiff ℝ ∞ (χ e)) (i : Fin n) :
    ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => frozen F E χ δ z.1.1 z.1.2 i z.2 := by
  have hu : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => z.1.2 := contDiff_fst.snd
  refine (hF i).comp ((hu.sub (contDiff_fst.fst.mul (ContDiff.sum fun e he => ?_))).prodMk
    contDiff_snd)
  exact (((contDiff_timeBump δ).comp (hu.sub contDiff_const)).mul (hu.sub contDiff_const)).mul
    (contDiff_const.sub ((hχ e he).comp (vertProjL.contDiff.comp
      ((hF i).comp (contDiff_const.prodMk contDiff_snd)))))

/-- The frozen family at one parameter is smooth in time and the parameter of the curves. -/
theorem contDiff_frozen_at (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hχ : ∀ e ∈ E, ContDiff ℝ ∞ (χ e)) (v : ℝ) (i : Fin n) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => frozen F E χ δ v q.1 i q.2 :=
  (contDiff_frozen hF hχ i).comp
    ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)

/-- The curves of the frozen family are closed. -/
theorem periodic_frozen (hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi)) (v u : ℝ)
    (i : Fin n) : Function.Periodic (frozen F E χ δ v u i) (2 * Real.pi) := fun τ => by
  simp only [frozen, hper _ i τ]

/-- Windows small enough are apart and keep away from a closed set without events. -/
theorem eventually_separated (E : Finset ℝ) {a b : ℝ} (hE : ∀ e ∈ E, e ∈ Ioo a b) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ (∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → 4 * δ ≤ |e - e'|) ∧
      ∀ e ∈ E, a + 2 * δ < e ∧ e + 2 * δ < b := by
  have hle : ∀ c : ℝ, 0 < c → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < c := fun c hc =>
    (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds
  refine eventually_mem_nhdsWithin.and (Eventually.and ?_ ?_)
  · refine (Finset.eventually_all E).2 fun e _ => (Finset.eventually_all E).2 fun e' _ => ?_
    by_cases h : e = e'
    · exact Eventually.of_forall fun δ hne => absurd h hne
    · filter_upwards [hle (|e - e'| / 4) (by positivity [sub_ne_zero.2 h])] with δ hδ _
      linarith
  · refine (Finset.eventually_all E).2 fun e he => ?_
    filter_upwards [hle ((e - a) / 2) (div_pos (sub_pos.2 (hE e he).1) zero_lt_two),
      hle ((b - e) / 2) (div_pos (sub_pos.2 (hE e he).2) zero_lt_two)] with δ h1 h2
    exact ⟨by linarith, by linarith⟩

/-- A property near `(e, e)` holds at `(e, u)` for `u` in all small windows about `e`. -/
theorem eventually_window {P : ℝ × ℝ → Prop} {e : ℝ} (h : ∀ᶠ p in 𝓝 (e, e), P p) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u, |u - e| ≤ 2 * δ → P (e, u) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [(eventually_lt_nhds (half_pos hr)).filter_mono nhdsWithin_le_nhds] with δ hδ u hu
  refine hball ?_
  rw [Prod.dist_eq, dist_self, Real.dist_eq]
  exact max_lt hr (by linarith)

/-- The parameter of freezing in a window is between `0` and `1`. -/
theorem one_sub_mul_timeBump_mem {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (δ u : ℝ) :
    1 - v * timeBump δ u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := timeBump_mem δ u
  exact ⟨sub_nonneg.2 ((mul_le_of_le_one_left h0 hv.2).trans h1), sub_le_self _
      (mul_nonneg hv.1 h0)⟩

/-- **For small windows the frozen curves are links.** -/
theorem eventually_frozen_injective (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi))
    (hE : ∀ e ∈ E, e ∈ Ioo (0 : ℝ) 1) (hχ : ∀ e ∈ E, ContDiff ℝ ∞ (χ e))
    (hderiv : ∀ u i τ, deriv (F u i) τ ≠ 0)
    (hinj : ∀ u i j σ τ, F u i σ = F u j τ → SameParam i j σ τ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u, ∀ v ∈ Icc (0 : ℝ) 1,
      (∀ i τ, deriv (frozen F E χ δ v u i) τ ≠ 0) ∧
        ∀ i j σ τ, frozen F E χ δ v u i σ = frozen F E χ δ v u j τ → SameParam i j σ τ := by
  have hw := (Finset.eventually_all E).2 fun e he =>
    eventually_window (eventually_freeze_injective hF hper (hχ e he) (hderiv e) (hinj e))
  filter_upwards [eventually_separated E hE, hw] with δ ⟨hδ, hsep, _⟩ hδe u v hv
  by_cases h : ∃ e ∈ E, |u - e| ≤ 2 * δ
  · obtain ⟨e, he, hu⟩ := h
    obtain ⟨h1, h2⟩ := hδe e he u hu _ (one_sub_mul_timeBump_mem hv δ (u - e))
    refine ⟨fun i τ => ?_, fun i j σ τ hst => h2 i j σ τ ?_⟩
    · rw [show frozen F E χ δ v u i = _ from funext (frozen_of_near hδ.le hsep he hu v i)]
      exact h1 i τ
    · rwa [← frozen_of_near hδ.le hsep he hu, ← frozen_of_near hδ.le hsep he hu]
  · simp only [not_exists, not_and, not_le] at h
    rw [frozen_of_far hδ.le (fun e he => (h e he).le)]
    exact ⟨hderiv u, hinj u⟩

/-- **For small windows the frozen curves are in general position where the old ones are.** -/
theorem eventually_isGenericOn_frozen (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi))
    (hE : ∀ e ∈ E, e ∈ Ioo (0 : ℝ) 1) (hχ : ∀ e ∈ E, ContDiff ℝ ∞ (χ e))
    (hev : ∀ e ∈ E, ∃ x, (∀ᶠ y in 𝓝 x, χ e y = 1) ∧
      Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (F e i τ))
        fun i => {τ | vertProj (F e i τ) ≠ x}) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u,
      Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (F u i τ)) (fun _ => univ) →
      ∀ v ∈ Icc (0 : ℝ) 1, Reidemeister.IsGenericOn (2 * Real.pi)
        (fun i τ => vertProj (frozen F E χ δ v u i τ)) fun _ => univ := by
  have hw : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e ∈ E, ∀ u, |u - e| ≤ 2 * δ →
      Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (F u i τ)) (fun _ => univ) →
      ∀ v ∈ Icc (0 : ℝ) 1, Reidemeister.IsGenericOn (2 * Real.pi)
        (fun i τ => vertProj (freeze F e (χ e) i ((e, u, v), τ))) fun _ => univ :=
    (Finset.eventually_all E).2 fun e he => by
      obtain ⟨x, hx, hgen⟩ := hev e he
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hx
      exact eventually_window (eventually_freeze hF hper hr (hχ e he)
        (fun y hy => hball hy) hgen)
  filter_upwards [eventually_separated E hE, hw] with δ ⟨hδ, hsep, _⟩ hδe u hgen v hv
  by_cases h : ∃ e ∈ E, |u - e| ≤ 2 * δ
  · obtain ⟨e, he, hu⟩ := h
    simp only [frozen_of_near hδ.le hsep he hu v]
    exact hδe e he u hu hgen _ (one_sub_mul_timeBump_mem hv δ (u - e))
  · simp only [not_exists, not_and, not_le] at h
    simpa only [frozen_of_far hδ.le (fun e he => (h e he).le)] using hgen

/-- Germs of the curves give the velocities near the point. -/
theorem eventually_deriv_eq_of_germ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ → ℝ → V} {e s : ℝ}
    (h : (fun q : ℝ × ℝ => f q.1 q.2) =ᶠ[𝓝 (e, s)] fun q => g q.1 q.2) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (e, s), f q.1 q.2 = g q.1 q.2 ∧ deriv (f q.1) q.2 = deriv (g q.1) q.2 := by
  filter_upwards [h, h.eventuallyEq_nhds] with q h1 h2
  refine ⟨h1, EventuallyEq.deriv_eq ?_⟩
  exact (continuous_const.prodMk continuous_id).continuousAt.eventually h2

variable {c c' : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ} {i j k : Fin n} {s t r : ℝ}

/-- A tangency depends on the curves of its time and the germs of the two branches. -/
theorem IsTangencyTime.congr_germ (h : IsTangencyTime c e i j s t) (hc : c' e = c e)
    (hs : (fun q : ℝ × ℝ => c' q.1 i q.2) =ᶠ[𝓝 (e, s)] fun q => c q.1 i q.2)
    (ht : (fun q : ℝ × ℝ => c' q.1 j q.2) =ᶠ[𝓝 (e, t)] fun q => c q.1 j q.2) :
    IsTangencyTime c' e i j s t where
  not_sameParam := h.not_sameParam
  eq := by rw [hc]; exact h.eq
  planeDet_eq_zero := by rw [hc]; exact h.planeDet_eq_zero
  injective_fderiv := by
    have e1 : Continuous fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) := by fun_prop
    have e2 : Continuous fun x : ℝ × ℝ × ℝ => (x.1, x.2.2) := by fun_prop
    rw [EventuallyEq.fderiv_eq]
    · exact h.injective_fderiv
    filter_upwards [(e1.tendsto (e, s, t)).eventually
        (eventually_deriv_eq_of_germ (f := fun u => c' u i) (g := fun u => c u i) hs),
      (e2.tendsto (e, s, t)).eventually
        (eventually_deriv_eq_of_germ (f := fun u => c' u j) (g := fun u => c u j) ht)]
      with x hx hy
    rw [hx.1, hy.1, hx.2, hy.2]
  deriv_ne_zero := by rw [hc]; exact h.deriv_ne_zero
  sameParam_of_planeDet_eq_zero := by rw [hc]; exact h.sameParam_of_planeDet_eq_zero
  no_triple := by rw [hc]; exact h.no_triple

/-- A triple point depends on the curves of its time and the germs of the three branches. -/
theorem IsTripleTime.congr_germ (h : IsTripleTime c e i j k s t r) (hc : c' e = c e)
    (hs : (fun q : ℝ × ℝ => c' q.1 i q.2) =ᶠ[𝓝 (e, s)] fun q => c q.1 i q.2)
    (ht : (fun q : ℝ × ℝ => c' q.1 j q.2) =ᶠ[𝓝 (e, t)] fun q => c q.1 j q.2)
    (hr : (fun q : ℝ × ℝ => c' q.1 k q.2) =ᶠ[𝓝 (e, r)] fun q => c q.1 k q.2) :
    IsTripleTime c' e i j k s t r where
  not_sameParam₁₂ := h.not_sameParam₁₂
  not_sameParam₁₃ := h.not_sameParam₁₃
  not_sameParam₂₃ := h.not_sameParam₂₃
  eq₁₂ := by rw [hc]; exact h.eq₁₂
  eq₂₃ := by rw [hc]; exact h.eq₂₃
  injective_fderiv := by
    have e1 : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.1) := by fun_prop
    have e2 : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.1) := by fun_prop
    have e3 : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.2) := by fun_prop
    rw [EventuallyEq.fderiv_eq]
    · exact h.injective_fderiv
    filter_upwards [(e1.tendsto (e, s, t, r)).eventually hs,
      (e2.tendsto (e, s, t, r)).eventually ht, (e3.tendsto (e, s, t, r)).eventually hr]
      with x hx hy hz
    rw [hx, hy, hz]
  deriv_ne_zero := by rw [hc]; exact h.deriv_ne_zero
  transversal := by rw [hc]; exact h.transversal
  eq_of_triple := by rw [hc]; exact h.eq_of_triple
  sameParam_of_eq := by rw [hc]; exact h.sameParam_of_eq

end Diagram

end
