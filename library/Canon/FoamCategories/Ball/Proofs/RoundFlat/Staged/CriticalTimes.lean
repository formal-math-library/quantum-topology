/-
Critical times of flat cobordisms on a dyadic grid.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.MorsePosition
import Canon.Lemmas.Manifold.GermExtension

/-!
# Critical times on a grid

A flat cobordism in Morse position is improved point by point: if at every critical point that
lacks a property some isotopy gives it that property and spoils no other, then an isotopy gives it
to all.  With this the critical times get the values `(i + 2/3) / 4^k`: these are dense, and a
small constant added to the time near one critical point moves its time alone.

## Main definitions

* `FloerLinks.EventValues.IsGridTime`: the numbers `(i + 2/3) / 4^k`.

## Main results

* `FloerLinks.EventValues.IsFlatMorse.exists_improved`: improving point by point.
* `FloerLinks.EventValues.IsFlatMorse.exists_gridTimes`: critical times on the grid.
-/

noncomputable section

open FoamCat Set Filter Canon FloerLinks.FlatMap
open scoped Manifold ContDiff Topology

namespace FloerLinks.EventValues

variable {X Y : DrawnLink} {S : Knot.LinkCobordism X.link Y.link} {V : Set (ℝ × ℝ)} {z₀ : ℝ}

/-- The numbers `(i + 2/3) / 4^k`. -/
def IsGridTime (t : ℝ) : Prop := ∃ i k : ℕ, t = (i + 2 / 3) / 4 ^ k

/-- A number of the grid is one of each finer grid. -/
theorem exists_grid_eq_of_le {i k m : ℕ} (hkm : k ≤ m) :
    ∃ j : ℕ, ((i : ℝ) + 2 / 3) / 4 ^ k = (j + 2 / 3) / 4 ^ m := by
  induction m, hkm using Nat.le_induction with
  | base => exact ⟨i, rfl⟩
  | succ m _ ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨4 * j + 2, by rw [hj]; push_cast; field_simp; ring⟩

/-- The grid comes near every positive number. -/
theorem exists_isGridTime_near {t η : ℝ} (ht : 0 ≤ t) (hη : 0 < η) :
    ∃ t', IsGridTime t' ∧ |t' - t| < η := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt η⁻¹ (show (1 : ℝ) < 4 by norm_num)
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  set i := ⌊t * 4 ^ k⌋₊
  refine ⟨(i + 2 / 3) / 4 ^ k, ⟨i, k, rfl⟩, ?_⟩
  have h₁ : (i : ℝ) ≤ t * 4 ^ k := Nat.floor_le (by positivity)
  have h₂ : t * 4 ^ k < i + 1 := Nat.lt_floor_add_one _
  have h₃ : η⁻¹ * η < 4 ^ k * η := mul_lt_mul_of_pos_right hk hη
  rw [inv_mul_cancel₀ hη.ne'] at h₃
  rw [div_sub' h4.ne', abs_div, abs_of_pos h4, div_lt_iff₀ h4, abs_lt]
  constructor <;> nlinarith

namespace IsFlatMorse

/-- **Improving the critical points one by one**, keeping the property `I`. -/
theorem exists_improved {I : Knot.LinkCobordism X.link Y.link → Prop}
    {P : Knot.LinkCobordism X.link Y.link → SpaceTime → Prop}
    (step : ∀ S, IsFlatMorse S V z₀ → I S → ∀ p, S.toSlab.IsCriticalPoint p → ¬ P S p →
      ∃ R, S.IsotopicB R ∧ IsFlatMorse R V z₀ ∧ I R ∧
        (∃ Ψ : Trace.Space ≃ₜ Trace.Space, (∀ x ∉ interior V ×ˢ Ioo (0 : ℝ) 1, Ψ x = x) ∧
          Ψ '' flatShadow S V = flatShadow R V) ∧
        ∀ q, R.toSlab.IsCriticalPoint q → P R q ∨
          S.toSlab.IsCriticalPoint q ∧ ¬ P S q ∧ q ≠ p)
    (hS : IsFlatMorse S V z₀) (hI : I S) :
    ∃ R, S.IsotopicB R ∧ IsFlatMorse R V z₀ ∧ I R ∧
      (∃ Ψ : Trace.Space ≃ₜ Trace.Space, (∀ x ∉ interior V ×ˢ Ioo (0 : ℝ) 1, Ψ x = x) ∧
        Ψ '' flatShadow S V = flatShadow R V) ∧
      ∀ q, R.toSlab.IsCriticalPoint q → P R q := by
  induction hn : {q | S.toSlab.IsCriticalPoint q ∧ ¬ P S q}.ncard using Nat.strong_induction_on
    generalizing S with
  | _ n ih =>
    by_cases hall : ∀ q, S.toSlab.IsCriticalPoint q → P S q
    · exact ⟨S, ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
        image_id _, fun _ _ h => h⟩, hS, hI,
        ⟨Homeomorph.refl _, fun _ _ => rfl, image_id _⟩, hall⟩
    push Not at hall
    obtain ⟨p, hp, hpP⟩ := hall
    obtain ⟨R, hSR, hR, hIR, ⟨Φ, hΦ, hΦS⟩, hback⟩ := step S hS hI p hp hpP
    have hfin : {q | S.toSlab.IsCriticalPoint q ∧ ¬ P S q}.Finite :=
      hS.finite_critical.subset fun q hq => hq.1
    have hlt : {q | R.toSlab.IsCriticalPoint q ∧ ¬ P R q}.ncard < n := by
      rw [← hn]
      refine ncard_lt_ncard ⟨fun q hq => ?_, fun h => ?_⟩ hfin
      · obtain h | ⟨hc, hP, -⟩ := hback q hq.1
        exacts [absurd h hq.2, ⟨hc, hP⟩]
      · obtain ⟨hc, hP⟩ := h ⟨hp, hpP⟩
        obtain h' | ⟨-, -, hne⟩ := hback p hc
        exacts [hP h', hne rfl]
    obtain ⟨R', hRR', hR', hIR', ⟨Ψ, hΨ, hΨR⟩, hfinal⟩ := ih _ hlt hR hIR rfl
    refine ⟨R', hSR.comp hRR', hR', hIR', ⟨Φ.trans Ψ, fun x hx => ?_, ?_⟩, hfinal⟩
    · show Ψ (Φ x) = x
      rw [hΦ x hx, hΨ x hx]
    · rw [← hΨR, ← hΦS, image_image]
      rfl

/-- **The time of one critical point moved to the grid.** -/
theorem exists_gridTime (hS : IsFlatMorse S V z₀) {p : SpaceTime}
    (hp : S.toSlab.IsCriticalPoint p) :
    ∃ R, S.IsotopicB R ∧ IsFlatMorse R V z₀ ∧
      (∃ Ψ : Trace.Space ≃ₜ Trace.Space, (∀ x ∉ interior V ×ˢ Ioo (0 : ℝ) 1, Ψ x = x) ∧
        Ψ '' flatShadow S V = flatShadow R V) ∧
      ∀ q, R.toSlab.IsCriticalPoint q → IsGridTime q.2 ∨ S.toSlab.IsCriticalPoint q ∧ q ≠ p := by
  have ht := snd_mem_Ioo_of_isCriticalPoint hp
  -- a window of time about the point
  obtain ⟨η, ⟨⟨hη, hη0⟩, hη1⟩, hgap⟩ : ∃ η, ((0 < η ∧ η < p.2) ∧ η < 1 - p.2) ∧
      ∀ q ∈ {q | S.toSlab.IsCriticalPoint q}, q ≠ p → η < |q.2 - p.2| := by
    refine (((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (nhdsWithin_le_nhds (eventually_lt_nhds ht.1))).and
      (nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.2 ht.2))) |>.and
      (hS.finite_critical.eventually_all.2 fun q hq => ?_)).exists
    by_cases hqp : q = p
    · exact Eventually.of_forall fun _ h => absurd hqp h
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (abs_pos.2
        (sub_ne_zero.2 fun e =>
        hqp (hS.eq_of_time q p hq hp e))))).mono fun _ h _ => h
  have hpU : planeTime p ∈ interior V ×ˢ Ioo (p.2 - η) (p.2 + η) :=
    ⟨(hS.critical p hp).1, by
      show p.2 ∈ Ioo (p.2 - η) (p.2 + η)
      constructor <;> linarith⟩
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCU, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_singleton (x := planeTime p)) (isOpen_interior.prod isOpen_Ioo)
    (singleton_subset_iff.2 hpU)
  rw [nhdsSet_singleton] at hχ1
  have hχs : tsupport χ ⊆ C :=
    closure_minimal (fun x hx => by_contra fun h => hx (hχ0 x h)) hC.isClosed
  have hχc : HasCompactSupport χ := hC.of_isClosed_subset (isClosed_tsupport _) hχs
  have hχV : tsupport χ ⊆ interior V ×ˢ Ioo (0 : ℝ) 1 := (hχs.trans hCU).trans
    (prod_mono subset_rfl (Ioo_subset_Ioo (by linarith) (by linarith)))
  have hzero : ∀ q, S.toSlab.IsCriticalPoint q → q ≠ p →
      ∀ᶠ x in 𝓝 (planeTime q), χ x = 0 := fun q hq hne => by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => by
      have h' : q.2 ∈ Ioo (p.2 - η) (p.2 + η) := (hCU h).2
      exact (hgap q hq hne).not_ge (abs_le.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩)]
      with x hx using hχ0 x hx
  set W : Set SpaceTime := planeTime ⁻¹'
    ({z | ∀ᶠ x in 𝓝 z, χ x = 1} ∪ {z | ∀ᶠ x in 𝓝 z, χ x = 0})
  have hW : IsOpen W :=
    (isOpen_setOfPred_eventually_nhds.union isOpen_setOfPred_eventually_nhds).preimage
    planeTime.continuous
  have hev := (eventually_stationary_mem (S := S) hχ hχ hχV hχV hW fun q hq => by
    by_cases hqp : q = p
    exacts [.inl (hqp ▸ hχ1), .inr (hzero q hq hqp)]).and
    (eventually_norm_fderiv_le hχ hχ hχc hχc)
  obtain ⟨ε, hε, hok⟩ := Metric.eventually_nhds_iff.1
    ((Continuous.tendsto' (f := fun δ : ℝ => (δ, (0 : ℝ))) (by fun_prop) 0 0 rfl).eventually hev)
  obtain ⟨t', ht', hnear⟩ := exists_isGridTime_near ht.1.le (lt_min hη hε)
  obtain ⟨hmem, hsmall⟩ := hok (y := t' - p.2) (by
    simpa [Real.dist_eq] using hnear.trans_le (min_le_right _ _))
  set h : Trace.Space → ℝ := fun x => (t' - p.2) * χ x + 0 * χ x with hhdef
  have hh : ContDiff ℝ ∞ h := (contDiff_const.mul hχ).add (contDiff_const.mul hχ)
  have hsub : tsupport h ⊆ interior V ×ˢ Ioo (0 : ℝ) 1 := (tsupport_add _ _).trans
    (union_subset (tsupport_mul_subset_right.trans hχV) (tsupport_mul_subset_right.trans hχV))
  obtain ⟨R, hSR, hR, hΨ, hback, hnd'⟩ :=
    hS.exists_shifted hh (hχc.mul_left.add hχc.mul_left) hsub hsmall
  -- the new critical points
  obtain ⟨n, θ, hθ⟩ := S.toSlab.exists_surfaceCharts
  have hold : ∀ q', R.toSlab.IsCriticalPoint q' → R.toSlab.IsNondegenerateCriticalPoint q' ∧
      ((q' = (p.1, t') : Prop) ∨ S.toSlab.IsCriticalPoint q' ∧ q' ≠ p) := by
    intro q' hq'
    obtain ⟨q, hqS, hqt, rfl, hst⟩ := hback q' hq'
    obtain ⟨a, ha⟩ : ∃ a, ∀ᶠ x in 𝓝 (planeTime q), h x = a := by
      rcases hmem q hqS hqt hst with h' | h'
      exacts [⟨t' - p.2, h'.mono fun x hx => by simp [hhdef, hx]⟩,
        ⟨0, h'.mono fun x hx => by simp [hhdef, hx]⟩]
    have hcq : S.toSlab.IsCriticalPoint q := (isStationary_iff_of_fderiv_eq_zero hqS
      ((EventuallyEq.fderiv_eq (f := fun _ => a) ha).trans (by simp))).1 hst
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := hθ q hqS hqt
      obtain ⟨hy, hθy⟩ := (θ i).right_inv q hi hqS
      have hf : (fun v => ((θ i).toFun v).2 + h (planeTime ((θ i).toFun v))) =ᶠ[𝓝 ((θ i).inv q)]
          fun v => ((θ i).toFun v).2 + a := by
        filter_upwards [(planeTime.continuous.continuousAt.comp
          ((θ i).contDiffAt_toFun hy).continuousAt).eventually
            (show ∀ᶠ x in 𝓝 (planeTime ((θ i).toFun ((θ i).inv q))), h x = a from
              hθy.symm ▸ ha)] with v hv
        rw [Function.comp_apply] at hv
        rw [hv]
      rw [← hθy]
      refine hnd' (θ i) _ hy ((isStationary_toFun_iff hh (θ i) hy).1 (hθy.symm ▸ hst)) ?_
      rw [(hf.fderiv).fderiv_eq, show (fderiv ℝ fun v => ((θ i).toFun v).2 + a) =
        fderiv ℝ fun v => ((θ i).toFun v).2 from funext fun v => fderiv_add_const _]
      exact (Canon.LinkCobordism.isNondegenerateCriticalPoint_iff (θ i) hy (hθy.symm ▸ hcq)).1
        (hθy.symm ▸ (hS.critical q hcq).2)
    · by_cases hqp : q = p
      · subst hqp
        exact .inl (Prod.ext rfl (show q.2 + h (planeTime q) = t' by
          simp only [hhdef, hχ1.self_of_nhds]; ring))
      · have : h (planeTime q) = 0 := by
          simp only [hhdef, (hzero q hcq hqp).self_of_nhds, mul_zero, add_zero]
        rw [this, add_zero]
        exact .inr ⟨hcq, hqp⟩
  have hne : ∀ q, S.toSlab.IsCriticalPoint q → q ≠ p → q.2 ≠ t' := fun q hq hqp e =>
    (hgap q hq hqp).not_ge (e ▸ hnear.le.trans (min_le_left _ _))
  refine ⟨R, hSR, ⟨hR, finite_critical_of_nondegenerate R.toSlab fun q hq => (hold q hq).1,
    fun q hq => ⟨hR.critical_mem hq, (hold q hq).1⟩, fun q q' hq hq' e => ?_⟩, hΨ,
    fun q hq => (hold q hq).2.imp_left fun e => by rw [e]; exact ht'⟩
  obtain rfl | ⟨hc, hcp⟩ := (hold q hq).2 <;> obtain rfl | ⟨hc', hcp'⟩ := (hold q' hq').2
  exacts [rfl, absurd e.symm (hne q' hc' hcp'), absurd e (hne q hc hcp),
    hS.eq_of_time q q' hc hc' e]

/-- **Critical times on the grid.** -/
theorem exists_gridTimes (hS : IsFlatMorse S V z₀) :
    ∃ R, S.IsotopicB R ∧ IsFlatMorse R V z₀ ∧
      (∃ Ψ : Trace.Space ≃ₜ Trace.Space, (∀ x ∉ interior V ×ˢ Ioo (0 : ℝ) 1, Ψ x = x) ∧
        Ψ '' flatShadow S V = flatShadow R V) ∧
      ∀ q, R.toSlab.IsCriticalPoint q → IsGridTime q.2 := by
  obtain ⟨R, h₁, h₂, -, h₃, h₄⟩ := exists_improved (I := fun _ => True)
    (P := fun _ q => IsGridTime q.2) (fun S hS _ p hp _ => by
      obtain ⟨R, h₁, h₂, h₃, h₄⟩ := hS.exists_gridTime hp
      refine ⟨R, h₁, h₂, trivial, h₃, fun q hq => ?_⟩
      by_cases hg : IsGridTime q.2
      · exact .inl hg
      · exact (h₄ q hq).elim (fun h => absurd h hg) fun h => .inr ⟨h.1, hg, h.2⟩) hS trivial
  exact ⟨R, h₁, h₂, h₃, h₄⟩

end IsFlatMorse

end FloerLinks.EventValues

end
