/-
Homotopies of gapped Hamiltonians over the sphere of momenta.
-/
import Canon.AltlandZirnbauer.MomentumPhases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Homotopies over the sphere of momenta

A gapped Hamiltonian that is constant near infinity is one on the sphere `ℝ^d ∪ {∞}`, with its limit
as the value at infinity.  Two of them are homotopic exactly when they are so on the sphere, where
nothing is asked of the homotopy near infinity.

## Main results

* `AltlandZirnbauer.MomentumPair.homotopic_iff_onePoint`: homotopies are those on the sphere.
-/

open Filter Topology OnePoint Set

namespace AltlandZirnbauer.MomentumPair

section Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}

/-- The map of a space to its one-point compactification that keeps the ball of radius `R` and
stretches the shell of thickness one around it over the rest. -/
noncomputable def collapse (R : ℝ) (k : E) : OnePoint E :=
  if max 0 (‖k‖ - R) < 1 then ((1 - max 0 (‖k‖ - R))⁻¹ • k : E) else ∞

/-- This map is continuous. -/
theorem continuous_collapse (hR : 0 < R) : Continuous (collapse R : E → OnePoint E) := by
  have hs : Continuous fun k : E => max 0 (‖k‖ - R) := by fun_prop
  refine continuous_iff_continuousAt.2 fun k => ?_
  rcases lt_or_ge (max 0 (‖k‖ - R)) 1 with hk | hk
  · have h : ContinuousAt (fun k : E => (((1 - max 0 (‖k‖ - R))⁻¹ • k : E) : OnePoint E)) k :=
      OnePoint.continuous_coe.continuousAt.comp
        (((continuousAt_const.sub hs.continuousAt).inv₀ (sub_pos.2 hk).ne').smul continuousAt_id)
    refine h.congr ?_
    filter_upwards [hs.continuousAt.eventually_lt continuousAt_const hk] with k' hk'
    exact (if_pos hk').symm
  · rw [ContinuousAt, collapse, if_neg hk.not_gt, Tendsto, OnePoint.le_nhds_infty]
    intro s _ hs'
    obtain ⟨M, hM⟩ := hs'.isBounded.exists_norm_le
    have hkR : R < ‖k‖ := by
      rcases le_max_iff.1 hk with h | h <;> linarith
    refine mem_map.2 ?_
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hkR,
      hs.continuousAt.eventually_const_lt
        ((sub_lt_self 1 (show 0 < R / (|M| + 1) by positivity)).trans_le hk)] with k' h₁ h₂
    rw [mem_preimage, collapse]
    split_ifs with h
    · refine .inl ⟨_, fun hmem => ?_, rfl⟩
      have h₃ := hM _ hmem
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (sub_pos.2 h).le,
        inv_mul_le_iff₀ (sub_pos.2 h)] at h₃
      have h₄ : 1 - max 0 (‖k'‖ - R) ≤ R / (|M| + 1) := by linarith
      have h₅ : (1 - max 0 (‖k'‖ - R)) * M ≤ R / (|M| + 1) * (|M| + 1) :=
        (mul_le_mul_of_nonneg_left ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
          (sub_pos.2 h).le).trans (mul_le_mul_of_nonneg_right h₄ (by positivity))
      rw [div_mul_cancel₀ _ (by positivity)] at h₅
      linarith
    · exact .inr rfl

/-- It carries opposite points to opposite points. -/
theorem collapse_cases (R : ℝ) (k : E) :
    (∃ c : ℝ, 1 ≤ c ∧ (‖k‖ ≤ R → c = 1) ∧ collapse R k = (c • k : E) ∧
      collapse R (-k) = (c • -k : E)) ∨ R < ‖k‖ ∧ collapse R k = ∞ ∧ collapse R (-k) = ∞ := by
  unfold collapse
  rw [norm_neg]
  split_ifs with h
  · refine .inl ⟨_, (one_le_inv₀ (sub_pos.2 h)).2 (sub_le_self 1 (le_max_left _ _)), fun hk => ?_,
      rfl, rfl⟩
    rw [max_eq_left (sub_nonpos.2 hk), sub_zero, inv_one]
  · refine .inr ⟨?_, rfl, rfl⟩
    rcases le_max_iff.1 (not_lt.1 h) with h | h <;> linarith

/-- Outside a larger ball it is constant. -/
theorem collapse_eq_infty {k : E} (h : R + 1 < ‖k‖) : collapse R k = ∞ :=
  if_neg (not_lt.2 (le_max_of_le_right (by linarith)))

end Collapse

variable {L : CartanLabel} {d : ℕ}

/-- A family of operators is admissible if it agrees with an admissible one at each momentum and its
opposite. -/
theorem isAdmissible_of_forall {V : ClassSpace L} {K : Type} [Neg K]
    {f : K → V.carrier →L[ℂ] V.carrier}
    (h : ∀ k, ∃ g : K → V.carrier →L[ℂ] V.carrier, V.IsAdmissible g ∧
      ∃ k', f k = g k' ∧ f (-k) = g (-k')) : V.IsAdmissible f := by
  refine ⟨fun k => ?_, fun ε hε k v => ?_, fun ε hε k v => ?_, fun hL k v => ?_⟩ <;>
    obtain ⟨g, hg, k', e, e'⟩ := h k
  · rw [e]
    exact hg.1 k'
  · rw [e, e']
    exact hg.2.1 ε hε k' v
  · rw [e, e']
    exact hg.2.2.1 ε hε k' v
  · rw [e]
    exact hg.2.2.2 hL k' v

/-- Pairs with the same Hamiltonian and limit are equal. -/
theorem mk_congr {V : ClassSpace L} {F G : C(EuclideanSpace ℝ (Fin d), V.carrier →L[ℂ] V.carrier)}
    {F' : V.carrier →L[ℂ] V.carrier} (h : F = G) {hF hF' hFR hG hGR} :
    (⟨V, F, F', hF, hF', hFR⟩ : MomentumPair L d) = ⟨V, G, F', hG, hF', hGR⟩ := by
  subst h
  rfl

/-- **Two pairs `(F, F_∞)` and `(G, G_∞)` on one system are homotopic** exactly when the gapped
Hamiltonians on the sphere `ℝ^d ∪ {∞}` that they are, with `F_∞` and `G_∞` as values at infinity,
are joined by a continuous path of gapped Hamiltonians of the class on the sphere. -/
theorem homotopic_iff_onePoint {V : ClassSpace L}
    {F G : C(EuclideanSpace ℝ (Fin d), V.carrier →L[ℂ] V.carrier)}
    {F' G' : V.carrier →L[ℂ] V.carrier} (hF : V.IsAdmissible F) (hG : V.IsAdmissible G)
    (hF' : V.IsAdmissible fun _ : EuclideanSpace ℝ (Fin d) => F')
    (hG' : V.IsAdmissible fun _ : EuclideanSpace ℝ (Fin d) => G')
    (hFR : ∃ R : ℝ, ∀ k, R < ‖k‖ → F k = F') (hGR : ∃ R : ℝ, ∀ k, R < ‖k‖ → G k = G') :
    Homotopic ⟨V, F, F', hF, hF', hFR⟩ ⟨V, G, G', hG, hG', hGR⟩ ↔
      ∃ H : C(unitInterval × OnePoint (EuclideanSpace ℝ (Fin d)), V.carrier →L[ℂ] V.carrier),
        (∀ t, V.IsAdmissible (fun k : EuclideanSpace ℝ (Fin d) => H (t, k)) ∧
          V.IsAdmissible fun _ : EuclideanSpace ℝ (Fin d) => H (t, ∞)) ∧
        (∀ k : EuclideanSpace ℝ (Fin d), H (0, k) = F k ∧ H (1, k) = G k) ∧
          H (0, ∞) = F' ∧ H (1, ∞) = G' := by
  constructor
  · rintro ⟨V', H, Hlim, h, h', R, hR, e, e'⟩
    obtain ⟨rfl, e₁, e₂⟩ := MomentumPair.mk.inj e
    obtain ⟨-, e₃, e₄⟩ := MomentumPair.mk.inj e'
    obtain rfl := eq_of_heq e₁
    obtain rfl := eq_of_heq e₂
    obtain rfl := eq_of_heq e₃
    obtain rfl := eq_of_heq e₄
    refine ⟨⟨fun p => p.2.elim (Hlim p.1) fun k => H (p.1, k), ?_⟩, fun t => ⟨h t, h' t⟩,
      fun k => ⟨rfl, rfl⟩, rfl, rfl⟩
    refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    induction x using OnePoint.rec with
    | infty =>
      refine ((Hlim.continuous.comp continuous_fst).continuousAt (x := (t, ∞))).congr ?_
      filter_upwards [continuousAt_snd.eventually (hasBasis_nhds_infty.mem_of_mem
        ⟨Metric.isClosed_closedBall, isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R⟩)]
      rintro ⟨t', x⟩ (⟨k, hk, rfl⟩ | rfl)
      · exact (hR t' k (by simpa using hk)).symm
      · rfl
    | coe k =>
      exact ((IsOpenEmbedding.id.prodMap isOpenEmbedding_coe).continuousAt_iff (x := (t, k))).1
        H.continuous.continuousAt
  · rintro ⟨H, h, hk, rfl, rfl⟩
    obtain ⟨R₁, hR₁⟩ := hFR
    obtain ⟨R₂, hR₂⟩ := hGR
    set R := max 1 (max R₁ R₂)
    have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
    have key : ∀ {F : C(EuclideanSpace ℝ (Fin d), V.carrier →L[ℂ] V.carrier)} (t : unitInterval)
        {r : ℝ}, r ≤ R → (∀ k, r < ‖k‖ → F k = H (t, ∞)) →
        (∀ k : EuclideanSpace ℝ (Fin d), H (t, k) = F k) → ∀ k, F k = H (t, collapse R k) := by
      intro F t r hr hF' hF k
      obtain ⟨c, hc, hc', e, -⟩ | ⟨hk, e, -⟩ := collapse_cases R k
      · rw [e, hF]
        rcases le_or_gt ‖k‖ R with hk | hk
        · rw [hc' hk, one_smul]
        · rw [hF' k (hr.trans_lt hk), hF' (c • k) (hr.trans_lt (hk.trans_le ?_))]
          rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hc)]
          exact le_mul_of_one_le_left (norm_nonneg k) hc
      · rw [e, hF' k (hr.trans_lt hk)]
    refine ⟨V, ⟨fun p => H (p.1, collapse R p.2), H.continuous.comp
      (continuous_fst.prodMk ((continuous_collapse hR).comp continuous_snd))⟩,
      ⟨fun t => H (t, ∞), by fun_prop⟩, fun t => isAdmissible_of_forall fun k => ?_,
      fun t => (h t).2, R + 1, fun t k hk => ?_, ?_, ?_⟩
    · obtain ⟨c, -, -, e, e'⟩ | ⟨-, e, e'⟩ := collapse_cases R k
      · refine ⟨_, (h t).1, c • k, congrArg (fun x => H (t, x)) e, ?_⟩
        rw [← smul_neg]
        exact congrArg (fun x => H (t, x)) e'
      · exact ⟨_, (h t).2, k, congrArg (fun x => H (t, x)) e, congrArg (fun x => H (t, x)) e'⟩
    · exact congrArg (fun x => H (t, x)) (collapse_eq_infty hk)
    · exact mk_congr (ContinuousMap.ext (key 0 ((le_max_left _ _).trans (le_max_right _ _)) hR₁
        fun k => (hk k).1))
    · exact mk_congr (ContinuousMap.ext (key 1 ((le_max_right _ _).trans (le_max_right _ _)) hR₂
        fun k => (hk k).2))

end AltlandZirnbauer.MomentumPair
