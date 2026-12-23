/-
Branches of the logarithm on a compact set of the plane and the separation of zero from infinity.
-/
import Canon.Lemmas.Topology.SurfaceHomogeneous
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Logarithms and separation in the plane

A compact set of the plane which misses zero carries a continuous branch of the logarithm exactly
when it does not separate zero from infinity.  So a circle of a punctured plane which winds
trivially about zero leaves a connected set reaching from zero to infinity: the two basepoints of
a planar surface lie on one side of it.

## Main results

* `FloerAnalysis.exists_log_of_isPreconnected`: no separation gives a branch.
* `FloerAnalysis.exists_isPreconnected_of_log`: a branch gives no separation.
-/

open Set Filter Topology Metric Complex

noncomputable section

namespace FloerAnalysis

/-- If a connected set comes arbitrarily close to zero and to infinity and misses a compact set,
then the compact set has a branch of the logarithm. -/
theorem exists_log_of_isPreconnected {K C : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K)
    (hC : IsPreconnected C) (hd : Disjoint C K) (h0 : (0 : ℂ) ∈ closure C)
    (hb : ¬Bornology.IsBounded C) :
    ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ x ∈ K, exp (L x) = x := by
  let good : ℂ → Prop := fun a => ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ x ∈ K, exp (L x) = x - a
  have hstep : ∀ a b : ℂ, (∀ x ∈ K, ‖a - b‖ < ‖x - a‖) → good a → good b := by
    rintro a b hab ⟨L, hL, hL'⟩
    have hs : ∀ x ∈ K, (x - b) / (x - a) ∈ slitPlane ∧ (x - b) / (x - a) ≠ 0 := fun x hx => by
      have hne : x - a ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (hab x hx))
      have hmem : (x - b) / (x - a) ∈ slitPlane := ball_one_subset_slitPlane (by
        rw [mem_ball, dist_eq_norm, div_sub_one hne, norm_div, sub_sub_sub_cancel_left,
          div_lt_one (norm_pos_iff.2 hne)]
        exact hab x hx)
      exact ⟨hmem, slitPlane_ne_zero hmem⟩
    have hne : ∀ x ∈ K, x - a ≠ 0 := fun x hx =>
      norm_pos_iff.1 ((norm_nonneg _).trans_lt (hab x hx))
    refine ⟨fun x => L x + log ((x - b) / (x - a)), hL.add fun x hx => ?_, fun x hx => ?_⟩
    · exact ((continuousAt_id.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (hne x hx)).continuousWithinAt.clog (hs x hx).1
    · rw [exp_add, hL' x hx, exp_log (hs x hx).2]
      field_simp [hne x hx]
  have hloc : ∀ a ∉ K, ∀ᶠ b in 𝓝 a, good a ↔ good b := by
    intro a ha
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl a ha
    filter_upwards [ball_mem_nhds a (half_pos hε)] with b hb
    rw [mem_ball, dist_eq_norm] at hb
    have hfar : ∀ x ∈ K, ε ≤ ‖x - a‖ := fun x hx => by
      by_contra h
      exact hball (mem_ball_iff_norm.2 (not_le.1 h)) hx
    refine ⟨hstep a b fun x hx => ?_, hstep b a fun x hx => ?_⟩
    · rw [norm_sub_rev]; linarith [hfar x hx]
    · have := norm_sub_le_norm_sub_add_norm_sub x b a
      linarith [hfar x hx]
  have hC' : IsPreconnected (insert 0 C) :=
    hC.subset_closure (subset_insert _ _) (insert_subset h0 subset_closure)
  have hmiss : ∀ a ∈ insert 0 C, a ∉ K :=
    forall_mem_insert.2 ⟨hK0, fun a ha => disjoint_left.1 hd ha⟩
  have : PreconnectedSpace (insert 0 C : Set ℂ) := Subtype.preconnectedSpace hC'
  have hlc : IsLocallyConstant fun a : (insert 0 C : Set ℂ) => good a :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun a =>
      (continuous_subtype_val.tendsto a).eventually
        ((hloc a (hmiss a a.2)).mono fun b hb => propext hb.symm)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  obtain ⟨a, haC, haR⟩ : ∃ a ∈ C, max R 0 < ‖a‖ := by
    by_contra h
    push Not at h
    exact hb (isBounded_iff_forall_norm_le.2 ⟨_, h⟩)
  have ha0 : a ≠ 0 := norm_pos_iff.1 ((le_max_right R 0).trans_lt haR)
  have hga : good a := by
    have hs : ∀ x ∈ K, 1 - x / a ∈ slitPlane := fun x hx => ball_one_subset_slitPlane (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_div,
        div_lt_one (norm_pos_iff.2 ha0)]
      exact (hR x hx).trans_lt ((le_max_left R 0).trans_lt haR))
    refine ⟨fun x => log (-a) + log (1 - x / a), continuousOn_const.add fun x hx => ?_,
      fun x hx => ?_⟩
    · exact (continuousAt_const.sub (continuousAt_id.div_const a)).continuousWithinAt.clog (hs x hx)
    · rw [exp_add, exp_log (neg_ne_zero.2 ha0), exp_log (slitPlane_ne_zero (hs x hx))]
      field_simp
      ring
  have := hlc.apply_eq_of_preconnectedSpace ⟨0, mem_insert _ _⟩ ⟨a, mem_insert_of_mem _ haC⟩
  obtain ⟨L, hL, hL'⟩ := this.mpr hga
  exact ⟨L, hL, fun x hx => by simpa using hL' x hx⟩

/-- If a compact set has a branch of the logarithm, an open connected set off it and off finitely
many points comes arbitrarily close to zero and to infinity. -/
theorem exists_isPreconnected_of_log {K : Set ℂ} (hK : IsCompact K) {L : ℂ → ℂ}
    (hL : ContinuousOn L K) (hL' : ∀ x ∈ K, exp (L x) = x) {P : Set ℂ} (hP : P.Finite) :
    ∃ C : Set ℂ, IsPreconnected C ∧ Disjoint C (K ∪ P) ∧ (0 : ℂ) ∈ closure C ∧
      ¬Bornology.IsBounded C := by
  classical
  have hK0 : (0 : ℂ) ∈ Kᶜ := fun h => exp_ne_zero _ (hL' 0 h)
  set A := connectedComponentIn Kᶜ 0
  have hAo : IsOpen A := hK.isClosed.isOpen_compl.connectedComponentIn
  have hA0 : (0 : ℂ) ∈ A := mem_connectedComponentIn hK0
  have hfr : frontier A ⊆ K := by
    intro x hx
    by_contra hxK
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (frontier_subset_closure hx) _
      hK.isClosed.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hxK)
    have hxA : x ∈ A := by
      rw [show A = connectedComponentIn Kᶜ y from connectedComponentIn_eq hy2,
        ← connectedComponentIn_eq hy1]
      exact mem_connectedComponentIn hxK
    exact hx.2 (hAo.interior_eq.symm ▸ hxA)
  have hunb : ¬Bornology.IsBounded A := by
    intro hb
    obtain ⟨T, hT⟩ := ContinuousMap.exists_restrict_eq (Y := ℂ) hK.isClosed
      ⟨K.domRestrict L, continuousOn_iff_continuous_domRestrict.1 hL⟩
    have hT' : ∀ x ∈ K, exp (T x) = x := fun x hx => by
      rw [show T x = L x from DFunLike.congr_fun hT ⟨x, hx⟩, hL' x hx]
    set F : ℂ → ℂ := A.piecewise (fun x => exp (T x)) id
    have hF : Continuous F :=
      continuous_piecewise (fun x hx => hT' x (hfr hx)) (T.continuous.cexp).continuousOn
        continuous_id.continuousOn
    have hF0 : (0 : ℂ) ∉ F '' univ := by
      rintro ⟨x, -, hx⟩
      by_cases hxA : x ∈ A
      · simp [F, hxA] at hx
      · simp [F, hxA] at hx
        exact hxA (hx ▸ hA0)
    have hsc : IsSimplyConnected (univ : Set ℂ) := by
      have := (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace univ_nonempty
      exact SimplyConnectedSpace.ofContractible _
    obtain ⟨G, hG, hG'⟩ := exists_continuousOn_eqOn_exp_comp
      hsc isOpen_univ
      hF.continuousOn hF0
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    set r := max R 0 + 1
    have hr : 0 < r := by positivity
    -- a branch on a circle which misses the bounded piece
    let g : ℝ → ℂ := fun t => G (r * exp (t * I)) - t * I
    have hg : Continuous g := by
      have := continuousOn_univ.1 hG
      fun_prop
    have hval : ∀ t, exp (g t) = r := fun t => by
      have hout : (r : ℂ) * exp (t * I) ∉ A := fun h => by
        have := hR _ h
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
          Real.norm_of_nonneg hr.le] at this
        linarith [le_max_left R 0]
      have := hG' (mem_univ ((r : ℂ) * exp (t * I)))
      simp only [Function.comp_apply, F, piecewise_eq_of_notMem _ _ _ hout, id] at this
      rw [exp_sub, this]
      field_simp
    have hconst : ∀ t, g t = g 0 := fun t => by
      have hlc : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq _).2 fun s => by
        filter_upwards [hg.continuousAt.eventually (ball_mem_nhds (g s) Real.two_pi_pos)]
          with u hu
        obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((hval u).trans (hval s).symm)
        rw [dist_eq_norm, hn, add_sub_cancel_left] at hu
        have hn' : ‖(n : ℂ) * (2 * Real.pi * I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
          simp [abs_of_pos Real.pi_pos]
        rw [hn'] at hu
        have hn0 : n = 0 := by
          by_contra h
          have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
          nlinarith [Real.two_pi_pos]
        simp [hn, hn0]
      exact hlc.apply_eq_of_preconnectedSpace t 0
    have := hconst (2 * Real.pi)
    simp [g, exp_two_pi_mul_I, Real.pi_ne_zero] at this
  refine ⟨A \ (P ∪ {0}), SurfaceHomogeneous.isPreconnected_diff_finite hAo
    isPreconnected_connectedComponentIn (hP.union (finite_singleton 0)), ?_, ?_, fun h => hunb ?_⟩
  · exact disjoint_left.2 fun x hx hx' => hx'.elim
      (fun hk => connectedComponentIn_subset _ _ hx.1 hk) fun hp => hx.2 (Or.inl hp)
  · refine mem_closure_iff.2 fun o ho h0o => ?_
    have : (o ∩ A).Infinite := infinite_of_mem_nhds (0 : ℂ) ((ho.inter hAo).mem_nhds ⟨h0o, hA0⟩)
    obtain ⟨x, hx, hx'⟩ := this.sdiff (hP.union (finite_singleton 0)) |>.nonempty
    exact ⟨x, hx.1, hx.2, hx'⟩
  · exact (h.union (hP.union (finite_singleton 0)).isBounded).subset
      fun x hx => (em (x ∈ P ∪ {0})).symm.imp (fun h => ⟨hx, h⟩) id

end FloerAnalysis

end
