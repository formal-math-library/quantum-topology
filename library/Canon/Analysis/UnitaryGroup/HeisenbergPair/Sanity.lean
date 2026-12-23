/-
Tests for Heisenberg pairs.
-/
import Canon.Analysis.UnitaryGroup.HeisenbergPair
import Canon.Analysis.UnitaryGroup.Schrodinger
import Canon.Lemmas.Analysis.UnitaryGroup.GeneratorGraph
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger

/-!
# Tests for Heisenberg pairs

* momentum and position of one variable form a pair;
* in the opposite order they do not, and neither do commuting groups;
* conjugation by the second group multiplies the first by a phase;
* the generators satisfy `[P, X] = 1 / (2 π i)`.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace IsHeisenbergPair.Sanity

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Momentum and position of the same variable form a Heisenberg pair. -/
theorem momentum_position (i : I) :
    IsHeisenbergPair (Schrodinger.momentumGroup i) (Schrodinger.positionGroup i) where
  fst := Schrodinger.unitaryGroup_momentumGroup i
  snd := Schrodinger.unitaryGroup_positionGroup i
  weyl s t := by
    ext f : 1
    simp only [mul_apply_eq_comp, smul_apply]
    refine Lp.ext ?_
    have hq := (measurePreserving_add_right (volume : Measure (I → ℝ))
      (Pi.single i (s / (2 * Real.pi)))).quasiMeasurePreserving
    filter_upwards [Schrodinger.coeFn_translation (Pi.single i (s / (2 * Real.pi)))
        (Schrodinger.positionGroup i t f),
      hq.ae_eq_comp (Schrodinger.coeFn_phase ⟨fun x => t * x i, by fun_prop⟩ f),
      Lp.coeFn_smul (Complex.exp (((s * t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I))
        (Schrodinger.positionGroup i t (Schrodinger.momentumGroup i s f)),
      Schrodinger.coeFn_phase ⟨fun x => t * x i, by fun_prop⟩ (Schrodinger.momentumGroup i s f),
      Schrodinger.coeFn_translation (Pi.single i (s / (2 * Real.pi))) f]
      with x h1 h2 h3 h4 h5
    simp only [Function.comp_apply, ContinuousMap.coe_mk] at h2 h4
    simp only [Schrodinger.momentumGroup, Schrodinger.positionGroup] at h1 h2 h3 h4 h5 ⊢
    rw [h1, show (Schrodinger.phase _ f : (I → ℝ) → ℂ) (x + Pi.single i (s / (2 * Real.pi))) = _
      from h2, h3, Pi.smul_apply, smul_eq_mul, h4, h5, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [Pi.add_apply, Pi.single_eq_same]
    push_cast
    ring

/-- A member of the second group turns the first group by a phase. -/
theorem conj_fst {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P X : ℝ → H →L[ℂ] H} (h : IsHeisenbergPair P X) (s t : ℝ) :
    X (-t) * P s * X t = Complex.exp (((s * t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) • P s := by
  rw [mul_assoc, h.weyl, mul_smul_comm, ← mul_assoc, ← h.snd.map_add, neg_add_cancel,
    h.snd.map_zero, one_mul]

/-- **The relation of Heisenberg**: `[P, X] = 1 / (2 π i)` for the generators, on every vector at
which `P`, `X` and `X P` are defined. -/
theorem generator_commutator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P X : ℝ → H →L[ℂ] H} (h : IsHeisenbergPair P X)
    (v : (UnitaryGroup.generator P).domain) (hv : (v : H) ∈ (UnitaryGroup.generator X).domain)
    (hP : UnitaryGroup.generator P v ∈ (UnitaryGroup.generator X).domain) :
    ∃ hX : UnitaryGroup.generator X ⟨v, hv⟩ ∈ (UnitaryGroup.generator P).domain,
      UnitaryGroup.generator P ⟨_, hX⟩ - UnitaryGroup.generator X ⟨_, hP⟩ =
        (2 * Real.pi * Complex.I)⁻¹ • (v : H) := by
  set a := UnitaryGroup.generator P v
  set b := UnitaryGroup.generator X ⟨v, hv⟩
  set c := UnitaryGroup.generator X ⟨a, hP⟩
  have ha := UnitaryGroup.hasDerivAt_generator v
  have hPX (t : ℝ) : HasDerivAt (fun s => P s (X t (v : H)))
      (((t / (2 * Real.pi) : ℝ) * Complex.I : ℂ) • X t (v : H) + Complex.I • X t a) 0 := by
    have h2 : HasDerivAt (fun s : ℝ =>
        Complex.exp (((s * t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I))
        (((t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const t).div_const
        (2 * Real.pi)).ofReal_comp.mul_const Complex.I).cexp
    have h4 := h2.fun_smul (((X t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ha)
    rw [show (fun s => P s (X t (v : H))) = fun s : ℝ =>
        Complex.exp (((s * t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) • X t (P s (v : H)) from
      funext fun s => congrArg (fun T : H →L[ℂ] H => T v) (h.weyl s t)]
    simpa [h.fst.map_zero, add_comm] using h4
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝[≠] 0) := exists_seq_tendsto _
  obtain ⟨ht0, hne⟩ := tendsto_nhdsWithin_iff.1 ht
  have hb := (UnitaryGroup.hasDerivAt_generator (U := X) ⟨v, hv⟩).tendsto_slope.comp ht
  have hc := (UnitaryGroup.hasDerivAt_generator (U := X) ⟨a, hP⟩).tendsto_slope.comp ht
  have hX := ((h.snd.continuous v).tendsto 0).comp ht0
  obtain ⟨N, hN⟩ := eventually_atTop.1 hne
  have key := h.fst.generator_closed
    (x := fun n => -Complex.I • slope (fun t => X t (v : H)) 0 (t (n + N)))
    (z := fun n => ((2 * Real.pi)⁻¹ : ℂ) • X (t (n + N)) (v : H) +
      slope (fun t => X t a) 0 (t (n + N)))
    (fun n => ?_) ((hb.const_smul (-Complex.I)).comp (tendsto_add_atTop_nat N))
    (((hX.const_smul _).add hc).comp (tendsto_add_atTop_nat N))
  · rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, h.snd.map_zero] at key
    obtain ⟨⟨y, hy⟩, rfl, h1⟩ := (LinearPMap.mem_graph_iff _).1
      ((UnitaryGroup.mem_graph_generator b (c + (2 * Real.pi * Complex.I)⁻¹ • (v : H))).2 (by
        convert key using 1
        rw [smul_add, smul_smul, add_comm, mul_inv, mul_left_comm,
          mul_inv_cancel₀ Complex.I_ne_zero]
        simp [c]))
    exact ⟨hy, by rw [h1, add_sub_cancel_left]⟩
  · have hn : (t (n + N) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hN _ (Nat.le_add_left _ _))
    have h1 := ((hPX (t (n + N))).fun_sub ha).fun_const_smul (-Complex.I * (t (n + N) : ℂ)⁻¹)
    have h2 (w : H) : slope (fun t => X t w) 0 (t (n + N)) =
        (t (n + N) : ℂ)⁻¹ • (X (t (n + N)) w - w) := by
      rw [slope_def_module, sub_zero, h.snd.map_zero, ← Complex.coe_smul, Complex.ofReal_inv]
      rfl
    simp only [h2, map_smul, map_sub, smul_smul]
    convert h1 using 1
    rw [smul_sub (-Complex.I * _), smul_add, smul_smul, smul_smul, smul_smul, smul_sub,
      add_sub_assoc, show -Complex.I * (t (n + N) : ℂ)⁻¹ * Complex.I = (t (n + N) : ℂ)⁻¹ by
        linear_combination -(t (n + N) : ℂ)⁻¹ * Complex.I_mul_I]
    congr 2
    push_cast
    field_simp
    rw [Complex.I_sq, neg_neg]

/-- On a space other than zero no group forms a pair with a group commuting with it. -/
theorem not_of_commute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    {P X : ℝ → H →L[ℂ] H} (hc : ∀ s t, P s * X t = X t * P s) : ¬ IsHeisenbergPair P X := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have e := congrArg (fun T : H →L[ℂ] H => T v) (h.weyl (2 * Real.pi) Real.pi)
  simp only [hc, smul_apply] at e
  rw [show ((2 * Real.pi * Real.pi / (2 * Real.pi) : ℝ) : ℂ) = (Real.pi : ℂ) by
    rw [mul_div_cancel_left₀ _ (by positivity)], Complex.exp_pi_mul_I, neg_smul, one_smul] at e
  have hne : X Real.pi (P (2 * Real.pi) v) ≠ 0 := fun h0 => hv <| norm_eq_zero.1 <| by
    rw [← h.fst.norm_map (2 * Real.pi) v, ← h.snd.norm_map Real.pi, h0, norm_zero]
  simp only [mul_apply_eq_comp] at e
  exact hne ((smul_eq_zero.1 (show (2 : ℂ) • X Real.pi (P (2 * Real.pi) v) = 0 by
    rw [two_smul]; nth_rewrite 1 [e]; rw [neg_add_cancel])).resolve_left two_ne_zero)

/-- The two trivial groups on the complex line form no pair. -/
theorem not_trivialPair :
    ¬ IsHeisenbergPair (fun _ : ℝ => (1 : ℂ →L[ℂ] ℂ)) (fun _ : ℝ => (1 : ℂ →L[ℂ] ℂ)) :=
  not_of_commute fun _ _ => rfl

/-- The pair of a variable in the opposite order, position first, is no Heisenberg pair. -/
theorem not_position_momentum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] {P X : ℝ → H →L[ℂ] H} (h : IsHeisenbergPair P X) : ¬ IsHeisenbergPair X P := by
  intro h'
  have e : ∀ v : H, P 1 (X Real.pi v) =
      Complex.exp (((Real.pi / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) •
        Complex.exp (((Real.pi / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) • P 1 (X Real.pi v) := by
    intro v
    have h1 := congrArg (fun T : H →L[ℂ] H => T v) (h.weyl 1 Real.pi)
    have h2 := congrArg (fun T : H →L[ℂ] H => T v) (h'.weyl Real.pi 1)
    simp only [mul_apply_eq_comp, smul_apply, one_mul, mul_one] at h1 h2
    rw [h2] at h1
    exact h1
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have e1 := e v
  rw [smul_smul, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← add_div, ← two_mul,
    div_self (by positivity), Complex.ofReal_one, one_mul] at e1
  have hne : P 1 (X Real.pi v) ≠ 0 := fun h0 => hv <| norm_eq_zero.1 <| by
    rw [← h.snd.norm_map Real.pi v, ← h.fst.norm_map 1, h0, norm_zero]
  have h0 : (Complex.exp Complex.I - 1) • P 1 (X Real.pi v) = 0 := by
    rw [sub_smul, one_smul, ← e1, sub_self]
  rcases smul_eq_zero.1 h0 with h3 | h3
  · have := congrArg Complex.im (sub_eq_zero.1 h3)
    simp [Complex.exp_im] at this
    exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])).ne' this
  · exact hne h3

end IsHeisenbergPair.Sanity

end
