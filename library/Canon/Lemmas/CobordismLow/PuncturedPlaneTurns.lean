import Canon.Lemmas.CobordismLow.PlaneWinding
import Canon.Lemmas.ContinuousLog.Holes

/-!
# Turns of coframings of the plane with punctures

A diffeomorphism of the plane which is the identity near finitely many real punctures acts on the
coframings of the complement of the punctures. On a curve of tangent vectors the turning changes
by the difference of two terms, one at each end, which depend only on the degrees of the coframing
at the punctures and on integers attached to the diffeomorphism.

## Main definitions

* `CobordismLow.PlaneIsotopy.endTerm`: the term at an end.

## Main results

* `CobordismLow.PlaneIsotopy.winding_coframe_sub_punctured`: the formula.
* `CobordismLow.PlaneIsotopy.endTerm_eq_zero`, `CobordismLow.PlaneIsotopy.endTerm_eq`: the term
  far away and near a puncture.
* `CobordismLow.PlaneIsotopy.exists_turns`: the integers.
-/

open Set Topology Filter Complex Metric
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

namespace PlaneIsotopy

variable (G : PlaneIsotopy) {n : ℕ} {c : Fin n → ℝ} {u : Fin n → ℤ} {x : ℂ}

/-- The term of the end `x` of a curve in the change of the turning of a coframing of degree
`u j` at the puncture `c j`. -/
def endTerm (c : Fin n → ℝ) (u : Fin n → ℤ) (x : ℂ) : ℝ :=
  ∑ j, u j * G.pairTurn x (c j) + G.pointTurn x

/-- An end far away contributes nothing. -/
theorem endTerm_eq_zero (hG : ∀ j, G.toFun 1 (c j) = c j) (hr : G.radius < ‖x‖)
    (hx : ∀ j, ‖(c j : ℂ)‖ < ‖x‖) : G.endTerm c u x = 0 := by
  have h : ∀ j, G.pairTurn x (c j) = 0 := fun j ↦
    G.pairTurn_eq_zero (max_lt hr (hx j)) (hG j)
  simp [endTerm, h, G.pointTurn_eq_zero hr]

/-- An end in a convex open set of fixed points around the puncture `c i` contributes
`1 + u i` times the turn at the puncture and `u j` times the turn of the pair for each other
puncture. -/
theorem endTerm_eq (hG : ∀ j, G.toFun 1 (c j) = c j) {B : Set ℂ} (hB : Convex ℝ B)
    (hBo : IsOpen B) (hf : EqOn (G.toFun 1) id B) {i : Fin n} (hi : (c i : ℂ) ∈ B) (hx : x ∈ B)
    (hxi : x ≠ c i) (hj : ∀ j, j ≠ i → (c j : ℂ) ∉ B) :
    G.endTerm c u x = (1 + u i) * G.pointTurn (c i) +
      ∑ j ∈ Finset.univ.erase i, u j * G.pairTurn (c i) (c j) := by
  have e : ∀ j ∈ Finset.univ.erase i,
      (u j : ℝ) * G.pairTurn x (c j) = u j * G.pairTurn (c i) (c j) := fun j hji ↦ by
    rw [G.pairTurn_eq hB hf hx hi (hj j (Finset.ne_of_mem_erase hji)) (hG j)]
  rw [endTerm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl e,
    G.pointTurn_eq hB hBo hf hx hi, G.pairTurn_eq_pointTurn hB hBo hf hx hi hxi]
  ring

/-- The turns of the punctures and of their pairs are integers, the second symmetric. -/
theorem exists_turns (hc : StrictMono c) (hG : ∀ j, G.toFun 1 =ᶠ[𝓝 (c j : ℂ)] id) :
    ∃ (r : Fin n → ℤ) (A : Fin n → Fin n → ℤ), (∀ i, G.pointTurn (c i) = r i) ∧
      (∀ i j, i ≠ j → G.pairTurn (c i) (c j) = A i j) ∧ (∀ i j, A i j = A j i) ∧
      ∀ i, A i i = 0 := by
  have hne : ∀ i j, i ≠ j → (c i : ℂ) ≠ c j := fun i j h ↦ by exact_mod_cast hc.injective.ne h
  choose r hr using fun i ↦ G.pointTurn_eq_intCast (hG i)
  have hA : ∀ i j, ∃ m : ℤ, if i = j then m = 0 else G.pairTurn (c i) (c j) = m := fun i j ↦ by
    split_ifs with h
    · exact ⟨0, rfl⟩
    · exact G.pairTurn_eq_intCast (hG i).eq_of_nhds (hG j).eq_of_nhds (hne i j h)
  choose A hA using hA
  have hA' : ∀ i j, i ≠ j → G.pairTurn (c i) (c j) = A i j := fun i j h ↦ by
    simpa [h] using hA i j
  refine ⟨r, A, hr, hA', fun i j ↦ ?_, fun i ↦ by simpa using hA i i⟩
  rcases eq_or_ne i j with rfl | h
  · rfl
  · exact_mod_cast ((hA' i j h).symm.trans ((G.pairTurn_comm (hne i j h)).trans (hA' j i h.symm)))

/-- On a small circle around a puncture, the distance to the puncture turns once and the
distance to any other puncture does not turn. -/
theorem winding_circle (hc : StrictMono c) {j : Fin n} {δ : ℝ} (hδ : 0 < δ)
    (hδ' : ∀ k, k ≠ j → δ < |c k - c j|) (k : Fin n) :
    winding (fun s : ℝ ↦ (c j : ℂ) + δ * exp ((2 * π * s : ℝ) * I) - c k) 0 1 =
      if k = j then 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [add_sub_cancel_left]
    rw [winding_const_mul (ofReal_ne_zero.2 hδ.ne') (by fun_prop) fun _ ↦ exp_ne_zero _]
    simpa using winding_exp_int 1
  · set H : ℝ → ℝ → ℂ := fun τ s ↦
      ((c j - c k : ℝ) : ℂ) + ((projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) * δ : ℝ) *
        exp ((2 * π * s : ℝ) * I) with hH
    have hne : ∀ τ s, H τ s ≠ 0 := fun τ s e ↦ by
      have h1 := congrArg norm (eq_neg_of_add_eq_zero_left e)
      rw [norm_neg, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (projIcc 0 1 zero_le_one τ).2.1 hδ.le), abs_sub_comm] at h1
      have h2 : (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) * δ ≤ δ :=
        mul_le_of_le_one_left hδ.le (projIcc 0 1 zero_le_one τ).2.2
      linarith [hδ' k h]
    have e0 : H 0 = fun _ ↦ ((c j - c k : ℝ) : ℂ) := funext fun s ↦ by simp [H]
    have e1 : H 1 = fun s ↦ (c j : ℂ) + δ * exp ((2 * π * s : ℝ) * I) - c k :=
      funext fun s ↦ by simp [H]; ring
    have := winding_eq_of_homotopy_loop (a := (0 : ℝ)) (b := 1) (H := H)
      (by simp only [hH]; fun_prop) hne (fun τ ↦ by simp [H]) 1
    rw [e0, e1, winding_const (by simpa [sub_eq_zero] using hc.injective.ne (Ne.symm h))] at this
    exact this

/-- On the plane without small discs round the punctures and without the outside of a large
circle, a function without zeros is an exponential times the powers of the distances to the
punctures given by its turns round them. -/
theorem exists_log_degrees (hc : StrictMono c) {D : ℂ → ℂ} {δ : Fin n → ℝ} {ε R : ℝ}
    (hDc : ContinuousOn D (range fun j ↦ (c j : ℂ))ᶜ)
    (hD0 : ∀ z : ℂ, (∀ j, z ≠ (c j : ℂ)) → D z ≠ 0)
    (hδ' : ∀ j k, k ≠ j → δ j < |c k - c j|)
    (hu : ∀ j, winding (fun s : ℝ ↦ D (c j + δ j * exp ((2 * π * s : ℝ) * I))) 0 1 = u j)
    (hε0 : 0 < ε) (hεc : ∀ i j, i < j → c i + ε < c j - ε)
    (hεδ : ∀ j, ε ≤ δ j ∧ ∀ k, k ≠ j → ε ≤ |c k - c j| - δ j)
    (hR : ∀ j, |c j| + δ j + ε ≤ R) :
    ∃ h : ℂ → ℂ, ContinuousOn h (closedBall (0 : ℂ) R \ ⋃ j, ball (c j : ℂ) ε) ∧
      ∀ z ∈ closedBall (0 : ℂ) R \ ⋃ j, ball (c j : ℂ) ε,
        D z = exp (h z) * ∏ j, (z - c j) ^ u j := by
  set U := closedBall (0 : ℂ) R \ ⋃ j, ball (c j : ℂ) ε with hUdef
  have hUc : ∀ z ∈ U, ∀ j, z ≠ (c j : ℂ) := fun z hz j e ↦
    hz.2 (mem_iUnion.2 ⟨j, e ▸ mem_ball_self hε0⟩)
  have hUsub : U ⊆ (range fun j ↦ (c j : ℂ))ᶜ := fun z hz ⟨j, e⟩ ↦ hUc z hz j e.symm
  have hδ : ∀ j, 0 < δ j := fun j ↦ hε0.trans_le (hεδ j).1
  have hball : ∀ j, closedBall (c j : ℂ) ε ⊆ closedBall (0 : ℂ) R := fun j ↦
    closedBall_subset_closedBall' (by
      rw [dist_zero_right, norm_real, Real.norm_eq_abs]
      linarith [hR j, hδ j])
  obtain ⟨d, h, hh, hexp⟩ := ContinuousLog.exists_zpow_hasLogOn_holes n (closedBall 0 R) c
    (fun _ ↦ ε) (isCompact_closedBall _ _) (convex_closedBall _ _) (fun _ ↦ hε0) hball hεc
    D (hDc.mono hUsub) fun z hz ↦ hD0 z (hUc z hz)
  have hD : ∀ z ∈ U, D z = exp (h z) * ∏ j, (z - c j) ^ d j := fun z hz ↦ by
    rw [← hexp z hz, mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun j _ ↦ ?_, mul_one]
    rw [← zpow_add₀ (sub_ne_zero.2 (hUc z hz j)), neg_add_cancel, zpow_zero]
  have hd : d = u := funext fun j ↦ by
    have hmem : ∀ s : ℝ, (c j : ℂ) + δ j * exp ((2 * π * s : ℝ) * I) ∈ U := fun s ↦ by
      have hn : ‖(δ j : ℂ) * exp ((2 * π * s : ℝ) * I)‖ = δ j := by
        rw [norm_mul, norm_exp_ofReal_mul_I, norm_real, mul_one, Real.norm_eq_abs,
          abs_of_pos (hδ j)]
      refine ⟨?_, fun hmem ↦ ?_⟩
      · rw [mem_closedBall, dist_zero_right]
        refine (norm_add_le _ _).trans ?_
        rw [hn, norm_real, Real.norm_eq_abs]
        linarith [hR j]
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
        rw [mem_ball, dist_eq_norm] at hk
        by_cases hkj : k = j
        · subst hkj
          rw [add_sub_cancel_left, hn] at hk
          linarith [(hεδ k).1]
        · have h1 := norm_sub_le_norm_add ((c j : ℂ) - c k) ((δ j : ℂ) * exp ((2 * π * s : ℝ) * I))
          rw [hn, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm, ofReal_sub] at h1
          rw [add_sub_right_comm] at hk
          linarith [(hεδ j).2 k hkj]
    have hh' := hh.comp_continuous (f := fun s : ℝ ↦ (c j : ℂ) + δ j * exp ((2 * π * s : ℝ) * I))
      (by fun_prop) hmem
    have := hu j
    simp only [fun s ↦ hD _ (hmem s)] at this
    rw [winding_exp_mul_prod (h := fun s : ℝ ↦ h (c j + δ j * exp ((2 * π * s : ℝ) * I))) hh'
      (by fun_prop) fun s k ↦ hUc _ (hmem s) k] at this
    simp only [winding_circle hc (hδ j) (hδ' j)] at this
    simpa using this
  subst hd
  exact ⟨h, hh, hD⟩

/-- On a circle round all the punctures a function without zeros turns by the sum of its turns
round them. -/
theorem winding_outer_circle (hc : StrictMono c) {D : ℂ → ℂ} {δ : Fin n → ℝ} {R : ℝ}
    (hDc : ContinuousOn D (range fun j ↦ (c j : ℂ))ᶜ)
    (hD0 : ∀ z : ℂ, (∀ j, z ≠ (c j : ℂ)) → D z ≠ 0)
    (hδ : ∀ j, 0 < δ j) (hδ' : ∀ j k, k ≠ j → δ j < |c k - c j|)
    (hu : ∀ j, winding (fun s : ℝ ↦ D (c j + δ j * exp ((2 * π * s : ℝ) * I))) 0 1 = u j)
    (hR0 : 0 < R) (hR : ∀ j, |c j| + δ j < R) :
    winding (fun s : ℝ ↦ D (R * exp ((2 * π * s : ℝ) * I))) 0 1 = ∑ j, u j := by
  have small : ∀ r > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r := fun r hr ↦
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hr)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ i j, i < j → c i + ε < c j - ε) ∧
      (∀ j, ε ≤ δ j ∧ ∀ k, k ≠ j → ε ≤ |c k - c j| - δ j) ∧ ∀ j, |c j| + δ j + ε ≤ R := by
    refine eventually_and.2 ⟨eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_,
      eventually_and.2 ⟨eventually_all.2 fun j ↦ eventually_and.2
        ⟨(small _ (hδ j)).mono fun _ h ↦ h.le, eventually_all.2 fun k ↦ ?_⟩,
        eventually_all.2 fun j ↦
          (small _ (sub_pos.2 (hR j))).mono fun ε (hε : ε < R - (|c j| + δ j)) ↦ by linarith⟩⟩
    · by_cases h : i < j
      · exact (small ((c j - c i) / 2) (by linarith [hc h])).mono fun ε hε _ ↦ by linarith
      · exact .of_forall fun _ h' ↦ absurd h' h
    · by_cases h : k = j
      · exact .of_forall fun _ h' ↦ absurd h h'
      · exact (small _ (sub_pos.2 (hδ' j k h))).mono fun _ hε _ ↦ hε.le
  obtain ⟨ε, ⟨hεc, hεδ, hεR⟩, hε0 : 0 < ε⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨h, hh, hD⟩ := exists_log_degrees hc hDc hD0 hδ' hu hε0 hεc hεδ hεR
  have hn : ∀ s : ℝ, ‖(R : ℂ) * exp ((2 * π * s : ℝ) * I)‖ = R := fun s ↦ by
    rw [norm_mul, norm_exp_ofReal_mul_I, norm_real, mul_one, Real.norm_eq_abs, abs_of_pos hR0]
  have hfar : ∀ (s : ℝ) (k : Fin n), ε ≤ ‖(R : ℂ) * exp ((2 * π * s : ℝ) * I) - c k‖ := fun s k ↦ by
    have h1 := norm_sub_norm_le ((R : ℂ) * exp ((2 * π * s : ℝ) * I)) (c k : ℂ)
    rw [hn, norm_real, Real.norm_eq_abs] at h1
    linarith [hεR k, hδ k]
  have hne : ∀ (s : ℝ) (k : Fin n), (R : ℂ) * exp ((2 * π * s : ℝ) * I) ≠ c k := fun s k e ↦ by
    have h1 := hfar s k
    rw [e, sub_self, norm_zero] at h1
    linarith
  have hmem : ∀ s : ℝ, (R : ℂ) * exp ((2 * π * s : ℝ) * I) ∈
      closedBall (0 : ℂ) R \ ⋃ j, ball (c j : ℂ) ε := fun s ↦ by
    refine ⟨by rw [mem_closedBall, dist_zero_right, hn], fun hm ↦ ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    rw [mem_ball, dist_eq_norm] at hk
    linarith [hfar s k]
  have hh' := hh.comp_continuous (f := fun s : ℝ ↦ (R : ℂ) * exp ((2 * π * s : ℝ) * I))
    (by fun_prop) hmem
  rw [winding_congr (γ := fun s : ℝ ↦ D ((R : ℂ) * exp ((2 * π * s : ℝ) * I)))
      (δ := fun s : ℝ ↦ exp (h ((R : ℂ) * exp ((2 * π * s : ℝ) * I))) *
      ∏ j, ((R : ℂ) * exp ((2 * π * s : ℝ) * I) - c j) ^ u j)
      (hDc.comp_continuous (by fun_prop) fun s ⟨k, hk⟩ ↦ hne s k hk.symm)
      (fun s ↦ hD0 _ (hne s))
      ((continuous_exp.comp hh').mul (continuous_finsetProd _ fun j _ ↦ Continuous.zpow₀
        (by fun_prop) _ fun s ↦ Or.inl (sub_ne_zero.2 (hne s j))))
      (fun s ↦ mul_ne_zero (exp_ne_zero _) (Finset.prod_ne_zero_iff.2 fun j _ ↦
        zpow_ne_zero _ (sub_ne_zero.2 (hne s j))))
      fun s _ ↦ hD _ (hmem s),
    winding_exp_mul_prod (h := fun s : ℝ ↦ h ((R : ℂ) * exp ((2 * π * s : ℝ) * I))) hh'
      (by fun_prop) hne]
  have hk : ∀ k, winding (fun s : ℝ ↦ (R : ℂ) * exp ((2 * π * s : ℝ) * I) - c k) 0 1 = 1 :=
    fun k ↦ by
      set H : ℝ → ℝ → ℂ := fun τ s ↦ (R : ℂ) * exp ((2 * π * s : ℝ) * I) -
        ((projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) * c k : ℝ) with hH
      have hH0 : ∀ τ s, H τ s ≠ 0 := fun τ s e ↦ by
        have h1 := congrArg norm (sub_eq_zero.1 e)
        rw [hn, norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (projIcc (0 : ℝ) 1 zero_le_one τ).2.1] at h1
        have h2 : (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) * |c k| ≤ |c k| :=
          mul_le_of_le_one_left (abs_nonneg _) (projIcc 0 1 zero_le_one τ).2.2
        linarith [hR k, hδ k]
      have e0 : H 0 = fun s ↦ (R : ℂ) * exp ((2 * π * s : ℝ) * I) := funext fun s ↦ by simp [H]
      have e1 : H 1 = fun s ↦ (R : ℂ) * exp ((2 * π * s : ℝ) * I) - c k :=
        funext fun s ↦ by simp [H]
      have := winding_eq_of_homotopy_loop (a := (0 : ℝ)) (b := 1) (H := H)
        (by simp only [hH]; fun_prop) hH0 (fun τ ↦ by simp [H]) 1
      rw [e0, e1, winding_const_mul (ofReal_ne_zero.2 hR0.ne') (by fun_prop)
        fun _ ↦ exp_ne_zero _] at this
      rw [this]
      simpa using winding_exp_int 1
  simp only [hk, mul_one]
  simp

/-- **The planar formula with punctures.** Let the end `f` of the isotopy be the identity near
every puncture, let `L` be a coframing of the complement of the punctures which preserves the
orientation, and let `u j` be the turns of `L` at a horizontal vector around the puncture `c j`.
Read on a curve of tangent vectors between two points near which `f` is the identity, the
pull-back of `L` by `f` turns by the difference of the terms of the ends more than `L`. -/
theorem winding_coframe_sub_punctured {L : ℂ → ℂ →L[ℝ] ℂ} {γ v : ℝ → ℂ} {a b : ℝ}
    {δ : Fin n → ℝ} (hc : StrictMono c) (hG : ∀ j, G.toFun 1 =ᶠ[𝓝 (c j : ℂ)] id)
    (hLc : ContinuousOn L (range fun j ↦ (c j : ℂ))ᶜ)
    (hL : ∀ z : ℂ, (∀ j, z ≠ (c j : ℂ)) → 0 < (starRingEnd ℂ (L z 1) * L z I).im)
    (hδ : ∀ j, 0 < δ j) (hδ' : ∀ j k, k ≠ j → δ j < |c k - c j|)
    (hu : ∀ j, winding (fun s : ℝ ↦ L (c j + δ j * exp ((2 * π * s : ℝ) * I)) 1) 0 1 = u j)
    (hγ : Continuous γ) (hγc : ∀ s j, γ s ≠ c j) (hv : Continuous v) (hv0 : ∀ s, v s ≠ 0)
    (ha : G.toFun 1 =ᶠ[𝓝 (γ a)] id) (hb : G.toFun 1 =ᶠ[𝓝 (γ b)] id) :
    winding (fun s ↦ L (G.toFun 1 (γ s)) (fderiv ℝ (G.toFun 1) (γ s) (v s))) a b -
        winding (fun s ↦ L (γ s) (v s)) a b =
      G.endTerm c u (γ b) - G.endTerm c u (γ a) := by
  set f := G.toFun 1 with hf
  set γ' : ℝ → ℂ := fun s ↦ γ (projIcc (min a b) (max a b) min_le_max s) with hγ'
  have hγ'e : EqOn γ' γ (uIcc a b) := fun s hs ↦ by
    simp only [hγ', projIcc_of_mem _ hs]
  set K := γ '' uIcc a b
  have hK : IsCompact K := isCompact_uIcc.image hγ
  have hγ'K : ∀ s, γ' s ∈ K := fun s ↦
    mem_image_of_mem γ (projIcc (min a b) (max a b) min_le_max s).2
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ j, EqOn f id (ball (c j : ℂ) ε)) ∧
      (∀ j, Disjoint K (ball (c j : ℂ) ε)) ∧ (∀ i j, i < j → c i + ε < c j - ε) ∧
      ∀ j, ε ≤ δ j ∧ ∀ k, k ≠ j → ε ≤ |c k - c j| - δ j := by
    have small : ∀ r > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r := fun r hr ↦
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hr)
    refine eventually_and.2 ⟨eventually_all.2 fun j ↦ ?_, eventually_and.2
      ⟨eventually_all.2 fun j ↦ ?_, eventually_and.2
      ⟨eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_, eventually_all.2 fun j ↦
        eventually_and.2 ⟨(small _ (hδ j)).mono fun _ h ↦ h.le,
          eventually_all.2 fun k ↦ ?_⟩⟩⟩⟩
    · obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (hG j)
      exact (small r hr).mono fun ε hε z hz ↦ h z (ball_subset_ball hε.le hz)
    · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl (c j : ℂ)
        fun ⟨s, _, e⟩ ↦ hγc s j e
      exact (small r hr).mono fun ε hε ↦
        disjoint_left.2 fun z hz hz' ↦ h (ball_subset_ball hε.le hz') hz
    · by_cases h : i < j
      · exact (small ((c j - c i) / 2) (by linarith [hc h])).mono fun ε hε _ ↦ by linarith
      · exact .of_forall fun _ h' ↦ absurd h' h
    · by_cases h : k = j
      · exact .of_forall fun _ h' ↦ absurd h h'
      · exact (small _ (sub_pos.2 (hδ' j k h))).mono fun _ hε _ ↦ hε.le
  obtain ⟨ε, ⟨hεf, hεK, hεc, hεδ⟩, hε0 : 0 < ε⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨R₁, hR₁⟩ := hK.isBounded.subset_closedBall 0
  set R := max (max R₁ G.radius) (∑ j, (|c j| + δ j + ε))
  have hR : ∀ j, |c j| + δ j + ε ≤ R := fun j ↦ le_max_of_le_right
    (Finset.single_le_sum (f := fun k ↦ |c k| + δ k + ε)
      (fun k _ ↦ by linarith [abs_nonneg (c k), hδ k]) (Finset.mem_univ j))
  set U := closedBall (0 : ℂ) R \ ⋃ j, ball (c j : ℂ) ε with hUdef
  have hUc : ∀ z ∈ U, ∀ j, z ≠ (c j : ℂ) := fun z hz j e ↦
    hz.2 (mem_iUnion.2 ⟨j, e ▸ mem_ball_self hε0⟩)
  have hUsub : U ⊆ (range fun j ↦ (c j : ℂ))ᶜ := fun z hz ⟨j, e⟩ ↦ hUc z hz j e.symm
  have hUf : MapsTo f U U := fun z hz ↦ by
    refine ⟨?_, fun h ↦ ?_⟩
    · rcases le_or_gt ‖z‖ G.radius with h | h
      · rw [mem_closedBall, dist_zero_right, hf]
        exact (G.norm_toFun_le h 1).trans ((le_max_right _ _).trans (le_max_left _ _))
      · rw [hf, G.eq_of_radius_lt 1 z h]
        exact hz.1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      have e : f z = z := G.injective 1 (hεf j hj)
      exact hz.2 (mem_iUnion.2 ⟨j, e ▸ hj⟩)
  obtain ⟨h, hh, hD⟩ := exists_log_degrees hc (D := fun z ↦ L z 1)
    ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn hLc)
    (fun z hz e ↦ by
      have := hL z hz
      simp [show L z 1 = 0 from e] at this)
    hδ' hu hε0 hεc hεδ hR
  have hmemU : ∀ s, γ' s ∈ U := fun s ↦ ⟨closedBall_subset_closedBall
    ((le_max_left _ _).trans (le_max_left _ _)) (hR₁ (hγ'K s)), fun hm ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (hεK j) (hγ'K s) hj⟩
  have hγ'c : Continuous γ' := hγ.comp (continuous_subtype_val.comp continuous_projIcc)
  have ea : γ' a = γ a := hγ'e left_mem_uIcc
  have eb : γ' b = γ b := hγ'e right_mem_uIcc
  have key := G.winding_coframe_sub (fun j ↦ (hG j).eq_of_nhds)
    (fun j hj ↦ hUc _ hj j rfl) hUf (hLc.mono hUsub) (fun z hz ↦ hL z (hUc z hz)) hh hD hγ'c
    hmemU hv hv0 (by rwa [ea]) (by rwa [eb])
  have hfc : Continuous f := (G.contDiff_toFun 1).continuous
  have hA : ∀ g : ℝ → ℂ, Continuous g → Continuous fun s ↦ fderiv ℝ f (g s) (v s) := fun g hg ↦
    (((G.contDiff_toFun 1).continuous_fderiv (by simp)).comp hg).clm_apply hv
  have hpunc : ∀ z, (∀ j, z ≠ (c j : ℂ)) → z ∈ (range fun j ↦ (c j : ℂ))ᶜ :=
    fun z hz ⟨j, e⟩ ↦ hz j e.symm
  have hfc' : ∀ z, (∀ j, z ≠ (c j : ℂ)) → ∀ j, f z ≠ c j := fun z hz j e ↦
    hz j (G.injective 1 (e.trans (hG j).eq_of_nhds.symm))
  have hne : ∀ z, (∀ j, z ≠ (c j : ℂ)) → ∀ w, w ≠ 0 → L z w ≠ 0 := fun z hz w hw e ↦ by
    have h0 : w.re • L z 1 + w.im • L z I = 0 := by
      rw [← map_smul, ← map_smul, ← map_add]
      simpa [Complex.real_smul] using e
    have him := hL z hz
    simp only [mul_im, conj_re, conj_im, Complex.ext_iff, add_re, add_im, smul_re, smul_im,
      smul_eq_mul, zero_re, zero_im] at him h0
    refine hw (Complex.ext ?_ ?_) <;> refine mul_right_cancel₀ him.ne' ?_
    · simp only [zero_re, zero_mul]
      linear_combination (L z I).im * h0.1 - (L z I).re * h0.2
    · simp only [zero_im, zero_mul]
      linear_combination (L z 1).re * h0.2 - (L z 1).im * h0.1
  rw [winding_congr (γ := fun s ↦ L (f (γ s)) (fderiv ℝ f (γ s) (v s)))
      (δ := fun s ↦ L (f (γ' s)) (fderiv ℝ f (γ' s) (v s)))
      (((hLc.comp_continuous (hfc.comp hγ) fun s ↦ hpunc _ (hfc' _ (hγc s)))).clm_apply (hA γ hγ))
      (fun s ↦ hne _ (hfc' _ (hγc s)) _ (G.fderiv_apply_ne_zero 1 _ (hv0 s)))
      (((hLc.comp_continuous (hfc.comp hγ'c) fun s ↦ hUsub (hUf (hmemU s)))).clm_apply
        (hA γ' hγ'c))
      (fun s ↦ hne _ (fun j ↦ hUc _ (hUf (hmemU s)) j) _ (G.fderiv_apply_ne_zero 1 _ (hv0 s)))
      (fun s hs ↦ by simp [hγ'e hs]),
    winding_congr (γ := fun s ↦ L (γ s) (v s)) (δ := fun s ↦ L (γ' s) (v s))
      ((hLc.comp_continuous hγ fun s ↦ hpunc _ (hγc s)).clm_apply hv)
      (fun s ↦ hne _ (hγc s) _ (hv0 s))
      ((hLc.comp_continuous hγ'c fun s ↦ hUsub (hmemU s)).clm_apply hv)
      (fun s ↦ hne _ (fun j ↦ hUc _ (hmemU s) j) _ (hv0 s))
      (fun s hs ↦ by simp [hγ'e hs]),
    key, ea, eb, endTerm, endTerm]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

end PlaneIsotopy

end CobordismLow
