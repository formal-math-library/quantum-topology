/-
Consecutive crossings of a loop without cancellation.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.CrossingWord
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.EdgeArcs
import Canon.Knot.StateSurfaceGuts.Proofs.Interface

/-!
# Consecutive crossings of a normal annulus

A loop of a normal annulus is off the middle discs just beside each of its crossings.  Its word
has no cancellation, so it does not reach a disc on the side by which it left the one before.

## Main results

* `SkeinStructure.Guts.DiscSystem.notMem_of_near`.
* `SkeinStructure.Guts.DiscSystem.side_ne_of_word`.
-/

open Set Topology Metric Filter
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

omit [T2Space X] in
/-- Points of a loop just beside a crossing are off the middle discs. -/
theorem notMem_of_near {c : C(Circle × I, X)} {T : Set Circle}
    (hmid : ∀ p, c p ∈ D.middle ↔ p.1 ∈ T) {w : Circle} {i : Fin m} {x : closedBall (0 : ℂ) 1}
    {sgn : ℝ} (hsgn : sgn ≠ 0) {ε : ℝ}
    (hstr : ∀ t : ℝ, |t| ≤ ε → c (w * Circle.exp t, 0) = D.slab i (x, sgn * t)) {t : ℝ}
    (ht0 : t ≠ 0) (ht : |t| ≤ ε) : w * Circle.exp t ∉ T := by
  intro hT'
  have hmem := (hmid (w * Circle.exp t, 0)).2 hT'
  rw [hstr t ht] at hmem
  refine notMem_middle_of_mem_half (l := (i, decide (0 < sgn * t))) ⟨_, ?_, rfl⟩ hmem
  by_cases hp : 0 < sgn * t
  · simp [hp]
  · simp only [mem_ofPred_eq, decide_eq_false hp, Bool.false_eq_true, if_false]
    exact lt_of_le_of_ne (not_lt.1 hp) (mul_ne_zero hsgn ht0)

/-- **Consecutive crossings of a loop without cancellation are through two different sides**: the
side by which the first disc is left is not the one by which the next is reached. -/
theorem side_ne_of_word {c : C(Circle × I, X)} {T : Set Circle} (hT : T.Finite)
    (hmid : ∀ p, c p ∈ D.middle ↔ p.1 ∈ T)
    (hword : ∀ z ∉ T, ∀ (a : X) (δ : Path a a),
      (∀ t : I, δ t = c (z * Circle.exp (2 * π * (t : ℝ)), 0)) →
      (D.word δ).toWord.length = T.ncard)
    {di : ∀ w ∈ T, Fin m} {x : ∀ w ∈ T, closedBall (0 : ℂ) 1} {sg ε : ∀ w ∈ T, ℝ}
    (hsg : ∀ w hw, sg w hw = 1 ∨ sg w hw = -1) (hε : ∀ w hw, 0 < ε w hw)
    (hstr : ∀ w hw (t : ℝ), |t| ≤ ε w hw →
      c (w * Circle.exp t, 0) = D.slab (di w hw) (x w hw, sg w hw * t))
    {w : Circle} (hw : w ∈ T) {θ : ℝ} (hw' : w * Circle.exp θ ∈ T) (hθ : 0 < θ)
    (hθ2 : θ ≤ 2 * π) (hnone : ∀ u ∈ Ioo 0 θ, w * Circle.exp u ∉ T) :
    (di w hw, decide (sg w hw = 1)) ≠ (di _ hw', !decide (sg _ hw' = 1)) := by
  classical
  intro he
  have hsg0 : ∀ w (hw : w ∈ T), sg w hw ≠ 0 := fun w hw => by
    rcases hsg w hw with e | e <;> simp [e]
  have hat : ∀ w (hw : w ∈ T), D.slab (di w hw) (x w hw, 0) = c (w, 0) := fun w hw => by
    have := hstr w hw 0 (by simpa using (hε w hw).le)
    simpa using this.symm
  obtain ⟨δ, hδ, hδ1, hδπ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε w hw ∧ (θ < 2 * π → δ < 2 * π - θ) := by
    by_cases h : θ < 2 * π
    · refine ⟨min (ε w hw) ((2 * π - θ) / 2), lt_min (hε w hw) (by linarith), min_le_left _ _,
        fun _ => ?_⟩
      linarith [min_le_right (ε w hw) ((2 * π - θ) / 2)]
    · exact ⟨ε w hw, hε w hw, le_rfl, fun h' => absurd h' h⟩
  simp only [Prod.mk.injEq] at he
  rcases eq_or_lt_of_le hθ2 with rfl | hlt
  · have hww : w * Circle.exp (2 * π) = w := by rw [Circle.exp_two_pi, mul_one]
    have hb : decide (sg _ hw' = 1) = decide (sg w hw = 1) := by congr!
    rw [hb] at he
    cases h : decide (sg w hw = 1) <;> simp [h] at he
  -- the word read from just before the crossing
  set z₀ := w * Circle.exp (-δ) with hz₀
  have hzT : z₀ ∉ T := notMem_of_near hmid (hsg0 w hw) (hstr w hw) (neg_ne_zero.2 hδ.ne')
      (by rwa [abs_neg, abs_of_pos hδ])
  let par : I → Circle := fun u => z₀ * Circle.exp (2 * π * (u : ℝ))
  have hinj : ∀ u u' : I, (u : ℝ) < 1 → (u' : ℝ) < 1 → par u = par u' → u = u' := by
    intro u u' hu hu' h
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (mul_left_cancel h)
    have hl' : (u : ℝ) = u' + l :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have : l = 0 := by
      have a : (l : ℝ) < 1 := by linarith [u'.2.1]
      have b : (-1 : ℝ) < l := by linarith [u.2.1]
      norm_cast at a b
      omega
    exact Subtype.ext (by simpa [this] using hl')
  have hpar1 : par 1 = z₀ := by simp [par]
  have hpar0 : par 0 = z₀ := by simp [par]
  have hlt1 : ∀ u, par u ∈ T → (u : ℝ) < 1 := fun u hu =>
    lt_of_le_of_ne u.2.2 fun e => hzT (by rwa [show u = 1 from Subtype.ext e, hpar1] at hu)
  have hfin : {u | par u ∈ T}.Finite :=
    hT.of_injOn (f := par) (fun u hu => hu) fun u hu u' hu' => hinj u u' (hlt1 u hu) (hlt1 u' hu')
  let letter : I → Fin m × Bool := fun u =>
    if h : par u ∈ T then (di _ h, decide (sg _ h = 1)) else (di w hw, true)
  let γ : Path (c (z₀, 0)) (c (z₀, 0)) :=
    ⟨⟨fun u => c (par u, 0), by fun_prop⟩, by simp [hpar0], by simp [hpar1]⟩
  have hstep : ∀ u : I, ∀ (hu : par u ∈ T), ∀ᶠ t in 𝓝 u,
      γ t = D.slab (di _ hu) (x _ hu, sg _ hu * (2 * π * ((t : ℝ) - u))) := by
    intro u hu
    have hcont : Tendsto (fun t : I => |2 * π * ((t : ℝ) - u)|) (𝓝 u) (𝓝 0) := by
      have : Continuous fun t : I => |2 * π * ((t : ℝ) - u)| := by fun_prop
      simpa using this.tendsto u
    filter_upwards [hcont.eventually_le_const (hε _ hu)] with t ht
    refine Eq.trans ?_ (hstr _ hu _ ht)
    show c (par t, 0) = c (par u * Circle.exp _, 0)
    simp only [par, mul_assoc, ← Circle.exp_add]
    ring_nf
  have hX : D.Crossing γ hfin.toFinset letter := by
    refine ⟨by simpa [hpar0] using hzT, by simpa [hpar1] using hzT, fun u hu => ?_,
      fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
    · exact fun h => (show par u ∉ T by simpa using hu) ((hmid (par u, 0)).1 h)
    · have hu' : par u ∈ T := by simpa using hu
      exact ⟨x _ hu', by simpa [letter, γ, hu'] using hat _ hu'⟩
    · have hu' : par u ∈ T := by simpa using hu
      filter_upwards [hstep u hu'] with t ht hlt
      have : 0 < 2 * π * ((t : ℝ) - u) :=
        mul_pos Real.two_pi_pos (sub_pos.2 (Subtype.coe_lt_coe.2 hlt))
      refine ⟨(x _ hu', sg _ hu' * (2 * π * ((t : ℝ) - u))), ?_, by simp [letter, hu', ht]⟩
      rcases hsg _ hu' with e | e <;> simp [letter, hu', e, this]
      norm_num
    · have hu' : par u ∈ T := by simpa using hu
      filter_upwards [hstep u hu'] with t ht hlt
      have : 2 * π * ((t : ℝ) - u) < 0 :=
        mul_neg_of_pos_of_neg Real.two_pi_pos (sub_neg.2 (Subtype.coe_lt_coe.2 hlt))
      refine ⟨(x _ hu', sg _ hu' * (2 * π * ((t : ℝ) - u))), ?_, by simp [letter, hu', ht]⟩
      rcases hsg _ hu' with e | e <;> simp [letter, hu', e] <;> norm_num <;> linarith
  have hcard : hfin.toFinset.card = T.ncard := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    refine Set.ncard_congr (fun u _ => par u) (fun u hu => hu)
      (fun u u' hu hu' h => hinj u u' (hlt1 u hu) (hlt1 u' hu') h) fun v hv => ?_
    obtain ⟨t, ht⟩ := Circle.exp_surjective (z₀⁻¹ * v)
    set r := toIcoMod Real.two_pi_pos 0 t
    have hr := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    rw [zero_add] at hr
    have hpr : par ⟨r / (2 * π), div_nonneg hr.1 Real.two_pi_pos.le,
        (div_le_one Real.two_pi_pos).2 hr.2.le⟩ = v := by
      simp only [par]
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_eq_exp.2
        ⟨-toIcoDiv Real.two_pi_pos 0 t, (?_ : r = _)⟩, ht, mul_inv_cancel_left]
      simp only [r, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      push_cast
      ring
    exact ⟨_, show par _ ∈ T from hpr.symm ▸ hv, hpr⟩
  have hlen := hword z₀ hzT _ γ fun t => rfl
  rw [← hcard] at hlen
  have hδπ' := hδπ hlt
  let u₁ : I := ⟨δ / (2 * π), by positivity, by
    rw [div_le_one Real.two_pi_pos]; linarith⟩
  let u₂ : I := ⟨(δ + θ) / (2 * π), by positivity, by
    rw [div_le_one Real.two_pi_pos]; linarith⟩
  have hp₁ : par u₁ = w := by
    simp only [par, u₁, hz₀]
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_assoc, ← Circle.exp_add]
    simp
  have hp₂ : par u₂ = w * Circle.exp θ := by
    simp only [par, u₂, hz₀]
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_assoc, ← Circle.exp_add]
    congr 2
    ring
  have hne' := letter_ne_of_length_eq hX hlen (s := u₁) (t := u₂) (by simp [hp₁, hw])
    (by simp [hp₂, hw'])
    (Subtype.coe_lt_coe.1 (div_lt_div_of_pos_right (by linarith) Real.two_pi_pos))
    fun u hu h12 => by
      refine hnone (2 * π * (u : ℝ) - δ) ⟨?_, ?_⟩ ?_
      · have := (div_lt_iff₀ Real.two_pi_pos).1 (Subtype.coe_lt_coe.2 h12.1)
        linarith
      · have := (lt_div_iff₀ Real.two_pi_pos).1 (Subtype.coe_lt_coe.2 h12.2)
        linarith
      · rw [show w * Circle.exp (2 * π * (u : ℝ) - δ) = par u by
          simp only [par, hz₀, mul_assoc, ← Circle.exp_add]
          congr 2
          ring]
        simpa using hu
  refine hne' ?_
  simp only [letter, hp₁, hp₂, dif_pos hw, dif_pos hw', he.1]
  rw [he.2, Bool.not_not]

end SkeinStructure.Guts.DiscSystem

end
