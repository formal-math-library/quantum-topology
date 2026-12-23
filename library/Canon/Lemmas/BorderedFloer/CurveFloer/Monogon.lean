/-
Monogons of closed curves in the punctured torus.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.Developed
import Canon.Lemmas.BorderedFloer.CurvePosition.Finiteness
import Canon.Lemmas.BorderedFloer.CurvePosition.PeriodicTight
import Canon.Lemmas.BorderedFloer.CurvePosition.Turning

/-!
# Monogons

An arc of a closed curve in the punctured torus that ends where it begins is a monogon if it is the
boundary of a disc, possibly singular.  Such arcs are the ones whose lifts to the universal
covering end where they begin.  So the curves without monogons are those with embedded lifts, among
them the pulled tight ones.

## Main definitions

* `BorderedFloer.CurveFloer.IsMonogon`: monogons.

## Main results

* `BorderedFloer.CurveFloer.isMonogon_iff`: monogons in terms of a lift.
* `BorderedFloer.CurveFloer.injective_lift_iff`: curves without monogons have embedded lifts.
* `BorderedFloer.CurveFloer.not_isMonogon_of_isPulledTight`: pulled tight curves have none.
-/

open Set Filter Topology Complex
open scoped Real

noncomputable section

namespace BorderedFloer.CurveFloer

open PuncturedTorus CurvePosition

/-- A **monogon** of the closed curve `γ` in the punctured torus: the arc from the parameter `s` to
the parameter `s'` closes up and bounds a disc that misses the puncture.  The disc may be singular,
a continuous map of the closed unit disc, whose boundary circle runs once along the arc. -/
def IsMonogon (γ : ℝ → ℝ × ℝ) (s s' : ℝ) : Prop :=
  s < s' ∧ ∃ f : ℂ → ℝ × ℝ, ContinuousOn f (Metric.closedBall 0 1) ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ p, f z ≠ latticePoint p) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, f (exp (2 * π * u * I)) = γ (s + u * (s' - s))

/-- Two paths in the disc over translates of one path differ by one element of the free group. -/
theorem exists_eq_act_of_proj_eq {A B : ℝ → ℝ × ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) (hAd : ∀ u ∈ Icc (0 : ℝ) 1, A u ∈ disc)
    (hBd : ∀ u ∈ Icc (0 : ℝ) 1, B u ∈ disc) {c : ℤ × ℤ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, proj (A u) = proj (B u) + latticePoint c) :
    ∃ g, ∀ u ∈ Icc (0 : ℝ) 1, A u = act g (B u) := by
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ g, A u = act g (B u) := fun u hu =>
    let ⟨g, hg, _⟩ := (proj_eq_proj_add_iff (hAd u hu) (hBd u hu) c).1 (h u hu)
    ⟨g, hg⟩
  have hfin := finite_translates_of_isCompact (isCompact_Icc.image_of_continuousOn hA)
    (image_subset_iff.2 hAd) (isCompact_Icc.image_of_continuousOn hB) (image_subset_iff.2 hBd)
  have hS : ∀ g, IsClosed {u ∈ Icc (0 : ℝ) 1 | A u = act g (B u)} := fun g =>
    isClosed_Icc.isClosed_eq hA fun u hu =>
      (exists_hasFDerivAt_act g (hBd u hu)).1.continuousAt.comp_continuousWithinAt (hB u hu)
  obtain ⟨g, hg⟩ := hex 0 (by simp)
  refine ⟨g, fun u hu => ?_⟩
  by_contra hne
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    _ _ (hS g) ((hfin.subset sdiff_subset).isClosed_biUnion
      (s := {k | ∃ z ∈ A '' Icc 0 1, ∃ w ∈ B '' Icc 0 1, z = act k w} \ {g}) fun k _ => hS k)
    (fun x hx => by
      obtain ⟨k, hk⟩ := hex x hx
      by_cases e : k = g
      · exact Or.inl ⟨hx, e ▸ hk⟩
      · exact Or.inr (mem_biUnion ⟨⟨_, mem_image_of_mem A hx, _, mem_image_of_mem B hx, hk⟩, e⟩
          ⟨hx, hk⟩))
    ⟨0, by simp, by simp, hg⟩ (by
      obtain ⟨k, hk⟩ := hex u hu
      exact ⟨u, hu, mem_biUnion ⟨⟨_, mem_image_of_mem A hu, _, mem_image_of_mem B hu, hk⟩,
        fun e => hne (by rw [← mem_singleton_iff.1 e]; exact hk)⟩ ⟨hu, hk⟩⟩)
  obtain ⟨k, ⟨-, hk⟩, hxk⟩ := mem_iUnion₂.1 hx'
  have e : act (g⁻¹ * k) (B x) = B x := by
    rw [act_mul _ _ (hBd x hx.1), ← hxk.2, hx.2, ← act_mul _ _ (hBd x hx.1), inv_mul_cancel, act_one]
  exact hk (inv_mul_eq_one.1 (eq_one_of_act_eq (hBd x hx.1) e)).symm

variable {γ L : ℝ → ℝ × ℝ} {q : ℤ × ℤ}

/-- The points of the unit circle lie in the closed unit disc. -/
theorem exp_mem_closedBall (u : ℝ) : exp (2 * π * u * I) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, show (2 * π * u * I : ℂ) = ((2 * π * u : ℝ) : ℂ) * I by push_cast; ring]
  exact (norm_exp_ofReal_mul_I _).le

/-- A monogon lifts to a closed arc. -/
theorem IsMonogon.lift_eq (hL : Continuous L) (hd : ∀ t, L t ∈ disc)
    (hp : ∀ t, proj (L t) = γ t + latticePoint q) {s s' : ℝ} (h : IsMonogon γ s s') :
    L s = L s' := by
  obtain ⟨-, f, hf, hoff, hside⟩ := h
  set r : ℂ → ℂ := fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z
  have hm : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => lt_max_of_lt_left one_pos
  have hr : Continuous r :=
    ((continuous_const.max continuous_norm).inv₀ fun z => (hm z).ne').smul continuous_id
  have hrb : ∀ z, r z ∈ Metric.closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hm z).le,
      inv_mul_le_one₀ (hm z)]
    exact le_max_right _ _
  have hr1 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, r z = z := fun z hz => by
    simp [r, max_eq_left (mem_closedBall_zero_iff.1 hz)]
  have hG : Continuous fun z => f (r z) := hf.comp_continuous hr hrb
  obtain ⟨v, hv⟩ := exists_isSheet hG fun z => hoff _ (hrb z)
  obtain ⟨c, hc⟩ := exists_proj_dev_comp hv hG fun z => hoff _ (hrb z)
  have hF := continuous_dev_comp hv hG fun z => hoff _ (hrb z)
  have he : Continuous fun u : ℝ => exp (2 * π * u * I) := by fun_prop
  obtain ⟨g, hg⟩ := exists_eq_act_of_proj_eq (A := fun u => L (s + u * (s' - s)))
    (B := fun u : ℝ => dev (v (exp (2 * π * u * I))) (f (r (exp (2 * π * u * I))))) (c := q - c)
    (by fun_prop) (hF.comp he).continuousOn (fun u _ => hd _)
    (fun u _ => dev_mem_disc _ (hoff _ (hrb _))) fun u hu => by
      rw [hp, hc, hr1 _ (exp_mem_closedBall u), hside u hu, add_assoc, ← latticePoint_add,
        add_sub_cancel]
  have h0 := hg 0 (by simp)
  have h1 := hg 1 (by simp)
  have e1 : exp (2 * π * (1 : ℝ) * I) = exp (2 * π * (0 : ℝ) * I) := by simp
  simp only [e1] at h1
  simpa using h0.trans h1.symm

/-- A closed arc of a lift is a monogon. -/
theorem isMonogon_of_lift_eq (hL : Continuous L) (hd : ∀ t, L t ∈ disc)
    (hp : ∀ t, proj (L t) = γ t + latticePoint q) {s s' : ℝ} (hs : s < s') (h : L s = L s') :
    IsMonogon γ s s' := by
  set m : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Metric.closedBall (0 : ℂ) 1 := fun x =>
    ⟨(x.1 : ℝ) • exp (2 * π * (x.2 : ℝ) * I), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg x.1.2.1]
      exact mul_le_one₀ x.1.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 (exp_mem_closedBall _))⟩
  set H : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ × ℝ := fun x =>
    L s + (x.1 : ℝ) • (L (s + x.2 * (s' - s)) - L s)
  have hHd : ∀ x, H x ∈ disc := fun x => by
    have := convex_disc (hd s) (hd (s + x.2 * (s' - s))) (sub_nonneg.2 x.1.2.2) x.1.2.1 (by ring)
    convert this using 1
    simp only [H]
    module
  have hm : IsQuotientMap m := by
    refine .of_surjective_continuous (fun z => ?_) (by fun_prop)
    refine ⟨(⟨‖(z : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 z.2⟩,
      ⟨Int.fract (arg z / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩),
      Subtype.ext ?_⟩
    refine Eq.trans ?_ (norm_mul_exp_arg_mul_I z.1)
    simp only [m, real_smul]
    congr 1
    refine exp_eq_exp_iff_exists_int.2 ⟨-⌊arg z / (2 * π)⌋, ?_⟩
    have : Int.fract (arg z / (2 * π)) = arg z / (2 * π) - ⌊arg z / (2 * π)⌋ := rfl
    rw [this]
    push_cast
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    ring
  have hend : ∀ x y : Icc (0 : ℝ) 1, exp (2 * π * (x : ℝ) * I) = exp (2 * π * (y : ℝ) * I) →
      L (s + x * (s' - s)) = L (s + y * (s' - s)) := fun x y e => by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e
    have hxy : (x : ℝ) = y + n := by
      have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have : ((x : ℝ) : ℂ) = ((y + n : ℝ) : ℂ) := mul_left_cancel₀ h2 (by push_cast; linear_combination hn)
      exact_mod_cast this
    have h1 : -1 ≤ n := by
      have : (-1 : ℝ) ≤ n := by linarith [x.2.1, y.2.2]
      exact_mod_cast this
    have h2 : n ≤ 1 := by
      have : (n : ℝ) ≤ 1 := by linarith [x.2.2, y.2.1]
      exact_mod_cast this
    have hn' : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl | rfl
    · push_cast at hxy
      rw [show (x : ℝ) = 0 by linarith [x.2.1, y.2.2], show (y : ℝ) = 1 by linarith [x.2.1, y.2.2]]
      simpa using h
    · rw [hxy]
      simp
    · push_cast at hxy
      rw [show (x : ℝ) = 1 by linarith [x.2.2, y.2.1], show (y : ℝ) = 0 by linarith [x.2.2, y.2.1]]
      simpa using h.symm
  have hfib : ∀ x y, m x = m y → H x = H y := fun x y e => by
    have e' : (x.1 : ℝ) • exp (2 * π * (x.2 : ℝ) * I) = (y.1 : ℝ) • exp (2 * π * (y.2 : ℝ) * I) :=
      congrArg Subtype.val e
    have hn : ∀ u : ℝ, ‖exp (2 * π * u * I)‖ = 1 := fun u => by
      rw [show (2 * π * u * I : ℂ) = ((2 * π * u : ℝ) : ℂ) * I by push_cast; ring]
      exact norm_exp_ofReal_mul_I _
    have e1 : (x.1 : ℝ) = y.1 := by
      have := congrArg norm e'
      rwa [norm_smul, norm_smul, hn, hn, mul_one, mul_one, Real.norm_of_nonneg x.1.2.1,
        Real.norm_of_nonneg y.1.2.1] at this
    simp only [H, e1]
    rcases eq_or_ne (y.1 : ℝ) 0 with h0 | h0
    · simp [h0]
    · rw [hend x.2 y.2 (smul_right_injective ℂ h0 (e1 ▸ e'))]
  have hHc : Continuous fun x => proj (H x) - latticePoint q := by
    have : Continuous fun x => proj (H x) := continuous_iff_continuousAt.2 fun x =>
      (exists_hasFDerivAt_proj (hHd x)).1.continuousAt.comp (by fun_prop)
    exact this.sub continuous_const
  choose x hx using hm.surjective
  set f : Metric.closedBall (0 : ℂ) 1 → ℝ × ℝ := fun z => proj (H (x z)) - latticePoint q
  have hfm : ∀ y, f (m y) = proj (H y) - latticePoint q := fun y => by
    simp only [f, hfib _ _ (hx (m y))]
  have hf : Continuous f := hm.continuous_iff.2 (by simpa [Function.comp_def, hfm] using hHc)
  classical
  refine ⟨hs, fun z => if h : z ∈ Metric.closedBall (0 : ℂ) 1 then f ⟨z, h⟩ else 0,
    continuousOn_iff_continuous_domRestrict.2 (hf.congr fun z => ?_), fun z hz p => ?_, fun u hu => ?_⟩
  · rw [domRestrict_apply, dif_pos z.2]
  · beta_reduce
    rw [dif_pos hz]
    exact fun e => off_proj (hHd (x ⟨z, hz⟩)) (p + q) (by
      rw [latticePoint_add, ← e]
      exact (sub_add_cancel _ _).symm)
  · have e := hfm (⟨1, by simp⟩, ⟨u, hu⟩)
    beta_reduce
    rw [dif_pos (exp_mem_closedBall u)]
    refine (congrArg f (Subtype.ext (by simp [m]))).trans (e.trans ?_)
    simp [H, hp]

/-- The monogons of a curve are the arcs whose lifts are closed. -/
theorem isMonogon_iff (hL : Continuous L) (hd : ∀ t, L t ∈ disc)
    (hp : ∀ t, proj (L t) = γ t + latticePoint q) {s s' : ℝ} :
    IsMonogon γ s s' ↔ s < s' ∧ L s = L s' :=
  ⟨fun h => ⟨h.1, h.lift_eq hL hd hp⟩, fun h => isMonogon_of_lift_eq hL hd hp h.1 h.2⟩

/-- The curves without monogons are those with embedded lifts. -/
theorem injective_lift_iff (hL : Continuous L) (hd : ∀ t, L t ∈ disc)
    (hp : ∀ t, proj (L t) = γ t + latticePoint q) :
    Function.Injective L ↔ ∀ s s', ¬ IsMonogon γ s s' := by
  refine ⟨fun h s s' hm => hm.1.ne (h (hm.lift_eq hL hd hp)), fun h s s' e => ?_⟩
  rcases lt_trichotomy s s' with hs | hs | hs
  · exact (h _ _ (isMonogon_of_lift_eq hL hd hp hs e)).elim
  · exact hs
  · exact (h _ _ (isMonogon_of_lift_eq hL hd hp hs e.symm)).elim

/-- Pulled tight curves have no monogon. -/
theorem not_isMonogon_of_isPulledTight {c : DecoratedCurve} (ht : c.IsPulledTight) (s s' : ℝ) :
    ¬ IsMonogon c.curve s s' := by
  obtain ⟨W, hW⟩ := ConjClasses.exists_rep (holonomy c.curve)
  obtain ⟨L, q, hL, hp⟩ := exists_lift c.isImmersed.1 hW.symm
  exact (injective_lift_iff hL.1 hL.2.1 hp).1 (injective_lift_of_minimal ht hL hp) s s'

end BorderedFloer.CurveFloer
