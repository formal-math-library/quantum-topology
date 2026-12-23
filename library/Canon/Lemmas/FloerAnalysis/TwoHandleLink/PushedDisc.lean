/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AdditionalLemmas.Lego.BandMoves
import Canon.Lemmas.FloerLinks.Greene.Recognition.TwoHandle
import Canon.Lemmas.Knot.TubeOpenEmbedding

/-!
# Discs pushed off tubes

Tubes of knots on the common surface of two pieces read the second piece as the upper half plane.
There a half disc is pushed to its round part.  So a disc in the second piece with its boundary on
the surface is moved off the tubes, except for the traces of its boundary points.

## Main results

* `FloerAnalysis.TwoHandleLink.exists_pushedDisc`: the moved disc.
-/

open Set Metric Filter Topology Function
open scoped Manifold

noncomputable section

namespace FloerAnalysis.TwoHandleLink

/-- The disc coordinate raised towards the circle of radius four. -/
def lift (τ : ℝ) (w : ℂ) : ℂ := ⟨w.re, w.im + τ * max 0 (√(16 - w.re ^ 2) - |w.im|)⟩

/-- The raised point depends continuously on the time and the point. -/
theorem continuous_lift : Continuous fun p : ℝ × ℂ => lift p.1 p.2 := by
  have h : (fun p : ℝ × ℂ => lift p.1 p.2) = fun p => ((p.2.re : ℝ) : ℂ) +
      ((p.2.im + p.1 * max 0 (√(16 - p.2.re ^ 2) - |p.2.im|) : ℝ) : ℂ) * Complex.I :=
    funext fun p => Complex.ext (by simp [lift]) (by simp [lift])
  rw [h]
  have h1 : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have h2 : Continuous fun p : ℝ × ℂ => p.2.im := Complex.continuous_im.comp continuous_snd
  fun_prop

/-- At the start nothing is raised. -/
theorem lift_zero (w : ℂ) : lift 0 w = w := Complex.ext rfl (by simp [lift])

/-- Points off the disc of radius four are not raised. -/
theorem lift_of_notMem {τ : ℝ} {w : ℂ} (hw : w ∉ closedBall (0 : ℂ) 4) : lift τ w = w := by
  have h : √(16 - w.re ^ 2) ≤ |w.im| := by
    rw [Real.sqrt_le_left (abs_nonneg _), sq_abs]
    rw [mem_closedBall_zero_iff, not_le, ← abs_of_nonneg (norm_nonneg w),
      ← abs_of_pos (show (0 : ℝ) < 4 by norm_num), ← sq_lt_sq, Complex.sq_norm,
      Complex.normSq_apply] at hw
    linarith
  refine Complex.ext rfl ?_
  simp only [lift]
  rw [max_eq_left (by linarith), mul_zero, add_zero]

/-- Raised points of the upper half plane stay in it. -/
theorem im_le_lift {τ : ℝ} (hτ : 0 ≤ τ) (w : ℂ) : w.im ≤ (lift τ w).im :=
  le_add_of_nonneg_right (mul_nonneg hτ (le_max_left _ _))

/-- At the end the upper half plane has left the open disc. -/
theorem four_le_norm_lift {w : ℂ} (hw : 0 ≤ w.im) : 4 ≤ ‖lift 1 w‖ := by
  have h : √(16 - w.re ^ 2) ≤ (lift 1 w).im := by
    simp only [lift, one_mul, abs_of_nonneg hw]
    linarith [le_max_right 0 (√(16 - w.re ^ 2) - w.im)]
  have h2 : 16 - w.re ^ 2 ≤ (lift 1 w).im ^ 2 := by
    rcases le_total (16 - w.re ^ 2) 0 with h0 | h0
    · exact h0.trans (sq_nonneg _)
    · rw [← Real.sq_sqrt h0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [← abs_of_nonneg (norm_nonneg (lift 1 w)), ← abs_of_pos (show (0 : ℝ) < 4 by norm_num),
    ← sq_le_sq, Complex.sq_norm, Complex.normSq_apply]
  have h3 : (lift 1 w).re = w.re := rfl
  rw [h3]
  linarith

/-- A point of the real axis meets the height two over the origin only, half way. -/
theorem lift_ofReal_eq {τ s : ℝ} : lift τ s = 2 * Complex.I ↔ s = 0 ∧ τ = 1 / 2 := by
  have h4 : lift τ (0 : ℝ) = ⟨0, τ * 4⟩ := by
    have h : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [lift, h]
  constructor
  · intro h
    have h1 : s = 0 := by simpa [lift] using congrArg Complex.re h
    subst h1
    have h2 := congrArg Complex.im h
    rw [h4] at h2
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.I_im, Complex.im_ofNat, Complex.I_re] at h2
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    rw [h4]
    apply Complex.ext <;> norm_num

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {K : Fin n → Knot.Link (𝓡 3) M 1}

/-- The solid tori of several tubes. -/
def tubes (U : ∀ k, Knot.Tube (K k)) (q : Fin n × (Circle × ℂ)) : M :=
  U q.1 0 (Complex.arg (q.2.1 : ℂ), q.2.2)

/-- The solid tori in the coordinates of the tubes. -/
theorem tubes_exp (U : ∀ k, Knot.Tube (K k)) (k : Fin n) (t : ℝ) (w : ℂ) :
    tubes U (k, Circle.exp t, w) = U k 0 (t, w) := (U k).apply_arg_exp 0 t w

/-- Disjoint tubes form an open embedding. -/
theorem isOpenEmbedding_tubes {U : ∀ k, Knot.Tube (K k)}
    (hU : Pairwise fun k l => Disjoint (range (U k 0)) (range (U l 0))) :
    IsOpenEmbedding (tubes U) := by
  have h : ∀ k, IsOpenEmbedding fun p : Circle × ℂ => tubes U (k, p) := fun k =>
    (U k).isOpenEmbedding_apply_arg
  refine .of_continuous_injective_isOpenMap (continuous_prod_of_discrete_left.2 fun k =>
    (h k).continuous) ?_ (isOpenMap_prod_of_discrete_left.2 fun k => (h k).isOpenMap)
  rintro ⟨k, p⟩ ⟨l, q⟩ he
  obtain rfl : k = l := by
    by_contra hkl
    exact disjoint_left.1 (hU hkl) ⟨_, rfl⟩ ⟨_, he.symm⟩
  rw [(h k).injective he]

variable [T2Space M] {H₁ H₂ : Set M}

/-- **Discs pushed off the tubes.**  The inner half `‖z‖ ≤ 1 / 2` of the new disc `E` misses the
tubes of radius four.  On each radius the outer half is the trace of the boundary point `B x`, which
is raised in its tube. -/
theorem exists_pushedDisc {U : ∀ k, Knot.Tube (K k)}
    (hU : Pairwise fun k l => Disjoint (range (U k 0)) (range (U l 0)))
    (hs : ∀ k, FloerLinks.Greene.IsSurfaceTube H₁ H₂ (U k))
    {B : closedBall (0 : ℂ) 1 → M} (hB : Continuous B) (hB₂ : ∀ z, B z ∈ H₂) :
    ∃ E : C(closedBall (0 : ℂ) 1, M), (∀ z, E z ∈ H₂) ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 / 2 → ∀ k t w, ‖w‖ < 4 → E z ≠ U k 0 (t, w)) ∧
      ∀ z x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → 1 / 2 ≤ ‖(z : ℂ)‖ → (z : ℂ) = ‖(z : ℂ)‖ * x →
        (∀ k t w, B x = U k 0 (t, w) → E z = U k 0 (t, lift (2 - 2 * ‖(z : ℂ)‖) w)) ∧
        (B x ∉ range (tubes U) → E z = B x) := by
  have he := isOpenEmbedding_tubes hU
  -- the tubes are raised and the rest of the manifold stays
  let f : ℝ → Fin n × (Circle × ℂ) → Fin n × (Circle × ℂ) := fun τ q =>
    (q.1, q.2.1, lift τ q.2.2)
  let F : ℝ × M → M := fun p => extend (tubes U) (tubes U ∘ f p.1) id p.2
  have hF : Continuous F := by
    refine AdditionalLemmas.Lego.continuous_extend he
      (K := (univ : Set (Fin n)) ×ˢ ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 4))
      (isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall 0 4))) ?_ ?_
    · have h1 : Continuous fun p : ℝ × (Fin n × (Circle × ℂ)) => p.2.2 :=
        continuous_snd.comp continuous_snd
      exact (continuous_fst.comp continuous_snd).prodMk ((continuous_fst.comp h1).prodMk
        (continuous_lift.comp (continuous_fst.prodMk (continuous_snd.comp h1))))
    · rintro t ⟨k, u, w⟩ h
      exact Prod.ext rfl (Prod.ext rfl
        (lift_of_notMem fun hw => h ⟨mem_univ _, mem_univ _, hw⟩))
  have hFe : ∀ τ q, F (τ, tubes U q) = tubes U (f τ q) := fun τ q =>
    he.injective.extend_apply _ _ _
  have hFn : ∀ τ, ∀ x ∉ range (tubes U), F (τ, x) = x := fun τ x hx => extend_apply' _ _ _ hx
  have hF' : ∀ τ k t w, F (τ, U k 0 (t, w)) = U k 0 (t, lift τ w) := fun τ k t w => by
    rw [← tubes_exp, hFe, tubes_exp]
  have hF₂ : ∀ τ, 0 ≤ τ → ∀ x ∈ H₂, F (τ, x) ∈ H₂ := fun τ hτ x hx => by
    by_cases h : x ∈ range (tubes U)
    · obtain ⟨⟨k, u, w⟩, rfl⟩ := h
      rw [hFe]
      exact ((hs k _ _).2).2 ((((hs k _ _).2).1 hx).trans (im_le_lift hτ w))
    · rwa [hFn _ _ h]
  -- the radial map of the disc
  let ρ : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨(max 1 (2 * ‖(z : ℂ)‖))⁻¹ • (2 * (z : ℂ)), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_mul, Complex.norm_two,
        Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
      exact le_max_right _ _⟩
  have hn : Continuous fun z : closedBall (0 : ℂ) 1 => 2 * ‖(z : ℂ)‖ := by fun_prop
  have hρ : Continuous ρ := (((continuous_const.max hn).inv₀ fun z => by positivity).smul
    (continuous_const.mul continuous_subtype_val)).subtype_mk _
  let E : C(closedBall (0 : ℂ) 1, M) :=
    ⟨fun z => F (min 1 (2 - 2 * ‖(z : ℂ)‖), B (ρ z)), hF.comp ((by fun_prop : Continuous
      fun z : closedBall (0 : ℂ) 1 => min 1 (2 - 2 * ‖(z : ℂ)‖)).prodMk (hB.comp hρ))⟩
  have hz1 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  refine ⟨E, fun z => hF₂ _ (le_min zero_le_one (by linarith [hz1 z])) _ (hB₂ _),
    fun z hz k t w hw h => ?_, fun z x hx hz hzx => ?_⟩
  · have h1 : E z = F (1, B (ρ z)) := by
      show F (min 1 (2 - 2 * ‖(z : ℂ)‖), _) = _
      rw [min_eq_left (by linarith)]
    rw [h1] at h
    by_cases hr : B (ρ z) ∈ range (tubes U)
    · obtain ⟨⟨l, u, v⟩, hv⟩ := hr
      have hv₂ := hB₂ (ρ z)
      rw [← hv] at h hv₂
      rw [hFe, ← tubes_exp] at h
      have h2 := he.injective h
      have h3 : lift 1 v = w := congrArg (fun q => q.2.2) h2
      have h4 := four_le_norm_lift (((hs l _ _).2).1 hv₂)
      rw [h3] at h4
      exact h4.not_gt hw
    · rw [hFn _ _ hr, ← tubes_exp] at h
      exact hr ⟨_, h.symm⟩
  · have h1 : ρ z = x := Subtype.ext (by
      show (max 1 (2 * ‖(z : ℂ)‖))⁻¹ • (2 * (z : ℂ)) = x
      have h0 : (0 : ℝ) < ‖(z : ℂ)‖ := by linarith
      rw [max_eq_right (by linarith)]
      nth_rw 2 [hzx]
      rw [Complex.real_smul]
      have : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      push_cast
      field_simp)
    have h2 : E z = F (2 - 2 * ‖(z : ℂ)‖, B x) := by
      show F (min 1 (2 - 2 * ‖(z : ℂ)‖), B (ρ z)) = _
      rw [h1, min_eq_right (by linarith)]
    exact ⟨fun k t w h => by rw [h2, h, hF'], fun h => by rw [h2, hFn _ _ h]⟩

end FloerAnalysis.TwoHandleLink
