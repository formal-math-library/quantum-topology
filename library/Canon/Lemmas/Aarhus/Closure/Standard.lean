/-
The standard returning arcs and the moves that do not change their projections.
-/
import Canon.Lemmas.Aarhus.Closure.Outer
import Canon.Lemmas.Aarhus.Closure.Profiles

/-!
# The standard returning arcs

The standard returning arc of the strand over `p i` runs over the line `x = p i + s i * ε`, where
`s i` is `1` or `-1`, at a depth `y ≥ 1` in front of the box.

* `Aarhus.Closure.returnIsotopic_depth`: the returning arcs may be pushed to any depths, their
  projections being embedded and outside the box.
* `Aarhus.Closure.returnIsotopic_flatten`: standard arcs may be pushed to the depth `2`.
* `Aarhus.Closure.returnIsotopic_turn`: there they may be turned over the line `x = p i`, so that
  the signs do not matter.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

variable {n : ℕ} {p : Fin n → ℝ} {h δ ε : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ}

/-- The arcs with the standard projection for the signs `s` and the depths `Y`. -/
def standardArc (p : Fin n → ℝ) (h δ ε : ℝ) (s : Fin n → ℝ) (Y : Fin n → ℝ → ℝ) (i : Fin n)
    (t : ℝ) : ℝ × ℝ × ℝ :=
  (p i + s i * (ε * swing δ t), Y i t, rise h δ t)

/-- The depth `2`, reached away from the ends. -/
def flatDepth (δ : ℝ) (_ : Fin n) (t : ℝ) : ℝ := 2 * bump δ t

/-- The arcs of a normal picture may be pushed to any depths that vanish near their ends. -/
theorem returnIsotopic_depth (hN : IsNormal p h δ γ) (Y : Fin n → ℝ → ℝ)
    (hY : ∀ i, ContDiff ℝ ∞ (Y i)) {σ : ℝ} (hσ : 0 < σ)
    (hY0 : ∀ i, ∀ t ∈ Ioo π (π + σ) ∪ Ioo (2 * π - σ) (2 * π), Y i t = 0)
    (hσπ : σ ≤ π) :
    ReturnIsotopic γ γ fun i t => ((γ i t).1, Y i t, (γ i t).2.2) := by
  have hP := hN.picture
  set C : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ := fun a i t => ((γ i t).1, a * Y i t, (γ i t).2.2) with hC
  have hy : ∀ i, ∀ t ∈ Ioo π (2 * π), (γ i t).2.1 = 0 := fun i t ht =>
    (hP.outside i t ⟨ht.1, by linarith [ht.2]⟩).1
  have hCc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => C q.1 i q.2 := fun i =>
    (contDiff_fst.comp ((hP.isLink.contDiff i).comp contDiff_snd)).prodMk
      ((contDiff_fst.mul ((hY i).comp contDiff_snd)).prodMk
        ((contDiff_height (hP.isLink.contDiff i)).comp contDiff_snd))
  have h0 : ∀ i, EqOn (C 0 i) (γ i) (Ioo π (2 * π)) := fun i t ht =>
    Prod.ext rfl (Prod.ext (by simp [hC, hy i t ht]) rfl)
  have key := returnIsotopic_of_family hN C (fun i => (hCc i).contDiffOn) hσ
    (fun a i t ht => ?_) (fun a _ i t ht hd => ?_) (fun a _ i j s hs t ht he => ?_)
    (fun a _ i t ht => ?_)
  · have e : (fun i t => ((γ i t).1, Y i t, (γ i t).2.2)) = C 1 := by
      funext i t
      simp [hC]
    rw [e]
    obtain ⟨η, η', hη, hη', hi⟩ := key
    exact ⟨η, η', ⟨hη.1, fun i => ⟨(hη.2 i).1, ((hη.2 i).2).trans (h0 i)⟩⟩, hη', hi⟩
  · have htI : t ∈ Ioo π (2 * π) := by
      rcases ht with ht | ht
      · exact ⟨ht.1, by linarith [ht.2]⟩
      · exact ⟨by linarith [ht.1], ht.2⟩
    simp only [hC, hY0 i t ht, mul_zero]
    exact Prod.ext rfl (Prod.ext (hy i t htI).symm rfl)
  · have hγd := (((hP.isLink.contDiff i).differentiable (by simp)) t).hasDerivAt
    have hD : HasDerivAt (C a i) ((deriv (γ i) t).1, a * deriv (Y i) t, (deriv (γ i) t).2.2) t :=
      (TangleB.hasDerivAt_coords hγd).1.prodMk (((((hY i).differentiable (by simp)) t).hasDerivAt
        |>.const_mul a).prodMk (TangleB.hasDerivAt_coords hγd).2.2)
    rw [hD.deriv, Prod.ext_iff, Prod.ext_iff] at hd
    refine hP.isLink.deriv_ne i t (Prod.ext hd.1 (Prod.ext ?_ hd.2.2))
    have hev : (fun x => (γ i x).2.1) =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) (hy i)
    exact (TangleB.hasDerivAt_coords hγd).2.1.deriv.symm.trans
      (hev.deriv_eq.trans (deriv_const t 0))
  · simp only [hC, Prod.mk.injEq] at he
    exact hP.eq_of_eq ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
      ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
      (Prod.ext he.1 (Prod.ext ((hy i s hs).trans (hy j t ht).symm) he.2.2))
  · exact Or.inl (hP.outside i t ⟨ht.1, by linarith [ht.2]⟩).2

/-- Near the ends a standard arc with vanishing depth is the arc of a normal picture. -/
theorem standardArc_near (hN : IsNormal p h δ γ) (hδπ : 8 * δ ≤ π) (s : Fin n → ℝ)
    {Y : Fin n → ℝ → ℝ} (i : Fin n) {t : ℝ}
    (ht : t ∈ Ioo π (π + δ / 4) ∪ Ioo (2 * π - δ / 4) (2 * π)) (hY : Y i t = 0) :
    standardArc p h δ ε s Y i t = γ i t := by
  have hδ := hN.delta_pos
  rcases ht with ht | ht
  · rw [standardArc, hY, swing_eq_zero hδ (Or.inl (by linarith [ht.2])),
      rise_low hδ hδπ (by linarith [ht.2]),
      hN.bottom_line i t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    simp
  · rw [standardArc, hY, swing_eq_zero hδ (Or.inr (by linarith [ht.1])),
      rise_high hδ (by linarith [ht.1]), ← hN.picture.isLink.periodic i |>.sub_eq t,
      hN.top_line i _ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    simp only [mul_zero, add_zero, Prod.mk.injEq, true_and]
    ring

/-- Standard projections of different strands lie over disjoint bands. -/
theorem eq_of_standard_fst (hε : 0 < ε) (hsep : ∀ i j, i ≠ j → 2 * ε < |p i - p j|)
    {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) {i j : Fin n}
    (he : p i + u * ε = p j + v * ε) : i = j := by
  by_contra hne
  have h1 := hsep i j hne
  have h2 : |p i - p j| ≤ 2 * ε := by
    rw [show p i - p j = v * ε - u * ε by linarith]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hε]
    nlinarith
  linarith

/-- Standard arcs may be pushed to the depth `2`. -/
theorem returnIsotopic_flatten (hN : IsNormal p h δ γ) (hδπ : 8 * δ ≤ π) (hε : 0 < ε)
    (hsep : ∀ i j, i ≠ j → 2 * ε < |p i - p j|) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {c : Fin n → ℝ} (hc : ∀ i, 2 ≤ c i) :
    ReturnIsotopic γ (standardArc p h δ ε s fun i => level δ (c i))
      (standardArc p h δ ε s (flatDepth δ)) := by
  have hh := hN.picture.height_pos
  have hδ := hN.delta_pos
  set Y : ℝ → Fin n → ℝ → ℝ := fun a i t => (1 - a) * level δ (c i) t + a * flatDepth δ i t
    with hY
  set C : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ := fun a => standardArc p h δ ε s (Y a) with hC
  have hYc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Y q.1 i q.2 := fun i =>
    ((contDiff_const.sub contDiff_fst).mul ((contDiff_level δ (c i)).comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_const.mul ((contDiff_bump δ).comp contDiff_snd)))
  have habs : ∀ i t, |s i * swing δ t| ≤ 1 := fun i t => by
    have := swing_mem δ t
    rcases hs i with h' | h' <;> rw [h'] <;> simp [abs_of_nonneg this.1, this.2]
  have hCc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => C q.1 i q.2 := fun i =>
    (contDiff_const.add (contDiff_const.mul (contDiff_const.mul
      ((contDiff_swing δ).comp contDiff_snd)))).prodMk
      ((hYc i).prodMk ((contDiff_rise h δ).comp contDiff_snd))
  have key := returnIsotopic_of_family hN C (fun i => (hCc i).contDiffOn)
    (show 0 < δ / 4 by linarith) (fun a i t ht => ?_) (fun a _ i t ht hd => ?_)
    (fun a _ i j x hx t ht he => ?_) (fun a ha i t ht => ?_)
  · have e0 : C 0 = standardArc p h δ ε s fun i => level δ (c i) := by
      funext i t
      simp [hC, hY, standardArc]
    have e1 : C 1 = standardArc p h δ ε s (flatDepth δ) := by
      funext i t
      simp [hC, hY, standardArc]
    rwa [e0, e1] at key
  · refine standardArc_near hN hδπ s i ht ?_
    have h' : t ≤ π + δ / 4 ∨ 2 * π - δ / 4 ≤ t := ht.imp (fun h' => h'.2.le) fun h' => h'.1.le
    simp [hY, flatDepth, level_eq_zero hδ _ h', bump_eq_zero hδ h']
  · have hD : HasDerivAt (C a i) (s i * (ε * deriv (swing δ) t),
        deriv (Y a i) t, deriv (rise h δ) t) t := by
      refine (((((contDiff_swing δ).differentiable (by simp)) t).hasDerivAt.const_mul ε
        |>.const_mul (s i)).const_add (p i)).prodMk (HasDerivAt.prodMk ?_
          (((contDiff_rise h δ).differentiable (by simp)) t).hasDerivAt)
      exact ((((hYc i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) t
        : DifferentiableAt ℝ (Y a i) t).hasDerivAt
    rw [hD.deriv, Prod.ext_iff, Prod.ext_iff] at hd
    obtain ⟨h1, -, h3⟩ := hd
    have hs0 : s i ≠ 0 := by rcases hs i with h' | h' <;> rw [h'] <;> norm_num
    exact (deriv_swing_or_rise hh hδ hδπ t).elim
      (fun h' => h' (by simpa [hs0, hε.ne'] using h1)) fun h' => h' h3
  · simp only [hC, standardArc, Prod.mk.injEq] at he
    obtain ⟨h1, -, h3⟩ := he
    obtain rfl := eq_of_standard_fst (i := i) (j := j) hε hsep (u := s i * swing δ x)
      (v := s j * swing δ t)
      (habs i x) (habs j t) (by linarith)
    refine ⟨rfl, eq_of_swing_rise hh hδ hδπ hx ht ?_ h3⟩
    have hs0 : s i ≠ 0 := by rcases hs i with h' | h' <;> rw [h'] <;> norm_num
    have := mul_left_cancel₀ hs0 (add_left_cancel h1)
    exact mul_left_cancel₀ hε.ne' this
  · by_cases hr : rise h δ t ∈ Icc 0 h
    · refine Or.inr ?_
      obtain ⟨h1, h2⟩ := swing_eq_one_of_rise hh hδ hδπ ht hr
      show 1 ≤ (1 - a) * level δ (c i) t + a * flatDepth δ i t
      simp only [level, flatDepth, bump_eq_one hδ (show π + δ / 2 ≤ t by linarith)
        (show t ≤ 2 * π - δ / 2 by linarith), one_mul, mul_one]
      have h3 : 0 ≤ (t - π) / (4 * π) := div_nonneg (by linarith) (by positivity)
      nlinarith [hc i, mul_nonneg (sub_nonneg.2 ha.2) h3,
        mul_le_mul_of_nonneg_left (hc i) (sub_nonneg.2 ha.2)]
    · exact Or.inl fun hcon => hr hcon.2

/-- Standard arcs at the depth `2` may be turned over the line `x = p i`. -/
theorem returnIsotopic_turn (hN : IsNormal p h δ γ) (hδπ : 8 * δ ≤ π) (hε : 0 < ε)
    (hsep : ∀ i j, i ≠ j → 2 * ε < |p i - p j|) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ReturnIsotopic γ (standardArc p h δ ε s (flatDepth δ))
      (standardArc p h δ ε (fun _ => 1) (flatDepth δ)) := by
  have hh := hN.picture.height_pos
  have hδ := hN.delta_pos
  set θ : Fin n → ℝ → ℝ := fun i a => if s i = 1 then 0 else π * a with hθ
  set C : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ := fun a i t =>
    (p i + s i * Real.cos (θ i a) * (ε * swing δ t),
      2 * bump δ t + Real.sin (θ i a) * swing δ t, rise h δ t) with hC
  have hθc : ∀ i, ContDiff ℝ ∞ (θ i) := fun i => by
    simp only [hθ]
    split_ifs
    exacts [contDiff_const, contDiff_const.mul contDiff_id]
  have hsin : ∀ i, ∀ a ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (θ i a) := by
    intro i a ha
    simp only [hθ]
    split_ifs
    · simp
    · exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ha.1)
        (mul_le_of_le_one_right Real.pi_pos.le ha.2)
  have hone : ∀ i, ∀ a ∈ Icc (0 : ℝ) 1, Real.cos (θ i a) = 0 → Real.sin (θ i a) = 1 := by
    intro i a ha hc
    have h1 := Real.sin_sq_add_cos_sq (θ i a)
    rw [hc] at h1
    nlinarith [hsin i a ha]
  have hbump : ∀ t, 0 < swing δ t → bump δ t = 1 := by
    intro t ht
    refine bump_eq_one hδ (not_lt.1 fun h' => ?_) (not_lt.1 fun h' => ?_)
    · rw [swing_eq_zero hδ (Or.inl (by linarith))] at ht
      exact lt_irrefl 0 ht
    · rw [swing_eq_zero hδ (Or.inr (by linarith))] at ht
      exact lt_irrefl 0 ht
  have habs : ∀ i a t, |s i * Real.cos (θ i a) * swing δ t| ≤ 1 := fun i a t => by
    have h1 := swing_mem δ t
    rw [abs_mul, abs_mul, abs_of_nonneg h1.1,
      show |s i| = 1 by rcases hs i with h' | h' <;> simp [h'], one_mul]
    exact mul_le_one₀ (Real.abs_cos_le_one _) h1.1 h1.2
  have hCc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => C q.1 i q.2 := fun i =>
    (contDiff_const.add ((contDiff_const.mul ((hθc i).comp contDiff_fst).cos).mul
      (contDiff_const.mul ((contDiff_swing δ).comp contDiff_snd)))).prodMk
      (((contDiff_const.mul ((contDiff_bump δ).comp contDiff_snd)).add
        (((hθc i).comp contDiff_fst).sin.mul ((contDiff_swing δ).comp contDiff_snd))).prodMk
        ((contDiff_rise h δ).comp contDiff_snd))
  have key := returnIsotopic_of_family hN C (fun i => (hCc i).contDiffOn)
    (show 0 < δ / 4 by linarith) (fun a i t ht => ?_) (fun a ha i t ht hd => ?_)
    (fun a ha i j x hx t ht he => ?_) (fun a ha i t ht => ?_)
  · have e0 : C 0 = standardArc p h δ ε s (flatDepth δ) := by
      funext i t
      simp [hC, hθ, standardArc, flatDepth]
    have e1 : C 1 = standardArc p h δ ε (fun _ => 1) (flatDepth δ) := by
      funext i t
      rcases hs i with h' | h' <;>
        simp [hC, hθ, standardArc, flatDepth, h', show ¬((-1 : ℝ) = 1) by norm_num]
    rwa [e0, e1] at key
  · have h' : t ≤ π + δ / 4 ∨ 2 * π - δ / 4 ≤ t := ht.imp (fun h' => h'.2.le) fun h' => h'.1.le
    have h0 : swing δ t = 0 :=
      swing_eq_zero hδ (h'.imp (fun h' => by linarith) fun h' => by linarith)
    have e : C a i t = standardArc p h δ ε (fun _ => 1) (flatDepth δ) i t := by
      simp [hC, standardArc, flatDepth, h0]
    rw [e]
    exact standardArc_near hN hδπ _ i ht (by simp [flatDepth, bump_eq_zero hδ h'])
  · have hw := (((contDiff_swing δ).differentiable (by simp)) t).hasDerivAt
    have hb := (((contDiff_bump δ).differentiable (by simp)) t).hasDerivAt
    have hD : HasDerivAt (C a i) (s i * Real.cos (θ i a) * (ε * deriv (swing δ) t),
        2 * deriv (bump δ) t + Real.sin (θ i a) * deriv (swing δ) t, deriv (rise h δ) t) t :=
      (((hw.const_mul ε).const_mul _).const_add (p i)).prodMk
        (((hb.const_mul 2).add (hw.const_mul _)).prodMk
          (((contDiff_rise h δ).differentiable (by simp)) t).hasDerivAt)
    rw [hD.deriv, Prod.ext_iff, Prod.ext_iff] at hd
    obtain ⟨h1, h2, h3⟩ := hd
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
    have hw0 : deriv (swing δ) t ≠ 0 :=
      (deriv_swing_or_rise hh hδ hδπ t).resolve_right fun h' => h' h3
    have hs0 : s i ≠ 0 := by rcases hs i with h' | h' <;> rw [h'] <;> norm_num
    have hc : Real.cos (θ i a) = 0 := by simpa [hs0, hε.ne', hw0] using h1
    have hzero : ∀ x, (x < π + 2 * δ ∨ 2 * π - 2 * δ < x) → deriv (swing δ) x = 0 := by
      intro x hx
      have he : swing δ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        rcases hx with hx | hx
        · filter_upwards [eventually_lt_nhds hx] with y hy
          exact swing_eq_zero hδ (Or.inl hy.le)
        · filter_upwards [eventually_gt_nhds hx] with y hy
          exact swing_eq_zero hδ (Or.inr hy.le)
      rw [he.deriv_eq, deriv_const]
    have hlow : π + 2 * δ ≤ t := not_lt.1 fun h' => hw0 (hzero t (Or.inl h'))
    have hhigh : t ≤ 2 * π - 2 * δ := not_lt.1 fun h' => hw0 (hzero t (Or.inr h'))
    have he : bump δ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (show π + δ / 2 < t by linarith)
        (show t < 2 * π - δ / 2 by linarith)] with y hy
      exact bump_eq_one hδ hy.1.le hy.2.le
    rw [he.deriv_eq, deriv_const, mul_zero, zero_add, hone i a ha hc, one_mul] at h2
    exact hw0 h2
  · simp only [hC, Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    obtain rfl := eq_of_standard_fst (i := i) (j := j) hε hsep
      (u := s i * Real.cos (θ i a) * swing δ x)
      (v := s j * Real.cos (θ j a) * swing δ t) (habs i a x) (habs j a t) (by linarith)
    refine ⟨rfl, eq_of_swing_rise hh hδ hδπ hx ht ?_ h3⟩
    by_cases hc : Real.cos (θ i a) = 0
    · rw [hone i a ha hc, one_mul, one_mul] at h2
      have hx1 := swing_mem δ x
      have ht1 := swing_mem δ t
      rcases hx1.1.eq_or_lt with hx0 | hx0 <;> rcases ht1.1.eq_or_lt with ht0 | ht0
      · rw [← hx0, ← ht0]
      · rw [hbump t ht0] at h2
        linarith [(bump_mem δ x).2]
      · rw [hbump x hx0] at h2
        linarith [(bump_mem δ t).2]
      · rw [hbump x hx0, hbump t ht0] at h2
        linarith
    · have hs0 : s i ≠ 0 := by rcases hs i with h' | h' <;> rw [h'] <;> norm_num
      exact mul_left_cancel₀ hε.ne' (mul_left_cancel₀ (mul_ne_zero hs0 hc) (add_left_cancel h1))
  · by_cases hr : rise h δ t ∈ Icc 0 h
    · refine Or.inr ?_
      obtain ⟨h1, h2⟩ := swing_eq_one_of_rise hh hδ hδπ ht hr
      show 1 ≤ 2 * bump δ t + Real.sin (θ i a) * swing δ t
      rw [bump_eq_one hδ (show π + δ / 2 ≤ t by linarith) (show t ≤ 2 * π - δ / 2 by linarith)]
      nlinarith [hsin i a ha, (swing_mem δ t).1]
    · exact Or.inl fun hcon => hr hcon.2

end Aarhus.Closure

end
