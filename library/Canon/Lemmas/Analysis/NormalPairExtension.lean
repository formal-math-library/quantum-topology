/-
Normal pairs of vectors along a periodic family of planes, extended in the second parameter.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Extending a normal frame along a strip

Let `x` and `y` be `C^n` vector fields on the strip `ℝ × ℝ`, of period `2π`
in the first variable, independent at every point. A pair of fields orthogonal to both along the
line `ℝ × {0}` and independent there extends to such a pair on all of the strip: over a short
interval of the second variable the orthogonal projection onto the new orthogonal complement is
injective on the old one. No smoothness in the second variable is asked of the extension; along
every line `ℝ × {u}` it is `C^n`.

## Main definitions and results

* `PairPerp.proj x y v`: the projection of `v` onto the orthogonal complement of `x` and `y`.
* `PairPerp.exists_extension`: the extension.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace PairPerp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two vectors are independent. -/
def Indep (x y : E) : Prop := ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0

/-- The Gram determinant of two vectors. -/
noncomputable def gram (x y : E) : ℝ := ⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ ^ 2

/-- The orthogonal projection of `v` onto the vectors orthogonal to `x` and `y`. -/
noncomputable def proj (x y v : E) : E :=
  v - ((⟪y, y⟫ * ⟪x, v⟫ - ⟪x, y⟫ * ⟪y, v⟫) / gram x y) • x -
    ((⟪x, x⟫ * ⟪y, v⟫ - ⟪x, y⟫ * ⟪x, v⟫) / gram x y) • y

/-- The Gram determinant of two independent vectors is positive. -/
theorem gram_pos {x y : E} (h : Indep x y) : 0 < gram x y := by
  have hx : x ≠ 0 := fun hx => one_ne_zero (h 1 0 (by simp [hx])).1
  have hxx : 0 < ⟪x, x⟫ := real_inner_self_pos.2 hx
  have hz : (-(⟪x, y⟫ / ⟪x, x⟫)) • x + (1 : ℝ) • y ≠ 0 :=
    fun he => one_ne_zero (h _ _ he).2
  have hpos := real_inner_self_pos.2 hz
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    one_mul, real_inner_comm x y] at hpos
  have key : gram x y = ⟪x, x⟫ * (-(⟪x, y⟫ / ⟪x, x⟫) * (-(⟪x, y⟫ / ⟪x, x⟫) * ⟪x, x⟫) +
      -(⟪x, y⟫ / ⟪x, x⟫) * ⟪x, y⟫ + (-(⟪x, y⟫ / ⟪x, x⟫) * ⟪x, y⟫ + ⟪y, y⟫)) := by
    rw [gram]
    field_simp
    ring
  rw [key]
  exact mul_pos hxx hpos

/-- The projection is orthogonal to the first vector. -/
theorem inner_left_proj {x y : E} (h : Indep x y) (v : E) : ⟪x, proj x y v⟫ = 0 := by
  have hg := (gram_pos h).ne'
  simp only [proj, inner_sub_right, real_inner_smul_right]
  field_simp
  rw [gram]
  ring

/-- The projection is orthogonal to the second vector. -/
theorem inner_right_proj {x y : E} (h : Indep x y) (v : E) : ⟪y, proj x y v⟫ = 0 := by
  have hg := (gram_pos h).ne'
  simp only [proj, inner_sub_right, real_inner_smul_right, real_inner_comm x y]
  field_simp
  rw [gram]
  ring

/-- The projection fixes the orthogonal vectors. -/
theorem proj_eq_self {x y v : E} (hx : ⟪x, v⟫ = 0) (hy : ⟪y, v⟫ = 0) : proj x y v = v := by
  simp [proj, hx, hy]

/-- The projection is linear. -/
theorem proj_combination (x y v w : E) (a b : ℝ) :
    proj x y (a • v + b • w) = a • proj x y v + b • proj x y w := by
  simp only [proj, inner_add_right, real_inner_smul_right, smul_sub, smul_smul]
  module

/-- The projection depends differentiably on its three arguments. -/
theorem contDiff_proj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {x y v : F → E} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) (hv : ContDiff ℝ n v)
    (h : ∀ p, Indep (x p) (y p)) : ContDiff ℝ n fun p => proj (x p) (y p) (v p) := by
  have hg : ContDiff ℝ n fun p => gram (x p) (y p) :=
    ((hx.inner ℝ hx).mul (hy.inner ℝ hy)).sub ((hx.inner ℝ hy).pow 2)
  have hne : ∀ p, gram (x p) (y p) ≠ 0 := fun p => (gram_pos (h p)).ne'
  exact (hv.sub (((((hy.inner ℝ hy).mul (hx.inner ℝ hv)).sub
    ((hx.inner ℝ hy).mul (hy.inner ℝ hv))).div hg hne).smul hx)).sub
      (((((hx.inner ℝ hx).mul (hy.inner ℝ hv)).sub
        ((hx.inner ℝ hy).mul (hx.inner ℝ hv))).div hg hne).smul hy)

/-- The projection depends continuously on its three arguments. -/
theorem continuous_proj {T : Type*} [TopologicalSpace T] {x y v : T → E}
    (hx : Continuous x) (hy : Continuous y) (hv : Continuous v)
    (h : ∀ p, Indep (x p) (y p)) : Continuous fun p => proj (x p) (y p) (v p) := by
  have hg : Continuous fun p => gram (x p) (y p) :=
    ((hx.inner hx).mul (hy.inner hy)).sub ((hx.inner hy).pow 2)
  have hne : ∀ p, gram (x p) (y p) ≠ 0 := fun p => (gram_pos (h p)).ne'
  exact (hv.sub (((((hy.inner hy).mul (hx.inner hv)).sub
    ((hx.inner hy).mul (hy.inner hv))).div hg hne).smul hx)).sub
      (((((hx.inner hx).mul (hy.inner hv)).sub
        ((hx.inner hy).mul (hx.inner hv))).div hg hne).smul hy)

variable [FiniteDimensional ℝ E] {x y : ℝ × ℝ → E}

/-- Over a short interval of the second variable in `[0, 1]` the projection onto the new
orthogonal complement is injective on the old one. -/
theorem exists_step (hx : Continuous x) (hy : Continuous y) (hind : ∀ p, Indep (x p) (y p))
    (hxp : ∀ t u, x (t + 2 * Real.pi, u) = x (t, u))
    (hyp : ∀ t u, y (t + 2 * Real.pi, u) = y (t, u)) :
    ∃ δ > 0, ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u'| ≤ δ → ∀ v,
      ⟪x (t, u), v⟫ = 0 → ⟪y (t, u), v⟫ = 0 → proj (x (t, u')) (y (t, u')) v = 0 → v = 0 := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  let f : (ℝ × E) × ℝ → E := fun q => proj (x (q.1.1, q.2)) (y (q.1.1, q.2)) q.1.2
  have hf : Continuous f :=
    continuous_proj (hx.comp (by fun_prop)) (hy.comp (by fun_prop)) (by fun_prop) fun _ => hind _
  let K : Set ((ℝ × E) × ℝ) :=
    (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : E) 1) ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall 0 1)).prod isCompact_Icc
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hf.continuousOn) 1 one_pos
  refine ⟨δ / 2, by positivity, fun t u hu u' hu' huu' v hv₁ hv₂ hv₀ => ?_⟩
  by_contra hne
  obtain ⟨s, hs, k, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) (2 * Real.pi), ∃ k : ℤ,
      t = s + k * (2 * Real.pi) := by
    refine ⟨toIcoMod Real.two_pi_pos 0 t, ?_, toIcoDiv Real.two_pi_pos 0 t, ?_⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      exact ⟨this.1, by linarith [this.2]⟩
    · have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t
      rw [zsmul_eq_mul] at h
      exact h.symm
  have px : ∀ u, x (s + k * (2 * Real.pi), u) = x (s, u) :=
    fun u => (show Function.Periodic (fun t => x (t, u)) (2 * Real.pi) from
      fun t => hxp t u).int_mul k s
  have py : ∀ u, y (s + k * (2 * Real.pi), u) = y (s, u) :=
    fun u => (show Function.Periodic (fun t => y (t, u)) (2 * Real.pi) from
      fun t => hyp t u).int_mul k s
  rw [px] at hv₁
  rw [py] at hv₂
  rw [px, py] at hv₀
  let e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := norm_smul_inv_norm hne
  have h1 : f ((s, e), u) = e := by
    refine proj_eq_self ?_ ?_
    · simp [e, real_inner_smul_right, hv₁]
    · simp [e, real_inner_smul_right, hv₂]
  have h2 : f ((s, e), u') = 0 := by
    have := proj_combination (x (s, u')) (y (s, u')) v v ‖v‖⁻¹ 0
    simp only [zero_smul, add_zero] at this
    simp only [f, e, this, hv₀, smul_zero]
  have hd := hunif ((s, e), u) ⟨⟨hs, by simp [he]⟩, hu⟩ ((s, e), u') ⟨⟨hs, by simp [he]⟩, hu'⟩
    (by rw [Prod.dist_eq]; simp [Real.dist_eq]; linarith)
  rw [h1, h2, dist_zero_right, he] at hd
  exact lt_irrefl _ hd

/-- The clamping of a real number to an interval starting at zero. -/
noncomputable def clamp (c u : ℝ) : ℝ := max 0 (min u c)

/-- **Extension of a normal pair.** Along a strip a pair of fields orthogonal to `x` and `y` and
independent extends from the line of parameter zero, when below that line and above the line of
parameter one the orthogonal complements do not change. -/
theorem exists_extension {n : WithTop ℕ∞} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y)
    (hind : ∀ p, Indep (x p) (y p)) (hxp : ∀ t u, x (t + 2 * Real.pi, u) = x (t, u))
    (hyp : ∀ t u, y (t + 2 * Real.pi, u) = y (t, u))
    (hlow : ∀ t u v, u ≤ 0 → ⟪x (t, 0), v⟫ = 0 → ⟪y (t, 0), v⟫ = 0 →
      ⟪x (t, u), v⟫ = 0 ∧ ⟪y (t, u), v⟫ = 0)
    (hhigh : ∀ t u v, 1 ≤ u → ⟪x (t, 1), v⟫ = 0 → ⟪y (t, 1), v⟫ = 0 →
      ⟪x (t, u), v⟫ = 0 ∧ ⟪y (t, u), v⟫ = 0)
    {a₀ b₀ : ℝ → E} (ha : ContDiff ℝ n a₀) (hb : ContDiff ℝ n b₀)
    (hap : ∀ t, a₀ (t + 2 * Real.pi) = a₀ t) (hbp : ∀ t, b₀ (t + 2 * Real.pi) = b₀ t)
    (hax : ∀ t, ⟪x (t, 0), a₀ t⟫ = 0) (hay : ∀ t, ⟪y (t, 0), a₀ t⟫ = 0)
    (hbx : ∀ t, ⟪x (t, 0), b₀ t⟫ = 0) (hby : ∀ t, ⟪y (t, 0), b₀ t⟫ = 0)
    (hab : ∀ t, Indep (a₀ t) (b₀ t)) :
    ∃ a b : ℝ × ℝ → E, Continuous a ∧ Continuous b ∧
      (∀ u, ContDiff ℝ n fun t => a (t, u)) ∧ (∀ u, ContDiff ℝ n fun t => b (t, u)) ∧
      (∀ t u, a (t + 2 * Real.pi, u) = a (t, u)) ∧ (∀ t u, b (t + 2 * Real.pi, u) = b (t, u)) ∧
      (∀ p, ⟪x p, a p⟫ = 0 ∧ ⟪y p, a p⟫ = 0) ∧ (∀ p, ⟪x p, b p⟫ = 0 ∧ ⟪y p, b p⟫ = 0) ∧
      (∀ p, Indep (a p) (b p)) ∧
      (∀ t u, u ≤ 0 → a (t, u) = a₀ t ∧ b (t, u) = b₀ t) ∧
      ∀ t u, 1 ≤ u → a (t, u) = a (t, 1) ∧ b (t, u) = b (t, 1) := by
  obtain ⟨δ, hδ, hstep⟩ := exists_step hx.continuous hy.continuous hind hxp hyp
  let c : ℕ → ℝ → ℝ := fun k u => clamp (min ((k : ℝ) * δ) 1) u
  have hc0 : ∀ k u, 0 ≤ c k u := fun k u => le_max_left _ _
  have hc1 : ∀ k u, c k u ≤ 1 := fun k u =>
    max_le zero_le_one ((min_le_right _ _).trans (min_le_right _ _))
  have hcl : ∀ k u, u ≤ 0 → c k u = 0 := fun k u hu =>
    max_eq_left ((min_le_left _ _).trans hu)
  have hcc : ∀ k, Continuous (c k) := fun k =>
    continuous_const.max (continuous_id.min continuous_const)
  have key : ∀ k : ℕ, ∃ a b : ℝ × ℝ → E, Continuous a ∧ Continuous b ∧
      (∀ u, ContDiff ℝ n fun t => a (t, u)) ∧ (∀ u, ContDiff ℝ n fun t => b (t, u)) ∧
      (∀ t u, a (t + 2 * Real.pi, u) = a (t, u)) ∧
      (∀ t u, b (t + 2 * Real.pi, u) = b (t, u)) ∧
      (∀ t u, ⟪x (t, c k u), a (t, u)⟫ = 0 ∧ ⟪y (t, c k u), a (t, u)⟫ = 0) ∧
      (∀ t u, ⟪x (t, c k u), b (t, u)⟫ = 0 ∧ ⟪y (t, c k u), b (t, u)⟫ = 0) ∧
      (∀ p, Indep (a p) (b p)) ∧
      (∀ t u, u ≤ 0 → a (t, u) = a₀ t ∧ b (t, u) = b₀ t) ∧
      ∀ t u, 1 ≤ u → a (t, u) = a (t, 1) ∧ b (t, u) = b (t, 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun p => a₀ p.1, fun p => b₀ p.1, ha.continuous.comp continuous_fst,
        hb.continuous.comp continuous_fst, fun _ => ha, fun _ => hb, fun t _ => hap t,
        fun t _ => hbp t, fun t u => ?_, fun t u => ?_, fun p => hab p.1, fun _ _ _ => ⟨rfl, rfl⟩,
        fun _ _ _ => ⟨rfl, rfl⟩⟩
      all_goals
        have h0 : c 0 u = 0 := by
          simp only [c, clamp, Nat.cast_zero, zero_mul, min_eq_left zero_le_one]
          exact max_eq_left (min_le_right _ _)
        rw [h0]
      exacts [⟨hax t, hay t⟩, ⟨hbx t, hby t⟩]
    | succ k ih =>
      obtain ⟨a, b, hac, hbc, has, hbs, hape, hbpe, han, hbn, hi, hl, hh⟩ := ih
      let X : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, c (k + 1) p.2)
      have hXc : Continuous X := continuous_fst.prodMk ((hcc _).comp continuous_snd)
      have hstep' : ∀ t u v, ⟪x (t, c k u), v⟫ = 0 → ⟪y (t, c k u), v⟫ = 0 →
          proj (x (X (t, u))) (y (X (t, u))) v = 0 → v = 0 := by
        intro t u v
        refine hstep t _ ⟨hc0 k u, hc1 k u⟩ _ ⟨hc0 _ u, hc1 _ u⟩ ?_ v
        have h3 : |min ((k : ℝ) * δ) 1 - min (((k + 1 : ℕ) : ℝ) * δ) 1| ≤ δ := by
          refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
          · rw [Nat.cast_succ, add_mul, one_mul, sub_add_cancel_left, abs_neg,
              abs_of_pos hδ]
          · simp [hδ.le]
        simp only [c, clamp]
        refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp [hδ.le]) ?_)
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp [hδ.le]) h3)
      have hline : ∀ u, ContDiff ℝ n fun t => X (t, u) := fun u =>
        contDiff_id.prodMk (contDiff_const (c := c (k + 1) u))
      refine ⟨fun p => proj (x (X p)) (y (X p)) (a p), fun p => proj (x (X p)) (y (X p)) (b p),
        continuous_proj (hx.continuous.comp hXc) (hy.continuous.comp hXc) hac fun _ => hind _,
        continuous_proj (hx.continuous.comp hXc) (hy.continuous.comp hXc) hbc fun _ => hind _,
        fun u => contDiff_proj (hx.comp (hline u)) (hy.comp (hline u)) (has u) fun _ => hind _,
        fun u => contDiff_proj (hx.comp (hline u)) (hy.comp (hline u)) (hbs u) fun _ => hind _,
        fun t u => ?_, fun t u => ?_,
        fun t u => ⟨inner_left_proj (hind (X (t, u))) (a (t, u)),
          inner_right_proj (hind (X (t, u))) (a (t, u))⟩,
        fun t u => ⟨inner_left_proj (hind (X (t, u))) (b (t, u)),
          inner_right_proj (hind (X (t, u))) (b (t, u))⟩, ?_,
        fun t u hu => ?_, fun t u hu => ?_⟩
      · simp only [X, hxp, hyp, hape]
      · simp only [X, hxp, hyp, hbpe]
      · rintro ⟨t, u⟩ α β hαβ
        refine hi (t, u) α β (hstep' t u (α • a (t, u) + β • b (t, u)) ?_ ?_ ?_)
        · simp [inner_add_right, real_inner_smul_right, (han t u).1, (hbn t u).1]
        · simp [inner_add_right, real_inner_smul_right, (han t u).2, (hbn t u).2]
        · rw [proj_combination]
          exact hαβ
      · obtain ⟨e1, e2⟩ := hl t u hu
        have hX : X (t, u) = (t, 0) := by simp only [X, hcl _ _ hu]
        beta_reduce
        rw [hX, e1, e2]
        exact ⟨proj_eq_self (hax t) (hay t), proj_eq_self (hbx t) (hby t)⟩
      · obtain ⟨e1, e2⟩ := hh t u hu
        have hX : X (t, u) = X (t, 1) := by
          have h3 : min (((k + 1 : ℕ) : ℝ) * δ) 1 ≤ 1 := min_le_right _ _
          simp only [X, c, clamp, min_eq_right (h3.trans hu), min_eq_right h3]
        beta_reduce
        rw [hX, e1, e2]
        exact ⟨rfl, rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_ge δ⁻¹
  obtain ⟨a, b, hac, hbc, has, hbs, hape, hbpe, han, hbn, hi, hl, hh⟩ := key N
  have hNd : min ((N : ℝ) * δ) 1 = 1 := min_eq_right <| by
    have := mul_le_mul_of_nonneg_right hN hδ.le
    rwa [inv_mul_cancel₀ hδ.ne'] at this
  have norm : ∀ (f : ℝ × ℝ → E),
      (∀ t u, ⟪x (t, c N u), f (t, u)⟫ = 0 ∧ ⟪y (t, c N u), f (t, u)⟫ = 0) →
      ∀ p, ⟪x p, f p⟫ = 0 ∧ ⟪y p, f p⟫ = 0 := by
    rintro f hf ⟨t, u⟩
    obtain ⟨h1, h2⟩ := hf t u
    simp only [c, clamp, hNd] at h1 h2
    rcases le_total u 0 with hu | hu
    · rw [max_eq_left ((min_le_left _ _).trans hu)] at h1 h2
      exact hlow t u _ hu h1 h2
    rcases le_total u 1 with hu' | hu'
    · rw [min_eq_left hu', max_eq_right hu] at h1 h2
      exact ⟨h1, h2⟩
    · rw [min_eq_right hu', max_eq_right zero_le_one] at h1 h2
      exact hhigh t u _ hu' h1 h2
  exact ⟨a, b, hac, hbc, has, hbs, hape, hbpe, norm a han, norm b hbn, hi, hl, hh⟩

end PairPerp
