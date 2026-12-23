/-
The figure-eight curve with its crossing smoothed: two loops.
-/
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneNested
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The figure-eight curve smoothed at its crossing

* `Diagram.KinkSmoothing.twoLoops`: two disjoint loops that agree with the figure-eight curve
  outside the disc of radius `√3 / 2` about its crossing.
* `Diagram.KinkSmoothing.loopsWithCircle`: the same with a small circle between the loops.
-/

noncomputable section

namespace Diagram

namespace KinkSmoothing

open scoped ContDiff

open Set PlaneDiagram

variable {m : ℕ}

/-- A crossingless diagram from disjoint closed curves. -/
def ofDisjoint (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 2)) (hc : ∀ i, ContDiff ℝ ∞ (γ i))
    (hp : ∀ i, Function.Periodic (γ i) (2 * Real.pi)) (hd : ∀ i t, deriv (γ i) t ≠ 0)
    (hinj : ∀ i j s t, γ i s = γ j t → SameParam i j s t) : PlaneDiagram m where
  toFun := γ
  contDiff' := hc
  periodic' := hp
  deriv_ne_zero' := hd
  transversal' i j s t h hne := absurd (hinj i j s t h) hne
  no_triple' i j _ s t _ h _ := Or.inl (hinj i j s t h)
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' i j s t h hne := absurd (hinj i j s t h) hne

/-- A diagram of disjoint curves has no crossing. -/
theorem crossings_ofDisjoint (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 2))
    (hc : ∀ i, ContDiff ℝ ∞ (γ i)) (hp : ∀ i, Function.Periodic (γ i) (2 * Real.pi))
    (hd : ∀ i t, deriv (γ i) t ≠ 0) (hinj : ∀ i j s t, γ i s = γ j t → SameParam i j s t) :
    (ofDisjoint γ hc hp hd hinj).crossings = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨i, j, s, t, h1, h2, hne⟩
  exact hne (hinj i j s t (h1.trans h2.symm))

/-- The height `(1 - cos u) / 2`, the square of `sin (u / 2)`. -/
def halfSq (u : ℝ) : ℝ := (1 - Real.cos u) / 2

/-- The square of the first coordinate of the two loops: the height pushed away from `0`. -/
def loopSq (u : ℝ) : ℝ := halfSq u + 1 / 8 * Real.smoothTransition (1 - 4 * halfSq u)

/-- The height is nonnegative. -/
theorem halfSq_nonneg (u : ℝ) : 0 ≤ halfSq u := by
  unfold halfSq
  linarith [Real.cos_le_one u]

/-- From height `1 / 4` on, the loops are the figure-eight curve. -/
theorem loopSq_of_le {u : ℝ} (h : 1 / 4 ≤ halfSq u) : loopSq u = halfSq u := by
  rw [loopSq, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- The height is pushed upwards. -/
theorem halfSq_le_loopSq (u : ℝ) : halfSq u ≤ loopSq u := by
  have := Real.smoothTransition.nonneg (1 - 4 * halfSq u)
  unfold loopSq
  linarith

/-- The height is pushed by at most `1 / 8`. -/
theorem loopSq_le (u : ℝ) : loopSq u ≤ halfSq u + 1 / 8 := by
  have := Real.smoothTransition.le_one (1 - 4 * halfSq u)
  unfold loopSq
  linarith

/-- The pushed height is positive. -/
theorem loopSq_pos (u : ℝ) : 0 < loopSq u := by
  rcases (halfSq_nonneg u).eq_or_lt with h | h
  · rw [loopSq, ← h, Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  · linarith [halfSq_le_loopSq u]

/-- The pushed height is smooth. -/
theorem contDiff_loopSq : ContDiff ℝ ∞ loopSq := by
  have h : ContDiff ℝ ∞ halfSq := (contDiff_const.sub Real.contDiff_cos).div_const 2
  exact h.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul h))))

/-- The side of the vertical axis on which each loop lies. -/
def loopSide (i : Fin 2) : ℝ := ![1, -1] i

/-- The side is `1` or `-1`. -/
theorem loopSide_sq (i : Fin 2) : loopSide i ^ 2 = 1 := by
  fin_cases i <;> simp [loopSide]

/-- The two loops: the figure-eight curve smoothed at its crossing. -/
def loopCurve (i : Fin 2) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[loopSide i * √(loopSq u), Real.sin u / 2]

/-- The first coordinate of a loop. -/
theorem loopCurve_apply_zero (i : Fin 2) (u : ℝ) :
    loopCurve i u 0 = loopSide i * √(loopSq u) := rfl

/-- The second coordinate of a loop. -/
theorem loopCurve_apply_one (i : Fin 2) (u : ℝ) : loopCurve i u 1 = Real.sin u / 2 := rfl

/-- The loops are smooth. -/
theorem contDiff_loopCurve (i : Fin 2) : ContDiff ℝ ∞ (loopCurve i) := by
  rw [contDiff_euclidean]
  intro c
  fin_cases c
  · exact contDiff_const.mul (contDiff_loopSq.sqrt fun u => (loopSq_pos u).ne')
  · exact Real.contDiff_sin.div_const 2

/-- The loops are closed. -/
theorem periodic_loopCurve (i : Fin 2) : Function.Periodic (loopCurve i) (2 * Real.pi) := by
  intro u
  simp only [loopCurve, loopSq, halfSq, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The loops are immersed. -/
theorem deriv_loopCurve_ne_zero (i : Fin 2) (u : ℝ) : deriv (loopCurve i) u ≠ 0 := by
  intro h0
  have hd := ((contDiff_loopCurve i).differentiable (by simp) u).hasDerivAt
  rw [h0, Knot.hasDerivAt_euclidean_iff] at hd
  have h1 : HasDerivAt (fun x => Real.sin x / 2) 0 u := hd 1
  have hc : Real.cos u = 0 := by
    have := h1.unique ((Real.hasDerivAt_sin u).div_const 2)
    linarith
  have hh : halfSq u = 1 / 2 := by rw [halfSq, hc]; norm_num
  have hev : loopSq =ᶠ[nhds u] halfSq := by
    have hcont : Continuous halfSq := (continuous_const.sub Real.continuous_cos).div_const 2
    filter_upwards [hcont.continuousAt.eventually_mem
      (Ioi_mem_nhds (show (1 : ℝ) / 4 < halfSq u by rw [hh]; norm_num))] with x hx
    exact loopSq_of_le (le_of_lt hx)
  have h2 : HasDerivAt halfSq (Real.sin u / 2) u := by
    have h := ((Real.hasDerivAt_cos u).const_sub 1).div_const 2
    rwa [neg_neg] at h
  have h3 : HasDerivAt (fun x => loopSide i * √(loopSq x))
      (loopSide i * (Real.sin u / 2 / (2 * √(loopSq u)))) u :=
    ((h2.congr_of_eventuallyEq hev).sqrt (loopSq_pos u).ne').const_mul _
  have h4 := h3.unique (hd 0)
  have hs : Real.sin u ≠ 0 := by
    intro hs
    have := Real.sin_sq_add_cos_sq u
    rw [hs, hc] at this
    norm_num at this
  have hsq : √(loopSq u) ≠ 0 := (Real.sqrt_pos.2 (loopSq_pos u)).ne'
  have hside : loopSide i ≠ 0 := fun h => by simpa [h] using loopSide_sq i
  simp [hs, hsq, hside] at h4

/-- The two loops are simple and disjoint. -/
theorem sameParam_of_loopCurve_eq {i j : Fin 2} {s t : ℝ} (h : loopCurve i s = loopCurve j t) :
    SameParam i j s t := by
  have hx : loopSide i * √(loopSq s) = loopSide j * √(loopSq t) :=
    congrFun (congrArg WithLp.ofLp h) 0
  have hy : Real.sin s / 2 = Real.sin t / 2 := congrFun (congrArg WithLp.ofLp h) 1
  have p1 := Real.sqrt_pos.2 (loopSq_pos s)
  have p2 := Real.sqrt_pos.2 (loopSq_pos t)
  have hij : i = j := by
    fin_cases i <;> fin_cases j <;> simp [loopSide] at hx ⊢ <;> linarith
  subst hij
  have hside : loopSide i ≠ 0 := fun h => by simpa [h] using loopSide_sq i
  have hg : loopSq s = loopSq t := by
    rwa [mul_right_inj' hside, Real.sqrt_inj (loopSq_pos s).le (loopSq_pos t).le] at hx
  have hsin : Real.sin s = Real.sin t := by linarith
  refine ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ hsin⟩
  have hsq : Real.cos s ^ 2 = Real.cos t ^ 2 := by
    rw [Real.cos_sq', Real.cos_sq', hsin]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
  · exact e
  · by_contra hne
    have hsum : halfSq s + halfSq t = 1 := by unfold halfSq; linarith
    have hdiff : halfSq s ≠ halfSq t := fun he => hne (by unfold halfSq at he; linarith)
    rcases lt_or_gt_of_ne hdiff with hlt | hlt
    · rw [loopSq_of_le (u := t) (by linarith)] at hg
      rcases le_total (1 / 4) (halfSq s) with h4 | h4
      · rw [loopSq_of_le h4] at hg; linarith
      · linarith [loopSq_le s]
    · rw [loopSq_of_le (u := s) (by linarith)] at hg
      rcases le_total (1 / 4) (halfSq t) with h4 | h4
      · rw [loopSq_of_le h4] at hg; linarith
      · linarith [loopSq_le t]

/-- The figure-eight curve smoothed at its crossing, as a diagram with two components. -/
def twoLoops : PlaneDiagram 2 :=
  ofDisjoint loopCurve contDiff_loopCurve periodic_loopCurve deriv_loopCurve_ne_zero
    fun _ _ _ _ h => sameParam_of_loopCurve_eq h

/-- The curves of `twoLoops` are the loops. -/
theorem twoLoops_apply (i : Fin 2) (u : ℝ) : twoLoops i u = loopCurve i u := rfl

/-- The squared distance of a point of a loop from the crossing. -/
theorem norm_sq_loopCurve (i : Fin 2) (u : ℝ) :
    ‖loopCurve i u‖ ^ 2 = loopSq u + halfSq u * (1 - halfSq u) := by
  rw [plane_norm_sq, loopCurve_apply_zero, loopCurve_apply_one, mul_pow, loopSide_sq, one_mul,
    Real.sq_sqrt (loopSq_pos u).le, div_pow, Real.sin_sq]
  unfold halfSq
  ring

/-- A loop is inside the disc exactly up to height `1 / 2`. -/
theorem norm_sq_loopCurve_le_iff (i : Fin 2) (u : ℝ) :
    (‖loopCurve i u‖ ^ 2 ≤ 3 / 4 ↔ halfSq u ≤ 1 / 2) ∧
      (‖loopCurve i u‖ ^ 2 < 3 / 4 ↔ halfSq u < 1 / 2) := by
  have h0 := halfSq_nonneg u
  have h1 : halfSq u ≤ 1 := by unfold halfSq; linarith [Real.neg_one_le_cos u]
  rw [norm_sq_loopCurve]
  rcases le_total (1 / 4) (halfSq u) with h4 | h4
  · rw [loopSq_of_le h4]
    exact ⟨⟨fun _ => by nlinarith, fun _ => by nlinarith⟩,
      ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩⟩
  · have := loopSq_le u
    exact ⟨⟨fun _ => by linarith, fun _ => by nlinarith⟩,
      ⟨fun _ => by linarith, fun _ => by nlinarith⟩⟩

/-- The squared distance of a point of the figure-eight curve from its crossing. -/
theorem norm_sq_kinkCurve (t : ℝ) :
    ‖kinkCurve t‖ ^ 2 = Real.sin t ^ 2 * (2 - Real.sin t ^ 2) := by
  rw [plane_norm_sq, kinkCurve_apply_zero, kinkCurve_apply_one, mul_pow, Real.cos_sq']
  ring

/-- The radius of the disc about the crossing of the figure-eight curve. -/
def discRadius : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ => √(3 / 4)

/-- The disc about the crossing. -/
theorem mem_closedBall_iff (x p : EuclideanSpace ℝ (Fin 2)) (hp : p = 0) :
    (x ∈ Metric.closedBall p (discRadius p) ↔ ‖x‖ ^ 2 ≤ 3 / 4) ∧
      (x ∈ Metric.ball p (discRadius p) ↔ ‖x‖ ^ 2 < 3 / 4) := by
  subst hp
  rw [mem_closedBall_zero_iff, mem_ball_zero_iff, discRadius]
  exact ⟨(Real.le_sqrt (norm_nonneg x) (by norm_num)), Real.lt_sqrt (norm_nonneg x)⟩

/-- The parameters with nonnegative, and with positive, cosine. -/
theorem cos_nonneg_pos_iff (x : ℝ) :
    (0 ≤ Real.cos x ↔
        ∃ n : ℤ, x + n * (2 * Real.pi) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (0 < Real.cos x ↔
        ∃ n : ℤ, x + n * (2 * Real.pi) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x (-(Real.pi / 2))
  rw [zsmul_eq_mul] at hn
  constructor
  · refine ⟨fun h => ⟨n, hn.1, ?_⟩, fun ⟨n', h⟩ => ?_⟩
    · by_contra hlt
      have := Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.1 hlt) (by linarith [hn.2])
      rw [Real.cos_add_int_mul_two_pi] at this
      linarith
    · rw [← Real.cos_add_int_mul_two_pi x n']
      exact Real.cos_nonneg_of_mem_Icc h
  · refine ⟨fun h => ⟨n, lt_of_le_of_ne hn.1 fun he => ?_, ?_⟩, fun ⟨n', h'⟩ => ?_⟩
    · rw [← Real.cos_add_int_mul_two_pi x n, ← he] at h
      simp at h
    · by_contra hlt
      have h2 := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hlt) (by linarith [hn.2])
      rw [Real.cos_add_int_mul_two_pi] at h2
      linarith
    · rw [← Real.cos_add_int_mul_two_pi x n']
      exact Real.cos_pos_of_mem_Ioo h'

/-- A shift of the double angle by full turns is a shift of the angle by half turns. -/
theorem exists_half_shift {p : ℝ → Prop} (u : ℝ) :
    (∃ n : ℤ, p (2 * u + n * (2 * Real.pi))) ↔
      (∃ n : ℤ, p (2 * (u + n * (2 * Real.pi)))) ∨
        ∃ n : ℤ, p (2 * (u - Real.pi + n * (2 * Real.pi))) := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' n
    · exact Or.inl ⟨l, by convert hn using 2; push_cast; ring⟩
    · exact Or.inr ⟨l + 1, by convert hn using 2; push_cast; ring⟩
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact ⟨2 * n, by convert hn using 2; push_cast; ring⟩
    · exact ⟨2 * n - 1, by convert hn using 2; push_cast; ring⟩

/-- The two loops and a small circle about the crossing. -/
def loopsWithCircle (i : Fin 3) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  ![loopCurve 0, loopCurve 1, fun u => (1 / 8 : ℝ) • roundCurve u] i

/-- The loops keep off the small circle. -/
theorem norm_loopCurve_ne (i : Fin 2) (u : ℝ) : ‖loopCurve i u‖ ≠ 1 / 8 := by
  intro h
  have h2 := norm_sq_loopCurve i u
  rw [h] at h2
  have h0 := halfSq_nonneg u
  have h1 : halfSq u ≤ 1 := by unfold halfSq; linarith [Real.neg_one_le_cos u]
  have := halfSq_le_loopSq u
  rcases le_or_gt (halfSq u) (1 / 8) with h3 | h3
  · have h4 : 1 / 2 ≤ 1 - 4 * halfSq u := by linarith
    have h5 : loopSq u ≤ 1 / 64 := by nlinarith
    have h6 : Real.smoothTransition (1 - 4 * halfSq u) ≤ 1 / 4 := by
      unfold loopSq at h5; linarith
    have h7 : (1 / 2 : ℝ) ≤ Real.smoothTransition (1 - 4 * halfSq u) := by
      unfold Real.smoothTransition
      rw [le_div_iff₀ (Real.smoothTransition.pos_denom _)]
      have hmono : expNegInvGlue (1 - (1 - 4 * halfSq u)) ≤ expNegInvGlue (1 - 4 * halfSq u) := by
        rcases le_or_gt (1 - (1 - 4 * halfSq u)) 0 with h8 | h8
        · rw [expNegInvGlue.zero_of_nonpos h8]; exact expNegInvGlue.nonneg _
        · rw [expNegInvGlue, expNegInvGlue, if_neg (not_le.2 h8), if_neg (by linarith)]
          exact Real.exp_le_exp.2 (neg_le_neg (inv_anti₀ h8 (by linarith)))
      linarith
    linarith
  · nlinarith

/-- The two loops and the small circle are simple and disjoint. -/
theorem sameParam_of_loopsWithCircle_eq {i j : Fin 3} {s t : ℝ}
    (h : loopsWithCircle i s = loopsWithCircle j t) : SameParam i j s t := by
  have hn : ∀ u, ‖(1 / 8 : ℝ) • roundCurve u‖ = 1 / 8 := fun u => by
    rw [norm_smul, norm_roundCurve]; norm_num
  have key : ∀ {i' j' : Fin 2}, loopCurve i' s = loopCurve j' t → i' = j' ∧
      ∃ n : ℤ, s - t = n * (2 * Real.pi) := fun h => sameParam_of_loopCurve_eq h
  fin_cases i <;> fin_cases j <;> simp only [loopsWithCircle] at h
  · exact ⟨rfl, (key h).2⟩
  · exact absurd (key h).1 (by decide)
  · exact absurd ((congrArg norm h).trans (hn t)) (norm_loopCurve_ne 0 s)
  · exact absurd (key h).1 (by decide)
  · exact ⟨rfl, (key h).2⟩
  · exact absurd ((congrArg norm h).trans (hn t)) (norm_loopCurve_ne 1 s)
  · exact absurd ((congrArg norm h).symm.trans (hn s)) (norm_loopCurve_ne 0 t)
  · exact absurd ((congrArg norm h).symm.trans (hn s)) (norm_loopCurve_ne 1 t)
  · exact ⟨rfl, roundCurve_injective (smul_right_injective _ (by norm_num) h)⟩

/-- The two loops and the small circle are the curves of a diagram without crossings. -/
theorem exists_loopsWithCircle : ∃ S : PlaneDiagram 3, ∀ i, S i = loopsWithCircle i := by
  refine ⟨ofDisjoint loopsWithCircle (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun _ _ _ _ h => sameParam_of_loopsWithCircle_eq h), fun _ => rfl⟩
  · fin_cases i
    · exact contDiff_loopCurve 0
    · exact contDiff_loopCurve 1
    · exact contDiff_roundCurve.const_smul (1 / 8 : ℝ)
  · fin_cases i
    · exact periodic_loopCurve 0
    · exact periodic_loopCurve 1
    · exact fun u => congrArg ((1 / 8 : ℝ) • ·) (periodic_roundCurve u)
  · fin_cases i
    · exact deriv_loopCurve_ne_zero 0
    · exact deriv_loopCurve_ne_zero 1
    · intro u
      have hd : HasDerivAt (fun x => (1 / 8 : ℝ) • roundCurve x) _ u :=
        (hasDerivAt_roundCurve u).const_smul (1 / 8 : ℝ)
      show deriv (fun x => (1 / 8 : ℝ) • roundCurve x) u ≠ 0
      rw [hd.deriv, ← (hasDerivAt_roundCurve u).deriv]
      exact smul_ne_zero (by norm_num) (deriv_roundCurve_ne_zero u)

/-- The disc about the crossing meets the figure-eight diagram in two disjoint arcs, about the
parameters `0` and `π`. -/
theorem kinkPlane_arcs_disjoint_meetsDisc :
    (∀ l u, OnArc (0 : Fin 1) (-(Real.pi / 4)) (Real.pi / 4) l u →
      ¬ OnArc 0 (3 * Real.pi / 4) (5 * Real.pi / 4) l u) ∧
    Example.kinkPlane.MeetsDisc 0 (discRadius 0)
      (fun l u => OnArc 0 (-(Real.pi / 4)) (Real.pi / 4) l u ∨
        OnArc 0 (3 * Real.pi / 4) (5 * Real.pi / 4) l u)
      (fun l u => InArc 0 (-(Real.pi / 4)) (Real.pi / 4) l u ∨
        InArc 0 (3 * Real.pi / 4) (5 * Real.pi / 4) l u) := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · rintro l u ⟨-, n, h1, h2⟩ ⟨-, n', h1', h2'⟩
    have hd : ((n' - n : ℤ) : ℝ) * (2 * Real.pi) =
        (n' : ℝ) * (2 * Real.pi) - n * (2 * Real.pi) := by push_cast; ring
    rcases lt_or_ge 0 (n' - n) with hh | hh
    · have : (1 : ℝ) ≤ ((n' - n : ℤ) : ℝ) := by exact_mod_cast hh
      nlinarith
    · have : ((n' - n : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hh
      nlinarith
  · intro l u
    rw [(mem_closedBall_iff _ _ rfl).1, Example.kinkPlane_apply, norm_sq_kinkCurve]
    have key : Real.sin u ^ 2 * (2 - Real.sin u ^ 2) ≤ 3 / 4 ↔ 0 ≤ Real.cos (2 * u) := by
      rw [Real.cos_two_mul, Real.cos_sq']
      have := Real.sin_sq_le_one u
      constructor <;> intro <;> nlinarith
    rw [key, (cos_nonneg_pos_iff _).1, exists_half_shift (p := fun x => x ∈ Icc _ _) u]
    refine or_congr ?_ ?_
    · refine ⟨fun ⟨n, h⟩ => ⟨Subsingleton.elim l 0, n, ?_, ?_⟩,
        fun ⟨_, n, h⟩ => ⟨n, ?_, ?_⟩⟩ <;> linarith [h.1, h.2]
    · refine ⟨fun ⟨n, h⟩ => ⟨Subsingleton.elim l 0, n, ?_, ?_⟩,
        fun ⟨_, n, h⟩ => ⟨n, ?_, ?_⟩⟩ <;> linarith [h.1, h.2]
  · intro l u
    rw [(mem_closedBall_iff _ _ rfl).2, Example.kinkPlane_apply, norm_sq_kinkCurve]
    have key : Real.sin u ^ 2 * (2 - Real.sin u ^ 2) < 3 / 4 ↔ 0 < Real.cos (2 * u) := by
      rw [Real.cos_two_mul, Real.cos_sq']
      have := Real.sin_sq_le_one u
      constructor <;> intro <;> nlinarith
    rw [key, (cos_nonneg_pos_iff _).2, exists_half_shift (p := fun x => x ∈ Ioo _ _) u]
    refine or_congr ?_ ?_
    · refine ⟨fun ⟨n, h⟩ => ⟨Subsingleton.elim l 0, n, ?_, ?_⟩,
        fun ⟨_, n, h⟩ => ⟨n, ?_, ?_⟩⟩ <;> linarith [h.1, h.2]
    · refine ⟨fun ⟨n, h⟩ => ⟨Subsingleton.elim l 0, n, ?_, ?_⟩,
        fun ⟨_, n, h⟩ => ⟨n, ?_, ?_⟩⟩ <;> linarith [h.1, h.2]

/-- The disc about the crossing meets the two loops in one arc of each. -/
theorem twoLoops_meetsDisc :
    twoLoops.MeetsDisc 0 (discRadius 0)
      (fun l u => OnArc 0 (-(Real.pi / 2)) (Real.pi / 2) l u ∨
        OnArc 1 (-(Real.pi / 2)) (Real.pi / 2) l u)
      (fun l u => InArc 0 (-(Real.pi / 2)) (Real.pi / 2) l u ∨
        InArc 1 (-(Real.pi / 2)) (Real.pi / 2) l u) := by
  have hone : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide
  refine ⟨?_, ?_⟩
  · intro l u
    have key : halfSq u ≤ 1 / 2 ↔ 0 ≤ Real.cos u := by
      unfold halfSq; constructor <;> intro <;> linarith
    rw [(mem_closedBall_iff _ _ rfl).1, twoLoops_apply, (norm_sq_loopCurve_le_iff l u).1, key,
      (cos_nonneg_pos_iff u).1]
    exact ⟨fun h => (hone l).imp (⟨·, h⟩) (⟨·, h⟩), fun h => h.elim And.right And.right⟩
  · intro l u
    have key : halfSq u < 1 / 2 ↔ 0 < Real.cos u := by
      unfold halfSq; constructor <;> intro <;> linarith
    rw [(mem_closedBall_iff _ _ rfl).2, twoLoops_apply, (norm_sq_loopCurve_le_iff l u).2, key,
      (cos_nonneg_pos_iff u).2]
    exact ⟨fun h => (hone l).imp (⟨·, h⟩) (⟨·, h⟩), fun h => h.elim And.right And.right⟩

/-- Outside the disc the loops run along the figure-eight curve, in its direction. -/
theorem exists_kinkCurve_eq_loopCurve (i : Fin 2) (u : ℝ)
    (hu' : loopCurve i u ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (discRadius 0)) :
    ∃ t, kinkCurve t = loopCurve i u ∧
      deriv kinkCurve t = (2 : ℝ) • deriv (loopCurve i) u := by
  rw [(mem_closedBall_iff _ _ rfl).2, (norm_sq_loopCurve_le_iff i u).2,
    not_lt] at hu'
  have hs2 : Real.sin (u / 2) ^ 2 = halfSq u := by
    rw [halfSq, Real.sin_sq_eq_half_sub]
    ring_nf
  obtain ⟨t, ⟨n, hn⟩, hpos⟩ : ∃ t, (∃ n : ℤ, 2 * t = u + n * (2 * Real.pi)) ∧
      0 < loopSide i * Real.sin t := by
    have hne : loopSide i * Real.sin (u / 2) ≠ 0 := by
      intro h
      have := congrArg (· ^ 2) h
      simp only [mul_pow, loopSide_sq, one_mul, hs2] at this
      norm_num at this
      linarith
    rcases hne.lt_or_gt with h | h
    · exact ⟨u / 2 + Real.pi, ⟨1, by push_cast; ring⟩, by rw [Real.sin_add_pi]; linarith⟩
    · exact ⟨u / 2, ⟨0, by push_cast; ring⟩, h⟩
  have hper : loopCurve i (2 * t) = loopCurve i u := by
    rw [hn]; exact (periodic_loopCurve i).int_mul n u
  have hsq : halfSq (2 * t) = Real.sin t ^ 2 := by
    rw [halfSq, Real.cos_two_mul, Real.cos_sq']; ring
  have hev : kinkCurve =ᶠ[nhds t] fun x => loopCurve i (2 * x) := by
    have c1 : Continuous fun x => loopSide i * Real.sin x := by fun_prop
    have c2 : Continuous fun x => Real.sin x ^ 2 := by fun_prop
    have hmem : (1 : ℝ) / 4 < Real.sin t ^ 2 := by
      rw [← hsq, hn, halfSq, Real.cos_add_int_mul_two_pi]
      unfold halfSq at hu'
      linarith
    filter_upwards [c1.continuousAt.eventually_mem (Ioi_mem_nhds hpos),
      c2.continuousAt.eventually_mem (Ioi_mem_nhds hmem)] with x hx hx2
    have hh : halfSq (2 * x) = Real.sin x ^ 2 := by
      rw [halfSq, Real.cos_two_mul, Real.cos_sq']; ring
    have hroot : √(loopSq (2 * x)) = loopSide i * Real.sin x := by
      rw [loopSq_of_le (by rw [hh]; exact le_of_lt hx2), hh,
        Real.sqrt_eq_iff_eq_sq (sq_nonneg _) (le_of_lt hx), mul_pow, loopSide_sq, one_mul]
    ext c
    fin_cases c
    · show Real.sin x = loopSide i * √(loopSq (2 * x))
      rw [hroot, ← mul_assoc, ← sq, loopSide_sq, one_mul]
    · show Real.sin x * Real.cos x = Real.sin (2 * x) / 2
      rw [Real.sin_two_mul]; ring
  refine ⟨t, ?_, ?_⟩
  · exact (hev.eq_of_nhds).trans hper
  · have h2 : HasDerivAt (fun x => loopCurve i (2 * x))
        ((2 : ℝ) • deriv (loopCurve i) (2 * t)) t := by
      have h := ((contDiff_loopCurve i).differentiable (by simp) (2 * t)).hasDerivAt.scomp t
        (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))
      exact h
    have hder : deriv (loopCurve i) (2 * t) = deriv (loopCurve i) u := by
      rw [hn]
      have := deriv_comp_add_const (loopCurve i) (n * (2 * Real.pi)) u
      rw [← this]
      congr 1
      funext x
      exact (periodic_loopCurve i).int_mul n x
    rw [hev.deriv_eq, h2.deriv, hder]

/-- Outside the disc the figure-eight curve runs along the loops. -/
theorem exists_loopCurve_eq_kinkCurve (u : ℝ)
    (hu' : kinkCurve u ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (discRadius 0)) :
    ∃ i : Fin 2, loopCurve i (2 * u) = kinkCurve u := by
  rw [(mem_closedBall_iff _ _ rfl).2, norm_sq_kinkCurve,
    not_lt] at hu'
  have h1 := Real.sin_sq_le_one u
  have hh : halfSq (2 * u) = Real.sin u ^ 2 := by
    rw [halfSq, Real.cos_two_mul, Real.cos_sq']; ring
  have hq : 1 / 2 ≤ Real.sin u ^ 2 := by nlinarith
  refine ⟨if 0 ≤ Real.sin u then 0 else 1, ?_⟩
  have hg : loopSq (2 * u) = Real.sin u ^ 2 := by
    rw [loopSq_of_le (by rw [hh]; linarith), hh]
  ext c
  fin_cases c
  · show loopSide _ * √(loopSq (2 * u)) = Real.sin u
    rw [hg, Real.sqrt_sq_eq_abs]
    split_ifs with hs
    · simp [loopSide, abs_of_nonneg hs]
    · simp [loopSide, abs_of_neg (not_le.1 hs)]
  · show Real.sin (2 * u) / 2 = Real.sin u * Real.cos u
    rw [Real.sin_two_mul]; ring


end KinkSmoothing

end Diagram

end
