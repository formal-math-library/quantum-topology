/-
Polygonal curves with one double point, and their two resolutions.
-/
import Canon.Lemmas.Checks.LinkHomotopyMoves.PolygonLink

/-!
# One double point

A family of closed polygons has a single double point, at which a component crosses itself along
two straight lines.  Every displacement that leaves the plane of these lines removes the double
point as soon as it is small.

## Main definitions and results

* `Checks.LinkHomotopyMoves.HasCrossing`
* `Checks.LinkHomotopyMoves.HasCrossing.eventually_areDisjointCircles`
-/

open Set Filter Real
open scoped Topology NNReal

namespace Checks.LinkHomotopyMoves

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The only double point of the curves `γ` is a point where the component `i` crosses itself, at
the parameters `s` and `t`, along straight lines with the velocities `a` and `b`. -/
structure HasCrossing (γ : ι → ℝ → E) (i : ι) (s t : ℝ) (a b : E) : Prop where
  eq : γ i s = γ i t
  ne : ∀ k : ℤ, s - t ≠ k * (2 * π)
  only : ∀ j j' x y, γ j x = γ j' y → (j = j' ∧ ∃ k : ℤ, x - y = k * (2 * π)) ∨
    (j = i ∧ j' = i ∧ ∃ k l : ℤ, (x = s + k * (2 * π) ∧ y = t + l * (2 * π)) ∨
      (x = t + k * (2 * π) ∧ y = s + l * (2 * π)))
  left : ∀ᶠ p in 𝓝 (0 : ℝ), γ i (s + p) = γ i s + p • a
  right : ∀ᶠ p in 𝓝 (0 : ℝ), γ i (t + p) = γ i t + p • b

/-- A number that is no multiple of the period has a positive distance from all of them. -/
theorem exists_pos_le_abs_sub {x : ℝ} (hx : ∀ k : ℤ, x ≠ k * (2 * π)) :
    ∃ d > 0, ∀ k : ℤ, d ≤ |x - k * (2 * π)| := by
  have hpi := Real.two_pi_pos
  have hscale : ∀ k : ℤ, |x - k * (2 * π)| = |x / (2 * π) - k| * (2 * π) := fun k => by
    rw [← abs_of_pos hpi, ← abs_mul, abs_of_pos hpi, sub_mul, div_mul_cancel₀ _ hpi.ne']
  refine ⟨|x - round (x / (2 * π)) * (2 * π)|, abs_pos.2 (sub_ne_zero.2 (hx _)), fun k => ?_⟩
  rw [hscale, hscale]
  exact mul_le_mul_of_nonneg_right (round_le _ _) hpi.le

/-- Near a parameter a polygonal curve moves at most with a fixed speed. -/
theorem ArePolygons.exists_speed {G : ι → ℝ → F} (hG : ArePolygons G) (i : ι) (θ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ p in 𝓝 (0 : ℝ), ‖G i (θ + p) - G i θ‖ ≤ C * |p| := by
  obtain ⟨a, b, h⟩ := hG.rays i θ
  obtain ⟨ε, hε, h⟩ := exists_forall_of_eventually h
  refine ⟨‖a‖ + ‖b‖, by positivity, Metric.eventually_nhds_iff.2 ⟨ε, hε, fun p hp => ?_⟩⟩
  rw [Real.dist_eq, sub_zero] at hp
  rcases le_total 0 p with h0 | h0
  · rw [abs_of_nonneg h0] at hp ⊢
    rw [(h p h0 hp).1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg b]) h0
  · rw [abs_of_nonpos h0] at hp ⊢
    have := (h (-p) (by linarith) hp).2
    rw [sub_neg_eq_add] at this
    rw [this, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg a]) (by linarith)

namespace HasCrossing

variable {γ G W : ι → ℝ → E} {i : ι} {s t : ℝ} {a b : E}

/-- The two strands of a crossing may be exchanged. -/
theorem symm (h : HasCrossing γ i s t a b) : HasCrossing γ i t s b a where
  eq := h.eq.symm
  ne k hk := h.ne (-k) (by push_cast; linarith)
  only j j' x y e := by
    rcases h.only j j' x y e with h1 | ⟨h1, h2, k, l, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2, k, l, h3.symm⟩
  left := h.right
  right := h.left

/-- There are no double points near a single parameter. -/
theorem exists_injective (h : HasCrossing γ i s t a b) (j : ι) (θ : ℝ) :
    ∃ ε > 0, ∀ x y, |x - θ| < ε → |y - θ| < ε → γ j x = γ j y → x = y := by
  obtain ⟨d, hd, hmin⟩ := exists_pos_le_abs_sub h.ne
  refine ⟨min π (d / 2), by positivity, fun x y hx hy e => ?_⟩
  have hxy : |x - y| < 2 * min π (d / 2) := by
    rw [abs_lt] at *
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have h1 := min_le_left π (d / 2)
  have h2 := min_le_right π (d / 2)
  rcases h.only j j x y e with ⟨-, k, hk⟩ | ⟨-, -, k, l, ⟨hx', hy'⟩ | ⟨hx', hy'⟩⟩
  · exact eq_of_sub_eq_int_mul hk (by linarith)
  · have := hmin (l - k)
    rw [hx', hy'] at hxy
    push_cast at this
    rw [show s - t - ((l : ℝ) - k) * (2 * π) = s + k * (2 * π) - (t + l * (2 * π)) by ring] at this
    linarith
  · have := hmin (k - l)
    rw [hx', hy', abs_sub_comm] at hxy
    push_cast at this
    rw [show s - t - ((k : ℝ) - l) * (2 * π) = s + l * (2 * π) - (t + k * (2 * π)) by ring] at this
    linarith

/-- A displacement out of the plane of the crossing separates the two strands near it. -/
theorem eventually_ne (h : HasCrossing γ i s t a b) (hG : ArePolygons G) (hW : ArePolygons W)
    (hWst : W i s = W i t) (hli : LinearIndependent ℝ ![a, b, G i s - G i t]) :
    ∃ ε > 0, ∀ᶠ τ in 𝓝[≠] (0 : ℝ), ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p q, |p| < ε → |q| < ε →
      γ i (s + p) + τ • (G i (s + p) + σ • W i (s + p)) ≠
        γ i (t + q) + τ • (G i (t + q) + σ • W i (t + q)) := by
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith
    (Fintype.linearCombination ℝ ![a, b, G i s - G i t])
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hli))
  have hK' : ∀ x y z : ℝ, |x| ≤ K * ‖x • a + y • b + z • (G i s - G i t)‖ ∧
      |y| ≤ K * ‖x • a + y • b + z • (G i s - G i t)‖ ∧
      |z| ≤ K * ‖x • a + y • b + z • (G i s - G i t)‖ := fun x y z => by
    have h1 := hK.le_mul_dist ![x, y, z] 0
    rw [dist_zero_right, map_zero, dist_zero_right, Fintype.linearCombination_apply,
      Fin.sum_univ_three] at h1
    exact ⟨(norm_le_pi_norm ![x, y, z] 0).trans h1, (norm_le_pi_norm ![x, y, z] 1).trans h1,
      (norm_le_pi_norm ![x, y, z] 2).trans h1⟩
  obtain ⟨C₁, hC₁, e₁⟩ := hG.exists_speed i s
  obtain ⟨C₂, hC₂, e₂⟩ := hG.exists_speed i t
  obtain ⟨C₃, hC₃, e₃⟩ := hW.exists_speed i s
  obtain ⟨C₄, hC₄, e₄⟩ := hW.exists_speed i t
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.1
    ((((h.left.and h.right).and (e₁.and e₂)).and (e₃.and e₄)))
  have hKn := K.coe_nonneg
  refine ⟨ε, hε, ?_⟩
  have hsmall : ∀ᶠ τ in 𝓝 (0 : ℝ), |τ| * (K * (C₁ + C₂ + C₃ + C₄)) < 1 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hsmall, self_mem_nhdsWithin] with τ hτ hτ0
  intro σ hσ p q hp hq e
  obtain ⟨⟨⟨p1, -⟩, p2, -⟩, p3, -⟩ := he (y := p) (by rwa [Real.dist_eq, sub_zero])
  obtain ⟨⟨⟨-, q1⟩, -, q2⟩, -, q3⟩ := he (y := q) (by rwa [Real.dist_eq, sub_zero])
  obtain ⟨k1, k2, k3⟩ := hK' p (-q) τ
  -- the error of the linear approximation
  have herr : p • a + (-q) • b + τ • (G i s - G i t) =
      -(τ • ((G i (s + p) - G i s) - (G i (t + q) - G i t) +
        σ • ((W i (s + p) - W i s) - (W i (t + q) - W i t)))) := by
    rw [p1, q1, h.eq] at e
    have e' : p • a - q • b + τ • (G i (s + p) + σ • W i (s + p)) -
        τ • (G i (t + q) + σ • W i (t + q)) = 0 := by
      rw [← sub_eq_zero] at e
      rw [← e]
      abel
    rw [eq_neg_iff_add_eq_zero, ← e', hWst]
    module
  obtain ⟨M, hM1, hM2, hM⟩ : ∃ M, |p| ≤ M ∧ |q| ≤ M ∧ (M = |p| ∨ M = |q|) := by
    rcases le_total |p| |q| with h1 | h1
    · exact ⟨_, h1, le_rfl, Or.inr rfl⟩
    · exact ⟨_, le_rfl, h1, Or.inl rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg p).trans hM1
  have hbound : ‖p • a + (-q) • b + τ • (G i s - G i t)‖ ≤ |τ| * ((C₁ + C₂ + C₃ + C₄) * M) := by
    rw [herr, norm_neg, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg τ)
    have n1 : ‖(G i (s + p) - G i s) - (G i (t + q) - G i t)‖ ≤ C₁ * M + C₂ * M :=
      (norm_sub_le _ _).trans (add_le_add (p2.trans (mul_le_mul_of_nonneg_left hM1 hC₁))
        (q2.trans (mul_le_mul_of_nonneg_left hM2 hC₂)))
    have n2 : ‖(W i (s + p) - W i s) - (W i (t + q) - W i t)‖ ≤ C₃ * M + C₄ * M :=
      (norm_sub_le _ _).trans (add_le_add (p3.trans (mul_le_mul_of_nonneg_left hM1 hC₃))
        (q3.trans (mul_le_mul_of_nonneg_left hM2 hC₄)))
    have n3 : ‖σ • ((W i (s + p) - W i s) - (W i (t + q) - W i t))‖ ≤ C₃ * M + C₄ * M := by
      rw [norm_smul, Real.norm_of_nonneg hσ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans n2
    calc _ ≤ C₁ * M + C₂ * M + (C₃ * M + C₄ * M) := (norm_add_le _ _).trans (add_le_add n1 n3)
      _ = _ := by ring
  rw [abs_neg] at k2
  have hKM : K * ‖p • a + (-q) • b + τ • (G i s - G i t)‖ ≤
      |τ| * (K * (C₁ + C₂ + C₃ + C₄)) * M := by
    calc _ ≤ K * (|τ| * ((C₁ + C₂ + C₃ + C₄) * M)) := mul_le_mul_of_nonneg_left hbound hKn
      _ = _ := by ring
  have hMle : M ≤ |τ| * (K * (C₁ + C₂ + C₃ + C₄)) * M := by
    rcases hM with h1 | h1
    · exact h1.le.trans (k1.trans hKM)
    · exact h1.le.trans (k2.trans hKM)
  have hMz : M = 0 := by nlinarith
  rw [hMz, mul_zero] at hKM
  exact hτ0 (abs_nonpos_iff.1 (k3.trans hKM))

/-- Where two displaced curves meet, the distance of the curves is at most that of the
displacements. -/
theorem norm_sub_le_of_eq {x y g g' w w' : E} {τ σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (e : x + τ • (g + σ • w) = y + τ • (g' + σ • w')) :
    ‖x - y‖ ≤ |τ| * (‖g - g'‖ + ‖w - w'‖) := by
  have : x - y = -(τ • ((g - g') + σ • (w - w'))) := by
    rw [eq_neg_iff_add_eq_zero, ← sub_eq_zero.2 e]
    module
  rw [this, norm_neg, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_right ?_ _)) (abs_nonneg τ)
  rw [norm_smul, Real.norm_of_nonneg hσ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hσ.2

/-- **Both resolutions are links.**  A small displacement out of the plane of the crossing, and
every displacement on the way to a second one with the same effect at the crossing, removes the
double point and makes no new one. -/
theorem eventually_areDisjointCircles [Finite ι] (hγ : ArePolygons γ)
    (h : HasCrossing γ i s t a b) (hG : ArePolygons G) (hW : ArePolygons W)
    (hWst : W i s = W i t) (hli : LinearIndependent ℝ ![a, b, G i s - G i t]) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ), ∀ σ ∈ Icc (0 : ℝ) 1,
      AreDisjointCircles fun j θ => γ j θ + τ • (G j θ + σ • W j θ) := by
  have hshift : ∀ (τ σ : ℝ) (j : ι) (x : ℝ) (k : ℤ),
      γ j (x + k * (2 * π)) + τ • (G j (x + k * (2 * π)) + σ • W j (x + k * (2 * π))) =
        γ j x + τ • (G j x + σ • W j x) := fun τ σ j x k => by
    rw [(hγ.periodic j).int_mul, (hG.periodic j).int_mul, (hW.periodic j).int_mul]
  have hpair : ∀ j j', ∀ᶠ τ in 𝓝[≠] (0 : ℝ), ∀ σ ∈ Icc (0 : ℝ) 1,
      ∀ q ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π),
        γ j q.1 + τ • (G j q.1 + σ • W j q.1) = γ j' q.2 + τ • (G j' q.2 + σ • W j' q.2) →
          j = j' ∧ ∃ k : ℤ, q.1 - q.2 = k * (2 * π) := fun j j' => by
    refine (isCompact_Icc.prod isCompact_Icc).induction_on
      (p := fun S => ∀ᶠ τ in 𝓝[≠] (0 : ℝ), ∀ σ ∈ Icc (0 : ℝ) 1, ∀ q ∈ S,
        γ j q.1 + τ • (G j q.1 + σ • W j q.1) = γ j' q.2 + τ • (G j' q.2 + σ • W j' q.2) →
          j = j' ∧ ∃ k : ℤ, q.1 - q.2 = k * (2 * π))
      (Eventually.of_forall fun τ σ _ q hq => hq.elim)
      (fun S T hST hT => hT.mono fun τ hτ σ hσ q hq => hτ σ hσ q (hST hq))
      (fun S T hS hT => ?_) (fun x hx => ?_)
    · filter_upwards [hS, hT] with τ h1 h2 σ hσ q hq
      exact hq.elim (h1 σ hσ q) (h2 σ hσ q)
    · by_cases he : γ j x.1 = γ j' x.2
      · rcases h.only j j' _ _ he with ⟨rfl, k, hk⟩ | ⟨rfl, rfl, k, l, hkl⟩
        · -- one parameter: the displacement changes slowly
          obtain ⟨ε₀, hε₀, hinj⟩ := h.exists_injective j x.1
          obtain ⟨C, hC, ε, hε, hb⟩ := hγ.exists_local_bound hG (h.exists_injective j x.1)
          obtain ⟨C', hC', ε', hε', hb'⟩ := hγ.exists_local_bound hW (h.exists_injective j x.1)
          obtain ⟨r, hr, hr₀, hr₁, hr₂⟩ : ∃ r > 0, r ≤ ε₀ ∧ r ≤ ε ∧ r ≤ ε' :=
            ⟨min ε₀ (min ε ε'), by positivity, min_le_left _ _,
              (min_le_right _ _).trans (min_le_left _ _),
              (min_le_right _ _).trans (min_le_right _ _)⟩
          have o1 : IsOpen {q : ℝ × ℝ | |q.1 - x.1| < r} := isOpen_lt (by fun_prop) (by fun_prop)
          have o2 : IsOpen {q : ℝ × ℝ | |q.2 + k * (2 * π) - x.1| < r} :=
            isOpen_lt (by fun_prop) (by fun_prop)
          have hk' : x.2 + k * (2 * π) - x.1 = 0 := by linarith
          refine ⟨_, mem_nhdsWithin_of_mem_nhds ((o1.inter o2).mem_nhds
            (by simpa [hk'] using hr)), ?_⟩
          have hsmall : ∀ᶠ τ in 𝓝 (0 : ℝ), |τ| * (C + C') < 1 :=
            (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp)
          filter_upwards [mem_nhdsWithin_of_mem_nhds hsmall] with τ hτ σ hσ q hq e
          rw [← hshift τ σ j q.2 k] at e
          have h1 := norm_sub_le_of_eq hσ e
          have h2 := hb _ _ (hq.1.trans_le hr₁) (hq.2.trans_le hr₁)
          have h3 := hb' _ _ (hq.1.trans_le hr₂) (hq.2.trans_le hr₂)
          have h4 : ‖γ j q.1 - γ j (q.2 + k * (2 * π))‖ ≤
              |τ| * (C + C') * ‖γ j q.1 - γ j (q.2 + k * (2 * π))‖ := by
            refine h1.trans ?_
            rw [mul_assoc, add_mul]
            exact mul_le_mul_of_nonneg_left (add_le_add h2 h3) (abs_nonneg τ)
          have h5 : γ j q.1 = γ j (q.2 + k * (2 * π)) := by
            rw [← sub_eq_zero, ← norm_le_zero_iff]
            by_contra hc
            nlinarith
          refine ⟨rfl, k, ?_⟩
          have := hinj _ _ (hq.1.trans_le hr₀) (hq.2.trans_le hr₀) h5
          linarith
        · -- the two strands of the crossing
          obtain ⟨ε, hε, hne⟩ := h.eventually_ne hG hW hWst hli
          have o1 : IsOpen {q : ℝ × ℝ | |q.1 - x.1| < ε} := isOpen_lt (by fun_prop) (by fun_prop)
          have o2 : IsOpen {q : ℝ × ℝ | |q.2 - x.2| < ε} := isOpen_lt (by fun_prop) (by fun_prop)
          refine ⟨_, mem_nhdsWithin_of_mem_nhds ((o1.inter o2).mem_nhds (by simpa using hε)), ?_⟩
          filter_upwards [hne] with τ hτ σ hσ q hq e
          refine absurd e ?_
          rcases hkl with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · have h1 : q.1 = s + (q.1 - x.1) + k * (2 * π) := by linarith
            have h2 : q.2 = t + (q.2 - x.2) + l * (2 * π) := by linarith
            rw [h1, h2, hshift, hshift]
            exact hτ σ hσ _ _ hq.1 hq.2
          · have h1 : q.1 = t + (q.1 - x.1) + k * (2 * π) := by linarith
            have h2 : q.2 = s + (q.2 - x.2) + l * (2 * π) := by linarith
            rw [h1, h2, hshift, hshift]
            exact (hτ σ hσ _ _ hq.2 hq.1).symm
      · -- different points of space
        have hd : 0 < ‖γ j x.1 - γ j' x.2‖ := norm_pos_iff.2 (sub_ne_zero.2 he)
        have c1 := hγ.continuous j
        have c2 := hγ.continuous j'
        have c3 := hG.continuous j
        have c4 := hG.continuous j'
        have c5 := hW.continuous j
        have c6 := hW.continuous j'
        have o1 : IsOpen {q : ℝ × ℝ | ‖γ j x.1 - γ j' x.2‖ / 2 < ‖γ j q.1 - γ j' q.2‖} :=
          isOpen_lt (by fun_prop) (by fun_prop)
        have o2 : IsOpen {q : ℝ × ℝ | ‖G j q.1 - G j' q.2‖ + ‖W j q.1 - W j' q.2‖ <
            ‖G j x.1 - G j' x.2‖ + ‖W j x.1 - W j' x.2‖ + 1} :=
          isOpen_lt (by fun_prop) (by fun_prop)
        refine ⟨_, mem_nhdsWithin_of_mem_nhds ((o1.inter o2).mem_nhds
          ⟨half_lt_self hd, lt_add_one (‖G j x.1 - G j' x.2‖ + ‖W j x.1 - W j' x.2‖)⟩), ?_⟩
        have hsmall : ∀ᶠ τ in 𝓝 (0 : ℝ), |τ| * (‖G j x.1 - G j' x.2‖ + ‖W j x.1 - W j' x.2‖ + 1) <
            ‖γ j x.1 - γ j' x.2‖ / 2 :=
          (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using hd)
        filter_upwards [mem_nhdsWithin_of_mem_nhds hsmall] with τ hτ σ hσ q hq e
        have h1 := norm_sub_le_of_eq hσ e
        have h2 := mul_le_mul_of_nonneg_left (le_of_lt hq.2) (abs_nonneg τ)
        exact absurd (h1.trans h2) (not_le.2 (hτ.trans hq.1))
  filter_upwards [eventually_all.2 fun j => eventually_all.2 (hpair j)] with τ hτ σ hσ j j' x y e
  -- both parameters are moved into one period
  obtain ⟨x', hx', k, hk⟩ := exists_mem_period x
  obtain ⟨y', hy', l, hl⟩ := exists_mem_period y
  obtain ⟨h1, m, hm⟩ := hτ j j' σ hσ (x', y') ⟨hx', hy'⟩ (by
    rw [hk, hl] at e
    exact (hshift τ σ j x' k).symm.trans (e.trans (hshift τ σ j' y' l)))
  refine ⟨h1, k + m - l, ?_⟩
  push_cast
  dsimp at hm
  linarith

end HasCrossing

end Checks.LinkHomotopyMoves
