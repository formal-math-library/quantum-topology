/-
Straight boxes about the crossings of a plane diagram.
-/
import Canon.Knot.StateSurface
import Canon.Lemmas.Diagram.BumpLift
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# Straight boxes about the crossings

About each crossing of a plane diagram the chart `(u, v) ↦ D i (s + u) + D j (t ± v) - x`, `(i, s)`
the overcrossing branch and `(j, t)` the other one, takes the two axes to the two branches. In
small units these charts are boxes which are disjoint and meet the curves in their axes only.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem D`: such boxes, of one unit, about all the crossings.

## Main results

* `SkeinStructure.StateSurface.exists_nhds_params`: near a point of the plane only parameters near
  those of the point are met.
* `SkeinStructure.StateSurface.nonempty_boxSystem`: every plane diagram has boxes.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

variable {n : ℕ}

/-- A parameter over a crossing has a parameter of a different point with the same image. -/
theorem exists_partner (D : PlaneDiagram n) {i : Fin n} {r : ℝ} (h : D i r ∈ D.crossings) :
    ∃ j u, D i r = D j u ∧ ¬ SameParam i j r u := by
  obtain ⟨i', j', s', t', h1, h2, hne⟩ := h
  by_cases hs : SameParam i i' r s'
  · exact ⟨j', t', h2.symm, fun hc => hne (SameParam.trans (sameParam_comm.1 hs) hc)⟩
  · exact ⟨i', s', h1.symm, hs⟩

/-- The crossings of a plane diagram form a finite type. -/
instance (D : PlaneDiagram n) : Finite D.crossings := (PlaneDiagram.finite_crossings D).to_subtype

/-- The image of a closed periodic set of parameters is compact. -/
theorem isCompact_image_periodic (D : PlaneDiagram n) (i : Fin n) {C : Set ℝ} (hC : IsClosed C)
    (hper : ∀ r (k : ℤ), r ∈ C → r + k * (2 * Real.pi) ∈ C) : IsCompact (D i '' C) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have e : D i '' C = D i '' (C ∩ Icc 0 (2 * Real.pi)) := by
    refine Subset.antisymm ?_ (image_mono inter_subset_left)
    rintro _ ⟨r, hr, rfl⟩
    have hmem := sub_toIcoDiv_zsmul_mem_Ico hp 0 r
    rw [zero_add] at hmem
    have := hper r (-toIcoDiv hp 0 r) hr
    refine ⟨_, ⟨this, ?_⟩, (D.periodic i).int_mul _ r⟩
    rw [zsmul_eq_mul] at hmem
    push_cast
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [e]
  exact (isCompact_Icc.inter_left hC).image (D.contDiff i).continuous

/-- Near a point of the plane only parameters are met which lie in a given open periodic set of
parameters containing all those of the point. -/
theorem exists_nhds_params (D : PlaneDiagram n) (q : EuclideanSpace ℝ (Fin 2))
    {O : Fin n → Set ℝ} (hO : ∀ i, IsOpen (O i))
    (hper : ∀ i r (k : ℤ), r + k * (2 * Real.pi) ∈ O i → r ∈ O i)
    (hq : ∀ i r, D i r = q → r ∈ O i) :
    ∃ V ∈ 𝓝 q, ∀ i r, D i r ∈ V → r ∈ O i := by
  refine ⟨(⋃ i, D i '' (O i)ᶜ)ᶜ, ?_, fun i r h => ?_⟩
  · refine (isCompact_iUnion fun i => isCompact_image_periodic D i (hO i).isClosed_compl
      fun r k h h' => h (hper i r k h')).isClosed.isOpen_compl.mem_nhds ?_
    simp only [mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
    exact fun i r hr e => hr (hq i r e)
  · by_contra hr
    exact h (mem_iUnion.2 ⟨i, r, hr, rfl⟩)

/-- The parameters nearer than `η` to `s` modulo the period. -/
def near (s η : ℝ) : Set ℝ := {r | ∃ k : ℤ, |r - s - k * (2 * Real.pi)| < η}

/-- The parameters near a given one form an open set. -/
theorem isOpen_near (s η : ℝ) : IsOpen (near s η) := by
  rw [near, ofPred_exists]
  exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const

/-- The parameters near a given one form a periodic set. -/
theorem near_periodic {s η r : ℝ} {k : ℤ} (h : r + k * (2 * Real.pi) ∈ near s η) :
    r ∈ near s η := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m - k, ?_⟩
  push_cast
  rwa [show r - s - ((m : ℝ) - k) * (2 * Real.pi) = r + k * (2 * Real.pi) - s - m * (2 * Real.pi)
    by ring]

/-- The square of half side `2`. -/
def wide : Set (ℝ × ℝ) := Icc (-2) 2 ×ˢ Icc (-2) 2

/-- The square of half side `1` lies in the wide one. -/
theorem square_subset_wide : square ⊆ wide :=
  prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
    (Icc_subset_Icc (by norm_num) (by norm_num))

/-- The wide square is compact. -/
theorem isCompact_wide : IsCompact wide := isCompact_Icc.prod isCompact_Icc

/-- The chart at `x` of two branches: the first one along the first axis, the other along the
second. -/
def crossChart (D : PlaneDiagram n) (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin n) (s t σ : ℝ)
    (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  D i (s + p.1) + D j (t + σ * p.2) - x

/-- The derivative of the chart of two branches. -/
theorem hasFDerivAt_crossChart (D : PlaneDiagram n) (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin n)
    (s t σ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (crossChart D x i j s t σ)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (D i) (s + p.1)) +
        (σ • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (D j) (t + σ * p.2))) p := by
  have hd : ∀ k u, HasDerivAt (D k) (deriv (D k) u) u := fun k u =>
    ((D.contDiff k).differentiable (by simp) u).hasDerivAt
  refine (HasFDerivAt.add ?_ ?_).sub_const x
  · refine ((hd i (s + p.1)).hasFDerivAt.comp p
      ((hasFDerivAt_fst (p := p)).const_add s)).congr_fderiv ?_
    ext q <;> simp
  · refine ((hd j (t + σ * p.2)).hasFDerivAt.comp p
      (((hasFDerivAt_snd (p := p)).const_smul σ).const_add t)).congr_fderiv ?_
    ext q <;> simp

/-- The chart of two branches is smooth. -/
theorem contDiff_crossChart (D : PlaneDiagram n) (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin n)
    (s t σ : ℝ) : ContDiff ℝ ∞ (crossChart D x i j s t σ) :=
  (((D.contDiff i).comp (contDiff_const.add contDiff_fst)).add
    ((D.contDiff j).comp (contDiff_const.add (contDiff_const.mul contDiff_snd)))).sub contDiff_const

/-- Boxes of one unit about all the crossings of a diagram, in which the overcrossing branch is
the first axis and the other one the second. -/
structure BoxSystem (D : PlaneDiagram n) where
  /-- The component of the overcrossing branch. -/
  overComp : D.crossings → Fin n
  /-- The parameter of the overcrossing. -/
  overParam : D.crossings → ℝ
  /-- The component of the undercrossing branch. -/
  underComp : D.crossings → Fin n
  /-- The parameter of the undercrossing. -/
  underParam : D.crossings → ℝ
  /-- The direction of the second axis along the undercrossing branch. -/
  sgn : D.crossings → ℝ
  /-- The unit. -/
  unit : ℝ
  apply_over : ∀ x, D (overComp x) (overParam x) = x
  apply_under : ∀ x, D (underComp x) (underParam x) = x
  isOver : ∀ x, D.IsOver (overComp x) (overParam x)
  not_isOver : ∀ x, ¬ D.IsOver (underComp x) (underParam x)
  sgn_eq : ∀ x, sgn x = 1 ∨ sgn x = -1
  unit_pos : 0 < unit
  unit_lt : unit < 1
  det_pos : ∀ x, ∀ p ∈ wide, 0 < planeDet (deriv (D (overComp x)) (overParam x + unit * p.1))
    (sgn x • deriv (D (underComp x)) (underParam x + sgn x * (unit * p.2)))
  antilipschitz : ∃ κ > 0, ∀ x : D.crossings, ∀ p ∈ wide, ∀ q ∈ wide, κ * ‖p - q‖ ≤
    ‖crossChart D x (overComp x) (underComp x) (overParam x) (underParam x) (sgn x) (unit • p) -
      crossChart D x (overComp x) (underComp x) (overParam x) (underParam x) (sgn x) (unit • q)‖
  disjoint : Pairwise fun x y : D.crossings => Disjoint
    ((fun p => crossChart D x (overComp x) (underComp x) (overParam x) (underParam x) (sgn x)
      (unit • p)) '' wide)
    ((fun p => crossChart D y (overComp y) (underComp y) (overParam y) (underParam y) (sgn y)
      (unit • p)) '' wide)
  params : ∀ x : D.crossings, ∀ p ∈ wide, ∀ i r,
    D i r = crossChart D x (overComp x) (underComp x) (overParam x) (underParam x) (sgn x)
      (unit • p) →
    p.2 = 0 ∧ SameParam i (overComp x) r (overParam x + unit * p.1) ∨
      p.1 = 0 ∧ SameParam i (underComp x) r (underParam x + sgn x * (unit * p.2))

/-- Small units give boxes of one crossing with the properties wanted. -/
theorem eventually_box (D : PlaneDiagram n) {x : EuclideanSpace ℝ (Fin 2)} {i j : Fin n}
    {s t σ : ℝ} (hi : D i s = x) (hj : D j t = x) (hne : ¬ SameParam i j s t)
    (hσ : σ = 1 ∨ σ = -1) (hdet : 0 < planeDet (deriv (D i) s) (σ • deriv (D j) t)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ p ∈ wide, 0 < planeDet (deriv (D i) (s + ε * p.1))
        (σ • deriv (D j) (t + σ * (ε * p.2)))) ∧
      (∃ κ > 0, ∀ p ∈ wide, ∀ q ∈ wide, κ * ‖p - q‖ ≤
        ‖crossChart D x i j s t σ (ε • p) - crossChart D x i j s t σ (ε • q)‖) ∧
      ∀ p ∈ wide, ∀ i' r, D i' r = crossChart D x i j s t σ (ε • p) →
        p.2 = 0 ∧ SameParam i' i r (s + ε * p.1) ∨
          p.1 = 0 ∧ SameParam i' j r (t + σ * (ε * p.2)) := by
  set ψ := crossChart D x i j s t σ
  set A := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (D i) s) +
    (σ • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (D j) t) with hA
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hAinj : Function.Injective (A : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have h := LinearIndependent.pair_iff.1 (D.transversal (hi.trans hj.symm) hne) q.1 (σ * q.2)
      (by simpa [hA] using hq)
    exact Prod.ext h.1 ((mul_eq_zero.1 h.2).resolve_left hσ0)
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith _ (LinearMap.ker_eq_bot.2 hAinj)
  have hK' : ∀ q, ‖q‖ ≤ ((K : ℝ) + 1) * ‖A q‖ := fun q => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _))
    simpa using hK.le_mul_dist q 0
  set c : ℝ := 1 / (2 * ((K : ℝ) + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hd0 : HasFDerivAt ψ A (0 : ℝ × ℝ) := by
    simpa [hA] using hasFDerivAt_crossChart D x i j s t σ 0
  have hstrict : HasStrictFDerivAt ψ A (0 : ℝ × ℝ) :=
    (contDiff_crossChart D x i j s t σ).contDiffAt.hasStrictFDerivAt' hd0 (by simp)
  obtain ⟨U, hU, hUap⟩ := hstrict.approximates_deriv_on_nhds (c := ⟨c, hc0.le⟩)
    (Or.inr (show (0 : NNReal) < ⟨c, hc0.le⟩ from hc0))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hanti : ∀ p ∈ ball (0 : ℝ × ℝ) r₀, ∀ q ∈ ball (0 : ℝ × ℝ) r₀,
      c * ‖p - q‖ ≤ ‖ψ p - ψ q‖ := by
    intro p hp q hq
    have h1 : ‖ψ p - ψ q - A (p - q)‖ ≤ c * ‖p - q‖ := hUap p (hball hp) q (hball hq)
    have h2 := hK' (p - q)
    have h3 := norm_sub_norm_le (A (p - q)) (ψ p - ψ q)
    have h3' := norm_sub_rev (A (p - q)) (ψ p - ψ q)
    have h4 : 2 * c * ‖p - q‖ ≤ ‖A (p - q)‖ := by
      have h5 : 2 * c = 1 / ((K : ℝ) + 1) := by rw [hc]; field_simp
      rw [h5, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨V, hV, hVp⟩ := exists_nhds_params D x
    (O := fun i' => {r | i' = i ∧ r ∈ near s r₀} ∪ {r | i' = j ∧ r ∈ near t r₀})
    (fun i' => (isOpen_const.and (isOpen_near s r₀)).union (isOpen_const.and (isOpen_near t r₀)))
    (fun i' r k h => h.imp (fun h => ⟨h.1, near_periodic h.2⟩) fun h => ⟨h.1, near_periodic h.2⟩)
    (fun i' r hr => by
      rcases D.no_triple (hr.trans hi.symm) (hi.trans hj.symm) with h | h | h
      · obtain ⟨rfl, k, hk⟩ := h
        exact Or.inl ⟨rfl, k, by rw [hk, sub_self, abs_zero]; exact hr₀⟩
      · exact absurd h hne
      · obtain ⟨rfl, k, hk⟩ := h
        exact Or.inr ⟨rfl, k, by rw [hk, sub_self, abs_zero]; exact hr₀⟩)
  have hψ0 : ψ (0 : ℝ × ℝ) = x := by
    simp [ψ, crossChart, hi, hj]
  have hdetnear : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), 0 < planeDet (deriv (D i) (s + q.1))
      (σ • deriv (D j) (t + σ * q.2)) := by
    have hcd : ∀ k, Continuous (deriv (D k)) := fun k => (D.contDiff k).continuous_deriv (by simp)
    refine continuousAt_const.eventually_lt ?_ (by simpa using hdet)
    simp only [planeDet]
    have h1 := hcd i
    have h2 := hcd j
    fun_prop
  have hev : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), q ∈ ball (0 : ℝ × ℝ) r₀ ∧ ψ q ∈ V ∧
      0 < planeDet (deriv (D i) (s + q.1)) (σ • deriv (D j) (t + σ * q.2)) :=
    Filter.Eventually.and (ball_mem_nhds 0 hr₀)
      (Filter.Eventually.and ((contDiff_crossChart D x i j s t σ).continuous.continuousAt
        (show V ∈ 𝓝 (ψ 0) from hψ0.symm ▸ hV)) hdetnear)
  obtain ⟨η, hη, hηsub⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η / 3 by positivity)] with ε hε
  have hmem : ∀ p ∈ wide, dist (ε • p) 0 < η := fun p hp => by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.1.le, Prod.norm_def]
    have h1 : max ‖p.1‖ ‖p.2‖ ≤ 2 :=
      max_le (abs_le.2 ⟨hp.1.1, hp.1.2⟩) (abs_le.2 ⟨hp.2.1, hp.2.2⟩)
    nlinarith [hε.1, hε.2]
  refine ⟨fun p hp => by simpa using (hηsub (hmem p hp)).2.2,
    ⟨c * ε, mul_pos hc0 hε.1, fun p hp q hq => ?_⟩, fun p hp i' r hr => ?_⟩
  · have h1 := hanti _ (hηsub (hmem p hp)).1 _ (hηsub (hmem q hq)).1
    rwa [← smul_sub, norm_smul, Real.norm_of_nonneg hε.1.le, ← mul_assoc] at h1
  · have hinj : ∀ q : ℝ × ℝ, q ∈ ball (0 : ℝ × ℝ) r₀ → ψ q = ψ (ε • p) → q = ε • p := by
      intro q hq he
      have h1 := hanti q hq _ (hηsub (hmem p hp)).1
      rw [he, sub_self, norm_zero] at h1
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
        (nonpos_of_mul_nonpos_right h1 hc0) (norm_nonneg _)))
    rcases hVp i' r (hr ▸ (hηsub (hmem p hp)).2.1) with ⟨rfl, k, hk⟩ | ⟨rfl, k, hk⟩
    · set u := r - s - k * (2 * Real.pi)
      have e := hinj (u, 0) (by
        rw [mem_ball, dist_zero_right, Prod.norm_def]
        exact max_lt (by rwa [Real.norm_eq_abs]) (by rwa [norm_zero])) (by
        rw [← hr]
        show D i' (s + u) + D j (t + σ * 0) - x = D i' r
        rw [mul_zero, add_zero, hj, add_sub_cancel_right]
        exact D.apply_eq_of_sameParam ⟨rfl, -k, by push_cast; ring⟩)
      have e1 : u = ε * p.1 := congrArg Prod.fst e
      have e2 : (0 : ℝ) = ε * p.2 := congrArg Prod.snd e
      refine Or.inl ⟨(mul_eq_zero.1 e2.symm).resolve_left hε.1.ne', rfl, k, ?_⟩
      rw [← e1]
      ring
    · set u := r - t - k * (2 * Real.pi)
      have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
      have hnorm : |σ * u| < r₀ := by
        rw [abs_mul, show |σ| = 1 by rcases hσ with h | h <;> rw [h] <;> norm_num, one_mul]
        exact hk
      have e := hinj (0, σ * u) (by
        rw [mem_ball, dist_zero_right, Prod.norm_def]
        exact max_lt (by rwa [norm_zero]) (by rwa [Real.norm_eq_abs])) (by
        rw [← hr]
        show D i (s + 0) + D i' (t + σ * (σ * u)) - x = D i' r
        rw [add_zero, hi, ← mul_assoc, hσσ, one_mul, add_sub_cancel_left]
        exact D.apply_eq_of_sameParam ⟨rfl, -k, by push_cast; ring⟩)
      have e1 : σ * u = ε * p.2 := congrArg Prod.snd e
      have e2 : (0 : ℝ) = ε * p.1 := congrArg Prod.fst e
      refine Or.inr ⟨(mul_eq_zero.1 e2.symm).resolve_left hε.1.ne', rfl, k, ?_⟩
      rw [← e1, ← mul_assoc, hσσ]
      ring

/-- At every crossing the branches can be named, with the direction of the second axis that
makes the axes positive. -/
theorem exists_crossing_data (D : PlaneDiagram n) (x : D.crossings) :
    ∃ (i j : Fin n) (s t σ : ℝ), D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t ∧ D.IsOver i s ∧
      ¬ D.IsOver j t ∧ (σ = 1 ∨ σ = -1) ∧
      0 < planeDet (deriv (D i) s) (σ • deriv (D j) t) := by
  obtain ⟨i, j, s, t, hi, hj, hne⟩ := x.2
  suffices H : ∀ i j s t, D i s = (x : EuclideanSpace ℝ (Fin 2)) → D j t = x →
      ¬ SameParam i j s t → D.IsOver i s →
      ∃ (i j : Fin n) (s t σ : ℝ), D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t ∧ D.IsOver i s ∧
        ¬ D.IsOver j t ∧ (σ = 1 ∨ σ = -1) ∧
        0 < planeDet (deriv (D i) s) (σ • deriv (D j) t) by
    by_cases ho : D.IsOver i s
    · exact H i j s t hi hj hne ho
    · exact H j i t s hj hi (fun h => hne (sameParam_comm.1 h))
        (Classical.not_not.1 fun h => ho ((D.isOver_xor (hi.trans hj.symm) hne).2 h))
  intro i j s t hi hj hne ho
  have hu := (D.isOver_xor (hi.trans hj.symm) hne).1 ho
  have hlin := LinearIndependent.pair_iff.1 (D.transversal (hi.trans hj.symm) hne)
  have hd : planeDet (deriv (D i) s) (deriv (D j) t) ≠ 0 := by
    intro h0
    have key : ∀ k, deriv (D i) s k = 0 := fun k => by
      have e : deriv (D j) t k • deriv (D i) s + (-(deriv (D i) s k)) • deriv (D j) t = 0 := by
        ext l
        fin_cases k <;> fin_cases l <;> simp [planeDet] at h0 ⊢ <;> linarith
      exact neg_eq_zero.1 (hlin _ _ e).2
    exact D.deriv_ne_zero i s (PiLp.ext key)
  rcases hd.lt_or_gt with h | h
  · refine ⟨i, j, s, t, -1, hi, hj, hne, ho, hu, Or.inr rfl, ?_⟩
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul] at h ⊢
    linarith
  · exact ⟨i, j, s, t, 1, hi, hj, hne, ho, hu, Or.inl rfl, by rwa [one_smul]⟩

/-- Every plane diagram has boxes about its crossings. -/
theorem nonempty_boxSystem (D : PlaneDiagram n) : Nonempty (BoxSystem D) := by
  classical
  have := Fintype.ofFinite D.crossings
  choose iO iU sO tU σ hi hj hne ho hu hσ hdet using exists_crossing_data D
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : D.crossings,
      (∀ p ∈ wide, 0 < planeDet (deriv (D (iO x)) (sO x + ε * p.1))
        (σ x • deriv (D (iU x)) (tU x + σ x * (ε * p.2)))) ∧
      (∃ κ > 0, ∀ p ∈ wide, ∀ q ∈ wide, κ * ‖p - q‖ ≤
        ‖crossChart D x (iO x) (iU x) (sO x) (tU x) (σ x) (ε • p) -
          crossChart D x (iO x) (iU x) (sO x) (tU x) (σ x) (ε • q)‖) ∧
      ∀ p ∈ wide, ∀ i r,
        D i r = crossChart D x (iO x) (iU x) (sO x) (tU x) (σ x) (ε • p) →
        p.2 = 0 ∧ SameParam i (iO x) r (sO x + ε * p.1) ∨
          p.1 = 0 ∧ SameParam i (iU x) r (tU x + σ x * (ε * p.2)) :=
    eventually_all.2 fun x => eventually_box D (hi x) (hj x) (hne x) (hσ x) (hdet x)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y : D.crossings, x ≠ y → Disjoint
      ((fun p => crossChart D x (iO x) (iU x) (sO x) (tU x) (σ x) (ε • p)) '' wide)
      ((fun p => crossChart D y (iO y) (iU y) (sO y) (tU y) (σ y) (ε • p)) '' wide) := by
    simp only [eventually_all]
    intro x y hxy
    set G := fun (ε : ℝ) (pq : (ℝ × ℝ) × ℝ × ℝ) =>
      crossChart D x (iO x) (iU x) (sO x) (tU x) (σ x) (ε • pq.1) -
        crossChart D y (iO y) (iU y) (sO y) (tU y) (σ y) (ε • pq.2) with hG
    have hcont : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ × ℝ) => G z.1 z.2 := by
      have := (contDiff_crossChart D x (iO x) (iU x) (sO x) (tU x) (σ x)).continuous
      have := (contDiff_crossChart D y (iO y) (iU y) (sO y) (tU y) (σ y)).continuous
      fun_prop
    have hev := (isCompact_wide.prod isCompact_wide).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun ε pq => G ε pq ≠ 0) fun pq _ =>
        hcont.continuousAt.eventually_ne (by
          show G 0 pq ≠ 0
          simp only [hG, zero_smul, crossChart, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
            hi, hj, add_sub_cancel_right]
          exact sub_ne_zero.2 fun h => hxy (Subtype.ext h))
    filter_upwards [nhdsWithin_le_nhds hev] with ε hε
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    exact hε (p, q) ⟨hp, hq⟩ (sub_eq_zero.2 he.symm)
  obtain ⟨ε, hε, hε2, hεpos⟩ :=
    (h1.and (h2.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)))).exists
  choose hd hκ hp using hε
  choose κ hκ0 hκle using hκ
  refine ⟨⟨iO, sO, iU, tU, σ, ε, hi, hj, ho, hu, hσ, hεpos.1, hεpos.2, hd, ?_,
    fun x y h => hε2 x y h, hp⟩⟩
  rcases isEmpty_or_nonempty D.crossings with he | he
  · exact ⟨1, one_pos, fun x => isEmptyElim x⟩
  · refine ⟨Finset.univ.inf' Finset.univ_nonempty κ, (Finset.lt_inf'_iff _).2 fun x _ => hκ0 x,
      fun x p hp q hq => le_trans ?_ (hκle x p hp q hq)⟩
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ x)) (norm_nonneg _)

end SkeinStructure.StateSurface
