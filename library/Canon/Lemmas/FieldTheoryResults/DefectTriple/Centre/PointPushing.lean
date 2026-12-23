/-
Forgetting points of configurations in an open set.
-/
import Canon.Topology.Category.DeltaGenerated.Quillen.Cube
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.Compact

/-!
# Forgetting points of configurations in an open set

Configurations of distinct points in an open set of a normed space fibre over those of some of
their points.  Finitely many points that move by less than a quarter of their room are followed
by a map of the open set to itself that moves a point by a combination of hat functions around
them; it is injective, as the combination is a contraction.  A homotopy of configurations is
followed by a composite of finitely many such maps.

See more: Fadell and Neuwirth, *Configuration spaces*.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.PointConfigurations`: configurations of distinct points in a set.
* `FieldTheoryResults.DefectTriple.pushPoint`: the map that follows moved points.
* `FieldTheoryResults.DefectTriple.isSerreFibration_forgetPoints`: forgetting points is a Serre fibration.
-/

noncomputable section

open Set Metric unitInterval Topology

namespace FieldTheoryResults.DefectTriple

variable {E : Type*} [NormedAddCommGroup E]

/-- Configurations of distinct points in a set. -/
abbrev PointConfigurations (ι : Type*) (V : Set E) : Type _ :=
  {x : ι → E // Function.Injective x ∧ ∀ i, x i ∈ V}

variable {ι κ : Type*}

/-- Forgetting the points outside the image of an injective map. -/
def forgetPoints (j : ι ↪ κ) (V : Set E) :
    C(PointConfigurations κ V, PointConfigurations ι V) :=
  ⟨fun x => ⟨x.1 ∘ j, x.2.1.comp j.injective, fun i => x.2.2 (j i)⟩,
    Continuous.subtype_mk (continuous_pi fun i =>
      ((continuous_apply (j i)).comp continuous_subtype_val :
        Continuous fun x : PointConfigurations κ V => x.1 (j i))) _⟩

variable [Fintype ι]

/-- Points with room: of pairwise distance at least `δ`, with balls of radius `δ` inside `V`. -/
def HasRoom (m : ι → E) (V : Set E) (δ : ℝ) : Prop :=
  (∀ i i', i ≠ i' → δ ≤ dist (m i) (m i')) ∧ ∀ i, ball (m i) δ ⊆ V

/-- The hat function of radius `δ / 2` about a point. -/
def hat (δ : ℝ) (m y : E) : ℝ := max 0 (1 - dist y m / (δ / 2))

variable {V : Set E} {δ : ℝ}

theorem hat_eq_zero (hδ : 0 < δ) {m y : E} (h : δ / 2 ≤ dist y m) : hat δ m y = 0 :=
  max_eq_left (sub_nonpos.2 ((one_le_div (half_pos hδ)).2 h))

theorem hat_nonneg (δ : ℝ) (m y : E) : 0 ≤ hat δ m y := le_max_left _ _

theorem hat_le_one (hδ : 0 < δ) (m y : E) : hat δ m y ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg (half_pos hδ).le))

theorem hat_eq_of_lt (hδ : 0 < δ) {m y : E} (h : dist y m < δ / 2) :
    δ / 2 * hat δ m y = δ / 2 - dist y m := by
  rw [hat, max_eq_right (sub_nonneg.2 ((div_le_one (half_pos hδ)).2 h.le)), mul_sub, mul_one,
    mul_div_cancel₀ _ (half_pos hδ).ne']

variable [NormedSpace ℝ E]

/-- The map that moves each `m i` by `w i` and fixes the points far from all of them. -/
def pushPoint (δ : ℝ) (m w : ι → E) (y : E) : E := y + ∑ i, hat δ (m i) y • w i

theorem continuous_pushPoint (δ : ℝ) :
    Continuous fun z : (ι → E) × (ι → E) × E => pushPoint δ z.1 z.2.1 z.2.2 := by
  unfold pushPoint hat
  fun_prop

variable {m w : ι → E}

theorem pushPoint_zero (y : E) : pushPoint δ m 0 y = y := by
  simp [pushPoint]

/-- Near a point only its hat is not zero. -/
theorem sum_hat_smul (hδ : 0 < δ) (hm : HasRoom m V δ) {y : E} {i : ι}
    (h : dist y (m i) < δ / 2) : ∑ k, hat δ (m k) y • w k = hat δ (m i) y • w i := by
  classical
  refine Finset.sum_eq_single i (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ i) h
  rw [hat_eq_zero hδ (?_), zero_smul]
  have := hm.1 k i hk
  have := dist_triangle_left (m k) (m i) y
  linarith

/-- Far from all points every hat is zero. -/
theorem sum_hat_smul_eq_zero (hδ : 0 < δ) {y : E} (h : ∀ i, δ / 2 ≤ dist y (m i)) :
    ∑ k, hat δ (m k) y • w k = 0 :=
  Finset.sum_eq_zero fun k _ => by rw [hat_eq_zero hδ (h k), zero_smul]

theorem pushPoint_apply_self (hδ : 0 < δ) (hm : HasRoom m V δ) (i : ι) :
    pushPoint δ m w (m i) = m i + w i := by
  rw [pushPoint, sum_hat_smul (i := i) hδ hm (by rw [dist_self]; exact half_pos hδ)]
  simp [hat]

/-- The moved points stay in the set. -/
theorem pushPoint_mem (hδ : 0 < δ) (hm : HasRoom m V δ) (hw : ∀ i, ‖w i‖ < δ / 4) {y : E}
    (hy : y ∈ V) : pushPoint δ m w y ∈ V := by
  by_cases h : ∃ i, dist y (m i) < δ / 2
  · obtain ⟨i, hi⟩ := h
    refine hm.2 i (mem_ball.2 ?_)
    rw [pushPoint, sum_hat_smul hδ hm hi]
    calc dist (y + hat δ (m i) y • w i) (m i)
        ≤ dist (y + hat δ (m i) y • w i) y + dist y (m i) := dist_triangle _ _ _
      _ = ‖hat δ (m i) y • w i‖ + dist y (m i) := by rw [dist_self_add_left]
      _ < δ := by
        rw [norm_smul, Real.norm_of_nonneg (hat_nonneg _ _ _)]
        have := mul_le_of_le_one_left (norm_nonneg (w i)) (hat_le_one hδ (m i) y)
        have := hw i
        linarith
  · rw [pushPoint, sum_hat_smul_eq_zero hδ (not_exists.1 h · |> le_of_not_gt), add_zero]
    exact hy

/-- The combination of hats is a contraction. -/
theorem norm_sum_hat_sub_le (hδ : 0 < δ) (hm : HasRoom m V δ) (hw : ∀ i, ‖w i‖ < δ / 4)
    (y y' : E) :
    ‖(∑ k, hat δ (m k) y • w k) - ∑ k, hat δ (m k) y' • w k‖ ≤ dist y y' / 2 := by
  have hsmul : ∀ (c : ℝ) i, ‖c • w i‖ ≤ |c| * (δ / 4) := fun c i => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hw i).le (abs_nonneg c)
  have one : ∀ y y' : E, ∀ i, dist y (m i) < δ / 2 → (∀ k, δ / 2 ≤ dist y' (m k)) →
      ‖(∑ k, hat δ (m k) y • w k) - ∑ k, hat δ (m k) y' • w k‖ ≤ dist y y' / 2 := by
    intro y y' i hi h'
    rw [sum_hat_smul hδ hm hi, sum_hat_smul_eq_zero hδ h', sub_zero]
    have h₁ := hsmul (hat δ (m i) y) i
    rw [abs_of_nonneg (hat_nonneg _ _ _)] at h₁
    have h₂ := hat_eq_of_lt hδ hi
    have h₃ := dist_triangle y' y (m i)
    have h₄ := h' i
    rw [dist_comm y' y] at h₃
    linarith
  by_cases h : ∃ i, dist y (m i) < δ / 2 <;> by_cases h' : ∃ i, dist y' (m i) < δ / 2
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := h'
    rw [sum_hat_smul hδ hm hi, sum_hat_smul hδ hm hj]
    have h₂ := hat_eq_of_lt hδ hi
    have h₃ := hat_eq_of_lt hδ hj
    by_cases hij : i = j
    · subst hij
      rw [← sub_smul]
      refine (hsmul _ i).trans ?_
      have h₄ : |δ / 2 * hat δ (m i) y - δ / 2 * hat δ (m i) y'| ≤ dist y y' := by
        rw [h₂, h₃, sub_sub_sub_cancel_left, abs_sub_comm]
        exact abs_dist_sub_le _ _ _
      rw [← mul_sub, abs_mul, abs_of_pos (half_pos hδ)] at h₄
      linarith
    · refine (norm_sub_le _ _).trans ?_
      have a₁ := hsmul (hat δ (m i) y) i
      have a₂ := hsmul (hat δ (m j) y') j
      rw [abs_of_nonneg (hat_nonneg _ _ _)] at a₁ a₂
      have := hm.1 i j hij
      have := dist_triangle4 (m i) y y' (m j)
      rw [dist_comm (m i) y] at this
      linarith
  · obtain ⟨i, hi⟩ := h
    exact one y y' i hi fun k => le_of_not_gt (not_exists.1 h' k)
  · obtain ⟨j, hj⟩ := h'
    rw [norm_sub_rev, dist_comm]
    exact one y' y j hj fun k => le_of_not_gt (not_exists.1 h k)
  · rw [sum_hat_smul_eq_zero hδ fun k => le_of_not_gt (not_exists.1 h k),
      sum_hat_smul_eq_zero hδ fun k => le_of_not_gt (not_exists.1 h' k), sub_zero, norm_zero]
    positivity

theorem pushPoint_injective (hδ : 0 < δ) (hm : HasRoom m V δ) (hw : ∀ i, ‖w i‖ < δ / 4) :
    Function.Injective (pushPoint δ m w) := fun y y' h => by
  have e : y - y' = (∑ k, hat δ (m k) y' • w k) - ∑ k, hat δ (m k) y • w k := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ y']
    exact h
  have hle := norm_sum_hat_sub_le hδ hm hw y' y
  rw [← e, dist_comm, ← dist_eq_norm] at hle
  exact dist_le_zero.1 (by linarith [dist_nonneg (x := y) (y := y')])

omit [NormedSpace ℝ E] in
/-- Along a compact family of configurations in an open set the points have uniform room. -/
theorem exists_hasRoom {K : Type*} [TopologicalSpace K] [CompactSpace K] (hV : IsOpen V)
    (c : C(K, PointConfigurations ι V)) : ∃ δ > 0, ∀ z, HasRoom (c z).1 V δ := by
  have hval : ∀ i, Continuous fun z => (c z).1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp c.continuous)
  obtain ⟨r, hr, hrV⟩ :=
    (isCompact_iUnion fun i => isCompact_range (hval i)).exists_thickening_subset_open
    hV (iUnion_subset fun i => range_subset_iff.2 fun z => (c z).2.2 i)
  have hsep : ∀ p : {p : ι × ι // p.1 ≠ p.2}, ∃ ε > 0,
      ∀ z, ε ≤ dist ((c z).1 p.1.1) ((c z).1 p.1.2) :=
    fun p => by
    obtain ⟨ε, hε, h⟩ := isCompact_univ.exists_forall_le' (a := (0 : ℝ))
      ((hval p.1.1).dist (hval p.1.2)).continuousOn
      fun z _ => dist_pos.2 fun e => p.2 ((c z).2.1 e)
    exact ⟨ε, hε, fun z => h z (mem_univ z)⟩
  choose ε hε hle using hsep
  obtain ⟨δ, hδ, hmem⟩ : ∃ δ > 0, δ ≤ r ∧ ∀ p, δ ≤ ε p := by
    classical
    rcases isEmpty_or_nonempty {p : ι × ι // p.1 ≠ p.2} with h | h
    · exact ⟨r, hr, le_rfl, fun p => isEmptyElim p⟩
    · obtain ⟨p₀, hp₀⟩ := Finite.exists_min ε
      exact ⟨min r (ε p₀), lt_min hr (hε p₀), min_le_left _ _,
        fun p => (min_le_right _ _).trans (hp₀ p)⟩
  refine ⟨δ, hδ, fun z => ⟨fun i i' h => (hmem.2 ⟨(i, i'), h⟩).trans (hle ⟨(i, i'), h⟩ z),
    fun i y hy => hrV (mem_thickening_iff.2 ⟨(c z).1 i, mem_iUnion.2 ⟨i, z, rfl⟩,
      (mem_ball.1 hy).trans_le hmem.1⟩)⟩⟩

/-- **Forgetting points of configurations in an open set is a Serre fibration.** -/
theorem isSerreFibration_forgetPoints (j : ι ↪ κ) (hV : IsOpen V) :
    DeltaGeneratedQuillen.IsSerreFibration (forgetPoints j V) := by
  intro n g H hgH
  obtain ⟨δ, hδ, hroom⟩ := exists_hasRoom hV H
  have hH : Continuous fun z => (H z).1 := continuous_subtype_val.comp H.continuous
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hH) (δ / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN0 : (0 : ℝ) < N := (one_div_pos.2 hη).trans hN
  let τ : ℕ → I → I := fun k t => projIcc 0 1 zero_le_one (min (t : ℝ) (k / N))
  have hτ : ∀ k, Continuous (τ k) := fun k =>
    continuous_projIcc.comp (continuous_subtype_val.min continuous_const)
  have hstep : ∀ k c t,
      dist (H (c, τ (k + 1) t)).1 (H (c, τ k t)).1 < δ / 4 := fun k c t => by
    refine hunif ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    refine ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _).trans_lt ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    refine (abs_min_sub_min_le_max _ _ _ _).trans_lt ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), Nat.cast_succ, ← sub_div,
      add_sub_cancel_left, abs_of_pos (one_div_pos.2 hN0), one_div_lt hN0 hη]
    exact hN
  let w : ℕ → (I^(Fin n)) × I → ι → E := fun k z =>
    (H (z.1, τ (k + 1) z.2)).1 - (H (z.1, τ k z.2)).1
  have hw : ∀ k z i, ‖w k z i‖ < δ / 4 := fun k z i =>
    (norm_le_pi_norm (w k z) i).trans_lt (by
      simpa only [w, ← dist_eq_norm] using hstep k z.1 z.2)
  let G : ℕ → (I^(Fin n)) × I → κ → E := fun k => Nat.rec (fun z => (g z.1).1)
    (fun k Gk z a => pushPoint δ (H (z.1, τ k z.2)).1 (w k z) (Gk z a)) k
  have hG : ∀ k, Continuous (G k) := fun k => by
    induction k with
    | zero => exact continuous_subtype_val.comp (g.continuous.comp continuous_fst)
    | succ k ih =>
      refine continuous_pi fun a => (continuous_pushPoint δ).comp
        (((hH.comp (continuous_fst.prodMk ((hτ k).comp continuous_snd)))).prodMk
          ((((hH.comp (continuous_fst.prodMk ((hτ (k + 1)).comp continuous_snd)))).sub
            (hH.comp (continuous_fst.prodMk ((hτ k).comp continuous_snd)))).prodMk
              ((continuous_apply a).comp ih)))
  have hinv : ∀ k z, (Function.Injective (G k z) ∧ ∀ a, G k z a ∈ V) ∧
      ∀ i, G k z (j i) = (H (z.1, τ k z.2)).1 i := fun k z => by
    induction k with
    | zero =>
      have e : τ 0 z.2 = 0 := by
        simp [τ, min_eq_right z.2.2.1]
      exact ⟨(g z.1).2, fun i => by rw [e, hgH]; rfl⟩
    | succ k ih =>
      refine ⟨⟨(pushPoint_injective hδ (hroom _) (hw k z)).comp ih.1.1,
        fun a => pushPoint_mem hδ (hroom _) (hw k z) (ih.1.2 a)⟩, fun i => ?_⟩
      change pushPoint δ _ (w k z) (G k z (j i)) = _
      rw [ih.2 i, pushPoint_apply_self hδ (hroom _)]
      simp [w]
  have hzero : ∀ k c, G k (c, 0) = (g c).1 := fun k c => by
    have e : ∀ k, τ k 0 = 0 := fun k => by
      simp [τ, min_eq_left (div_nonneg k.cast_nonneg hN0.le)]
    induction k with
    | zero => rfl
    | succ k ih =>
      funext a
      have hw0 : w k (c, 0) = 0 := by simp [w, e]
      change pushPoint δ _ (w k (c, 0)) (G k (c, 0) a) = _
      rw [hw0, pushPoint_zero, ih]
  refine ⟨⟨fun z => ⟨G N z, (hinv N z).1⟩, (hG N).subtype_mk _⟩,
    fun c => Subtype.ext (hzero N c), ContinuousMap.ext fun z => Subtype.ext (funext fun i => ?_)⟩
  change G N z (j i) = _
  rw [(hinv N z).2 i]
  have : τ N z.2 = z.2 := by
    simp only [τ, div_self hN0.ne', min_eq_left z.2.2.2]
    exact projIcc_val _ _
  rw [this]

end FieldTheoryResults.DefectTriple
