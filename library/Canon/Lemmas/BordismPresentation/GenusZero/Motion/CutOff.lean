/-
Cut-off perturbations of the identity of the plane, and linear maps made compactly supported.
-/
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UnitInterval

/-!
# Cut-off perturbations of the identity

A map `z ↦ z + r z`, with `r` small with small Lipschitz constant on a disc, is made the identity
outside the double disc by multiplying `r` with a plateau.  In small steps this also turns a
continuous family of invertible linear maps, joined to the identity, into a continuous family of
homeomorphisms of the plane with support in a prescribed disc, linear on a smaller one.

## Main results

* `BordismPresentation.GenusZero.exists_cutOff_family`: one cut-off perturbation.
* `BordismPresentation.GenusZero.exists_linear_family`: linear maps with compact support.
* `BordismPresentation.GenusZero.exists_disjoint_family`: families in disjoint discs put together.
-/

open Set Metric Function unitInterval
open scoped Topology NNReal

noncomputable section

namespace BordismPresentation.GenusZero

/-- A map differing from the identity by a contraction is a homeomorphism. -/
theorem exists_homeomorph_id_add {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {h : E → E} {K : ℝ≥0} (hK : K < 1) (hh : LipschitzWith K h) :
    ∃ Φ : E ≃ₜ E, ∀ x, Φ x = x + h x := by
  set f : E → E := fun x => x + h x with hf
  have hfg : ∀ x y, (1 - K : ℝ) * ‖x - y‖ ≤ ‖f x - f y‖ := by
    intro x y
    have h1 := hh.norm_sub_le x y
    have h2 : ‖x - y‖ ≤ ‖f x - f y‖ + ‖h x - h y‖ := by
      calc ‖x - y‖ = ‖(f x - f y) - (h x - h y)‖ := by simp only [hf]; congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hK' : (0 : ℝ) < 1 - K := sub_pos.2 (by exact_mod_cast hK)
  have hinj : Injective f := fun x y hxy => by
    have := hfg x y
    rw [hxy, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right
      (by linarith) hK' : ‖x - y‖ ≤ 0) (norm_nonneg _)))
  have hsurj : Surjective f := fun y => by
    have hc : ContractingWith K fun x => y - h x := by
      refine ⟨hK, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      simpa [dist_eq_norm, norm_sub_rev] using hh.dist_le_mul a b
    have : Nonempty E := ⟨0⟩
    exact ⟨hc.fixedPoint _, by
      have := hc.fixedPoint_isFixedPt
      simp only [IsFixedPt] at this
      show hc.fixedPoint _ + h (hc.fixedPoint _) = y
      conv_lhs => arg 1; rw [← this]
      exact sub_add_cancel y _⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨⟨e, continuous_id.add hh.continuous, ?_⟩, fun x => rfl⟩
  refine (LipschitzWith.of_dist_le_mul (K := ⟨(1 - K : ℝ)⁻¹, by positivity⟩)
    fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  have hab := hfg (e.symm a) (e.symm b)
  rw [show f (e.symm a) = a from e.apply_symm_apply a,
    show f (e.symm b) = b from e.apply_symm_apply b] at hab
  show _ ≤ (1 - K : ℝ)⁻¹ * _
  rw [inv_mul_eq_div, le_div_iff₀ hK', mul_comm]
  exact hab

/-- The plateau about `a`: one up to radius `δ`, zero from radius `2 δ` on, linear between. -/
def plateau (a : ℂ) (δ : ℝ) (x : ℂ) : ℝ :=
  max 0 (min 1 (2 - ‖x - a‖ / δ))

/-- A plateau takes values in the unit interval. -/
theorem plateau_mem_Icc (a : ℂ) (δ : ℝ) (x : ℂ) : plateau a δ x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- A plateau is one near its centre. -/
theorem plateau_of_le {a : ℂ} {δ : ℝ} (hδ : 0 < δ) {x : ℂ} (hx : ‖x - a‖ ≤ δ) :
    plateau a δ x = 1 := by
  have : ‖x - a‖ / δ ≤ 1 := (div_le_one hδ).2 hx
  rw [plateau, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- A plateau vanishes from twice its radius on. -/
theorem plateau_of_ge {a : ℂ} {δ : ℝ} (hδ : 0 < δ) {x : ℂ} (hx : 2 * δ ≤ ‖x - a‖) :
    plateau a δ x = 0 := by
  have : 2 ≤ ‖x - a‖ / δ := (le_div_iff₀ hδ).2 hx
  rw [plateau, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- A plateau is Lipschitz with constant the inverse of its radius. -/
theorem abs_plateau_sub_le (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (x y : ℂ) :
    |plateau a δ x - plateau a δ y| ≤ ‖x - y‖ / δ := by
  have h : |(2 - ‖x - a‖ / δ) - (2 - ‖y - a‖ / δ)| ≤ ‖x - y‖ / δ := by
    rw [show (2 - ‖x - a‖ / δ) - (2 - ‖y - a‖ / δ) = (‖y - a‖ - ‖x - a‖) / δ by ring, abs_div,
      abs_of_pos hδ]
    refine div_le_div_of_nonneg_right ?_ hδ.le
    simpa [norm_sub_rev x y] using abs_norm_sub_norm_le (y - a) (x - a)
  have h0 : 0 ≤ ‖x - y‖ / δ := by positivity
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using h0) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using h0) h)

/-- A plateau is continuous in its centre and argument. -/
theorem continuous_plateau (δ : ℝ) : Continuous fun q : ℂ × ℂ => plateau q.1 δ q.2 := by
  unfold plateau
  fun_prop

/-- The cut-off of `r` about `a`. -/
def cutOff (a : ℂ) (δ : ℝ) (r : ℂ → ℂ) (x : ℂ) : ℂ :=
  plateau a δ x • r x

/-- The Lipschitz bound of a cut-off map. -/
theorem norm_cutOff_sub_le {a : ℂ} {δ : ℝ} (hδ : 0 < δ) {r : ℂ → ℂ} {K M : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x ∈ closedBall a (2 * δ), ∀ y ∈ closedBall a (2 * δ), ‖r x - r y‖ ≤ K * ‖x - y‖)
    (hM : ∀ x ∈ closedBall a (2 * δ), ‖r x‖ ≤ M) (x y : ℂ) :
    ‖cutOff a δ r x - cutOff a δ r y‖ ≤ (K + M / δ) * ‖x - y‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a (mem_closedBall_self (by linarith)))
  have one : ∀ u v, ‖u - a‖ ≤ 2 * δ → ¬‖v - a‖ ≤ 2 * δ →
      ‖cutOff a δ r u - cutOff a δ r v‖ ≤ (K + M / δ) * ‖u - v‖ := by
    intro u v hu hv
    rw [cutOff, cutOff, plateau_of_ge hδ (le_of_not_ge hv), zero_smul, sub_zero, norm_smul,
      Real.norm_eq_abs]
    have h1 := abs_plateau_sub_le a hδ u v
    rw [plateau_of_ge hδ (le_of_not_ge hv), sub_zero] at h1
    calc |plateau a δ u| * ‖r u‖ ≤ ‖u - v‖ / δ * M :=
          mul_le_mul h1 (hM u (mem_closedBall_iff_norm.2 hu)) (norm_nonneg _) (by positivity)
      _ ≤ (K + M / δ) * ‖u - v‖ := by
          rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm M]
          exact le_add_of_nonneg_left (by positivity)
  by_cases hx : ‖x - a‖ ≤ 2 * δ <;> by_cases hy : ‖y - a‖ ≤ 2 * δ
  · have hx' := mem_closedBall_iff_norm.2 hx
    have hy' := mem_closedBall_iff_norm.2 hy
    have e : cutOff a δ r x - cutOff a δ r y =
        plateau a δ x • (r x - r y) + (plateau a δ x - plateau a δ y) • r y := by
      rw [cutOff, cutOff, smul_sub, sub_smul]; abel
    rw [e, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (plateau_mem_Icc a δ x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (plateau_mem_Icc a δ x).2).trans
        (hK x hx' y hy')
    · rw [norm_smul, Real.norm_eq_abs]
      calc |plateau a δ x - plateau a δ y| * ‖r y‖ ≤ ‖x - y‖ / δ * M :=
            mul_le_mul (abs_plateau_sub_le a hδ x y) (hM y hy') (norm_nonneg _) (by positivity)
        _ = M / δ * ‖x - y‖ := by ring
  · exact one x y hx hy
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact one y x hy hx
  · simp only [cutOff, plateau_of_ge hδ (le_of_not_ge hx), plateau_of_ge hδ (le_of_not_ge hy),
      zero_smul, sub_self, norm_zero]
    positivity

/-- A small perturbation of the identity, with small Lipschitz constant on a moving disc, is cut
off: a continuous family of homeomorphisms equal to it on the disc, fixed outside the double
disc. -/
theorem exists_cutOff_family {T : Type*} [TopologicalSpace T] {a : T → ℂ} (ha : Continuous a)
    {δ : ℝ} (hδ : 0 < δ) {r : T → ℂ → ℂ} (hr : Continuous fun q : T × ℂ => r q.1 q.2) {K M : ℝ}
    (hK0 : 0 ≤ K) (hKM : K + M / δ < 1)
    (hK : ∀ t, ∀ x ∈ closedBall (a t) (2 * δ), ∀ y ∈ closedBall (a t) (2 * δ),
      ‖r t x - r t y‖ ≤ K * ‖x - y‖)
    (hM : ∀ t, ∀ x ∈ closedBall (a t) (2 * δ), ‖r t x‖ ≤ M) :
    ∃ Φ : T → ℂ ≃ₜ ℂ, Continuous (fun q : T × ℂ => Φ q.1 q.2) ∧
      (∀ t x, ‖x - a t‖ ≤ δ → Φ t x = x + r t x) ∧
      (∀ t x, 2 * δ ≤ ‖x - a t‖ → Φ t x = x) ∧
      ∀ t, (∀ x ∈ closedBall (a t) (2 * δ), r t x = 0) → Φ t = 1 := by
  have h : ∀ t, ∃ Φ : ℂ ≃ₜ ℂ, ∀ x, Φ x = x + cutOff (a t) δ (r t) x := by
    intro t
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t _ (mem_closedBall_self (by linarith)))
    refine exists_homeomorph_id_add (K := ⟨K + M / δ, by positivity⟩) (by exact_mod_cast hKM)
      (LipschitzWith.of_dist_le_mul fun x y => ?_)
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_cutOff_sub_le hδ hK0 (hK t) (hM t) x y
  choose Φ hΦ using h
  refine ⟨Φ, ?_, fun t x hx => ?_, fun t x hx => ?_, fun t ht => Homeomorph.ext fun x => ?_⟩
  · simp only [hΦ, cutOff]
    exact continuous_snd.add (((continuous_plateau δ).comp
      ((ha.comp continuous_fst).prodMk continuous_snd)).smul hr)
  · rw [hΦ, cutOff, plateau_of_le hδ hx, one_smul]
  · rw [hΦ, cutOff, plateau_of_ge hδ hx, zero_smul, add_zero]
  · rw [hΦ, cutOff]
    by_cases hx : ‖x - a t‖ ≤ 2 * δ
    · rw [ht x (mem_closedBall_iff_norm.2 hx), smul_zero, add_zero]
      rfl
    · rw [plateau_of_ge hδ (le_of_not_ge hx), zero_smul, add_zero]
      rfl

/-- A continuous family of invertible linear maps, joined to the identity, gives a continuous
family of homeomorphisms of the plane with support in a prescribed disc, equal to the linear maps
on a smaller one. -/
theorem exists_linear_family {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {L L' : T → I → ℂ →L[ℝ] ℂ} (hL : Continuous fun q : T × I => L q.1 q.2)
    (hL' : Continuous fun q : T × I => L' q.1 q.2) (hinv : ∀ t u w, L t u (L' t u w) = w)
    (h0 : ∀ t, L t 0 = 1) (p : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∃ Φ : T → ℂ ≃ₜ ℂ, Continuous (fun q : T × ℂ => Φ q.1 q.2) ∧
      (∀ t x, ‖x - p‖ ≤ ε → Φ t x = p + L t 1 (x - p)) ∧
      (∀ t x, δ ≤ ‖x - p‖ → Φ t x = x) ∧ ∀ t, (∀ u, L t u = 1) → Φ t = 1 := by
  -- the change between two moments, near the identity on a strip about the diagonal
  set D : T × (I × I) → ℂ →L[ℝ] ℂ := fun q => (L q.1 q.2.2).comp (L' q.1 q.2.1) - 1 with hD
  have hDc : Continuous D :=
    ((hL.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).clm_comp
      (hL'.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).sub continuous_const
  have hopen : IsOpen {q | ‖D q‖ < 1 / 5} := isOpen_lt hDc.norm continuous_const
  have hdiag : (univ : Set T) ×ˢ diagonal I ⊆ {q | ‖D q‖ < 1 / 5} := by
    rintro ⟨t, u, v⟩ ⟨-, rfl : u = v⟩
    have : D (t, u, u) = 0 := by
      ext w
      simp [hD, hinv]
    simp [this]
  obtain ⟨W, V, -, hV, hW, hdV, hWV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_diagonal hopen hdiag
  obtain ⟨η, hη, hηV⟩ : ∃ η > 0, ∀ u v : I, dist u v < η → (u, v) ∈ V := by
    obtain ⟨η, hη, h⟩ := lebesgue_number_lemma_of_metric (s := diagonal I)
      isCompact_diagonal (c := fun _ : Unit => V) (fun _ => hV)
      (fun q hq => mem_iUnion.2 ⟨(), hdV hq⟩)
    refine ⟨η, hη, fun u v huv => ?_⟩
    obtain ⟨-, hi⟩ := h (u, u) rfl
    exact hi (by simpa [Prod.dist_eq, hη, dist_comm] using huv)
  obtain ⟨B, hB⟩ := (isCompact_range hL.norm).bddAbove
  have hB' : ∀ t u, ‖L t u‖ ≤ max B 1 := fun t u =>
    (hB ⟨(t, u), rfl⟩).trans (le_max_left _ _)
  have hB0 : 0 < max B 1 := lt_max_of_lt_right one_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  let u : ℕ → I := fun k => projIcc 0 1 zero_le_one ((k : ℝ) / (N + 1))
  refine ⟨δ / 2 / max B 1, by positivity, ?_, ?_⟩
  · refine (div_le_self (by positivity) (le_max_right _ _)).trans (by linarith)
  suffices h : ∀ k, k ≤ N + 1 → ∃ Φ : T → ℂ ≃ₜ ℂ, Continuous (fun q : T × ℂ => Φ q.1 q.2) ∧
      (∀ t x, ‖x - p‖ ≤ δ / 2 / max B 1 → Φ t x = p + L t (u k) (x - p)) ∧
      (∀ t x, δ ≤ ‖x - p‖ → Φ t x = x) ∧ ∀ t, (∀ u, L t u = 1) → Φ t = 1 by
    have hlast : u (N + 1) = 1 := by
      simp only [u, Nat.cast_add, Nat.cast_one]
      rw [div_self (by positivity), projIcc_right]
      rfl
    simpa [hlast] using h (N + 1) le_rfl
  intro k hk
  induction k with
  | zero =>
    have hz : u 0 = 0 := by simp [u]
    exact ⟨fun _ => 1, continuous_snd, fun t x _ => by simp [hz, h0], fun _ _ _ => rfl,
      fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨Φ, hΦc, hΦ, hΦo, hΦ1⟩ := ih (by omega)
    have hclose : dist (u k) (u (k + 1)) < η := by
      refine lt_of_le_of_lt ?_ hN
      rw [Subtype.dist_eq, Real.dist_eq]
      refine (abs_projIcc_sub_projIcc zero_le_one).trans_eq ?_
      push_cast
      rw [← sub_div, show (k : ℝ) - (k + 1) = -1 by ring, neg_div, abs_neg,
        abs_of_pos (by positivity)]
    have hsmall : ∀ t, ‖D (t, u k, u (k + 1))‖ ≤ 1 / 5 := fun t =>
      le_of_lt (hWV ⟨hW (mem_univ t), hηV _ _ hclose⟩)
    obtain ⟨Ψ, hΨc, hΨ, hΨo, hΨ1⟩ := exists_cutOff_family (T := T) (a := fun _ => p)
      continuous_const (half_pos hδ) (r := fun t x => D (t, u k, u (k + 1)) (x - p))
      ((hDc.comp (continuous_fst.prodMk continuous_const)).clm_apply
        (continuous_snd.sub continuous_const))
      (K := 1 / 5) (M := 1 / 5 * δ) (by norm_num)
      (by rw [mul_div_assoc, div_div_eq_mul_div]; field_simp; norm_num)
      (fun t x _ y _ => by
        rw [← map_sub, sub_sub_sub_cancel_right]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hsmall t) (norm_nonneg _)))
      (fun t x hx => by
        refine (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hsmall t) ?_ (norm_nonneg _) (by norm_num))
        simpa [mul_div_cancel₀] using mem_closedBall_iff_norm.1 hx)
    refine ⟨fun t => Ψ t * Φ t, hΨc.comp (continuous_fst.prodMk hΦc), fun t x hx => ?_,
      fun t x hx => ?_, fun t ht => ?_⟩
    · show Ψ t (Φ t x) = _
      have hin : ‖Φ t x - p‖ ≤ δ / 2 := by
        rw [hΦ t x hx, add_sub_cancel_left]
        calc ‖L t (u k) (x - p)‖ ≤ ‖L t (u k)‖ * ‖x - p‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ max B 1 * (δ / 2 / max B 1) :=
              mul_le_mul (hB' _ _) hx (norm_nonneg _) hB0.le
          _ = δ / 2 := mul_div_cancel₀ _ hB0.ne'
      have hleft : L' t (u k) (L t (u k) (x - p)) = x - p := by
        have hs : Surjective (L t (u k)) := fun w => ⟨_, hinv t (u k) w⟩
        have hi : Injective (L t (u k)) :=
          (LinearMap.injective_iff_surjective (f := (L t (u k)).toLinearMap)).2 hs
        exact hi (hinv _ _ _)
      rw [hΨ t _ hin, hΦ t x hx, add_sub_cancel_left]
      simp only [hD, sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
        hleft]
      abel
    · show Ψ t (Φ t x) = x
      rw [hΦo t x hx, hΨo t x (by linarith)]
    · show Ψ t * Φ t = 1
      rw [hΦ1 t ht, mul_one]
      refine hΨ1 t fun x _ => ?_
      have : L' t (u k) (x - p) = x - p := by simpa [ht] using hinv t (u k) (x - p)
      simp [hD, ht, this]

/-- Families supported in pairwise disjoint open discs are put together. -/
theorem exists_disjoint_family {T ι : Type*} [TopologicalSpace T] [Fintype ι] (a : T → ι → ℂ)
    (δ : ℝ) (hdisj : ∀ t i j, i ≠ j → Disjoint (ball (a t i) δ) (ball (a t j) δ))
    (Φ : ι → T → ℂ ≃ₜ ℂ) (hc : ∀ i, Continuous fun q : T × ℂ => Φ i q.1 q.2)
    (hfix : ∀ i t x, x ∉ ball (a t i) δ → Φ i t x = x) :
    ∃ Ψ : T → ℂ ≃ₜ ℂ, Continuous (fun q : T × ℂ => Ψ q.1 q.2) ∧
      (∀ i t x, x ∈ ball (a t i) δ → Ψ t x = Φ i t x) ∧
      (∀ t x, (∀ i, x ∉ ball (a t i) δ) → Ψ t x = x) ∧ ∀ t, (∀ i, Φ i t = 1) → Ψ t = 1 := by
  classical
  suffices h : ∀ s : Finset ι, ∃ Ψ : T → ℂ ≃ₜ ℂ, Continuous (fun q : T × ℂ => Ψ q.1 q.2) ∧
      (∀ i ∈ s, ∀ t x, x ∈ ball (a t i) δ → Ψ t x = Φ i t x) ∧
      (∀ t x, (∀ i ∈ s, x ∉ ball (a t i) δ) → Ψ t x = x) ∧
      ∀ t, (∀ i, Φ i t = 1) → Ψ t = 1 by
    obtain ⟨Ψ, h1, h2, h3, h4⟩ := h Finset.univ
    exact ⟨Ψ, h1, fun i => h2 i (Finset.mem_univ i), fun t x hx => h3 t x fun i _ => hx i, h4⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, continuous_snd, by simp, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | @insert j s hj ih =>
    obtain ⟨Ψ, h1, h2, h3, h4⟩ := ih
    refine ⟨fun t => Φ j t * Ψ t, (hc j).comp (continuous_fst.prodMk h1),
      fun i hi t x hx => ?_, fun t x hx => ?_, fun t ht => by
        show Φ j t * Ψ t = 1
        rw [h4 t ht, ht j, mul_one]⟩
    · show Φ j t (Ψ t x) = _
      rcases Finset.mem_insert.1 hi with rfl | his
      · rw [h3 t x fun k hk hxk => (hdisj t i k (fun e => hj (e ▸ hk))).le_bot ⟨hx, hxk⟩]
      · rw [h2 i his t x hx, hfix j]
        intro hxj
        have hmem : Φ i t x ∈ ball (a t i) δ := by
          by_contra hout
          have := (Φ i t).injective (hfix i t _ hout)
          exact hout (this.symm ▸ hx)
        exact (hdisj t i j (fun e => hj (e ▸ his))).le_bot ⟨hmem, hxj⟩
    · show Φ j t (Ψ t x) = x
      rw [h3 t x fun i hi => hx i (Finset.mem_insert_of_mem hi),
        hfix j t x (hx j (Finset.mem_insert_self j s))]

end BordismPresentation.GenusZero
