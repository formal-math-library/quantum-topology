/-
Banach spaces of holonomy perturbations: two perturbations lie in one of them, and the value at a
connection is a continuous linear function.
-/
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Banach spaces of holonomy perturbations

The elements of a Banach space of holonomy perturbations are given by summable sequences.  At each
connection of the configuration space the value is a continuous linear function on the space.  Two
such spaces lie in a third one, so that any two holonomy perturbations can be joined by a line.

## Main results

* `ComplementaryLemmas.isPerturbationSpace_merge`: two Banach spaces of perturbations lie in one.
* `ComplementaryLemmas.exists_value`: the value at a connection.
* `ComplementaryLemmas.exists_common_space`: two perturbations lie in one Banach space.
-/

open scoped Quaternion
open SingularInstanton

noncomputable section

namespace ComplementaryLemmas

variable {V : Set ℍ[ℝ]} {g : Gram} {A₀ B : Form} {F F' : ℕ → Form → ℝ} {C C' : ℕ → ℝ}

/-- The bound of a pair in the seminorms of the smooth topology is monotone. -/
theorem hasHessianBound_mono {m m' : ℕ} {R R' : ℝ} {u : Pair} (h : HasHessianBound V g A₀ m R u)
    (hm : m' ≤ m) (hR : R ≤ R') : HasHessianBound V g A₀ m' R' u := fun l hl x hx =>
  (h l (hl.trans hm) x hx).trans hR

/-- Two Banach spaces of perturbations lie in one, given by the cylinder functions of both. -/
theorem isPerturbationSpace_merge (h : IsPerturbationSpace V g A₀ F C)
    (h' : IsPerturbationSpace V g A₀ F' C') :
    IsPerturbationSpace V g A₀ (fun n => Sum.elim F F' (Equiv.natSumNatEquivNat.symm n))
      fun n => Sum.elim C C' (Equiv.natSumNatEquivNat.symm n) := by
  have hC : ∀ i, 0 < Sum.elim C C' i := Sum.rec h.1 h'.1
  have hmax : ∀ (K K' : ℝ) i, K * Sum.elim C C' i ≤ max K K' * Sum.elim C C' i ∧
      K' * Sum.elim C C' i ≤ max K K' * Sum.elim C C' i := fun K K' i =>
    ⟨mul_le_mul_of_nonneg_right (le_max_left _ _) (hC i).le,
      mul_le_mul_of_nonneg_right (le_max_right _ _) (hC i).le⟩
  refine ⟨fun n => hC _, fun n => ?_, fun n => ?_, fun n => ?_, fun j => ?_, fun j => ?_,
    fun j m => ?_⟩
  · beta_reduce
    rcases Equiv.natSumNatEquivNat.symm n with i | i
    exacts [h.2.1 i, h'.2.1 i]
  · beta_reduce
    rcases Equiv.natSumNatEquivNat.symm n with i | i
    exacts [h.2.2.1 i, h'.2.2.1 i]
  · beta_reduce
    rcases Equiv.natSumNatEquivNat.symm n with i | i
    exacts [h.2.2.2.1 i, h'.2.2.2.1 i]
  · obtain ⟨K, hK⟩ := h.2.2.2.2.1 j
    obtain ⟨K', hK'⟩ := h'.2.2.2.2.1 j
    refine ⟨max K K', fun n B hB b hb hb' => ?_⟩
    beta_reduce
    rcases Equiv.natSumNatEquivNat.symm n with i | i
    exacts [(hK i B hB b hb hb').trans (hmax K K' (.inl i)).1,
      (hK' i B hB b hb hb').trans (hmax K K' (.inr i)).2]
  · obtain ⟨K, hK⟩ := h.2.2.2.2.2.1 j
    obtain ⟨K', hK'⟩ := h'.2.2.2.2.2.1 j
    refine ⟨max K K', fun n B hB b hb hb' => ?_⟩
    beta_reduce
    rcases Equiv.natSumNatEquivNat.symm n with i | i
    exacts [hasHessianBound_mono (hK i B hB b hb hb') le_rfl (hmax K K' (.inl i)).1,
      hasHessianBound_mono (hK' i B hB b hb hb') le_rfl (hmax K K' (.inr i)).2]
  · obtain ⟨p, hp⟩ := h.2.2.2.2.2.2 j m
    obtain ⟨p', hp'⟩ := h'.2.2.2.2.2.2 j m
    refine ⟨max p p', fun R => ?_⟩
    obtain ⟨K, hK⟩ := hp R
    obtain ⟨K', hK'⟩ := hp' R
    refine ⟨max K K', fun n B hB b hB' hb hb' => ?_⟩
    beta_reduce
    rcases Equiv.natSumNatEquivNat.symm n with i | i
    exacts [hasHessianBound_mono (hK i B hB b (hasHessianBound_mono hB' (le_max_left _ _) le_rfl) hb
        (hasHessianBound_mono hb' (le_max_left _ _) le_rfl)) le_rfl (hmax K K' (.inl i)).1,
      hasHessianBound_mono (hK' i B hB b (hasHessianBound_mono hB' (le_max_right _ _) le_rfl) hb
        (hasHessianBound_mono hb' (le_max_right _ _) le_rfl)) le_rfl (hmax K K' (.inr i)).2]

/-- The sequence of the weighted coordinates of an element of a Banach space of perturbations. -/
theorem memℓp_weighted {π : ℕ → ℝ} (hC : ∀ i, 0 < C i) (hπ : π ∈ perturbationSequences C) :
    Memℓp (fun i => C i * π i) 1 := by
  refine memℓp_gen (Summable.congr hπ fun i => ?_)
  simp [abs_of_pos (hC i)]

/-- A summable sequence divided by the weights is an element of the Banach space of perturbations. -/
theorem div_mem_perturbationSequences (hC : ∀ i, 0 < C i) (w : lp (fun _ : ℕ => ℝ) 1) :
    (fun i => w i / C i) ∈ perturbationSequences C := by
  have h := lp.memℓp w
  rw [memℓp_gen_iff (by norm_num)] at h
  refine Summable.congr (by simpa using h) fun i => ?_
  rw [abs_div, abs_of_pos (hC i), mul_div_cancel₀ _ (hC i).ne']

/-- At each connection of the configuration space the value of a perturbation is a continuous linear
function on the Banach space of perturbations. -/
theorem exists_value (h : IsPerturbationSpace V g A₀ F C) (hB : B ∈ configurationSpace V g A₀) :
    ∃ L : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] ℝ, ∀ w, L w = ∑' i, w i / C i * F i B := by
  obtain ⟨K, hK⟩ := h.exists_abs_tsum_le
  have hw := div_mem_perturbationSequences h.1
  have hs : ∀ w : lp (fun _ : ℕ => ℝ) 1, Summable fun i => w i / C i * F i B := fun w =>
    (h.summable_mul (hw w) hB).of_abs
  refine ⟨LinearMap.mkContinuous ⟨⟨fun w => ∑' i, w i / C i * F i B, fun w w' => ?_⟩,
    fun r w => ?_⟩ K fun w => ?_, fun w => rfl⟩
  · rw [← (hs w).tsum_add (hs w')]
    exact tsum_congr fun i => by rw [lp.coeFn_add, Pi.add_apply, add_div, add_mul]
  · refine (tsum_congr fun i => ?_).trans tsum_mul_left
    simp [lp.coeFn_smul, mul_div_assoc, mul_assoc]
  · refine (hK _ (hw w) B hB).trans_eq ?_
    rw [lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one, Real.norm_eq_abs]
    congr 1
    exact tsum_congr fun i => by
      rw [abs_div, abs_of_pos (h.1 i), mul_div_cancel₀ _ (h.1 i).ne']

/-- **Two holonomy perturbations lie in one Banach space of perturbations.** -/
theorem exists_common_space {f₀ f₁ : Form → ℝ} (h₀ : IsHolonomyPerturbation V g A₀ f₀)
    (h₁ : IsHolonomyPerturbation V g A₀ f₁) :
    ∃ F C, IsPerturbationSpace V g A₀ F C ∧ ∃ u u' : lp (fun _ : ℕ => ℝ) 1,
      (∀ B, ∑' i, u i / C i * F i B = f₀ B) ∧ ∀ B, ∑' i, u' i / C i * F i B = f₁ B := by
  obtain ⟨F, C, h, π, hπ, rfl⟩ := h₀
  obtain ⟨F', C', h', π', hπ', rfl⟩ := h₁
  have hm := isPerturbationSpace_merge h h'
  let e := Equiv.natSumNatEquivNat
  let D : ℕ → ℝ := fun n => Sum.elim C C' (e.symm n)
  let K : ℕ → Form → ℝ := fun n => Sum.elim F F' (e.symm n)
  let p : ℕ → ℝ := fun n => Sum.elim π 0 (e.symm n)
  let p' : ℕ → ℝ := fun n => Sum.elim 0 π' (e.symm n)
  have hg : Function.Injective fun i : ℕ => e (.inl i) := e.injective.comp Sum.inl_injective
  have hg' : Function.Injective fun i : ℕ => e (.inr i) := e.injective.comp Sum.inr_injective
  have h0 : ∀ n ∉ Set.range fun i : ℕ => e (.inl i), p n = 0 := fun n hn => by
    obtain ⟨i | i, rfl⟩ := e.surjective n
    exacts [(hn ⟨i, rfl⟩).elim, by simp [p]]
  have h0' : ∀ n ∉ Set.range fun i : ℕ => e (.inr i), p' n = 0 := fun n hn => by
    obtain ⟨i | i, rfl⟩ := e.surjective n
    exacts [by simp [p'], (hn ⟨i, rfl⟩).elim]
  have hp : p ∈ perturbationSequences D := by
    refine (hg.summable_iff fun n hn => by simp [h0 n hn]).1 (Summable.congr hπ fun i => ?_)
    simp [D, p]
  have hp' : p' ∈ perturbationSequences D := by
    refine (hg'.summable_iff fun n hn => by simp [h0' n hn]).1 (Summable.congr hπ' fun i => ?_)
    simp [D, p']
  have hs : ∀ B : Form, ∑' n, p n * K n B = ∑' i, π i * F i B := fun B => by
    refine (hg.tsum_eq fun n hn => ?_).symm.trans (tsum_congr fun i => by simp [K, p])
    by_contra h
    exact hn (by simp [h0 n h])
  have hs' : ∀ B : Form, ∑' n, p' n * K n B = ∑' i, π' i * F' i B := fun B => by
    refine (hg'.tsum_eq fun n hn => ?_).symm.trans (tsum_congr fun i => by simp [K, p'])
    by_contra h
    exact hn (by simp [h0' n h])
  exact ⟨K, D, hm, ⟨_, memℓp_weighted hm.1 hp⟩, ⟨_, memℓp_weighted hm.1 hp'⟩,
    fun B => (tsum_congr fun n => congrArg (· * K n B)
      (mul_div_cancel_left₀ (p n) (hm.1 n).ne')).trans (hs B),
    fun B => (tsum_congr fun n => congrArg (· * K n B)
      (mul_div_cancel_left₀ (p' n) (hm.1 n).ne')).trans (hs' B)⟩

end ComplementaryLemmas
