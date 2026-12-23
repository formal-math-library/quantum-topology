/-
Multilinear maps on barrelled spaces and the kernel theorem for spaces with frames.
-/
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The kernel theorem for barrelled spaces with frames

A multilinear map on barrelled spaces that is continuous in each argument is continuous along
sequences and grows at most polynomially.  If the spaces have frames with rapidly decreasing
coefficients, it is therefore a continuous linear map of the product of its arguments.

## Main results

* `KernelTheorem.exists_seminorm_bound`: uniform boundedness.
* `KernelTheorem.tendsto_of_continuous_update`: continuity along sequences.
* `KernelTheorem.exists_kernel`: the kernel theorem.
-/

open Filter Function Topology

namespace KernelTheorem

section Barrelled

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [BarrelledSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Uniform boundedness**: a pointwise bounded family of continuous linear maps is bounded by one
continuous seminorm. -/
theorem exists_seminorm_bound {ι : Type*} (T : ι → E →ₗ[ℝ] G) (hc : ∀ i, Continuous (T i))
    (hb : ∀ x, ∃ C, ∀ i, ‖T i x‖ ≤ C) :
    ∃ p : Seminorm ℝ E, Continuous p ∧ ∀ i x, ‖T i x‖ ≤ p x := by
  let q : ι → Seminorm ℝ E := fun i => (normSeminorm ℝ G).comp (T i)
  have hq : BddAbove (Set.range q) := by
    rw [Seminorm.bddAbove_range_iff]
    intro x
    obtain ⟨C, hC⟩ := hb x
    exact ⟨C, Set.forall_mem_range.2 hC⟩
  refine ⟨⨆ i, q i, ?_, fun i x => (le_ciSup hq i) x⟩
  rw [Seminorm.coe_iSup_eq hq]
  exact Seminorm.continuous_iSup q (fun i => continuous_norm.comp (hc i)) hq

omit [BarrelledSpace ℝ E] in
/-- A linear map that is bounded by a multiple of a continuous seminorm is continuous. -/
theorem continuous_of_norm_le [IsTopologicalAddGroup E] (T : E →ₗ[ℝ] G) {p : Seminorm ℝ E}
    (hp : Continuous p) {c : ℝ} (h : ∀ x, ‖T x‖ ≤ c * p x) : Continuous T := by
  refine continuous_of_continuousAt_zero T ?_
  rw [ContinuousAt, map_zero]
  exact squeeze_zero_norm h ((continuous_const.mul hp).tendsto' 0 0 (by simp))

end Barrelled

section Multilinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ i, AddCommGroup (E i)]
  [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
  [∀ i, BarrelledSpace ℝ (E i)] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [Fintype ι] in
/-- **A multilinear map on barrelled spaces that is continuous in each argument is continuous along
sequences.** -/
theorem tendsto_of_continuous_update [Finite ι] (F : MultilinearMap ℝ E G)
    (hF : ∀ a i, Continuous fun x => F (update a i x)) {v : ℕ → ∀ i, E i} {a : ∀ i, E i}
    (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (a i))) :
    Tendsto (fun n => F (v n)) atTop (𝓝 (F a)) := by
  have := Fintype.ofFinite ι
  have key : ∀ (s : Finset ι) (b : ∀ i, E i), Tendsto (fun n => F (s.piecewise (v n) b)) atTop
      (𝓝 (F (s.piecewise a b))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      intro b
      let T : ℕ → E i →ₗ[ℝ] G := fun n => F.toLinearMap (s.piecewise (v n) b) i
      have hT : ∀ n x, T n x = F (s.piecewise (v n) (update b i x)) := fun n x => by
        rw [← Finset.update_piecewise_of_notMem _ _ _ hi]
        rfl
      have hlim : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (F (s.piecewise a (update b i x)))) :=
        fun x => by simpa only [hT] using ih (update b i x)
      obtain ⟨p, hp, hpT⟩ := exists_seminorm_bound T (fun n => hF _ i) fun x => by
        obtain ⟨C, hC⟩ := (hlim x).norm.bddAbove_range
        exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
      have h0 : Tendsto (fun n => T n (v n i - a i)) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => hpT n _) <| by
          simpa [comp_def] using (hp.tendsto (0 : E i)).comp (tendsto_sub_nhds_zero_iff.2 (hv i))
      have h2 := h0.add (hlim (a i))
      rw [zero_add] at h2
      rw [Finset.piecewise_insert, Finset.update_piecewise_of_notMem _ _ _ hi]
      refine h2.congr fun n => ?_
      rw [← map_add, sub_add_cancel, hT, Finset.piecewise_insert,
        Finset.update_piecewise_of_notMem _ _ _ hi]
  simpa using key Finset.univ a

variable {Λ : ι → Type*} {w : ∀ i, Λ i → ℝ} {u : ∀ i, Λ i → E i}

/-- Such a map grows at most polynomially on families that do so. -/
theorem exists_norm_le_prod_pow (F : MultilinearMap ℝ E G)
    (hF : ∀ a i, Continuous fun x => F (update a i x)) (hw : ∀ i l, 0 < w i l)
    (hu : ∀ i (l : ℕ → Λ i), Tendsto (fun n => (w i (l n) ^ n)⁻¹ • u i (l n)) atTop (𝓝 0)) :
    ∃ (r : ℕ) (B : ℝ), ∀ l : ∀ i, Λ i, ‖F fun i => u i (l i)‖ ≤ B * ∏ i, w i (l i) ^ r := by
  rcases isEmpty_or_nonempty ι with he | ⟨⟨i₀⟩⟩
  · exact ⟨0, ‖F 0‖, fun l => by simp [Subsingleton.elim (fun i => u i (l i)) 0]⟩
  by_contra! h
  choose l hl using fun n : ℕ => h n 1
  have h1 := (tendsto_of_continuous_update F hF
    (v := fun n i => (w i (l n i) ^ n)⁻¹ • u i (l n i)) (a := 0) fun i => hu i fun n => l n i).norm
  rw [F.map_coord_zero i₀ rfl, norm_zero] at h1
  refine absurd (ge_of_tendsto h1 (Eventually.of_forall fun n => ?_)) one_pos.not_ge
  rw [F.map_smul_univ, norm_smul, norm_prod]
  have hp : 0 < ∏ i, w i (l n i) ^ n := Finset.prod_pos fun i _ => pow_pos (hw i _) n
  have h2 : ∏ i, ‖(w i (l n i) ^ n)⁻¹‖ = (∏ i, w i (l n i) ^ n)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [norm_inv, Real.norm_of_nonneg (pow_pos (hw i _) n).le]
  rw [h2, ← div_eq_inv_mul, one_le_div hp]
  simpa using (hl n).le

omit [DecidableEq ι] in
/-- The products of the terms of summable families are summable. -/
theorem summable_pi_prod {f : ∀ i, Λ i → ℝ} (h0 : ∀ i l, 0 ≤ f i l)
    (hf : ∀ i, Summable (f i)) : Summable fun l : ∀ i, Λ i => ∏ i, f i (l i) := by
  classical
  refine summable_of_sum_le (c := ∏ i, ∑' l, f i l)
    (fun l => Finset.prod_nonneg fun i _ => h0 i _) fun s => ?_
  calc ∑ l ∈ s, ∏ i, f i (l i)
      ≤ ∑ l ∈ Fintype.piFinset fun i => s.image fun l => l i, ∏ i, f i (l i) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun l hl => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hl)
          fun l _ _ => Finset.prod_nonneg fun i _ => h0 i _
    _ = ∏ i, ∑ l ∈ s.image fun l => l i, f i l := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i, ∑' l, f i l := Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun l _ => h0 i l)
        fun i _ => (hf i).sum_le_tsum _ fun l _ => h0 i l

/-- **The kernel theorem for spaces with frames.** Let each space `E i` have a countable frame `u i`
with coefficients `c i`, and let `H` have functionals `C l` whose value on the product `e x` is the
product of the coefficients of the `x i`. If the frames grow at most polynomially in a weight and
the values of the functionals decay rapidly, then every multilinear map that is continuous in each
argument is a continuous linear map of the product. -/
theorem exists_kernel [∀ i, Countable (Λ i)] [CompleteSpace G] {H : Type*} [AddCommGroup H]
    [Module ℝ H] [TopologicalSpace H] [IsTopologicalAddGroup H] [BarrelledSpace ℝ H]
    (F : MultilinearMap ℝ E G) (hF : ∀ a i, Continuous fun x => F (update a i x))
    (hw : ∀ i l, 0 < w i l) {d : ℕ} (hd : ∀ i, Summable fun l => (w i l ^ d)⁻¹)
    (hu : ∀ i (l : ℕ → Λ i), Tendsto (fun n => (w i (l n) ^ n)⁻¹ • u i (l n)) atTop (𝓝 0))
    {c : ∀ i, E i → Λ i → ℝ} (hc : ∀ i x, HasSum (fun l => c i x l • u i l) x)
    {C : (∀ i, Λ i) → H →ₗ[ℝ] ℝ} (hC : ∀ l, Continuous (C l))
    (hCr : ∀ (h : H) (r : ℕ), ∃ B, ∀ l, |C l h| ≤ B * ∏ i, (w i (l i) ^ r)⁻¹)
    {e : (∀ i, E i) → H} (he : ∀ x l, C l (e x) = ∏ i, c i (x i) (l i)) :
    ∃ T : H →ₗ[ℝ] G, Continuous T ∧ ∀ x, T (e x) = F x := by
  classical
  obtain ⟨r, B, hB⟩ := exists_norm_le_prod_pow F hF hw hu
  -- the series converges absolutely
  have hsum : ∀ h : H, Summable fun l : ∀ i, Λ i => ‖C l h • F fun i => u i (l i)‖ := fun h => by
    obtain ⟨B', hB'⟩ := hCr h (r + d)
    refine Summable.of_nonneg_of_le (fun l => norm_nonneg _) (fun l => ?_)
      ((summable_pi_prod (fun i l => (inv_pos.2 (pow_pos (hw i l) d)).le) hd).mul_left
        (B' * B))
    have hp : ∀ k, 0 < ∏ i, w i (l i) ^ k := fun k =>
      Finset.prod_pos fun i _ => pow_pos (hw i _) k
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul (hB' l) (hB l) (norm_nonneg _) ((abs_nonneg _).trans (hB' l))).trans_eq ?_
    simp only [Finset.prod_inv_distrib, pow_add, Finset.prod_mul_distrib]
    field_simp [(hp r).ne', (hp d).ne']
  have hsum' : ∀ h : H, Summable fun l : ∀ i, Λ i => C l h • F fun i => u i (l i) := fun h =>
    Summable.of_norm (hsum h)
  let T : H →ₗ[ℝ] G :=
    { toFun := fun h => ∑' l, C l h • F fun i => u i (l i)
      map_add' := fun h h' => by
        simp only [map_add, add_smul]
        exact (hsum' h).tsum_add (hsum' h')
      map_smul' := fun a h => by
        simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (hsum' h).tsum_const_smul a }
  refine ⟨T, ?_, fun x => ?_⟩
  · let S : Finset (∀ i, Λ i) → H →ₗ[ℝ] G := fun s =>
      ∑ l ∈ s, (C l).smulRight (F fun i => u i (l i))
    have hS : ∀ s h, S s h = ∑ l ∈ s, C l h • F fun i => u i (l i) := fun s h => by simp [S]
    obtain ⟨p, hp, hpS⟩ := exists_seminorm_bound S (fun s => by
      rw [show ⇑(S s) = fun h => ∑ l ∈ s, C l h • F fun i => u i (l i) from funext (hS s)]
      exact continuous_finsetSum _ fun l _ => (hC l).smul continuous_const) fun h =>
        ⟨∑' l, ‖C l h • F fun i => u i (l i)‖, fun s => by
          rw [hS]
          exact (norm_sum_le _ _).trans ((hsum h).sum_le_tsum _ fun l _ => norm_nonneg _)⟩
    have hpT : ∀ h, ‖T h‖ ≤ p h := fun h =>
      le_of_tendsto (hsum' h).hasSum.norm (Eventually.of_forall fun s => by
        rw [← hS]
        exact hpS s h)
    exact continuous_of_norm_le T hp fun h => (hpT h).trans_eq (one_mul _).symm
  · choose A hA using fun i => exists_seq_tendsto (atTop : Filter (Finset (Λ i)))
    have hlim := tendsto_of_continuous_update F hF
      (v := fun n i => ∑ l ∈ A i n, c i (x i) l • u i l) fun i => (hc i (x i)).comp (hA i)
    have hpi : Tendsto (fun n => Fintype.piFinset fun i => A i n) atTop atTop := by
      refine tendsto_atTop.2 fun s => ?_
      filter_upwards [eventually_all.2 fun i => tendsto_atTop.1 (hA i) (s.image fun l => l i)]
        with n hn l hl
      exact Fintype.mem_piFinset.2 fun i => hn i (Finset.mem_image_of_mem _ hl)
    refine tendsto_nhds_unique ((hsum' (e x)).hasSum.comp hpi) (hlim.congr fun n => ?_)
    rw [F.map_sum_finset]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [F.map_smul_univ, ← he x l]

end Multilinear

end KernelTheorem
