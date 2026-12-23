/-
Functions with bounded square means of values and differentials subconverge on boxes.
-/
import Canon.Lemmas.Analysis.AveragedPoincare
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Compactness on boxes

By the inequality of Poincaré on small cubes a function with bounded square mean of its
differential on a box is close in square mean to a step function on a fine grid, and the steps
are bounded by the square mean of the values.  So countably many sequences with such bounds have
one subsequence along which each is Cauchy in square mean on its box.

## Main results

* `BoxRellich.exists_subseq_l2_cauchy`: the subsequence.
-/

open Set Filter MeasureTheory Module
open scoped Topology ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace BoxRellich

variable {d : ℕ}

/-- The cube of index `j` of the grid of `m + 1` steps on a box. -/
private def cube (a b : Fin d → ℝ) (m : ℕ) (j : Fin d → Fin (m + 1)) : Set (Fin d → ℝ) :=
  univ.pi fun k => Ioo (a k + (j k : ℕ) * ((b k - a k) / (m + 1)))
    (a k + ((j k : ℕ) + 1) * ((b k - a k) / (m + 1)))

/-- The cubes lie in the box, are small and cover it up to null sets. -/
private theorem cube_properties {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (m : ℕ)
    (j : Fin d → Fin (m + 1)) :
    IsOpen (cube a b m j) ∧ (cube a b m j).Nonempty ∧ Convex ℝ (cube a b m j) ∧
      closure (cube a b m j) ⊆ Icc a b ∧
      (∀ x ∈ cube a b m j, ∀ y ∈ cube a b m j, ‖y - x‖ ≤ ‖b - a‖ / (m + 1)) ∧
      Bornology.IsBounded (cube a b m j) := by
  have hh : ∀ k, 0 < (b k - a k) / (m + 1) := fun k =>
    div_pos (sub_pos.2 (hab k)) (by positivity)
  have hsub : cube a b m j ⊆ Icc a b := fun x hx => by
    constructor <;> intro k <;> have h := hx k (mem_univ k)
    · have : 0 ≤ ((j k : ℕ) : ℝ) * ((b k - a k) / (m + 1)) := by
        have := (hh k).le
        positivity
      linarith [h.1]
    · have hj : ((j k : ℕ) : ℝ) + 1 ≤ m + 1 := by
        have : (j k : ℕ) ≤ m := Nat.le_of_lt_succ (j k).2
        exact_mod_cast Nat.succ_le_succ this
      have := mul_le_mul_of_nonneg_right hj (hh k).le
      rw [mul_div_cancel₀ _ (by positivity : (m : ℝ) + 1 ≠ 0)] at this
      linarith [h.2]
  refine ⟨isOpen_set_pi finite_univ fun k _ => isOpen_Ioo, ?_, convex_pi fun k _ => convex_Ioo _ _,
    (isClosed_Icc.closure_subset_iff).2 hsub, fun x hx y hy => ?_,
    (Metric.isBounded_Icc a b).subset hsub⟩
  · refine univ_pi_nonempty_iff.2 fun k => nonempty_Ioo.2 ?_
    linarith [hh k]
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have h1 := hx k (mem_univ k)
    have h2 := hy k (mem_univ k)
    have h3 : (b k - a k) / (m + 1) ≤ ‖b - a‖ / (m + 1) :=
      div_le_div_of_nonneg_right ((le_abs_self _).trans (norm_le_pi_norm (b - a) k)) (by positivity)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The cubes of one grid are disjoint. -/
private theorem pairwise_disjoint_cube {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (m : ℕ) :
    Pairwise (Function.onFun Disjoint (cube a b m)) := by
  intro j j' hne
  refine disjoint_left.2 fun x hx hx' => hne (funext fun k => Fin.ext ?_)
  have h := hx k (mem_univ k)
  have h' := hx' k (mem_univ k)
  have hh : 0 < (b k - a k) / (m + 1) := div_pos (sub_pos.2 (hab k)) (by positivity)
  have h1 : ((j k : ℕ) : ℝ) < (j' k : ℕ) + 1 :=
    lt_of_mul_lt_mul_right (by linarith [h.1, h'.2]) hh.le
  have h2 : ((j' k : ℕ) : ℝ) < (j k : ℕ) + 1 :=
    lt_of_mul_lt_mul_right (by linarith [h'.1, h.2]) hh.le
  norm_cast at h1 h2
  omega

/-- The cubes cover the box up to a null set. -/
private theorem box_ae_le_iUnion_cube {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (m : ℕ) :
    Icc a b ≤ᵐ[volume] ⋃ j, cube a b m j := by
  have hae : ∀ j : Fin d → Fin (m + 1), (Icc (fun k => a k + (j k : ℕ) * ((b k - a k) / (m + 1)))
      fun k => a k + ((j k : ℕ) + 1) * ((b k - a k) / (m + 1))) =ᵐ[volume] cube a b m j := fun j =>
    (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))).symm
  refine (LE.le.eventuallyLE fun x hx => ?_).trans
    (Filter.EventuallyEq.countable_iUnion hae).le
  have hh : ∀ k, 0 < (b k - a k) / (m + 1) := fun k =>
    div_pos (sub_pos.2 (hab k)) (by positivity)
  refine mem_iUnion.2 ⟨fun k => ⟨min m ⌊(x k - a k) / ((b k - a k) / (m + 1))⌋₊,
    Nat.lt_succ_of_le (min_le_left _ _)⟩, fun k => ?_, fun k => ?_⟩
  · have h0 : 0 ≤ (x k - a k) / ((b k - a k) / (m + 1)) :=
      div_nonneg (sub_nonneg.2 (hx.1 k)) (hh k).le
    have h1 := (le_div_iff₀ (hh k)).1 ((Nat.cast_le.2 (min_le_right m
      ⌊(x k - a k) / ((b k - a k) / (m + 1))⌋₊)).trans (Nat.floor_le h0))
    simp only
    linarith
  · simp only
    rcases le_total m ⌊(x k - a k) / ((b k - a k) / (m + 1))⌋₊ with h | h
    · rw [min_eq_left h, mul_div_cancel₀ _ (by positivity : (m : ℝ) + 1 ≠ 0)]
      linarith [hx.2 k]
    · rw [min_eq_right h]
      have := (div_le_iff₀ (hh k)).1 (Nat.lt_floor_add_one
        ((x k - a k) / ((b k - a k) / (m + 1)))).le
      linarith

/-- **The subsequence.**  Countably many sequences with bounded square means of values and
differentials on boxes have one subsequence along which each is Cauchy in square mean. -/
theorem exists_subseq_l2_cauchy {ι : Type*} [Countable ι] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {a b : ι → Fin d → ℝ} (hab : ∀ i k, a i k < b i k)
    {f : ι → ℕ → (Fin d → ℝ) → F} {C : ι → ℝ}
    (hf : ∀ i, ∀ᶠ n in atTop, ∃ V, IsOpen V ∧ Icc (a i) (b i) ⊆ V ∧ ContDiffOn ℝ 1 (f i n) V)
    (hC : ∀ i, ∀ᶠ n in atTop, ∫ x in Icc (a i) (b i), ‖f i n x‖ ^ 2 ≤ C i ∧
      ∫ x in Icc (a i) (b i), ‖fderiv ℝ (f i n) x‖ ^ 2 ≤ C i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ k ≥ N,
      ∫ x in Icc (a i) (b i), ‖f i (φ n) x - f i (φ k) x‖ ^ 2 ≤ ε := by
  classical
  have hfin : ∀ i m j, (volume (cube (a i) (b i) m j)).toReal ≠ 0 ∧
      volume (cube (a i) (b i) m j) ≠ ⊤ := fun i m j => by
    obtain ⟨ho, hne, -, -, -, hb⟩ := cube_properties (hab i) m j
    exact ⟨(ENNReal.toReal_pos (ho.measure_pos volume hne).ne' hb.measure_lt_top.ne).ne',
      hb.measure_lt_top.ne⟩
  set h : ι → ℕ → ℝ := fun i m => (‖b i - a i‖ / (m + 1)) ^ 2 * 2 ^ finrank ℝ (Fin d → ℝ)
  set B : (ι × Σ m, Fin d → Fin (m + 1)) → ℝ := fun q =>
    √((2 * |C q.1| + 2 * (h q.1 q.2.1 * |C q.1|)) /
      (volume (cube (a q.1) (b q.1) q.2.1 q.2.2)).toReal)
  have hcon : ∀ n (q : ι × Σ m, Fin d → Fin (m + 1)), ∃ c : F, ‖c‖ ≤ B q ∧
      (((∃ V, IsOpen V ∧ Icc (a q.1) (b q.1) ⊆ V ∧ ContDiffOn ℝ 1 (f q.1 n) V) ∧
        ∫ x in Icc (a q.1) (b q.1), ‖f q.1 n x‖ ^ 2 ≤ C q.1 ∧
        ∫ x in Icc (a q.1) (b q.1), ‖fderiv ℝ (f q.1 n) x‖ ^ 2 ≤ C q.1) →
      ∫ x in cube (a q.1) (b q.1) q.2.1 q.2.2, ‖f q.1 n x - c‖ ^ 2 ≤
        h q.1 q.2.1 * ∫ x in cube (a q.1) (b q.1) q.2.1 q.2.2, ‖fderiv ℝ (f q.1 n) x‖ ^ 2) := by
    rintro n ⟨i, m, j⟩
    by_cases hg : (∃ V, IsOpen V ∧ Icc (a i) (b i) ⊆ V ∧ ContDiffOn ℝ 1 (f i n) V) ∧
        ∫ x in Icc (a i) (b i), ‖f i n x‖ ^ 2 ≤ C i ∧
        ∫ x in Icc (a i) (b i), ‖fderiv ℝ (f i n) x‖ ^ 2 ≤ C i
    swap
    · exact ⟨0, norm_zero.trans_le (Real.sqrt_nonneg _), fun h => absurd h hg⟩
    obtain ⟨⟨V, hV, hsub, hfV⟩, h1, h2⟩ := hg
    obtain ⟨ho, hne, hc, hcl, hdiam, hbd⟩ := cube_properties (hab i) m j
    obtain ⟨c, hc'⟩ := AveragedPoincare.exists_constant volume hV ho hne hbd hc (hcl.trans hsub)
      hdiam hfV
    refine ⟨c, Real.le_sqrt_of_sq_le ?_, fun _ => hc'⟩
    have hsubU : cube (a i) (b i) m j ⊆ Icc (a i) (b i) := subset_closure.trans hcl
    have hi : IntegrableOn (fun x => ‖f i n x‖ ^ 2) (Icc (a i) (b i)) :=
      ((hfV.continuousOn.mono hsub).norm.pow 2).integrableOn_compact isCompact_Icc
    have hi' : IntegrableOn (fun x => ‖f i n x - c‖ ^ 2) (Icc (a i) (b i)) :=
      (((hfV.continuousOn.mono hsub).sub continuousOn_const).norm.pow 2).integrableOn_compact
        isCompact_Icc
    have hdi : IntegrableOn (fun x => ‖fderiv ℝ (f i n) x‖ ^ 2) (Icc (a i) (b i)) :=
      (((hfV.continuousOn_fderiv_of_isOpen hV le_rfl).mono hsub).norm.pow 2).integrableOn_compact
        isCompact_Icc
    have hint := setIntegral_mono_on (μ := volume) (f := fun _ => ‖c‖ ^ 2)
      (integrableOn_const (hfin i m j).2) (((hi.mono_set hsubU).const_mul 2).add
        ((hi'.mono_set hsubU).const_mul 2)) ho.measurableSet fun x _ => by
          rw [Pi.add_apply]
          have := pow_le_pow_left₀ (norm_nonneg _)
            (norm_le_norm_add_norm_sub' (u := c) (v := f i n x)) 2
          rw [norm_sub_rev] at this
          nlinarith [sq_nonneg (‖f i n x‖ - ‖f i n x - c‖)]
    rw [setIntegral_const, smul_eq_mul, measureReal_def,
      integral_add' ((hi.mono_set hsubU).const_mul 2) ((hi'.mono_set hsubU).const_mul 2),
      integral_const_mul, integral_const_mul] at hint
    rw [le_div_iff₀ (lt_of_le_of_ne ENNReal.toReal_nonneg (hfin i m j).1.symm)]
    have e1 := (setIntegral_mono_set hi (ae_of_all _ fun x => sq_nonneg _)
      hsubU.eventuallyLE).trans (h1.trans (le_abs_self _))
    have e2 := hc'.trans (mul_le_mul_of_nonneg_left ((setIntegral_mono_set hdi
      (ae_of_all _ fun x => sq_nonneg _) hsubU.eventuallyLE).trans (h2.trans (le_abs_self _)))
      (by positivity))
    simp only [h]
    linarith
  choose c hcB hcp using hcon
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_univ_pi fun q => isCompact_closedBall (0 : F) (B q))
    |>.tendsto_subseq (x := c) fun n q _ => mem_closedBall_zero_iff.2 (hcB n q)
  refine ⟨φ, hφ, fun i ε hε => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 6 * (h i m * |C i|) ≤ ε / 2 := by
    have hlim : Tendsto (fun m : ℕ => 6 * (h i m * |C i|)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ => ‖b i - a i‖ / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using (((h0.pow 2).mul_const _).mul_const |C i|).const_mul 6
    exact ((hlim.eventually (ge_mem_nhds (half_pos hε))).exists)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (((hf i).and (hC i)))
  have hz' : ∀ j, CauchySeq fun n => c (φ n) (i, ⟨m, j⟩) := fun j =>
    (((continuous_apply (i, (⟨m, j⟩ : Σ m, Fin d → Fin (m + 1)))).tendsto z).comp hz).cauchySeq
  set v : (Fin d → Fin (m + 1)) → ℝ := fun j => (volume (cube (a i) (b i) m j)).toReal
  set η := √(ε / (6 * (∑ j, v j + 1)))
  have hv : 0 ≤ ∑ j, v j := Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg
  have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
  choose N hN using fun j => Metric.cauchySeq_iff.1 (hz' j) η hη
  refine ⟨max N₀ (Finset.univ.sup N), fun n hn k hk => ?_⟩
  have hn0 : N₀ ≤ φ n := ((le_max_left _ _).trans hn).trans (hφ.id_le n)
  have hk0 : N₀ ≤ φ k := ((le_max_left _ _).trans hk).trans (hφ.id_le k)
  obtain ⟨hgn, hgn1⟩ := hN₀ _ hn0
  obtain ⟨hgk, hgk1⟩ := hN₀ _ hk0
  obtain ⟨Vn, hVn, hsn, hfn⟩ := id hgn
  obtain ⟨Vk, hVk, hsk, hfk⟩ := id hgk
  set g := fun x => ‖f i (φ n) x - f i (φ k) x‖ ^ 2
  have hcn : ContinuousOn (f i (φ n)) (Icc (a i) (b i)) := hfn.continuousOn.mono hsn
  have hck : ContinuousOn (f i (φ k)) (Icc (a i) (b i)) := hfk.continuousOn.mono hsk
  have hgi : IntegrableOn g (Icc (a i) (b i)) :=
    ((hcn.sub hck).norm.pow 2).integrableOn_compact isCompact_Icc
  have hU : ∀ j, cube (a i) (b i) m j ⊆ Icc (a i) (b i) := fun j =>
    subset_closure.trans (cube_properties (hab i) m j).2.2.2.1
  have hmeas : ∀ j, MeasurableSet (cube (a i) (b i) m j) := fun j =>
    (cube_properties (hab i) m j).1.measurableSet
  have hdf : ∀ {V : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → F}, IsOpen V → Icc (a i) (b i) ⊆ V →
      ContDiffOn ℝ 1 u V → IntegrableOn (fun x => ‖fderiv ℝ u x‖ ^ 2) (Icc (a i) (b i)) :=
    fun hV hs hu => (((hu.continuousOn_fderiv_of_isOpen hV le_rfl).mono hs).norm.pow 2)
      |>.integrableOn_compact isCompact_Icc
  have hsum : ∀ {u : (Fin d → ℝ) → ℝ}, IntegrableOn u (Icc (a i) (b i)) → (∀ x, 0 ≤ u x) →
      ∑ j, ∫ x in cube (a i) (b i) m j, u x ≤ ∫ x in Icc (a i) (b i), u x := fun hu hu0 => by
    rw [← integral_iUnion_fintype hmeas (pairwise_disjoint_cube (hab i) m) fun j =>
      hu.mono_set (hU j)]
    exact setIntegral_mono_set hu (ae_of_all _ hu0) (iUnion_subset hU).eventuallyLE
  calc ∫ x in Icc (a i) (b i), g x ≤ ∫ x in ⋃ j, cube (a i) (b i) m j, g x :=
        setIntegral_mono_set (hgi.mono_set (iUnion_subset hU)) (ae_of_all _ fun x => sq_nonneg _)
          (box_ae_le_iUnion_cube (hab i) m)
    _ = ∑ j, ∫ x in cube (a i) (b i) m j, g x :=
        integral_iUnion_fintype hmeas (pairwise_disjoint_cube (hab i) m) fun j =>
          hgi.mono_set (hU j)
    _ ≤ ∑ j, (3 * h i m * (∫ x in cube (a i) (b i) m j, ‖fderiv ℝ (f i (φ n)) x‖ ^ 2) +
          3 * h i m * (∫ x in cube (a i) (b i) m j, ‖fderiv ℝ (f i (φ k)) x‖ ^ 2) +
          3 * (η ^ 2 * v j)) := Finset.sum_le_sum fun j _ => by
        set cn := c (φ n) (i, ⟨m, j⟩)
        set ck := c (φ k) (i, ⟨m, j⟩)
        have e1 := hcp (φ n) (i, ⟨m, j⟩) ⟨hgn, hgn1⟩
        have e2 := hcp (φ k) (i, ⟨m, j⟩) ⟨hgk, hgk1⟩
        have hin : ∀ {u : (Fin d → ℝ) → F} (c : F), ContinuousOn u (Icc (a i) (b i)) →
            IntegrableOn (fun x => 3 * ‖u x - c‖ ^ 2) (cube (a i) (b i) m j) := fun c hu =>
          (((hu.sub continuousOn_const).norm.pow 2).integrableOn_compact isCompact_Icc
            |>.mono_set (hU j)).const_mul 3
        have hcd : ‖cn - ck‖ ^ 2 ≤ η ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [← dist_eq_norm]
          exact (hN j n ((Finset.le_sup (Finset.mem_univ j)).trans ((le_max_right _ _).trans hn)) k
            ((Finset.le_sup (Finset.mem_univ j)).trans ((le_max_right _ _).trans hk))).le
        have hint := setIntegral_mono_on (μ := volume) (hgi.mono_set (hU j))
          (((hin cn hcn).add (hin ck hck)).add
            (integrableOn_const (C := 3 * η ^ 2) (hfin i m j).2)) (hmeas j) fun x _ => by
              simp only [Pi.add_apply, g]
              have := pow_le_pow_left₀ (norm_nonneg _)
                ((norm_sub_le_norm_sub_add_norm_sub (f i (φ n) x) cn (f i (φ k) x)).trans
                  (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub cn ck (f i (φ k) x)))) 2
              rw [norm_sub_rev ck] at this
              nlinarith [sq_nonneg (‖f i (φ n) x - cn‖ - ‖cn - ck‖),
                sq_nonneg (‖f i (φ n) x - cn‖ - ‖f i (φ k) x - ck‖),
                sq_nonneg (‖cn - ck‖ - ‖f i (φ k) x - ck‖), hcd]
        rw [integral_add' ((hin cn hcn).add (hin ck hck)) (integrableOn_const (hfin i m j).2),
          integral_add' (hin cn hcn) (hin ck hck), integral_const_mul, integral_const_mul,
          setIntegral_const, smul_eq_mul, measureReal_def] at hint
        simp only [v]
        linarith
    _ ≤ ε := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum]
        have hh0 : 0 ≤ 3 * h i m := by positivity
        have s1 := mul_le_mul_of_nonneg_left (((hsum (hdf hVn hsn hfn) fun x => sq_nonneg _).trans
          hgn1.2).trans (le_abs_self _)) hh0
        have s2 := mul_le_mul_of_nonneg_left (((hsum (hdf hVk hsk hfk) fun x => sq_nonneg _).trans
          hgk1.2).trans (le_abs_self _)) hh0
        have s3 : 3 * (η ^ 2 * ∑ j, v j) ≤ ε / 2 := by
          rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div, ← mul_div_assoc,
            div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
        linarith

end BoxRellich

end
