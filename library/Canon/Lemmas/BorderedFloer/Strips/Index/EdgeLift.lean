/-
Lifts of the squared phases of a field along the two edges.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.PushRatio
import Canon.Lemmas.BorderedFloer.Strips.Index.RectangleOrder

/-!
# The change of the phases along an edge

Suppose a real function gives the squares of the phases of a field of the line over an edge, and is
continuous there but for finitely many jumps by multiples of a turn.  Then the product of the
squares over the points of the edge has a continuous argument, whose change between two heights
beyond the jumps is that of the sum of the function over the fibres less the jumps.

## Main results

* `BorderedFloer.Strips.Index.BranchedCharts.range_endTop`,
  `BorderedFloer.Strips.Index.BranchedCharts.range_endBot`: the fibres at the ends.
* `BorderedFloer.Strips.Index.LineField.exists_edgeLift`: the lift.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function FloerAnalysis HeegaardFloer StripCover
open Complex (equivRealProdCLM ofPair)

noncomputable section

namespace BorderedFloer.Strips.Index

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ}

namespace BranchedCharts

variable (C : BranchedCharts X ι g)

/-- **High up** the charts at the upper end list the points of the fibre. -/
theorem range_endTop {w : ℂ} (hw : w ∈ closedStrip) (h : C.height ≤ w.im) :
    Injective (fun j => (C.chart (C.endTop j)).invFun w) ∧
      range (fun j => (C.chart (C.endTop j)).invFun w) = C.fibre w := by
  have hmem := fun j => (C.chart (C.endTop j)).map_target' (C.end_top j w hw h).1
  have hproj : ∀ j, C.proj ((C.chart (C.endTop j)).invFun w) = w := fun j => by
    rw [← C.proj_eq _ (C.end_unbranched j).1 (hmem j)]
    exact (C.chart _).right_inv' (C.end_top j w hw h).1
  refine ⟨fun a b hab => ?_, subset_antisymm (range_subset_iff.2 fun j =>
    ⟨disjoint_left.1 (C.disjoint_punctures _) (hmem j), hproj j⟩) fun q hq => ?_⟩
  · by_contra hne
    have h0 : C.psi (C.endTop a) ((C.chart (C.endTop b)).invFun w) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hs =>
        (C.end_top b w hw h).2.2 _ (C.end_injective.1.ne hne) (Or.inl hs)
    rw [← show (C.chart (C.endTop a)).invFun w = (C.chart (C.endTop b)).invFun w from hab,
      (C.end_top a w hw h).2.1] at h0
    exact one_ne_zero h0
  · obtain ⟨j, hj⟩ := (C.end_covers q hq.1).1 (by rwa [hq.2])
    refine ⟨j, ?_⟩
    show (C.chart (C.endTop j)).invFun w = q
    rw [← hq.2, ← C.proj_eq _ (C.end_unbranched j).1 hj]
    exact (C.chart _).left_inv' hj

/-- So far down at the lower end. -/
theorem range_endBot {w : ℂ} (hw : w ∈ closedStrip) (h : w.im ≤ -C.height) :
    Injective (fun j => (C.chart (C.endBot j)).invFun w) ∧
      range (fun j => (C.chart (C.endBot j)).invFun w) = C.fibre w := by
  have hmem := fun j => (C.chart (C.endBot j)).map_target' (C.end_bot j w hw h).1
  have hproj : ∀ j, C.proj ((C.chart (C.endBot j)).invFun w) = w := fun j => by
    rw [← C.proj_eq _ (C.end_unbranched j).2 (hmem j)]
    exact (C.chart _).right_inv' (C.end_bot j w hw h).1
  refine ⟨fun a b hab => ?_, subset_antisymm (range_subset_iff.2 fun j =>
    ⟨disjoint_left.1 (C.disjoint_punctures _) (hmem j), hproj j⟩) fun q hq => ?_⟩
  · by_contra hne
    have h0 : C.psi (C.endBot a) ((C.chart (C.endBot b)).invFun w) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hs =>
        (C.end_bot b w hw h).2.2 _ (C.end_injective.2.ne hne) (Or.inl hs)
    rw [← show (C.chart (C.endBot a)).invFun w = (C.chart (C.endBot b)).invFun w from hab,
      (C.end_bot a w hw h).2.1] at h0
    exact one_ne_zero h0
  · obtain ⟨j, hj⟩ := (C.end_covers q hq.1).2 (by rwa [hq.2])
    refine ⟨j, ?_⟩
    show (C.chart (C.endBot j)).invFun w = q
    rw [← hq.2, ← C.proj_eq _ (C.end_unbranched j).2 hj]
    exact (C.chart _).left_inv' hj

end BranchedCharts

variable {S S' : Linear.GluingSystem ι 1} {D : BranchedSystem X g S S'} [CompactSpace X]

/-- **The lift along an edge.** -/
theorem LineField.exists_edgeLift (v : LineField D) {e : ℝ} (he : e = 0 ∨ e = 1) (G : X → ℝ)
    (d : X → ℤ) (P : Finset X) (hd : ∀ q ∉ P, d q = 0)
    (hP : ∀ q ∈ P, q ∉ D.bot ∪ D.top ∧ (D.proj q).re = e)
    (hphase : ∀ q ∉ D.bot ∪ D.top, (D.proj q).re = e →
      v.phase q = Complex.exp ((G q : ℂ) * Complex.I))
    (hG : ∀ q ∉ D.bot ∪ D.top, (D.proj q).re = e → ContinuousWithinAt
      (fun p => G p + if (D.proj q).im < (D.proj p).im then 2 * π * d q else 0)
      {p | p ∉ D.bot ∪ D.top ∧ (D.proj p).re = e} q)
    {T : ℝ} (hT : ∀ q ∈ P, |(D.proj q).im| < T) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc (-T) T) ∧
      (∀ t ∈ Icc (-T) T, v.edgeSquare (ofPair (e, t)) = Complex.exp (L t)) ∧
      (L T).im - (L (-T)).im =
        ∑ᶠ q ∈ D.toBranchedCharts.fibre (ofPair (e, T)), G q -
          ∑ᶠ q ∈ D.toBranchedCharts.fibre (ofPair (e, -T)), G q + 2 * π * ∑ q ∈ P, (d q : ℝ) := by
  classical
  set C := D.toBranchedCharts
  have hes : ∀ t : ℝ, (e, t) ∈ strip := fun t => ⟨by rcases he with rfl | rfl <;> simp, trivial⟩
  have hof : ∀ t : ℝ, ofPair (e, t) = equivRealProdCLM.symm (e, t) := fun t =>
    (Complex.equivRealProdCLM_symm_apply (e, t)).symm
  have hsing : ∀ t : ℝ, ((e, t) : ℝ × ℝ) ∉ C.sing := fun t h => by
    obtain ⟨k, hk, hke⟩ := Finset.mem_image.1 h
    have h1 := congrArg Prod.fst hke
    simp only [Complex.equivRealProdCLM_apply] at h1
    have h2 := D.value_mem k hk
    rcases he with rfl | rfl
    · exact h2.1.ne' h1
    · exact h2.2.ne h1
  set S : ℝ → ℝ := fun t => ∑ᶠ q ∈ C.fibre (ofPair (e, t)), G q +
    2 * π * ∑ q ∈ P, (if (D.proj q).im < t then (d q : ℝ) else 0)
  -- local sheets at a height
  have hsheets : ∀ t₀ : ℝ, ∃ (U : Set ℝ) (n : ℕ) (p : Fin n → ℝ → X), U ∈ 𝓝 t₀ ∧
      (∀ a, ContinuousOn (p a) U) ∧ ∀ t ∈ U, Injective (fun a => p a t) ∧
        range (fun a => p a t) = C.fibre (ofPair (e, t)) := fun t₀ => by
    obtain ⟨W, hW, M, hM, -⟩ := D.exists_sheets_regular (hes t₀) (hsing t₀)
    refine ⟨(fun t => (e, t)) ⁻¹' W, M.count,
      fun a t => C.point (M.sheetChart a) (M.sheet a (e, t)),
      (M.isOpen.preimage (by fun_prop)).mem_nhds hW, fun a => ?_, fun t ht =>
        ⟨C.sheet_point_injective M ⟨ht, hes t⟩, by rw [C.range_sheet_point M hM ⟨ht, hes t⟩, hof]⟩⟩
    refine (C.chart (M.sheetChart a)).continuousOn_invFun.comp
      (equivRealProdCLM.symm.continuous.comp_continuousOn ((M.smooth a).continuousOn.comp
        (Continuous.continuousOn (by fun_prop)) fun t ht => ⟨ht, hes t⟩)) fun t ht => ?_
    exact (M.sheet_mem a (e, t) ⟨ht, hes t⟩).1
  have hScont : ∀ t₀, ContinuousAt S t₀ := fun t₀ => by
    obtain ⟨U, n, p, hU, hpc, hp⟩ := hsheets t₀
    have hpU : ∀ t ∈ U, ∀ a, p a t ∉ D.bot ∪ D.top ∧ (D.proj (p a t)).re = e ∧
        (D.proj (p a t)).im = t := fun t ht a => by
      obtain ⟨h1, h2⟩ : p a t ∈ C.fibre (ofPair (e, t)) := (hp t ht).2.subset (mem_range_self a)
      exact ⟨h1, by rw [h2]; simp, by rw [h2]; simp⟩
    have ht₀ : t₀ ∈ U := mem_of_mem_nhds hU
    -- the jumps at the height
    have hcol : ∑ a, d (p a t₀) = ∑ q ∈ P.filter (fun q => (D.proj q).im = t₀), d q := by
      rw [← Finset.sum_image (f := d) (g := fun a => p a t₀) fun a _ b _ h => (hp t₀ ht₀).1 h]
      refine (Finset.sum_subset (fun q hq => ?_) fun q hq hn => ?_).symm
      · obtain ⟨hqP, hqt⟩ := Finset.mem_filter.1 hq
        obtain ⟨a, ha⟩ : q ∈ range fun a => p a t₀ := by
          rw [(hp t₀ ht₀).2]
          exact ⟨(hP q hqP).1, Complex.ext (by simpa using (hP q hqP).2) (by simpa using hqt)⟩
        exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩
      · refine hd q fun hqP => hn (Finset.mem_filter.2 ⟨hqP, ?_⟩)
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hq
        exact (hpU t₀ ht₀ a).2.2
    have hrest : ∀ᶠ t in 𝓝 t₀, ∀ q ∈ P, (D.proj q).im ≠ t₀ →
        ((D.proj q).im < t ↔ (D.proj q).im < t₀) := P.eventually_all.2 fun q _ => by
      rcases lt_trichotomy (D.proj q).im t₀ with h | h | h
      · filter_upwards [Ioi_mem_nhds h] with t ht _ using iff_of_true ht h
      · exact .of_forall fun t hne => absurd h hne
      · filter_upwards [Iio_mem_nhds h] with t ht _ using iff_of_false (lt_asymm ht) (lt_asymm h)
    set K : ℝ := 2 * π * ∑ q ∈ P.filter (fun q => (D.proj q).im ≠ t₀),
      (if (D.proj q).im < t₀ then (d q : ℝ) else 0)
    have hform : S =ᶠ[𝓝 t₀] fun t => (∑ a, (G (p a t) +
        if (D.proj (p a t₀)).im < (D.proj (p a t)).im then 2 * π * d (p a t₀) else 0)) + K := by
      filter_upwards [hU, hrest] with t ht hr
      have hif : ∀ a, ((if (D.proj (p a t₀)).im < (D.proj (p a t)).im then
          2 * π * (d (p a t₀) : ℝ) else 0)) = if t₀ < t then 2 * π * (d (p a t₀) : ℝ) else 0 :=
        fun a => by rw [(hpU t₀ ht₀ a).2.2, (hpU t ht a).2.2]
      simp only [S, hif, Finset.sum_add_distrib]
      rw [← (hp t ht).2, finsum_mem_range (hp t ht).1, finsum_eq_sum_of_fintype, add_assoc]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not P (fun q => (D.proj q).im = t₀), mul_add]
      congr 1
      · rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2]]
        by_cases h : t₀ < t
        · simp only [if_pos h, ← Finset.mul_sum]
          congr 1
          exact_mod_cast hcol.symm
        · simp [h]
      · exact congrArg _ (Finset.sum_congr rfl fun q hq => if_congr
          (hr q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2) rfl rfl)
    refine (ContinuousAt.congr ?_ hform.symm)
    refine (tendsto_finsetSum _ fun a _ => ?_).add tendsto_const_nhds
    obtain ⟨h1, h2, -⟩ := hpU t₀ ht₀ a
    have h := (hG _ h1 h2).comp (f := p a) (hpc a t₀ ht₀)
      fun t ht => ⟨(hpU t ht a).1, (hpU t ht a).2.1⟩
    exact h.continuousAt hU
  refine ⟨fun t => (S t : ℂ) * Complex.I, fun t _ =>
    ((Complex.continuous_ofReal.continuousAt.comp (hScont t)).mul
      continuousAt_const).continuousWithinAt, fun t _ => ?_, ?_⟩
  · obtain ⟨U, n, p, hU, -, hp⟩ := hsheets t
    obtain ⟨hi, hr⟩ := hp t (mem_of_mem_nhds hU)
    have hph : ∀ a, v.phase (p a t) = Complex.exp ((G (p a t) : ℂ) * Complex.I) := fun a => by
      obtain ⟨h1, h2⟩ : p a t ∈ C.fibre (ofPair (e, t)) := hr.subset (mem_range_self a)
      exact hphase _ h1 (by rw [h2]; simp)
    have hint : Complex.exp (((2 * π * ∑ q ∈ P, (if (D.proj q).im < t then (d q : ℝ) else 0) :
        ℝ) : ℂ) * Complex.I) = 1 := by
      refine Complex.exp_eq_one_iff.2 ⟨∑ q ∈ P, if (D.proj q).im < t then d q else 0, ?_⟩
      push_cast
      simp only [apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_intCast, Complex.ofReal_zero]
      ring
    simp only [S]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, hint, mul_one, LineField.edgeSquare, ← hr,
      finprod_mem_range hi, finsum_mem_range hi, finprod_eq_prod_of_fintype,
      finsum_eq_sum_of_fintype, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    exact Finset.prod_congr rfl fun a _ => hph a
  · simp only [S, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero]
    rw [Finset.sum_congr rfl fun q hq => if_pos (abs_lt.1 (hT q hq)).2,
      Finset.sum_congr rfl (g := fun _ => (0 : ℝ)) fun q hq =>
        if_neg (lt_asymm (abs_lt.1 (hT q hq)).1), Finset.sum_const_zero]
    ring

end BorderedFloer.Strips.Index
