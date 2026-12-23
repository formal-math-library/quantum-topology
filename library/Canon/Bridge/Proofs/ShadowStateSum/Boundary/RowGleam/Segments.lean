/-
Changes along segments of an interval and the half turns of a triangle.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Finite
import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexTreeBands
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Changes along segments

When segments with disjoint insides cover an interval, the changes of a continuous function along
them add up to its change along the interval.  The half turns that the crossings of a row give a
triangle are those of the bands in it.

## Main results

* `Canon.ShadowRow.sum_sub_eq_sub`: the changes add up.
* `Canon.ShadowRow.rowHalves_eq_sum`: the half turns of a triangle, band by band.
-/

noncomputable section

open Set Filter Topology MeasureTheory Geometry Geometry.SimplicialComplex

namespace Canon.ShadowRow

/-- **The changes along segments add up**: segments in an interval with disjoint insides that
cover it. -/
theorem sum_sub_eq_sub {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a ≤ b) {lo hi : ι → ℝ}
    (hle : ∀ i, lo i ≤ hi i) (ha : ∀ i, a ≤ lo i) (hb : ∀ i, hi i ≤ b)
    (hdisj : Pairwise fun i j => Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j) (hi j)))
    (hcover : Icc a b ⊆ ⋃ i, Icc (lo i) (hi i)) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc a b)) :
    ∑ i, (φ (hi i) - φ (lo i)) = φ b - φ a := by
  classical
  let c : ι → ℝ → ℝ := fun i x => min (max x (lo i)) (hi i)
  have hc : ∀ i x, c i x ∈ Icc a b := fun i x =>
    ⟨le_min ((ha i).trans (le_max_right _ _)) ((ha i).trans (hle i)),
      (min_le_right _ _).trans (hb i)⟩
  let G : ℝ → ℝ := fun x => (∑ i, (φ (c i x) - φ (lo i))) - (φ x - φ a)
  have hG : ContinuousOn G (Icc a b) :=
    (continuousOn_finsetSum _ fun i _ => (hφ.comp (f := c i)
      (by fun_prop : Continuous (c i)).continuousOn fun x _ => hc i x).sub continuousOn_const).sub
        (hφ.sub continuousOn_const)
  have hder : ∀ x ∈ Ioo a b \ (range lo ∪ range hi), HasDerivAt G 0 x := by
    rintro x ⟨hx, hne⟩
    obtain ⟨i, hi'⟩ := mem_iUnion.1 (hcover (Ioo_subset_Icc_self hx))
    have hxi : x ∈ Ioo (lo i) (hi i) :=
      ⟨hi'.1.lt_of_ne fun e => hne (.inl ⟨i, e⟩), hi'.2.lt_of_ne fun e => hne (.inr ⟨i, e.symm⟩)⟩
    have hj : ∀ j, j ≠ i → ∀ᶠ y in 𝓝 x, c j y = c j x := fun j hji => by
      rcases lt_or_ge x (lo j) with h | h
      · filter_upwards [eventually_lt_nhds h] with y hy
        simp only [c, max_eq_right hy.le, max_eq_right h.le]
      · have h' : hi j ≤ x := not_lt.1 fun h' => Set.disjoint_left.1 (hdisj hji)
          ⟨h.lt_of_ne fun e => hne (.inl ⟨j, e⟩), h'⟩ hxi
        filter_upwards [eventually_gt_nhds (h'.lt_of_ne fun e => hne (.inr ⟨j, e⟩))] with y hy
        simp only [c, min_eq_right (hy.le.trans (le_max_left _ _)),
          min_eq_right (h'.trans (le_max_left _ _))]
    refine (hasDerivAt_const x (G x)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_all.2 fun j => eventually_imp_distrib_left.2 (hj j),
      isOpen_Ioo.mem_nhds hxi] with y hy hyi
    have hci : ∀ z ∈ Ioo (lo i) (hi i), c i z = z := fun z hz => by
      simp only [c, max_eq_left hz.1.le, min_eq_left hz.2.le]
    simp only [G]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hci y hyi, hci x hxi,
      Finset.sum_congr rfl fun j hj' => by rw [hy j (Finset.mem_erase.1 hj').1]]
    ring
  have h := integral_eq_of_hasDerivAt_off_countable_of_le G (fun _ => 0) hab
    ((finite_range lo).union (finite_range hi)).countable hG hder intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h
  have e0 : G a = 0 := by
    simp only [G, c, max_eq_right (ha _), min_eq_left (hle _), sub_self, Finset.sum_const_zero]
  have e1 : G b = ∑ i, (φ (hi i) - φ (lo i)) - (φ b - φ a) := by
    simp only [G, c, max_eq_left ((hle _).trans (hb _)), min_eq_right (hb _)]
  linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]

open Classical in
/-- **The half turns of a triangle**, band by band. -/
theorem rowHalves_eq_sum [Fintype (RowBlock ε F)] (Δ : Triangle T) :
    rowHalves ε F Δ = ∑ ξ, ∑ j : BlockBand ε F ξ,
      if bandTriangle ε F ξ j = Δ then (blockShape ε F ξ).halves j else 0 := by
  rw [rowHalves, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [finsum_eq_sum_of_fintype]
  have key : ∀ (s : RowShape) (i : Fin 10), ¬(i : ℕ) < s.arcCount → s.halves i = 0 := by
    intro s i
    cases s with
    | cross high a c => revert high a c i; decide
    | shift => revert i; decide
    | _ => intro; rfl
  rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.filter fun j : Fin 10 => (j : ℕ) < (blockShape ε F ξ).arcCount))
    fun j _ hj => by simp [key _ j (by simpa using hj)],
    Finset.sum_subtype _ (p := fun j : Fin 10 => (j : ℕ) < (blockShape ε F ξ).arcCount)
      (by simp)]
  rfl

end Canon.ShadowRow

end
