import Canon.Lemmas.CobordismProgram.Fold.SmallFunction
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Widths that avoid a proper bad set

Let `B` be a set of bad configurations over an open set `W`, proper over it, none of which has
size `0`.  Then there is a smooth positive width on `W` that, with its derivative and up to a
given factor, is below the size of every bad configuration.

## Main results

* `CobordismProgram.Fold.exists_width`: the width.
-/

open Set Filter
open scoped Topology ContDiff

namespace CobordismProgram.Fold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type*} [TopologicalSpace Y]

/-- Below the sizes of a proper family of configurations of positive size there is a continuous
function that is positive on the open set. -/
private theorem exists_continuous_below {W : Set E} (hW : IsOpen W) {π : Y → E} {size : Y → ℝ}
    (hπ : Continuous π) (hs : Continuous size) (hs0 : ∀ y, 0 ≤ size y) {B : Set Y}
    (hproper : ∀ K ⊆ W, IsCompact K → IsCompact (B ∩ {y | π y ∈ K ∧ size y ≤ 1}))
    (hgood : ∀ y ∈ B, π y ∈ W → size y ≠ 0) :
    ∃ δ : E → ℝ, Continuous δ ∧ (∀ q ∈ W, 0 < δ q ∧ δ q ≤ 1) ∧
      ∀ y ∈ B, δ (π y) ≤ size y := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let f : Y → E × ℝ := fun y => (π y, size y)
  let C : Set (E × ℝ) := closure (f '' B) ∪ univ ×ˢ {1}
  have hle : ∀ {q : E} {v : ℝ}, (q, v) ∈ C → Metric.infDist (q, (0 : ℝ)) C ≤ |v| :=
    fun {q v} hv => (Metric.infDist_le_dist_of_mem hv).trans_eq (by simp [Prod.dist_eq])
  refine ⟨fun q => Metric.infDist (q, (0 : ℝ)) C,
    (Metric.continuous_infDist_pt C).comp (continuous_id.prodMk continuous_const),
    fun q hq => ⟨?_, (hle (Or.inr ⟨mem_univ q, rfl⟩)).trans_eq abs_one⟩, fun y hy => ?_⟩
  · refine ((isClosed_closure.union (isClosed_univ.prod isClosed_singleton)).notMem_iff_infDist_pos
      ⟨(q, 1), Or.inr ⟨mem_univ q, rfl⟩⟩).1 ?_
    rintro (h | ⟨-, h⟩)
    · obtain ⟨K, hK, hqK, hKW⟩ := exists_compact_subset hW hq
      have hS : IsClosed (f '' (B ∩ {y | π y ∈ K ∧ size y ≤ 1})) :=
        ((hproper K hKW hK).image (hπ.prodMk hs)).isClosed
      have hnot : (q, (0 : ℝ)) ∉ f '' (B ∩ {y | π y ∈ K ∧ size y ≤ 1}) := by
        rintro ⟨y, ⟨hy, -⟩, he⟩
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
        exact hgood y hy ((show π y = q from h1) ▸ hq) h2
      have hN : (interior K ×ˢ Iio (1 : ℝ)) ∩ (f '' (B ∩ {y | π y ∈ K ∧ size y ≤ 1}))ᶜ ∈
          𝓝 (q, (0 : ℝ)) :=
        inter_mem ((isOpen_interior.prod isOpen_Iio).mem_nhds ⟨hqK, show (0 : ℝ) < 1 from one_pos⟩)
          (hS.isOpen_compl.mem_nhds hnot)
      obtain ⟨_, ⟨⟨hK', hlt⟩, hnS⟩, ⟨y, hy, rfl⟩⟩ := mem_closure_iff_nhds.1 h _ hN
      exact hnS ⟨y, ⟨hy, interior_subset hK', le_of_lt hlt⟩, rfl⟩
    · exact zero_ne_one h
  · exact (hle (Or.inl (subset_closure ⟨y, hy, rfl⟩))).trans_eq (abs_of_nonneg (hs0 y))

/-- A smooth width, positive on the open set and at most one, that with its derivative and up to
the factor `c` stays below the sizes of the bad configurations. -/
theorem exists_width {W : Set E} (hW : IsOpen W) {π : Y → E} {size : Y → ℝ}
    (hπ : Continuous π) (hs : Continuous size) (hs0 : ∀ y, 0 ≤ size y) {B : Set Y}
    (hproper : ∀ K ⊆ W, IsCompact K → IsCompact (B ∩ {y | π y ∈ K ∧ size y ≤ 1}))
    (hgood : ∀ y ∈ B, π y ∈ W → size y ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ (∀ q ∈ W, 0 < η q ∧ η q ≤ 1) ∧
      ∀ y ∈ B, π y ∈ W → c * η (π y) < size y ∧ c * ‖fderiv ℝ η (π y)‖ < size y := by
  obtain ⟨δ, hδc, hδ, hδB⟩ := exists_continuous_below hW hπ hs hs0 hproper hgood
  have hpos : ∀ q ∈ W, 0 < δ q / (c + 1) := fun q hq => div_pos (hδ q hq).1 (by linarith)
  obtain ⟨η, hη, hη0, hηle⟩ := exists_contDiff_small hW (hδc.div_const _).continuousOn hpos
  have key : ∀ y ∈ B, π y ∈ W → ∀ {u : ℝ}, u ≤ δ (π y) / (c + 1) → c * u < size y :=
    fun y hy hyW u hu => by
    refine lt_of_lt_of_le ?_ (hδB y hy)
    have h := (hpos _ hyW)
    have h2 : c * (δ (π y) / (c + 1)) + δ (π y) / (c + 1) = δ (π y) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hu hc]
  refine ⟨η, hη, fun q hq => ⟨hη0 q hq, (hηle q hq).1.trans ?_⟩,
    fun y hy hyW => ⟨key y hy hyW (hηle _ hyW).1, key y hy hyW (hηle _ hyW).2⟩⟩
  rw [div_le_one (by linarith)]
  linarith [(hδ q hq).2]

end CobordismProgram.Fold
