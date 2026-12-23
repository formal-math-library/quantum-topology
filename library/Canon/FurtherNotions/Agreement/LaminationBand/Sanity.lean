/-
Tests for the bands of integer laminations.
-/
import Canon.Lemmas.MarkedSurface.Band.TorusValue
import Canon.Lemmas.FurtherNotions.Agreement.LaminationBand
import Canon.MarkedSurface.LoopBand.Sanity
import Canon.FurtherNotions.Agreement.LaminationBand

/-!
# Tests for the bands of integer laminations

* The empty lamination has the band `1`.
* A loop of weight `k` has its `k`-th bands, averages of diagrams; an arc of weight `k` has the
  `k`-th power of its class.
* Disjoint collections: the bands are multiplied.
* The band is unique.  On an oriented surface every integer lamination has one, and it is the
  element `MarkedSurface.band` that is given by Chebyshev polynomials (Proposition 4.8 of the
  source).
* Examples: a loop of weight `2` on the torus, where the band is `z² - 1` and not the bangle `z²`;
  two arcs of the plane; two isotopic arcs, which are no lamination.
-/

namespace FurtherNotions

open MarkedSurface LaminationSanity Set
open scoped TensorProduct

variable {S : Type*} [TopologicalSpace S] {M C : Set S} {μ ν : Set S →₀ ℕ} {k : ℕ}
  {x y : SkeinAlgebra M ⊗[ℤ] ℚ}

/-- The band of the empty lamination is `1`. -/
theorem isLaminationBand_zero_iff : IsLaminationBand M 0 x ↔ x = 1 := by
  simp [IsLaminationBand, isIntegerLamination_zero]

/-- A single loop of weight `k` has its `k`-th bands, the averages of diagrams. -/
theorem isLaminationBand_single_iff_isBand (h : IsIntegerLamination M (Finsupp.single C k))
    (hk : k ≠ 0) (hC : C ∩ M = ∅) :
    IsLaminationBand M (Finsupp.single C k) x ↔ IsBand M C k x := by
  simp only [IsLaminationBand, h, true_and, Finsupp.support_single _ hk, Finset.mem_singleton,
    forall_eq, Finsupp.single_eq_same, Finset.prod_singleton, hC, Set.not_nonempty_empty, false_and,
    or_false]
  exact ⟨fun ⟨b, hb, hx⟩ => hx ▸ hb, fun hx => ⟨fun _ => x, hx, rfl⟩⟩

/-- A single arc of weight `k` has the `k`-th power of its class as its band. -/
theorem isLaminationBand_single_iff_eq_pow (h : IsIntegerLamination M (Finsupp.single C k))
    (hk : k ≠ 0) (hC : (C ∩ M).Nonempty) :
    IsLaminationBand M (Finsupp.single C k) x ↔ x = (SkeinAlgebra.mk M C ^ k) ⊗ₜ[ℤ] (1 : ℚ) := by
  have hb : ∀ y, ¬ IsBand M C k y := fun y hy => hC.ne_empty hy.1.2.2.1
  simp only [IsLaminationBand, h, true_and, Finsupp.support_single _ hk, Finset.mem_singleton,
    forall_eq, Finsupp.single_eq_same, Finset.prod_singleton, hC, hb, false_or,
    Algebra.TensorProduct.tmul_pow, one_pow]
  exact ⟨fun ⟨b, hb, hx⟩ => hx.trans hb, fun hx => ⟨fun _ => x, hx, rfl⟩⟩

/-- The bands of two collections without a common curve are multiplied, if the curves of both
together are an integer lamination. -/
theorem IsLaminationBand.mul (hx : IsLaminationBand M μ x) (hy : IsLaminationBand M ν y)
    (hd : Disjoint μ.support ν.support) (h : IsIntegerLamination M (μ + ν)) :
    IsLaminationBand M (μ + ν) (x * y) := by
  classical
  obtain ⟨-, b, hb, rfl⟩ := hx
  obtain ⟨-, c, hc, rfl⟩ := hy
  have h1 : ∀ C ∈ μ.support, C ∉ ν.support := fun C hC => Finset.disjoint_left.1 hd hC
  refine ⟨h, fun C => if C ∈ μ.support then b C else c C, fun C hC => ?_, ?_⟩
  · rw [Finsupp.support_add_eq hd, Finset.mem_union] at hC
    by_cases hCμ : C ∈ μ.support
    · simp only [hCμ, if_true, Finsupp.add_apply, Finsupp.notMem_support_iff.1 (h1 C hCμ), add_zero]
      exact hb C hCμ
    · simp only [hCμ, if_false, Finsupp.add_apply, Finsupp.notMem_support_iff.1 hCμ, zero_add]
      exact hc C (hC.resolve_left hCμ)
  · rw [Finsupp.support_add_eq hd, Finset.prod_union hd]
    exact congrArg₂ _ (Finset.prod_congr rfl fun C hC => (if_pos hC).symm)
      (Finset.prod_congr rfl fun C hC => (if_neg fun h => h1 C h hC).symm)

section Agreement

variable [T2Space S]

/-- A lamination has at most one band. -/
theorem IsLaminationBand.unique (hM : IsClosed M) (hx : IsLaminationBand M μ x)
    (hy : IsLaminationBand M μ y) : x = y :=
  (hx.eq_band hM).trans (hy.eq_band hM).symm

/-- **Proposition 4.8 of the source, for laminations.**  On an oriented surface every integer
lamination has exactly one band in the sense of averages of diagrams, the element
`MarkedSurface.band` in which every loop of weight `k` enters with the Chebyshev polynomial `U_k` in
its class. -/
theorem isLaminationBand_iff_eq_band {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H S]
    [IsManifold I 1 S] (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E = 2)
    (hM : IsClosed M) (h : IsIntegerLamination M μ) :
    IsLaminationBand M μ x ↔ x = band M μ ⊗ₜ[ℤ] (1 : ℚ) := by
  rw [isLaminationBand_iff o hE hM, and_iff_right h]

end Agreement

section Examples

/-- On the torus the loop `Circle × {1}` with the weight `2` has the band `z² - 1`, where `z` is the
class of the loop (Example 4.2 of the source). -/
theorem isLaminationBand_torus_two_iff
    {x : SkeinAlgebra (∅ : Set (Circle × Circle)) ⊗[ℤ] ℚ} :
    IsLaminationBand ∅ (Finsupp.single {q : Circle × Circle | q.2 = 1} 2) x ↔
      x = (SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ 2 - 1) ⊗ₜ[ℤ] (1 : ℚ) := by
  have h : IsLaminationBand ∅ (Finsupp.single {q : Circle × Circle | q.2 = 1} 2)
      ((SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ 2 - 1) ⊗ₜ[ℤ] (1 : ℚ)) :=
    (isLaminationBand_single_iff_isBand (isIntegerLamination_torus_loop two_ne_zero) two_ne_zero
      (inter_empty _)).2 isBand_torus_two
  exact ⟨fun hx => hx.unique isClosed_empty h, fun hx => hx ▸ h⟩

/-- The band of this lamination is not its bangle `z²`. -/
theorem not_isLaminationBand_torus_two :
    ¬ IsLaminationBand ∅ (Finsupp.single {q : Circle × Circle | q.2 = 1} 2)
      ((SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ 2) ⊗ₜ[ℤ] (1 : ℚ)) := fun h => by
  obtain ⟨G, -, h1, h2⟩ := SkeinAlgebra.exists_addMonoidHom_rat_torus
  have h3 : (SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ 2) ⊗ₜ[ℤ] (1 : ℚ) =
      (SkeinAlgebra.mk ∅ {q : Circle × Circle | q.2 = 1} ^ 2 - 1) ⊗ₜ[ℤ] (1 : ℚ) + 1 ⊗ₜ[ℤ] 1 := by
    rw [← TensorProduct.add_tmul, sub_add_cancel]
  have h4 := congrArg G (h3.trans (congrArg (· + _) (isLaminationBand_torus_two_iff.1 h).symm))
  rw [map_add, h2, zero_add] at h4
  exact zero_ne_one (h4.trans h1)

/-- In the plane the two straight arcs from the marked point `0` to the marked points `1` and `i`,
with the weights `2` and `3`, have the band `⟨A⟩² ⟨B⟩³`. -/
theorem isLaminationBand_two_segments_iff
    {x : SkeinAlgebra ({0, 1, Complex.I} : Set ℂ) ⊗[ℤ] ℚ} :
    IsLaminationBand {0, 1, Complex.I} (Finsupp.single (segment ℝ (0 : ℂ) 1) 2 +
      Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3) x ↔
        x = (SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) 1) ^ 2 *
          SkeinAlgebra.mk {0, 1, Complex.I} (segment ℝ (0 : ℂ) Complex.I) ^ 3) ⊗ₜ[ℤ] (1 : ℚ) := by
  have h := isIntegerLamination_two_segments
  have hne : segment ℝ (0 : ℂ) 1 ≠ segment ℝ (0 : ℂ) Complex.I := fun h => by
    have h1 : (1 : ℂ) ∈ segment ℝ (0 : ℂ) Complex.I := h ▸ right_mem_segment ℝ (0 : ℂ) 1
    rw [mem_segment_zero_I] at h1
    simp at h1
  have hs := support_single_add_single hne two_ne_zero three_ne_zero
  have h0 : IsLaminationBand {0, 1, Complex.I} (Finsupp.single (segment ℝ (0 : ℂ) 1) 2 +
      Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3) _ :=
    ((isLaminationBand_single_iff_eq_pow (h.of_support_subset (by
        rw [hs, Finsupp.support_single _ two_ne_zero]; simp)) two_ne_zero
        ⟨0, left_mem_segment ℝ _ _, by simp⟩).2 rfl).mul
      ((isLaminationBand_single_iff_eq_pow (h.of_support_subset (by
        rw [hs, Finsupp.support_single _ three_ne_zero]; simp)) three_ne_zero
        ⟨0, left_mem_segment ℝ _ _, by simp⟩).2 rfl) (by
        rw [Finsupp.support_single _ two_ne_zero, Finsupp.support_single _ three_ne_zero]
        exact Finset.disjoint_singleton.2 hne) h
  have h1 := (Algebra.TensorProduct.tmul_mul_tmul (R := ℤ) (SkeinAlgebra.mk {0, 1, Complex.I}
    (segment ℝ (0 : ℂ) 1) ^ 2) (SkeinAlgebra.mk {0, 1, Complex.I}
      (segment ℝ (0 : ℂ) Complex.I) ^ 3) (1 : ℚ) 1).trans (by rw [one_mul])
  exact ⟨fun hx => (hx.unique (toFinite _).isClosed h0).trans h1, fun hx => (hx.trans h1.symm) ▸ h0⟩

/-- In the plane with the marked points `0` and `1` the straight arc and the arc of a parabola
between them are isotopic.  Together they are no lamination, so they have no band in this sense:
parallel copies are recorded by the weight of one arc. -/
theorem not_isLaminationBand_isotopic_arcs (x : SkeinAlgebra ({0, 1} : Set ℂ) ⊗[ℤ] ℚ) :
    ¬ IsLaminationBand {0, 1} (Finsupp.single (segment ℝ (0 : ℂ) 1) 1 +
      Finsupp.single {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} 1) x :=
  fun h => not_isIntegerLamination_isotopic_arcs h.1

end Examples

end FurtherNotions
