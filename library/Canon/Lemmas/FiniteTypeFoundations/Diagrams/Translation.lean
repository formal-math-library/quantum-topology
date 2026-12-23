import Canon.Lemmas.FiniteTypeFoundations.Diagrams.MixExp
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingProduct

/-!
# The translation rule of Gaussian gluing

In each degree of the result, gluing a diagram times the exponential of struts from glued to kept
colours is the exponential of the induced struts times the gluing of the shifted diagram.

## Main definitions and results

* `DiagramSpace.expShift`: a truncated exponential of the struts of a shift.
* `DiagramSpace.degreeProj_wick_expShift`: the translation rule.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C S ι : Type} [Fintype ι]
  (w : Sym2 S → k) (r : ι → k) (a : ι → S) (c : ι → C)

/-- The induced struts have degree one. -/
theorem shiftQuad_mem_degreePart : shiftQuad w r a c ∈ degreePart k C 1 :=
  Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (strut_mem_degreePart _ _)

/-- A product with a high power of an element of degree one has no term of low degree. -/
theorem degreeProj_pow_mul_eq_zero {q : DiagramSpace k C} (hq : q ∈ degreePart k C 1) {m i : ℕ}
    (hi : m < i) (y : DiagramSpace k C) : degreeProj m (q ^ i * y) = 0 := by
  rw [degreeProj_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  have hqi : q ^ i ∈ degreePart k C i := by
    have h := SetLike.pow_mem_graded i hq
    rwa [smul_eq_mul, mul_one] at h
  rw [degreeProj_eq_zero (show i ≠ p.1 by omega) hqi, zero_mul]

variable [Algebra ℚ k]

/-- The terms of degree less than `N` of the exponential of the struts of a shift. -/
def expShift (N : ℕ) : DiagramSpace k (C ⊕ S) :=
  ∑ n ∈ Finset.range N, algebraMap ℚ k ((n.factorial : ℚ)⁻¹) • shiftStruts r a c ^ n

/-- The terms of degree less than `M` of the exponential of half the induced struts. -/
def expShiftQuad (M : ℕ) : DiagramSpace k C :=
  ∑ i ∈ Finset.range M,
    algebraMap ℚ k (((2 ^ i * i.factorial : ℕ) : ℚ)⁻¹) • shiftQuad w r a c ^ i

variable [Fintype C] [Fintype S]

omit [Algebra ℚ k] in
/-- More moves than legs give zero. -/
theorem shiftMove_iterate_eq_zero {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) (col : L → C ⊕ S) {j : ℕ} (hj : Fintype.card L < j) :
    (⇑(shiftMove w r a c))^[j] (of k G col) = 0 := by
  classical
  rw [← ofSpace_cls col G, ← mixAt_single col, shiftMove_iterate_mixAt,
    Finset.powersetCard_eq_empty.mpr (by simpa using hj), Finset.sum_empty, smul_zero]

/-- **The translation rule.** -/
theorem degreeProj_wick_expShift {m K M N : ℕ} (hN : 2 * m + 2 * K < N) (hM : m < M)
    (x : DiagramSpace k (C ⊕ S)) :
    degreeProj m (wick 0 w (expShift r a c N * degreeTrunc k _ K x)) =
      degreeProj m (expShiftQuad w r a c M *
        wick 0 w (mix (shiftColours w r a c) (degreeTrunc k _ K x))) := by
  classical
  refine LinearMap.congr_fun
    (f := ((degreeProj m).comp ((wick 0 w).comp (mulHom k _ (expShift r a c N)))).comp
      (degreeTrunc k _ K))
    (g := ((degreeProj m).comp ((mulHom k _ (expShiftQuad w r a c M)).comp
      ((wick 0 w).comp (mix (shiftColours w r a c)).toLinearMap))).comp (degreeTrunc k _ K))
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, degreeTrunc_of]
  split_ifs with hK
  swap
  · simp
  have hL : Fintype.card L < 2 * K := by omega
  change degreeProj m (wick 0 w (expShift r a c N * of k G col)) =
    degreeProj m (expShiftQuad w r a c M * wick 0 w (mix (shiftColours w r a c) (of k G col)))
  rw [← sum_shiftMove_iterate w r a c G col (Nat.lt_succ_self (Fintype.card L))]
  simp only [expShift, expShiftQuad, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc,
    mul_smul_comm, map_smul]
  have hT : ∀ t ∈ Finset.range N, algebraMap ℚ k ((t.factorial : ℚ)⁻¹) •
      degreeProj m (wick 0 w (shiftStruts r a c ^ t * of k G col)) =
      ∑ i ∈ Finset.range (m + 1), if 2 * i ≤ t ∧ t ≤ 2 * i + Fintype.card L then
        algebraMap ℚ k (((2 ^ i * i.factorial * (t - 2 * i).factorial : ℕ) : ℚ)⁻¹) •
          degreeProj m (shiftQuad w r a c ^ i *
            wick 0 w ((⇑(shiftMove w r a c))^[t - 2 * i] (of k G col))) else 0 := by
    intro t _
    rw [← map_smul, wick_pow_mul, map_sum]
    refine Eq.trans (Finset.sum_subset (s₁ := Finset.range (t + 1))
      (s₂ := Finset.range (t + 1) ∪ Finset.range (m + 1)) Finset.subset_union_left
      fun i _ hi => ?_) ?_
    · rw [if_neg (by simp at hi; omega), map_zero]
    rw [← Finset.sum_subset (s₁ := Finset.range (m + 1))
      (s₂ := Finset.range (t + 1) ∪ Finset.range (m + 1)) Finset.subset_union_right
      fun i _ hi => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : 2 * i ≤ t
      · by_cases h' : t ≤ 2 * i + Fintype.card L
        · rw [if_pos h, if_pos ⟨h, h'⟩, map_smul]
        · rw [if_pos h, if_neg (fun hh => h' hh.2),
            shiftMove_iterate_eq_zero w r a c G col (by omega), map_zero, mul_zero, smul_zero,
            map_zero]
      · rw [if_neg h, if_neg (fun hh => h hh.1), map_zero]
    · rw [Finset.mem_range] at hi
      split_ifs with h
      · rw [map_smul, degreeProj_pow_mul_eq_zero (shiftQuad_mem_degreePart w r a c) (by omega),
          smul_zero]
      · exact map_zero _
  rw [Finset.sum_congr rfl hT, Finset.sum_comm]
  simp only [Finset.smul_sum]
  refine Eq.trans ?_ Finset.sum_comm
  rw [← Finset.sum_subset (s₁ := Finset.range (m + 1)) (s₂ := Finset.range M)
    (fun i hi => Finset.mem_range.mpr (by simp at hi; omega)) fun i _ hi => ?_]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun t => t - 2 * i) (fun j => j + 2 * i) ?_ ?_ ?_ ?_ fun t ht => ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj hi ⊢
      omega
    · intro t ht
      simp only [Finset.mem_filter] at ht
      omega
    · intro j _
      omega
    · rw [smul_smul, ← map_mul]
      congr 2
      push_cast
      ring
  · rw [Finset.mem_range] at hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [degreeProj_pow_mul_eq_zero (shiftQuad_mem_degreePart w r a c) (by omega), smul_zero,
      smul_zero]

end DiagramSpace

end FiniteTypeFoundations

end
