import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Notation
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt

/-!
# Finite extensions of complete valued fields

Let `L / K` be a finite extension of valued fields, `K` complete for a nontrivial valuation. Then
`L` is complete, and the automorphisms of `L` over `K` preserve the valuation.
-/

open Filter Topology Valuation

open scoped NNReal

namespace ComplementaryLemmas.FormalGroup

variable (K L : Type*) [Field K] [Valued K ℝ≥0] [Field L] [Valued L ℝ≥0] [Algebra K L]
  [(Valued.v (R := K) (Γ₀ := ℝ≥0)).HasExtension (Valued.v (R := L) (Γ₀ := ℝ≥0))]
  [(Valued.v (R := K) (Γ₀ := ℝ≥0)).IsNontrivial]

omit [(Valued.v (R := K) (Γ₀ := ℝ≥0)).IsNontrivial] in
/-- A valued field with a nontrivial valuation has a nonzero element of value less than `1`. -/
theorem exists_v_lt_one [(Valued.v (R := K) (Γ₀ := ℝ≥0)).IsNontrivial] :
    ∃ a : K, a ≠ 0 ∧ Valued.v a < 1 := by
  obtain ⟨x, hx0, hx1⟩ := IsNontrivial.exists_val_nontrivial (v := Valued.v (R := K) (Γ₀ := ℝ≥0))
  have h0 : x ≠ 0 := fun h ↦ hx0 (by rw [h, map_zero])
  rcases lt_or_gt_of_ne hx1 with h | h
  · exact ⟨x, h0, h⟩
  · exact ⟨x⁻¹, inv_ne_zero h0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩

/-- The inclusion of valued fields is continuous. -/
theorem continuous_algebraMap_of_hasExtension : Continuous (algebraMap K L) := by
  refine continuous_of_continuousAt_zero (algebraMap K L) ?_
  obtain ⟨a, ha0, ha1⟩ := exists_v_lt_one K
  have haL : Valued.v (algebraMap K L a) < 1 :=
    (HasExtension.val_map_lt_one_iff Valued.v Valued.v a).2 ha1
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero K ℝ≥0).tendsto_iff
    (Valued.hasBasis_nhds_zero L ℝ≥0)]
  intro γ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (pos_iff_ne_zero.2 (map_ne_zero MonoidWithZeroHom.ValueGroup₀.embedding |>.2 γ.ne_zero)) haL
  refine ⟨Units.mk0 (Valued.v.restrict (a ^ n)) ?_, trivial, fun x hx ↦ ?_⟩
  · simp [ha0]
  · rw [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hx
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    refine lt_trans ?_ hn
    rw [← map_pow, ← map_pow]
    exact (HasExtension.val_map_lt_iff Valued.v Valued.v x (a ^ n)).2 hx

variable [CompleteSpace K] [FiniteDimensional K L]

/-- Every linear endomorphism of a finite extension of a complete valued field is continuous. -/
theorem continuous_of_hasExtension (f : L →ₗ[K] L) : Continuous f := by
  let _ : RankOne (Valued.v (R := K) (Γ₀ := ℝ≥0)) :=
    { hom' := MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let _ := Valued.toNontriviallyNormedField K ℝ≥0
  have := continuousSMul_of_algebraMap K L (continuous_algebraMap_of_hasExtension K L)
  exact f.continuous_of_finiteDimensional

include K in
/-- A finite extension of a complete valued field is complete. -/
theorem completeSpace_of_hasExtension : CompleteSpace L := by
  let _ : RankOne (Valued.v (R := K) (Γ₀ := ℝ≥0)) :=
    { hom' := MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let _ := Valued.toNontriviallyNormedField K ℝ≥0
  have := continuousSMul_of_algebraMap K L (continuous_algebraMap_of_hasExtension K L)
  exact FiniteDimensional.complete K L

variable {K L}

/-- An automorphism maps elements of value less than `1` to such elements. -/
theorem v_apply_lt_one (σ : Gal(L/K)) {x : L} (hx : Valued.v x < 1) : Valued.v (σ x) < 1 := by
  have ht := ((continuous_of_hasExtension K L σ.toLinearMap).tendsto 0).comp
    (Valued.tendsto_zero_pow_of_v_lt_one hx)
  rw [map_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually ((Valued.isOpen_ball L 1).mem_nhds (by simp))).exists
  have h : Valued.v (σ x ^ n) < 1 := by
    rw [← map_pow]
    exact (Valuation.restrict_lt_one_iff _).1 hn
  rw [map_pow] at h
  exact lt_of_not_ge fun h1 ↦ h.not_ge (one_le_pow₀ h1)

/-- The automorphisms of a finite extension of a complete valued field preserve the valuation. -/
theorem v_algEquiv_apply (σ : Gal(L/K)) (x : L) : Valued.v (σ x) = Valued.v x := by
  have hlt (τ : Gal(L/K)) {y z : L} (h : Valued.v y < Valued.v z) :
      Valued.v (τ y) < Valued.v (τ z) := by
    have hz : z ≠ 0 := by
      rintro rfl
      simp at h
    have h1 := v_apply_lt_one τ (x := y / z)
      (by rwa [map_div₀, div_lt_one₀ (by simpa [pos_iff_ne_zero] using hz)])
    rwa [map_div₀, map_div₀, div_lt_one₀ (by simpa [pos_iff_ne_zero] using hz)] at h1
  have hle (τ : Gal(L/K)) (y : L) : Valued.v y ≤ Valued.v (τ y) := by
    by_contra! h
    have hn (n : ℕ) : Valued.v ((τ ^ (n + 1)) y) < Valued.v y := by
      induction n with
      | zero => simpa using h
      | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply]
        exact (hlt τ ih).trans h
    have h0 := hn (orderOf τ - 1)
    rw [Nat.sub_add_cancel (orderOf_pos τ), pow_orderOf_eq_one] at h0
    exact h0.false
  exact (hle σ x).antisymm' (by simpa using hle σ.symm (σ x))

end ComplementaryLemmas.FormalGroup
