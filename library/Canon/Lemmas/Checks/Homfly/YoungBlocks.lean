/-
The blocks of the Hecke algebras that belong to Young diagrams.
-/
import Canon.Homfly.YoungBlock
import Canon.Lemmas.Homfly.Satellite.BlockIdempotent

/-!
# The blocks of the Hecke algebras

For a transcendental parameter the Hecke algebra `H_n` is a direct sum of matrix algebras, and its
blocks are its minimal two-sided ideals.  The block of a Young diagram `μ` with `n` cells is the one
that contains the element `e_μ` of Aiston and Morton.

## Main results

* `Checks.YoungBlocks.eq_youngBlock_iff`: the block of `μ`.
-/

open Homfly HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram
open scoped Pointwise

namespace Checks.YoungBlocks

variable {K : Type*} [Field K] (x s : Kˣ)

/-- An element `e ≠ 0` for which all products `e y e` are multiples of `e` generates a minimal
two-sided ideal, when no element `y ≠ 0` makes all products `y a y a y` zero. -/
theorem isAtom_span {A : Type*} [Ring A] [Algebra K A] {e : A} (he : e ≠ 0)
    (hline : ∀ y, ∃ c : K, e * y * e = c • e) (hA : ∀ y : A, y ≠ 0 → ∃ a, y * a * y * a * y ≠ 0) :
    IsAtom (TwoSidedIdeal.span {e}) := by
  have hmem : e ∈ TwoSidedIdeal.span {e} := TwoSidedIdeal.subset_span rfl
  refine ⟨fun h => he ((TwoSidedIdeal.mem_bot _).1 (h ▸ hmem)), fun J hJ => ?_⟩
  have hJe : e ∉ J := fun h => hJ.not_ge (TwoSidedIdeal.span_le.2 (Set.singleton_subset_iff.2 h))
  have hzero : ∀ y ∈ J, e * y * e = 0 := fun y hy => by
    obtain ⟨c, hc⟩ := hline y
    have h : c • e ∈ J := hc ▸ J.mul_mem_right _ e (J.mul_mem_left e y hy)
    by_contra h0
    have hc0 : c ≠ 0 := fun h => h0 (by rw [hc, h, zero_smul])
    refine hJe ?_
    have h' := J.mul_mem_left (algebraMap K A c⁻¹) _ h
    rwa [← Algebra.smul_def, inv_smul_smul₀ hc0] at h'
  refine eq_bot_iff.2 fun y hy => (TwoSidedIdeal.mem_bot _).2 (by_contra fun hy0 => ?_)
  obtain ⟨a, ha⟩ := hA y hy0
  have hy' := TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1 (hJ.le hy)
  suffices ∀ u v, u ∈ AddSubgroup.closure (Set.univ * {e} * Set.univ) →
      v ∈ AddSubgroup.closure (Set.univ * {e} * Set.univ) → u * (a * y * a) * v = 0 by
    exact ha (by simpa only [mul_assoc] using this y y hy' hy')
  intro u v hu hv
  induction hu, hv using AddSubgroup.closure_induction₂ with
  | mem u v hu hv =>
    obtain ⟨_, ⟨p, -, f, hf, rfl⟩, q, -, rfl⟩ := hu
    obtain ⟨_, ⟨p', -, f', hf', rfl⟩, q', -, rfl⟩ := hv
    have h := hzero (q * a * y * (a * p')) (J.mul_mem_right _ _ (J.mul_mem_left _ _ hy))
    calc
      _ = p * (e * (q * a * y * (a * p')) * e) * q' := by
        rw [Set.mem_singleton_iff.1 hf, Set.mem_singleton_iff.1 hf']
        simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  | zero_left => rw [zero_mul, zero_mul]
  | zero_right => rw [mul_zero]
  | add_left u v w _ _ _ h h' => rw [add_mul, add_mul, h, h', add_zero]
  | add_right u v w _ _ _ h h' => rw [mul_add, h, h', add_zero]
  | neg_left u v _ _ h => rw [neg_mul, neg_mul, h, neg_zero]
  | neg_right u v _ _ h => rw [mul_neg, h, neg_zero]

/-- For an element `y ≠ 0` of a Hecke algebra there is `a` with `y a y a y ≠ 0`. -/
theorem exists_mul_ne_zero {t : Kˣ} (ht : Admissible t) {n : ℕ}
    {y : HeckeAlgebraB K ((t : K) - 1) t n} (hy : y ≠ 0) : ∃ a, y * a * y * a * y ≠ 0 := by
  have h : seminormalRep ht n y ≠ 0 := (map_ne_zero_iff _ (seminormalRep_injective ht n)).2 hy
  obtain ⟨U, V, hUV⟩ : ∃ U V, seminormalRep ht n y U V ≠ 0 := by
    by_contra! h0
    exact h (Matrix.ext h0)
  have hs : V.shape = U.shape := by
    by_contra hs
    exact hUV (seminormalRep_apply_of_shape_ne ht y U V (Ne.symm hs))
  refine ⟨matUnit ht V U, fun h0 => hUV ?_⟩
  have h1 := congrArg (fun z => seminormalRep ht n (matUnit ht V U * z * matUnit ht V U)) h0
  have h2 := congrFun (congrFun h1 V) U
  simpa [seminormalRep_matUnit ht hs, ← mul_assoc] using h2

/-- **The block of a Young diagram** `μ` is the minimal two-sided ideal of the Hecke algebra that
contains the element `e_μ`. -/
theorem eq_youngBlock_iff [CharZero K] (hs : Transcendental ℤ (s : K)) (μ : YoungDiagram)
    (I : TwoSidedIdeal (SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) μ.cells.card)) :
    I = youngBlock x s μ ↔ IsAtom I ∧ aistonMortonElement x s μ ∈ I := by
  have ht := (admissible_and_injective_eval₂ hs).1
  have he := aistonMortonElement_eq_skeinClass x s μ
  have h : IsAtom (youngBlock x s μ) := by
    refine isAtom_span (he ▸ (exists_smul_mul_self x s rfl hs μ).1)
      (he ▸ exists_mul_mul_eq_smul x s rfl ht μ rfl) fun y hy => ?_
    obtain ⟨w, rfl⟩ := (heckeToSkein x s rfl _).surjective y
    obtain ⟨a, ha⟩ := exists_mul_ne_zero ht (ne_of_apply_ne _ (hy.trans_eq (map_zero _).symm))
    refine ⟨heckeToSkein x s rfl _ a, ?_⟩
    simpa only [← map_mul] using (map_ne_zero_iff _ (heckeToSkein x s rfl _).injective).2 ha
  constructor
  · rintro rfl
    exact ⟨h, TwoSidedIdeal.subset_span rfl⟩
  · rintro ⟨hI, hI'⟩
    exact ((hI.le_iff.1 (TwoSidedIdeal.span_le.2 (Set.singleton_subset_iff.2 hI'))).resolve_left
      h.1).symm

end Checks.YoungBlocks
