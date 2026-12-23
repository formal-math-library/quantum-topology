import Mathlib.Algebra.Field.GeomSum
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Summands on which elements of the centre are scalars

Let elements of finite order of the centre of a linear category act on an object by scalars.  If
idempotents split, all maps from this object factor through a summand of the target on which they
are the same scalars.

## Main results

* `CategoryTheory.CatCenter.exists_retract`: the summand.
-/

/-- **An idempotent** on which elements of finite order of a commutative algebra are scalars. -/
theorem exists_isIdempotentElem_forall_mul_eq {k A ι : Type*} [Field k] [CharZero k] [CommRing A]
    [Algebra k A] [Finite ι] {z : ι → A} {M : ℕ} (hM : M ≠ 0) (hz : ∀ i, z i ^ M = 1) {e : ι → k}
    (he : ∀ i, e i ^ M = 1) :
    ∃ p : A, IsIdempotentElem p ∧ (∀ i, z i * p = algebraMap k A (e i) * p) ∧
      1 - p ∈ Ideal.span (Set.range fun i => z i - algebraMap k A (e i)) := by
  have := Fintype.ofFinite ι
  let w i := algebraMap k A (e i)⁻¹ * z i
  let q i := algebraMap k A (M : k)⁻¹ * ∑ j ∈ Finset.range M, w i ^ j
  have h0 i : e i ≠ 0 := fun h => by simpa [h, hM] using he i
  have hw i : w i ^ M = 1 := by simp [w, mul_pow, hz, ← map_pow, he]
  have hwq i : w i * q i = q i := by
    have h := mul_geom_sum (w i) M
    rw [hw, sub_self, sub_mul, one_mul, sub_eq_zero] at h
    rw [mul_left_comm, h]
  have hq i : q i * q i = q i := by
    have h (j : ℕ) : w i ^ j * q i = q i := by
      induction j with
      | zero => rw [pow_zero, one_mul]
      | succ j ih => rw [pow_succ, mul_assoc, hwq, ih]
    rw [mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun j _ => h j, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap k A), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM), map_one, one_mul]
  have hzw i : z i = algebraMap k A (e i) * w i := by
    simp only [w]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (h0 i), map_one, one_mul]
  have hzq i : z i * q i = algebraMap k A (e i) * q i :=
    (congrArg (· * q i) (hzw i)).trans ((mul_assoc _ _ _).trans (congrArg _ (hwq i)))
  refine ⟨∏ i, q i, ?_, fun i => ?_, ?_⟩
  · rw [IsIdempotentElem, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => hq i]
  · classical
    have h := Finset.mul_prod_erase _ q (Finset.mem_univ i)
    exact (congrArg _ h.symm).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) (hzq i)).trans
      ((mul_assoc _ _ _).trans (congrArg _ h))))
  · rw [← Ideal.Quotient.eq, map_one, map_prod]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    have h₁ : Ideal.Quotient.mk (Ideal.span (Set.range fun i => z i - algebraMap k A (e i))) (z i) =
        Ideal.Quotient.mk _ (algebraMap k A (e i)) :=
      Ideal.Quotient.eq.2 (Ideal.subset_span (Set.mem_range_self i))
    have h : Ideal.Quotient.mk (Ideal.span (Set.range fun i => z i - algebraMap k A (e i))) (w i) =
        1 := by
      rw [map_mul, h₁, ← map_mul, ← map_mul, inv_mul_cancel₀ (h0 i), map_one, map_one]
    simp only [q, map_mul, map_sum, map_pow, h, one_pow, Finset.sum_const, Finset.card_range]
    rw [nsmul_one, ← map_natCast (Ideal.Quotient.mk _), ← map_natCast (algebraMap k A), ← map_mul,
      ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM), map_one, map_one]

namespace CategoryTheory.CatCenter

open Category Limits

variable {k C ι : Type*} [Field k] [CharZero k] [Category* C] [Preadditive C] [Linear k C]
  [IsIdempotentComplete C] [Finite ι]

open scoped IsMulCommutative in
/-- **The summand** on which elements of finite order of the centre are scalars: a map from an
object on which they are these scalars factors through it. -/
theorem exists_retract {z : ι → CatCenter C} {M : ℕ} (hM : M ≠ 0) (hz : ∀ i, z i ^ M = 1)
    {e : ι → k} {Y F : C} (hY : ∀ i, (z i).app Y = e i • 𝟙 Y) (f : Y ⟶ F) :
    ∃ (G : C) (s : Retract G F), (∀ i, (z i).app G = e i • 𝟙 G) ∧ (f ≫ s.r) ≫ s.i = f := by
  by_cases h0 : 𝟙 Y = 0
  · exact ⟨Y, ⟨0, 0, by rw [comp_zero, h0]⟩, hY, by rw [comp_zero, ← id_comp f, h0, zero_comp]⟩
  have he i : e i ^ M = 1 := by
    have h n : (z i ^ n).app Y = e i ^ n • 𝟙 Y := by
      induction n with
      | zero =>
        rw [pow_zero, pow_zero, one_smul]
        rfl
      | succ n ih =>
        rw [pow_succ, pow_succ, mul_app', ih, hY, Linear.smul_comp, id_comp, smul_smul, mul_comm]
    refine smul_left_injective k h0 ((h M).symm.trans ?_)
    rw [hz]
    exact (one_smul k _).symm
  let : Algebra k (CatCenter C) := (Linear.toCatCenter k C).toAlgebra
  obtain ⟨p, hp, hpz, hp1⟩ := exists_isIdempotentElem_forall_mul_eq hM hz he
  obtain ⟨G, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split F (p.app F)
    (congrArg (fun q : CatCenter C => q.app F) hp)
  refine ⟨G, ⟨i, r, hir⟩, fun j => ?_, ?_⟩
  · have hp : i ≫ p.app F = i := by rw [← hri, reassoc_of% hir]
    have h : p.app F ≫ (z j).app F = p.app F ≫ (e j • 𝟙 F) :=
      congrArg (fun q : CatCenter C => q.app F) (hpz j)
    have h : i ≫ (z j).app F = e j • i := by
      rw [← hp, assoc, h, Linear.comp_smul, Linear.comp_smul, comp_id]
    rw [← hir, ← Linear.smul_comp, ← h, assoc, ← (z j).naturality r, reassoc_of% hir]
  · have h : ∀ a ∈ Ideal.span (Set.range fun i => z i - algebraMap k (CatCenter C) (e i)),
        f ≫ a.app F = 0 := fun a ha => by
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨i, rfl⟩ := ha
        rw [naturality, app_sub, hY, Preadditive.sub_comp, sub_eq_zero]
        rfl
      | zero => exact comp_zero
      | add a b _ _ ha hb => rw [app_add, Preadditive.comp_add, ha, hb, add_zero]
      | smul a b _ hb => rw [smul_eq_mul, mul_app', reassoc_of% hb, zero_comp]
    have := h _ hp1
    rw [app_sub, Preadditive.comp_sub, sub_eq_zero] at this
    rw [assoc, hri, ← this]
    exact comp_id f

end CategoryTheory.CatCenter
