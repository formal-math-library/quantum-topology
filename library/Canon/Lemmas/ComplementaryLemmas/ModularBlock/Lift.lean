import Canon.Lemmas.ComplementaryLemmas.ModularBlock.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Nakayama

/-!
# Blocks over local rings

Let `π` be a local homomorphism from a commutative ring `R` to a field. An idempotent of the group
algebra of a finite group over `R` is zero if its image under `π` is, so a central idempotent is a
block idempotent if its image is one.
-/

noncomputable section

open MonoidAlgebra

namespace ComplementaryLemmas.ModularBlock

variable {G R K : Type*} [Group G] [Finite G] [CommRing R] [Field K] (π : R →+* K) [IsLocalHom π]

include π in
/-- An idempotent whose coefficients are not invertible is zero. -/
theorem eq_zero_of_mapRingHom_eq_zero {f : MonoidAlgebra R G} (hf : IsIdempotentElem f)
    (h : mapRingHom G π f = 0) : f = 0 := by
  have := Fintype.ofFinite G
  have : IsLocalRing R := RingHom.domain_isLocalRing π
  have hπ (g : G) : f.coeff g ∈ IsLocalRing.maximalIdeal R := fun hu => (hu.map π).ne_zero (by
    have := congrArg (fun x => x.coeff g) h
    simpa using this)
  let N : Submodule R (MonoidAlgebra R G) :=
    Submodule.span R (Set.range fun g : G => single g 1 * f)
  have hN : N = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R) N
      (Submodule.fg_span (Set.finite_range _)) (Submodule.span_le.2 ?_)
      (IsLocalRing.maximalIdeal_le_jacobson _)
    rintro _ ⟨g, rfl⟩
    have h1 : single g 1 * f = ∑ h : G, f.coeff h • (single (g * h) 1 * f) := by
      conv_lhs => rw [← hf.eq, mul_eq_sum f f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [mul_smul_comm, ← mul_assoc, single_mul_single, one_mul]
    show single g 1 * f ∈ _
    rw [h1]
    exact Submodule.sum_mem _ fun h _ =>
      Submodule.smul_mem_smul (hπ h) (Submodule.subset_span ⟨g * h, rfl⟩)
  have h1 : f ∈ N := Submodule.subset_span ⟨1, one_mul f⟩
  rw [hN] at h1
  exact (Submodule.mem_bot R).1 h1

/-- **Lifting of blocks**: a central idempotent is a block idempotent if its image is one. -/
theorem isBlockIdempotent_of_mapRingHom {e : MonoidAlgebra R G} (he : IsIdempotentElem e)
    (hc : IsMulCentral e) (h : IsBlockIdempotent (mapRingHom G π e)) : IsBlockIdempotent e where
  isIdempotentElem := he
  isMulCentral := hc
  ne_zero h0 := h.ne_zero (by rw [h0, map_zero])
  eq_zero_or_eq f hf hfc hfe := by
    have h1 : IsMulCentral (mapRingHom G π f) := by
      refine Semigroup.mem_center_iff.2 fun x => ?_
      induction x using MonoidAlgebra.induction_linear with
      | zero => rw [zero_mul, mul_zero]
      | add x y hx hy => rw [add_mul, mul_add, hx, hy]
      | single g r =>
        have h2 := congrArg (mapRingHom G π) (hfc.comm (single g 1)).eq
        rw [map_mul, map_mul, mapRingHom_single, map_one] at h2
        have h3 : single g r = r • single g (1 : K) := by rw [smul_single, smul_eq_mul, mul_one]
        rw [h3, smul_mul_assoc, mul_smul_comm, h2]
    refine (h.eq_zero_or_eq _ (hf.map _) h1 (by rw [← map_mul, hfe])).imp
      (eq_zero_of_mapRingHom_eq_zero π hf) fun h2 => ?_
    have h3 : IsIdempotentElem (e - f) := by
      have h4 : e * f = f := (hc.comm f).eq.trans hfe
      rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, he.eq, hf.eq, hfe, h4, sub_self, sub_zero]
    exact (sub_eq_zero.1 (eq_zero_of_mapRingHom_eq_zero π h3 (by rw [map_sub, h2, sub_self]))).symm

end ComplementaryLemmas.ModularBlock
