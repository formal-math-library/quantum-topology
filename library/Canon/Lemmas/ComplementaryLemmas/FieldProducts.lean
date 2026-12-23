import Canon.Algebra.Vertex.Rational
import Canon.Lemmas.Vertex.StateField

/-!
# Products of fields and the Borcherds identity

The normally ordered product of two fields, and what the Borcherds identity says about the modes of
a representation: their commutators, the fields of the products of two states and the fields of
derivatives.
-/

noncomputable section

open VertexOperator VertexOperator.Local

namespace ComplementaryLemmas

theorem finsum_eq_sum_range {W : Type*} [AddCommMonoid W] {f : ℕ → W} {L : ℕ}
    (h : ∀ i, L ≤ i → f i = 0) : ∑ᶠ i, f i = ∑ i ∈ Finset.range L, f i :=
  finsum_eq_finsetSum_of_support_subset _ fun i hi => by
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hL
    exact hi (h i (by omega))

theorem eventually_ncoeff_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W] (A : VertexOperator ℂ W)
    (n : ℤ) (v : W) : ∀ᶠ i : ℕ in Filter.atTop, ncoeff A (n + i) v = 0 := by
  obtain ⟨K, hK⟩ := exists_ncoeff_eq_zero A v
  exact Filter.eventually_atTop.2 ⟨(K - n).toNat, fun i hi => hK _ (by omega)⟩

section Product

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem neg_one_pow_mul_choose_neg_one (j : ℕ) : (-1) ^ j * Ring.choose (-1 : ℤ) j = 1 := by
  rw [Ring.choose_neg', Ring.multichoose_one, Units.smul_def, Int.coe_negOnePow_natCast,
    smul_eq_mul, mul_one, ← mul_pow]
  simp

/-- The product of index `-1` is the normally ordered product. -/
theorem ncoeff_product_neg_one (A B : VertexOperator R V) (n : ℤ) (v : V) :
    ncoeff (product A B (-1)) n v = ∑ᶠ j : ℕ, ncoeff A (-1 - j) (ncoeff B (n + j) v) +
      ∑ᶠ j : ℕ, ncoeff B (n - 1 - j) (ncoeff A j v) := by
  rw [ncoeff_product, commutatorExpansion_apply, expansion, expansion,
    Int.negOnePow_odd (-1) ⟨-1, by norm_num⟩]
  simp only [neg_one_pow_mul_choose_neg_one, one_smul, Units.val_neg, Units.val_one, neg_smul,
    sub_neg_eq_add, zero_add, ← sub_eq_add_neg, zero_sub]

end Product

section Borcherds

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {Y : V →ₗ[ℂ] VertexOperator ℂ V} {YM : V →ₗ[ℂ] VertexOperator ℂ M}

/-- The commutator of two modes. -/
theorem ncoeff_ncoeff (h : BorcherdsIdentity Y YM) (a b : V) (m n : ℤ) (v : M) :
    ncoeff (YM a) m (ncoeff (YM b) n v) = ncoeff (YM b) n (ncoeff (YM a) m v) +
      ∑ᶠ j : ℕ, Ring.choose (m : ℂ) j • ncoeff (YM (ncoeff (Y a) j b)) (m + n - j) v := by
  have h' := h a b v m n 0
  rw [finsum_eq_single (fun j : ℕ => ((-1) ^ j * Ring.choose ((0 : ℤ) : ℂ) j) • _) 0 fun j hj => by
    rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul] ] at h'
  simp only [zero_add] at h'
  rw [h']
  simp

/-- The field of a product of two states is the product of their fields. -/
theorem field_ncoeff (h : BorcherdsIdentity Y YM) (a b : V) (r : ℤ) :
    YM (ncoeff (Y a) r b) = product (YM a) (YM b) r := by
  refine HVertexOperator.coeff_inj (funext fun n => LinearMap.ext fun v => ?_)
  rw [coeff_eq_ncoeff, coeff_eq_ncoeff, ncoeff_product, commutatorExpansion_apply]
  generalize -n - 1 = n
  have h' := h a b v 0 n r
  rw [finsum_eq_single _ 0 fun j hj => by
    rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), zero_smul] ] at h'
  rw [Int.cast_zero, Ring.choose_zero_right, one_smul, Nat.cast_zero, add_zero, zero_add,
    sub_zero] at h'
  have hc : ∀ j : ℕ, Ring.choose (r : ℂ) j = (Ring.choose r j : ℤ) := fun j =>
    (Ring.map_choose (Int.castRingHom ℂ) r j).symm
  obtain ⟨N, hN⟩ := isBounded_comp (YM a) (YM b) v
  obtain ⟨N', hN'⟩ := isBounded_comp (YM b) (YM a) v
  dsimp only at hN hN'
  have hM : N ≤ n + (max (N - n) N').toNat := by omega
  have hM' : N' ≤ 0 + (max (N - n) N').toNat := by omega
  rw [h', expansion_eq_sum hN r 0 n hM, expansion_eq_sum hN' r n 0 hM',
    finsum_eq_finsetSum_of_support_subset (s := Finset.range (max (N - n) N').toNat) _
      fun j hj => ?_, Finset.smul_sum, ← Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Int.cast_negOnePow ℂ r, hc]
    simp only [← Int.cast_smul_eq_zsmul ℂ]
    push_cast
    module
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hjM
    refine hj ?_
    dsimp only
    rw [hN _ _ (by omega), hN' _ _ (by omega), smul_zero, sub_zero, smul_zero]

/-- The field of a derivative, in a representation. -/
theorem ncoeff_translation {A : ChiralAlgebra V} (hM : A.IsRepresentation YM) (a : V) (n : ℤ) :
    ncoeff (YM (ncoeff (A.field A.conformalVector) 0 a)) n = -n • ncoeff (YM a) (n - 1) := by
  have h : YM A.vacuum = identity ℂ M := HVertexOperator.coeff_inj (funext fun n => by
    rw [coeff_eq_ncoeff, coeff_eq_ncoeff, hM.1, ncoeff_identity])
  have h' := LinearMap.congr_fun (A.translation a (-1)) A.vacuum
  rw [A.ncoeff_neg_one_vacuum, Int.cast_neg, Int.cast_one, neg_neg, one_smul] at h'
  rw [h', field_ncoeff hM.2, h]
  exact ncoeff_product_identity _ n

end Borcherds

end ComplementaryLemmas
