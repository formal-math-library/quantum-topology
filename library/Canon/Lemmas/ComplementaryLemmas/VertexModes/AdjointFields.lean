import Canon.Algebra.Vertex.FieldTheory.Basic
import Canon.Lemmas.Vertex.StateField

/-!
# The fields of a vertex algebra

The fields of a vertex algebra are mutually local, the field of `a₍ᵣ₎ b` is the product of the
fields of `a` and `b`, and the modes satisfy the commutator formula.
-/

noncomputable section

open VertexOperator VertexOperator.Local

namespace ComplementaryLemmas.VertexModes

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]
  {A : VertexAlgebra R V}

/-- The field of the vacuum is the identity. -/
theorem Y_vacuum_eq_identity {Y : V →ₗ[R] VertexOperator R M}
    (h : ∀ n : ℤ, (Y A.vacuum)[[n]] = if n = -1 then 1 else 0) : Y A.vacuum = identity R M :=
  ext_ncoeff fun n => by rw [h, ncoeff_identity]

/-- The translation operator is the mode of index `-2` on the vacuum. -/
theorem translation_apply (a : V) : A.translation a = ((A.Y a)[[-2]]) A.vacuum := by
  have h := LinearMap.congr_fun (A.lie_translation a (-1)) A.vacuum
  simpa [Ring.lie_def, A.ncoeff_neg_one_vacuum, A.translation_vacuum] using h

/-- The locality axiom of a vertex algebra, for one power of `x - y`. -/
theorem isLocal_Y (A : VertexAlgebra R V) (a b : V) : IsLocal (A.Y a) (A.Y b) := by
  obtain ⟨N, hN⟩ := A.locality a b
  have hc : ∀ j : ℕ, N < j → Ring.choose (N : ℤ) j = 0 := fun j hj => by
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero]
  have hs : ∀ F : ℕ → V, (Function.support fun j : ℕ =>
      ((-1) ^ j * Ring.choose (N : ℤ) j : ℤ) • F j) ⊆ Finset.range (N + 1) := fun F j hj => by
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hjN
    exact hj (by dsimp only; rw [hc j (by omega), mul_zero, zero_smul])
  refine isLocal_of_forall N fun m n => LinearMap.ext fun v => ?_
  have h := LinearMap.congr_fun (hN m n) v
  rw [LinearMap.sum_apply, LinearMap.zero_apply] at h
  rw [LinearMap.zero_apply, ← h, commutatorExpansion_apply, expansion, expansion,
    finsum_eq_finsetSum_of_support_subset _ (hs _), finsum_eq_finsetSum_of_support_subset _ (hs _),
    ← Finset.sum_range_reflect (fun j => ((-1) ^ j * Ring.choose (N : ℤ) j : ℤ) •
      ((A.Y b)[[n + N - j]]) (((A.Y a)[[m + j]]) v)) (N + 1), Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjN : j ≤ N := Finset.mem_range_succ_iff.1 hj
  have h1 : ((N + 1 - 1 - j : ℕ) : ℤ) = N - j := by omega
  have h2 : ((N : ℤ).negOnePow : ℤ) *
      ((-1) ^ (N + 1 - 1 - j) * Ring.choose (N : ℤ) (N + 1 - 1 - j)) = (-1) ^ j * N.choose j := by
    rw [Ring.choose_natCast, show N + 1 - 1 - j = N - j by omega, Nat.choose_symm hjN,
      Int.coe_negOnePow_natCast, ← mul_assoc, ← pow_add,
      show N + (N - j) = j + 2 * (N - j) by omega, pow_add, pow_mul]
    simp
  rw [smul_smul, h2, h1, Ring.choose_natCast, LinearMap.smul_apply, Ring.lie_def,
    LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, smul_sub,
    show n + (N : ℤ) - (N - j) = n + j by ring, show m + ((N : ℤ) - j) = m + N - j by ring]

/-- The fields of a vertex algebra create states from the vacuum, are covariant for the translation
operator and are mutually local. -/
theorem Y_mem_localFields (A : VertexAlgebra R V) (a : V) :
    A.Y a ∈ localFields A.vacuum A.translation (Set.range A.Y) := by
  refine ⟨fun n hn => A.ncoeff_vacuum a n hn, fun n v => ?_, ?_⟩
  · have h := LinearMap.congr_fun (A.lie_translation a n) v
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      sub_eq_iff_eq_add] at h
    rw [h, LinearMap.smul_apply, neg_smul]
    abel
  · rintro _ ⟨b, rfl⟩
    exact isLocal_Y A a b

/-- The field of `a₍ᵣ₎ b` is the product of the fields of `a` and `b`. -/
theorem Y_ncoeff_self [IsAddTorsionFree V] (A : VertexAlgebra R V) (a b : V) (r : ℤ) :
    A.Y (((A.Y a)[[r]]) b) = product (A.Y a) (A.Y b) r := by
  rw [← sub_eq_zero]
  refine eq_zero_of_mem_localFields (S := Set.range A.Y) A.translation_vacuum (fun W hW h => ?_)
    (sub_mem (Y_mem_localFields A _) (product_mem_localFields (Y_mem_localFields A a)
      (Y_mem_localFields A b) (isLocal_Y A a b) r)) ?_
  · refine eq_top_iff.2 fun v _ => ?_
    rw [← A.ncoeff_neg_one_vacuum v]
    exact h _ ⟨v, rfl⟩ _ _ hW
  · rw [map_sub, Pi.sub_apply, LinearMap.sub_apply, A.ncoeff_neg_one_vacuum,
      ncoeff_product_neg_one_vacuum (A.ncoeff_vacuum a) (A.ncoeff_vacuum b),
      A.ncoeff_neg_one_vacuum, sub_self]

/-- The modes of `T a`. -/
theorem ncoeff_translation [IsAddTorsionFree V] (A : VertexAlgebra R V) (a : V) (n : ℤ) :
    (A.Y (A.translation a))[[n]] = -n • (A.Y a)[[n - 1]] := by
  rw [translation_apply, Y_ncoeff_self, Y_vacuum_eq_identity A.Y_vacuum, ncoeff_product_identity]

/-- The commutator formula for the modes of a vertex algebra. -/
theorem ncoeff_commutator [IsAddTorsionFree V] (A : VertexAlgebra R V) (a b : V) (m k : ℤ) :
    (A.Y a)[[m]] * (A.Y b)[[k]] - (A.Y b)[[k]] * (A.Y a)[[m]] =
      ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • (A.Y (((A.Y a)[[j]]) b))[[m + k - j]] := by
  obtain ⟨N, hN⟩ := exists_ncoeff_eq_zero (A.Y a) b
  have hs : (Function.support fun j : ℕ => (Ring.choose m j : ℤ) •
      (A.Y (((A.Y a)[[j]]) b))[[m + k - j]]).Finite := by
    refine (Set.finite_Iio N.toNat).subset fun j hj => ?_
    by_contra hjN
    rw [Set.mem_Iio, not_lt] at hjN
    refine hj ?_
    dsimp only
    rw [hN _ (by omega), map_zero, map_zero, Pi.zero_apply, smul_zero]
  refine LinearMap.ext fun v => ?_
  have h := (isLocal_Y A a b).borcherds m k 0 v
  rw [commutatorExpansion_zero] at h
  rw [← h]
  refine Eq.trans (finsum_congr fun j => ?_)
    ((LinearMap.applyₗ (R := R) v).toAddMonoidHom.map_finsum hs).symm
  rw [zero_add, ← Y_ncoeff_self]
  rfl

end ComplementaryLemmas.VertexModes
