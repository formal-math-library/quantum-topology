import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# The exterior powers of a direct sum

The exterior powers of `M × N` are spanned by the exterior products of elements of the exterior
powers of `M` and of `N`.

## Main definitions

* `ComplementaryLemmas.ExteriorPowers.mulMap`: the exterior product of elements of two exterior powers.

## Main results

* `ComplementaryLemmas.ExteriorPowers.iSup_range_mulMap`: the exterior products span.
-/

noncomputable section

open TensorProduct

namespace ComplementaryLemmas.ExteriorPowers

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The exterior product of an element of an exterior power of `M` and one of an exterior power of
`N`, in the exterior power of `M × N` of degree `k`; it is zero if the degrees do not add up to `k`.
-/
def mulMap (k : ℕ) (p : ℕ × ℕ) : ⋀[R]^p.1 M ⊗[R] ⋀[R]^p.2 N →ₗ[R] ⋀[R]^k (M × N) :=
  if h : p.1 + p.2 = k then TensorProduct.lift (LinearMap.mk₂ R
    (fun a b => ⟨(exteriorPower.map p.1 (.inl R M N) a : ExteriorAlgebra R (M × N)) *
      exteriorPower.map p.2 (.inr R M N) b, h ▸ SetLike.mul_mem_graded (Subtype.property _)
        (Subtype.property _)⟩)
    (fun a a' b => Subtype.ext (by simp [add_mul])) (fun c a b => Subtype.ext (by simp))
    (fun a b b' => Subtype.ext (by simp [mul_add])) fun c a b => Subtype.ext (by simp))
  else 0

/-- The exterior product of products of vectors is the product of all the vectors. -/
theorem mulMap_tmul_ιMulti {i j : ℕ} (a : Fin i → M) (b : Fin j → N) :
    mulMap (i + j) (i, j) (exteriorPower.ιMulti R i a ⊗ₜ exteriorPower.ιMulti R j b) =
      exteriorPower.ιMulti R (i + j) (Fin.append (fun l => (a l, 0)) fun l => (0, b l)) := by
  rw [mulMap, dif_pos rfl, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  ext
  simp [ExteriorAlgebra.ιMulti_mul_ιMulti, Function.comp_def]

/-- The lines of the two summands commute in the exterior algebra of a sum. -/
theorem commute_range_ι :
    Commute ((LinearMap.range (LinearMap.inl R M N)).map (ExteriorAlgebra.ι R))
      ((LinearMap.range (LinearMap.inr R M N)).map (ExteriorAlgebra.ι R)) := by
  refine le_antisymm (Submodule.mul_le.2 ?_) (Submodule.mul_le.2 ?_)
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ _ ⟨_, ⟨b, rfl⟩, rfl⟩
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)]
    exact neg_mem (Submodule.mul_mem_mul ⟨_, ⟨b, rfl⟩, rfl⟩ ⟨_, ⟨a, rfl⟩, rfl⟩)
  · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩ _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)]
    exact neg_mem (Submodule.mul_mem_mul ⟨_, ⟨a, rfl⟩, rfl⟩ ⟨_, ⟨b, rfl⟩, rfl⟩)

/-- The powers of the lines of a summand are the exterior powers of the summand. -/
theorem range_ι_pow {M' : Type*} [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M') (i : ℕ) :
    (LinearMap.range f).map (ExteriorAlgebra.ι R) ^ i =
      (⋀[R]^i M).map (ExteriorAlgebra.map f).toLinearMap := by
  rw [← ExteriorAlgebra.ι_range_map_map, ← Submodule.map_pow]

/-- The map on exterior powers is the restriction of the map on exterior algebras. -/
theorem coe_map_apply {M' : Type*} [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M') (i : ℕ)
    (a : ⋀[R]^i M) :
    (exteriorPower.map i f a : ExteriorAlgebra R M') = ExteriorAlgebra.map f a := by
  have h : (⋀[R]^i M').subtype ∘ₗ exteriorPower.map i f =
      (ExteriorAlgebra.map f).toLinearMap ∘ₗ (⋀[R]^i M).subtype := by
    ext v
    simp [ExteriorAlgebra.map_apply_ιMulti]
  exact LinearMap.congr_fun h a

/-- **The exterior powers of a sum** are spanned by the exterior products of elements of the
exterior powers of the summands. -/
theorem iSup_range_mulMap (k : ℕ) :
    ⨆ p ∈ Finset.antidiagonal k, LinearMap.range (mulMap (R := R) (M := M) (N := N) k p) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x.1 ∈ LinearMap.range (ExteriorAlgebra.ι R (M := M × N)) ^ k := x.2
  have h₁ : LinearMap.range (ExteriorAlgebra.ι R (M := M × N)) =
      (LinearMap.range (LinearMap.inl R M N)).map (ExteriorAlgebra.ι R) +
        (LinearMap.range (LinearMap.inr R M N)).map (ExteriorAlgebra.ι R) := by
    rw [Submodule.add_eq_sup, ← Submodule.map_sup, LinearMap.sup_range_inl_inr, Submodule.map_top]
  rw [h₁, commute_range_ι.add_pow'] at hx
  obtain ⟨y, hy, hxy⟩ : x.1 ∈ (⨆ p ∈ Finset.antidiagonal k,
      LinearMap.range (mulMap (R := R) (M := M) (N := N) k p)).map (⋀[R]^k (M × N)).subtype := by
    refine Finset.sum_induction (p := (· ≤ Submodule.map _ _)) _ (fun _ _ => sup_le) bot_le
      (fun p hp => ?_) hx
    have hp' := Finset.mem_antidiagonal.1 hp
    rw [nsmul_eq_self (Nat.choose_pos (Nat.le.intro hp')).ne', range_ι_pow, range_ι_pow,
      Submodule.mul_le]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨mulMap k p (⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩), ?_, ?_⟩
    · exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp ⟨_, rfl⟩)
    · rw [mulMap, dif_pos hp', TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      exact congrArg₂ (· * ·) (coe_map_apply (.inl R M N) p.1 ⟨a, ha⟩)
        (coe_map_apply (.inr R M N) p.2 ⟨b, hb⟩)
  exact Subtype.ext hxy ▸ hy

end ComplementaryLemmas.ExteriorPowers
