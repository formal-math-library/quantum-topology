/-
Roots with respect to a nilpotent subalgebra are its nonzero generalised weights.
-/
import Canon.Lie.Root
import Mathlib.Algebra.Lie.Weights.RootSystem

/-!
# Roots by eigenvectors and by generalised weights

The roots of a Lie algebra with respect to a Cartan subalgebra are often introduced as the nonzero
linear forms whose generalised weight space is not zero.  In characteristic zero this gives the
linear forms with a common eigenvector, for every nilpotent subalgebra of a Lie algebra of finite
dimension and inside every ideal, whether the subalgebra acts diagonally or not.  For a semisimple
Lie algebra with a splitting Cartan subalgebra the simple roots of a base are a basis of the dual
of the subalgebra.

## Main results

* `Checks.LieRoots.isRootOf_iff_exists_weight`: the roots are the nonzero generalised weights.
* `Checks.LieRoots.span_range_eq_top`: a base spans the linear forms.
* `Checks.LieRoots.card_eq_finrank`: a base has as many members as the rank.
-/

namespace Checks.LieRoots

open LieModule LieAlgebra

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L)

/-- With respect to a nilpotent subalgebra, as every Cartan subalgebra is, the roots of an ideal
are the nonzero weights of the ideal: the linear forms whose generalised weight space in the ideal
is not zero. -/
theorem isRootOf_iff_exists_weight [LieRing.IsNilpotent H] (I : LieIdeal K L)
    (β : Module.Dual K H) :
    H.IsRootOf I β ↔ ∃ χ : Weight K H I, χ.IsNonZero ∧ (χ : H → K) = β := by
  constructor
  · rintro ⟨h0, x, hxI, hx0, hx⟩
    have hw : (⟨x, hxI⟩ : I) ∈ weightSpace I (β : H → K) := by
      rw [mem_weightSpace]
      exact fun h => Subtype.ext (hx h)
    have hg : genWeightSpace I (β : H → K) ≠ ⊥ := fun e => by
      have hz := (LieSubmodule.mem_bot _).1 (e ▸ weightSpace_le_genWeightSpace I (β : H → K) hw)
      exact hx0 (congrArg Subtype.val hz)
    exact ⟨⟨β, hg⟩, fun e => h0 (LinearMap.ext fun y => congrFun e y), rfl⟩
  · rintro ⟨χ, hχ, hβ⟩
    obtain ⟨x, hx0, hx⟩ := exists_forall_lie_eq_smul K H I χ
    refine ⟨fun e => hχ ?_, x, x.2, fun e => hx0 (Subtype.ext e), fun h => ?_⟩
    · funext y
      rw [hβ, e]
      rfl
    · rw [← hβ]
      exact congrArg Subtype.val (hx h)

variable [IsKilling K L] [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {ι : Type*} [Fintype ι] {α : ι → Module.Dual K H}

/-- The simple roots of a semisimple Lie algebra span the linear forms on the Cartan subalgebra;
being linearly independent they are a basis. -/
theorem span_range_eq_top (h : H.IsRootBase α) : Submodule.span K (Set.range α) = ⊤ := by
  rw [eq_top_iff, ← IsKilling.span_weight_isNonZero_eq_top K L H, Submodule.span_le]
  rintro _ ⟨χ, hχ, rfl⟩
  obtain ⟨x, hx0, hx⟩ := exists_forall_lie_eq_smul K H L χ
  have hr : H.IsRootOf ⊤ χ.toLinear := by
    refine ⟨fun e => hχ ?_, x, LieSubmodule.mem_top _, hx0, hx⟩
    funext y
    exact LinearMap.congr_fun e y
  obtain ⟨c, -, hc⟩ := h.2.2.2 _ hr
  rw [hc]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul K]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The number of simple roots of a semisimple Lie algebra is the dimension of the Cartan
subalgebra. -/
theorem card_eq_finrank (h : H.IsRootBase α) : Fintype.card ι = Module.finrank K H := by
  rw [← Subspace.dual_finrank_eq, ← finrank_top K (Module.Dual K H), ← span_range_eq_top H h,
    finrank_span_eq_card h.2.2.1]

end Checks.LieRoots
