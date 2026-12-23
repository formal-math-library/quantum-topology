/-
Brackets of root vectors.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Decomposition
import Mathlib.Algebra.Lie.Sl2

/-!
# Brackets of root vectors

In a root decomposition the root vectors of two roots whose sum is a root have non-zero bracket:
otherwise the second would be a highest vector for the `sl₂` of the first, and the string through
the vector of the sum would have to pass through it from above.

## Main results

* `HopfAlgebra.RootDecomposition.lie_rootVec_ne_zero`: the bracket is non-zero.
-/

noncomputable section

open RootPairing Set

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X}

/-- Weights add under the bracket. -/
theorem lie_torusLie_lie {x y : X} {ξ η : PointDerivation k H}
    (hξ : ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l x • ξ)
    (hη : ∀ l : X →+ k, ⁅torusLie φ l, η⁆ = l y • η) (l : X →+ k) :
    ⁅torusLie φ l, ⁅ξ, η⁆⁆ = l (x + y) • ⁅ξ, η⁆ := by
  rw [leibniz_lie, hξ, hη, smul_lie, lie_smul, map_add, add_smul]

/-- The weight of an iterated bracket. -/
theorem lie_torusLie_pow {x y : X} {ξ η : PointDerivation k H}
    (hξ : ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l x • ξ)
    (hη : ∀ l : X →+ k, ⁅torusLie φ l, η⁆ = l y • η) (r : ℕ) (l : X →+ k) :
    ⁅torusLie φ l,
        (LieModule.toEnd k (PointDerivation k H) (PointDerivation k H) ξ ^ r) η⁆ =
      l (y + r • x) • (LieModule.toEnd k (PointDerivation k H) (PointDerivation k H) ξ ^ r) η := by
  induction r generalizing l with
  | zero => simpa using hη l
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply,
      lie_torusLie_lie hξ ih, succ_nsmul]
    congr 2
    abel

namespace RootDecomposition

variable {ι Y : Type*} [AddCommGroup Y] {R : RootDatum ι X Y} (F : RootDecomposition φ R)

include F in
/-- The coroot vector is not zero. -/
theorem torusLie_corootMap_ne_zero [CharZero k] (i : ι) :
    torusLie φ (corootMap k R i) ≠ 0 := fun h ↦ F.rootVec_ne_zero i <| by
  have := F.lie_corootMap_self i
  rw [h, zero_lie] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero

/-- The triple of a root. -/
theorem isSl2Triple [CharZero k] (i : ι) :
    IsSl2Triple (torusLie φ (corootMap k R i)) (F.rootVec i)
      (F.rootVec (R.reflectionPerm i i)) where
  h_ne_zero := F.torusLie_corootMap_ne_zero i
  lie_e_f := F.lie_neg i
  lie_h_e_nsmul := by rw [F.lie_corootMap_self, two_nsmul, two_smul]
  lie_h_f_nsmul := by rw [F.lie_corootMap_neg, neg_smul, two_nsmul, two_smul]

variable [CharZero k] [Finite ι] [Module.Free ℤ X] [Algebra.FiniteType k H]

/-- The vectors of two roots whose sum is a root have non-zero bracket. -/
theorem lie_rootVec_ne_zero {i j m : ι} (h : R.root i + R.root j = R.root m) :
    ⁅F.rootVec i, F.rootVec j⁆ ≠ 0 := by
  intro h0
  let T := LieModule.toEnd k (PointDerivation k H) (PointDerivation k H)
  have hp : ∀ q, ⁅torusLie φ (corootMap k R i), F.rootVec q⁆ =
      ((R.pairing q i : ℤ) : k) • F.rootVec q := fun q ↦ by
    rw [F.lie_torus, corootMap_apply, root_coroot'_eq_pairing]
  have hPj : (F.isSl2Triple i).HasPrimitiveVectorWith (F.rootVec j) ((R.pairing j i : ℤ) : k) :=
    ⟨F.rootVec_ne_zero j, hp j, h0⟩
  obtain ⟨n, hn⟩ := hPj.exists_nat
  have hnZ : R.pairing j i = n := Int.cast_injective (α := k) (by simpa using hn)
  have hmZ : R.pairing m i = n + 2 := by
    have : R.coroot' i (R.root m) = R.coroot' i (R.root i) + R.coroot' i (R.root j) := by
      rw [← h, map_add]
    rw [root_coroot'_eq_pairing, root_coroot'_eq_pairing, root_coroot'_eq_pairing, pairing_same,
      hnZ] at this
    rw [this]; ring
  -- the string upwards from the vector of the sum stops
  obtain ⟨r, hr, hr'⟩ : ∃ r, (T (F.rootVec i) ^ r) (F.rootVec m) ≠ 0 ∧
      (T (F.rootVec i) ^ (r + 1)) (F.rootVec m) = 0 := by
    have : ∃ r, (T (F.rootVec i) ^ r) (F.rootVec m) = 0 := by
      by_contra! hall
      have hmem : ∀ r : ℕ, R.root m + r • R.root i ∈ insert 0 (range R.root) := fun r ↦ by
        rcases F.eigen_cases (hall r)
          (fun l ↦ lie_torusLie_pow (fun l ↦ F.lie_torus l i) (fun l ↦ F.lie_torus l m) r l) with
          ⟨hz, -⟩ | ⟨q, hq, -⟩
        · exact Or.inl hz
        · exact Or.inr ⟨q, hq⟩
      have hinj : Function.Injective fun r : ℕ ↦ R.root m + r • R.root i := fun a b hab ↦ by
        have := R.isAddTorsionFree_weight
        have hab' : a • R.root i = b • R.root i := add_left_cancel hab
        rw [← natCast_zsmul, ← natCast_zsmul] at hab'
        exact_mod_cast smul_left_injective ℤ (R.ne_zero i) hab'
      exact Set.infinite_range_of_injective hinj
        (((Set.finite_range R.root).insert 0).subset (range_subset_iff.2 hmem))
    exact Nat.exists_not_and_succ_of_not_zero_of_exists
      (by simpa [T] using F.rootVec_ne_zero m) this
  set w := (T (F.rootVec i) ^ r) (F.rootVec m) with hw
  have hPw : (F.isSl2Triple i).HasPrimitiveVectorWith w (((n + 2 + 2 * r : ℕ) : k)) := by
    refine ⟨hr, ?_, ?_⟩
    · rw [hw, (F.isSl2Triple i).lie_h_pow_toEnd_e (hp m), hmZ]
      push_cast
      rfl
    · rw [hw, IsSl2Triple.lie_e_pow_toEnd_e]
      exact hr'
  -- coming down from the top it meets the line of the second root
  set f := F.rootVec (R.reflectionPerm i i) with hf
  have hu := hPw.pow_toEnd_f_ne_zero_of_eq_nat rfl (i := r + 1) (by omega)
  have hwu : ∀ l : X →+ k, ⁅torusLie φ l, (T f ^ (r + 1)) w⁆ =
      l (R.root j) • (T f ^ (r + 1)) w := fun l ↦ by
    have := lie_torusLie_pow (ξ := f) (η := w) (fun l ↦ F.lie_torus l _)
      (fun l ↦ lie_torusLie_pow (fun l ↦ F.lie_torus l i) (fun l ↦ F.lie_torus l m) r l) (r + 1) l
    rw [this]
    congr 2
    rw [← h, root_reflectionPerm, reflection_apply_self, succ_nsmul, smul_neg]
    abel
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (F.mem_span_rootVec hwu)
  have hzero : ⁅F.rootVec i, (T f ^ (r + 1)) w⁆ = 0 := by rw [← hc, lie_smul, h0, smul_zero]
  rw [hPw.lie_e_pow_succ_toEnd_f] at hzero
  refine hPw.pow_toEnd_f_ne_zero_of_eq_nat rfl (i := r) (by omega)
    ((smul_eq_zero.1 hzero).resolve_left (mul_ne_zero (Nat.cast_add_one_ne_zero r) ?_))
  rw [sub_ne_zero, Nat.cast_inj.ne]
  omega

end RootDecomposition

end HopfAlgebra
