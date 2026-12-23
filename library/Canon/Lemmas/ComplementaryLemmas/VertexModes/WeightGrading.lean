import Canon.Algebra.Vertex.Rational
import Canon.Lemmas.ComplementaryLemmas.VertexModes.AdjointFields

/-!
# The grading of a chiral algebra by weights

The eigenspaces of the mode `L₀` of the conformal vector grade the vertex algebra of a chiral
algebra.
-/

open VertexOperator

noncomputable section

namespace ComplementaryLemmas.VertexModes

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ChiralAlgebra V)

/-- The vectors of weight `n`. -/
def weightPiece (n : ℤ) : Submodule ℂ V :=
  Module.End.eigenspace (ncoeff (C.field C.conformalVector) 1) n

theorem weightPiece_apply {n : ℤ} {a : V} :
    a ∈ weightPiece C n ↔ ncoeff (C.field C.conformalVector) 1 a = (n : ℂ) • a :=
  Module.End.mem_eigenspace_iff

/-- The commutator of `L₀` with a mode. -/
theorem weight_ncoeff {k l n : ℤ} {a b : V} (ha : a ∈ weightPiece C k) (hb : b ∈ weightPiece C l) :
    ncoeff (C.field a) n b ∈ weightPiece C (k + l - n - 1) := by
  rw [weightPiece_apply] at ha hb ⊢
  have h := C.borcherds C.conformalVector a b 1 n 0
  rw [finsum_eq_finsetSum_of_support_subset (s := Finset.range 2) _ fun j hj => ?_,
    finsum_eq_single _ 0 fun j hj => by
      rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul],
    Finset.sum_range_succ, Finset.sum_range_one] at h
  · simp only [Nat.cast_zero, Nat.cast_one, add_zero, zero_add, sub_zero, Int.cast_zero,
      Int.cast_one, Ring.choose_zero_right, Ring.choose_one_right, one_smul, pow_zero, mul_one,
      zpow_zero] at h
    rw [C.translation, ha, hb, map_smul, map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, eq_sub_iff_add_eq] at h
    rw [← h, show 1 + n - 1 = n by ring]
    push_cast
    module
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hj2
    refine hj ?_
    dsimp only
    rw [Int.cast_one, show (1 : ℂ) = ((1 : ℕ) : ℂ) by simp, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]

/-- The grading of the vertex algebra of a chiral algebra by the weights. -/
def weightGrading : C.toVertexAlgebra.Grading where
  piece := weightPiece C
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨(Module.End.eigenspaces_iSupIndep _).comp Int.cast_injective, eq_top_iff.2 ?_⟩
    rw [← C.iSup_eigenspace]
    exact iSup_le fun k => le_iSup_of_le (k : ℤ) (by rw [weightPiece, Int.cast_natCast])
  vacuum_mem := by
    rw [weightPiece_apply, Int.cast_zero, zero_smul]
    exact C.ncoeff_vacuum_of_nonneg _ 1 zero_le_one
  translation_mem k a ha := by
    have h0 : C.vacuum ∈ weightPiece C 0 := by
      rw [weightPiece_apply, Int.cast_zero, zero_smul]
      exact C.ncoeff_vacuum_of_nonneg _ 1 zero_le_one
    rw [translation_apply]
    have h := weight_ncoeff C (n := -2) ha h0
    rwa [show k + 0 - -2 - 1 = k + 1 by ring] at h
  ncoeff_mem k l n a b := weight_ncoeff C

/-- There are no vectors of negative weight. -/
theorem weightPiece_of_neg {n : ℤ} (hn : n < 0) : weightPiece C n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  have h := (Module.End.eigenspaces_iSupIndep (ncoeff (C.field C.conformalVector) 1)) n
  have hle : ⨆ k : ℕ, Module.End.eigenspace (ncoeff (C.field C.conformalVector) 1) (k : ℂ) ≤
      ⨆ (μ : ℂ) (_ : μ ≠ n), Module.End.eigenspace (ncoeff (C.field C.conformalVector) 1) μ :=
    iSup_le fun k => le_iSup₂_of_le (k : ℂ) (fun hk => by
      have : (k : ℤ) = n := by exact_mod_cast hk
      omega) le_rfl
  exact Submodule.disjoint_def.1 h v hv (hle (C.iSup_eigenspace ▸ Submodule.mem_top))

end ComplementaryLemmas.VertexModes
