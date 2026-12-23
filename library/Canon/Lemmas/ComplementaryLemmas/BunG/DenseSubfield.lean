import Canon.Lemmas.HuberRing.PerfectoidFieldFp
import Mathlib.Analysis.Normed.Field.Approximation

/-!
# Completions of algebraically closed fields

A complete nonarchimedean field with a dense algebraically closed subfield is algebraically closed,
in every characteristic. So the completed algebraic closure of `𝔽_p((X))` is algebraically closed.
-/

open Polynomial

namespace ComplementaryLemmas

/-- A complete nonarchimedean field with a dense algebraically closed subfield is algebraically
closed: a root of a polynomial `f` in a finite extension is a limit of roots of polynomials over the
subfield. -/
theorem isAlgClosed_of_denseRange {K L : Type*} [Field K] [IsAlgClosed K]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [Algebra K L]
    (hi : DenseRange (algebraMap K L)) : IsAlgClosed L := by
  refine IsAlgClosed.of_exists_root L fun f hf hirr => ?_
  let F := f.SplittingField
  let : NormedField F := spectralNorm.normedField L F
  let : NormedAlgebra L F := spectralNorm.normedAlgebra L F
  have hn : f.natDegree ≠ 0 := hirr.natDegree_pos.ne'
  obtain ⟨a, ha⟩ : ∃ a : F, f.aeval a = 0 := by
    obtain ⟨a, ha⟩ := (SplittingField.splits f).exists_eval_eq_zero
      (by rw [degree_map]; exact degree_ne_of_natDegree_ne hn)
    exact ⟨a, by rwa [eval_map_algebraMap] at ha⟩
  have hcl : IsClosed (Set.range (algebraMap L F)) :=
    (algebraMap_isometry L F).isUniformInducing.isComplete_range.isClosed
  obtain ⟨x, rfl⟩ : a ∈ Set.range (algebraMap L F) := by
    refine hcl.closure_subset (Metric.mem_closure_iff.2 fun δ hδ => ?_)
    have hM : 0 < max ‖a‖ 1 := zero_lt_one.trans_le (le_max_right _ _)
    have hε : 0 < (δ / max ‖a‖ 1) ^ f.natDegree / (f.natDegree + 1) := by positivity
    obtain ⟨g, hg, hgf, hco⟩ :=
      exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hi hf hε
    obtain ⟨b, hb, hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε ha hf (hg.map _)
      ((natDegree_map _).trans hgf.symm) hco
      (by rw [Polynomial.map_map]; exact (IsAlgClosed.splits g).map _)
    rw [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) hn,
      div_mul_cancel₀ _ hM.ne'] at hab
    rw [aroots_def, Splits.roots_map ((IsAlgClosed.splits g).map _), Multiset.mem_map] at hb
    obtain ⟨y, -, rfl⟩ := hb
    exact ⟨_, ⟨y, rfl⟩, (dist_eq_norm a _).trans_lt hab⟩
  exact ⟨x, (algebraMap L F).injective (by
    rw [map_zero, ← aeval_algebraMap_apply_eq_algebraMap_eval, ha])⟩

attribute [local instance] PerfectoidFieldFp.normedAlgClosure

/-- The completed algebraic closure of `𝔽_p((X))` is algebraically closed. -/
instance (p : ℕ) [Fact p.Prime] : IsAlgClosed (PerfectoidFieldFp.PerfectoidFp p) :=
  letI : Algebra (AlgebraicClosure (LaurentSeries (ZMod p))) (PerfectoidFieldFp.PerfectoidFp p) :=
    (UniformSpace.Completion.coeRingHom
      (α := AlgebraicClosure (LaurentSeries (ZMod p)))).toAlgebra
  isAlgClosed_of_denseRange (K := AlgebraicClosure (LaurentSeries (ZMod p)))
    UniformSpace.Completion.denseRange_coe

end ComplementaryLemmas
