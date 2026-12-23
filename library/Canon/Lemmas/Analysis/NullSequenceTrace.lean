import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A non-closed set with finite traces on finite-dimensional subspaces

In an infinite-dimensional real normed space a linearly independent sequence, rescaled to tend
to zero, is a set that is not closed although it meets every finite-dimensional subspace in a
finite set. So the colimit topology over the finite-dimensional subspaces is strictly finer than
the norm topology.
-/

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- An infinite-dimensional real vector space has a linearly independent sequence. -/
theorem exists_linearIndependent_nat_of_not_finiteDimensional (h : ¬ FiniteDimensional ℝ U) :
    ∃ v : ℕ → U, LinearIndependent ℝ v := by
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex ℝ U) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact h (Module.Finite.of_basis (Module.Basis.ofVectorSpace ℝ U))
  exact ⟨_, (Module.Basis.ofVectorSpace ℝ U).linearIndependent.comp _
    (Infinite.natEmbedding _).injective⟩

/-- In an infinite-dimensional real normed space there is a set that is not closed and whose
trace on every finite-dimensional subspace is finite. -/
theorem exists_finite_preimage_subtype_not_isClosed (h : ¬ FiniteDimensional ℝ U) :
    ∃ S : Set U, (∀ V : Submodule ℝ U, FiniteDimensional ℝ V → (V.subtype ⁻¹' S).Finite) ∧
      ¬ IsClosed S := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_nat_of_not_finiteDimensional h
  have hv0 : ∀ n, v n ≠ 0 := fun n => hv.ne_zero n
  have hc : ∀ n : ℕ, ((n + 1 : ℝ) * ‖v n‖)⁻¹ ≠ 0 := fun n =>
    inv_ne_zero (mul_ne_zero (Nat.cast_add_one_ne_zero n) (norm_ne_zero_iff.2 (hv0 n)))
  refine ⟨Set.range fun n : ℕ => ((n + 1 : ℝ) * ‖v n‖)⁻¹ • v n, fun V hV => ?_, fun hS => ?_⟩
  · have hfin : Finite {n : ℕ // v n ∈ V} := by
      have hli : LinearIndependent ℝ fun n : {n : ℕ // v n ∈ V} => (⟨v n, n.2⟩ : V) :=
        LinearIndependent.of_comp V.subtype (hv.comp _ Subtype.val_injective)
      exact hli.finite
    refine (Set.finite_range fun n : {n : ℕ // v n ∈ V} =>
      (⟨((n + 1 : ℝ) * ‖v n‖)⁻¹ • v n, V.smul_mem _ n.2⟩ : V)).subset ?_
    rintro x ⟨n, hn⟩
    have hx : ((n + 1 : ℝ) * ‖v n‖)⁻¹ • v n ∈ V := by
      rw [show ((n + 1 : ℝ) * ‖v n‖)⁻¹ • v n = (x : U) from hn]
      exact x.2
    exact ⟨⟨n, (V.smul_mem_iff (hc n)).1 hx⟩, Subtype.ext hn⟩
  · have hlim : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ) * ‖v n‖)⁻¹ • v n) Filter.atTop
        (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      have hn : ∀ n : ℕ, ‖((n + 1 : ℝ) * ‖v n‖)⁻¹ • v n‖ = 1 / ((n : ℝ) + 1) := fun n => by
        have h1 : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
        have h2 : ‖v n‖ ≠ 0 := norm_ne_zero_iff.2 (hv0 n)
        rw [norm_smul, norm_inv, norm_mul, norm_norm, Real.norm_of_nonneg h1.le]
        field_simp
      simp only [hn]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n, hn⟩ := hS.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => ⟨n, rfl⟩)
    exact smul_ne_zero (hc n) (hv0 n) hn
