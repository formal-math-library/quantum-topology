import Canon.AlgebraicTopology.KTheory.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

open Bundle OnePoint

namespace HT.Witnesses.AlgebraicTopology.KTheory.Basic

/-- The affine coordinate `[1 : z] ↦ z` of `ℂP¹`, extended by `1` at `∞`. -/
noncomputable def affineCoord : OnePoint ℂ → ℂ := fun x => OnePoint.elim x 1 id

theorem affineCoord_coe (z : ℂ) : affineCoord z = z := rfl

/-- The two chart domains: `U₀ = ℂ` and `U₁ = ℂP¹ ∖ {0}`. -/
def chart : Fin 2 → Set (OnePoint ℂ)
  | 0 => Set.range ((↑) : ℂ → OnePoint ℂ)
  | 1 => {x | x ≠ ((0 : ℂ) : OnePoint ℂ)}

theorem affineCoord_ne_zero {x : OnePoint ℂ} (h₀ : x ∈ chart 0) (h₁ : x ∈ chart 1) :
    affineCoord x ≠ 0 := by
  obtain ⟨z, rfl⟩ := h₀
  rintro rfl
  exact h₁ rfl

theorem continuousOn_affineCoord : ContinuousOn affineCoord (chart 0) := by
  rintro _ ⟨z, rfl⟩
  exact (isOpenEmbedding_coe.continuousAt_iff (g := affineCoord).1
    continuous_id.continuousAt).continuousWithinAt

/-- The vector bundle core of the tautological line bundle `γ¹` over `ℂP¹`: fibre `ℂ`, two
charts, transition `g ^ (j - i)` with `g` the affine coordinate. -/
noncomputable def tautologicalCore : VectorBundleCore ℂ (OnePoint ℂ) ℂ (Fin 2) where
  baseSet := chart
  isOpen_baseSet
    | 0 => isOpen_range_coe
    | 1 => isOpen_ne_fun continuous_id continuous_const
  indexAt x := OnePoint.elim x 1 fun _ => 0
  mem_baseSet_at x := by
    induction x using OnePoint.rec with
    | infty => exact infty_ne_coe 0
    | coe z => exact ⟨z, rfl⟩
  coordChange i j x := (affineCoord x ^ ((j : ℤ) - i)) • ContinuousLinearMap.id ℂ ℂ
  coordChange_self i x _ v := by simp
  continuousOn_coordChange i j := by
    refine ((continuous_id.smul continuous_const :
      Continuous fun c : ℂ => c • ContinuousLinearMap.id ℂ ℂ)).comp_continuousOn ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Nat.cast_zero, Nat.cast_one, sub_self, zpow_zero]
    · exact continuousOn_const
    · simpa using continuousOn_affineCoord.mono Set.inter_subset_left
    · exact (continuousOn_affineCoord.mono Set.inter_subset_right).zpow₀ _ fun x hx =>
        Or.inl (affineCoord_ne_zero hx.2 hx.1)
    · exact continuousOn_const
  coordChange_comp i j k x hx v := by
    obtain ⟨⟨hi, hj⟩, hk⟩ := hx
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    congr 1
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hi hj hk ⊢ <;>
      first
      | rfl
      | field_simp [affineCoord_ne_zero hi hj]
      | field_simp [affineCoord_ne_zero hj hi]

/-- The *tautological (canonical) line bundle* `γ¹` over `ℂP¹ = OnePoint ℂ`: the complex line
bundle glued from `U₀ × ℂ` and `U₁ × ℂ` by the clutching function `z` on `U₀ ∩ U₁ = ℂˣ`, as a
`ComplexVectorBundle` through `ofVectorBundle` with model fibre `ℂ`.
Catalogue: ht-def-vect-x-the-semi-ring-of-vector-bundles-over-x. -/
noncomputable def gamma1 : ComplexVectorBundle (OnePoint ℂ) :=
  ComplexVectorBundle.ofVectorBundle ℂ tautologicalCore.Fiber

/-- `γ¹` is a line bundle: every fibre has complex dimension `1`. -/
theorem finrank_gamma1 (x : OnePoint ℂ) : Module.finrank ℂ (gamma1.E x) = 1 :=
  Module.finrank_self ℂ

end HT.Witnesses.AlgebraicTopology.KTheory.Basic
