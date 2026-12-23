import Canon.AlgebraicTopology.Spectrum.Equivariant.SModule.Basic

/-!
# The exchange of the two summands of `U ⊕ U`
-/

open CategoryTheory CoordinateFree
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- The exchange of the two summands, as a pair. -/
def ThomPoint.swap (V₁ V₂ : Submodule ℝ U) :
    ThomPoint (sumSubspace V₁ V₂) (sumSubspace V₂ V₁) where
  isometry := ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ U (Equiv.swap 0 1)).toLinearIsometry⟩
  vector := 0
  map_mem _ hx := ⟨hx.2, hx.1⟩
  vector_mem := zero_mem _
  inner_eq_zero _ _ := inner_zero_right _

theorem ThomPoint.affine_swap (V₁ V₂ : Submodule ℝ U) (x : PiLp 2 fun _ : Fin 2 => U) :
    (ThomPoint.swap V₁ V₂).affine x = toLp 2 ![x 1, x 0] :=
  (add_zero _).trans (PiLp.ext fun i => by fin_cases i <;> rfl)

theorem ThomPoint.swap_comp_swap (V₁ V₂ : Submodule ℝ U) :
    (ThomPoint.swap V₂ V₁).comp (.swap V₁ V₂) = .id _ :=
  ThomPoint.ext_affine fun x => by
    rw [affine_comp, affine_swap, affine_swap, affine_id]
    exact PiLp.ext fun i => by fin_cases i <;> rfl

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

end ComplementaryLemmas
