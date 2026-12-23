import Canon.Lemmas.ComplementaryLemmas.CoherentModules.Linear

/-!
# The laws of the comparison of a linear functor

The comparison of a linear functor `F` between infinity-categories tensored over a monoidal one
respects the associators and the unit homotopies of source and target.

## Main results

* `ComplementaryLemmas.CoherentModules.linear_associator`: the law of the associators.
* `ComplementaryLemmas.CoherentModules.linear_unit`: the law of the unit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.HomotopyAction
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace ComplementaryLemmas

namespace CoherentModules

variable {A M M' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : M' ⟶ A} {F : M ⟶ M'}
  {hF : IsLinearFunctor p r r' F} {h : IsLeftTensored p r} {h' : IsLeftTensored p r'}
  {T : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre p (pt 1) : SSet.{u}) ⟶ (fibre p (pt 1) : SSet.{u})}
  {S : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre (r ≫ p) (pt 0) : SSet.{u}) ⟶
    (fibre (r ≫ p) (pt 0) : SSet.{u})}
  {S' : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre (r' ≫ p) (pt 0) : SSet.{u}) ⟶
    (fibre (r' ≫ p) (pt 0) : SSet.{u})}
  {C : TensorData (selfSetting h.isDeltaMonoidal).over T}
  {D : TensorData (moduleSetting h).over S} {D' : TensorData (moduleSetting h').over S'}
  {K : SSet.{u}}

/-- The comparison of a linear functor respects the associators, for homotopies. -/
theorem linear_associator {a b : K ⟶ (fibre p (pt 1) : SSet.{u})}
    {m : K ⟶ (fibre (r ≫ p) (pt 0) : SSet.{u})}
    {H : K ⊗ Δ[1] ⟶ (fibre (r ≫ p) (pt 0) : SSet.{u})} {h₀ : ι₀ ≫ H = lift (lift a b ≫ T) m ≫ S}
    {h₁ : ι₁ ≫ H = lift a (lift b m ≫ S) ≫ S}
    (hβ : TensorData.IsAssociator h.isDeltaMonoidal (moduleSetting h) C D a b m (vert H h₀ h₁))
    {H' H₁ H₂ H₃ : K ⊗ Δ[1] ⟶ (fibre (r' ≫ p) (pt 0) : SSet.{u})}
    {h₀' : ι₀ ≫ H' = lift (lift a b ≫ T) (m ≫ hF.underlying) ≫ S'}
    {h₁' : ι₁ ≫ H' = lift a (lift b (m ≫ hF.underlying) ≫ S') ≫ S'}
    (hβ' : TensorData.IsAssociator h.isDeltaMonoidal (moduleSetting h') C D' a b
      (m ≫ hF.underlying) (vert H' h₀' h₁'))
    {a₁ : ι₀ ≫ H₁ = (lift (lift a b ≫ T) m ≫ S) ≫ hF.underlying}
    {b₁ : ι₁ ≫ H₁ = lift (lift a b ≫ T) (m ≫ hF.underlying) ≫ S'}
    (e₁ : IsLinear hF h h' D D' (lift a b ≫ T) m (vert H₁ a₁ b₁))
    {a₂ : ι₀ ≫ H₂ = (lift b m ≫ S) ≫ hF.underlying}
    {b₂ : ι₁ ≫ H₂ = lift b (m ≫ hF.underlying) ≫ S'}
    (e₂ : IsLinear hF h h' D D' b m (vert H₂ a₂ b₂))
    {a₃ : ι₀ ≫ H₃ = (lift a (lift b m ≫ S) ≫ S) ≫ hF.underlying}
    {b₃ : ι₁ ≫ H₃ = lift a ((lift b m ≫ S) ≫ hF.underlying) ≫ S'}
    (e₃ : IsLinear hF h h' D D' a (lift b m ≫ S) (vert H₃ a₃ b₃)) :
    vert (H ≫ hF.underlying) (u := (lift (lift a b ≫ T) m ≫ S) ≫ hF.underlying)
        (by rw [← h₀]; rfl) (by rw [← h₁]; rfl) ≫ vert H₃ a₃ b₃ ≫
      vert (lift (fst K Δ[1] ≫ a) H₂ ≫ S') (by rw [← a₂]; rfl) (by rw [← b₂]; rfl) =
    vert H₁ a₁ b₁ ≫ vert H' h₀' h₁' := by
  rw [Subsingleton.elim (moduleSetting h) (linearSetting hF h)] at hβ
  have k₂ := TensorData.isMap_op (moduleSetting h') D'
    (rfl : lift a ((lift b m ≫ S) ≫ hF.underlying) ≫ S' = _)
    (rfl : lift a (lift b (m ≫ hF.underlying) ≫ S') ≫ S' = _) (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ a) a₂ b₂
  rw [vert_fst] at k₂
  have := Operation.isLinear_associator (isCoOver_linearHo hF h h' K)
    ((linearSetting hF h).hasPairs K) ((moduleSetting h').hasPairs K)
    (TensorData.isTensor_op _ C _) (TensorData.isTensor_op _ D _)
    (TensorData.isTensor_op _ D _) (TensorData.isTensor_op _ D _) (TensorData.isTensor_op _ D' _)
    (TensorData.isTensor_op _ D' _) (TensorData.isTensor_op _ D' _) (TensorData.isTensor_op _ D' _)
    hβ hβ' e₁ e₂ e₃ k₂
  exact (congrArg (· ≫ _) (post_vert F (comp_eq_of_isLinearFunctor hF) H h₀ h₁).symm).trans
    this

/-- The comparison of a linear functor respects the units, for homotopies. -/
theorem linear_unit {e : (fibre p (pt 1) : SSet.{u}) _⦋0⦌} {U : UnitData p e}
    {m : K ⟶ (fibre (r ≫ p) (pt 0) : SSet.{u})}
    {H : K ⊗ Δ[1] ⟶ (fibre (r ≫ p) (pt 0) : SSet.{u})} {h₀ : ι₀ ≫ H = lift (SSet.const e) m ≫ S}
    {h₁ : ι₁ ≫ H = m} (hl : U.IsLeftUnit (moduleSetting h) D m (vert H h₀ h₁))
    {H' H₁ : K ⊗ Δ[1] ⟶ (fibre (r' ≫ p) (pt 0) : SSet.{u})}
    {h₀' : ι₀ ≫ H' = lift (SSet.const e) (m ≫ hF.underlying) ≫ S'}
    {h₁' : ι₁ ≫ H' = m ≫ hF.underlying}
    (hl' : U.IsLeftUnit (moduleSetting h') D' (m ≫ hF.underlying) (vert H' h₀' h₁'))
    {a₁ : ι₀ ≫ H₁ = (lift (SSet.const e) m ≫ S) ≫ hF.underlying}
    {b₁ : ι₁ ≫ H₁ = lift (SSet.const e) (m ≫ hF.underlying) ≫ S'}
    (e₁ : IsLinear hF h h' D D' (SSet.const e) m (vert H₁ a₁ b₁)) :
    vert (H ≫ hF.underlying) (u := (lift (SSet.const e) m ≫ S) ≫ hF.underlying)
        (v := m ≫ hF.underlying) (by rw [← h₀]; rfl) (by rw [← Category.assoc, h₁]) =
      vert H₁ a₁ b₁ ≫ vert H' h₀' h₁' := by
  rw [Subsingleton.elim (moduleSetting h) (linearSetting hF h)] at hl
  have := Operation.isLinear_unit (isCoOver_linearHo hF h h' K)
    (hasEmpty (isDeltaMonoidal_powerProj K h.isDeltaMonoidal)) ((linearSetting hF h).hasPairs K)
    ((moduleSetting h').hasPairs K) (U.isCoOver_map h.isDeltaMonoidal K)
    (TensorData.isTensor_op _ D _) (TensorData.isTensor_op _ D' _) hl hl' e₁
  exact (post_vert F (comp_eq_of_isLinearFunctor hF) H h₀ h₁).symm.trans this

end CoherentModules

end ComplementaryLemmas
