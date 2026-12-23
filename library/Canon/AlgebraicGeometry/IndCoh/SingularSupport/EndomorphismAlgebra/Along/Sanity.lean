import Canon.AlgebraicGeometry.IndCoh.SingularSupport.EndomorphismAlgebra.Along

universe w' w u

namespace AlgebraicGeometry.RelativeFlatDataAlong.Sanity

open CategoryTheory Simplicial

section
variable {V : SSet.{u + 1}} {μV : V.MonoidalData} {Q : AffineQCoh.{w} V μV}
  {D : AffineIndCoh.{w} AffineScheme.{u} V μV} {A : AffineQCohAction Q D}
  {ω : D.DualizingSheaf} {Y Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} {f : Y ⟶ Z}
  {μ : SSet.MonoidalData (A.shiftedDifferentialOperators ω Z)}
  (F : RelativeFlatDataAlong.{w'} A ω f μ)

/-- `D(f)` is defined only over a perfect target: `Z` is a perfect stack. -/
theorem isPerfectStack_target (G : RelativeFlatDataAlong.{w'} A ω f μ) : Q.IsPerfectStack Z :=
  G.perfect

/-- `Ind : QC(Y) → Flat(Y/Z)` is a left adjoint, out of `QC(Y) = Q.qcoh Y`. -/
theorem ind_isLeftAdjoint_along : SSet.IsLeftAdjointMap F.ind := by
  obtain ⟨h₁, h₂, ⟨adj⟩⟩ := F.ind_adj
  exact ⟨h₁, h₂, Bicategory.IsLeftAdjoint.mk adj⟩

/-- The forgetful functor of the category `Flat(Y/Z)` of relative flat connections of `f` to
`QC(Y)` is a right adjoint. -/
theorem relativeFlat_oblv_isRightAdjoint :
    SSet.IsRightAdjointMap (F.flatIso.hom ≫ AffineQCohAction.relativeFlat.oblv A ω f) := by
  obtain ⟨h₁, h₂, ⟨adj⟩⟩ := F.ind_adj
  exact ⟨h₂, h₁, Bicategory.IsRightAdjoint.mk adj⟩

/-- Agreement: the abstract bundle of `F` has `QC(Y) = Q.qcoh Y`, and its `O_Y` is the unit
`Q.unit Y` of the tensor product of `QC(Y)`. -/
theorem toRelativeFlatData_structureSheaf :
    F.toRelativeFlatData.qcoh = Q.qcoh Y ∧ F.toRelativeFlatData.structureSheaf = Q.unit Y :=
  ⟨rfl, rfl⟩

/-- Agreement: `D(f)` along `f` is the auxiliary `EnhancedDiffOps` of the abstract bundle of `F`. -/
theorem enhancedDiffOpsAlong_eq : F.EnhancedDiffOpsAlong = F.toRelativeFlatData.EnhancedDiffOps :=
  rfl

theorem enhancedDiffOpsAlong_factor (E E' : F.EnhancedDiffOpsAlong) :
    ∃ g : SSet.Edge E.alg.X E'.alg.X,
      SSet.IsComposite ((F.flat.action.actOn (F.ind.app _ (Q.unit Y))).app _ g.edge)
        E'.act.edge E.act.edge :=
  E'.factor _ E.act

/-- When `H(Z)` is symmetric monoidal, the E1 endomorphism algebra of `Ind(O_Y)` is a realisation
of `D(f)`. -/
theorem nonempty_enhancedDiffOpsAlong_of_endomorphismAlgebra (σ : μ.SymmetricData)
    (h : Nonempty (μ.EndomorphismAlgebra σ F.flat (F.ind.app _ (Q.unit Y)))) :
    Nonempty F.EnhancedDiffOpsAlong := by
  obtain ⟨E⟩ := h
  exact ⟨{ alg := E.alg.toAlgebraObject
           act := E.act
           mul_act := E.mul_act
           one_act := E.one_act
           factor := E.factor
           unique := E.unique }⟩

end

end AlgebraicGeometry.RelativeFlatDataAlong.Sanity

