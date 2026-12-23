import Canon.CategoryTheory.Presentable.DGCategory.Trace

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

noncomputable section

namespace SSet

variable {V : SSet.{u}} {μ : MonoidalData V}

/-- The data of `E^{cofree} = e ⊗_R E` (`E₀^{cofree_x} = e ⊗_{C·(X)} E₀` for `D = IndLisse(X)`):
`R = End(E)`, `e = 𝟙` a right `R`-module (the augmentation), and a colimit cocone of the bar
construction `Bar_n = ((e ⊗ R) ⊗ ⋯ ⊗ R) · E` (`n` factors `R`) with `d₀` the augmentation, the
last face `(x ⊗ R) · E → x · (R · E) → x · E` the action of `End(E)` on `E`, for `0 < i < n` the
face `dᵢ` the multiplication `(T ⊗ R) ⊗ R → T ⊗ (R ⊗ R) → T ⊗ R` of the factors `i`, `i + 1`
(`T` the first `i`), and `sⱼ` the unit `T ⊗ 𝟙 → T ⊗ R` after the first `j + 1` factors.
See more: Arinkin et al., The stack of local systems with restricted variation, §E.3.2–E.3.4,
unnumbered.
Catalogue: rt-con-cofree-extension-e0-cofreex. -/
structure DGCat.CofreeExtension (σ : μ.SymmetricData) (D : DGCat.{w} V μ) (E : D.carrier _⦋0⦌) where
  /-- `R = End(E)`. -/ endAlg : μ.EndomorphismAlgebra σ D E
  /-- `e`, a right `R`-module by the augmentation. -/ aug : μ.RightModule endAlg.alg.toAlgebraObject
  aug_X : aug.X = μ.unit
  /-- `Bar_•(e, R, E)`. -/ bar : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ D.carrier
  bar_obj (n : ℕ) : bar.app (.op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj (.op ⦋n⦌))) =
    D.action.act.app _ ((fun c ↦ μ.tensor.app _ (c, endAlg.alg.X))^[n] aug.X, E)
  face_zero (m : ℕ) : bar.app (.op ⦋1⦌)
      (ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.δ (n := m) 0).op)) =
    ((fun G ↦ μ.tensorRight endAlg.alg.X ≫ G)^[m] (D.action.actOn E)).app _ aug.act.edge
  face_last (m : ℕ) : IsComposite (D.action.associator.component
      ((fun c ↦ μ.tensor.app _ (c, endAlg.alg.X))^[m] aug.X, endAlg.alg.X, E)).edge
    ((lift (const ((fun c ↦ μ.tensor.app _ (c, endAlg.alg.X))^[m] aug.X)) (𝟙 D.carrier) ≫
      D.action.act).app _ endAlg.act.edge)
    (bar.app (.op ⦋1⦌) (ComposableArrows.mk₁
      (AsSmall.up.map (SimplexCategory.δ (n := m) (Fin.last _)).op)))
  face_mul (m : ℕ) (j : Fin (m + 1)) : ∃ h : V _⦋1⦌,
    IsComposite (μ.associator.component ((fun c ↦ μ.tensor.app _ (c, endAlg.alg.X))^[(j : ℕ)]
        aug.X, endAlg.alg.X, endAlg.alg.X)).edge
      ((μ.tensorLeft ((fun c ↦ μ.tensor.app _ (c, endAlg.alg.X))^[(j : ℕ)] aug.X)).app _
        endAlg.alg.mul.edge) h ∧
    bar.app (.op ⦋1⦌) (ComposableArrows.mk₁
        (AsSmall.up.map (SimplexCategory.δ (n := m + 1) j.succ.castSucc).op)) =
      ((fun G ↦ μ.tensorRight endAlg.alg.X ≫ G)^[m - j] (D.action.actOn E)).app _ h
  degen (m : ℕ) (j : Fin (m + 1)) : IsComposite
    (((fun G ↦ μ.tensorRight endAlg.alg.X ≫ G)^[m - j] (D.action.actOn E)).app _
      (μ.rightUnitor.component ((fun c ↦ μ.tensor.app _ (c, endAlg.alg.X))^[(j : ℕ)] aug.X)).edge)
    (bar.app (.op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.σ (n := m) j).op)))
    (((fun G ↦ μ.tensorRight endAlg.alg.X ≫ G)^[m - j] (D.action.actOn E)).app _
      ((μ.tensorLeft ((fun c ↦ μ.tensor.app _ (c, endAlg.alg.X))^[(j : ℕ)] aug.X)).app _
        endAlg.alg.one.edge))
  /-- The colimit cocone; its apex is `e ⊗_R E`. -/ cocone : (coconeSpace bar) _⦋0⦌
  isColimit : IsColimitCocone cocone

/-- The cofree extension `E₀^{cofree_x} = e ⊗_{C·(X)} E₀`, the apex of the bar colimit.
See more: Arinkin et al., The stack of local systems with restricted variation, §E.3.2–E.3.4,
unnumbered.
Catalogue: rt-con-cofree-extension-e0-cofreex. -/
def DGCat.CofreeExtension.obj {σ : μ.SymmetricData} {D : DGCat.{w} V μ} {E : D.carrier _⦋0⦌}
    (C : DGCat.CofreeExtension σ D E) : D.carrier _⦋0⦌ :=
  coconeApex C.cocone

end SSet
