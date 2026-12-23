import Canon.CategoryTheory.Monoidal.AlgebraObject

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

namespace MonoidalData

variable {C : SSet.{u}} (μ : MonoidalData C)

/-- The relative tensor product `M ⊗_A N`, recorded through the bar construction: a simplicial
object `Bar_n = ((M ⊗ A) ⊗ ⋯ ⊗ A) ⊗ N` (`n` factors `A`) together with a cocone over it; the
apex of `cocone` (`RelativeTensorProduct.obj`) is `M ⊗_A N`. Faces and degeneracies are pinned
to first order: `d₀ = r ⊗ A ⊗ ⋯ ⊗ N`; for `0 < i < n`, `dᵢ` is `(T ⊗ m) ∘ α_{T,A,A}` on the
first `i + 2` factors (`T` the first `i`), whiskered on the right; `dₙ ≃ (T ⊗ l) ∘ α_{T,A,N}`;
`sⱼ` inserts the unit after the first `j + 1` factors `T`, `sⱼ ∘ (ρ_T ⊗ ⋯) ≃ (T ⊗ 1) ⊗ ⋯`.
The higher simplices of `bar` and the higher coherences of `A`, `M`, `N` are not recorded, so
outside nerves of 1-categories the apex is not determined up to equivalence by `M`, `A`, `N`:
it depends on the chosen `bar`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing Lurie [L4, 4.5].
Catalogue: rt-con-relative-tensor-product. -/
structure RelativeTensorProduct {A : μ.AlgebraObject} (M : μ.RightModule A)
    (N : μ.LeftModule A) where
  /-- The bar construction `Bar_•(M, A, N)`. -/
  bar : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ C
  bar_obj (n : ℕ) : bar.app (.op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj (.op ⦋n⦌))) =
    μ.tensor.app _ ((fun c ↦ μ.tensor.app _ (c, A.X))^[n] M.X, N.X)
  face_zero : bar.app (.op ⦋1⦌)
      (ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.δ (n := 0) 0).op)) =
    (μ.tensorRight N.X).app _ M.act.edge
  face_one : IsComposite (μ.associator.component (M.X, A.X, N.X)).edge
    ((μ.tensorLeft M.X).app _ N.act.edge)
    (bar.app (.op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.δ (n := 0) 1).op)))
  face_zero_succ (m : ℕ) : bar.app (.op ⦋1⦌)
      (ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.δ (n := m + 1) 0).op)) =
    ((fun F ↦ μ.tensorRight A.X ≫ F)^[m + 1] (μ.tensorRight N.X)).app _ M.act.edge
  face_mul (m : ℕ) (j : Fin (m + 1)) : ∃ h : C _⦋1⦌,
    IsComposite (μ.associator.component
        ((fun c ↦ μ.tensor.app _ (c, A.X))^[(j : ℕ)] M.X, A.X, A.X)).edge
      ((μ.tensorLeft ((fun c ↦ μ.tensor.app _ (c, A.X))^[(j : ℕ)] M.X)).app _ A.mul.edge) h ∧
    bar.app (.op ⦋1⦌) (ComposableArrows.mk₁
        (AsSmall.up.map (SimplexCategory.δ (n := m + 1) j.succ.castSucc).op)) =
      ((fun F ↦ μ.tensorRight A.X ≫ F)^[m - j] (μ.tensorRight N.X)).app _ h
  face_last_succ (m : ℕ) : IsComposite
    (μ.associator.component ((fun c ↦ μ.tensor.app _ (c, A.X))^[m + 1] M.X, A.X, N.X)).edge
    ((μ.tensorLeft ((fun c ↦ μ.tensor.app _ (c, A.X))^[m + 1] M.X)).app _ N.act.edge)
    (bar.app (.op ⦋1⦌) (ComposableArrows.mk₁
      (AsSmall.up.map (SimplexCategory.δ (n := m + 1) (Fin.last _)).op)))
  degen (m : ℕ) (j : Fin (m + 1)) : IsComposite
    (((fun F ↦ μ.tensorRight A.X ≫ F)^[m - j] (μ.tensorRight N.X)).app _
      (μ.rightUnitor.component ((fun c ↦ μ.tensor.app _ (c, A.X))^[(j : ℕ)] M.X)).edge)
    (bar.app (.op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.σ (n := m) j).op)))
    (((fun F ↦ μ.tensorRight A.X ≫ F)^[m - j] (μ.tensorRight N.X)).app _
      ((μ.tensorLeft ((fun c ↦ μ.tensor.app _ (c, A.X))^[(j : ℕ)] M.X)).app _ A.one.edge))
  /-- The colimit cocone; its apex is `M ⊗_A N`. -/
  cocone : (coconeSpace bar) _⦋0⦌
  isColimit : IsColimitCocone cocone

variable {μ} in
/-- The relative tensor product `M ⊗_A N`, the apex of the colimit cocone of the bar construction.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing Lurie [L4, 4.5].
Catalogue: rt-con-relative-tensor-product. -/
noncomputable def RelativeTensorProduct.obj {A : μ.AlgebraObject} {M : μ.RightModule A}
    {N : μ.LeftModule A} (P : μ.RelativeTensorProduct M N) : C _⦋0⦌ :=
  coconeApex P.cocone

end MonoidalData

end SSet
