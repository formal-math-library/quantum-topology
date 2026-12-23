import Canon.AlgebraicTopology.SimplicialSet.CategoryOfSimplices

universe u

namespace DuggerOrientation

open CategoryTheory Opposite Simplicial

/-- Riehl's and Lurie's morphisms: a map
`(⦋n⦌, x) ⟶ (⦋m⦌, y)` of the category of simplices exists exactly when there is a map
`σ : ⦋n⦌ ⟶ ⦋m⦌` with `σ^* y = x`. -/
theorem nonempty_categoryOfSimplices_hom_iff (X : SSet.{u}) (n m : SimplexCategory)
    (x : X.obj (op n)) (y : X.obj (op m)) :
    Nonempty ((op (X.elementsMk (op n) x) : X.CategoryOfSimplices) ⟶ op (X.elementsMk (op m) y)) ↔
      ∃ σ : n ⟶ m, X.map σ.op y = x :=
  ⟨fun ⟨f⟩ ↦ ⟨f.unop.1.unop, f.unop.2⟩,
    fun ⟨σ, h⟩ ↦ ⟨(CategoryOfElements.homMk _ _ σ.op h).op⟩⟩

/-- Dugger's morphisms: a map `([n], α) ⟶ ([k], β)` of
`X.Elements` exists exactly when there is a map `σ : ⦋k⦌ ⟶ ⦋n⦌` with `β = σ^* α`, the restriction
of `α` along `σ`. -/
theorem nonempty_elements_hom_iff (X : SSet.{u}) (n k : SimplexCategory)
    (α : X.obj (op n)) (β : X.obj (op k)) :
    Nonempty (X.elementsMk (op n) α ⟶ X.elementsMk (op k) β) ↔ ∃ σ : k ⟶ n, X.map σ.op α = β :=
  ⟨fun ⟨f⟩ ↦ ⟨f.1.unop, f.2⟩, fun ⟨σ, h⟩ ↦ ⟨CategoryOfElements.homMk _ _ σ.op h⟩⟩

/-- `CategoryOfSimplices.forget` lands in `Δ`; Dugger's projection `π X` from `ΔK`
lands in `Δᵒᵖ`,
and on objects the one is the other read through `unop`. -/
theorem forget_obj_eq (X : SSet.{u}) (e : X.Elements) :
    (SSet.CategoryOfSimplices.forget X).obj (op e) = ((CategoryOfElements.π X).obj e).unop :=
  rfl

end DuggerOrientation
