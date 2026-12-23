import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.FullSubcomplex

/-!
# Category objects of an ∞-category

A category object of an ∞-category `C` is a simplicial object `X` of `C` with
`X_n ≃ X_1 ×_{X_0} ⋯ ×_{X_0} X_1`.

## Main definitions

* `ComplementaryLemmas.CategoryObject.IsSegalSquare`: the Segal condition.
* `ComplementaryLemmas.CategoryObject.catObjects`: the ∞-category of category objects.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace ComplementaryLemmas.CategoryObject

variable {C : SSet.{u}} (X : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ C)

/-- The value `X_n` of a simplicial object. -/
def obj (n : ℕ) : C _⦋0⦌ := X.app _ (nerveEquiv.symm (AsSmall.up.obj (op ⦋n⦌)))

/-- The structure map `X_n ⟶ X_m` of a simplicial object for `f : ⦋m⦌ ⟶ ⦋n⦌`. -/
def edge {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : Edge (obj X n) (obj X m) :=
  (nerve.edgeMk (AsSmall.up.map f.op)).map X

/-- The triangle of structure maps for a composite `g ≫ f = h`. -/
noncomputable def triangle {k m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (g : ⦋k⦌ ⟶ ⦋m⦌) (h : ⦋k⦌ ⟶ ⦋n⦌)
    (w : g ≫ f = h) : Edge.CompStruct (edge X f) (edge X g) (edge X h) :=
  (Classical.choice ((nerve.nonempty_compStruct_iff (AsSmall.up.map f.op)
    (AsSmall.up.map g.op) (AsSmall.up.map h.op)).2 (by
      rw [← Functor.map_comp, ← op_comp, w]))).map X

/-- The square that compares `X_{n+2}` with `X_{n+1} ×_{X_0} X_1`, for the restrictions to the
vertices `0, …, n + 1` and `n + 1, n + 2`, is a pullback square of `C`. -/
def IsSegalSquare (n : ℕ) : Prop :=
  IsPullbackSquare
    (triangle X (SimplexCategory.mkOfSucc (Fin.last (n + 1))) (SimplexCategory.δ 1)
      (⦋0⦌.const ⦋n + 2⦌ (Fin.last (n + 1)).castSucc) (by ext i; fin_cases i; rfl))
    (triangle X (SimplexCategory.δ (Fin.last (n + 2))) (⦋0⦌.const ⦋n + 1⦌ (Fin.last (n + 1)))
      (⦋0⦌.const ⦋n + 2⦌ (Fin.last (n + 1)).castSucc)
      (by ext i; fin_cases i; simp [SimplexCategory.δ]))

/-- The simplicial object is constant: all its structure maps are invertible. -/
def IsConstant : Prop :=
  ∀ ⦃m n : ℕ⦄ (f : ⦋m⦌ ⟶ ⦋n⦌), InfinityCat.IsInvertibleEdge (edge X f)

/-- The ∞-category of category objects of `C` whose object of objects `X_0` satisfies `W`, a full
subcategory of the simplicial objects of `C`. -/
noncomputable def catObjects (C : SSet.{u}) (W : C _⦋0⦌ → Prop) :
    ((ihom (nerve (AsSmall.{u} SimplexCategoryᵒᵖ))).obj C).Subcomplex :=
  InfinityCat.fullSubcomplex _
    {v | (∀ n, IsSegalSquare (homOfVertex v) n) ∧ W (obj (homOfVertex v) 0)}

end ComplementaryLemmas.CategoryObject
