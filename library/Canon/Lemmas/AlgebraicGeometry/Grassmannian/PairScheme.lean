/-
The product of two Grassmannians as a scheme, and its complex points.
-/
import Canon.ClassicalLanglands.GrassmannianScheme
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Quotient
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Representable
import Mathlib.Analysis.Complex.Basic

/-!
# The product of two Grassmannians as a scheme

The subspaces of codimension `a` of `ℂ^n` are the complex points of the Grassmannian scheme of the
quotients of `ℂ^n` of rank `a`.  So the pairs of subspaces are the complex points of the product of
two such schemes over `Spec ℂ`.

## Main definitions

* `Module.Grassmannian.schemePoint W`: the complex point of a subspace `W`.
* `Module.Grassmannian.pairScheme n a b`: the product of two Grassmannian schemes, over `Spec ℂ`.
* `Module.Grassmannian.pairPoint W`: the complex point of a pair `W` of subspaces.
-/

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace Module.Grassmannian

variable {n a b : ℕ}

/-- The **complex point of the Grassmannian scheme** given by the subspace `W` of codimension `a`:
the morphism which classifies the quotient of `ℂ^n` by `W`. -/
def schemePoint (W : Grassmannian ℂ (Fin n → ℂ) a) :
    Spec (.of ℂ) ⟶ (grassmannianScheme ℂ (Fin n) a).left :=
  ((_root_.Grassmannian.pointsEquiv ℂ (Fin n) a ℂ).symm
    (_root_.Grassmannian.grassmannianEquiv a W)).1

/-- The point of a subspace is a point over `ℂ`. -/
theorem schemePoint_comp_hom (W : Grassmannian ℂ (Fin n → ℂ) a) :
    schemePoint W ≫ (grassmannianScheme ℂ (Fin n) a).hom = 𝟙 _ :=
  ((_root_.Grassmannian.pointsEquiv ℂ (Fin n) a ℂ).symm
    (_root_.Grassmannian.grassmannianEquiv a W)).2.trans (Spec.map_id _)

variable (n a b) in
/-- The **product of two Grassmannians** of `ℂ^n` as a scheme over `ℂ`: of those of the quotients of
rank `a` and of rank `b`. -/
def pairScheme : Over (Spec (.of ℂ)) :=
  Over.mk (pullback.fst (grassmannianScheme ℂ (Fin n) a).hom (grassmannianScheme ℂ (Fin n) b).hom ≫
    (grassmannianScheme ℂ (Fin n) a).hom)

/-- The complex point of the product given by a pair of subspaces. -/
def pairPoint (W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b) :
    Spec (.of ℂ) ⟶ (pairScheme n a b).left :=
  pullback.lift (schemePoint W.1) (schemePoint W.2)
    ((schemePoint_comp_hom W.1).trans (schemePoint_comp_hom W.2).symm)

end Module.Grassmannian
