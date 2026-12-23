import Canon.Lemmas.Bordism.Torus.InvertibleArrow
import Canon.Lemmas.Bordism.Torus.StructuredVertex

/-!
# A theory with invertible 2-morphisms is invertible

Every vertex of the levels `(0, 0)` and `(1, 0)` of the bordisms with structure lies in the path
component of the cell of a structured manifold, so for a once-extended field theory it is enough
that the values at all 2-morphisms are invertible.

## Main results

* `HigherBord.invObj_of_invVert`, `HigherBord.invHor_of_invVert`: objects and 1-morphisms.
* `HigherBord.isInvertibleTheory_of_invVert`: the theory.
-/

open Bundle CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- The values at all objects are invertible when those at all 2-morphisms are. -/
theorem invObj_of_invVert (hC : IsSymmetricMonoidalComplete C)
    (hvert : ∀ q : Cell (PBordStrGamma F E n (1 + 1)) 1 1 1, InvVert C Z q)
    (p : Cell (PBordStrGamma F E n (1 + 1)) 1 0 0) : InvObj C Z p.toObj := by
  obtain ⟨r, N, I, h, e⟩ := exists_cls_eq_cell p
  exact (invObj_toObj_congr hC (valueClass_congr C Z e)).2
    (N.invObj_cell_of_invVert hC hvert (boxCoord r).contDiff h)

/-- The values at all 1-morphisms are invertible when those at all 2-morphisms are. -/
theorem invHor_of_invVert (hC : IsSymmetricMonoidalComplete C)
    (hvert : ∀ q : Cell (PBordStrGamma F E n (1 + 1)) 1 1 1, InvVert C Z q)
    (p : Cell (PBordStrGamma F E n (1 + 1)) 1 1 0) : InvHor C Z p := by
  obtain ⟨r, N, I, h, e⟩ := exists_cls_eq_cell p
  exact (invHor_congr hC e).2 (N.invHor_cell_of_invVert hC hvert (boxCoord r).contDiff h)

/-- **A once-extended field theory with invertible values at all 2-morphisms is invertible.** -/
theorem isInvertibleTheory_of_invVert (hC : IsSymmetricMonoidalComplete C)
    (hvert : ∀ q : Cell (PBordStrGamma F E n (1 + 1)) 1 1 1, InvVert C Z q) :
    symmMonoidalFun.IsInvertibleTheory Z :=
  isInvertibleTheory_of_forall (invObj_of_invVert hC hvert) (invHor_of_invVert hC hvert) hvert

end HigherBord
