import Canon.AlgebraicTopology.Theta.Morphism

universe u

namespace CategoryTheory.Theta

/-- In the module `Canon.AlgebraicTopology.Theta.Morphism`: for `k + 1 ≤ n`, the space
`C(∂c_{k+1})` is the homotopy pullback of `(s, t) : C(c_k) → C(∂c_k)` with itself, so a point of
it, the base of `mappingSpace C (k + 1)`, is a pair of k-morphisms with a path joining their
`(s, t)`. Holds for any presheaf `C`, by definition.
Catalogue: qt-def-mapping-space. -/
theorem cellBoundarySpace_succ_obj {n : ℕ} (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ)
    (h : k + 1 ≤ n) :
    (cellBoundarySpace n (k + 1) h).obj.obj C =
      TopCat.of (ContinuousMap.HomotopyPullback (sourceTarget C k (Nat.le_of_succ_le h)).hom
        (sourceTarget C k (Nat.le_of_succ_le h)).hom) :=
  rfl

end CategoryTheory.Theta
