import Canon.AlgebraicGeometry.Spectral.AbelianVariety.Biextension

/-!
# Pullbacks of sheaves along composites

The pullback `QCoh(Y) ⟶ QCoh(X)` along a composite is the composite of the pullbacks.
-/

universe u w

open CategoryTheory MonoidalCategory MonObj SSet Simplicial AlgebraicGeometry.Spectral

noncomputable section

namespace ComplementaryLemmas.Spectral

section Functor

variable {A L : SSet.{w}} (F : A.op ⟶ L)

/-- A triangle of a simplicial set is a triangle of the opposite simplicial set. -/
def oppositeTriangle {X Y Z : A _⦋0⦌} {f : Edge X Y} {g : Edge Y Z} {h : Edge X Z}
    (s : f.CompStruct g h) :
    (InfinityCat.opEdge g).CompStruct (InfinityCat.opEdge f) (InfinityCat.opEdge h) :=
  .mk (opObjEquiv.symm s.simplex)
    (by rw [op_δ, Equiv.apply_symm_apply]; exact congrArg _ s.d₀)
    (by rw [op_δ, Equiv.apply_symm_apply]; exact congrArg _ s.d₂)
    (by rw [op_δ, Equiv.apply_symm_apply]; exact congrArg _ s.d₁)

/-- A contravariant functor takes composites to composites. -/
theorem contraMap_comp {X Y Z : A _⦋0⦌} {f : Edge X Y} {g : Edge Y Z} {h : Edge X Z}
    (s : f.CompStruct g h) : contraMap F g ≫ contraMap F f = contraMap F h :=
  Truncated.HomotopyCategory.homMk_comp_homMk ((oppositeTriangle s).map F).toTruncated

/-- A contravariant functor takes identities to identities. -/
theorem contraMap_id (X : A _⦋0⦌) : contraMap F (Edge.id X) = 𝟙 _ := by
  have h : InfinityCat.opEdge (Edge.id X) = Edge.id (opObjEquiv.symm X : A.op _⦋0⦌) :=
    Edge.ext (op_σ A 0 _).symm
  unfold contraMap
  rw [h, Edge.map_id]
  exact Truncated.HomotopyCategory.homMk_id _

end Functor

end ComplementaryLemmas.Spectral
