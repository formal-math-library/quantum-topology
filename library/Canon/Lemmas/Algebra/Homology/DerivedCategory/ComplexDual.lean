import Canon.Lemmas.Algebra.Homology.DerivedCategory.TensorDual
import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Dualities of derived categories that come from complexes

Let `G` be a contravariant functor on the complexes in an abelian category that keeps
quasi-isomorphisms and is adjoint to itself: maps `K ⟶ G L` are maps `L ⟶ G K`. For instance, `G K`
can be the complex of the maps from `K` to a fixed complex. Then `G` defines such a duality on the
derived category.

## Main definitions

* `DerivedCategory.complexDual`: the contravariant functor on the derived category.
* `DerivedCategory.complexDualAdj`: it is adjoint to itself, if `G` is.

## Main results

* `DerivedCategory.isOpExact_complexDual`: exactness.
-/

open CategoryTheory Limits Opposite Pretriangulated

noncomputable section

namespace DerivedCategory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {G : (CochainComplex A ℤ)ᵒᵖ ⥤ CochainComplex A ℤ}
  (hG : (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).op.IsInvertedBy (G ⋙ Q))

/-- The duality of the derived category that comes from a duality of complexes. -/
def complexDual : (DerivedCategory A)ᵒᵖ ⥤ DerivedCategory A :=
  Localization.lift (G ⋙ Q) hG Q.op

/-- The duality of complexes computes the one of the derived category. -/
def complexDualIso : Q.op ⋙ complexDual hG ≅ G ⋙ Q :=
  Localization.fac (G ⋙ Q) hG Q.op

/-- The same isomorphism, for the functors to the opposite categories. -/
def complexDualOpIso : G.rightOp ⋙ Q.op ≅ Q ⋙ (complexDual hG).rightOp :=
  NatIso.ofComponents (fun K ↦ ((complexDualIso hG).app (op K)).op) fun f ↦
    congrArg Quiver.Hom.op ((complexDualIso hG).hom.naturality f.op).symm

/-- The duality of the derived category is adjoint to itself, if that of complexes is. -/
def complexDualAdj (adj : G.rightOp ⊣ G) : (complexDual hG).rightOp ⊣ complexDual hG :=
  let _ : CatCommSq G.rightOp Q Q.op (complexDual hG).rightOp := ⟨complexDualOpIso hG⟩
  let _ : CatCommSq G Q.op Q (complexDual hG) := ⟨(complexDualIso hG).symm⟩
  adj.localization Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) Q.op
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).op _ _

instance [G.Additive] : (complexDual hG).Additive := by
  have : (Q ⋙ (complexDual hG).rightOp).Additive := Functor.additive_of_iso (complexDualOpIso hG)
  have := additive_of_comp (complexDual hG).rightOp
  exact inferInstanceAs (complexDual hG).rightOp.leftOp.Additive

/-- The duality of the derived category is exact, if the duality of complexes takes short exact
sequences that split in every degree to short exact ones. -/
theorem isOpExact_complexDual [G.Additive] (h : ∀ S : ShortComplex (CochainComplex A ℤ),
    (∀ p, (S.map (HomologicalComplex.eval _ _ p)).Splitting) → (S.op.map G).ShortExact) :
    (complexDual hG).IsOpExact :=
  isOpExact_of_iso h _ (complexDualIso hG)

end DerivedCategory
