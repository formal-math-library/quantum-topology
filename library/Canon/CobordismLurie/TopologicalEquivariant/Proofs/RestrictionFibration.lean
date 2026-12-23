import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover

/-!
# Restriction to standard simplices is a trivial fibration

For every space, restriction from the singular simplices on extended simplices to those on
standard simplices lifts against all monomorphisms.

## Main results

* `CobordismLurie.TopEq.rlp_monomorphisms_toSing`
-/

open CategoryTheory Simplicial HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismLurie.TopEq

/-- Restriction to standard simplices of a small space is a trivial fibration. -/
theorem rlp_monomorphisms_toSing (X : Type) [TopologicalSpace X] :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (extSing.toSing X) := by
  have h : (MorphismProperty.monomorphisms SSet.{0}).rlp
      (CobordismLow.restrictSub (Set.univ : Set X)) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact CobordismLow.hasLiftingProperty_restrictSub _ n
  let e₁ : (CobordismLow.extSub (Set.univ : Set X)).toSSet ≅ CobordismLow.extComplex X :=
    ⟨(CobordismLow.extSub Set.univ).ι,
      SSet.Subcomplex.lift (𝟙 _) (fun c x _ s => Set.mem_univ _), rfl, rfl⟩
  let e₂ : (CobordismLow.topSub (Set.univ : Set X)).toSSet ≅ TopCat.toSSet.obj (TopCat.of X) :=
    ⟨(CobordismLow.topSub Set.univ).ι,
      SSet.Subcomplex.lift (𝟙 _) (fun c x _ s => Set.mem_univ _), rfl, rfl⟩
  exact (MorphismProperty.arrow_mk_iso_iff _
    (Arrow.isoMk' (CobordismLow.restrictSub Set.univ) (extSing.toSing X) e₁ e₂ rfl)).1 h

end CobordismLurie.TopEq
