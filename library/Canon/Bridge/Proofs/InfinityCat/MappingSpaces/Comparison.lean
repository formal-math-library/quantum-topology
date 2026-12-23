import Canon.Bridge.Proofs.InfinityCat.MappingSpaces.SlimFatFibre
import Canon.Bridge.Proofs.InfinityCat.MappingSpaces.UnderVertex
import Canon.Export.Higher.SliceForget
import Canon.Lemmas.InfinityCat.MappingSpaces.FatSliceFibre
import Canon.Lemmas.InfinityCat.MappingSpaces.OppositeHomSpace

/-!
# The three models of the mapping space of a quasicategory

The fibres of the slices over and under a vertex are Kan complexes, and a map from such a fibre
to the mapping space which is the comparison with the fat slice is a homotopy equivalence.

## Main results

* `InfinityCat.kanComplex_overFibre`, `InfinityCat.kanComplex_underFibre`
* `InfinityCat.isHomotopyEquivalence_overFibre`, `InfinityCat.isHomotopyEquivalence_underFibre`

See more: Lurie, *Higher topos theory*, Corollary 4.2.1.8.
-/

universe u

open CategoryTheory SSet modelCategoryQuillen Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- The projection of the slice over a vertex forgets the last vertex. -/
theorem sliceOverVertexForget_eq (y : C _⦋0⦌) :
    Export.sliceOverVertexForget y =
      (Export.SliceOverVertexBridge.iso y).hom ≫ overVertex.forget y := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun η ↦ ?_
  refine Eq.trans ?_ (Export.SliceOverVertexBridge.app_star_eq y η
    (Types.terminalIso.inv PUnit.unit))
  exact Functor.map_id_apply (Export.SliceOverVertexBridge.aug C) (op (WithInitial.of m.unop)) _

variable {x y : C _⦋0⦌} {R : SSet.{u}} {p : R ⟶ Δ[0]}

/-- The fibre of the slice over a vertex, read in the model by simplices of one dimension more. -/
theorem isPullback_overVertex {i : R ⟶ sliceOverVertex y}
    (h : IsPullback i p (Export.sliceOverVertexForget y) (const x)) :
    IsPullback (i ≫ (Export.SliceOverVertexBridge.iso y).hom) p (overVertex.forget y)
      (const x) :=
  h.of_iso (Iso.refl _) (Export.SliceOverVertexBridge.iso y) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp [sliceOverVertexForget_eq]) (by simp)

variable [Quasicategory C]

/-- The fibres of the slice over a vertex of a quasicategory are Kan complexes. -/
theorem kanComplex_overFibre {i : R ⟶ sliceOverVertex y}
    (h : IsPullback i p (Export.sliceOverVertexForget y) (const x)) : KanComplex R :=
  kanComplex_of_isPullback (isRightFibration_overVertex_forget y) (isPullback_overVertex h)

/-- A map from a fibre of the slice over a vertex to the mapping space that is the comparison
with the fat slice is a homotopy equivalence. -/
theorem isHomotopyEquivalence_overFibre {i : R ⟶ sliceOverVertex y}
    (h : IsPullback i p (Export.sliceOverVertexForget y) (const x)) (φ : R ⟶ homSpace C x y)
    (hφ : φ ≫ altSliceOver.ofHomSpace x y =
      i ≫ (Export.SliceOverVertexBridge.iso y).hom ≫ altSliceOver.ofSlim y) :
    IsHomotopyEquivalence φ :=
  have := kanComplex_homSpace_of_quasicategory x y
  altSliceOver.isHomotopyEquivalence_fibre_ofSlim (isPullback_overVertex h)
    altSliceOver.isPullback_ofHomSpace φ (hφ.trans (Category.assoc _ _ _).symm)

variable {q : sliceUnderVertex x ⟶ C}

omit [Quasicategory C] in
/-- The fibre of the slice under a vertex, read as one of the slice over it in the opposite. -/
theorem isPullback_op_underVertex {i : R ⟶ sliceUnderVertex x}
    (hq : ∀ (n : SimplexCategory) (η : (sliceUnderVertex x).obj (op n)) t,
      q.app (op n) η = η.1.app (op WithInitial.star) t)
    (h : IsPullback i p q (const y)) :
    IsPullback (opFunctor.map i ≫ (SliceUnderVertexBridge.iso x).hom)
      (opFunctor.map p ≫ (stdSimplex.opIso ⦋0⦌).hom) (overVertex.forget _)
      (const (opObjEquiv.symm y : C.op _⦋0⦌)) := by
  have : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  refine (h.map opFunctor).of_iso (Iso.refl _) (SliceUnderVertexBridge.iso x)
    (stdSimplex.opIso ⦋0⦌) (Iso.refl _) (by simp) (by simp) ?_ ?_
  · rw [SliceUnderVertexBridge.iso_hom_forget x q hq, Iso.refl_hom, Category.comp_id]
  · rw [opFunctor_map_const, comp_const, Iso.refl_hom, Category.comp_id]

/-- The fibres of the slice under a vertex of a quasicategory are Kan complexes. -/
theorem kanComplex_underFibre {i : R ⟶ sliceUnderVertex x}
    (hq : ∀ (n : SimplexCategory) (η : (sliceUnderVertex x).obj (op n)) t,
      q.app (op n) η = η.1.app (op WithInitial.star) t)
    (h : IsPullback i p q (const y)) : KanComplex R := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : KanComplex R.op := kanComplex_of_isPullback
    (isRightFibration_overVertex_forget _) (isPullback_op_underVertex hq h)
  have : KanComplex R.op.op := kanComplex_op
  have : HomotopicalAlgebra.Fibration (opFunctorCompOpFunctorIso.app R).inv := by
    rw [HomotopicalAlgebra.fibration_iff]
    exact MorphismProperty.rlp_of_isIso (T := _) _
  have : KanComplex ((opFunctor ⋙ opFunctor).obj R) := ‹KanComplex R.op.op›
  exact HomotopicalAlgebra.isFibrant_of_fibration (opFunctorCompOpFunctorIso.app R).inv

/-- A map from a fibre of the slice under a vertex to the mapping space whose opposite is the
comparison with the fat slice over it in the opposite is a homotopy equivalence. -/
theorem isHomotopyEquivalence_underFibre {i : R ⟶ sliceUnderVertex x}
    (hq : ∀ (n : SimplexCategory) (η : (sliceUnderVertex x).obj (op n)) t,
      q.app (op n) η = η.1.app (op WithInitial.star) t)
    (h : IsPullback i p q (const y)) (φ : R ⟶ homSpace C x y)
    (hφ : (opFunctor.map φ ≫ (homSpaceOpIso C x y).hom) ≫ altSliceOver.ofHomSpace _ _ =
      opFunctor.map i ≫ (SliceUnderVertexBridge.iso x).hom ≫ altSliceOver.ofSlim _) :
    IsHomotopyEquivalence φ := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have := kanComplex_homSpace_of_quasicategory (opObjEquiv.symm y : C.op _⦋0⦌) (opObjEquiv.symm x)
  have hφ' := altSliceOver.isHomotopyEquivalence_fibre_ofSlim (isPullback_op_underVertex hq h)
    altSliceOver.isPullback_ofHomSpace _ (hφ.trans (Category.assoc _ _ _).symm)
  have h₁ : IsHomotopyEquivalence (opFunctor.map φ) :=
    hφ'.of_arrow_iso (Iso.refl _) (homSpaceOpIso C x y).symm (by simp)
  have := kanComplex_underFibre hq h
  have := kanComplex_homSpace_of_quasicategory x y
  have : KanComplex R.op := kanComplex_op
  have : KanComplex (homSpace C x y).op := kanComplex_op
  exact (isHomotopyEquivalence_op h₁).of_arrow_iso (opFunctorCompOpFunctorIso.app R)
    (opFunctorCompOpFunctorIso.app _) (opFunctorCompOpFunctorIso.hom.naturality φ)

end InfinityCat
