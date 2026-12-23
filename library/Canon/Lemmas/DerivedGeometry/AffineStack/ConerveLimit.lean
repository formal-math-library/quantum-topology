import Canon.Lemmas.DerivedGeometry.AffineStack.LimitCone
import Canon.Lemmas.DerivedGeometry.FlatDescent.Conerve
import Canon.Lemmas.DerivedGeometry.FlatDescent.ExtensionSections
import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexFlatness

/-!
# A Čech conerve of a faithfully flat map of semifree algebras is a limit cone

The algebras of an augmented Čech conerve of a faithfully flat map, as modules over themselves,
are a coherent diagram with coCartesian edges, so the cone of their elements at the augmentation
is a quasi-isomorphism and the conerve is a limit cone of algebras.

## Main results

* `DerivedGeometry.isLimitCone_conerve`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat InfinityCat.ConeCylinder CoherentNerve
  CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]
  (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k)

/-- An augmented cosimplicial algebra, on the small simplices with an initial object adjoined, as
modules over themselves. -/
abbrev conerveUnitDiagram : ModuleDiagram k (WithInitial SmallSimplex.{u}) :=
  unitDiagram (augmentedNerveIso.hom ≫ X) (WithInitial.map ofSmallSimplices)

/-- The map of algebras of an arrow of the diagram is read on that arrow. -/
theorem isReadOn_algebraHom {p q : WithInitial SmallSimplex.{u}} (g : p ⟶ q)
    {x y : AugmentedSimplexCategory} (g' : x ⟶ y)
    (h : (ComposableArrows.mk₁ g ⋙ WithInitial.map ofSmallSimplices) ⋙ augmentedSimplices =
      ComposableArrows.mk₁ (AsSmall.up.map g')) :
    IsReadOn X g' ((conerveUnitDiagram X).algebraHom g) := by
  have h₁ := (conerveUnitDiagram X).toAlgebra_simplex_mk₁ g
  rw [unitDiagram.simplex_eq] at h₁
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app (unitSection_algebra k)
    (op ⦋1⦌)) _).symm.trans h₁)
  exact congrArg (X.app (op ⦋1⦌)) h.symm

/-- The arrow out of the augmentation is that of the augmented simplex category. -/
theorem isReadOn_augmentationArrow (n : ℕ) :
    IsReadOn X (WithInitial.starInitial.to (WithInitial.of ⦋n⦌))
      ((conerveUnitDiagram X).algebraHom (ModuleDiagram.augmentationArrow ⦋n⦌)) :=
  isReadOn_algebraHom X _ _ (ComposableArrows.ext₁ rfl rfl rfl)

/-- A map of simplices is that of the augmented simplex category. -/
theorem isReadOn_simplexArrow {a b : SimplexCategory} (f : a ⟶ b) :
    IsReadOn X (AugmentedSimplexCategory.inclusion.map f)
      ((conerveUnitDiagram X).algebraHom (ModuleDiagram.simplexArrow WithInitial.incl f)) :=
  isReadOn_algebraHom X _ _ (ComposableArrows.ext₁ rfl rfl
    (Eq.trans (by rfl) ((Category.id_comp _).trans (Category.comp_id _)).symm))

variable [Algebra ℚ k] {R S : (semifreeAlgebras k).Obj} {φ : R.1 ⟶ S.1}

/-- The cone of the elements of a conerve of a faithfully flat map is a quasi-isomorphism. -/
theorem isQuasiIsoAtVertices_conerve (hφ : IsFaithfullyFlatMap φ)
    (hX : IsAugmentedCechConerve (algebraEdge φ) X) :
    IsQuasiIsoAtVertices (conerveUnitDiagram X).complex.apexConeMap := by
  have hflat : IsFlatMap φ := ⟨RingHom.FaithfullyFlat.flat hφ.1, hφ.2⟩
  refine (conerveUnitDiagram X).isQuasiIsoAtVertices_apexConeMap_of_isFlatMap
    ⟨faithfullyFlat_of_isReadOn_augmentation hX hflat hφ.1 (isReadOn_augmentationArrow X 0),
      (isFlatMap_of_isReadOn_augmentation hX hflat (isReadOn_augmentationArrow X 0)).2⟩
    (fun n => isFlatMap_of_isReadOn_δ hX hflat (isReadOn_simplexArrow X _))
    (fun n => isPushout_zeroRing_of_isReadOn hX hflat (isReadOn_augmentationArrow X 0)
      (isReadOn_augmentationArrow X n) (isReadOn_simplexArrow X _) (isReadOn_simplexArrow X _))
    fun x => ?_
  rw [unitDiagram.simplex_eq]
  exact isCoCartesianEdge_unitSection _

/-- **A Čech conerve of a faithfully flat map of semifree algebras is a limit cone.** -/
theorem isLimitCone_conerve (hφ : IsFaithfullyFlatMap φ)
    (hX : IsAugmentedCechConerve (algebraEdge φ) X) :
    IsLimitCone (SSet.stdSimplex.isTerminalObj₀.from (DGAlgebra k))
      (augmentedNerveIso.hom ≫ X) :=
  isLimitCone_of_unitDiagram toSmallSimplices ofSmallSimplices rfl _
    (isQuasiIsoAtVertices_conerve X hφ hX)

end DerivedGeometry
