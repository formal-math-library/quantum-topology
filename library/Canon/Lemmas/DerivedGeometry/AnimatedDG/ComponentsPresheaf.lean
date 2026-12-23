import Canon.Lemmas.DerivedGeometry.AnimatedDG.AlgebraPresheaves
import Canon.Lemmas.InfinityCat.ComponentsProduct
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.InfinityCat.SpacesComponents

/-!
# Components of product-preserving functors to spaces on polynomial algebras

The presheaf of sets of connected components of a product-preserving functor to spaces preserves
finite products, and conversely a product-preserving presheaf of sets gives a product-preserving
functor to discrete spaces.

## Main results

* `DerivedGeometry.componentsPresheaf_map`
* `DerivedGeometry.isProductPreserving_componentsPresheaf`
* `DerivedGeometry.isProductPreservingAlgebra_discrete`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {C : Type} [Category.{u} C]

/-- The presheaf of connected components of a functor to spaces. -/
def componentsPresheaf (P : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}) : Cᵒᵖ ⥤ Type u :=
  FunctorNerve.functorOfMap (P ≫ componentsMap)

/-- Conjugating by equalities does not change the value of a functor on a map. -/
theorem heq_map_eqToHom {E E' : Type*} [Category E] [Category E'] (F : E ⥤ E') {X X' Y Y' : E}
    (p : X' = X) (q : Y = Y') (m : X ⟶ Y) :
    F.map (eqToHom p ≫ m ≫ eqToHom q) ≍ F.map m := by
  subst p q
  simp

/-- The presheaf of components takes a map to the map of components of the map of spaces. -/
theorem componentsPresheaf_map (P : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}) {a b : C}
    (f : a ⟶ b) : (componentsPresheaf P).map f.op = π₀Functor.map (spaceMap P f) := by
  refine eq_of_heq (HEq.trans ?_ (heq_map_eqToHom π₀Functor (spaceAt_source P f)
    (spaceAt_target P f) _).symm)
  let e := ((nerve.edgeMk ((AsSmall.up (C := Cᵒᵖ)).map f.op)).map (P ≫ componentsMap))
  change nerve.homEquiv e ≍ _
  refine HEq.trans (congr_arg_heq (fun z : ComposableArrows (Type u) 1 => z.map' 0 1)
    (FunctorNerve.edge_eq_mk₁ e).symm) (heq_of_eq ?_)
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) Kan.{u} :=
    P.app (op ⦋1⦌) (opEdge f)
  change componentsFunctor.map ((CoherentNerve.underlying S).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))) = _
  refine congrArg (fun g => π₀Functor.map (InducedCategory.Hom.hom g)) ?_
  refine (CoherentNerve.underlying_map S _).trans (congrArg (fun p => (homEquiv' _ _).symm p) ?_)
  refine congrArg ((S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)) ?_
  exact ComposableArrows.ext₀ (CoherentNerve.path_eq_edgePath SSet.edgePath).symm

variable (k : Type u) [CommRing k]

/-- Components of a product-preserving functor to spaces preserve finite products. -/
theorem isProductPreserving_componentsPresheaf
    (P : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u})
    (hP : IsProductPreservingAlgebra k P) :
    AlgebraPresheaf.IsProductPreserving k (componentsPresheaf P) := by
  refine ⟨nonempty_unique_π₀ hP.1, fun R S => ?_⟩
  have h := bijective_mapπ₀_pair (hP.2 R S)
  rw [componentsPresheaf_map P (R.inl S), componentsPresheaf_map P (R.inr S)]
  exact h

/-- The functor to discrete spaces of a presheaf of sets. -/
theorem mapOfFunctor_comp_discreteMap (G : Cᵒᵖ ⥤ Type u) :
    FunctorNerve.mapOfFunctor G ≫ discreteMap = spacesOfFunctor (G ⋙ discreteKanComplex) := by
  ext d x
  rfl

/-- A product-preserving presheaf of sets gives a product-preserving functor to discrete
spaces. -/
theorem isProductPreservingAlgebra_discrete {G : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u}
    (hG : AlgebraPresheaf.IsProductPreserving k G) :
    IsProductPreservingAlgebra k (FunctorNerve.mapOfFunctor G ≫ discreteMap) := by
  rw [mapOfFunctor_comp_discreteMap]
  refine ⟨?_, fun R S => ?_⟩
  · obtain ⟨hu⟩ := hG.1
    have : IsIso (toUnit (spaceAt (spacesOfFunctor (G ⋙ discreteKanComplex))
        (⟨0⟩ : PolynomialAlgebraCat k))) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      exact ⟨fun x y _ => (hu.uniq x).trans (hu.uniq y).symm,
        fun x => ⟨hu.default, Subsingleton.elim (α := PUnit) _ _⟩⟩
    exact isHomotopyEquivalence_of_isIso _
  · rw [TakesToProduct, spaceMap_spacesOfFunctor, spaceMap_spacesOfFunctor]
    have : IsIso (lift ((G ⋙ discreteKanComplex).map (R.inl S).op).hom
        ((G ⋙ discreteKanComplex).map (R.inr S).op).hom) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      exact hG.2 R S
    exact @isHomotopyEquivalence_of_isIso _ _ _ this

end DerivedGeometry

end
