import Canon.CobordismProgram.Noncompact.Proofs.Oriented.BaseEvaluation
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CapDiscs
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.OneDimensionalReversed

/-!
# Theories on the reversed orbits of minima are evaluated by the caps

Over a free space of parameters the reversed orbits of minima are the orbits without critical
points with the caps attached along proper faces, so evaluation at the caps is a weak equivalence
onto the pairs of a theory on objects and 1-morphisms and a family of 2-morphisms with the same
faces.

## Main results

* `CobordismProgram.Oriented.isWeakEquivalence_evalFamily_orbitCapDiscs`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Canon Canon.Bordism HigherCat
open HigherBord CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (noCriticalSub minimumSub)
open CobordismLow.Local (Index)
open CartesianMonoidalCategory (lift)
open CobordismGeneral.Values (revIndex)

noncomputable section

namespace CobordismProgram.Oriented

/-- The faces of the boundary of the shape are proper. -/
theorem topHom_mem_properMaps (w : Shape) (x : PUnit) (hx : x ∈ boundaryPlaces.obj w) :
    topHom w ∈ (sideMaps ⊔ emptyMaps : Subfunctor cellMaps).obj (unitalCellIndex.obj w) := by
  obtain ⟨b, ⟨g, a⟩, hw⟩ := w
  refine Or.inl ?_
  rcases hx with (h | h) | (h | h)
  · obtain rfl : b = some 0 := h
    exact Or.inl (Or.inl ⟨fun v hv j ↦ (topHom_mem_faceMaps (some 0) a).1 v hv j, nofun⟩)
  · obtain rfl : b = some 1 := h
    exact Or.inl (Or.inr ⟨fun v hv j ↦ (topHom_mem_faceMaps (some 1) a).1 v hv j, nofun⟩)
  · obtain rfl : a = some 0 := h
    exact Or.inr (Or.inl ⟨nofun, fun v hv j ↦ (topHom_mem_faceMaps b (some 0)).2 v hv j⟩)
  · obtain rfl : a = some 1 := h
    exact Or.inr (Or.inr ⟨nofun, fun v hv j ↦ (topHom_mem_faceMaps b (some 1)).2 v hv j⟩)

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  noCriticalModObj noCriticalIsModHom minimumModObj minimumIsModHom rotNoCriticalModObj
  rotNoCriticalIsModHom rotMinimumModObj rotMinimumIsModHom paramModObj isModHom_param_map
  isModHom_param_whiskerRight isModHom_cellMap_capCells rotFrameModObj isModHom_noCriticalToMinimum
  isModHom_capBoundaryCells isModHom_minimumCapCells

variable {P : SSet.{0}} [ModObj (extComplex SO₂) P] [IsModHom (extComplex SO₂) (𝟙 P)]
  (h : P ⟶ frameParams 2) [IsModHom (extComplex SO₂) h]

/-- The caps on the boundary, without critical points. -/
def capDiscBoundaryAt (w : Shape) :
    (paramSets (orbitSSet (extComplex SO₂) P) boundaryPlaces).obj w ⟶
      (unitalCellIndex ⋙ backIndex ⋙
        PairOrbit.diagram (extComplex SO₂) noCriticalSub.toDiagram P).obj w :=
  (discrete.map (↾fun x ↦ (⟨topHom w, topHom_mem_properMaps w x.1 x.2⟩ :
    (sideMaps ⊔ emptyMaps : Subfunctor cellMaps).toFunctor.obj (unitalCellIndex.obj w))) ▷ _) ≫
      (revCapBoundary h).app (unitalCellIndex.obj w)

/-- Among the minima they are the caps. -/
theorem capDiscBoundaryAt_comp (w : Shape) :
    capDiscBoundaryAt h w ≫ (Functor.whiskerLeft unitalCellIndex
        (Functor.whiskerLeft backIndex (regularOrbits P))).app w =
      (constPoint boundaryPlaces).app w ≫ (orbitCapDiscs h).app w := by
  ext L z
  exact congrArg (fun g ↦ g.app L
    ((⟨topHom w, topHom_mem_properMaps w z.1.1 z.1.2⟩ :
      (sideMaps ⊔ emptyMaps : Subfunctor cellMaps).toFunctor.obj (unitalCellIndex.obj w)), z.2))
    (NatTrans.congr_app (revCapBoundary_regularOrbits h) (unitalCellIndex.obj w))

/-- The caps on the boundary of the shape, without critical points. -/
def capDiscBoundary : paramSets (orbitSSet (extComplex SO₂) P) boundaryPlaces ⟶
    unitalCellIndex ⋙ backIndex ⋙ PairOrbit.diagram (extComplex SO₂) noCriticalSub.toDiagram P where
  app := capDiscBoundaryAt h
  naturality w w' f := by
    let ρ := Functor.whiskerLeft unitalCellIndex (Functor.whiskerLeft backIndex (regularOrbits P))
    have : Mono (ρ.app w') := inferInstanceAs
      (Mono ((Functor.whiskerLeft backIndex (regularOrbits P)).app _))
    refine (cancel_mono (ρ.app w')).1 ?_
    rw [Category.assoc, Category.assoc, capDiscBoundaryAt_comp, ρ.naturality, ← Category.assoc,
      ← Category.assoc (capDiscBoundaryAt h w), capDiscBoundaryAt_comp]
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Category.assoc _ _ _))).trans (Category.assoc _ _ _) |>.trans
        (((constPoint boundaryPlaces ≫ orbitCapDiscs h).naturality f))

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Theories on the reversed orbits of minima are evaluated by the caps.** -/
theorem isWeakEquivalence_evalFamily_orbitCapDiscs
    [SSet.KanComplex (orbitSSet (extComplex SO₂) P)]
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c), Function.Injective
      fun g : (extComplex SO₂).obj c ↦ smulApp (extComplex SO₂) P g p)
    (hC : IsSymmetricMonoidalComplete C)
    (hG₀ : ∀ k, HigherCat.IsWeakEquivalence (SemiCartesianMonoidalCategory.toUnit
      ((Functor.uncurry.obj C).obj (((0 : ℕ), k) : Index 2)))) :
    HigherCat.IsWeakEquivalence (evalFamily (orbitCapDiscs h) (Functor.uncurry.obj C)) := by
  let x := Functor.whiskerLeft backIndex (regularOrbits P)
  have : ∀ e, Mono (x.app e) := fun e ↦ mono_whiskerLeft_regularOrbits_app e
  exact isWeakEquivalence_evalFamily_of_attached x (orbitCapDiscs h) (capDiscBoundary h)
    (revCapOrbits h) (revCapBoundary h) (Local.isTarget_of_isSymmetricMonoidalComplete hC).kan
    hG₀ (NatTrans.ext (funext (capDiscBoundaryAt_comp h)))
    (cellFamily_eq (hasUnitalSides_revCapOrbits h)) (revCapBoundary_regularOrbits h)
    (isWeakEquivalence_lift_reversedPairs h hfree hC _)
    (isWeakEquivalence_reindex_lowIndex_reversed hC hfree)
    (isWeakEquivalence_precomp_lowIndex_reversed_regularOrbits hC)

end CobordismProgram.Oriented

end
