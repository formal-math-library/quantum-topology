import Canon.Bridge.Proofs.IntegralTransform.Surface.ChainAdmissible
import Canon.Bridge.Proofs.IntegralTransform.Surface.OperadInstance
import Canon.Bridge.Proofs.IntegralTransform.Surface.TupleBaseChange
import Canon.Lemmas.InfinityCat.SpanDiagram.ForwardAdmissible
import Canon.Lemmas.InfinityCat.SpanDiagram.PushAdmissible

/-!
# Correspondences of tuples of perfect stacks over a perfect stack

The functor of sheaves on tuples of perfect stacks over a perfect stack `S` satisfies what the
constructions on correspondences ask: all forward diagrams, units, pushes and diagrams of mapping
stacks are admissible, and equivalences of stacks over `S` act by equivalences.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main results

* `FieldTheoryResults.SurfaceTFT.isAdmissible_pushDiagram`, `FieldTheoryResults.SurfaceTFT.isAdmissible_chains`
* `FieldTheoryResults.SurfaceTFT.isEquivalence_sheaves_map`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple Bundle
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] (S : Prestack k)

/-- Sheaves on tuples of perfect stacks over `S`. -/
abbrev sheaves : PointedTuple (PerfectOver S) ⥤ SSet.{u + 1} :=
  tupleSheavesOf (PerfectOver.forget S)

variable {S} (hS : IsPerfectQC S)

/-- The base, as a perfect stack over itself. -/
def basePoint : PerfectOver S :=
  ⟨Over.mk (𝟙 S), hS⟩

/-- The base is terminal among the perfect stacks over it. -/
def isTerminalBasePoint : IsTerminal (basePoint hS) :=
  IsTerminal.ofUniqueHom
    (fun Y => ObjectProperty.homMk (Over.homMk Y.obj.hom (Category.comp_id _)))
    fun _ m => ObjectProperty.hom_ext _
      (Over.OverMorphism.ext ((Category.comp_id _).symm.trans (Over.w m.hom)))

/-- The values are quasicategories. -/
theorem quasicategory_sheaves (X : PointedTuple (PerfectOver S)) :
    Quasicategory ((sheaves S).obj X) :=
  quasicategory_tupleSheaves (isCoCartesianFamily_simplicialModuleFamilyProj k)
    ((PointedTuple.mapFunctor (PerfectOver.forget S)).obj X)

/-- Sheaves on tuples are entrywise. -/
theorem isEntrywise_sheaves : IsEntrywise (sheaves S) :=
  (nonempty_tupleComparison_tupleSheaves
    (isCoCartesianFamily_simplicialModuleFamilyProj k)).some.isEntrywise_mapFunctor
      (PerfectOver.forget S)

/-- Maps of one entry have right adjoints. -/
theorem entryHasRightAdjoint_sheaves {A' A : PerfectOver S} (g : A' ⟶ A) :
    (isEntrywise_sheaves (S := S)).EntryHasRightAdjoint g :=
  (nonempty_tupleComparison_tupleSheaves
    (isCoCartesianFamily_simplicialModuleFamilyProj k)).some.entryHasRightAdjoint_mapFunctor
      (PerfectOver.forget S) PerfectOver.isPerfectQC g

/-- The projection formula holds. -/
theorem keepsFoldLeft_sheaves {A' A : PerfectOver S} (g : A' ⟶ A) :
    KeepsFoldLeft (sheaves S) g :=
  (nonempty_tupleComparison_tupleSheaves
    (isCoCartesianFamily_simplicialModuleFamilyProj k)).some.keepsFoldLeft_mapFunctor
      (PerfectOver.forget S) PerfectOver.isPerfectQC g

/-- Diagrams of forward legs are admissible. -/
theorem isAdmissible_forward (n : ℕ) (G : Fin (n + 1) ⥤ PointedTuple (PerfectOver S)) :
    SpanShape.IsAdmissible (sheaves S) (SpanShape.lastFunctor.{u + 1} n ⋙ G) :=
  have := quasicategory_sheaves (S := S)
  SpanShape.isAdmissible_lastFunctor_comp G

/-- Diagrams of units are admissible. -/
theorem isAdmissible_units (n : ℕ) (a : ComposableArrows FinPtd.{u + 2} n) :
    SpanShape.IsAdmissible (sheaves S)
      (SpanShape.lastFunctor.{u + 1} n ⋙ a ⋙ PointedTuple.units (isTerminalBasePoint hS)) :=
  spanDiagramsOver.isAdmissible_units (isTerminalBasePoint hS) isEntrywise_sheaves n a

/-- Pushes along semi-inert maps are admissible. -/
theorem isAdmissible_pushDiagram (n : SimplexCategoryᵒᵖ)
    (z : (spanDiagramsOver.Pairs (sheaves S)).obj n) :
    SpanShape.IsAdmissible (sheaves S)
      (spanDiagramsOver.pushDiagram (isTerminalBasePoint hS) z) :=
  spanDiagramsOver.isAdmissible_pushDiagram (isTerminalBasePoint hS) isEntrywise_sheaves
    entryHasRightAdjoint_sheaves keepsFoldLeft_sheaves n z

variable {X : Prestack k} (f : X ⟶ S) (hX : IsPerfectQC X)
  {T : Type} [TopologicalSpace T] (E : T → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- **The diagrams of mapping stacks of chains of bordisms are admissible.** -/
theorem isAdmissible_chains (n : SimplexCategoryᵒᵖ)
    (c : (nerve (diagonalBordisms.{u} E).Elements).obj n) :
    SpanShape.IsAdmissible (sheaves S) (elementsDiagram f hX hS E c) :=
  isAdmissible_elementsDiagram f hX hS isEntrywise_sheaves entryHasRightAdjoint_sheaves
    (fun _ _ _ _ _ _ hw h => (nonempty_tupleComparison_tupleSheaves
      (isCoCartesianFamily_simplicialModuleFamilyProj k)).some.keepsHomUniversal_mapFunctor
        (PerfectOver.forget S) PerfectOver.isPerfectQC hw h) E n c

/-- **Pullback along an equivalence of prestacks is an equivalence of sheaves.** -/
theorem isEquivalence_qcPullback_of_isEquivalenceOver {U V : Prestack k} (e : U ⟶ V)
    (he : IsEquivalenceOver U.obj.hom V.obj.hom e.hom.left) :
    InfinityCat.IsEquivalence (InfinityCat.underlyingMap (qcPullback e) (qcPullback_proj e)) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := animatedAlgebras.quasicategory k
  have := hq.1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  exact isEquivalence_underlyingMap_qcPullback e fun a =>
    he.isWeakEquivalence_onFibre (SSet.const a)

/-- An equivalence over `S` acts by an equivalence on the sheaves of one entry. -/
theorem isEquivalence_sheaves_map {Y Y' : PerfectOver S} (g : Y ⟶ Y')
    (h : IsEquivalenceOver Y.obj.left.obj.hom Y'.obj.left.obj.hom g.hom.left.hom.left) :
    InfinityCat.IsEquivalence
      ((sheaves S).map ((PointedTuple.constant (C := PerfectOver S) 1).map g.op)) :=
  (nonempty_tupleComparison_tupleSheaves
    (isCoCartesianFamily_simplicialModuleFamilyProj k)).some.isEquivalence_entryMap
      ((PerfectOver.forget S).map g) (isEquivalence_qcPullback_of_isEquivalenceOver _ h)

end FieldTheoryResults.SurfaceTFT
