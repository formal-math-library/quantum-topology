/-
A chain map of two diagrams as a map of the modules of the systems of all structures.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.HatEntries
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.SystemMap
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology

/-!
# The map of a triple on the modules of the systems

Let every generator of two diagrams lie in the set of one structure and let the discs join only
generators of one structure.  Then a chain map of the hat complexes gives a map of the sums of
the hat groups of all structures, and, read at vertices of the two diagrams, a map of the modules
of the systems: the two-handle map when the chain map is the count of a subordinate triple.

## Main definitions

* `FloerAnalysis.TwoHandle.spinSumMap`: the map of the sums of the groups of two diagrams.
* `FloerAnalysis.TwoHandle.diagramVertex`: the vertices on one diagram.
* `FloerAnalysis.TwoHandle.systemSpinMap`: the map of the modules of the systems.

## Main results

* `FloerAnalysis.TwoHandle.totalEvalEquiv_systemSpinMap`: its value at the diagrams.
* `FloerAnalysis.TwoHandle.systemSpinMap_eq_of_intertwines`: independence of the diagrams.
-/

noncomputable section

open scoped Manifold ContDiff Polynomial DirectSum
open HeegaardFloer Set

namespace FloerAnalysis.TwoHandle

variable {X X' : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {D' : AnalyticDiagram X'.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  [Finite D.Generator] [Finite D'.Generator]

/-- The counts of discs of a diagram for a path, on all generators. -/
abbrev diagramCount (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
    (x y : D.Generator) (n : ℤ) : ZMod 2 :=
  levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1 y.1 n

variable {σ : D.Generator → X.SpinClass} {σ' : D'.Generator → X'.SpinClass}
  {φ : D.Generator → D'.Generator → ℤ → ZMod 2}

omit [Finite D.Generator] in
/-- The hat group of a structure of a diagram is that of its label. -/
def blockEquiv (hσ : ∀ s, σ ⁻¹' {s} = D.spinGenerators s) (s : X.SpinClass) :
    blockHomology (diagramCount D J) σ s ≃ₗ[(ZMod 2)[X]]
      D.homology J Flavour.hat (D.spinGenerators s) :=
  homologyCongr D J Flavour.hat (hσ s)

/-- The map of the sums over all structures of the hat groups of two diagrams. -/
def spinSumMap (hσ : ∀ s, σ ⁻¹' {s} = D.spinGenerators s)
    (hσ' : ∀ t, σ' ⁻¹' {t} = D'.spinGenerators t)
    (H : IsLabelledMap (diagramCount D J) (diagramCount D' J') φ σ σ') :
    (⨁ s, D.homology J Flavour.hat (D.spinGenerators s)) →ₗ[(ZMod 2)[X]]
      ⨁ t, D'.homology J' Flavour.hat (D'.spinGenerators t) :=
  open Classical in
  (DFinsupp.mapRange.linearEquiv
      (β₁ := fun t => blockHomology (diagramCount D' J') σ' t) (blockEquiv hσ')).toLinearMap ∘ₗ
    sumMap H ∘ₗ
    (DFinsupp.mapRange.linearEquiv
      (β₁ := fun s => blockHomology (diagramCount D J) σ s) (blockEquiv hσ)).symm.toLinearMap

/-- The vertex of every structure on one diagram with one path, for a diagram admissible for
all of them. -/
def diagramVertex (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
    (hw : D.inclusion D.basepoint = X.basepoint)
    (hadm : ∀ s, D.IsAdmissibleFor Flavour.hat s)
    (hP : J ∈ GenericPaths D) (s : X.SpinClass) : FloerVertex X Flavour.hat s :=
  ⟨D, J, hw, hadm s, hP⟩

variable {Φ : ∀ (s : X.SpinClass) (n n' : FloerVertex X Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ' : ∀ (s : X'.SpinClass) (n n' : FloerVertex X' Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  (hΦ : ∀ s, IsTransitiveSystem (Φ s)) (hΦ' : ∀ s, IsTransitiveSystem (Φ' s))
  (hw : D.inclusion D.basepoint = X.basepoint) (hadm : ∀ s, D.IsAdmissibleFor Flavour.hat s)
  (hP : J ∈ GenericPaths D)
  (hw' : D'.inclusion D'.basepoint = X'.basepoint)
  (hadm' : ∀ s, D'.IsAdmissibleFor Flavour.hat s)
  (hP' : J' ∈ GenericPaths D')
  (hσ : ∀ s, σ ⁻¹' {s} = D.spinGenerators s) (hσ' : ∀ t, σ' ⁻¹' {t} = D'.spinGenerators t)
  (H : IsLabelledMap (diagramCount D J) (diagramCount D' J') φ σ σ')

/-- The map of the modules of the systems of all structures that is the given chain map at the
two diagrams. -/
def systemSpinMap : (⨁ s, compatibleFamilies (Φ s)) →ₗ[(ZMod 2)[X]] ⨁ s, compatibleFamilies (Φ' s) :=
  systemMap hΦ hΦ' (diagramVertex D J hw hadm hP) (diagramVertex D' J' hw' hadm' hP')
    (spinSumMap hσ hσ' H)

/-- At the two diagrams it is the given chain map. -/
theorem totalEvalEquiv_systemSpinMap (x : ⨁ s, compatibleFamilies (Φ s)) :
    totalEvalEquiv hΦ' (diagramVertex D' J' hw' hadm' hP')
        (systemSpinMap hΦ hΦ' hw hadm hP hw' hadm' hP' hσ hσ' H x) =
      spinSumMap hσ hσ' H (totalEvalEquiv hΦ (diagramVertex D J hw hadm hP) x) :=
  totalEvalEquiv_systemMap _ _ _ _ _ x

/-- **Independence**: a map at other vertices that the isomorphisms of the systems carry it to
gives the same map of the modules. -/
theorem systemSpinMap_eq_of_intertwines (m : ∀ s, FloerVertex X Flavour.hat s)
    (m' : ∀ s, FloerVertex X' Flavour.hat s)
    (G : (⨁ s, (m s).floerGroup) →ₗ[(ZMod 2)[X]] ⨁ s, (m' s).floerGroup)
    (h : G ∘ₗ (changeVertices Φ (diagramVertex D J hw hadm hP) m).toLinearMap =
      (changeVertices Φ' (diagramVertex D' J' hw' hadm' hP') m').toLinearMap ∘ₗ
        spinSumMap hσ hσ' H) :
    systemSpinMap hΦ hΦ' hw hadm hP hw' hadm' hP' hσ hσ' H =
      systemMap hΦ hΦ' m m' G :=
  systemMap_eq_of_intertwines hΦ hΦ' _ m _ m' h

end FloerAnalysis.TwoHandle

end
