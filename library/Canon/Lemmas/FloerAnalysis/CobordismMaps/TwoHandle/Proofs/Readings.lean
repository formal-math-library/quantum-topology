/-
Diagrams with generic paths can be read in the systems.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.SystemSlide
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticAdmissible
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses

/-!
# Readings from diagrams

Every generator of a diagram with analytic data has one structure, which the discs keep, and an
admissible diagram is admissible for every structure in the hat theory.  So a diagram at the base
point with a generic path can be read in the systems, its differential being
that of the hat complex.

## Main definitions

* `FloerAnalysis.TwoHandle.spinLabel`: the structure of a generator.
* `FloerAnalysis.TwoHandle.Reading.ofDiagram`: the reading of a diagram.

## Main results

* `FloerAnalysis.TwoHandle.isAdmissibleFor_hat`: admissible diagrams in the hat theory.
* `FloerAnalysis.TwoHandle.isLabelledDifferential_hat`: the hat differential keeps the labels.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer Set

namespace FloerAnalysis.TwoHandle

variable {X : BasedThreeManifold} (D : AnalyticDiagram X.orientation)

/-- An admissible diagram is admissible for every structure in the hat theory. -/
theorem isAdmissibleFor_hat (hD : D.IsAdmissible) (s : X.SpinClass) :
    D.IsAdmissibleFor Flavour.hat s :=
  ⟨fun h => absurd h (by simp [Flavour.hat]),
    fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hD s⟩

/-- The structure of a generator. -/
def spinLabel (x : D.Generator) : X.SpinClass :=
  (SpinClass.existsUnique_mem_spinGenerators D x).exists.choose

/-- The generators of a label are those of the structure. -/
theorem preimage_spinLabel (s : X.SpinClass) : spinLabel D ⁻¹' {s} = D.spinGenerators s :=
  Set.ext fun x => by
    have h := SpinClass.existsUnique_mem_spinGenerators D x
    exact ⟨fun e => (show spinLabel D x = s from e) ▸ h.exists.choose_spec,
      fun hx => h.unique h.exists.choose_spec hx⟩

/-- **The hat differential keeps the labels**, its entries being the counts off the basepoint. -/
theorem isLabelledDifferential_hat [Finite D.Generator] (J : D.StructurePath) :
    IsLabelledDifferential (diagramCount D J) (spinLabel D)
      (hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => D.basepoint) J) where
  neg _ _ _ hn := if_pos hn
  label x y n hne := by
    by_cases hn : n < 0
    · exact absurd (if_pos hn) hne
    rw [diagramCount, levelCount, if_neg hn] at hne
    obtain ⟨φ, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
    exact SpinClass.eq_of_mem_spinGenerators_of_whitneyClass D
      (SpinClass.existsUnique_mem_spinGenerators D x).exists.choose_spec
      (SpinClass.existsUnique_mem_spinGenerators D y).exists.choose_spec φ
  entries x y :=
    haveI : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := ‹Finite D.Generator›
    MinusTriangle.levelCount_zero (fun _ : Fin 1 => D.basepoint) 0 J x y

/-- **The reading of a diagram** at the base point, admissible, with a generic path. -/
def Reading.ofDiagram (J : D.StructurePath) (hw : D.inclusion D.basepoint = X.basepoint)
    (hD : D.IsAdmissible) (hJ : J ∈ GenericPaths D) : Reading X :=
  haveI := AnalyticBridge.finite_generator D
  { diagram := D
    path := J
    inclusion_basepoint := hw
    isAdmissible := isAdmissibleFor_hat D hD
    mem_generic := hJ
    finite_generator := inferInstance
    label := spinLabel D
    preimage_label := preimage_spinLabel D
    differential := hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => D.basepoint) J
    isLabelled := isLabelledDifferential_hat D J }

end FloerAnalysis.TwoHandle

end
