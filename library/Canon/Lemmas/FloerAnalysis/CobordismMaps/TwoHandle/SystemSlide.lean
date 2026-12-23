/-
Chain maps between diagrams read in the systems: equal maps, composites and exact sequences.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.SpinMap
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.SumHomology

/-!
# Two-handle maps in the systems

A chain map of the hat complexes of two diagrams that can be read in the systems gives a map of
the modules of all structures.  It depends only on the map of homology, composites go to
composites and exact sequences to exact ones.  With the composition law of the triangle maps of a
quadruple this makes the two-handle maps of framings that differ by a slide differ by the map of
the slide alone.

## Main definitions

* `FloerAnalysis.TwoHandle.Reading`: a diagram with a path that can be read in the systems.
* `FloerAnalysis.TwoHandle.readingMap`: the map of the modules given by a chain map.

## Main results

* `FloerAnalysis.TwoHandle.readingMap_congr`, `readingMap_comp`, `exact_readingMap`.
* `FloerAnalysis.TwoHandle.readingMap_eq_of_move`: invariance under a move.
-/

noncomputable section

open scoped Manifold ContDiff Polynomial DirectSum
open HeegaardFloer Set

namespace FloerAnalysis.TwoHandle

/-- A diagram with a path that can be read in the systems of all structures: it is admissible for
all of them, its path is generic, and each generator has a label, its structure, that the
differential keeps. -/
structure Reading (X : BasedThreeManifold) where
  /-- The diagram. -/
  diagram : AnalyticDiagram X.orientation
  /-- The path. -/
  path : diagram.StructurePath
  /-- The basepoint is that of the manifold. -/
  inclusion_basepoint : diagram.inclusion diagram.basepoint = X.basepoint
  /-- The diagram is admissible for all structures. -/
  isAdmissible : ∀ s, diagram.IsAdmissibleFor Flavour.hat s
  /-- The path is generic. -/
  mem_generic : path ∈ GenericPaths diagram
  /-- The generators are finitely many. -/
  finite_generator : Finite diagram.Generator
  /-- The structure of a generator. -/
  label : diagram.Generator → X.SpinClass
  /-- The generators of a label are those of the structure. -/
  preimage_label : ∀ s, label ⁻¹' {s} = diagram.spinGenerators s
  /-- The differential. -/
  differential : (diagram.Generator →₀ ZMod 2) →ₗ[ZMod 2] (diagram.Generator →₀ ZMod 2)
  /-- It counts the discs off the basepoint and keeps the labels. -/
  isLabelled : IsLabelledDifferential (diagramCount diagram path) label differential

instance {X : BasedThreeManifold} (A : Reading X) : Finite A.diagram.Generator :=
  A.finite_generator

section Conjugates

variable {R M N L M₁ N₁ L₁ : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [AddCommMonoid L] [AddCommMonoid M₁] [AddCommMonoid N₁] [AddCommMonoid L₁] [Module R M]
  [Module R N] [Module R L] [Module R M₁] [Module R N₁] [Module R L₁]
  (e : M ≃ₗ[R] M₁) (e' : N ≃ₗ[R] N₁) (e'' : L ≃ₗ[R] L₁) {f : M →ₗ[R] N} {g : N →ₗ[R] L}

/-- A composite of conjugated maps. -/
private theorem conj_comp {k : M →ₗ[R] L} (h : g ∘ₗ f = k) :
    (e''.toLinearMap ∘ₗ g ∘ₗ e'.symm.toLinearMap) ∘ₗ e'.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap =
      e''.toLinearMap ∘ₗ k ∘ₗ e.symm.toLinearMap := by
  subst h
  exact LinearMap.ext fun x => congrArg (fun y => e'' (g y)) (e'.symm_apply_apply _)

/-- An exact sequence of conjugated maps. -/
private theorem conj_exact (h : Function.Exact f g) :
    Function.Exact (e'.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap)
      (e''.toLinearMap ∘ₗ g ∘ₗ e'.symm.toLinearMap) := fun y => by
  refine (e''.map_eq_zero_iff).trans ((h _).trans ⟨fun ⟨a, ha⟩ => ⟨e a, ?_⟩, fun ⟨x, hx⟩ => ?_⟩)
  · exact (congrArg (fun z => e' (f z)) (e.symm_apply_apply a)).trans
      ((congrArg e' ha).trans (e'.apply_symm_apply y))
  · exact ⟨e.symm x, (e'.symm_apply_apply _).symm.trans (congrArg e'.symm hx)⟩

end Conjugates

section Spin

variable {X X' X'' : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {D' : AnalyticDiagram X'.orientation} {D'' : AnalyticDiagram X''.orientation}
  {J : D.StructurePath} {J' : D'.StructurePath} {J'' : D''.StructurePath}
  [Finite D.Generator] [Finite D'.Generator] [Finite D''.Generator]
  {σ : D.Generator → X.SpinClass} {σ' : D'.Generator → X'.SpinClass}
  {σ'' : D''.Generator → X''.SpinClass}
  {φ : D.Generator → D'.Generator → ℤ → ZMod 2} {ψ : D'.Generator → D''.Generator → ℤ → ZMod 2}
  {χ : D.Generator → D''.Generator → ℤ → ZMod 2}
  (hσ : ∀ s, σ ⁻¹' {s} = D.spinGenerators s) (hσ' : ∀ s, σ' ⁻¹' {s} = D'.spinGenerators s)
  (hσ'' : ∀ s, σ'' ⁻¹' {s} = D''.spinGenerators s)
  (H : IsLabelledMap (diagramCount D J) (diagramCount D' J') φ σ σ')
  (H' : IsLabelledMap (diagramCount D' J') (diagramCount D'' J'') ψ σ' σ'')
  (H'' : IsLabelledMap (diagramCount D J) (diagramCount D'' J'') χ σ σ'')

open Classical in
/-- A composite on the sums over the labels is one on the sums of the groups. -/
theorem spinSumMap_comp (h : sumMap H' ∘ₗ sumMap H = sumMap H'') :
    spinSumMap hσ' hσ'' H' ∘ₗ spinSumMap hσ hσ' H = spinSumMap hσ hσ'' H'' :=
  conj_comp
    (DFinsupp.mapRange.linearEquiv
      (β₁ := fun s => blockHomology (diagramCount D J) σ s) (blockEquiv hσ))
    (DFinsupp.mapRange.linearEquiv
      (β₁ := fun s => blockHomology (diagramCount D' J') σ' s) (blockEquiv hσ'))
    (DFinsupp.mapRange.linearEquiv
      (β₁ := fun s => blockHomology (diagramCount D'' J'') σ'' s) (blockEquiv hσ'')) h

open Classical in
/-- An exact sequence of the sums over the labels is one of the sums of the groups. -/
theorem exact_spinSumMap (h : Function.Exact (sumMap H) (sumMap H')) :
    Function.Exact (spinSumMap hσ hσ' H) (spinSumMap hσ' hσ'' H') :=
  conj_exact
    (DFinsupp.mapRange.linearEquiv
      (β₁ := fun s => blockHomology (diagramCount D J) σ s) (blockEquiv hσ))
    (DFinsupp.mapRange.linearEquiv
      (β₁ := fun s => blockHomology (diagramCount D' J') σ' s) (blockEquiv hσ'))
    (DFinsupp.mapRange.linearEquiv
      (β₁ := fun s => blockHomology (diagramCount D'' J'') σ'' s) (blockEquiv hσ'')) h

end Spin


variable {X X' X'' : BasedThreeManifold} {A : Reading X} {B : Reading X'} {C : Reading X''}
  {φ φ' : (A.diagram.Generator →₀ ZMod 2) →ₗ[ZMod 2] (B.diagram.Generator →₀ ZMod 2)}
  {ψ : (B.diagram.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C.diagram.Generator →₀ ZMod 2)}
  {χ : (A.diagram.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C.diagram.Generator →₀ ZMod 2)}

/-- A chain map between two readings is a labelled map. -/
theorem Reading.isLabelledMap (hφ : φ ∘ₗ A.differential = B.differential ∘ₗ φ) :
    IsLabelledMap (diagramCount A.diagram A.path) (diagramCount B.diagram B.path) (entryCoeff φ)
      A.label B.label :=
  isLabelledMap_entryCoeff A.isLabelled.neg B.isLabelled.neg A.isLabelled.label B.isLabelled.label
    A.isLabelled.entries B.isLabelled.entries hφ

variable {Φ : ∀ (s : X.SpinClass) (n n' : FloerVertex X Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ' : ∀ (s : X'.SpinClass) (n n' : FloerVertex X' Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ'' : ∀ (s : X''.SpinClass) (n n' : FloerVertex X'' Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  (hΦ : ∀ s, IsTransitiveSystem (Φ s)) (hΦ' : ∀ s, IsTransitiveSystem (Φ' s))
  (hΦ'' : ∀ s, IsTransitiveSystem (Φ'' s))

/-- The map of the modules of the systems that is the chain map `φ` at the two readings. -/
def readingMap (hφ : φ ∘ₗ A.differential = B.differential ∘ₗ φ) :
    (⨁ s, compatibleFamilies (Φ s)) →ₗ[(ZMod 2)[X]] ⨁ s, compatibleFamilies (Φ' s) :=
  systemSpinMap hΦ hΦ' A.inclusion_basepoint A.isAdmissible A.mem_generic
    B.inclusion_basepoint B.isAdmissible B.mem_generic A.preimage_label
    B.preimage_label (Reading.isLabelledMap hφ)

/-- **Only the map of homology matters.** -/
theorem readingMap_congr (hφ : φ ∘ₗ A.differential = B.differential ∘ₗ φ)
    (hφ' : φ' ∘ₗ A.differential = B.differential ∘ₗ φ')
    (h : homologyMap φ hφ = homologyMap φ' hφ') :
    readingMap hΦ hΦ' hφ = readingMap hΦ hΦ' hφ' := by
  classical
  exact congrArg (fun m => systemMap hΦ hΦ'
      (diagramVertex A.diagram A.path A.inclusion_basepoint A.isAdmissible
        A.mem_generic)
      (diagramVertex B.diagram B.path B.inclusion_basepoint B.isAdmissible
        B.mem_generic)
      ((DFinsupp.mapRange.linearEquiv
        (β₁ := fun t => blockHomology (diagramCount B.diagram B.path) B.label t)
        (blockEquiv B.preimage_label)).toLinearMap ∘ₗ m ∘ₗ
      (DFinsupp.mapRange.linearEquiv
        (β₁ := fun s => blockHomology (diagramCount A.diagram A.path) A.label s)
        (blockEquiv A.preimage_label)).symm.toLinearMap))
    (sumMap_entryCoeff_congr A.isLabelled B.isLabelled (Reading.isLabelledMap hφ)
      (Reading.isLabelledMap hφ') hφ hφ' h)

/-- **Composites.** -/
theorem readingMap_comp (hφ : φ ∘ₗ A.differential = B.differential ∘ₗ φ)
    (hψ : ψ ∘ₗ B.differential = C.differential ∘ₗ ψ)
    (hχ : χ ∘ₗ A.differential = C.differential ∘ₗ χ)
    (h : homologyMap ψ hψ ∘ₗ homologyMap φ hφ = homologyMap χ hχ) :
    readingMap hΦ' hΦ'' hψ ∘ₗ readingMap hΦ hΦ' hφ = readingMap hΦ hΦ'' hχ := by
  classical
  exact (systemMap_comp hΦ hΦ' hΦ''
      (diagramVertex A.diagram A.path A.inclusion_basepoint A.isAdmissible
        A.mem_generic)
      (diagramVertex B.diagram B.path B.inclusion_basepoint B.isAdmissible
        B.mem_generic)
      (diagramVertex C.diagram C.path C.inclusion_basepoint C.isAdmissible
        C.mem_generic)
      (spinSumMap A.preimage_label B.preimage_label (Reading.isLabelledMap hφ))
      (spinSumMap B.preimage_label C.preimage_label (Reading.isLabelledMap hψ))).trans
    (congrArg (systemMap hΦ hΦ'' _ _)
      (spinSumMap_comp A.preimage_label B.preimage_label C.preimage_label _ _ _
        (sumMap_entryCoeff_comp A.isLabelled B.isLabelled C.isLabelled
          (Reading.isLabelledMap hφ) (Reading.isLabelledMap hψ) (Reading.isLabelledMap hχ)
          hφ hψ hχ h)))

/-- **Exact sequences.** -/
theorem exact_readingMap (hφ : φ ∘ₗ A.differential = B.differential ∘ₗ φ)
    (hψ : ψ ∘ₗ B.differential = C.differential ∘ₗ ψ)
    (h : Function.Exact (homologyMap φ hφ) (homologyMap ψ hψ)) :
    Function.Exact (readingMap hΦ hΦ' hφ) (readingMap hΦ' hΦ'' hψ) := by
  classical
  exact exact_systemMap hΦ hΦ' hΦ''
    (diagramVertex A.diagram A.path A.inclusion_basepoint A.isAdmissible
      A.mem_generic)
    (diagramVertex B.diagram B.path B.inclusion_basepoint B.isAdmissible
      B.mem_generic)
    (diagramVertex C.diagram C.path C.inclusion_basepoint C.isAdmissible
      C.mem_generic)
    (exact_spinSumMap A.preimage_label B.preimage_label C.preimage_label _ _
      (exact_sumMap_entryCoeff A.isLabelled B.isLabelled C.isLabelled (Reading.isLabelledMap hφ)
        (Reading.isLabelledMap hψ) hφ hψ h))

variable {B' : Reading X'}
  {χ' : (A.diagram.Generator →₀ ZMod 2) →ₗ[ZMod 2] (B'.diagram.Generator →₀ ZMod 2)}
  {μ : (B.diagram.Generator →₀ ZMod 2) →ₗ[ZMod 2] (B'.diagram.Generator →₀ ZMod 2)}

/-- **Invariance under a move**: when the composite of a map into `X'` with the map of a move of
its diagram is the map into the moved diagram, and the move is the identity in the system, the
two maps read in the systems agree. -/
theorem readingMap_eq_of_move (hφ : φ ∘ₗ A.differential = B.differential ∘ₗ φ)
    (hμ : μ ∘ₗ B.differential = B'.differential ∘ₗ μ)
    (hχ' : χ' ∘ₗ A.differential = B'.differential ∘ₗ χ')
    (h : homologyMap μ hμ ∘ₗ homologyMap φ hφ = homologyMap χ' hχ')
    (hmove : readingMap hΦ' hΦ' hμ = LinearMap.id) :
    readingMap hΦ hΦ' hφ = readingMap hΦ hΦ' hχ' := by
  rw [← readingMap_comp hΦ hΦ' hΦ' hφ hμ hχ' h, hmove, LinearMap.id_comp]

end FloerAnalysis.TwoHandle

end
