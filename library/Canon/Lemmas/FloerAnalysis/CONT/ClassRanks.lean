/-
Hat complexes whose classes of generators have the same homology.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.ALG.LevelPieces
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading

/-!
# The homology of the classes of generators

A label of the generators that is constant along the classes of discs avoiding the basepoints
splits the hat complex into the complexes of its values.  Two paths of one diagram *have
isomorphic classes* if for every such label the complexes of each value have isomorphic homology
(Ozsváth and Szabó, Holomorphic disks, p.50: continuation respects the splitting by `Spin^c`
structures).  This is stronger than an equivalence of the whole complexes, which forgets labels.

## Main definitions

* `FloerAnalysis.HaveIsomorphicClasses D J J'`: the relation.

## Main results

* `FloerAnalysis.HaveIsomorphicClasses.refl`, `.symm`, `.trans`: it is an equivalence.
* `FloerAnalysis.HaveIsomorphicClasses.finrank_eq`: the classes have equal ranks.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- The hat complexes of two paths of one diagram have isomorphic homology on every value of every
label that is constant along the classes avoiding the basepoints. -/
def HaveIsomorphicClasses (D : PointedDiagram) (J J' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) : Prop :=
  ∀ {α : Type} (lab : D.Generator → α),
    (∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ → lab y = lab x) →
    ∀ l : α, Nonempty (differentialHomology (levelComponent lab lab {l} (D.hatDifferential J))
      ≃ₗ[ZMod 2] differentialHomology (levelComponent lab lab {l} (D.hatDifferential J')))

variable {D : PointedDiagram}
  {J J' J'' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- Every path has the classes of itself. -/
theorem HaveIsomorphicClasses.refl : HaveIsomorphicClasses D J J :=
  fun _ _ _ => ⟨LinearEquiv.refl _ _⟩

/-- The relation is symmetric. -/
theorem HaveIsomorphicClasses.symm (h : HaveIsomorphicClasses D J J') :
    HaveIsomorphicClasses D J' J :=
  fun lab hlab l => (h lab hlab l).map LinearEquiv.symm

/-- The relation is transitive. -/
theorem HaveIsomorphicClasses.trans (h : HaveIsomorphicClasses D J J')
    (h' : HaveIsomorphicClasses D J' J'') : HaveIsomorphicClasses D J J'' :=
  fun lab hlab l => (h lab hlab l).elim fun e => (h' lab hlab l).map e.trans

/-- The classes have equal ranks. -/
theorem HaveIsomorphicClasses.finrank_eq (h : HaveIsomorphicClasses D J J') {α : Type}
    (lab : D.Generator → α)
    (hlab : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d)
      (y : SymmetricProductSpace D.Surface D.d)),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ → lab y = lab x) (l : α) :
    Module.finrank (ZMod 2)
        (differentialHomology (levelComponent lab lab {l} (D.hatDifferential J))) =
      Module.finrank (ZMod 2)
        (differentialHomology (levelComponent lab lab {l} (D.hatDifferential J'))) :=
  (h lab hlab l).elim fun e => e.finrank_eq

namespace PointedDiagram

/-- A label that is constant along the classes avoiding the basepoints is kept by the hat
differential. -/
theorem label_eq_of_hatDifferential_ne_zero {α : Type*} {lab : D.Generator → α}
    (hlab : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d)
      (y : SymmetricProductSpace D.Surface D.d)),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ → lab y = lab x)
    {x y : D.Generator} (h : D.hatDifferential J (Finsupp.single x 1) y ≠ 0) :
    lab y = lab x := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  obtain ⟨φ, -, ⟨-, hw⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((HatDifferential.single_apply x y).symm.trans_ne h)
  exact hlab x y φ hw

end PointedDiagram

end FloerAnalysis
