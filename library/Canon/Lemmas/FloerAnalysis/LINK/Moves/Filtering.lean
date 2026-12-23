/-
The further points of each component filter the hat complex of a numbered diagram.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.UpperSlide
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Handleslide
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists

/-!
# Filtering by components

On a diagram of a link the sum over the pairs of one component of the values at the further
points of a periodic domain that vanishes at the basepoints is zero: the further points of every
component filter the hat complex.  Then so do all further points together.  The property ignores
the order of the families and follows isotopies that avoid the numbered pairs, given invariance
of the filtered hat complex under isotopy.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.componentPoints`: the further points of one component.
* `FloerAnalysis.Link.LinkPointed.IsComponentFiltered`: they are distinct and filter.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsComponentFiltered.of_isIsotopic`: isotopies keep it.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer Set

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ}

open Classical in
/-- The further points of the pairs on the component `j`. -/
def componentPoints (P : LinkPointed k) (comp : Fin k → Fin r) (j : Fin r) : Finset P.D.Surface :=
  (Finset.univ.filter fun i => comp i = j).image P.z

/-- The further points are distinct and those of each component vanish on periodic domains. -/
structure IsComponentFiltered (P : LinkPointed k) (comp : Fin k → Fin r) : Prop where
  /-- The numbering of the further points has no repetition. -/
  z_injective : Function.Injective P.z
  /-- The further points of a component vanish on periodic domains. -/
  vanishes : ∀ j, P.D.VanishesOnPeriodic (P.componentPoints comp j)

variable {comp : Fin k → Fin r} {P Q : LinkPointed k}

/-- A sum over the further points of a component is a sum over its pairs. -/
theorem sum_componentPoints (hz : Function.Injective P.z) (f : P.D.Surface → ℤ) (j : Fin r) :
    ∑ p ∈ P.componentPoints comp j, f p =
      ∑ i ∈ Finset.univ.filter (fun i => comp i = j), f (P.z i) := by
  classical
  exact Finset.sum_image fun _ _ _ _ h => hz h

/-- All further points vanish on periodic domains when those of each component do. -/
theorem IsComponentFiltered.vanishes_furtherPoints (h : P.IsComponentFiltered comp) :
    P.D.VanishesOnPeriodic P.furtherPoints := fun f hf => by
  classical
  rw [furtherPoints, Finset.sum_image fun _ _ _ _ e => h.z_injective e,
    ← Finset.sum_fiberwise Finset.univ comp]
  exact Finset.sum_eq_zero fun j _ =>
    (sum_componentPoints h.z_injective f j).symm.trans (h.vanishes j f hf)

/-- Filtering by components ignores the order of the families. -/
theorem IsComponentFiltered.dual (h : P.IsComponentFiltered comp) :
    P.dual.IsComponentFiltered comp :=
  ⟨h.z_injective, fun j => (Duality.vanishesOnPeriodic_dual_iff P.D _).2 (h.vanishes j)⟩

/-- **Isotopies keep the filtering by components**, between admissible diagrams, given the
invariance of the filtered hat complex under isotopy. -/
theorem IsComponentFiltered.of_isIsotopic
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (h : P.IsComponentFiltered comp) (hP : P.D.IsAdmissible) (hQ : Q.D.IsAdmissible)
    (hz : ∀ i, P.z i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    (hPQ : P.IsIsotopic Q) : Q.IsComponentFiltered comp := by
  obtain ⟨e, hm, hl, hu⟩ := hPQ
  have hinj : Function.Injective Q.z := fun a b hab =>
    h.z_injective (e.injective ((hm a).2.trans (hab.trans (hm b).2.symm)))
  refine ⟨hinj, fun j => ?_⟩
  have himage : e '' (P.componentPoints comp j : Set P.D.Surface) =
      (Q.componentPoints comp j : Set Q.D.Surface) := by
    classical
    simp only [componentPoints, Finset.coe_image, image_image, (hm _).2]
  have hsub : range Q.D.w ∪ (Q.componentPoints comp j : Set Q.D.Surface) ⊆
      range Q.D.w ∪ range Q.z := by
    classical
    refine union_subset_union_right _ ?_
    simp [componentPoints, image_subset_iff]
  obtain ⟨A⟩ := Diag.nonempty_analyticData P.D
  obtain ⟨A'⟩ := Diag.nonempty_analyticData Q.D
  refine (HS.vanishesOnPeriodic_iff_of_areEquivalent (hiso P.D Q.D (P.componentPoints comp j)
    (Q.componentPoints comp j) (fun p hp i hi => ?_) hP hQ
    ⟨e, hm.image_range_w, himage, ?_, ?_⟩ A A')).1 (h.vanishes j)
  rotate_left
  · obtain ⟨F, hF, h0, h1, ht⟩ := hl
    exact ⟨F, hF, h0, h1, fun t hI =>
      ⟨fun i => ⟨((ht t hI).1 i).1, ((ht t hI).1 i).2.mono_right hsub⟩, (ht t hI).2⟩⟩
  · obtain ⟨F, hF, h0, h1, ht⟩ := hu
    exact ⟨F, hF, h0, h1, fun t hI =>
      ⟨fun i => ⟨((ht t hI).1 i).1, ((ht t hI).1 i).2.mono_right hsub⟩, (ht t hI).2⟩⟩
  classical
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
  exact hz a (hi.imp (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨i, h⟩)

end FloerAnalysis.Link.LinkPointed

end
