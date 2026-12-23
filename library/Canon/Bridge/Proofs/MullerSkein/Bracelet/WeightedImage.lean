/-
The weighted collection of the point sets of the curves of a lamination.
-/
import Canon.Other.Proofs.Lemmas.Skein.MarkedDiagram
import Canon.Other.Proofs.Skein.Marked.Lamination
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# The weighted point sets of a lamination

An integer lamination of a marked surface of the other part of the library consists of parametrised curves
with integers.  Its curves, as sets of points with their integers, form a finitely supported
function on the subsets of the surface, the form of the integer laminations of this library.

## Main definitions and results

* `Canon.MarkedSurface.IntegerLamination.weightedImage`: this function;
* `Canon.MarkedSurface.IntegerLamination.component_injective`: two curves have different points;
* `Canon.MarkedSurface.IntegerLamination.support_weightedImage`: its support is the set of the
  curves.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The inner parameters of a curve are not empty. -/
lemma innerDomain_nonempty (a : Bool) : (innerDomain a).Nonempty := by
  cases a
  · exact ⟨0, trivial⟩
  · exact ⟨1 / 2, by norm_num, by norm_num⟩

/-- Two curves of a crossingless diagram with the same points are one curve. -/
theorem CurveDiagram.component_injective_of_isCrossingless {D : CurveDiagram S}
    (hD : D.IsCrossingless) : Function.Injective D.component := by
  intro i j h
  obtain ⟨s, hs⟩ := innerDomain_nonempty (D.isArc i)
  obtain ⟨t, ht, e⟩ := (h ▸ mem_image_of_mem (D.curve i)
    (show s ∈ paramDomain (D.isArc i) from innerDomain_subset _ hs) : D.curve i s ∈ D.component j)
  rcases mem_innerDomain_or_eq_endParam ht with ht' | ⟨hj, b, rfl⟩
  · exact (hD i j s hs t ht' e.symm).1
  · exact absurd (e ▸ D.isTransverse.end_mem_marked hj b) (D.isTransverse.notMem_marked hs)

namespace IntegerLamination

variable (X : IntegerLamination S)

/-- Two curves of a lamination have different sets of points. -/
theorem component_injective : Function.Injective X.component :=
  CurveDiagram.component_injective_of_isCrossingless X.isIrreducible.1

/-- The sets of points of the curves of a lamination, each with the integer of its curve. -/
def weightedImage : Set S.carrier →₀ ℕ :=
  ∑ i, Finsupp.single (X.component i) (X.weight i)

/-- The integer at the points of a curve is the integer of the curve. -/
@[simp] theorem weightedImage_component (i : Fin X.numCurves) :
    X.weightedImage (X.component i) = X.weight i := by
  classical
  rw [weightedImage, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · exact Finsupp.single_eq_same
  · exact fun j _ hj => Finsupp.single_eq_of_ne fun e => hj (X.component_injective e).symm
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The support consists of the sets of points of the curves. -/
theorem support_weightedImage [DecidableEq (Set S.carrier)] :
    X.weightedImage.support = Finset.univ.image X.component := by
  ext C
  simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ => ?_⟩
  · by_contra hC
    refine h ?_
    rw [weightedImage, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun e => hC ⟨i, e.symm⟩
  · rw [← hi, weightedImage_component]
    exact (X.weight_pos i).ne'

end IntegerLamination

end Canon.MarkedSurface

end
