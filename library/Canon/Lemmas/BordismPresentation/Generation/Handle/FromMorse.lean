/-
A bordism with one critical point is a handle or the reverse of one.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.HandleClasses
import Canon.Lemmas.BordismPresentation.Generation.Handle.DatumHandle
import Canon.Lemmas.BordismPresentation.Generation.Handle.Field
import Canon.Lemmas.BordismPresentation.Generation.Handle.FootSmooth
import Canon.Lemmas.BordismPresentation.Generation.Morse.NormalForm

/-!
# One critical point

A bordism of closed surfaces with a Morse function with one critical point is, after the function
is made quadratic there, a slab with a Morse chart.  For index zero or one it is a handle of this
index; for index two or three the reversed bordism is a handle of index one or zero.

## Main results

* `BordismPresentation.Generation.handleClasses_of_index_le_one`: index zero and one.
* `BordismPresentation.Generation.handleClasses_or_reverse`: every index.
-/

open scoped Manifold ContDiff
open Set CategoryTheory BordismB

noncomputable section

namespace BordismPresentation

namespace Generation

variable {L L' : ClosedOrientedManifold 2} {W : BordismB L L'} {f : W.carrier → ℝ} {a b : ℝ}
  {p : W.carrier}

/-- A bordism with a Morse function with one critical point, quadratic of index zero or one
there, is a handle of index zero or one. -/
theorem handleClasses_of_index_le_one (h : IsMorseFunctionOn W f a b)
    (hp : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p}) {k l : ℕ} (hk : k ≤ 1)
    (hkl : k + l = 2 + 1) (hq : HasQuadraticChart (𝓡∂ (2 + 1)) f p k l) :
    handleClasses (Hom.mk W : L ⟶ L') := by
  obtain ⟨X, χ, ρ, hS, hχ⟩ := h.exists_isSlab hp hq
  obtain ⟨η, D⟩ := Handle.exists_isHandleDatum hS hχ
  refine ⟨W, rfl, ?_⟩
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · obtain rfl : l = 3 := by omega
    exact .inl D.isZeroHandle
  · obtain rfl : l = 2 := by omega
    obtain ⟨d, hd, hinj, hfeet⟩ :=
      D.exists_foot_discs finrank_euclideanSpace_fin (u := EuclideanSpace.single 0 1) (by simp)
    exact .inr ⟨d, D.isOneHandle (by simp) ⟨hd, hinj⟩ hfeet⟩

/-- **One critical point.**  A bordism of closed surfaces with a Morse function with one critical
point is a handle of index zero or one, or its reverse is one. -/
theorem handleClasses_or_reverse ⦃L L' : ClosedOrientedManifold 2⦄ (W : BordismB L L')
    (f : W.carrier → ℝ) (a b : ℝ) (x₀ : W.carrier) (h : IsMorseFunctionOn W f a b)
    (hx₀ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {x₀}) :
    handleClasses (Hom.mk W : L ⟶ L') ∨ handleClasses (Hom.mk W.reverse : L' ⟶ L) := by
  obtain ⟨g, hg, hcrit, hval⟩ := h.exists_quadratic
  obtain ⟨-, k, l, hkl, hq⟩ :=
    hval x₀ (show x₀ ∈ {x | Manifold.IsCriticalPoint _ f x} by rw [hx₀]; rfl)
  have hgp : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x} = {x₀} := by
    rw [← hx₀]
    exact Set.ext hcrit
  rcases le_or_gt k 1 with hk | hk
  · exact .inl (handleClasses_of_index_le_one hg hgp hk hkl hq)
  · refine .inr (handleClasses_of_index_le_one (W := W.reverse) (p := x₀) hg.reverse ?_
      (l := k) (k := l) (by omega) (by omega) (hq.const_sub (a + b)))
    exact (Set.ext fun x => Manifold.isCriticalPoint_const_sub_iff _).trans hgp

end Generation

end BordismPresentation
