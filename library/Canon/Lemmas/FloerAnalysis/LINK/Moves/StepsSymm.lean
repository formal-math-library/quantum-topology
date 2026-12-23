/-
Isotopies and diffeomorphisms which keep the numbers of the pairs can be undone.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Steps
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm

/-!
# Moves of numbered diagrams backwards

## Main results

* `FloerAnalysis.Link.LinkPointed.IsIsotopic.symm`, `AreDiffeomorphic.symm`: the inverse moves.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k : ℕ} {P Q : LinkPointed k}

/-- A matching map with a left inverse is matched backwards by it. -/
theorem Matches.symm {f : P.D.Surface → Q.D.Surface} (h : P.Matches Q f)
    {g : Q.D.Surface → P.D.Surface} (hg : ∀ x, g (f x) = x) : Q.Matches P g :=
  fun i => ⟨by rw [← (h i).1, hg], by rw [← (h i).2, hg]⟩

/-- A diffeomorphism of numbered diagrams can be inverted. -/
theorem AreDiffeomorphic.symm (h : P.AreDiffeomorphic Q) : Q.AreDiffeomorphic P := by
  obtain ⟨e, he, hm⟩ := h
  exact ⟨e.symm, MOV.isPointedDiffeomorphism_symm he, hm.symm e.symm_apply_apply⟩

/-- An isotopy of numbered diagrams can be undone. -/
theorem IsIsotopic.symm (h : P.IsIsotopic Q) : Q.IsIsotopic P := by
  obtain ⟨e, hm, hl, hu⟩ := h
  have hd := MOV.d_eq_of_equiv e.toHomeomorph hm.image_range_w
  have hm' : Q.Matches P e.symm := hm.symm e.symm_apply_apply
  refine ⟨e.symm, hm', ?_, ?_⟩
  · have := MOV.isSmoothCircleIsotopy_pullback hd (MOV.realDiffeomorph e) hl
    rwa [show ⇑(MOV.realDiffeomorph e).symm = ⇑e.symm from rfl, image_union, hm'.image_range_w,
      hm'.image_range_z] at this
  · have := MOV.isSmoothCircleIsotopy_pullback hd (MOV.realDiffeomorph e) hu
    rwa [show ⇑(MOV.realDiffeomorph e).symm = ⇑e.symm from rfl, image_union, hm'.image_range_w,
      hm'.image_range_z] at this

end FloerAnalysis.Link.LinkPointed

end
