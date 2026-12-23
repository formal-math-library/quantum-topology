/-
Existence of Morse functions adapted to a two-dimensional bordism.
-/
import Canon.Bordism.Morse
import Canon.Lemmas.Bordism.CutMorse
import Canon.Lemmas.Bordism.MorseValues
import Canon.Lemmas.Bordism.MorseExistence

/-!
# Existence of adapted Morse functions

A Morse function on a two-dimensional bordism which is normalised along the collars
(`BordismB.IsMorseOn W f 0 1`) and takes distinct values at distinct critical points is a Morse
function adapted to the bordism in the sense of `BordismB.AdaptedMorseFunction`.  Since every
two-dimensional bordism has a normalised Morse function, whose critical values can be separated,
every two-dimensional bordism has an adapted Morse function.

## Main results

* `BordismB.IsMorseOn.exists_adaptedMorseFunction`: a normalised Morse function with values in
  `[0, 1]` and distinct critical values is an adapted Morse function.
* `BordismB.nonempty_adaptedMorseFunction`: every two-dimensional bordism has an adapted Morse
  function.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N}

/-- A Morse function with values in `[0, 1]` which is normalised along the collars and takes
distinct values at distinct critical points is an adapted Morse function: its level sets at `0`
and `1` are the two ends, and its critical points are interior and non-degenerate. -/
theorem IsMorseOn.exists_adaptedMorseFunction {f : W.carrier → ℝ} (h : IsMorseOn W f 0 1)
    (hinj : InjOn f (criticalSet W f)) : ∃ g : AdaptedMorseFunction W, g.toFun = f :=
  ⟨{ toFun := f
     contMDiff_toFun := h.contMDiff
     preimage_zero := by
       ext x
       constructor
       · intro hx
         exact h.mem_image_inCollar_of_apply_eq hx
       · rintro ⟨p, hp, rfl⟩
         exact h.apply_inCollar_of_eq_zero hp
     preimage_one := by
       ext x
       constructor
       · intro hx
         exact h.mem_image_outCollar_of_apply_eq hx
       · rintro ⟨p, hp, rfl⟩
         exact h.apply_outCollar_of_eq_zero hp
     mem_Icc := h.apply_mem_Icc
     nondegenerate := h.nondegenerate
     isInteriorPoint := fun x hx =>
       ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right
         (h.not_mem_boundary_of_mem_criticalSet hx)
     injOn := hinj }, rfl⟩

/-- **Existence of adapted Morse functions.**  Every two-dimensional bordism has a Morse function
adapted to it: a normalised Morse function exists, and its critical values can be made pairwise
distinct without changing its critical points. -/
theorem nonempty_adaptedMorseFunction (W : BordismB M N) : Nonempty (AdaptedMorseFunction W) := by
  obtain ⟨f, h⟩ := exists_isMorseOn W
  obtain ⟨f', h', -, hinj⟩ := h.exists_injOn
  obtain ⟨g, -⟩ := h'.exists_adaptedMorseFunction hinj
  exact ⟨g⟩

end BordismB
