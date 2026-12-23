/-
The cables of a link in any numbering of their parallels.
-/
import Canon.FoamCategories.Kirby.ColouredHomology

/-!
# The numbering of the parallels of a cable does not matter

The components of a cable are its parallels in a chosen order.  Any other order gives the same link
up to the numbers of the components, and the same framed link of the three-sphere.
-/

open FoamCat.KirbyColour
open scoped Manifold

namespace Checks

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
  {m : Fin n → ℕ} (e : Fin (Fintype.card (Parallel m)) ≃ Parallel m)

/-- In any numbering of its parallels a cable has the same components, with other numbers. -/
theorem exists_perm_alternatingCable_eq : ∃ π : Equiv.Perm (Fin (Fintype.card (Parallel m))),
    ∀ i, (alternatingCable T m).toFun (π i) = parallelCurve T (e i) :=
  ⟨e.trans (Fintype.equivFin _), fun _ => congrArg (parallelCurve T) (Equiv.symm_apply_apply _ _)⟩

/-- In any numbering of its parallels a framed cable is the same framed oriented link. -/
theorem framedCable_eq_of_numbering :
    (framedCable T m).tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧
      v = ⟨Knot.stereoInv (parallelCurve T (e i) t),
        a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.stereoInv ∘ parallelCurve T (e i)) t (1 : ℝ)⟩} ∧
    (framedCable T m).framing = {v | ∃ i t, v = T.toSphere.parallelField
      (Lasagna.copyRadius (e i).2) Complex.I (e i).1 (parallelSign (e i).2 * t)} := by
  have h (i) : (Fintype.equivFin (Parallel m)).symm (e.trans (Fintype.equivFin _) i) = e i :=
    Equiv.symm_apply_apply _ _
  constructor
  · ext v
    refine (e.trans (Fintype.equivFin _)).surjective.exists.trans (exists_congr fun i => ?_)
    rw [← h i]
    rfl
  · ext v
    refine (e.trans (Fintype.equivFin _)).surjective.exists.trans (exists_congr fun i => ?_)
    rw [h i]

end Checks
