/-
The closure of a string link has the direction of its strands.
-/
import Canon.Lemmas.Aarhus.Closure.Exists
import Canon.Lemmas.Aarhus.Closure.Unique
import Canon.Lemmas.FurtherProofs.NonReversible.Knot
import Canon.Lemmas.Tangle.Closure.Existence

/-!
# The direction of a closure

A knot that is not isotopic to its reverse is the closure of a string link on one strand, and its
reverse is not.

* `TangleB.exists_not_closesTo_reverse`
-/

open Set
open scoped Manifold Real

namespace TangleB

open Aarhus.Closure

/-- **The direction is felt.** Some knot runs down the strand of a string link and returns in the
plane `y = 0` outside the box, and its reverse is no closure of this string link. -/
theorem exists_not_closesTo_reverse :
    ∃ (T : TangleB 1 0) (p : Fin 1 → ℝ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      T.IsStringLink p ∧ (∀ s ∈ Icc (0 : ℝ) 1, K 0 (π * s) = toSpace (T.arc 0 s)) ∧
      (∀ t ∈ Ioo π (2 * π), K 0 t 1 = 0 ∧
        ¬(K 0 t 0 ∈ Icc 0 T.width ∧ K 0 t 2 ∈ Icc 0 T.height)) ∧
      ¬ T.ClosesTo K.reverse := by
  obtain ⟨k, hk⟩ := FurtherProofs.NonReversible.exists_not_isotopic_reverse
  obtain ⟨S, -, hS⟩ := exists_isMorse_closesTo k
  obtain ⟨p, hp⟩ := hS.1
  obtain ⟨γ, δ, hN, hST, hi⟩ := exists_normal_of_closesTo hp hS
  have hT : hN.picture.tangle.IsStringLink p :=
    ⟨rfl, fun i => ⟨hN.picture.tangle_arc_zero i, hN.picture.tangle_arc_one i⟩⟩
  refine ⟨hN.picture.tangle, p, hN.picture.isLink.link, hT, fun s _ => ?_, fun t ht => ?_,
    fun h => hk ?_⟩
  · rw [hN.tangle_arc]
    rfl
  · exact hN.picture.outside 0 t (by simpa using ht)
  · have h1 := hi.trans (((hN.picture.closesTo hT (FixedEndIsotopic.refl _)).isotopicB h).trans
      hi.symm.reverse)
    exact h1.map _ Knot.contMDiff_stereoInv Knot.stereoInv_injective
      Knot.mfderiv_stereoInv_injective

end TangleB
