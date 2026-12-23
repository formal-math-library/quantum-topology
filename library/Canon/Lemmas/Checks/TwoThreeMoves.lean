/-
Performing 2–3 moves on ideal triangulations.
-/
import Canon.Lemmas.SpineCalculus.Moves.TwoThreeForward

/-!
# Where 2–3 moves can be performed

When two different tetrahedra of an oriented ideal triangulation have a common face, they form a
bipyramid, and a 2–3 move divides it into three tetrahedra.  The result is again an oriented ideal
triangulation of the same space.

## Main results

* `Checks.exists_bipyramid`: two distinct tetrahedra that share a face form a bipyramid.
* `Checks.exists_twoThreeMove`: the move on two such tetrahedra.
-/

open Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace Checks

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Two distinct tetrahedra of an oriented ideal triangulation that share a face are the two halves
of a bipyramid on that face. -/
theorem exists_bipyramid (hT : T.IsOrientedIdeal) {t : T.Tet} {a : Fin 4}
    (h : (T.neighbourSide t a).1 ≠ t) :
    ∃ B : SpineCalculus.Bipyramid T, B.tet = ![t, (T.neighbourSide t a).1] := by
  obtain ⟨π, hπa, hπ⟩ : ∃ π : Perm (Fin 4), π a = 0 ∧ Perm.sign π = 1 := by
    have key : ∀ a : Fin 4, ∃ π : Perm (Fin 4), π a = 0 ∧ Perm.sign π = 1 := by decide +kernel
    exact key a
  refine ⟨{ tet := ![t, (T.neighbourSide t a).1]
            tet_injective := ?_
            order := ![π, Equiv.addRight (-1) * π * (T.gluingPerm t a)⁻¹]
            sign_order := ?_
            glue := ?_ }, rfl⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [h.symm]
  · intro j
    fin_cases j
    · exact hπ
    · simp [show Perm.sign (Equiv.addRight (-1 : Fin 4)) = -1 by decide +kernel, hπ,
        hT.sign_gluingPerm]
  · intro b hb
    have h0 : ∀ i : Fin 4, (missedOld 0).succAbove i = 0 → i = 0 := by decide
    obtain rfl : b = a := π.injective ((h0 _ hb).trans hπa.symm)
    refine ⟨rfl, fun v hv => ?_⟩
    have h1 : ∀ i : Fin 4, i ≠ 0 →
        (missedOld 1).succAbove (Equiv.addRight (-1) i) = (missedOld 0).succAbove i := by
      decide +kernel
    simpa [Perm.mul_apply] using h1 (π v) fun e => hv (π.injective (e.trans hπa.symm))

/-- **The 2–3 move at a face between two different tetrahedra**: it exists, and it leads to an
oriented ideal triangulation of the same space. -/
theorem exists_twoThreeMove (hT : T.IsOrientedIdeal) {t : T.Tet} {a : Fin 4}
    (h : (T.neighbourSide t a).1 ≠ t) :
    ∃ (T' : GluedTetrahedra M) (m : TwoThreeMove T T'),
      T'.IsOrientedIdeal ∧ m.oldTet = ![t, (T.neighbourSide t a).1] := by
  obtain ⟨B, hB⟩ := exists_bipyramid hT h
  exact ⟨B.subdivide hT.1, B.twoThreeMove hT.1, B.isOrientedIdeal_subdivide hT, hB⟩

end Checks
