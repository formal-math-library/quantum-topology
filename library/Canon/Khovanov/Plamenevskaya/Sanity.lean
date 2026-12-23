/-
Tests for Plamenevskaya's element of a closed braid.
-/
import Canon.Khovanov.Plamenevskaya
import Canon.Lemmas.Khovanov.Transverse.OrientedCycle

/-!
# Tests for Plamenevskaya's element

It is a non-zero cycle, it is supported on one enhanced state, whose smoothing is the 0-smoothing
at generators and the 1-smoothing at inverses, with `n` circles all labelled `x`, and its
bidegree is `(0, writhe - n)`.
-/

namespace KhovanovB.PlamenevskayaSanity

open Diagram

universe u

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- Value. The smoothing is `0` at a generator and `1` at an inverse of a generator, and every
circle carries `x`. -/
theorem plamenevskayaState_eq (j : Fin w.length) :
    (plamenevskayaState w).state j = !(w.get j).2 ∧
      ∀ C, (plamenevskayaState w).label C = true :=
  ⟨congrFun (seifertResolution_closureDiagram w) j, fun _ => rfl⟩

/-- Value. The smoothing has `n` circles, one for each strand. -/
theorem numCircles_plamenevskayaState :
    (Braid.closureDiagram w).numCircles (plamenevskayaState w).state = n :=
  numCircles_seifertResolution_closureDiagram w

/-- Value. The element is `1` on this state and `0` on every other. -/
theorem plamenevskayaChain_apply (R : Type u) [CommRing R]
    (x : EnhancedState (Braid.closureDiagram w)) :
    plamenevskayaChain R w x =
      if x.state = (plamenevskayaState w).state ∧ (∀ C, x.label C = true) then 1 else 0 := by
  by_cases h : x = plamenevskayaState w
  · subst h
    rw [plamenevskayaChain, Pi.single_eq_same, if_pos ⟨rfl, fun _ => rfl⟩]
  · rw [plamenevskayaChain, Pi.single_eq_of_ne h, if_neg]
    rintro ⟨hs, hl⟩
    apply h
    obtain ⟨s, l⟩ := x
    simp only at hs
    subst hs
    exact congrArg (EnhancedState.mk _) (funext hl)

/-- Property. It is a cycle. -/
theorem differential_plamenevskayaChain (R : Type u) [CommRing R] :
    differential R (Braid.closureDiagram w) (plamenevskayaChain R w) = 0 :=
  differential_single_allX_seifertResolution R (Braid.closureDiagram w).isPlanar _

/-- Property. Its bidegree is `(0, writhe - n)`. -/
theorem plamenevskayaChain_mem_shiftedCycles (R : Type u) [CommRing R] :
    plamenevskayaChain R w ∈ shiftedCycles R (Braid.closureDiagram w) (Braid.closureOrientation w)
      0 ((Braid.closureDiagram w).writhe (Braid.closureOrientation w) - n) := by
  refine Submodule.mem_inf.2 ⟨differential_plamenevskayaChain w R, ?_⟩
  refine single_allX_mem_bracketPiece R _ (zero_add _) ?_
  rw [numCircles_seifertResolution_closureDiagram, LinkPoly.writhe_eq_sub]
  ring

/-- Property. It is not zero. -/
theorem plamenevskayaChain_ne_zero : plamenevskayaChain ℤ w ≠ 0 := fun h => by
  have := congrFun h (plamenevskayaState w)
  simp [plamenevskayaChain] at this

/-- Example, the trefoil. For `σ₁³` on two strands all crossings have the 0-smoothing and the
bidegree is `(0, 1)`. -/
theorem plamenevskayaChain_trefoil :
    plamenevskayaChain ℤ (n := 2) [(0, true), (0, true), (0, true)] ∈
      shiftedCycles ℤ (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)])
        (Braid.closureOrientation _) 0 1 := by
  have h := plamenevskayaChain_mem_shiftedCycles (n := 2) [(0, true), (0, true), (0, true)] ℤ
  have hw : (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)]).writhe
      (Braid.closureOrientation _) - ((2 : ℕ) : ℤ) = 1 := by decide
  rwa [hw] at h

/-- Example, a negative crossing. For `σ₁⁻¹` on two strands the element is `1` at the
1-smoothing with `x` on both circles; it is `0` at that smoothing with `v₊` on both circles and
at the 0-smoothing with `x` on its circle. -/
theorem plamenevskayaChain_inverse :
    plamenevskayaChain ℤ (n := 2) [(0, false)] ⟨fun _ => true, fun _ => true⟩ = 1 ∧
      plamenevskayaChain ℤ (n := 2) [(0, false)] ⟨fun _ => true, fun _ => false⟩ = 0 ∧
      plamenevskayaChain ℤ (n := 2) [(0, false)] ⟨fun _ => false, fun _ => true⟩ = 0 := by
  simp only [plamenevskayaChain, Pi.single_apply]
  decide +kernel

/-- Non-example. With `v₊` on the two circles of the oriented resolution of `σ₁` the chain is no
cycle. -/
theorem not_cycle_allOne :
    differential ℤ (Braid.closureDiagram (n := 2) [(0, true)])
      (Pi.single ⟨(Braid.closureDiagram (n := 2) [(0, true)]).seifertResolution
        (Braid.closureOrientation _), fun _ => false⟩ 1) ≠ 0 := by
  intro h
  have hy := congrFun h ⟨fun _ => true, fun _ => false⟩
  rw [differential_apply, Pi.zero_apply, Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
    (fun z _ hz => by rw [Pi.single_eq_of_ne hz, zero_mul]), Pi.single_eq_same, one_mul] at hy
  revert hy
  decide +kernel

end KhovanovB.PlamenevskayaSanity
