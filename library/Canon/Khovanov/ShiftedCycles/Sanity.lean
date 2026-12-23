/-
Tests for the cycles of the shifted Khovanov complex.
-/
import Canon.Khovanov.ShiftedCycles
import Canon.Lemmas.Khovanov.Transverse.OrientedCycle

/-!
# Tests for `KhovanovB.shiftedCycles`

The cycles of bidegree `(i, j)` are the cycles supported on enhanced states with
`|s| - n₋ = i` and `(#v₊ - #v₋ + |s|) + n₊ - 2 n₋ = j`; at the one-crossing diagrams of the two
kinked closed braids the bidegree is computed.
-/

namespace KhovanovB.ShiftedCyclesSanity

open Diagram

universe u

variable (R : Type u) [CommRing R] (D : PD) (o : D.Orientation) (i j : ℤ)

/-- Value. The cycles of bidegree `(i, j)` are the cycles on the enhanced states of shifted
height `i` and shifted degree `j`. -/
theorem mem_shiftedCycles_iff (z : EnhancedState D → R) :
    z ∈ shiftedCycles R D o i j ↔ differential R D z = 0 ∧ ∀ x, z x ≠ 0 →
      x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i ∧
      x.qDegree + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = j := by
  unfold shiftedCycles
  rw [Submodule.mem_inf, LinearMap.mem_ker]
  refine and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Value. For the closure of `σ₁` on two strands the element `x ⊗ x` of the oriented resolution
is a cycle of bidegree `(0, -1)`. -/
theorem mem_shiftedCycles_sigma :
    (Pi.single ⟨(Braid.closureDiagram (n := 2) [(0, true)]).seifertResolution
        (Braid.closureOrientation _), fun _ => true⟩ 1 :
      EnhancedState (Braid.closureDiagram (n := 2) [(0, true)]) → ℤ) ∈
      shiftedCycles ℤ (Braid.closureDiagram (n := 2) [(0, true)]) (Braid.closureOrientation _)
        0 (-1) := by
  refine Submodule.mem_inf.2 ⟨?_, single_allX_mem_bracketPiece ℤ _ ?_ ?_⟩
  · exact differential_single_allX_seifertResolution ℤ
      (Braid.closureDiagram (n := 2) [(0, true)]).isPlanar _
  · exact zero_add _
  · rw [numCircles_seifertResolution_closureDiagram]
    decide

/-- Non-example. The same cycle is not of bidegree `(0, 0)`. -/
theorem not_mem_shiftedCycles_sigma :
    (Pi.single ⟨(Braid.closureDiagram (n := 2) [(0, true)]).seifertResolution
        (Braid.closureOrientation _), fun _ => true⟩ 1 :
      EnhancedState (Braid.closureDiagram (n := 2) [(0, true)]) → ℤ) ∉
      shiftedCycles ℤ (Braid.closureDiagram (n := 2) [(0, true)]) (Braid.closureOrientation _)
        0 0 := by
  intro h
  have h1 := (Submodule.mem_inf.1 h).2 _ (by rw [Pi.single_eq_same]; exact one_ne_zero)
  have h2 := (Submodule.mem_inf.1 mem_shiftedCycles_sigma).2 _
    (by rw [Pi.single_eq_same]; exact one_ne_zero)
  linarith [h1.2, h2.2]

/-- Property. The boundary of a chain of bidegree `(i - 1, j)` is a cycle of bidegree `(i, j)`: the
differential squares to zero and raises the height by one. -/
theorem differential_mem_shiftedCycles (z : EnhancedState D → R)
    (hz : z ∈ bracketPiece R D
      (i - 1 + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)) :
    differential R D z ∈ shiftedCycles R D o i j := by
  refine Submodule.mem_inf.2 ⟨LinearMap.congr_fun
    (differential_comp_differential R D.isPlanar) z, ?_⟩
  have h := differential_mem_bracketPiece R D.isPlanar hz
  rwa [show i - 1 + ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ) + 1
      = i + ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ) by
    ring] at h

/-- Non-example. For the closure of `σ₁` some basis chain `1 ⊗ x` of bidegree `(0, 1)` is no
cycle, so not all chains of that bidegree count. -/
theorem exists_not_mem_shiftedCycles_sigma :
    ∃ x : EnhancedState (Braid.closureDiagram (n := 2) [(0, true)]),
      x.height = 0 ∧ x.qDegree = 0 ∧
        (Pi.single x 1 : EnhancedState (Braid.closureDiagram (n := 2) [(0, true)]) → ℤ) ∉
          shiftedCycles ℤ (Braid.closureDiagram (n := 2) [(0, true)]) (Braid.closureOrientation _)
            0 1 := by
  obtain ⟨x, hh, hq, y, hy⟩ : ∃ x : EnhancedState (Braid.closureDiagram (n := 2) [(0, true)]),
      x.height = 0 ∧ x.qDegree = 0 ∧
        ∃ y, incidence (Braid.closureDiagram (n := 2) [(0, true)]) x y ≠ 0 := by
    decide +kernel
  refine ⟨x, hh, hq, fun hz => hy ?_⟩
  have hval := congrFun (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hz).1) y
  simpa [differential_apply, Pi.single_apply] using hval

/-- Value. For the closure of `σ₁⁻¹` on two strands, one negative crossing, the element `x ⊗ x` of
the oriented resolution is a cycle of bidegree `(0, -3)`. -/
theorem mem_shiftedCycles_sigma_inverse :
    (Pi.single ⟨(Braid.closureDiagram (n := 2) [(0, false)]).seifertResolution
        (Braid.closureOrientation _), fun _ => true⟩ 1 :
      EnhancedState (Braid.closureDiagram (n := 2) [(0, false)]) → ℤ) ∈
      shiftedCycles ℤ (Braid.closureDiagram (n := 2) [(0, false)]) (Braid.closureOrientation _)
        0 (-3) := by
  refine Submodule.mem_inf.2 ⟨?_, single_allX_mem_bracketPiece ℤ _ ?_ ?_⟩
  · exact differential_single_allX_seifertResolution ℤ
      (Braid.closureDiagram (n := 2) [(0, false)]).isPlanar _
  · exact zero_add _
  · rw [numCircles_seifertResolution_closureDiagram]
    decide

/-- Non-example. For the closure of `σ₁⁻¹` the 0-smoothing is one circle, and its label `1` is
sent to `1 ⊗ x + x ⊗ 1` by the differential: it is a cycle of no bidegree. -/
theorem not_mem_shiftedCycles_sigma_inverse_zeroSmoothing : ∀ i j : ℤ,
    (Pi.single ⟨fun _ => false, fun _ => false⟩ 1 :
      EnhancedState (Braid.closureDiagram (n := 2) [(0, false)]) → ℤ) ∉
      shiftedCycles ℤ (Braid.closureDiagram (n := 2) [(0, false)]) (Braid.closureOrientation _)
        i j := by
  intro i j hz
  obtain ⟨y, hy⟩ : ∃ y, incidence (Braid.closureDiagram (n := 2) [(0, false)])
      ⟨fun _ => false, fun _ => false⟩ y ≠ 0 := by
    decide +kernel
  refine hy ?_
  have hval := congrFun (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hz).1) y
  simpa [differential_apply, Pi.single_apply] using hval

end KhovanovB.ShiftedCyclesSanity
