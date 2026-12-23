/-
Tests for `Canon.ChordDiagram.DeframeWeight`: the deframing operator on weight systems.
-/
import Canon.ChordDiagram.DeframeWeight
import Canon.Lemmas.ChordDiagram.DeframeWeight
import Canon.ChordDiagram.Deframing.Sanity
import Canon.Lemmas.ChordDiagram.DegreeSmall

/-!
# Tests for the deframing operator on weight systems

* The linear extension of a weight system takes the values of the weight system on the diagrams
  of its order and vanishes on the diagrams of other orders.
* The formula of the source: `p*(w)(D) = ∑ w((-Θ) ^ (n - |J|) · D_J)`, and the duality with the
  deframing operator `p` of chord diagrams.
* Values: in order `0` the operator is the identity, in order `1` it is zero, and in order `2`
  the deframed weight system takes the value `w(X) - w(Θ²)` on the diagram `X` of two crossing
  chords and zero on the diagram `Θ²` of two chords side by side; the weight system that is one
  on both diagrams of order `2` is sent to zero.
* The properties stated in the source: a deframed weight system vanishes on the diagrams with an
  isolated chord, the operator is a projector, it fixes the unframed weight systems, and its
  image consists of them.
-/

namespace ChordDiagram

namespace DeframeWeightSanity

open Finset

variable (R : Type*) [CommRing R] (n : ℕ)

/-! ### The linear extension of a weight system -/

/-- The linear extension of a weight system of order `n` takes the value of the weight system at
the class of a chord diagram with `n` chords. -/
theorem extend_of_order_eq (w : weightSystem R n) (D : {D : OnCircles 1 // D.order = n}) :
    weightSystem.extend R n w (Space.of R D.1) = w.1 D :=
  weightSystem.extend_of_order_eq R n w D

/-- The linear extension of a weight system of order `n` vanishes at the class of a chord diagram
with another number of chords. -/
theorem extend_of_order_ne (w : weightSystem R n) {D : OnCircles 1} (h : D.order ≠ n) :
    weightSystem.extend R n w (Space.of R D) = 0 := by
  rw [weightSystem.extend_of, extendByZero, dif_neg h]

/-! ### The formula -/

/-- The formula of the source. Let `D` be the diagram with the Gauss code `u`, with `n` chords.
The deframed weight system takes at `D` the value `∑ w((-Θ) ^ (n - |J|) · D_J)`, the sum over
all sets `J` of chords of `D`, where `Θ` is the diagram with one chord and `D_J` is the diagram
with the code `u` in which only the letters of `J` are left. -/
theorem deframeWeightSystem_apply_mk (w : weightSystem R n) {u : Fin 1 → List ℕ} (hu : IsCode u)
    (h : (OnCircles.mk u hu).order = n) :
    (deframeWeightSystem R n w).1 ⟨OnCircles.mk u hu, h⟩
      = ∑ J ∈ (u 0).toFinset.powerset, weightSystem.extend R n w
          ((-Space.of R (OnCircles.mk ![[0, 0]] (by decide))) ^ ((u 0).toFinset.card - J.card)
            * Space.of R (OnCircles.mk (fun _ : Fin 1 => (u 0).filter (· ∈ J)) (hu.filter _))) := by
  rw [deframeWeightSystem_apply, DeframingSanity.deframe_of_mk_eq_sum R hu, map_sum]

/-- The operator is dual to the deframing projector `p` of chord diagrams: the linear extension
of the deframed weight system is the linear extension of the weight system composed with `p`. -/
theorem extend_deframeWeightSystem (w : weightSystem R n) (x : Space R 1) :
    weightSystem.extend R n (deframeWeightSystem R n w) x
      = weightSystem.extend R n w (deframingProjector R x) := by
  rw [weightSystem.extend_deframeWeightSystem, deframingProjector_eq_deframe]
  rfl

/-! ### Values -/

/-- In order zero the operator is the identity: the diagram without chords is fixed by `p`. -/
theorem deframeWeightSystem_zero (w : weightSystem R 0) : deframeWeightSystem R 0 w = w := by
  refine deframeWeightSystem_eq_self R 0 w ⟨w.2, fun D h => ?_⟩
  have hD := (OnCircles.order_eq_zero_iff D.1).1 D.2
  rw [hD] at h
  exact absurd h (by decide)

/-- In order one the operator is zero: the diagram `Θ` with one chord is killed by `p`. -/
theorem deframeWeightSystem_one (w : weightSystem R 1) : deframeWeightSystem R 1 w = 0 := by
  refine Subtype.ext (funext fun D => ?_)
  have hD := (OnCircles.order_eq_one_iff D.1).1 D.2
  exact deframeWeightSystem_apply_eq_zero R 1 w D (by rw [hD]; decide)

/-- In order two the deframed weight system takes at the diagram `X` of two crossing chords the
value `w(X) - w(Θ²)`, where `Θ²` is the diagram of two chords side by side. -/
theorem deframeWeightSystem_two_cross (w : weightSystem R 2) :
    (deframeWeightSystem R 2 w).1 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩
      = w.1 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩
        - w.1 ⟨OnCircles.mk ![[0, 0, 1, 1]] (by decide), by decide⟩ := by
  rw [deframeWeightSystem_apply, DeframingSanity.deframe_cross R, map_sub,
    weightSystem.extend_of_order_eq R 2 w ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩,
    weightSystem.extend_of_order_eq R 2 w ⟨OnCircles.mk ![[0, 0, 1, 1]] (by decide), by decide⟩]

/-- In order two the deframed weight system vanishes at the diagram of two chords side by side. -/
theorem deframeWeightSystem_two_parallel (w : weightSystem R 2) :
    (deframeWeightSystem R 2 w).1 ⟨OnCircles.mk ![[0, 0, 1, 1]] (by decide), by decide⟩ = 0 :=
  deframeWeightSystem_apply_eq_zero R 2 w _ (by decide)

/-- The weight system that is one on both diagrams of order two is sent to zero at the diagram
of two crossing chords, so the operator is not the identity. -/
theorem deframeWeightSystem_two_one_cross :
    (deframeWeightSystem R 2 ⟨fun _ => 1, one_mem_weightSystem R 2⟩).1
      ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩ = 0 := by
  rw [deframeWeightSystem_two_cross, sub_self]

/-! ### The projector onto the unframed weight systems -/

/-- A deframed weight system vanishes on every chord diagram with an isolated chord. -/
theorem deframeWeightSystem_apply_eq_zero_of_hasIsolatedChord (w : weightSystem R n)
    (D : {D : OnCircles 1 // D.order = n}) (h : D.1.HasIsolatedChord) :
    (deframeWeightSystem R n w).1 D = 0 :=
  deframeWeightSystem_apply_eq_zero R n w D h

/-- The operator is a projector. -/
theorem deframeWeightSystem_deframeWeightSystem (w : weightSystem R n) :
    deframeWeightSystem R n (deframeWeightSystem R n w) = deframeWeightSystem R n w :=
  ChordDiagram.deframeWeightSystem_deframeWeightSystem R n w

/-- The operator fixes the unframed weight systems. -/
theorem deframeWeightSystem_eq_self_of_mem_unframedWeightSystem (w : weightSystem R n)
    (hw : w.1 ∈ unframedWeightSystem R n) : deframeWeightSystem R n w = w :=
  deframeWeightSystem_eq_self R n w hw

/-- The image of the operator consists of the unframed weight systems. -/
theorem mem_range_deframeWeightSystem_iff (w : weightSystem R n) :
    w ∈ LinearMap.range (deframeWeightSystem R n) ↔ w.1 ∈ unframedWeightSystem R n := by
  constructor
  · rintro ⟨v, rfl⟩
    exact deframeWeightSystem_mem_unframedWeightSystem R n v
  · intro hw
    exact ⟨w, deframeWeightSystem_eq_self R n w hw⟩

end DeframeWeightSanity

end ChordDiagram
