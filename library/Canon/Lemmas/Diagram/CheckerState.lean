import Canon.Lemmas.Khovanov.LadybugPlanar

/-!
# The checkerboard state of a planar code

A checkerboard colouring `χ` of the darts of a code `D : Diagram.PD` (constant around every face,
different at the two ends of every arc) gives a state, `Diagram.PD.checkerState D χ`: the state
whose circles are the boundaries of the faces of one colour.  The circles of the complementary
state (`Diagram.PD.compState`) bound the faces of the other colour, so the two states have
together as many circles as the dual state lemma allows, and the circle count in genus zero
(`StateCircles.IsSmoothingPair.numCircles_add_eq`) applies to every state.

Every state differs from the checkerboard state at a set `T` of crossings
(`Diagram.PD.checkerEquiv`), and its circles are counted on the graph whose vertices are the
circles of the checkerboard state and whose edges are the crossings: this is the Tait graph of
the code, of any planar code, alternating or not.

* `Diagram.PD.numCircles_checkerFlip`: the state that differs from the checkerboard state at the
  crossings of `T` has `|T| + 2 k - v` circles, where `v` is the number of circles of the
  checkerboard state and `k` the number of components of the graph with edge set `T`, the
  components of the code without crossings counted among them.
-/

namespace Diagram

namespace PD

open StateCircles

variable {D : PD}

/-- The state read off a two-colouring `χ` of the darts: a crossing gets the `B`-smoothing when
its dart `0` is an over dart of colour `false` or an under dart of colour `true`.  For a
checkerboard colouring this is the state whose smoothing joins each dart of colour `false` to
the next dart counterclockwise, and each dart of colour `true` to the next dart clockwise. -/
def checkerState (D : PD) (χ : D.Dart → Bool) : D.State := fun c => D.isOver (c, 0) != χ (c, 0)

/-- The complementary state: the other smoothing at every crossing. -/
def compState (D : PD) (s : D.State) : D.State := fun c => !s c

/-- The complementary state of the complementary state is the state. -/
theorem compState_compState (D : PD) (s : D.State) : D.compState (D.compState s) = s := by
  funext c
  simp [compState]

/-- The state that differs from the state of the colouring `χ` exactly at the crossings of
`T`. -/
def checkerFlip (D : PD) (χ : D.Dart → Bool) (T : Finset D.Crossing) : D.State :=
  fun c => D.checkerState χ c != decide (c ∈ T)

/-- The states of a code, as the sets of crossings at which they differ from the state of a
colouring. -/
def checkerEquiv (D : PD) (χ : D.Dart → Bool) : D.State ≃ Finset D.Crossing where
  toFun s := Finset.univ.filter fun c => s c ≠ D.checkerState χ c
  invFun := D.checkerFlip χ
  left_inv s := by
    funext c
    by_cases h : s c = D.checkerState χ c
    · simp [checkerFlip, h]
    · have h' : s c = !D.checkerState χ c := by
        revert h
        cases s c <;> cases D.checkerState χ c <;> simp
      simp [checkerFlip, h']
  right_inv T := by
    ext c
    rw [Finset.mem_filter]
    by_cases h : c ∈ T <;> cases hc : D.checkerState χ c <;> simp [h, hc, checkerFlip]

/-- The smoothing of the state that differs from the state of `χ` at the crossings of `T` uses
the smoothing of the complementary state at the crossings of `T` and the smoothing of the state
of `χ` elsewhere. -/
theorem smooth_checkerFlip (D : PD) (χ : D.Dart → Bool) (T : Finset D.Crossing) :
    D.smooth (D.checkerFlip χ T) =
      statePairing (D.smooth (D.compState (D.checkerState χ))) (D.smooth (D.checkerState χ))
        (Prod.fst : D.Dart → D.Crossing) T := by
  funext d
  unfold compState
  by_cases h : d.1 ∈ T <;> simp [statePairing, smooth, checkerFlip, h]

/-- The smoothing of the complementary state uses the `B`-smoothing at the crossings where the
state is `false` and the `A`-smoothing elsewhere. -/
theorem smooth_not_eq_statePairing (D : PD) (t : D.State) :
    (D.smooth (D.compState t)) = statePairing (D.smooth fun _ => true) (D.smooth fun _ => false)
      (Prod.fst : D.Dart → D.Crossing) (Finset.univ.filter fun c => t c = false) := by
  have e : (Finset.univ.filter fun c : D.Crossing => D.compState t c = false) =
      (Finset.univ.filter fun c => t c = false)ᶜ := by
    ext c
    simp [compState]
  rw [D.smooth_eq_statePairing (D.compState t), e, statePairing_compl]

/-- The smoothings of a state and of the complementary state form a smoothing pair. -/
theorem isSmoothingPair_not (D : PD) (t : D.State) :
    IsSmoothingPair D.edge (D.smooth (D.compState t)) (D.smooth t)
      (Prod.fst : D.Dart → D.Crossing) := by
  rw [D.smooth_eq_statePairing t, D.smooth_not_eq_statePairing t]
  exact D.isSmoothingPair.symm.resort _

/-- The smoothings of a state and of the complementary state join the darts into the connected
pieces of the code. -/
theorem connSetoid_smooth_not (D : PD) (t : D.State) :
    connSetoid D.edge (D.smooth (D.compState t)) (D.smooth t) =
      connSetoid D.edge (D.smooth fun _ => false) (D.smooth fun _ => true) := by
  rw [D.smooth_eq_statePairing t, D.smooth_not_eq_statePairing t, connSetoid_resort,
    connSetoid_comm]

/-- **Circles of a state on the Tait graph.**  Let `χ` be a checkerboard colouring of a code, `v`
the number of circles of its state, and `T` a set of crossings.  The state that differs from the
state of `χ` exactly at the crossings of `T` has `c` circles with `c + v = |T| + 2 k`, where `k`
counts the components of the graph on the circles of the state of `χ` with one edge for each
crossing of `T`, together with the components of the code that have no crossing. -/
theorem numCircles_checkerFlip {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (T : Finset D.Crossing) :
    D.numCircles (D.checkerFlip χ T) + D.numCircles (D.checkerState χ) =
      T.card + 2 * (StateCircles.numComponentsB D.edge (D.smooth (D.compState (D.checkerState χ)))
        (D.smooth (D.checkerState χ)) (Prod.fst : D.Dart → D.Crossing) T + D.loops) := by
  have hP := D.isSmoothingPair_not (D.checkerState χ)
  have hf := numFaces_eq_of_checkerboard h1 h2
  have hc := D.connSetoid_smooth_not (D.checkerState χ)
  have hg : StateCircles.numCircles D.edge (D.smooth (D.compState (D.checkerState χ))) +
      StateCircles.numCircles D.edge (D.smooth (D.checkerState χ)) =
      Fintype.card D.Crossing + 2 * Nat.card (Quotient (connSetoid D.edge
        (D.smooth (D.compState (D.checkerState χ))) (D.smooth (D.checkerState χ)))) := by
    rw [hc, D.card_connSetoid, Fintype.card_fin]
    have hp : D.numFaces = D.numCrossings + 2 * D.numPieces := D.isPlanar
    unfold checkerState compState
    beta_reduce
    omega
  have h := hP.numCircles_add_eq hg T
  rw [← D.smooth_checkerFlip χ T] at h
  rw [D.numCircles_eq, D.numCircles_eq]
  omega

end PD

end Diagram
