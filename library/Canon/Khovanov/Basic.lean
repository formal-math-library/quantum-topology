/-
Enhanced states of a link diagram and the matrix of the Khovanov differential.
-/
import Canon.Diagram.Circle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Enhanced states and the Khovanov differential

The chain groups of Khovanov's complex of a link diagram are free on the *enhanced states* of the
diagram: a state (a choice of smoothing at every crossing) together with a label `1` or `x` on
every circle of the smoothed diagram.  The chains are bigraded by the height and the degree of the
enhanced states, and the differential is given by an explicit integer matrix on enhanced states.

## Main definitions

* `KhovanovB.EnhancedState D`: the enhanced states of the diagram `D`, with their `height` and
  `qDegree`;
* `KhovanovB.bracketPiece R D i j`: the chains of height `i` and degree `j`;
* `KhovanovB.cubeIncidence m Δ D`: the matrix of the differential of the cube of smoothings of `D`
  built from structure constants `m` and `Δ`;
* `KhovanovB.differentialCoeff D x y`: the coefficient with which `x` occurs in the Khovanov
  differential of `y`; `KhovanovB.incidence D` is the same matrix acting on rows.
-/

namespace KhovanovB

open Diagram

universe u

/-- An enhanced state of the diagram `D`: a state `state` (the crossings sent to `true` get the
1-smoothing, the others the 0-smoothing) together with a label on every circle of the smoothing.
The enhanced states index the standard basis of the Khovanov chain groups.

See more: bar-natan-khovanov-2002 p.4
See more: bar-natan-khovanov-2002 p.11
Convention: the label `true` stands for `x = v₋` (of degree `-1`) and `false` for `1 = v₊` (of degree `+1`). -/
structure EnhancedState (D : PD) where
  /-- The state: which crossings carry the 1-smoothing. -/
  state : D.State
  /-- The label of each circle of the smoothing: `true` is `x`, `false` is `1`. -/
  label : D.Circle state → Bool

namespace EnhancedState

variable {D : PD}

/-- Enhanced states as pairs. -/
def equivSigma (D : PD) : EnhancedState D ≃ Σ s : D.State, (D.Circle s → Bool) where
  toFun x := ⟨x.state, x.label⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two enhanced states are equal when their states are equal and their labels agree on the
circles through every dart and on the components without crossings. -/
theorem eq_iff_label (x y : EnhancedState D) :
    x = y ↔ x.state = y.state ∧
      (∀ d : D.Dart, x.label (D.dartCircle x.state d) = y.label (D.dartCircle y.state d)) ∧
      ∀ l : Fin D.loops, x.label (D.loopCircle x.state l) = y.label (D.loopCircle y.state l) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨s, f⟩ := x
    obtain ⟨t, g⟩ := y
    rintro ⟨hst, h1, h2⟩
    have hst' : s = t := hst
    subst hst'
    have hfg : f = g := by
      funext C
      rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
      · exact h1 d
      · exact h2 l
    rw [hfg]

instance : DecidableEq (EnhancedState D) := fun x y =>
  decidable_of_iff _ (eq_iff_label x y).symm

instance : Fintype (EnhancedState D) := Fintype.ofEquiv _ (equivSigma D).symm

/-- The height of an enhanced state: the number of crossings that carry the 1-smoothing. -/
def height (x : EnhancedState D) : ℤ :=
  (Finset.univ.filter fun c => x.state c = true).card

/-- The degree of an enhanced state: the number of circles labelled `1`, minus the number of
circles labelled `x`, plus the height. -/
def qDegree (x : EnhancedState D) : ℤ :=
  (Finset.univ.filter fun C => x.label C = false).card -
    (Finset.univ.filter fun C => x.label C = true).card + x.height

end EnhancedState

/-- The chains of height `i` and degree `j` of the Khovanov bracket of `D`: the part of degree `j`
of the chain group of height `i`, as the submodule of the functions on enhanced states that vanish
away from the enhanced states of height `i` and degree `j`.

See more: bar-natan-khovanov-2002 p.4 -/
def bracketPiece (R : Type u) [CommRing R] (D : PD) (i j : ℤ) :
    Submodule R (EnhancedState D → R) where
  carrier := {f | ∀ x, f x ≠ 0 → x.height = i ∧ x.qDegree = j}
  add_mem' := by
    intro f g hf hg x hx
    by_cases h : f x = 0
    · exact hg x (by simpa [h] using hx)
    · exact hf x h
  zero_mem' := by
    intro x hx
    exact absurd rfl hx
  smul_mem' := by
    intro r f hf x hx
    exact hf x (fun h => hx (by simp [h]))

/-- The structure constants of the multiplication `m` in the basis `1`, `x` (`false`, `true`):
`mulCoeff a b c` is the coefficient of `c` in the product of `a` and `b`, so that `1 · 1 = 1`,
`1 · x = x · 1 = x` and `x · x = 0`. -/
def mulCoeff (a b c : Bool) : ℤ :=
  if (a, b, c) = (false, false, false) ∨ (a, b, c) = (false, true, true) ∨
      (a, b, c) = (true, false, true) then 1 else 0

/-- The structure constants of the comultiplication `Δ` in the basis `1`, `x` (`false`, `true`):
`comulCoeff a b c` is the coefficient of `b ⊗ c` in `Δ a`, so that `Δ 1 = 1 ⊗ x + x ⊗ 1` and
`Δ x = x ⊗ x`. -/
def comulCoeff (a b c : Bool) : ℤ :=
  if (a, b, c) = (false, false, true) ∨ (a, b, c) = (false, true, false) ∨
      (a, b, c) = (true, true, true) then 1 else 0

/-- The sign of the edge of the cube that starts at the state `s` and changes the crossing `c`:
`-1` to the number of crossings before `c` that carry the 1-smoothing in `s`. -/
def edgeSign {D : PD} (s : D.State) (c : D.Crossing) : ℤ :=
  (-1) ^ (Finset.univ.filter fun k => k < c ∧ s k = true).card

/-- The matrix, on enhanced states, of the maps of the edges of the cube that change the crossing
`c` from the 0-smoothing to the 1-smoothing, without signs, for structure constants `m` and `Δ`:
the entry at `x`, `y` is the coefficient of `y` in the image of `x`.  It vanishes unless the state
of `y` is the state of `x` with `c` changed from the 0-smoothing to the 1-smoothing and the labels
of the circles that do not pass through `c` agree.  The two arcs of a smoothing at `c` pass
through the darts `(c, 0)` and `(c, 2)`.  If they lie on two circles of `x` and on one circle of
`y`, the entry is the structure constant of `m`; if they lie on one circle of `x` and on two
circles of `y`, it is the structure constant of `Δ`; in the remaining case, which does not occur
for a link diagram, it is zero. -/
def edgeIncidence (m Δ : Bool → Bool → Bool → ℤ) (D : PD) (c : D.Crossing)
    (x y : EnhancedState D) : ℤ :=
  if x.state c = false ∧ y.state = Function.update x.state c true ∧
      (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) →
        D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2) →
        y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
      ∀ l : Fin D.loops,
        y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l) then
    if D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
        D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2) then
      m (x.label (D.dartCircle x.state (c, 0))) (x.label (D.dartCircle x.state (c, 2)))
        (y.label (D.dartCircle y.state (c, 0)))
    else if D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) ∧
        D.dartCircle y.state (c, 0) ≠ D.dartCircle y.state (c, 2) then
      Δ (x.label (D.dartCircle x.state (c, 0))) (y.label (D.dartCircle y.state (c, 0)))
        (y.label (D.dartCircle y.state (c, 2)))
    else 0
  else 0

/-- The matrix, on enhanced states, of the differential of the cube of smoothings built from the
structure constants `m` and `Δ`: the entry at `x`, `y` is the coefficient of `y` in the image of
`x`, the sum over the crossings `c` of the entries of the edge maps at `c` with the signs of the
edges. -/
def cubeIncidence (m Δ : Bool → Bool → Bool → ℤ) (D : PD) (x y : EnhancedState D) : ℤ :=
  ∑ c : D.Crossing, edgeSign x.state c * edgeIncidence m Δ D c x y

/-- The matrix of the Khovanov differential acting on rows: `incidence D x y` is the coefficient
of `y` in the differential of `x`, the entry of the cube of smoothings built from the
multiplication `m` and the comultiplication `Δ`. -/
def incidence (D : PD) (x y : EnhancedState D) : ℤ :=
  cubeIncidence mulCoeff comulCoeff D x y

/-- The coefficients of the Khovanov differential on enhanced states: `differentialCoeff D x y`
is the coefficient with which `x` occurs in the differential of `y`.  Along an edge of the cube
that merges two circles it is given by the multiplication `m`, along an edge that splits a circle
by the comultiplication `Δ`, with the sign of the edge.

See more: bar-natan-khovanov-2002 p.7
Convention: `differentialCoeff D x y` is the coefficient of `x` in the differential of `y`; the edge changing `c` has sign `-1` to the number of 1-smoothed crossings before `c`; an edge that neither merges two circles nor splits one gets zero, a case that does not occur in a link diagram. -/
def differentialCoeff (D : PD) (x y : EnhancedState D) : ℤ :=
  incidence D y x

end KhovanovB
