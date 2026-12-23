/-
A nonzero vector in a nonzero degree of the graded state space of a sphere.
-/
import Canon.CGP.GradedStateSpace
import Canon.Lemmas.CGP.Keychain.Model
import Canon.Lemmas.CGP.VectorNonzero

/-!
# A nonzero degree of a graded state space

If a degree shift of a filling has a gluing with a nonzero value of `Z`, the vector of the
filling is not zero: the map of a degree shift is linear and carries the one vector to the other.
For the keychain this makes the part of degree `m` of `𝕍(S)` nontrivial, for `S` the mirror of
`Ŝ_{-m}`.

## Main results

* `CGP.StateSpace.of_ne_zero_of_isGluing_degreeShift`: the criterion.
* `CGP.Keychain.nontrivial_gradedStateSpace_of_isGluing`: the degree `m` of the mirror sphere.
-/

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- The vector of a degree shift of a filling is the image of the vector of the filling under
the linear map of the shift. -/
theorem StateSpace.degreeMap_of {S E : DecoratedSurface r} [IsEmpty E.surface.carrier]
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (W : DecoratedCobordism E S) :
    StateSpace.degreeMap S φ (StateSpace.of W) = StateSpace.of (W.degreeShift φ) :=
  congrArg Submodule.Quotient.mk (Finsupp.mapDomain_single (f := Filling.degreeShift φ)
    (a := (⟨⟨E, inferInstance⟩, W⟩ : Filling S)) (b := (1 : ℂ)))

/-- If some gluing of a degree shift of `W` has a nonzero value of `Z`, the vector of `W` is not
zero. -/
theorem StateSpace.of_ne_zero_of_isGluing_degreeShift {S E E' : DecoratedSurface r}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] {W : DecoratedCobordism E S}
    {φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {N : DecoratedCobordism S E'} {X : DecoratedCobordism E E'}
    (hX : (W.degreeShift φ).IsGluing N X) {v : ℂ} (hv : X.IsValue v) (hv0 : v ≠ 0) :
    StateSpace.of W ≠ 0 := by
  intro h
  refine StateSpace.mk_ne_zero_of_isGluing hX hv hv0 ?_
  rw [← StateSpace.degreeMap_of, h, map_zero]

namespace Keychain

/-- A gluing with a nonzero value of a degree shift of a filling of the mirror of `Ŝ_{-m}` and
`Ŝ_{-m}` makes the part of degree `m` of the graded state space of the mirror nontrivial. -/
theorem nontrivial_gradedStateSpace_of_isGluing (hr : Odd r) (m : ℤ) {E E' : DecoratedSurface r}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    {W : DecoratedCobordism E (surface hr (-m))}
    {φ : Fin (surface hr (-m)).numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {N : DecoratedCobordism (surface hr (-m)) E'} {X : DecoratedCobordism E E'}
    (hX : (W.degreeShift φ).IsGluing N X) {v : ℂ} (hv : X.IsValue v) (hv0 : v ≠ 0) :
    Nontrivial (GradedStateSpace (mirrorSphere hr (-m)) m) :=
  nontrivial_of_ne (α := StateSpace r (surface hr (-m))) (StateSpace.of W) 0
    (StateSpace.of_ne_zero_of_isGluing_degreeShift hX hv hv0)

end Keychain

end CGP
