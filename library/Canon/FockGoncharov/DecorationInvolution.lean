import Canon.FockGoncharov.Atlas
import Canon.Lemmas.FockGoncharov.HoleRescaling

/-!
# The involutions of the holes on the `A`-space

The group `(ℤ/2ℤ)ⁿ`, `n` the number of holes of an open surface, acts on the moduli space of
twisted decorated `SL₂`-local systems by rescaling the decoration at a hole by the horocycle
length of the hole. These are birational maps, so each is an automorphism of the field of
rational functions, which is the field of rational functions in the coordinates of a trivalent
ribbon graph of the surface.

## Main definitions

* `FockGoncharov.decorationInvolution`: the action of the involutions of the holes on the field
  of rational functions of the `A`-space.
-/

namespace FockGoncharov

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The substitution of the coordinates rescaled at the holes of `σ` for the coordinates, in the
field of rational functions. It is defined because the rescaled coordinates are algebraically
independent. -/
noncomputable def rescaleSubst (σ : Finset Γ.Hole) :
    FractionRing (MvPolynomial E ℤ) →+* FractionRing (MvPolynomial E ℤ) :=
  IsFractionRing.lift (A := MvPolynomial E ℤ)
    (g := (MvPolynomial.aeval (twist Γ σ coord)).toRingHom) (algebraicIndependent_twist_coord Γ σ)

/-- The substitution takes each coordinate to the rescaled coordinate. -/
theorem rescaleSubst_coord (σ : Finset Γ.Hole) (e : E) :
    rescaleSubst Γ σ (coord e) = twist Γ σ coord e := by
  simp [rescaleSubst, coord, IsFractionRing.lift_algebraMap]

/-- The substitution is its own inverse. -/
theorem rescaleSubst_comp_self (σ : Finset Γ.Hole) :
    (rescaleSubst Γ σ).comp (rescaleSubst Γ σ) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial E ℤ))
    (MvPolynomial.ringHom_ext (fun n => by simp) fun e => ?_)
  show rescaleSubst Γ σ (rescaleSubst Γ σ (coord e)) = coord e
  rw [rescaleSubst_coord, map_twist, funext (rescaleSubst_coord Γ σ),
    twist_twist_self Γ σ coord (horocycleLength_coord_ne Γ)]

/-- The involutions `σ_p` of the `A`-space, the moduli space of twisted decorated `SL₂`-local
systems on the surface of the trivalent ribbon graph `Γ`, and their composites: the action of
`(ℤ/2ℤ)ⁿ`, `n` the number of holes, read on the field of rational functions of that space, the
rational functions in the edge coordinates of the chart of `Γ`.

An element of the group is the set `σ` of the holes at which it is not trivial. Its birational
involution multiplies the decoration at each hole `p` of `σ` by the horocycle length `α(p)` and
leaves the other decorations and the local system as they are; `decorationInvolution Γ σ f` is the
composite of the function `f` with this involution. So `decorationInvolution Γ σ` takes the
coordinate of an edge to that coordinate times `α(p)` for each of the two sides of the edge at
which a hole `p` of `σ` lies.

See more: fock-goncharov-moduli-local-systems p.196
Convention: the involutions of the A-space, not of the X-space; a group element is the set of holes where it is not trivial; a birational involution is given by the field automorphism f to f∘σ, determined by the coordinates of Γ: the coordinate of an edge gets the factor α(p) once for each side at which p lies. -/
noncomputable def decorationInvolution (σ : Finset Γ.Hole) :
    FractionRing (MvPolynomial E ℤ) ≃+* FractionRing (MvPolynomial E ℤ) :=
  RingEquiv.ofRingHom (rescaleSubst Γ σ) (rescaleSubst Γ σ) (rescaleSubst_comp_self Γ σ)
    (rescaleSubst_comp_self Γ σ)

end FockGoncharov
