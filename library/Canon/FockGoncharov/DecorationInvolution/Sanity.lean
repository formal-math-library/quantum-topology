import Canon.FockGoncharov.DecorationInvolution
import Canon.FockGoncharov.PositiveSpace.Sanity

/-!
# Tests for the action of the involutions of the holes

The action takes a coordinate of the chart of the graph to the rescaled coordinate, and two
elements compose to their symmetric difference, so that the action is that of a product of
groups of order two. An element inverts the horocycle lengths of its holes and fixes the others;
it acts in the chart of every ribbon graph by the same rule, the rescaling at its holes; its
projection to the `X`-space is trivial; and on the punctured torus, on the dumbbell graph and on
the theta graph in the plane the rescaled coordinates have the expected values. The functions
of a positive atlas are moved among themselves: an element carries the charts of the ribbon
graphs and their images to charts of that family.
-/

namespace FockGoncharov

namespace DecorationInvolutionSanity

open TrivalentRibbonGraph RibbonGraphSanity FlipSanity AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The coordinate of an edge gets one factor for the hole on each of its two sides. -/
theorem decorationInvolution_coord_eq (σ : Finset Γ.Hole) (e : E) :
    decorationInvolution Γ σ (coord e) = coord e *
      (if Γ.hole (e, false) ∈ σ then horocycleLength Γ coord (Γ.hole (e, false)) else 1) *
      (if Γ.hole (e, true) ∈ σ then horocycleLength Γ coord (Γ.hole (e, true)) else 1) :=
  decorationInvolution_coord Γ σ e

/-- A coordinate of an edge with no hole of `σ` on either side is fixed. -/
theorem decorationInvolution_coord_of_notMem (σ : Finset Γ.Hole) (e : E)
    (h₁ : Γ.hole (e, false) ∉ σ)
    (h₂ : Γ.hole (e, true) ∉ σ) : decorationInvolution Γ σ (coord e) = coord e := by
  rw [decorationInvolution_coord_eq, if_neg h₁, if_neg h₂, mul_one, mul_one]

omit [Fintype E] [DecidableEq E] in
/-- Automorphisms of the field of rational functions agree once they agree on the variables. -/
theorem ringHom_eq_of_coord {f g : FractionRing (MvPolynomial E ℤ) →+*
    FractionRing (MvPolynomial E ℤ)} (h : ∀ e, f (coord e) = g (coord e)) : f = g :=
  IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial E ℤ))
    (MvPolynomial.ringHom_ext (fun n => by simp) h)

/-- The trivial element acts trivially. -/
theorem decorationInvolution_empty : decorationInvolution Γ ∅ = RingEquiv.refl _ := by
  refine RingEquiv.ext fun f => ?_
  refine RingHom.congr_fun (f := (decorationInvolution Γ ∅).toRingHom) (g := RingHom.id _) ?_ f
  refine ringHom_eq_of_coord fun e => ?_
  show decorationInvolution Γ ∅ (coord e) = coord e
  rw [decorationInvolution_coord, twist_empty]

/-- The action is a group action: the involutions commute and two elements compose to the
element nontrivial at the holes where exactly one of them is. -/
theorem decorationInvolution_decorationInvolution (σ τ : Finset Γ.Hole)
    (f : FractionRing (MvPolynomial E ℤ)) :
    decorationInvolution Γ σ (decorationInvolution Γ τ f) =
      decorationInvolution Γ (symmDiff σ τ) f := by
  refine RingHom.congr_fun
    (f := (decorationInvolution Γ σ).toRingHom.comp (decorationInvolution Γ τ).toRingHom)
    (g := (decorationInvolution Γ (symmDiff σ τ)).toRingHom) ?_ f
  refine ringHom_eq_of_coord fun e => ?_
  show decorationInvolution Γ σ (decorationInvolution Γ τ (coord e)) =
    decorationInvolution Γ (symmDiff σ τ) (coord e)
  rw [decorationInvolution_coord, decorationInvolution_coord]
  refine (map_twist Γ (decorationInvolution Γ σ).toRingHom τ coord e).trans ?_
  show twist Γ τ (fun e => decorationInvolution Γ σ (coord e)) e = _
  rw [funext (decorationInvolution_coord Γ σ),
    twist_twist Γ τ σ coord (horocycleLength_coord_ne_zero Γ),
    symmDiff_comm]

/-- Each element is an involution. -/
theorem decorationInvolution_self (σ : Finset Γ.Hole) (f : FractionRing (MvPolynomial E ℤ)) :
    decorationInvolution Γ σ (decorationInvolution Γ σ f) = f := by
  rw [decorationInvolution_decorationInvolution, symmDiff_self, Finset.bot_eq_empty,
    decorationInvolution_empty]
  rfl

/-- An element inverts the horocycle lengths of its holes and fixes those of the other holes. -/
theorem decorationInvolution_horocycleLength (σ : Finset Γ.Hole) (p : Γ.Hole) :
    decorationInvolution Γ σ (horocycleLength Γ coord p) =
      if p ∈ σ then (horocycleLength Γ coord p)⁻¹ else horocycleLength Γ coord p := by
  refine (map_horocycleLength Γ (decorationInvolution Γ σ).toRingHom coord p).trans ?_
  show horocycleLength Γ (fun e => decorationInvolution Γ σ (coord e)) p = _
  rw [funext (decorationInvolution_coord Γ σ)]
  exact horocycleLength_twist Γ σ coord (fun q _ => horocycleLength_coord_ne_zero Γ q) p

/-- The projection of the action to the `X`-space is trivial. -/
theorem decorationInvolution_toX (σ : Finset Γ.Hole) (e : E) :
    decorationInvolution Γ σ (toX Γ coord e) = toX Γ coord e := by
  have h : decorationInvolution Γ σ (toX Γ coord e) =
      toX Γ (fun e => decorationInvolution Γ σ (coord e)) e := by
    simp only [toX, map_div₀, map_mul]
  rw [h, funext (decorationInvolution_coord Γ σ),
    toX_twist Γ σ coord fun p _ => horocycleLength_coord_ne_zero Γ p]

/-- The action does not depend on the graph: in the chart of the graph reached by any flips the
element rescales at its holes by the horocycle lengths computed in that chart. -/
theorem decorationInvolution_aAtlas (σ : Finset Γ.Hole) (w : List E) :
    (fun e => decorationInvolution Γ σ (aAtlas Γ w e)) =
      twist (flips Γ w) (σ.map (flipsHole Γ w).toEmbedding) (aAtlas Γ w) :=
  extendedChart_eq_twist Γ σ w

/-- An element moves the charts and their images among themselves. -/
theorem decorationInvolution_extendedChart (σ τ : Finset Γ.Hole) (w : List E) (e : E) :
    decorationInvolution Γ σ (extendedChart Γ (τ, w) e) = extendedChart Γ (symmDiff σ τ, w) e :=
  decorationInvolution_decorationInvolution Γ σ τ _

/-- The charts of the ribbon graphs with their images under the action form a positive atlas. -/
theorem isPositiveAtlas_decorationInvolution :
    IsPositiveAtlas fun (c : Finset Γ.Hole × List E) e =>
      decorationInvolution Γ c.1 (aAtlas Γ c.2 e) :=
  PositiveSpaceSanity.isPositiveAtlas_extendedChart Γ

/-- The element nontrivial at all the holes takes no coordinate of a graph to a coordinate of a
graph. -/
theorem decorationInvolution_univ_ne (w w' : List E) (e : E) :
    decorationInvolution Γ Finset.univ (aAtlas Γ w e) ≠ aAtlas Γ w' e :=
  extendedChart_univ_ne Γ w w' e

/-- On the punctured torus the hole is on both sides of every edge: the coordinate is multiplied
by the square of the horocycle length. -/
theorem decorationInvolution_torus (p : torus.Hole) (e : Fin 3) :
    decorationInvolution torus {p} (coord e) = coord e * horocycleLength torus coord p ^ 2 :=
  extendedChart_torus_twist p e

/-- On the dumbbell graph the involution of the hole inside a circle exchanges at that circle:
it replaces the coordinate of the circle by that of the stem divided by it and fixes the other
two. -/
theorem decorationInvolution_dumbbell :
    decorationInvolution dumbbell {dumbbell.hole (0, false)} (coord 0) = coord 1 / coord 0 ∧
      decorationInvolution dumbbell {dumbbell.hole (0, false)} (coord 1) = coord 1 ∧
      decorationInvolution dumbbell {dumbbell.hole (0, false)} (coord 2) = coord 2 :=
  extendedChart_dumbbell_twist

/-- On the sphere with three holes the involution of the hole between two edges takes the
coordinate of one of them to twice that of the third divided by that of the other. -/
theorem decorationInvolution_pants :
    decorationInvolution pants {pants.hole (1, false)} (coord 2) = 2 * coord 0 / coord 1 :=
  PositiveSpaceSanity.extendedChart_pants_twist

end DecorationInvolutionSanity

end FockGoncharov
