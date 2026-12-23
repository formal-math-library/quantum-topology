/-
Turns of one vector field of space towards another, and their degrees on 2-chains.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.SingularCohomology.Simplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Turns of vector fields and their degrees

For two vector fields `v`, `w` on a subset `E` of `ℝ³` and a weight `ρ` the *turn* is the family
`H (t, x) = cos (π t ρ x) • v x + sin (π t ρ x) • w x`, `0 ≤ t ≤ 1`.  It starts at `v` and, where
`ρ = 1`, ends at `-v`.  When it vanishes only over a subset `C`, a singular 2-chain `S` of `E`
with boundary off `C` gives, through the prism `[0, 1] × S`, a 3-chain of `ℝ³` with boundary off
the origin, and so an integer, its local degree at the origin.

## Main definitions

* `Export.IsTurn E C v w ρ`: `ρ` turns `v` to `w` relative to `C`.
* `Export.IsTurn.homotopy h`: the turn, as a homotopy `[0, 1] × E → ℝ³`.
* `Export.IsHomotopyDegree H S d`: the integer `d` is the degree over the origin of a homotopy
  `H` of vectors on the chain `S`, the difference cochain of obstruction theory.
* `Export.IsTurnDegree h S d`: the integer `d` is the degree of the turn on the chain `S`.
-/

open CategoryTheory Simplicial Opposite Filter Topology

noncomputable section

namespace Export

/-- The weight `ρ` *turns* the vector field `v` to the vector field `w` relative to `C` on the
subset `E` of `ℝ³`: the three are continuous on `E`, the field `v` vanishes nowhere on `E`, the
vectors `v x` and `w x` are independent at every point `x` of `E` off `C`, and `ρ` is `1` near
`C`.  So the turn of `v` towards `w` through the angles `π t ρ`, `0 ≤ t ≤ 1`, vanishes only
over `C`, and near `C` it carries `v` to `-v`.

See more: standard textbooks
See more: V. Turaev, Euler structures, nonsingular vector fields and torsions of Reidemeister type, Math. USSR-Izv. 34 (1990), §5
Convention: auxiliary, no named notion of the sources: v, w, ρ continuous on E; v zero-free on E; v, w independent on E ∖ C; ρ = 1 near C. These suffice for the half turn cos(π t ρ) v + sin(π t ρ) w, 0 ≤ t ≤ 1, to vanish only over C and near C to pass w at t = 1/2 and end at −v -/
structure IsTurn (E C : Set (EuclideanSpace ℝ (Fin 3)))
    (v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  /-- The field turned is continuous. -/
  continuousOn_field : ContinuousOn v E
  /-- The field turned to is continuous. -/
  continuousOn_target : ContinuousOn w E
  /-- The weight is continuous. -/
  continuousOn_weight : ContinuousOn ρ E
  /-- The field turned has no zero. -/
  field_ne_zero : ∀ x ∈ E, v x ≠ 0
  /-- Off the given subset the two fields are independent. -/
  linearIndependent : ∀ x ∈ E, x ∉ C → LinearIndependent ℝ ![v x, w x]
  /-- The weight is one near the given subset. -/
  weight_eq_one : ∀ x ∈ C, ρ =ᶠ[𝓝 x] fun _ => 1

/-- The vector of the turn of `v` towards `w` by `ρ` at the time `t` and the point `x`. -/
def turnVector (v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  Real.cos (Real.pi * (t * ρ x)) • v x + Real.sin (Real.pi * (t * ρ x)) • w x

/-- The **turn as a homotopy**: the continuous map sending `(t, x)` in `[0, 1] × E` to
`cos (π t ρ x) • v x + sin (π t ρ x) • w x`. -/
def IsTurn.homotopy {E C : Set (EuclideanSpace ℝ (Fin 3))}
    {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsTurn E C v w ρ) :
    C(unitInterval × E, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun p => turnVector v w ρ p.1 p.2, by
    have hv : Continuous fun p : unitInterval × E => v p.2 :=
      h.continuousOn_field.domRestrict.comp continuous_snd
    have hw : Continuous fun p : unitInterval × E => w p.2 :=
      h.continuousOn_target.domRestrict.comp continuous_snd
    have hρ : Continuous fun p : unitInterval × E => ρ p.2 :=
      h.continuousOn_weight.domRestrict.comp continuous_snd
    have hθ : Continuous fun p : unitInterval × E => Real.pi * ((p.1 : ℝ) * ρ p.2) :=
      continuous_const.mul ((continuous_subtype_val.comp continuous_fst).mul hρ)
    exact ((Real.continuous_cos.comp hθ).smul hv).add ((Real.continuous_sin.comp hθ).smul hw)⟩

/-- A straight tetrahedron around the origin of `ℝ³` whose edges from the first vertex are
`4 e₀`, `4 e₁`, `4 e₂`, a positive frame. -/
def positiveTetrahedron : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 3)))) _⦋3⦌ :=
  SingularSimplex.affineSimplex (ContinuousMap.id _)
    ![!₂[(-1 : ℝ), -1, -1], !₂[3, -1, -1], !₂[-1, 3, -1], !₂[-1, -1, 3]]

/-- The integer `d` is the **degree over the origin** of the homotopy `H : [0, 1] × X → ℝ³` on
the singular 2-chain `S` of `X`: the image of the prism `[0, 1] × S` under `H` is homologous,
relative to `ℝ³ ∖ 0`, to `d` positive tetrahedra around the origin.  When the ends of `H` on `S`
and all of `H` over `∂S` avoid the origin this image is a relative cycle and `d` is its class in
`H₃(ℝ³, ℝ³ ∖ 0) ≅ ℤ`; it is the value on `S` of the difference cochain of the two ends along the
homotopy, the primary obstruction to deforming `H` to a homotopy without zeros.

See more: standard textbooks
Original citation: Whitehead, Elements of Homotopy Theory.
See more: Ranicki, Algebraic and Geometric Surgery, Definition 6.11
Convention: a relation, empty when the prism has boundary at the origin; the time is the first coordinate of the prism, so that its boundary is the top minus the bottom minus the prism on ∂S; the orientation of ℝ³ is the standard one. -/
def IsHomotopyDegree {X : Type} [TopologicalSpace X]
    (H : C(unitInterval × X, EuclideanSpace ℝ (Fin 3)))
    (S : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ →₀ ℤ) (d : ℤ) : Prop :=
  AlgebraicTopology.HomologousRel {0}ᶜ (Finsupp.single positiveTetrahedron d)
    (AlgebraicTopology.prismOperator H 2 S)

/-- The integer `d` is the *degree of the turn* of `v` towards `w` by `ρ` evaluated on the singular
2-chain `S` of `E`: the degree over the origin of the turn, as a homotopy, on `S`.

See more: standard textbooks
Convention: auxiliary: the degree (difference cochain) of the turn's homotopy cos(π t ρ) v + sin(π t ρ) w, whose π makes a half turn from v to −v where ρ = 1; the time is the first coordinate, so that the prism's boundary is top minus bottom minus the prism on ∂S; ℝ³ has the standard orientation. -/
def IsTurnDegree {E C : Set (EuclideanSpace ℝ (Fin 3))}
    {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsTurn E C v w ρ)
    (S : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌ →₀ ℤ) (d : ℤ) : Prop :=
  IsHomotopyDegree h.homotopy S d

end Export
