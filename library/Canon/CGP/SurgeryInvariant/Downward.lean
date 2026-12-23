/-
The surgery invariant `N` of ribbon graphs, with the directions of Turaev's functor: a band stands
for its colour where it is directed downwards.
-/
import Canon.CGP.SurgeryInvariant
import Canon.CGP.SurgeryInvariant.DownwardGraph

/-!
# The surgery invariant in the convention of its source

Blanchet, Costantino, Geer and Patureau-Mirand evaluate ribbon graphs by Turaev's functor, in which
a band directed downwards stands for its colour and a band directed upwards for the dual of its
colour.  In `CGP.IsRenormalizedValue` and `CGP.IsSurgeryValue` the bands directed upwards stand for
their colours.  This file writes the renormalised invariant `F'` and the surgery invariant `N` with
the directions of the source, for all its coloured ribbon graphs (`RefinedNotions.DownwardGraph`).

The edges of a graph, their meridians and the surgery presentations of a manifold with a graph in it
have nothing to do with colours: they are those of the graph without its colours.

## Main definitions

* `RefinedNotions.IsDownwardPresentation Λ E`: the expression `E` presents the ribbon graph `Λ`.
* `RefinedNotions.IsDownwardRenormalizedValue r Λ x`: `x` is the value `F'(Λ)`.
* `RefinedNotions.IsDownwardRecolouring Λ κ V Λ'`: `Λ'` is `Λ` with other colours on the bands `κ i`.
* `RefinedNotions.IsDownwardKirbyColouredValue r Λ κ α x`: `x` is the value of `F'` on `Λ` with Kirby
  colours on the bands `κ i`.
* `RefinedNotions.IsDownwardCompatible r T ω`: `(M, T, ω)` is a compatible triple.
* `RefinedNotions.IsDownwardComputablePresentation T ω Tb φ Λ κ g`: a computable surgery presentation.
* `RefinedNotions.IsDownwardSurgeryValue r T ω x`: `x` is a value of `N(M, T, ω)`.
-/

universe u

open CategoryTheory Set RibbonGraphB QuantumGroup UnrolledSl2 AlgebraicTopology CGP
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

/-- The expression `E` in elementary graphs presents the closed ribbon graph `Λ` of the cube, with
downward strands for the colours: the strands of `E` that stand for their colours are drawn directed
downwards and those that stand for the duals upwards, against the directions of
`RibbonDiagramB.figure`, the coupons stay as they are, and the ribbon graph with this drawing can be
deformed into `Λ`. -/
def IsDownwardPresentation {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    (Λ : DownwardDiagram C)
    (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) : Prop :=
  ∃ D : DownwardDiagram C,
    D.figure = ((fun z => (z.1, -z.2.1, z.2.2)) '' E.figure.1, E.figure.2) ∧ D.IsDeformableTo Λ

/-- The number `x` is the value `F'(Λ)` of the renormalised invariant of the closed ribbon graph
`Λ`, coloured by weight modules of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`, `r ≥ 2`:
the graph is cut open at an edge coloured by a projective module, and `x` is the modified trace of
the endomorphism that the ribbon functor, with downward bands for their colours, gives to the
result.

See more: bcgp-non-semisimple-tqft p.7
Convention: the directions of Turaev's functor; otherwise as `CGP.IsRenormalizedValue`. -/
def IsDownwardRenormalizedValue (r : ℕ) [NeZero r] (Λ : DownwardDiagram (WeightModuleB r)) (x : ℂ) :
    Prop :=
  2 ≤ r ∧ ∃ t, IsModifiedTrace r t ∧
    ∃ E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit,
      IsDownwardPresentation Λ E ∧ RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r)
        (isProjective (WeightModuleB r)) t E x

/-- The ribbon graph `Λ'` is `Λ` with the colours `V i` on the bands `κ i`: its coupons are those of
`Λ`, and so are the points of its bands with their directions and framings; a point of the band
`κ i` has the colour `V i` in `Λ'`, a point of no such band has the colour that it has in `Λ`. -/
def IsDownwardRecolouring {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    {n : ℕ} (Λ : DownwardDiagram C) (κ : Fin n → Fin Λ.shape.graph.ribbons) (V : Fin n → C)
    (Λ' : DownwardDiagram C) : Prop :=
  Λ'.figure.2 = Λ.figure.2 ∧ ∀ p τ ν W, (p, τ, ν, W) ∈ Λ'.figure.1 ↔
    ∃ X, (p, τ, ν, X) ∈ Λ.figure.1 ∧
      ((∃ i, p ∈ Λ.shape.strand (κ i) '' Icc 0 1 ∧ W = V i) ∨
        (∀ i, p ∉ Λ.shape.strand (κ i) '' Icc 0 1) ∧ W = X)

/-- The number `x` is the value `F'(Λ)` of a ribbon graph `Λ` whose bands `κ i` have the Kirby
colours `Ω_{α i}`: the sum of the values of `F'` on `Λ` with the modules `V i` of `Ω_{α i}` on the
bands `κ i`, each times the product of the coefficients of these modules. -/
def IsDownwardKirbyColouredValue (r : ℕ) [NeZero r] {n : ℕ} (Λ : DownwardDiagram (WeightModuleB r))
    (κ : Fin n → Fin Λ.shape.graph.ribbons) (α : Fin n → ℂ) (x : ℂ) : Prop :=
  2 ≤ r ∧ ∃ v : (Fin n → WeightModuleB r) → ℂ,
    (∀ V ∈ Fintype.piFinset fun i => (kirbyColor r (α i)).support,
      ∃ Λ', IsDownwardRecolouring Λ κ V Λ' ∧ IsDownwardRenormalizedValue r Λ' (v V)) ∧
      x = ∑ V ∈ Fintype.piFinset fun i => (kirbyColor r (α i)).support,
        (∏ i, kirbyColor r (α i) (V i)) * v V

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The triple `(M, T, ω)` is compatible: the colour of each edge `e` of `T` has the degree
`ω(m_e)`, for every meridian `m_e` of `e`, oriented so that it bounds a disc which meets the
directed edge with intersection number `+1`.

See more: bcgp-non-semisimple-tqft p.8
Convention: the graphs of Turaev's functor; otherwise as `CGP.IsCompatible`. -/
def IsDownwardCompatible (r : ℕ) [NeZero r] (T : DownwardGraph (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.shape.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) : Prop :=
  ∀ (e : Set M) (m : C(Circle, ↥(T.shape.support)ᶜ)), T.shape.IsMeridian e m →
    ∀ z ∈ T.strands, z.1 ∈ e →
      WeightModuleB.hasDegree r
        (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop m) w) z.2.2.2

/-- The framed link `L` of the 3-sphere, with the tube `Tb`, is a computable surgery presentation of
the triple `(M, T, ω)`, and `g` is the colouring `g_ω` of `L ∪ T`.

The ribbon graph `Λ` of the cube is `L ∪ T`, with the annuli `κ i` over the components of `L`:
surgery on `L`, through the map `φ` of the 3-sphere, gives `M` and carries the other bands and the
coupons of `Λ` onto those of `T`, with their colours; `g ρ` is the value of `ω` on the meridians of
the band `ρ`.  Either `L` is not empty and `g` has no value of `ℤ/2ℤ` on its components, or `L` is
empty and some edge of `T` is coloured by a projective module.

See more: bcgp-non-semisimple-tqft p.8
Convention: the graphs of Turaev's functor; otherwise as `CGP.IsComputablePresentation`. -/
def IsDownwardComputablePresentation {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : DownwardGraph C o)
    (w : singularCohomologyB ℤ ↥(T.shape.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (Λ : DownwardDiagram C) (κ : Fin n → Fin Λ.shape.graph.ribbons)
    (g : Fin Λ.shape.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Prop :=
  IsPresentationColouring Tb φ Λ.shape κ T.shape w g ∧
    Figure.image I (φ ∘ sphereChart)
      ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.shape.strand (κ i) s}, Λ.figure.2) =
        (T.strands, T.coupons) ∧
    ((n ≠ 0 ∧ ∀ i (k : ℤ), g (κ i) ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      (n = 0 ∧ ∃ z ∈ T.strands, Projective z.2.2.2))

/-- The number `x` is a value of the invariant `N(M, T, ω)` of a compatible triple of an oriented
3-manifold `M`, a ribbon graph `T` in `M` coloured by weight modules of the unrolled quantum group
of `sl(2)` at `q = e^{iπ/r}`, `r` not divisible by `4`, and a class `ω` of `H¹(M ∖ T; ℂ/2ℤ)`:
`x = F'(L ∪ T) / (Δ₊^p Δ₋^s)` for some computable surgery presentation `L`, coloured by Kirby
colours of the degrees that `ω` gives to its components, where `(p, s)` is the signature of the
linking matrix of `L` and downward bands stand for their colours in `F'`.

See more: bcgp-non-semisimple-tqft p.8
Convention: the directions of Turaev's functor; otherwise as `CGP.IsSurgeryValue`. -/
def IsDownwardSurgeryValue (r : ℕ) [NeZero r] (T : DownwardGraph (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.shape.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    Prop :=
  ¬ 4 ∣ r ∧ IsDownwardCompatible r T w ∧
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : DownwardDiagram (WeightModuleB r)) (κ : Fin n → Fin Λ.shape.graph.ribbons)
      (g : Fin Λ.shape.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (α : Fin n → ℂ) (v : ℂ),
      IsDownwardComputablePresentation T w Tb φ Λ κ g ∧
        (∀ i, ((α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ i)) ∧
        IsDownwardKirbyColouredValue r Λ κ α v ∧
        x = v / surgeryNormalization r
          (L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1)

end RefinedNotions
