/-
Pairings of a Morse knot in the Kontsevich integral, and the chord diagram of a pairing.
-/
import Canon.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.Integrand
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Sym.Sym2

/-!
# Pairings of a Morse knot

The integrand of the part of degree `m` of the Kontsevich integral of a Morse knot `K` in
`ℝ³ = ℂ × ℝ` is a sum over pairings. The critical values of the height cut the set of the
sequences `t₁ > ⋯ > t_m` of heights of `K` into connected components. At a point of one
component a pairing chooses, for every `j`, two distinct points `(z_j, t_j)` and `(z_j', t_j)`
of `K` at the height `t_j`, which follow two continuous branches `z_j(t_j)` and `z_j'(t_j)` of
the knot as the point `(t₁, …, t_m)` moves in the component. Joining the two points of each pair
by a chord on the circle that parametrises `K` gives a chord diagram, whose class `D_P` in the
space of chord diagrams without isolated chords is the same at all points of the component.

## Main definitions

* `Kontsevich.Pairing K τ`: the pairings of the Morse knot `K` on the component of the sequence
  of heights `τ`.
* `Kontsevich.Pairing.pair`, `Kontsevich.Pairing.chord`: the two complex coordinates, and the two
  parameters, of the points of a pair at a point of the component.
* `Kontsevich.Pairing.diagram`: the class `D_P` of the chord diagram of a pairing.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram

/-- The point `(z, t)` of `ℝ³ = ℂ × ℝ` lies on the knot `K`: some parameter of the knot has the
height `t` and the complex coordinate `z`. -/
def Pairing.IsPoint (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (t : ℝ) (z : ℂ) : Prop :=
  ∃ s : ℝ, K.height 0 s = t ∧ integral.planar K 0 s = z

/-- A pairing `P = {(z_j, z_j')}`, `j = 1, …, m`, of the Morse knot `K` in `ℝ³ = ℂ × ℝ` at the
point `τ = (t₁, …, t_m)`. The heights `t₁ > ⋯ > t_m` lie strictly between the least and the
greatest height of `K` and are not critical values of the height on `K`; the set of these
sequences is cut by the critical values into connected components, and the pairing lives on the
component of `τ`. For every `j` it gives an unordered pair `{z_j, z_j'}` of complex functions of
the height `t_j`, defined on the values that `t_j` takes on the component: both functions are
continuous, the points `(z_j(t_j), t_j)` and `(z_j'(t_j), t_j)` lie on `K`, and they are distinct
at every height. The integrand of the Kontsevich integral at `τ` has one summand for each
pairing.

See more: chmutov-duzhin-kontsevich-integral p.4
See more: bar-natan-vassiliev-invariants p.23
See more: chmutov-duzhin-kontsevich-integral p.4
See more: bar-natan-vassiliev-invariants p.23
Convention: the heights are numbered downwards, `t₁ > ⋯ > t_m`; `m = 0` is allowed, with the empty pairing; a branch is its complex coordinate as a function of the height; the component is named by one of its points; there is no pairing unless the knot is Morse and the heights are decreasing regular levels. -/
@[ext]
structure Pairing (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {m : ℕ} (τ : Fin m → ℝ) where
  /-- The knot is a Morse knot. -/
  isMorse : K.IsMorse
  /-- The heights decrease and are regular levels of the knot. -/
  mem_levels : τ ∈ integral.levels K m
  /-- The unordered pair `{z_j, z_j'}` of functions of the height `t_j`, which runs through the
  `j`-th coordinates of the points of the component of `τ`. -/
  branches (j : Fin m) :
    Sym2 (Function.eval j '' connectedComponentIn (integral.levels K m) τ → ℂ)
  /-- The two functions of a pair are continuous. -/
  continuous_of_mem (j : Fin m) : ∀ z ∈ branches j, Continuous z
  /-- The two functions of a pair are branches of the knot: `(z(t), t)` is a point of the knot
  for every height `t`. -/
  isPoint_of_mem (j : Fin m) : ∀ z ∈ branches j,
    ∀ t : Function.eval j '' connectedComponentIn (integral.levels K m) τ,
      Pairing.IsPoint K t (z t)
  /-- The two points of a pair at one height are distinct. -/
  not_isDiag (j : Fin m)
    (t : Function.eval j '' connectedComponentIn (integral.levels K m) τ) :
    ¬ ((branches j).map fun z => z t).IsDiag

namespace Pairing

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ}
  {τ : Fin m → ℝ}

/-- The pair `{z_j, z_j'}` of the complex coordinates of the two points that the pairing `P`
chooses at the height `t_j` of a point `σ = (t₁, …, t_m)` of the component. -/
def pair (P : Pairing K τ) (σ : connectedComponentIn (integral.levels K m) τ) (j : Fin m) :
    Sym2 ℂ :=
  (P.branches j).map fun z => z ⟨σ.1 j, σ.1, σ.2, rfl⟩

/-- The parameter in `[0, 2π)` of the point `(z, t)` of the knot `K`: the least nonnegative
parameter at which the knot has the height `t` and the complex coordinate `z`. It is zero if
`(z, t)` is not a point of the knot. -/
def param (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (t : ℝ) (z : ℂ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ K.height 0 s = t ∧ integral.planar K 0 s = z}

/-- The chord that joins the two points of the `j`-th pair of the pairing `P` at the point `σ`
of the component, on the circle that parametrises the knot: its two feet, each given by the
number `0` of the circle and by the parameter in `[0, 2π)` of the point, the smaller parameter
first. -/
def chord (P : Pairing K τ) (σ : connectedComponentIn (integral.levels K m) τ) (j : Fin m) :
    (Fin 1 × ℝ) × (Fin 1 × ℝ) :=
  Sym2.lift ⟨fun z z' => ((0, min (param K (σ.1 j) z) (param K (σ.1 j) z')),
    (0, max (param K (σ.1 j) z) (param K (σ.1 j) z'))), fun _ _ =>
      Prod.ext (Prod.ext rfl (min_comm _ _)) (Prod.ext rfl (max_comm _ _))⟩ (P.pair σ j)

/-- The chord diagram of the pairing `P` at the point `σ` of the component: the diagram on the
oriented circle that parametrises the knot whose `j`-th chord joins the two points of the `j`-th
pair. -/
def diagramAt (P : Pairing K τ) (σ : connectedComponentIn (integral.levels K m) τ) :
    OnCircles 1 :=
  ofEndpoints fun j b => bif b then (P.chord σ j).2 else (P.chord σ j).1

/-- The chord diagram `D_P` of a pairing `P` of the Morse knot `K`, as an element of the space of
chord diagrams on the circle modulo the four-term relations and the diagrams with an isolated
chord, over the complex numbers. The knot is read as an oriented circle, by its parametrisation,
and for each `j` a chord joins the two points `(z_j, t_j)` and `(z_j', t_j)` of the `j`-th pair
of `P`, at the point `(t₁, …, t_m)` of the pairing; this makes a chord diagram with `m` chords,
which is the same at all points of the component, and `D_P` is its class.

See more: chmutov-duzhin-kontsevich-integral p.4
See more: bar-natan-vassiliev-invariants p.23
See more: chmutov-duzhin-kontsevich-integral p.4
See more: bar-natan-vassiliev-invariants p.23
Convention: the coefficients are complex, as in the Kontsevich integral; the circle is the circle of the parameters of the knot, a point of the knot being given by its parameter `θ`, `0 ≤ θ < 2π`; the diagram is taken at the point that names the component. -/
def diagram (P : Pairing K τ) : ReducedSpace ℂ 1 :=
  ReducedSpace.of ℂ (P.diagramAt ⟨τ, mem_connectedComponentIn P.mem_levels⟩)

end Pairing

end Kontsevich

end
