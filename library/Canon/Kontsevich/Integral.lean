/-
The Kontsevich integral of a Morse link, degree by degree.
-/
import Canon.Knot.Morse
import Canon.ChordDiagram.Endpoints
import Canon.ChordDiagram.Space
import Canon.ChordDiagram.Completion
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Card

/-!
# The Kontsevich integral

Euclidean space `ℝ³` is read as `ℂ × ℝ`: the first two coordinates make the complex number `z`,
the third is the height `t`. For a link in Morse position, the part of degree `m` of the
Kontsevich integral is an iterated integral over `m` heights of a sum over all ways of choosing
a horizontal chord of the link at each height.

## Main definitions

* `Kontsevich.integral`: the Kontsevich integral of a link, a formal series of chord diagrams.
  Its ingredients carry its name:
  * `Kontsevich.integral.planar`: the complex coordinate along a component of a link;
  * `Kontsevich.integral.IsChord`: a horizontal chord of a link at a given height;
  * `Kontsevich.integral.chordForm`: the coefficient of `dt` in `(dz - dz') / (z - z')` along a
    chord;
  * `Kontsevich.integral.IsRegularLevel`: a height between the lowest and the highest point of a
    link that is not a critical value;
  * `Kontsevich.integral.coefficient`: the coefficient of a chord diagram in the integral of
    degree `m`;
  * `Kontsevich.integral.term`: the part of degree `m` of the Kontsevich integral of a link.
* `Kontsevich.numCritical`: the number of critical points of the height on a component.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram MeasureTheory

variable {n : ℕ}

/-- The complex coordinate `z = x + i y` of the point of parameter `s` on the `i`-th component of
a link in `ℝ³ = ℂ × ℝ`. -/
def integral.planar
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (s : ℝ) : ℂ :=
  ⟨L i s 0, L i s 1⟩

/-- A horizontal chord of the link `L` at the height `τ`: an unordered pair of distinct points of
the link at that height. A point is given by the number `i` of its component and its parameter
`s` in `[0, 2π)`, and the pair is listed with its smaller point first, for the order in which
`(i, s)` comes before `(i', s')` when `i < i'`, or `i = i'` and `s < s'`. -/
def integral.IsChord
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (τ : ℝ) (q : (Fin n × ℝ) × (Fin n × ℝ)) : Prop :=
  (0 ≤ q.1.2 ∧ q.1.2 < 2 * Real.pi) ∧ (0 ≤ q.2.2 ∧ q.2.2 < 2 * Real.pi) ∧
    L.height q.1.1 q.1.2 = τ ∧ L.height q.2.1 q.2.2 = τ ∧ toLex q.1 < toLex q.2

/-- The sign of a point of a link in the Kontsevich integral: `-1` where the height decreases
along the orientation of the link, and `1` elsewhere. -/
def integral.sign
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : Fin n × ℝ) : ℂ :=
  if deriv (L.height p.1) p.2 < 0 then -1 else 1

/-- The derivative `dz / dt` of the complex coordinate with respect to the height along the
branch of the link through the point `p`. -/
def integral.slope
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : Fin n × ℝ) : ℂ :=
  deriv (integral.planar L p.1) p.2 / deriv (L.height p.1) p.2

/-- The coefficient of `dt` in the form `(dz - dz') / (z - z')` for the chord `q` joining the
points `(z, t)` and `(z', t)` of the link, both moving with the height `t`. -/
def integral.chordForm
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (q : (Fin n × ℝ) × (Fin n × ℝ)) : ℂ :=
  (integral.slope L q.1 - integral.slope L q.2) /
    (integral.planar L q.1.1 q.1.2 - integral.planar L q.2.1 q.2.2)

/-- The height `τ` is a regular level of the link `L`: some point of `L` lies strictly below it
and some point strictly above it, so that `τ` lies strictly between the least and the greatest
height of `L`, and no point of `L` at the height `τ` is a critical point of the height. -/
def integral.IsRegularLevel
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (τ : ℝ) : Prop :=
  (∃ p q : Fin n × ℝ, L.height p.1 p.2 < τ ∧ τ < L.height q.1 q.2) ∧
    ∀ (i : Fin n) (s : ℝ), L.height i s = τ → deriv (L.height i) s ≠ 0

/-- The coefficient of the chord diagram `D` in the part of degree `m` of the Kontsevich integral
of the link `L`: the factor `(2πi)^(-m)` times the integral, over the regular levels
`t₁ > t₂ > … > t_m`, of the sum over all pairings `P` with diagram `D` of
`(-1)^↓ ∏ (dz_j - dz_j') / (z_j - z_j')`. A pairing chooses a horizontal chord of `L` at each of
the heights, its diagram `D_P` is the diagram of these chords on the parametrising circles, and
`↓` counts the feet of the chords at which the link runs downwards.

A sum over infinitely many pairings, or the integral of a function that is not integrable, is
read as zero. -/
def integral.coefficient
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (m : ℕ) (D : OnCircles n) : ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
    ∫ τ in {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel L (τ j)},
      ∑ᶠ P ∈ {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ) |
          (∀ j, integral.IsChord L (τ j) (P j)) ∧
            ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D},
        ∏ j, (integral.sign L (P j).1 * integral.sign L (P j).2 *
          integral.chordForm L (P j))

/-- The part of degree `m` of the Kontsevich integral of a link `L`, in the space of unframed
chord diagrams on the circles that parametrise `L`: the sum, over the chord diagrams `D` with `m`
chords, of the class of `D` times its coefficient. -/
def integral.term
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (m : ℕ) : ReducedSpace ℂ n :=
  ∑ᶠ (D : OnCircles n) (_ : D.order = m), integral.coefficient L m D • ReducedSpace.of ℂ D

/-- The part of degree `m` of the Kontsevich integral is homogeneous of degree `m`. -/
theorem integral.term_mem_degree
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ) :
    integral.term L m ∈ ReducedSpace.degree ℂ n m := by
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ hx hy => Submodule.add_mem _ hx hy) ?_
  intro D
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ hx hy => Submodule.add_mem _ hx hy) ?_
  intro h
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, h, rfl⟩)

/-- The Kontsevich integral of a link `L` in `ℝ³ = ℂ × ℝ`, in the graded completion of the space
of unframed chord diagrams on the circles that parametrise `L`, over the complex numbers: the
formal series whose term of degree `m` is

`(2πi)^(-m) ∫_{t_min < t_m < … < t₁ < t_max} ∑_P (-1)^↓ D_P ∏_j (dz_j - dz_j') / (z_j - z_j')`,

the heights `t_j` being non-critical and the sum being over the pairings `P`, that is the choices
of a horizontal chord `(z_j, z_j')` of `L` at each height `t_j`. The term of degree zero is the
diagram without chords.

See more: cdm-vassiliev-book p.230
See more: chmutov-duzhin-kontsevich-integral p.4
See more: le-murakami-universal-vk p.13
Convention: defined for every link in `ℝ³`, the sources' case being Morse knots and links; each chord diagram gets its own integral, and an integral that diverges is read as zero: the sources meet these only at diagrams with an isolated chord, which are zero in the target. -/
def integral (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Completed ℂ n :=
  fun m => ⟨integral.term L m, integral.term_mem_degree L m⟩

/-- The number of critical points of the height on the `i`-th component of a link in `ℝ³`: the
number of parameters in `[0, 2π)` at which the derivative of the height along the component
vanishes.

See more: cdm-vassiliev-book p.233
See more: chmutov-duzhin-kontsevich-integral p.6
Convention: a component on which the height has infinitely many critical points gets the number zero; a Morse link has finitely many. -/
def numCritical (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) : ℕ :=
  Set.ncard {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (L.height i) s = 0}

end Kontsevich

end
