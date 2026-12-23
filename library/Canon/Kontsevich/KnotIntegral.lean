/-
The Kontsevich integral of a Morse knot, as an integral over the levels of a slab.
-/
import Canon.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.Integrand

/-!
# The Kontsevich integral of a knot in a slab

A Morse knot in `ℝ³ = ℂ × ℝ` is placed in a slab `a < t < b` of heights. The part of degree `m`
of its Kontsevich integral is an integral over the increasing sequences `a < t₁ < ⋯ < t_m < b`
of heights that are not critical values, of a sum over the choices of a horizontal chord of the
knot at each of these heights.

## Main definitions

* `Kontsevich.knotIntegral`: the Kontsevich integral `Z(K)` of a knot `K` placed in the slab
  `a < t < b`, a formal series of chord diagrams on a circle. Its ingredients carry its name:
  * `Kontsevich.knotIntegral.levels`: the domain of integration in degree `m`;
  * `Kontsevich.knotIntegral.coefficient`: the coefficient of a chord diagram;
  * `Kontsevich.knotIntegral.term`: the part of degree `m`.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram MeasureTheory

/-- The levels of the part of degree `m` of the Kontsevich integral of the knot `K` placed in the
slab `a < t < b`: the strictly increasing sequences `t₁ < ⋯ < t_m` of heights of the slab none of
which is a critical value of the height on `K`. The critical values cut the region
`a < t₁ < ⋯ < t_m < b` into pieces, and this set is the union of the pieces. -/
def knotIntegral.levels
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (a b : ℝ)
    (m : ℕ) : Set (Fin m → ℝ) :=
  {τ | StrictMono τ ∧ ∀ j, (a < τ j ∧ τ j < b) ∧
    ∀ s : ℝ, K.height 0 s = τ j → deriv (K.height 0) s ≠ 0}

/-- The coefficient of the chord diagram `D` in the part of degree `m` of the Kontsevich integral
of the knot `K` placed in the slab `a < t < b`: the factor `(2πi)^(-m)` times the integral, over
the levels `a < t₁ < ⋯ < t_m < b`, of the sum over all pairings `P` with diagram `D` of
`(-1)^↓ ∏ (dz_i - dz_i') / (z_i - z_i')`. A pairing chooses at each height `t_i` an unordered pair
of distinct points `(z_i, t_i)`, `(z_i', t_i)` of `K`, its diagram joins the two points of each
pair by a chord on the circle that parametrises `K`, and `↓` counts the points of the pairs at
which `K` runs downwards.

A sum over infinitely many pairings, or the integral of a function that is not integrable, is
read as zero. -/
def knotIntegral.coefficient
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (a b : ℝ)
    (m : ℕ) (D : OnCircles 1) : ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
    ∫ τ in knotIntegral.levels K a b m, integral.integrand K m D τ

/-- The part of degree `m` of the Kontsevich integral of the knot `K` placed in the slab
`a < t < b`, in the space of unframed chord diagrams on a circle: the sum, over the chord diagrams
`D` with `m` chords, of the class of `D` times its coefficient. -/
def knotIntegral.term
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (a b : ℝ)
    (m : ℕ) : ReducedSpace ℂ 1 :=
  ∑ᶠ (D : OnCircles 1) (_ : D.order = m), knotIntegral.coefficient K a b m D • ReducedSpace.of ℂ D

/-- The part of degree `m` is homogeneous of degree `m`. -/
theorem knotIntegral.term_mem_degree
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (a b : ℝ)
    (m : ℕ) : knotIntegral.term K a b m ∈ ReducedSpace.degree ℂ 1 m := by
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ hx hy => Submodule.add_mem _ hx hy) ?_
  intro D
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ hx hy => Submodule.add_mem _ hx hy) ?_
  intro h
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, h, rfl⟩)

/-- The Kontsevich integral `Z(K)` of a knot `K` of `ℝ³ = ℂ × ℝ` placed in the slab `a < t < b`,
in the graded completion, over the complex numbers, of the space of chord diagrams on an oriented
circle modulo the four-term relations and the diagrams with an isolated chord: the formal series
whose term of degree `m` is

`(2πi)^(-m) ∫_{a < t₁ < ⋯ < t_m < b} ∑_P (-1)^↓ D_P ∏_i (dz_i - dz_i') / (z_i - z_i')`,

where the heights `t_i` are not critical values of the height on `K`, the sum is over the
pairings `P`, a pairing being the choice at each height `t_i` of an unordered pair of distinct
points `(z_i, t_i)`, `(z_i', t_i)` of `K`, the diagram `D_P` joins the points of each pair by a
chord on the circle that parametrises `K`, and `↓` is the number of the points of the pairs at
which `K` runs downwards. The term of degree zero is the diagram without chords.

The integral over the pieces into which the critical values cut the region
`a < t₁ < ⋯ < t_m < b` is taken as one integral over their union, and each chord diagram gets
its own integral. The two points of a pair are listed by their parameters in `[0, 2π)`, the
smaller first. For a knot inside the slab the value does not depend on the slab.

See more: le-murakami-universal-vk p.12
See more: le-murakami-universal-vk p.13
See more: cdm-vassiliev-book p.230
Convention: defined for every knot and all real `a`, `b`, the source's case being a Morse knot inside the slab `a < t < b`; a sum over infinitely many pairings, or an integral that diverges, is read as zero: the source meets these only at diagrams with an isolated chord, which are zero in the target. -/
def knotIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (a b : ℝ) :
    Completed ℂ 1 :=
  fun m => ⟨knotIntegral.term K a b m, knotIntegral.term_mem_degree K a b m⟩

end Kontsevich

end
