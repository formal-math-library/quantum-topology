import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.FiniteTypeFoundations.QTangleIntegral.Diagram
import Canon.FiniteTypeFoundations.QTangleIntegral.Zigzag
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Kontsevich.Combinatorial.Associator
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Examples
import Canon.Lemmas.StrandChord.GlueSupport
import Mathlib.Tactic.Eqns

/-!
# The Kontsevich integral of q-tangles

The combinatorial Kontsevich integral of a q-tangle diagram for an associator `Φ`, with values in
formal series of Jacobi diagrams on the components of the tangle. The levels have the values
`Z_f` of Le and Murakami, in which neither a maximum nor a minimum has a chord; the integral is in
the normalisation of Cheptea, Habiro and Massuyeau, with one `ν`, the value of the unknot, for each
minimum.

## Main definitions

* `FiniteTypeFoundations.QTangleDecomposition.levelValue`: the value of one elementary level.
* `FiniteTypeFoundations.QTangleDecomposition.compositeValue`: the composite of the values of the levels.
* `FiniteTypeFoundations.QTangleDecomposition.normalizedValue`: the invariant `Ẑ_f` of Le and
  Murakami, with `ν` for each maximum.
* `FiniteTypeFoundations.nu`: the series `ν` of the unknot on one strand.
* `FiniteTypeFoundations.QTangleDecomposition.integral`: the integral `Z`.
* `FiniteTypeFoundations.QTangleDecomposition.integralNu`: `Z` with one more `ν` on some components.
-/

open StrandChord
open StrandChord.CompletedChordAlgebra (pull glue)

noncomputable section

namespace FiniteTypeFoundations

variable {R : Type*} [CommRing R] [Algebra ℚ R]

namespace QTangleDecomposition

variable {X : Type} [DecidableEq X] (D : QTangleDecomposition X)

/-- The value `Z_f` of Le and Murakami of the level `j`, before any normalisation by `ν`, on the
short strands of the whole diagram, those of the cut above the level carrying it, all directed
downwards: on the two strands of a crossing `exp (± u / 2)`, `u` their chord; for a maximum or a
minimum the diagram without chords; for a move from `(u v) w` at the bottom to `u (v w)` at the
top `Φ`, for the move the other way its inverse, cabled over the three words and with no chord on
the other strands.
The value is on the short strands of the diagram, with no chord on those of other levels; the
orientation of the tangle is applied only when the levels are composed.  Turning the strands that
run upwards, with the sign `-1` for each end of a chord on them, gives the value of Le and
Murakami for the elementary tangle with its own orientation.

See more: le-murakami-universal-vk p.9
See more: le-murakami-universal-vk p.10
Convention: Le–Murakami's unnormalised `Z_f`: extrema have no chord, CHM's `ν` coming later in `withNu`; the move with `u(vw)` above and `(uv)w` below has `Φ`, the reverse `Ring.inverse Φ`; strands run down until composed, LM's value being `S` of this on rising ones; `Φ` is any series, `ℚ`-algebra arbitrary. -/
def levelValue (Φ : CompletedChordAlgebra R (Fin 3)) (j : Fin D.levels.length) :
    CompletedChordAlgebra R D.Strand :=
  pull R (fun s : D.Strand =>
    if h : s.1.1 = (j : ℕ) ∧ s.1.2 < D.levels[j].shape.width then some ⟨s.1.2, h.2⟩ else none)
    (Kontsevich.Level.Shape.value Φ D.levels[j].shape)

/-- The place of the short strand at a point in the composite: the component through the point
and the number of the point along that component, in the direction of the component. -/
def piece (s : D.Strand) : X × ℕ :=
  (D.componentOf s, (D.walk (D.componentOf s)).idxOf s.1)

/-- The integral `Z_f` of Le and Murakami of a q-tangle diagram: the composite of the values of
all levels, as a series of chord diagrams on the components, each directed as in the tangle; on
strands directed downwards a crossing has `exp (± u / 2)`, `u` its chord, a maximum or a minimum
no chord and a move `Φ` or its inverse, cabled.  The values of the levels are those of strands
directed downwards; a chord diagram is read with heights increasing upwards, so the short strands
directed downwards are turned over, with the sign `-1` for each end of a chord on them, and the
strands are then joined end to end.  As a chord has two ends, the sign is the same as `-1` for each end
on a strand directed upwards.  A circle is cut open at the first point of its walk: this is a lift
to strands of the value of Le and Murakami, which is its image under `completedChordsToJacobi`. -/
def compositeValue (Φ : CompletedChordAlgebra R (Fin 3)) : CompletedChordAlgebra R X :=
  glue R D.piece (fun s => !D.isUp s.1) (List.ofFn (D.levelValue Φ)).prod

/-- A series on one strand placed on the component `x` and on no other. -/
def onComponent [Fintype X] (x : X) (a : CompletedChordAlgebra R (Fin 1)) :
    CompletedChordAlgebra R X :=
  pull R (fun y => if y = x then some 0 else none) a

/-- The number of maxima of the component `x`. -/
def numMaxima (x : X) : ℕ :=
  (List.finRange D.levels.length).countP fun j =>
    match D.levels[j].shape with
    | .cap _ i => decide (((j : ℕ) + 1, i) ∈ D.walk x)
    | .crossing .. | .cup .. | .move .. => false

/-- The **universal Vassiliev–Kontsevich invariant** `Ẑ_f` of Le and Murakami, of a q-tangle
diagram, as a series of diagrams on its components, intervals and circles. With `φ = Z_f(U)`,
where `U` is the strand with one minimum and one maximum (`QTangleDecomposition.zigzag`), the power
`φ ^ (-s)` is summed onto every component of the composite value `Z_f`, `s` being the number of
maxima of the component.

See more: le-murakami-universal-vk p.10
See more: le-murakami-universal-vk p.11
See more: chm-functorial-lmo-invariant p.18
Convention: `Φ` is any series, the source's an associator; `φ⁻¹` is `Ring.inverse`: the inverse if `φ` has constant term `1`, as for group-like `Φ`, `0` if not invertible; chord diagrams are read as Jacobi diagrams; `φ ^ (-s)` sits at the upper end of its component, its place being immaterial. -/
def normalizedValue [Fintype X] (Φ : CompletedChordAlgebra R (Fin 3)) :
    GradedCompletion.space (Jacobi.TangleSpace.degreePart R (Jacobi.skeletonKinds D.closed)) :=
  completedChordsToJacobi R D.closed
    ((Finset.univ.toList.map fun x => glue R (fun _ : Fin 1 => (x, 0)) (fun _ => false)
      (Ring.inverse (zigzag.compositeValue Φ) ^ D.numMaxima x)).prod * D.compositeValue Φ)

/-- The round circle has one maximum and no chord, so its value is `φ⁻¹`, closed up. -/
theorem normalizedValue_circle (Φ : CompletedChordAlgebra R (Fin 3)) :
    QTangleExamples.circle.normalizedValue Φ =
      completedChordsToJacobi R QTangleExamples.circle.closed
        (Ring.inverse (zigzag.compositeValue Φ)) := by
  have hp : Function.Injective QTangleExamples.circle.piece := fun s t h => by
    have hi := congrArg Prod.snd h
    simp only [piece, Subsingleton.elim (QTangleExamples.circle.componentOf _) 0] at hi
    exact Subtype.ext ((List.idxOf_inj
      ((QTangleExamples.circle.componentOf_eq_iff s 0).mp (Subsingleton.elim _ _))).mp hi)
  have hl : ∀ j, QTangleExamples.circle.levelValue Φ j = 1 :=
    Fin.forall_fin_two.2 ⟨map_one _, map_one _⟩
  have hc : QTangleExamples.circle.compositeValue Φ = 1 := by
    rw [compositeValue, List.prod_eq_one fun y hy => ?_, CompletedChordAlgebra.glue_one hp]
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    exact hl j
  rw [normalizedValue, hc, mul_one, Finset.univ_unique, Finset.toList_singleton,
    List.map_singleton, List.prod_singleton, Fin.default_eq_zero,
    show QTangleExamples.circle.numMaxima 0 = 1 by decide, pow_one,
    show (fun _ : Fin 1 => ((0 : Fin 1), 0)) = fun y => (y, 0) by decide,
    CompletedChordAlgebra.glue_self R fun _ => 0]

end QTangleDecomposition

/-- The series `ν` of the zero-framed unknot, on one strand: the value `Ẑ_f`
(`QTangleDecomposition.normalizedValue`) of the round circle, cut open to a strand. It is written
as `φ⁻¹`, with `φ = Z_f(U)` the composite value of the strand `U` with one minimum and one maximum
(`QTangleDecomposition.zigzag`), together with the proof that it closes up to the value of the
circle. For an associator over `ℂ`, closed up and without framing, it is the Kontsevich integral
`Kontsevich.unknotIntegral` of the unknot.

See more: chm-functorial-lmo-invariant p.18
See more: le-murakami-universal-vk p.10
See more: le-murakami-universal-vk p.11
Convention: `ν` is the 0-framed unknot's value, `φ⁻¹` by LM p.11, `φ = Z_f` of the strand with one minimum and one maximum; circle cut open; `Ring.inverse`: the inverse if `φ` has constant term `1`, as for group-like `Φ`, `0` if not invertible; `Φ` is any series, the source's an associator. -/
def nu (Φ : CompletedChordAlgebra R (Fin 3)) : CompletedChordAlgebra R (Fin 1) :=
  (⟨Ring.inverse (QTangleDecomposition.zigzag.compositeValue Φ),
    (QTangleDecomposition.normalizedValue_circle Φ).symm⟩ :
      {z // completedChordsToJacobi R QTangleExamples.circle.closed z =
        QTangleExamples.circle.normalizedValue Φ}).1

/-- The series `ν` is `φ⁻¹`. -/
theorem nu_eq (Φ : CompletedChordAlgebra R (Fin 3)) :
    nu Φ = Ring.inverse (QTangleDecomposition.zigzag.compositeValue Φ) := rfl

attribute [eqns nu_eq] nu

namespace QTangleDecomposition

variable {X : Type} [DecidableEq X] [Fintype X] (D : QTangleDecomposition X)

/-- The composite value with the power `n x` of `ν` summed onto every component `x`. -/
def withNu (Φ : CompletedChordAlgebra R (Fin 3)) (n : X → ℕ) : CompletedChordAlgebra R X :=
  (Finset.univ.toList.map fun x => onComponent x (nu Φ ^ n x)).prod * D.compositeValue Φ

/-- The **Kontsevich integral** `Z` of a q-tangle diagram for an associator `Φ`, in formal series
of Jacobi diagrams on its components, normalised as by Cheptea, Habiro and Massuyeau.  On strands
all directed downwards a positive crossing has the exponential of half a chord and a negative one
its inverse, a move from `(u v) w` at the bottom to `u (v w)` at the top has `Φ` cabled over `u`,
`v` and `w`, and the other way its inverse; reversing a strand changes the sign of a diagram once
for each end on it; a maximum has no chord and a minimum has `ν`; the levels are composed along
the components.

See more: chm-functorial-lmo-invariant p.19
See more: chm-functorial-lmo-invariant p.18
Convention: `Φ` is any series on three strands over any commutative `ℚ`-algebra, the source's being a group-like associator over `ℚ`; a reverse move takes `Ring.inverse Φ`; the diagram comes with its decomposition; `ν` sits at the upper end of its component, its place being immaterial. -/
def integral (Φ : CompletedChordAlgebra R (Fin 3)) :
    GradedCompletion.space (Jacobi.TangleSpace.degreePart R (Jacobi.skeletonKinds D.closed)) :=
  completedChordsToJacobi R D.closed (D.withNu Φ D.numMinima)

/-- The series `Z(L^ν ∪ γ)` that Cheptea, Habiro and Massuyeau form, after defining `Z`, from a
q-tangle whose components are split into two parts `L` and `γ`, as for surgery on `L`: the
integral `Z(L ∪ γ)` with one copy of `ν` summed onto each component of `L`. The part `L` is given
by its indicator, the components `x` with `L x`; with `L` empty it is `Z` itself. The body first
recalls `Z`, which is `integral`, with one `ν` for each minimum.

See more: chm-functorial-lmo-invariant p.19
Convention: this is `Z(L^ν ∪ γ)`, not `Z`: any split, given by the indicator `L`, and one more `ν` than in `Z` on each component of `L`; in `Z` the exponent of `ν` is the number of minima, which is that of maxima plus `d(γ_i)`; `Φ` is any series, not only an associator; `ν` is `0` if not invertible. -/
def integralNu (Φ : CompletedChordAlgebra R (Fin 3)) (L : X → Bool) :
    GradedCompletion.space (Jacobi.TangleSpace.degreePart R (Jacobi.skeletonKinds D.closed)) :=
  have _ : ∀ {Y : Type} [DecidableEq Y] [Fintype Y] (E : QTangleDecomposition Y) Ψ,
      E.integral Ψ = completedChordsToJacobi R E.closed (E.withNu Ψ E.numMinima) := fun _ _ => rfl
  completedChordsToJacobi R D.closed
    (D.withNu Φ fun x => D.numMinima x + if L x then 1 else 0)

/-- The series `Z(L^ν ∪ γ)` without the comparison with `Z`. -/
theorem integralNu_eq (Φ : CompletedChordAlgebra R (Fin 3)) (L : X → Bool) :
    D.integralNu Φ L = completedChordsToJacobi R D.closed
      (D.withNu Φ fun x => D.numMinima x + if L x then 1 else 0) := rfl

attribute [eqns integralNu_eq] integralNu

end QTangleDecomposition

/-- The series `ν` as a series of Jacobi diagrams on an oriented interval.

See more: chm-functorial-lmo-invariant p.18
Convention: `Φ` is any series, with `0` for a zigzag value that is not invertible, as for `nu`. -/
def nuSeries (Φ : CompletedChordAlgebra R (Fin 3)) :
    GradedCompletion.space
      (Jacobi.TangleSpace.degreePart R (Jacobi.skeletonKinds fun _ : Fin 1 => false)) :=
  completedChordsToJacobi R _ (nu Φ)

end FiniteTypeFoundations

end
