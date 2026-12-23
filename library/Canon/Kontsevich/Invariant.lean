/-
The Kontsevich invariant of an oriented link.
-/
import Canon.Kontsevich.Framed
import Canon.Lemmas.Jacobi.CodeDiagram.Class
import Canon.Lemmas.Kontsevich.FramedReduced

/-!
# The Kontsevich invariant of an oriented link

The framed Kontsevich invariant of a framed oriented link with `n` components is a formal series
of chord diagrams on `n` circles with rational coefficients. A chord diagram is a Jacobi diagram
without trivalent vertices, so the series lies in the completed space of Jacobi diagrams on `n`
circles modulo the relations AS, IHX and STU. Modulo the framing independence relation, which
sets to zero the diagrams with an isolated chord, the series no longer depends on the framing:
its class is the Kontsevich invariant of the link.

## Main definitions

* `Kontsevich.invariant L`: the Kontsevich invariant `Z(L)` of a link `L` in `ℝ³`.

## Auxiliary definitions

* `Kontsevich.invariant.HasIsolatedChord`, `Kontsevich.invariant.framingIndependence n`: the
  diagrams with an isolated chord and the subspace that their classes span.
* `Kontsevich.invariant.Completed n`: the completed space of Jacobi diagrams on `n` circles with
  rational coefficients modulo the framing independence relation.
* `Kontsevich.invariant.IsClassOf y x`: the series `x` is the class of the series `y` of chord
  diagrams.
* `Kontsevich.invariant.classOf y hy`: the class of a series `y` of chord diagrams with rational
  coefficients.
* `Kontsevich.invariant.morsePosition L`: a Morse link isotopic to the link `L`.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram Jacobi

variable {n : ℕ}

/-- A Jacobi diagram on `n` circles has an isolated chord: an edge of its graph joins two
univalent vertices `p` and `q` that are neighbours on one of the circles, `q` being the next
univalent vertex after `p` along the circle. -/
def invariant.HasIsolatedChord (D : ListedDiagram (Fin n)) : Prop :=
  ∃ (x : Fin n) (p q : D.L) (l : List D.L),
    (D.legs x).IsRotated (p :: q :: l) ∧ D.graph.pair (Sum.inr p) = Sum.inr q

/-- The framing independence relation FI among Jacobi diagrams on `n` circles with rational
coefficients: the subspace of the space of Jacobi diagrams modulo AS, IHX and STU spanned by the
classes of the diagrams with an isolated chord, which the relation sets to zero. -/
def invariant.framingIndependence (n : ℕ) :
    Submodule ℚ (SupportSpace ℚ fun _ : Fin n => true) :=
  Submodule.span ℚ
    {a | ∃ D : ListedDiagram (Fin n), invariant.HasIsolatedChord D ∧ a = SupportSpace.of ℚ _ D}

/-- The degree completion of the space `A(⊔_n S¹; ℚ) / FI` of Jacobi diagrams on `n` oriented
circles with rational coefficients modulo AS, IHX, STU and the framing independence relation: the
formal series `x₀ + x₁ + x₂ + ⋯`, kept as the sequence of their terms, in which `x_d` is the class
modulo FI of an element of degree `d` of the space of Jacobi diagrams. -/
def invariant.Completed (n : ℕ) :
    Submodule ℚ (ℕ → (SupportSpace ℚ fun _ : Fin n => true) ⧸ invariant.framingIndependence n) :=
  GradedCompletion.space fun d =>
    (SupportSpace.degreePart ℚ (fun _ : Fin n => true) d).map
      (invariant.framingIndependence n).mkQ

/-- The series `x` of Jacobi diagrams modulo FI is the class of the series `y` of chord diagrams:
for every degree `d` the term `y d` is a combination `∑ c D • [D]` of chord diagrams with `d`
chords with rational coefficients `c D`, and `x d` is the class modulo FI of the same combination
of the Jacobi diagrams without trivalent vertices that these chord diagrams are. -/
def invariant.IsClassOf (y : Space.Completed ℂ n) (x : invariant.Completed n) : Prop :=
  ∀ d : ℕ, ∃ c : OnCircles n →₀ ℚ, (∀ D ∈ c.support, D.order = d) ∧
    (y d : Space ℂ n) = (c.sum fun D q => algebraMap ℚ ℂ q • Space.of ℂ D) ∧
    (x : ℕ → _) d =
      (invariant.framingIndependence n).mkQ (c.sum fun D q => q • SupportSpace.chordClass ℚ D)

/-- Every series of chord diagrams with rational coefficients has a class modulo the framing
independence relation. -/
theorem invariant.exists_isClassOf {y : Space.Completed ℂ n} (hy : y.IsRational) :
    ∃ x : invariant.Completed n, invariant.IsClassOf y x := by
  choose c hc hyc using hy
  refine ⟨⟨fun d => _, fun d => ?_⟩, fun d => ⟨c d, hc d, hyc d, rfl⟩⟩
  refine Submodule.mem_map_of_mem (Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ ?_)
  rw [← hc d D hD]
  exact SupportSpace.chordClass_mem_degreePart ℚ D

/-- The class, modulo the framing independence relation, of a series `y` of chord diagrams with
rational coefficients: a series `x` of Jacobi diagrams modulo FI that is the class of `y`. -/
def invariant.classOf (y : Space.Completed ℂ n) (hy : y.IsRational) :
    {x : invariant.Completed n // invariant.IsClassOf y x} :=
  ⟨(invariant.exists_isClassOf hy).choose, (invariant.exists_isClassOf hy).choose_spec⟩

/-- A Morse position of the link `L`: a link isotopic to `L` on which the height has only
non-degenerate critical points. Every link has one. -/
def invariant.morsePosition
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n //
      L.IsotopicB L' ∧ L'.IsMorse} :=
  ⟨L.exists_isotopic_isMorse.choose, L.exists_isotopic_isMorse.choose_spec⟩

/-- The Kontsevich invariant `Z(L)` of an oriented link `L` with `n` components in `ℝ³ = ℂ × ℝ`:
the class, in the completed space `A(⊔_n S¹; ℚ) / FI` of Jacobi diagrams on `n` oriented circles
with rational coefficients modulo the framing independence relation, of the framed Kontsevich
invariant of `L` with the zero framing. The framed invariant is read on a Morse link `L'`
isotopic to `L`, with all framing numbers zero: it is the final framed Kontsevich integral
`Kontsevich.finalFramedIntegral L' 0`, a series of chord diagrams with rational coefficients, in
which the framed integral of `L'` is divided, on each component, by the framed integral of the
hump once for every maximum of the height on that component. The class depends neither on the
Morse link nor on the framing.

See more: ohtsuki-problems-invariants p.52
See more: ohtsuki-problems-invariants p.52
Convention: the framing chosen is zero; the framed invariant is Le and Murakami's `Ẑ_f`, with value `ν` on the unknot: the framed integral of a Morse link isotopic to `L`, divided on each component by that of the hump once per maximum; `n = 0` is allowed; a chord diagram is read as a Jacobi diagram. -/
def invariant (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    invariant.Completed n :=
  (invariant.classOf (finalFramedIntegral (invariant.morsePosition L).1 0)
    (isRational_finalFramedIntegral_of_isMorse _ (invariant.morsePosition L).2.2 0)).1

end Kontsevich

end
