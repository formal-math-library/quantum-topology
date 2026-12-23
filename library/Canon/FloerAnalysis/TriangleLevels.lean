/-
Filtration levels on the complexes of all pairs of a multi-diagram that are compatible with the
triangles.
-/
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.MultiDiagram
import Canon.FloerAnalysis.Triangle

/-!
# Levels on the complexes of a multi-diagram

A finite set `z` of points off the circles of a multi-diagram filters the complexes of all its
pairs at once by levels that are compatible with discs and triangles.

## Main definitions

* `FloerAnalysis.MultiDiagram.IsLevelSystem`: compatible levels for `z`.
* `FloerAnalysis.MultiDiagram.IsLevelShift`: a change of the levels that keeps this compatibility.
* `FloerAnalysis.MultiAnalyticData.HoldsForGenericTriangleFamilies`: the meaning of generic
  families over the triangles of all triples of the multi-diagram.
-/

open scoped Manifold

namespace FloerAnalysis

namespace MultiDiagram

variable {n : ℕ} (D : MultiDiagram n)

/-- The rational numbers `A i j x` on the generators of all pairs `i < j` are *compatible
filtration levels* for the finite set `z` of points: for every `w`-free class of discs from `x`
to `y` of a pair its total multiplicity `n_z` is the level of `x` less that of `y`, and for every
`w`-free class of triangles connecting `x`, `y`, `v` of a triple `i < j < l` it is the level of
`x` plus that of `y` less that of `v`.  Levels in `ℤ` need not exist: on a torus three straight
circles, any two of them meeting in three points, can force a difference of `1/3`.

See more: ozsvath-szabo-holomorphic-disks p.68 ; ozsvath-szabo-knot-invariants p.14
Convention: levels are rational, as integral ones need not exist (1/3 can be forced); only the pairs `i < j` matter; the source's levels are those of `[x, i]`, with one point for `z`; `z` is meant off all circles: on one, multiplicities may be absent or not unique, and a class without them imposes nothing. -/
def IsLevelSystem (z : Finset D.Surface) (A : ∀ i j, D.Generator i j → ℚ) : Prop :=
  (∀ i j, i < j → ∀ (x y : D.Generator i j)
    (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.curve i))
      (HeegaardFloer.torus (Set.range ∘ D.curve j)) x.1 y.1),
    IsWFree (Set.range ∘ D.curve i) (Set.range ∘ D.curve j) D.w φ → ∀ m : D.Surface → ℤ,
      (∀ p ∈ z, IsClassMultiplicity (Set.range ∘ D.curve i) (Set.range ∘ D.curve j) p φ (m p)) →
        A i j x - A i j y = ∑ p ∈ z, (m p : ℚ)) ∧
  ∀ i j l, i < j → j < l → ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (ψ : TriangleClass (HeegaardFloer.torus (Set.range ∘ D.curve i))
      (HeegaardFloer.torus (Set.range ∘ D.curve j)) (HeegaardFloer.torus (Set.range ∘ D.curve l))
      x.1 y.1 v.1),
    IsWFreeTriangle D.w ψ → ∀ m : D.Surface → ℤ,
      (∀ p ∈ z, IsTriangleMultiplicity p ψ (m p)) →
        A i j x + A j l y - A i l v = ∑ p ∈ z, (m p : ℚ)

/-- The numbers `c i j x` on the generators of all pairs `i < j` are a *shift of levels*:
`c x - c y = 0` whenever a `w`-free class of discs leads from `x` to `y`, and
`c x + c y - c v = 0` whenever a `w`-free class of triangles connects `x`, `y` and `v`.

See more: ozsvath-szabo-knot-invariants p.14 ; ozsvath-szabo-holomorphic-disks p.68
Convention: rational, as the levels are. -/
def IsLevelShift (c : ∀ i j, D.Generator i j → ℚ) : Prop :=
  (∀ i j, i < j → ∀ (x y : D.Generator i j)
    (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.curve i))
      (HeegaardFloer.torus (Set.range ∘ D.curve j)) x.1 y.1),
    IsWFree (Set.range ∘ D.curve i) (Set.range ∘ D.curve j) D.w φ → c i j x - c i j y = 0) ∧
  ∀ i j l, i < j → j < l → ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (ψ : TriangleClass (HeegaardFloer.torus (Set.range ∘ D.curve i))
      (HeegaardFloer.torus (Set.range ∘ D.curve j)) (HeegaardFloer.torus (Set.range ∘ D.curve l))
      x.1 y.1 v.1),
    IsWFreeTriangle D.w ψ → c i j x + c j l y - c i l v = 0

end MultiDiagram

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n}

/-- The property `Q` *holds for generic families over the triangles* with the paths `J` at the
vertices: for every triple `i < j < l` of families there is a set of families of nearly symmetric
structures over the triangle that is generic for the paths of its three pairs, and `Q` holds for
any two choices `K`, `K'` of one family from each of these sets.

See more: ozsvath-szabo-holomorphic-disks p.70 ; ozsvath-szabo-holomorphic-disks p.75
Convention: two choices are compared, as independence of the family needs; they may have different corner sizes; the families of different triples are chosen independently; only the triples `i < j < l` matter. -/
def HoldsForGenericTriangleFamilies (Δ : MultiAnalyticData D)
    (J : Fin n → Fin n → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (Q : (Fin n → Fin n → Fin n → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) →
      (Fin n → Fin n → Fin n → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop) : Prop :=
  ∃ F : Fin n → Fin n → Fin n → (ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop,
    (∀ i j l, i < j → j < l → HoldsForGenericTriangleFamily (Set.range ∘ D.curve i)
      (Set.range ∘ D.curve j) (Set.range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric
      (J i j) (J j l) (J i l) (F i j l)) ∧
    ∀ K K', (∀ i j l, i < j → j < l → F i j l (K i j l)) →
      (∀ i j l, i < j → j < l → F i j l (K' i j l)) → Q K K'

end MultiAnalyticData

end FloerAnalysis
