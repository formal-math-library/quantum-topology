/-
The plus and the infinity homology of a diagram over the integers, and the signed counts.
-/
import Canon.HeegaardFloer.IntegralHomology

/-!
# The plus and the infinity homology over the integers

The complexes of a diagram over the integers are spanned by pairs `[x, i]` of a generator and a
level; the differential counts the rigid disks with their signs.  The pairs with `i ≥ 0` give the
plus homology and all pairs the infinity homology.

## Main definitions

* `FloerAnalysis.integralCoefficients or J G`: the signed counts of disks between generators in
  `G`, the coefficients of the complexes over the integers.
* `FloerAnalysis.plusHomology or J G`, `FloerAnalysis.infinityHomology or J G`: `HF⁺` and `HF^∞`
  over the integers of the generators in `G`.
-/

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FloerAnalysis

open HeegaardFloer

/-- In a model `X` of the symmetric product, with quotient map `q`, the coefficient at `x`, `y` and
`n` is the count of the classes from `x` to `y` at multiplicity `n`, with the signs `w`. -/
def integralCoefficients.model {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (z : S)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (w : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      WhitneyClass (torus.model q a) (torus.model q b) (x : X) y →
        Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ)
    (G : Set ↥(torus.model q a ∩ torus.model q b)) : G → G → ℤ → ℤ :=
  fun x y => AnalyticDiagram.integralHomology.count q a b z J x.1 y.1 (w x.1 y.1)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- The *coefficients over the integers* of the complexes of the generators in `G`: at `x`, `y` and
`n` the signed count of the rigid disks from `x` to `y` of multiplicity `n` at the basepoint, for
the orientations `or` and the path `J`, that is, the sum of the signs of the unparametrised
`J`-holomorphic disks over the classes from `x` to `y` of Maslov index one and multiplicity `n`.

See more: ozsvath-szabo-holomorphic-disks p.40
Convention: the counts of `integralHomology` for any diagram, path and set `G`: zero at negative `n`, a disk without a sign adds zero, a sum with infinitely many non-zero terms is zero; the source's for an admissible diagram, a generic path and the generators of one structure, where none of these occurs. -/
def integralCoefficients (or : D.Orientations) (J : D.StructurePath)
    (G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper))) :
    G → G → ℤ → ℤ :=
  integralCoefficients.model SymmetricProductSpace.mk (Set.range ∘ D.lower)
    (Set.range ∘ D.upper) D.basepoint J (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) G

/-- The *plus homology* `HF⁺` over the integers of the generators in `G` of the diagram: the
homology of the complex spanned by the pairs `[x, i]` with `i ≥ 0`, a module over `ℤ[U]`.

See more: ozsvath-szabo-holomorphic-disks p.40 ; ozsvath-szabo-absolutely-graded-floer p.11
Convention: by definition the value at the plus flavour of `HeegaardFloer.AnalyticDiagram.integralHomology`, for any path and set of generators, with its defaults; it is the source's group for a generic path, an admissible diagram and the generators of one structure. -/
abbrev plusHomology (or : D.Orientations) (J : D.StructurePath)
    (G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper))) : ModuleCat ℤ[X] :=
  D.integralHomology or J .plus G

/-- The *infinity homology* `HF^∞` over the integers of the generators in `G` of the diagram: the
homology of the complex spanned by all the pairs `[x, i]`, a module over `ℤ[U]`.

See more: ozsvath-szabo-holomorphic-disks p.40 ; ozsvath-szabo-absolutely-graded-floer p.11
Convention: by definition the value at the infinity flavour of `HeegaardFloer.AnalyticDiagram.integralHomology`, for any path and set of generators, with its defaults; it is the source's group for a generic path, a strongly admissible diagram and the generators of one structure. -/
abbrev infinityHomology (or : D.Orientations) (J : D.StructurePath)
    (G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper))) : ModuleCat ℤ[X] :=
  D.integralHomology or J .infinity G

end FloerAnalysis
