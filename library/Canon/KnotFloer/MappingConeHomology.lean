/-
The homology of the mapping cones of the surgery formulas in knot Floer homology.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.HeegaardFloer.RelativeGrading
import Canon.KnotFloer.MappingCone

/-!
# The homology of the surgery mapping cones

## Main definitions

* `KnotFloer.coneHomology C e s step`: the homology of the mapping cone of a knot complex `C`
  as a module over `F₂[U]`.
* `KnotFloer.coneHomologyDegree C e s step k`: its part of degree `k` in the relative grading of
  the cone.
* `KnotFloer.IsKnotComplex K D z J C`: `C` is the complex `CFK^∞(K)` of a doubly pointed diagram
  and a path of almost complex structures.
* `KnotFloer.HoldsForKnotComplex K D z P`: `D` and `z` are a doubly pointed diagram of `K`, and for
  a generic path the complex `CFK^∞(K)` on the triples `[x, i, j]`, filtered by the pairs `(i, j)`,
  is a knot complex with the property `P`.
* `KnotFloer.IsSecondBasepoint K D z`: with `z`, the pointed diagram `D` of the three-sphere is a
  doubly pointed diagram of the knot `K`.
-/

open scoped Manifold ContDiff Polynomial

open Metric (sphere)

namespace KnotFloer

open HeegaardFloer

variable {G : Type*}

/-- The homology of the mapping cone of `D : ⊕ₙ (n, A⁺_{s n}) → ⊕ₙ (n, B⁺)` of the knot complex
`C`, as a module over `F₂[U]` whose variable acts as multiplication by `U` in every copy.  The cone
is a complex and `U` commutes with its differential, so this is the cycles modulo the boundaries.
The maps `h` end in the flip equivalence `e`.  The relative grading is
`KnotFloer.coneHomologyDegree`.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.25
See more: gainullin-knots-complements p.8
Convention: the flip equivalence is an argument, any: the sources' is not explicit and for knots in the three-sphere all are homotopic, giving isomorphic homology; `s`, `step` are those of `KnotFloer.coneDifferential`, for its two cones. -/
noncomputable def coneHomology (C : KnotComplex G) (e : FlipEquivalence C) (s : ℤ → ℤ)
    (step : ℤ) : ModuleCat (ZMod 2)[X] :=
  polynomialHomology (coneU C s) (coneDifferential C e s step)

/-- The part of degree `k` of the homology of the mapping cone of `C`, for the relative grading
`KnotFloer.coneGrading`, which is the Maslov grading of `C` up to a constant on every copy and in
which, for `step ≠ 0`, every `v` and every `h` lowers the degree by one.  Only differences of degrees
within one class of labels have a meaning: the grading is determined by this property up to one
constant on each class.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.25
See more: gainullin-knots-complements p.8
Convention: relative, one free constant per class of labels modulo `step`, normalised as `KnotFloer.coneGrading`: labels themselves with `step = ±n` give the source's degrees on `X⁺(±n)`; labels `i + m k` with `step = 1` give those of `X⁺_i(m)` for `0 ≤ i < m`, one less for `m < i ≤ 0`. -/
noncomputable def coneHomologyDegree (C : KnotComplex G) (e : FlipEquivalence C) (s : ℤ → ℤ)
    (step k : ℤ) : AddSubgroup (coneHomology C e s step) :=
  homologyPiece (coneU C s) (coneDifferential C e s step) (coneGrading C s step) k

/-- With the point `z` of its surface as second basepoint, the pointed diagram `D` of the
three-sphere is a Heegaard diagram with two basepoints of the knot `K`: in the sphere, on the
handlebodies, surface and circles of `D`, the knot meets the surface exactly in the two images,
passing from the lower to the upper handlebody at the first basepoint and back at `z`, and is
pushed off the circles in each handlebody.

See more: gainullin-knots-complements p.7
See more: manolescu-ozsvath-sarkar-combinatorial p.7
Convention: the knot leaves the lower handlebody at the basepoint of `D`, the point whose multiplicity `U` counts, and returns at `z`. -/
def IsSecondBasepoint (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface) : Prop :=
  Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
    (fun i => D.inclusion ∘ D.upper i) ![D.inclusion D.basepoint] ![D.inclusion z] K

/-- The complex `C` is `CFK^∞(K)` for the diagram `D` of the three-sphere, the second basepoint
`z` and the path `J` of almost complex structures.  Its generators are the points `x` of
`T_α ∩ T_β`, so that `CFK^∞` has the basis `[x, i, j]` with `j - i = A(x)`; the differential counts
the disks of Maslov index one, one of multiplicities `n_w` and `n_z` lowering `i` by `n_w` and `j`
by `n_z`; and the Maslov and Alexander gradings are the normalised ones of `K`.

See more: gainullin-knots-complements p.7
See more: ozsvath-szabo-knot-floer-integer-surgeries p.9
Convention: coefficients in the field with two elements; a triple `[x, i, j]` is written as the pair of `x` and `i`; what is asked of `J` is what `HeegaardFloer.IsKnotFilteredComplex` asks. -/
def IsKnotComplex (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface) (J : D.StructurePath)
    (C : KnotComplex ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper))) : Prop :=
  ∃ pieces filtration, IsKnotFilteredComplex (Set.range ∘ D.lower) (Set.range ∘ D.upper)
    D.basepoint z J K C.maslov C.alexander C.differential pieces filtration

/-- The property `P` of knot complexes *holds of the knot complex* `CFK^∞(K)` of the diagram `D` of
the three-sphere with second basepoint `z`.  The two basepoints make `D` a diagram of `K`, and for a
generic path `J` of almost complex structures the points of `T_α ∩ T_β` have a Maslov grading `M`
and an Alexander grading `A`, normalised by `K`.  For all such gradings the complex `CFK^∞(K)` is
that of a knot complex `C` with the Maslov grading `M`, and `C` has the property `P`:

* its generators are the triples `[x, i, j]` with `A(x) + (i - j) = 0`, which `C` writes `[x, i]`;
* it is filtered by the pairs `(i, j)`, so that `C{S}` has the `[x, i, j]` with `(i, j)` in `S`;
* `∂[x, i, j]` is the sum of `#(M_J(φ) / ℝ) · [y, i - n_w(φ), j - n_z(φ)]` over the classes `φ` of
  Whitney disks of Maslov index one from `x` to any `y`, where `w` is the basepoint of `D`.

See more: gainullin-knots-complements p.7
See more: ozsvath-szabo-holomorphic-disks p.33
See more: ozsvath-szabo-knot-floer-integer-surgeries p.15
Convention: generic is that of `HeegaardFloer.AnalyticDiagram.HoldsForGenericPath`; `P` is asked of every complex that is `CFK^∞(K)` for the path; coefficients in the field with two elements; any diagram with two basepoints, not only one with `w` and `z` beside a circle. -/
def HoldsForKnotComplex (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface)
    (P : KnotComplex ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) → Prop) : Prop :=
  IsSecondBasepoint K D z ∧ D.HoldsForGenericPath fun J =>
    (∃ M A, IsKnotFilteredComplex (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint z J K M A
        (minusDifferential _ _ (fun _ : Fin 1 => D.basepoint) J) (maslovPiece M)
        (IsKnotFilteredComplex.level A)) ∧
      ∀ M A, IsKnotFilteredComplex (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint z J K M A
          (minusDifferential _ _ (fun _ : Fin 1 => D.basepoint) J) (maslovPiece M)
          (IsKnotFilteredComplex.level A) →
        ∃ C : KnotComplex ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
          C.maslov = M ∧
          (∀ x i j, A x + (i - j) = 0 →
            (∀ S hS, (x, i) ∈ (region C S hS).basis ↔ (i, j) ∈ S) ∧
            ∀ y i' j', A y + (i' - j') = 0 →
              infinityDifferential C.differential (Finsupp.single (x, i) 1) (y, i') =
                diskCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) J
                  (x : D.SymProduct) (y : D.SymProduct) fun φ =>
                    HasClassMultiplicity SymmetricProductSpace.mk _ _ D.basepoint φ (i - i') ∧
                      HasClassMultiplicity SymmetricProductSpace.mk _ _ z φ (j - j')) ∧
          P C

/-- The same property as `KnotFloer.HoldsForKnotComplex` of a doubly pointed diagram of `K`, in the
form in which the proofs of the surgery formulas use it, said of knot complexes instead of gradings
and counts of disks.  For a generic path some knot complex is `CFK^∞(K)` for the diagram `D` with
second basepoint `z`, and every one that is has the property `P`. -/
def SurgeryFormula.HoldsForKnotComplex
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface)
    (P : KnotComplex ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) → Prop) : Prop :=
  D.HoldsForGenericPath fun J =>
    (∃ C, IsKnotComplex K D z J C) ∧ ∀ C, IsKnotComplex K D z J C → P C

end KnotFloer

/-- The same property as `KnotFloer.HoldsForKnotComplex`, in the form in which lemmas on cosmetic
surgeries use it. -/
abbrev DehnSurgery.HoldsForKnotComplex := KnotFloer.SurgeryFormula.HoldsForKnotComplex

/-- The same property as `KnotFloer.HoldsForKnotComplex`, in the form in which the surgery formula
with labelled classes uses it. -/
abbrev FarFloer.HoldsForKnotComplex := KnotFloer.SurgeryFormula.HoldsForKnotComplex
