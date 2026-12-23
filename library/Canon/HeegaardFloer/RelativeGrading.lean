/-
The relative grading of Heegaard Floer homology and isomorphisms that preserve it.
-/
import Canon.HeegaardFloer.Invariance

/-!
# The relative grading of Heegaard Floer homology

The generators of one `Spin^c` structure `s` of a pointed Heegaard diagram carry a relative
grading with values in the integers modulo the indeterminacy `d` of the expression
`μ(φ) - 2 n_z(φ)`, and with it the pairs `[x, i]` of a generator and a level; for a torsion
structure `d` is zero and this is a relative grading by the integers.  The grading is recorded by
an integer valued function on the generators, which matters modulo `d` and up to a constant, and
the graded pieces of the homology are the classes of the cycles supported in one residue of
degrees.

## Main definitions

* `HeegaardFloer.homologyPiece U δ gr k`: the classes of degree `k` in the homology of a complex
  with a graded basis.
* `HeegaardFloer.HasRelativelyGradedEquiv P Q`: two graded modules are isomorphic as relatively
  graded modules.
* `HeegaardFloer.AnalyticDiagram.gradingIndeterminacy D G`: the indeterminacy of the relative
  grading of the generators in `G`.
* `HeegaardFloer.AnalyticDiagram.IsRelativeGrading D G M`: the function `M` gives the relative
  grading of the generators in `G`.
* `HeegaardFloer.AnalyticDiagram.homologyDegree D J f G M k`: the part of degree `k` of the
  homology of a flavour.
* `HeegaardFloer.IsSpinPlusHomology o s P`: a graded module is `HF⁺(Y, s)` as a relatively graded
  module.
-/

open scoped Manifold ContDiff Polynomial

namespace HeegaardFloer

section Algebra

variable {R : Type*} [CommRing R] {B : Type*}

/-- The part of degree `k` of the homology of an endomorphism `δ` of the free module on a basis
`B` with degrees `gr`, the homology being a module over `R[X]` through `U`: the subgroup of the
classes of the cycles that are combinations of basis elements of degree `k`.

See more: standard textbooks
Convention: for any endomorphisms and degrees; it is the summand of degree `k` when `δ` and `U` are homogeneous and commute. -/
noncomputable def homologyPiece (U δ : Module.End R (B →₀ R)) (gr : B → ℤ) (k : ℤ) :
    AddSubgroup (polynomialHomology U δ) :=
  AddSubgroup.closure {h | ∃ v : ↥(stableCycles U δ),
    (Module.AEval'.of U).symm (v : Module.AEval' U) ∈ Finsupp.supported R R {b | gr b = k} ∧
      Submodule.Quotient.mk v = h}

/-- The `R[X]`-modules `V` and `W` with the graded pieces `P` and `Q` are *isomorphic as relatively
graded modules*: some linear bijection carries the piece of degree `k` onto the piece of degree
`k + c` for every `k`, with one integer `c`.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.25 ; standard
Convention: a relative grading is a grading up to one additive constant. -/
def HasRelativelyGradedEquiv {V W : Type*} [AddCommGroup V] [Module R[X] V] [AddCommGroup W]
    [Module R[X] W] (P : ℤ → AddSubgroup V) (Q : ℤ → AddSubgroup W) : Prop :=
  ∃ (φ : V ≃ₗ[R[X]] W) (c : ℤ), ∀ (k : ℤ) (h : V), h ∈ P k ↔ φ h ∈ Q (k + c)

end Algebra

section Classes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The indeterminacy of the relative grading in a model `X` of the symmetric product with
quotient map `q`: the non-negative generator of the ideal of `ℤ` spanned by the integers
`μ(ψ) - 2 n_z(ψ)` of the classes `ψ` of Whitney disks from a point of `G` to itself. -/
noncomputable def gradingIndeterminacyModel (q : (Fin d → S) → X) (a b : Fin d → Set S) (z : S)
    (G : Set ↥(torus.model q a ∩ torus.model q b)) : ℕ :=
  (Submodule.IsPrincipal.generator (Ideal.span {k : ℤ | ∃ x ∈ G,
    ∃ (ψ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (x : X)) (μ n : ℤ),
      HasClassMaslovIndex q a b ψ μ ∧ HasClassMultiplicity q a b z ψ n ∧
        k = μ - 2 * n})).natAbs

/-- The function `M` has the differences of a relative grading on `G`: for every two points of `G`
and every class `φ` from one to the other with index `μ` and multiplicity `n`, the difference
`M x - M y` is congruent to `μ - 2 n` modulo `d`. -/
def HasGradingDifferences {P : Type*} {C : P → P → Type*} (G : Set P)
    (index multiplicity : ∀ x y, C x y → ℤ → Prop) (d : ℕ) (M : P → ℤ) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : C x y) (μ n : ℤ), index x y φ μ → multiplicity x y φ n →
    M x - M y ≡ μ - 2 * n [ZMOD (d : ℤ)]

/-- The relative grading in a model `X` of the symmetric product with quotient map `q`: for every
class `φ` of Whitney disks from `x` to `y`, both in `G`, the difference `M x - M y` is congruent
to `μ(φ) - 2 n_z(φ)` modulo the indeterminacy. -/
def IsRelativeGradingModel (q : (Fin d → S) → X) (a b : Fin d → Set S) (z : S)
    (G : Set ↥(torus.model q a ∩ torus.model q b))
    (M : ↥(torus.model q a ∩ torus.model q b) → ℤ) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G,
    ∀ (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)) (μ n : ℤ),
      HasClassMaslovIndex q a b φ μ → HasClassMultiplicity q a b z φ n →
      M x - M y ≡ μ - 2 * n [ZMOD (gradingIndeterminacyModel q a b z G : ℤ)]

end Classes

/-- The degree `M x + 2 i` of the pair `[x, i]` of a generator and a level. -/
def levelDegree {G : Type*} {L : Set ℤ} (M : G → ℤ) (p : G × L) : ℤ :=
  M p.1 + 2 * (p.2 : ℤ)

/-- The residue of the degree `M x + 2 i` of the pair `[x, i]` modulo `d`, in `[0, d)` for
positive `d` and the degree itself for `d = 0`. -/
def levelResidue {G : Type*} {L : Set ℤ} (d : ℕ) (M : G → ℤ) (p : G × L) : ℤ :=
  levelDegree M p % d

namespace AnalyticDiagram

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)

/-- The *indeterminacy* `d` *of the relative grading* of the generators in `G`: the non-negative
integer with `d ℤ` spanned by the numbers `μ(ψ) - 2 n_z(ψ)` of the classes `ψ` of Whitney disks
from a generator in `G` to itself, which is `0` when all of them vanish.

See more: ozsvath-szabo-holomorphic-disks p.37
Convention: all classes from a generator to itself enter, not only the periodic ones, of `n_z = 0`: the same where `n_z(ψ) [Σ]` can be subtracted, and needed in genus one, which has no sphere class; that `d = d(s)` is Theorem 4.9, which the definition does not use. -/
noncomputable def gradingIndeterminacy (G : Set D.Generator) : ℕ :=
  gradingIndeterminacyModel SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
    D.basepoint G

/-- The function `M` gives the *relative grading* of the generators in `G`: for every class `φ`
of Whitney disks between two of them, from `x` to `y`, one has
`M x - M y ≡ μ(φ) - 2 n_z(φ)` modulo the indeterminacy of `G`, with equality when this
indeterminacy is zero.  Here `μ(φ)` is the Maslov index `HeegaardFloer.IsMaslovIndex` of the
class and `n_z(φ)` its intersection number with the divisor of the basepoint `z`.

See more: ozsvath-szabo-holomorphic-disks p.33 ; ozsvath-szabo-holomorphic-disks p.37
Convention: a function whose differences are the source's relative grading, lifted to integers and taken modulo the indeterminacy; on the generators of one `Spin^c` structure it exists and is unique up to a constant and multiples of the indeterminacy, which is not part of the definition. -/
def IsRelativeGrading (G : Set D.Generator) (M : D.Generator → ℤ) : Prop :=
  HasGradingDifferences
    (C := fun x y : D.Generator => WhitneyClass (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct))
    G (fun _ _ φ => IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ)
    (fun _ _ φ => HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint φ)
    (gradingIndeterminacyModel SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint G) M

/-- The part of degree `k` of the Floer homology of flavour `f` for the generators in `G`, for a
relative grading `M` of them: the pair `[x, i]` has degree `M x + 2 i`, taken modulo the
indeterminacy `d` of `G`, and the part is that of the classes of the cycles on pairs of degree
congruent to `k`.

See more: ozsvath-szabo-holomorphic-disks p.34 ; ozsvath-szabo-holomorphic-disks p.40
Convention: `U` then lowers the degree by two; degrees are integers that count modulo `d`, so for `d = 0` this is the relative grading by the integers; the homology and its defaults are those of `HeegaardFloer.AnalyticDiagram.homology`. -/
noncomputable def homologyDegree (J : D.StructurePath) (f : Flavour) (G : Set D.Generator)
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M}) (k : ℤ) :
    AddSubgroup (D.homology J f G) :=
  homologyPiece (lowerLevel (ZMod 2) G f.levels)
    (levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)) f.levels)
    (levelResidue (D.gradingIndeterminacy G) fun x : G => M.1 x)
    (k % D.gradingIndeterminacy G)

end AnalyticDiagram

/-- The module `V`, with the graded pieces `P`, is the *relatively graded plus homology*
`HF⁺(Y, s)` of the oriented manifold `(Y, o)` in the `Spin^c` structure `s`, over the field with
two elements: for a pointed diagram admissible for `s` and a generic path, the generators of `s`
have a relative grading, by the integers modulo its indeterminacy, for which `V` is isomorphic to
the homology of `CF⁺` on these generators as a relatively graded module over `F₂[U]`.

See more: ozsvath-szabo-holomorphic-disks p.33 ; ozsvath-szabo-holomorphic-disks p.40
See more: ozsvath-szabo-holomorphic-disks p.36
Convention: it holds when some admissible diagram and grading give `V` for a generic path; that all diagrams and gradings do is the invariance theorem, which the definition does not use. A grading modulo `d` is given by pieces indexed by the integers that repeat with period `d`. -/
def IsSpinPlusHomology {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y) {V : Type*}
    [AddCommGroup V] [Module (ZMod 2)[X] V] (P : ℤ → AddSubgroup V) : Prop :=
  ∃ D : AnalyticDiagram o, D.IsAdmissibleFor .plus s ∧ D.HoldsForGenericPath fun J =>
    ∃ M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators s) M},
      HasRelativelyGradedEquiv (R := ZMod 2) P (D.homologyDegree J .plus (D.spinGenerators s) M)

end HeegaardFloer
