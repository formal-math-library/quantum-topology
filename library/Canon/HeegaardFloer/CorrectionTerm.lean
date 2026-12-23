/-
The correction term of a Spin^c structure on a rational homology three-sphere.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.HeegaardFloer.InfinityImage
import Canon.HeegaardFloer.IntegralHomology
import Canon.Manifold3.RationalHomologySphere

/-!
# The correction term

The plus homology of a rational homology sphere is absolutely graded, and its correction term is
the least degree of a non-torsion class in it that comes from `HF^∞`.  It is the number read from
every diagram, so it is one number by definition; that there is such a number is a theorem.  Over
the integers it is read from the diagrams whose signed counts give complexes, as all are by a
theorem.

## Main definitions

* `FloerAnalysis.IsCorrectionTerm o t d`: `d` is `d(Y, t)`, with integer coefficients.
* `FloerAnalysis.IsCorrectionTermModTwo o t d`: the same over the field with two elements.
-/

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FloerAnalysis

open HeegaardFloer

/-- The number `d` is the bottom of the tower of the plus complex with integer coefficients `c`,
`[x, i]` having the degree `M x + a + 2 i`: the least degree of a homogeneous class of infinite
order that comes from the infinity complex. -/
def IsTowerBottomIntegral {G : Type*} (c : G → G → ℤ → ℤ) (M : G → ℤ) (a d : ℚ) : Prop :=
  IsLeastFreeDegree (levelPlusPiece c M) (levelInfinityImage c) a d

/-- The number `d` is the bottom of the tower of the plus complex with coefficients `c` in the field
with two elements, `[x, i]` having the degree `M x + a + 2 i`: the least degree of a non-zero
homogeneous class that comes from the infinity complex. -/
def IsTowerBottomModTwo {G : Type*} (c : G → G → ℤ → ZMod 2) (M : G → ℤ) (a d : ℚ) : Prop :=
  IsLeastFreeDegree (levelPlusPiece c M) (levelInfinityImage c) a d

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- The correction term of `t` may be read from the diagram `D`: it has positive genus and is
admissible for the infinity flavour. -/
def IsCorrectionTermDiagram {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : Prop :=
  0 < D.genus ∧ D.IsAdmissibleFor .infinity t

/-- There is a diagram from which the correction term of `t` may be read, and every such diagram has
the property `P`. -/
def HoldsOnEveryDiagram (o : Manifold.Orientation (𝓡 3) Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (P : AnalyticDiagram o → Prop) : Prop :=
  (∃ D : AnalyticDiagram o, IsCorrectionTermDiagram D t) ∧
    ∀ D : AnalyticDiagram o, IsCorrectionTermDiagram D t → P D

/-- The signed counts of the diagram `D` give complexes of the generators of `t`: for all
orientations, at generic paths, they square to zero and reduce to the counts modulo two. -/
def HasSignedComplexes {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : Prop :=
  ∀ or : D.Orientations, D.HoldsForGenericPath fun J =>
    (∀ v, levelDifferential (integralCoefficients or J (D.spinGenerators t)) infinityPairLevels
      (levelDifferential (integralCoefficients or J (D.spinGenerators t)) infinityPairLevels v) =
        0) ∧
    ∀ (x y : D.spinGenerators t) (n : ℤ),
      (integralCoefficients or J (D.spinGenerators t) x y n : ZMod 2) =
        levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint
          J (x.1 : D.SymProduct) (y.1 : D.SymProduct) n

/-- The number `d` is read from the diagram `D` in the degrees `deg`: for all orientations, at
generic paths, it is the bottom of the tower of `HF⁺` of `t` over the integers. -/
def IsReadFrom (deg : DegreeFamily) {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (d : ℚ) : Prop :=
  D.gradingIndeterminacy (D.spinGenerators t) = 0 ∧
    ∀ or : D.Orientations, D.HoldsForGenericPath fun J =>
      ∃ (M : D.Generator → ℤ) (a : ℚ), IsLiftedGrading deg D t M a ∧
        IsTowerBottomIntegral (integralCoefficients or J (D.spinGenerators t)) (fun x => M x) a d

/-- The rational `d` is the *correction term* `d(Y, t)` of the rational homology sphere `(Y, o)`
and the `Spin^c` structure `t`: the least absolute degree of a homogeneous element of infinite
order of `HF⁺(Y, t)` with integer coefficients in the image of `π : HF^∞(Y, t) → HF⁺(Y, t)`.

See more: ozsvath-szabo-absolutely-graded-floer p.22 ; kitayama-survey-thurston-norm p.21
Convention: the number that every choice gives: any absolute grading, any diagram of positive genus admissible for the infinity flavour whose signed counts give complexes, as all do by a theorem, any orientations and generic path; so it is unique by definition, while its existence is the theorem that it is well defined. -/
def IsCorrectionTerm (o : Manifold.Orientation (𝓡 3) Y) (t : Manifold.VectorFieldClass (𝓡 3) Y)
    (d : ℚ) : Prop :=
  Manifold3.IsRationalHomologySphere (𝓡 3) Y ∧ (∃ deg : DegreeFamily, IsAbsoluteGrading deg) ∧
    (∃ D : AnalyticDiagram o, IsCorrectionTermDiagram D t ∧ HasSignedComplexes D t) ∧
    ∀ (deg : DegreeFamily) (D : AnalyticDiagram o), IsAbsoluteGrading deg →
      IsCorrectionTermDiagram D t → HasSignedComplexes D t → IsReadFrom deg D t d

/-- The rational `d` is the *correction term* `d(Y, t)` of the rational homology sphere `(Y, o)` and
the `Spin^c` structure `t`, read over the field with two elements: the least absolute degree of a
non-zero homogeneous element of `HF⁺(Y, t)` in the image of `π : HF^∞(Y, t) → HF⁺(Y, t)`.

See more: ozsvath-szabo-absolutely-graded-floer p.22 ; hendricks-manolescu-involutive-heegaard-floer p.5
Convention: for a rational homology sphere `Y` only; on any other `Y` no `d` is one, even for torsion `t`. It is the number that any absolute grading, any diagram of positive genus admissible for the infinity flavour and any generic path give, as for `FloerAnalysis.IsCorrectionTerm`. -/
def IsCorrectionTermModTwo (o : Manifold.Orientation (𝓡 3) Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (d : ℚ) : Prop :=
  Manifold3.IsRationalHomologySphere (𝓡 3) Y ∧ (∃ deg : DegreeFamily, IsAbsoluteGrading deg) ∧
    ∀ deg : DegreeFamily, IsAbsoluteGrading deg →
      HoldsOnEveryDiagram o t fun D => D.gradingIndeterminacy (D.spinGenerators t) = 0 ∧
        D.HoldsForGenericPath fun J =>
          ∃ (M : D.Generator → ℤ) (a : ℚ), IsLiftedGrading deg D t M a ∧
            IsTowerBottomModTwo
              (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
                (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J
                (x.1 : D.SymProduct) (y.1 : D.SymProduct))
              (fun x => M x) a d

end FloerAnalysis
