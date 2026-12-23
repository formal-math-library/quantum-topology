/-
The natural map from `HF^∞` to `HF⁺` of a diagram, its image, and the bottom of its tower.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.HeegaardFloer.InfinityImage.Homology
import Canon.HeegaardFloer.RelativeGrading
import Canon.Manifold3.RationalHomologySphere

/-!
# The natural map from the infinity flavour to the plus flavour

The complex of the plus flavour of a diagram is the quotient of that of the infinity flavour by the
pairs `[x, i]` with `i < 0`.  The quotient map induces `π : HF^∞ → HF⁺`, whose image carries the
tower of `HF⁺`; in the absolute grading the correction term is the bottom of that tower.

The algebra is that of a coefficient `c x y n` for two generators and a multiplicity, in any ring,
and is kept in helpers; the notions are its values at the signed counts of a diagram, whose homology
is `FloerAnalysis.plusHomology` and `FloerAnalysis.infinityHomology`.

## Main definitions

* `FloerAnalysis.plusPiece or J G M k`, `FloerAnalysis.infinityPiece or J G M k`: the parts of
  degree `k` of `HF⁺` and `HF^∞` over the integers of the generators in `G`.
* `FloerAnalysis.MapsToPlus or J G h g`: `π` sends the class `h` to the class `g`.
* `FloerAnalysis.infinityImage or J G`: the image of `π`.
* `FloerAnalysis.IsTowerBottom or J t d`: on a rational homology sphere `d` is the least absolute
  degree of a homogeneous non-torsion class in that image, for the generators of `t`.
-/

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FloerAnalysis

open HeegaardFloer

/-- The levels `i ≥ 0` of the pairs `[x, i]` that span the complex of the plus flavour. -/
abbrev plusPairLevels : Set ℤ :=
  Flavour.plus.levels

/-- The levels of the pairs `[x, i]` that span the complex of the infinity flavour: every `i`. -/
abbrev infinityPairLevels : Set ℤ :=
  Flavour.infinity.levels

section Levels

variable {R : Type*} [CommRing R] {G : Type*}

variable (R G) in
/-- The quotient map from the module on all pairs `[x, i]` to the module on those with `i ≥ 0`. -/
def plusProjection :
    (G × infinityPairLevels →₀ R) →ₗ[R] (G × plusPairLevels →₀ R) :=
  open Classical in
  Finsupp.linearCombination R fun p : G × infinityPairLevels =>
    if h : (p.2 : ℤ) ∈ plusPairLevels then Finsupp.single (p.1, ⟨(p.2 : ℤ), h⟩) 1 else 0

/-- The classes of degree `k` of the plus complex with coefficients `c`, `[x, i]` having the degree
`M x + 2 i`. -/
def levelPlusPiece (c : G → G → ℤ → R) (M : G → ℤ) (k : ℤ) :
    AddSubgroup (levelHomology c plusPairLevels) :=
  homologyPiece (lowerLevel R G plusPairLevels) (levelDifferential (L := plusPairLevels) c)
    (levelDegree M) k

/-- The classes of degree `k` of the infinity complex with coefficients `c`, `[x, i]` having the
degree `M x + 2 i`. -/
def levelInfinityPiece (c : G → G → ℤ → R) (M : G → ℤ) (k : ℤ) :
    AddSubgroup (levelHomology c infinityPairLevels) :=
  homologyPiece (lowerLevel R G infinityPairLevels)
    (levelDifferential (L := infinityPairLevels) c) (levelDegree M) k

/-- For the coefficients `c`, some cycle of the infinity complex in the class `h` goes to a cycle
of the plus complex in the class `g` under the quotient by the pairs `[x, i]` with `i < 0`. -/
def LevelMapsToPlus (c : G → G → ℤ → R) (h : levelHomology c infinityPairLevels)
    (g : levelHomology c plusPairLevels) : Prop :=
  ∃ (v : ↥(stableCycles (lowerLevel R G infinityPairLevels)
        (levelDifferential c infinityPairLevels)))
      (w : ↥(stableCycles (lowerLevel R G plusPairLevels)
        (levelDifferential c plusPairLevels))),
    Submodule.Quotient.mk v = h ∧
      (Module.AEval'.of _).symm
          (w : Module.AEval' (lowerLevel R G plusPairLevels)) =
        plusProjection R G ((Module.AEval'.of _).symm
          (v : Module.AEval' (lowerLevel R G infinityPairLevels))) ∧
      Submodule.Quotient.mk w = g

/-- The submodule spanned by the elements to which some element is related by `P`: for the graph of
a linear map, its range. -/
def relationImage {A N : Type*} [AddCommGroup N] [Module R[X] N] (P : A → N → Prop) :
    Submodule R[X] N :=
  Submodule.span R[X] {g | ∃ h, P h g}

/-- The submodule spanned by the classes to which some class of the infinity complex goes. -/
def levelInfinityImage (c : G → G → ℤ → R) :
    Submodule R[X] (levelHomology c plusPairLevels) :=
  relationImage (LevelMapsToPlus c)

/-- The number `d` is the least `k + a` over the degrees `k` of the elements of the parts `piece k`
that lie in the submodule `image` and that no non-zero scalar kills. -/
def IsLeastFreeDegree {N : Type*} [AddCommGroup N] [Module R[X] N] (piece : ℤ → AddSubgroup N)
    (image : Submodule R[X] N) (a d : ℚ) : Prop :=
  IsLeast {q : ℚ | ∃ (k : ℤ) (g : N),
    g ∈ piece k ∧
      g ∈ image ∧
      (∀ r : R, r ≠ 0 → Polynomial.C r • g ≠ 0) ∧
      q = k + a} d

/-- The number `d` is the least such degree for the plus complex and that submodule. -/
def IsLevelTowerBottom (c : G → G → ℤ → R) (M : G → ℤ) (a d : ℚ) : Prop :=
  IsLeastFreeDegree (levelPlusPiece c M) (levelInfinityImage c) a d

end Levels

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- The *part of degree* `k` *of* `HF⁺` over the integers of the generators in `G` of the diagram,
for a relative grading `M` of them by the integers: the classes of the cycles on pairs `[x, i]`
with `M x + 2 i = k`.

See more: ozsvath-szabo-holomorphic-disks p.34 ; ozsvath-szabo-absolutely-graded-floer p.11 ; ozsvath-szabo-holomorphic-disks p.41
Convention: only for an indeterminacy zero, as for a torsion structure, where the relative grading is one by the integers; `U` lowers it by two; the homology and its defaults are those of `HeegaardFloer.AnalyticDiagram.integralHomology`. -/
def plusPiece (or : D.Orientations) (J : D.StructurePath)
    (G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
    (M : {M : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) → ℤ //
      D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0})
    (k : ℤ) : AddSubgroup (plusHomology or J G) :=
  levelPlusPiece (integralCoefficients or J G) (fun x => M.1 x) k

/-- The *part of degree* `k` *of* `HF^∞` over the integers of the generators in `G` of the
diagram, for a relative grading `M` of them by the integers: the classes of the cycles on pairs
`[x, i]`, any `i`, with `M x + 2 i = k`.

See more: ozsvath-szabo-holomorphic-disks p.34 ; ozsvath-szabo-absolutely-graded-floer p.11 ; ozsvath-szabo-holomorphic-disks p.41
Convention: only for an indeterminacy zero, as for a torsion structure; `U` lowers the degree by two; the homology and its defaults are those of `HeegaardFloer.AnalyticDiagram.integralHomology`. -/
def infinityPiece (or : D.Orientations) (J : D.StructurePath)
    (G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
    (M : {M : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) → ℤ //
      D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0})
    (k : ℤ) : AddSubgroup (infinityHomology or J G) :=
  levelInfinityPiece (integralCoefficients or J G) (fun x => M.1 x) k

/-- The *natural map* `π : HF^∞ → HF⁺` of the diagram over the integers sends the class `h` to the
class `g`: some cycle of `CF^∞` in `h` goes to a cycle of `CF⁺` in `g` under the quotient by the
pairs `[x, i]` with `i < 0`.

See more: ozsvath-szabo-absolutely-graded-floer p.11 ; ozsvath-szabo-holomorphic-disks p.40
Convention: given as the graph of the map, for any diagram, path and generators with the defaults of `HeegaardFloer.AnalyticDiagram.integralHomology`; when the counts at each pair are finite in number, as for an admissible diagram, the quotient is a chain map and every class has one value. -/
def MapsToPlus (or : D.Orientations) (J : D.StructurePath)
    (G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
    (h : infinityHomology or J G) (g : plusHomology or J G) : Prop :=
  LevelMapsToPlus (integralCoefficients or J G) h g

/-- The *image of* `π : HF^∞ → HF⁺` of the diagram over the integers, a submodule of the homology
of the plus complex.

See more: ozsvath-szabo-absolutely-graded-floer p.22 ; ozsvath-szabo-absolutely-graded-floer p.11
Convention: the submodule spanned by the values of `π`, which are already one when `π` is a map. -/
def infinityImage (or : D.Orientations) (J : D.StructurePath)
    (G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper))) :
    Submodule ℤ[X] (plusHomology or J G) :=
  relationImage fun (h : infinityHomology or J G) (g : plusHomology or J G) =>
    MapsToPlus or J G h g

variable [CompactSpace Y]

/-- The bottom of the tower in the degrees `deg`: some lift `deg x = M x + a` has `d` as the least
`k + a` of a non-torsion class of `HF⁺` of degree `k` in the image of `π`. -/
def IsTowerBottomIn (deg : DegreeFamily) (or : D.Orientations) (J : D.StructurePath)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (d : ℚ) : Prop :=
  ∃ (M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators t) M ∧
      D.gradingIndeterminacy (D.spinGenerators t) = 0}) (a : ℚ),
    IsLiftedGrading deg D t M.1 a ∧
      IsLeastFreeDegree (plusPiece or J (D.spinGenerators t) M)
        (infinityImage or J (D.spinGenerators t)) a d

/-- The bottom of the tower of the structure `t` is read from the diagram `D` at the path `J`: the
manifold is a rational homology sphere, the diagram has positive genus and is admissible for the
infinity flavour, and the path is generic. -/
def IsTowerDatum (D : AnalyticDiagram o) (J : D.StructurePath)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : Prop :=
  Manifold3.IsRationalHomologySphere (𝓡 3) Y ∧ 0 < D.genus ∧ D.IsAdmissibleFor .infinity t ∧
    J ∈ GenericPaths D

/-- The rational `d` is the *bottom of the tower* of `HF⁺(Y, t)` for a rational homology sphere `Y`:
in the absolute grading, the least degree of a homogeneous element of infinite order of `HF⁺(Y, t)`
over the integers that is in the image of `π`.  The homology is that of the generators of `t` of an
admissible diagram, for a system of orientations and a generic path; the number that all these
choices give is `FloerAnalysis.IsCorrectionTerm`.

See more: ozsvath-szabo-absolutely-graded-floer p.22 ; kitayama-survey-thurston-norm p.21
Convention: read from one diagram of positive genus admissible for the infinity flavour, system of orientations and generic path, which the source's notation leaves out; by a theorem all of them give `d(Y, t)`; "the" absolute grading means that there is one and that each gives `d`. -/
def IsTowerBottom (or : D.Orientations) (J : D.StructurePath)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (d : ℚ) : Prop :=
  IsTowerDatum D J t ∧ (∃ deg : DegreeFamily, IsAbsoluteGrading deg) ∧
    ∀ deg : DegreeFamily, IsAbsoluteGrading deg → IsTowerBottomIn deg or J t d

end FloerAnalysis
