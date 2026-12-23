/-
The absolute rational grading of Heegaard Floer homology in torsion Spin^c structures.
-/
import Canon.HeegaardFloer.RelativeGrading
import Canon.HeegaardFloer.TorsionStructure
import Canon.HeegaardFloer.TwoHandleTriple
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The absolute grading

In a `Spin^c` structure with torsion first Chern class the relative grading of Heegaard Floer
homology has a lift to the rationals.  It is characterised by the degree zero of the bottom of
`HF⁺(S³)` and by the degree `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4` of the maps of cobordisms.  A
cobordism is made of one-, two- and three-handles; the map of the two-handles counts triangles
of a triple, and those of the one- and three-handles pair a generator with one of the two
generators of `S¹ × S²`.  So the second condition is one on classes of triangles and one on sums
with `S¹ × S²`.

## Main definitions

* `FloerAnalysis.DegreeFamily`: rational degrees of the generators of all diagrams.
* `FloerAnalysis.IsLiftedGrading deg D s M a`: the degrees are a relative grading plus a constant.
* `FloerAnalysis.IsRationalGrading deg`: the degrees lift the relative gradings, are the same for
  all diagrams of a manifold, vanish at the bottom of `HF⁺(S³)` and are shifted by cobordisms.
* `FloerAnalysis.IsAbsoluteGrading deg`: the degrees are moreover kept by diffeomorphisms.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold Module

noncomputable section

namespace FloerAnalysis

open HeegaardFloer

/-- A *family of rational degrees* gives a rational number to every generator of every diagram
with analytic data of every closed oriented three-manifold. Just one of these families is an
absolute grading, up to its values where the source gives no degree, by
`AdditionalLemmas.AbsoluteGrading.exists_isAbsoluteGrading_and_eq`.

See more: ozsvath-szabo-absolutely-graded-floer p.12 ; ozsvath-szabo-knot-floer-integer-surgeries p.11
Convention: the generators of all diagrams have their degrees at once, so for one diagram this is the source's function on the generators; it is the data of an absolute grading, on which `FloerAnalysis.IsAbsoluteGrading` puts the conditions; `U⁻ⁱ x` then has the degree of `x` plus `2 i`. -/
abbrev DegreeFamily : Type 1 :=
  ∀ ⦃Y : Type⦄ [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    ⦃o : Manifold.Orientation (𝓡 3) Y⦄ (D : AnalyticDiagram o), D.Generator → ℚ

section Diagram

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The integer function `M` shifted by the rational `a` is a *lift* of the relative grading that
gives the degrees `deg`, in a structure `s` with torsion first Chern class: on the generators of `s`
in the diagram, `M` is a relative grading and `deg x = M x + a`. In such a structure the relative
grading has no indeterminacy: `FloerTheory.TorsionGrading.gradingIndeterminacy_eq_zero`. Such an `M`
and `a` exist exactly when `deg x - deg y = μ(φ) - 2 n_z(φ)` for every class `φ` of Whitney disks
from `x` to `y`: `FloerAnalysis.exists_isLiftedGrading_iff`.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.11 ; ozsvath-szabo-absolutely-graded-floer p.12 ; ozsvath-szabo-knot-floer-rational-surgeries p.21
Convention: only structures with torsion first Chern class have lifts, as in the source; a lift is given by its integer part and its constant, which are free up to a whole number; `M` is a relative grading modulo the indeterminacy, which is zero in such a structure. -/
structure IsLiftedGrading (deg : DegreeFamily) (D : AnalyticDiagram o)
    (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (M : ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) → ℤ) (a : ℚ) : Prop where
  /-- The integers are a relative grading of the generators of `s`. -/
  isRelativeGrading : D.IsRelativeGrading (D.spinGenerators s) M
  /-- The degrees are the integers plus the constant. -/
  degree_eq : ∀ x ∈ D.spinGenerators s, deg D x = M x + a
  /-- The structure has torsion first Chern class. -/
  hasTorsionChernClass : HasTorsionChernClass o s

/-- The class `h` of `HF⁺` of the generators of `s` is homogeneous of degree `q` when `[x, i]` has
the degree `deg x + 2 i`. -/
def HasPlusDegree (deg : DegreeFamily) (D : AnalyticDiagram o)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) (J : D.StructurePath) (q : ℚ)
    (h : D.homology J .plus (D.spinGenerators s)) : Prop :=
  ∃ (M : D.Generator → ℤ) (a : ℚ) (k : ℤ), ∃ hM : IsLiftedGrading deg D s M a,
    h ∈ D.homologyDegree J .plus (D.spinGenerators s) ⟨M, hM.1⟩ k ∧ q = k + a

/-- The bottom of `HF⁺` of the generators of `s` is in degree zero, as for the three-sphere: some
non-zero homogeneous class has degree zero and none has less. -/
def HasPlusBottomZero (deg : DegreeFamily) (D : AnalyticDiagram o)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) (J : D.StructurePath) : Prop :=
  IsLeast {q | ∃ h, h ≠ 0 ∧ HasPlusDegree deg D s J q h} 0

/-- Some isomorphism of `HF⁺` of the generators of `s` in `D` with `HF⁺` of those of `s'` in `D'`
keeps the degrees given by `deg` and `deg'`. -/
def HasDegreeEquiv (deg : DegreeFamily) (D : AnalyticDiagram o)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) (J : D.StructurePath) (deg' : DegreeFamily)
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} (D' : AnalyticDiagram o')
    (s' : Manifold.VectorFieldClass (𝓡 3) Y') (J' : D'.StructurePath) : Prop :=
  ∃ φ : D.homology J .plus (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
      D'.homology J' .plus (D'.spinGenerators s'),
    ∀ q h, HasPlusDegree deg D s J q h ↔ HasPlusDegree deg' D' s' J' q (φ h)

end Diagram

/-- The rational `deg y - deg x` for a class of triangles from `x` and the top generator to `y`
with number `r = (c₁² - 2 χ - 3 σ) / 4` and with `F = μ - 2 n_z`: so a triangle of index zero
carries `[x, i]` to `[y, i - n_z]`, `r` degrees higher. -/
def triangleDegree (r : ℚ) (F : ℤ) : ℚ := r - F

/-- The drop in degree along a class of disks of Maslov index `μ` and multiplicity `n` at the
basepoint. -/
def degreeDrop (μ n : ℤ) : ℤ := μ - 2 * n

/-- The two sets meet in exactly two points. -/
def MeetTwice {X : Type*} (A B : Set X) : Prop := (A ∩ B).ncard = 2

/-- The two degrees of the sums of a generator of degree `q` with the generators of `S¹ × S²`. -/
def oneHandleDegrees (q : ℚ) : Set ℚ := {q + 1 / 2, q - 1 / 2}

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The point `θ` of `T_b ∩ T_c` is the top generator: from it to every other one some class of
disks does not lead up in degree.  A triple of a two-handle has a top generator
(`AdditionalLemmas.AbsoluteGrading.exists_isTopIntersectionPoint`), and just one where the number
`(c₁² - 2 χ - 3 σ) / 4` exists (`AdditionalLemmas.AbsoluteGrading.eq_of_isTopIntersectionPoint`). -/
def IsTopIntersectionPoint (b c : Fin d → Set S) (z : S) (θ : SymmetricProductSpace S d) : Prop :=
  θ ∈ torus b ∩ torus c ∧
    ∀ θ' ∈ torus b ∩ torus c,
      ∃ (φ : WhitneyClass (torus b) (torus c) θ θ') (μ n : ℤ),
        IsMaslovIndex b c φ μ ∧
        HasClassMultiplicity SymmetricProductSpace.mk b c z φ n ∧ 0 ≤ degreeDrop μ n

end Surface

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}

/-- The diagram `D'` is the connected sum of `D` with the diagram of `S¹ × S²` by two circles that
are translates of one another, the sum being made in the region of the basepoint: two circles
`a`, `b` of `D'` meet in two points and are homotopic off the basepoint and the other circles, and
`f` carries the surface of `D` less two points of that region onto that of `D'` less a connected
set around `a` and `b`, with the orientations, the circles and the basepoint. -/
def IsOneHandleSum (D : AnalyticDiagram o) (D' : AnalyticDiagram o')
    (f : OpenPartialHomeomorph D.Surface D'.Surface) (a b : Fin (D'.genus + 1 - 1)) : Prop :=
  D'.genus = D.genus + 1 ∧
  MeetTwice (range (D'.lower a)) (range (D'.upper b)) ∧
  (∃ F : unitInterval × Circle → D'.Surface, Continuous F ∧ (∀ u, F (0, u) = D'.lower a u) ∧
    Function.Injective (fun u => F (1, u)) ∧ range (fun u => F (1, u)) = range (D'.upper b) ∧
    ∀ p, F p ∉ insert D'.basepoint
      (otherCircles D'.lower ∅ a ∪ otherCircles D'.upper ∅ b)) ∧
  (∃ (p q : D.Surface) (K : Set D'.Surface),
    p ≠ q ∧
    p ∈ connectedComponentIn (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ
      D.basepoint ∧
    q ∈ connectedComponentIn (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ
      D.basepoint ∧
    IsCompact K ∧ IsConnected K ∧ range (D'.lower a) ∪ range (D'.upper b) ⊆ K ∧
    f.source = {p, q}ᶜ ∧ f.target = Kᶜ) ∧
  D.basepoint ∈ f.source ∧ f D.basepoint = D'.basepoint ∧
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source ∧
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target ∧
  (∀ x ∈ f.source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det) ∧
  range (range ∘ D'.lower) = insert (range (D'.lower a)) (range fun i => range (f ∘ D.lower i)) ∧
  range (range ∘ D'.upper) = insert (range (D'.upper b)) (range fun i => range (f ∘ D.upper i))

/-- The surface of `D'` is that of `D` through `e`, with the orientation, the lower circles and the
basepoint. -/
def HasSameLowerHalf (D : AnalyticDiagram o) (D' : AnalyticDiagram o')
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) : Prop :=
  (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
    range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) ∧
    e D.basepoint = D'.basepoint

end FloerAnalysis

namespace Supplements

open FloerAnalysis HeegaardFloer

/-- The degrees `deg` lift the relative gradings of all diagrams in structures with torsion first
Chern class. -/
def HasLiftedDegrees (deg : DegreeFamily) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (s : Manifold.VectorFieldClass (𝓡 3) Y), 0 < D.genus → HasTorsionChernClass o s →
      ∃ M a, IsLiftedGrading deg D s M a

/-- The degrees `deg` grade each group `HF⁺(Y, s)` alike for all diagrams of `Y`: the homology of
two diagrams of a manifold is isomorphic in every degree. -/
def HasManifoldDegrees (deg : DegreeFamily) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (D D' : AnalyticDiagram o), HasTorsionChernClass o s → 0 < D.genus → 0 < D'.genus →
      D.IsAdmissibleFor .plus s → D'.IsAdmissibleFor .plus s →
      D.HoldsForGenericPath fun J : D.StructurePath =>
        D'.HoldsForGenericPath fun J' : D'.StructurePath =>
          HasDegreeEquiv deg D s J deg D' s J'

end Supplements

namespace FloerAnalysis

open HeegaardFloer Supplements

/-- The degrees `deg` grade the groups `HF⁺(Y, s)`, alike for all diagrams and for manifolds with
structures that an orientation preserving diffeomorphism carries to one another: the homology of two
such diagrams is isomorphic in every degree. -/
def HasInvariantDegrees (deg : DegreeFamily) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y'] [ConnectedSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (s' : Manifold.VectorFieldClass (𝓡 3) Y') (D : AnalyticDiagram o) (D' : AnalyticDiagram o'),
      o.Preserves o' Φ → IsCarriedBy Φ s s' → HasTorsionChernClass o s →
      0 < D.genus → 0 < D'.genus → D.IsAdmissibleFor .plus s → D'.IsAdmissibleFor .plus s' →
      D.HoldsForGenericPath fun J : D.StructurePath =>
        D'.HoldsForGenericPath fun J' : D'.StructurePath =>
          HasDegreeEquiv deg D s J deg D' s' J'

/-- The bottom of `HF⁺(S³)` is in degree zero. -/
def HasSphereBottomZero (deg : DegreeFamily) : Prop :=
  ∀ {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (D : AnalyticDiagram o) (s), 0 < D.genus → D.IsAdmissibleFor .plus s →
      D.HoldsForGenericPath fun J : D.StructurePath => HasPlusBottomZero deg D s J

/-- The counts that give the maps of cobordisms have the degree `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4`:
for every class `ψ` of triangles from `x` and the top generator to `y` in a triple of a two-handle
cobordism, `deg y - deg x` is this number less `μ(ψ) - 2 n_z(ψ)`, and the sum with `S¹ × S²` turns
the degree of a generator into the two degrees higher and lower by one half. -/
def HasCobordismDegrees (deg : DegreeFamily) : Prop :=
  (∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
    (D : AnalyticDiagram o) (D' : AnalyticDiagram o')
    (s : Manifold.VectorFieldClass (𝓡 3) Y) (s' : Manifold.VectorFieldClass (𝓡 3) Y')
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (h : D.genus + 1 - 1 = D'.genus + 1 - 1) (c : Fin (D.genus + 1 - 1) → Circle → D.Surface)
    (n : ℕ) (x : D.Generator) (y : D'.Generator) (θ : D.SymProduct)
    (p : Fin (D.genus + 1 - 1) → D.Surface)
    (ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (torus (range ∘ c))
      x.1 θ (SymmetricProductSpace.mk p)) (r : ℚ) (F : ℤ),
      HasTorsionChernClass o s → HasTorsionChernClass o' s' →
      x ∈ D.spinGenerators s → y ∈ D'.spinGenerators s' → 0 < D.genus →
      HasSameLowerHalf D D' e → (∀ i u, c i u = e.symm (D'.upper (Fin.cast h i) u)) →
      SymmetricProductSpace.mk (fun i => e (p (Fin.cast h.symm i))) = y.1 →
      IsTwoHandleTriple D.lower D.upper c D.basepoint n →
      IsTopIntersectionPoint (range ∘ D.upper) (range ∘ c) D.basepoint θ →
      HasShiftedIndex D.basepoint ψ F → HasTriangleShift D.basepoint n ψ r →
      deg D' y - deg D x = triangleDegree r F) ∧
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
    (D : AnalyticDiagram o) (D' : AnalyticDiagram o')
    (s : Manifold.VectorFieldClass (𝓡 3) Y) (s' : Manifold.VectorFieldClass (𝓡 3) Y')
    (f : OpenPartialHomeomorph D.Surface D'.Surface) (a b : Fin (D'.genus + 1 - 1))
    (x : D.Generator) (x₁ x₂ : D'.Generator) (θ₁ θ₂ : D'.Surface),
      HasTorsionChernClass o s → HasTorsionChernClass o' s' → 0 < D.genus →
      IsOneHandleSum D D' f a b → x ∈ D.spinGenerators s →
      x₁ ∈ D'.spinGenerators s' → x₂ ∈ D'.spinGenerators s' →
      θ₁ ≠ θ₂ → {θ₁, θ₂} = range (D'.lower a) ∩ range (D'.upper b) →
      SymmetricProductSpace.points x₁.1 = θ₁ ::ₘ (SymmetricProductSpace.points x.1).map f →
      SymmetricProductSpace.points x₂.1 = θ₂ ::ₘ (SymmetricProductSpace.points x.1).map f →
      {(deg D' x₁ : ℚ), (deg D' x₂ : ℚ)} = oneHandleDegrees (deg D x)

/-- The degrees `deg` are a *rational grading* of Heegaard Floer homology in `Spin^c` structures
with torsion first Chern class: they lift the relative grading, so that the generator `[x, i]` has
degree `deg x + 2 i`; all diagrams of a manifold `Y` give `HF⁺(Y, s)` the same degrees; the bottom
of `HF⁺(S³)` has degree zero; and the counts that give the maps of cobordisms have degree
`(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4`.  `Spin^c` structures are classes of vector fields without zeros;
these are the isomorphism classes of Hermitian rank two bundles with Clifford multiplication, by
`Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`.

Convention: an absolute `ℚ`-grading that lifts the relative one, for all diagrams and flavours at once; degrees outside torsion structures and in genus zero are free; cobordisms enter by handles, whose shifts add up: two-handles by triangle classes, three-handles as one-handles read backwards; `HF⁺` over `𝔽₂`.

The cited page characterises the grading by such properties, and here they are the definition.  It
is proved that a rational grading exists, and that all of them agree in torsion structures and
positive genus (`AdditionalLemmas.AbsoluteGrading.existsUnique_rationalDegree`), with the degrees that
Ozsváth and Szabó construct from the three-sphere
(`AdditionalLemmas.AbsoluteGrading.isRationalGrading_iff_hasConstructedDegrees`).  The map of every
cobordism has the degree above (`AdditionalLemmas.AbsoluteGrading.shiftsDegree_of_isRationalGrading`),
and diffeomorphisms keep the degrees (`AdditionalLemmas.AbsoluteGrading.isAbsoluteGrading_iff`).

See more: ozsvath-szabo-absolutely-graded-floer p.12 ; ozsvath-szabo-knot-floer-integer-surgeries p.11 -/
structure IsRationalGrading (deg : DegreeFamily) : Prop where
  /-- The degrees lift the relative grading. -/
  lifts : HasLiftedDegrees deg
  /-- The homology of two diagrams of one manifold is isomorphic in every degree. -/
  diagrams : HasManifoldDegrees deg
  /-- The bottom of `HF⁺(S³)` is in degree zero. -/
  sphere : HasSphereBottomZero deg
  /-- The counts that give the maps of cobordisms have the degree
  `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4`. -/
  cobordisms : HasCobordismDegrees deg

/-- The family `deg` is the *absolute* `ℚ`*-grading* of Heegaard Floer homology in `Spin^c`
structures with torsion first Chern class: a rational grading that lifts the relative grading and
grades `HF⁺(Y, s)` alike for all diagrams of `Y`, for which the bottom of `HF⁺(S³)` has degree zero
and the counts that give the maps of cobordisms have degree `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4`, and
which an orientation preserving diffeomorphism carries to itself.

The cited page characterises the grading by these properties, and here they are the definition.  It
is proved that they single out one grading: there is an absolute grading, and all of them give a
generator of such a structure, in a diagram of positive genus, the same degree
(`AdditionalLemmas.AbsoluteGrading.existsUnique_absoluteDegree`).  A family of degrees is one exactly
when it gives these generators the degrees that Ozsváth and Szabó construct from the three-sphere by
cobordisms (`AdditionalLemmas.AbsoluteGrading.isAbsoluteGrading_iff_hasConstructedDegrees`).

See more: ozsvath-szabo-absolutely-graded-floer p.12 ; ozsvath-szabo-knot-floer-rational-surgeries p.21
Convention: a property of a family, existence and uniqueness being theorems; degrees outside torsion structures and in genus zero are free; cobordisms enter by pieces: two-handles by triangle classes, one- and three-handles of degree 1/2, mapping cylinders by diffeomorphisms; `HF⁺` over `𝔽₂` pins the grading. -/
structure IsAbsoluteGrading (deg : DegreeFamily) : Prop extends IsRationalGrading deg where
  /-- The homology of diagrams of diffeomorphic manifolds is isomorphic in every degree. -/
  invariant : HasInvariantDegrees deg

end FloerAnalysis
