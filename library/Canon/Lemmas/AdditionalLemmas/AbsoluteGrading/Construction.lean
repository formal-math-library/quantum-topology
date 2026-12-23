/-
The degrees of the absolute grading as they are constructed from the three-sphere.
-/
import Canon.HeegaardFloer.AbsoluteGrading

/-!
# The construction of the absolute grading

Ozsváth and Szabó construct the absolute grading from cobordisms that begin at the three-sphere.
The bottom of `HF⁺(S³)` has degree zero.  A class `ψ` of triangles in the triple of a two-handle
cobordism gives the corner at its end the degree of the corner at its beginning plus
`(c₁² - 2 χ - 3 σ) / 4 - μ(ψ) + 2 n_z(ψ)`, and the isomorphisms of `HF⁺` carry the degrees from one
diagram of a manifold to the others.

See more: Ozsváth and Szabó, *Holomorphic triangles and invariants for smooth four-manifolds*,
Section 7.

## Main definitions

* `AdditionalLemmas.AbsoluteGrading.HasTriangleDegree D D' x y q`: a class of triangles of degree `q`.
* `AdditionalLemmas.AbsoluteGrading.IsConstructedDegree D x q`: the construction gives `x` the degree
  `q`.
* `AdditionalLemmas.AbsoluteGrading.HasConstructedDegrees deg`: the family of the constructed degrees.

## Main results

* `AdditionalLemmas.AbsoluteGrading.HasTriangleDegree.sub_eq`: the degrees at the ends of a class.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis

namespace AdditionalLemmas.AbsoluteGrading

section Triangle

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}

/-- In a triple of a two-handle cobordism whose outer pairs are the diagrams `D` and `D'`, some
class of triangles from `x` and the top generator to `y` has the degree `q`. -/
def HasTriangleDegree (D : AnalyticDiagram o) (D' : AnalyticDiagram o') (x : D.Generator)
    (y : D'.Generator) (q : ℚ) : Prop :=
  ∃ (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (h : D.genus + 1 - 1 = D'.genus + 1 - 1)
    (c : Fin (D.genus + 1 - 1) → Circle → D.Surface) (n : ℕ) (θ : D.SymProduct)
    (p : Fin (D.genus + 1 - 1) → D.Surface)
    (ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (torus (range ∘ c))
      x.1 θ (SymmetricProductSpace.mk p)) (r : ℚ) (F : ℤ),
    HasSameLowerHalf D D' e ∧ (∀ i u, c i u = e.symm (D'.upper (Fin.cast h i) u)) ∧
      SymmetricProductSpace.mk (fun i => e (p (Fin.cast h.symm i))) = y.1 ∧
      IsTwoHandleTriple D.lower D.upper c D.basepoint n ∧
      IsTopIntersectionPoint (range ∘ D.upper) (range ∘ c) D.basepoint θ ∧
      HasShiftedIndex D.basepoint ψ F ∧ HasTriangleShift D.basepoint n ψ r ∧
      triangleDegree r F = q

/-- The degrees at the ends of a class of triangles differ by its degree. -/
theorem HasTriangleDegree.sub_eq {D : AnalyticDiagram o} {D' : AnalyticDiagram o'} {x : D.Generator}
    {y : D'.Generator} {q : ℚ} (h : HasTriangleDegree D D' x y q) {deg : DegreeFamily}
    (hdeg : HasCobordismDegrees deg) {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {s' : Manifold.VectorFieldClass (𝓡 3) Y'} (hs : HasTorsionChernClass o s)
    (hs' : HasTorsionChernClass o' s') (hx : x ∈ D.spinGenerators s)
    (hy : y ∈ D'.spinGenerators s') (hg : 0 < D.genus) : deg D' y - deg D x = q := by
  obtain ⟨e, h, c, n, θ, p, ψ, r, F, he, hc, hp, hT, hθ, hF, hr, rfl⟩ := h
  exact hdeg.1 D D' s s' e h c n x y θ p ψ r F hs hs' hx hy hg he hc hp hT hθ hF hr

end Triangle

/-- The construction of the absolute grading gives the generator `x` of `D` the degree `q`: from
the three-sphere, by classes of triangles of two-handles and by isomorphisms of `HF⁺` between the
diagrams of one manifold. -/
inductive IsConstructedDegree : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o), D.Generator → ℚ → Prop
  /-- The bottom of `HF⁺(S³)` has degree zero. -/
  | sphere {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {D : AnalyticDiagram o} {s : Manifold.VectorFieldClass (𝓡 3) _} {d : DegreeFamily}
      {x : D.Generator} (hg : 0 < D.genus) (hd : ∃ M a, IsLiftedGrading d D s M a)
      (h : D.HoldsForGenericPath fun J : D.StructurePath => HasPlusBottomZero d D s J)
      (hx : x ∈ D.spinGenerators s) : IsConstructedDegree D x (d D x)
  /-- A class of triangles of two-handles adds its degree. -/
  | twoHandles {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
      {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
      {D : AnalyticDiagram o} {D' : AnalyticDiagram o'} {s : Manifold.VectorFieldClass (𝓡 3) Y}
      {s' : Manifold.VectorFieldClass (𝓡 3) Y'} {x : D.Generator} {y : D'.Generator} {q r : ℚ}
      (hg : 0 < D.genus) (hs : HasTorsionChernClass o s) (hs' : HasTorsionChernClass o' s')
      (hx : x ∈ D.spinGenerators s) (hy : y ∈ D'.spinGenerators s')
      (h : HasTriangleDegree D D' x y r) (hq : IsConstructedDegree D x q) :
      IsConstructedDegree D' y (q + r)
  /-- The homology of two diagrams of one manifold is isomorphic in every degree. -/
  | diagram {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y'] [ConnectedSpace Y']
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
      {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
      {D : AnalyticDiagram o} {D' : AnalyticDiagram o'} {s : Manifold.VectorFieldClass (𝓡 3) Y}
      {s' : Manifold.VectorFieldClass (𝓡 3) Y'} {d : DegreeFamily} {x : D.Generator}
      {y : D'.Generator} (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) (hss' : IsCarriedBy Φ s s')
      (hg : 0 < D.genus) (hg' : 0 < D'.genus) (hD : D.IsAdmissibleFor .plus s)
      (hD' : D'.IsAdmissibleFor .plus s') (hd : ∃ M a, IsLiftedGrading d D s M a)
      (hd' : ∃ M a, IsLiftedGrading d D' s' M a)
      (h : D.HoldsForGenericPath fun J : D.StructurePath =>
        D'.HoldsForGenericPath fun J' : D'.StructurePath => HasDegreeEquiv d D s J d D' s' J')
      (hx : x ∈ D.spinGenerators s) (hy : y ∈ D'.spinGenerators s')
      (hq : IsConstructedDegree D x (d D x)) : IsConstructedDegree D' y (d D' y)

/-- The family gives every generator of a structure with torsion first Chern class, in positive
genus, the degree that the construction gives. -/
def HasConstructedDegrees (deg : DegreeFamily) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (s : Manifold.VectorFieldClass (𝓡 3) Y), 0 < D.genus → HasTorsionChernClass o s →
      ∀ x ∈ D.spinGenerators s, IsConstructedDegree D x (deg D x)

end AdditionalLemmas.AbsoluteGrading
