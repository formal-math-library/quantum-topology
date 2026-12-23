import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Canon.AlgebraicTopology.SingularHomology.GromovNorm

noncomputable section

open CategoryTheory Simplicial Opposite
open scoped Matrix

universe u

namespace TopCat

/-- A finite Δ-complex structure of dimension `≤ 2` on `N` (Thurston's ⸢triangulation⸣): finite
sets of singular `k`-simplices, closed under faces, every point of `N` lying in the open simplex
(all barycentric coordinates positive) of exactly one of them, at exactly one point.
See more: thurston-gt3m-notes, §8.7, unnumbered (method (a)), p. 194.
Catalogue: qt-con-method-a-straightened-triangulated-map-of-n-into-m. -/
structure DeltaComplexStructure (N : TopCat.{u}) where
  /-- The `k`-simplices of the structure. -/
  simplices : ∀ k : ℕ, Set ((toSSet.obj N) _⦋k⦌)
  finite_simplices : ∀ k, (simplices k).Finite
  simplices_eq_empty : ∀ k, 2 < k → simplices k = ∅
  δ_mem : ∀ k, ∀ σ ∈ simplices (k + 1), ∀ i, (toSSet.obj N).δ i σ ∈ simplices k
  existsUnique_cell : ∀ x : N, ∃! p : Σ k : ℕ, (toSSet.obj N) _⦋k⦌ × stdSimplex ℝ (Fin (k + 1)),
    p.2.1 ∈ simplices p.1 ∧ (∀ j, 0 < p.2.2 j) ∧ N.toSSetObjEquiv _ p.2.1 p.2.2 = x

/-- The straightened map of `f : N → M` along `T`: the point `σ(t)` of the open simplex `σ` goes to
`straight(f ∘ σ)(t)`, the straight simplex on the lifted vertices of `f ∘ σ`, projected to `M`.
See more: thurston-gt3m-notes, §8.7, unnumbered (method (a)), p. 194.
Catalogue: qt-con-method-a-straightened-triangulated-map-of-n-into-m. -/
def DeltaComplexStructure.straightenedMap {N : TopCat.{u}} (T : N.DeltaComplexStructure) {n : ℕ}
    {M : TopCat.{u}} (U : Hyperboloid.Uniformization n M) (f : N ⟶ M) (x : N) : M :=
  TopCat.toSSetObjEquiv M _
    (U.straightenSimplex
      ((toSSet.map f).app _ (Classical.choose (T.existsUnique_cell x).exists).2.1))
    (Classical.choose (T.existsUnique_cell x).exists).2.2

/-- A one-vertex triangulation of `N`: a Δ-complex structure every simplex of which has all its
vertices at one point `vertex` (so every edge is a loop at `vertex`).
See more: thurston-gt3m-notes, §8.7, unnumbered (method (a)), p. 194.
Catalogue: qt-con-method-a-straightened-triangulated-map-of-n-into-m. -/
structure OneVertexTriangulation (N : TopCat.{u}) extends N.DeltaComplexStructure where
  /-- The vertex. -/
  vertex : N
  vertex_eq : ∀ k, ∀ σ ∈ simplices k, ∀ i, N.toSSetObjEquiv _ σ (stdSimplex.vertex i) = vertex

end TopCat

namespace Hyperboloid

/-- `g` translates `x` along the geodesic through `x` and `g x`: `g x ≠ x`, `g² x ≠ x`, and `g² x`
lies on the plane `span {x, g x}` cutting out that geodesic, so the broken geodesic
`x, g x, g² x` does not bend (for an isometry `g`: `x` lies on the axis of a loxodromic `g`).
See more: thurston-gt3m-notes, §8.7, unnumbered (method (b)), p. 195.
Catalogue: qt-con-method-b-straightened-map-via-a-geodesic-representative-of-a. -/
def IsAxialTranslation {n : ℕ} (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ) :
    Prop :=
  g *ᵥ x ≠ x ∧ g *ᵥ (g *ᵥ x) ≠ x ∧ ∃ a b : ℝ, g *ᵥ (g *ᵥ x) = a • x + b • (g *ᵥ x)

end Hyperboloid

namespace TopCat.OneVertexTriangulation

open Hyperboloid

variable {N M : TopCat.{u}} {n : ℕ}

/-- Method (b) data: `f` carries the loop edge `loop` of `T` onto the closed geodesic of its free
homotopy class. The lift of `f ∘ loop` is the straight segment `[x, g x]`, `g` a deck isometry
with `x` on its axis. The method-(b) map is then `T.straightenedMap U f`.
See more: thurston-gt3m-notes, §8.7, unnumbered (method (b)), p. 195.
Catalogue: qt-con-method-b-straightened-map-via-a-geodesic-representative-of-a. -/
structure GeodesicLoopData (T : N.OneVertexTriangulation) (U : Uniformization n M) (f : N ⟶ M) where
  /-- The loop edge. -/
  loop : (toSSet.obj N) _⦋1⦌
  loop_mem : loop ∈ T.simplices 1
  /-- The lift of `f ∘ loop` to `Hⁿ`. -/
  lift : C(stdSimplex ℝ (Fin 2), sheet n)
  cover_lift : ∀ t, U.cover (lift t) = M.toSSetObjEquiv _ ((toSSet.map f).app _ loop) t
  lift_eq_straightSimplex : lift = straightSimplex fun i => lift (stdSimplex.vertex i)
  /-- The deck transformation carrying the start of the lift to its end. -/
  deck : sheet n → sheet n
  /-- Its Lorentz matrix. -/
  deckMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  deckMatrix_isometry : ∀ v, lorentzForm n (deckMatrix *ᵥ v) = lorentzForm n v
  deck_apply : ∀ z, (deck z : Fin (n + 1) → ℝ) = deckMatrix *ᵥ z
  cover_deck : ∀ z, U.cover (deck z) = U.cover z
  deck_lift : deck (lift (stdSimplex.vertex 0)) = lift (stdSimplex.vertex 1)
  isAxialTranslation : IsAxialTranslation deckMatrix (lift (stdSimplex.vertex 0))

/-- Method (c) data: an isotopy `φ_s` of `N` (`φ_0 = id`) sliding the vertex around the loop edge
`loop` once per unit time, `φ_s(v) = loop(1 - {s}, {s})`, while the loop itself stays fixed: every
`φ_s` maps the image of `loop` onto itself.
See more: thurston-gt3m-notes, §8.7, unnumbered (method (c), begun), p. 195.
Catalogue: qt-con-method-c-mapping-in-a-surface-of-constant-negative-curvature. -/
structure VertexSlide (T : N.OneVertexTriangulation) where
  /-- The loop edge along which the vertex slides. -/
  loop : (toSSet.obj N) _⦋1⦌
  loop_mem : loop ∈ T.simplices 1
  /-- The isotopy `φ_s`. -/
  isotopy : ℝ → N ≃ₜ N
  continuous_isotopy : Continuous fun p : ℝ × N => isotopy p.1 p.2
  isotopy_zero : isotopy 0 = Homeomorph.refl N
  isotopy_vertex : ∀ s : ℝ, isotopy s T.vertex = N.toSSetObjEquiv _ loop
    ((stdSimplexEquivIcc ℝ).symm ⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩)
  isotopy_loop : ∀ s : ℝ, isotopy s '' Set.range (N.toSSetObjEquiv _ loop) =
    Set.range (N.toSSetObjEquiv _ loop)

/-- Method (c): the family `s ↦ straight_{φ_s T}(f)`, the straightened map of `f` along the
triangulation pushed by `φ_s`, i.e. the straightening along `T` of `f ∘ φ_s`, composed with
`φ_s⁻¹`. The loop stays on its closed geodesic while the other edges spiral (the source's
construction stops here).
See more: thurston-gt3m-notes, §8.7, unnumbered (method (c), begun), p. 195.
Catalogue: qt-con-method-c-mapping-in-a-surface-of-constant-negative-curvature. -/
def VertexSlide.straightenedFamily {T : N.OneVertexTriangulation} (P : T.VertexSlide)
    (U : Uniformization n M) (f : N ⟶ M) (s : ℝ) : N → M :=
  T.straightenedMap U (TopCat.ofHom (P.isotopy s : C(N, N)) ≫ f) ∘ (P.isotopy s).symm

end TopCat.OneVertexTriangulation

namespace EuclideanGeometry

/-- The tractrix parametrised by the position `(t, 0)` of the oxen: `(t - tanh t, sech t)`, at unit
distance from `(t, 0)` and moving towards it.
See more: thurston-gt3m-notes, p. 10, prose.
Catalogue: qt-def-tractrix. -/
def tractrixCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t - Real.tanh t, (Real.cosh t)⁻¹]

/-- The tractrix: the track of a box starting at `(0, 1)` dragged on a unit chain by oxen walking
along the positive `x`-axis from the origin.
See more: thurston-gt3m-notes, p. 10, prose.
Catalogue: qt-def-tractrix. -/
def tractrix : Set (EuclideanSpace ℝ (Fin 2)) :=
  tractrixCurve '' Set.Ici 0

/-- The pseudosphere: the surface of revolution about the `x`-axis of the tractrix minus its cusp
`(0, 1)`; the edge circle, where it cannot be extended, is not part of it.
See more: thurston-gt3m-notes, p. 10, prose.
Catalogue: qt-def-pseudosphere. -/
def pseudosphere : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | WithLp.toLp 2 ![p 0, √(p 1 ^ 2 + p 2 ^ 2)] ∈ tractrix \ {WithLp.toLp 2 ![0, 1]}}

end EuclideanGeometry
