import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.Skein.Surfaces
/-!
# Boundaries, genus and disjoint unions of cobordisms

Positive normals along a part of the boundary and the in- and out-boundaries that they single out,
the genus of a surface with boundary, and, for closed oriented manifolds and the cobordisms between
them, disjoint unions, mapping cylinders and U-tubes.
-/

open Set Topology CategoryTheory Filter Module Manifold
open scoped Manifold ContDiff

noncomputable section
universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

section Normal

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') {M Y : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace Y] [ChartedSpace H' Y] {n : ℕ}

/-- `w ∈ T_{ι y} M` is a positive normal to `ι : Y → M` at `y`: `(dι e₁, …, dι eₙ, w)` is a basis of
`T_{ι y} M`, positive for `o` iff `e` is positive for `σ` (for positive `e` the source's clause; the
biconditional also gives positive normals at negatively oriented points (n = 0), which the literal
clause denies). Wider than the page: o, σ are arbitrary pointwise families, I, J any models, ι any
map (the page: a closed oriented codimension-1 submanifold); one basis e is asked, see the
independence lemma `PositiveNormalBasis.isPositiveNormal_iff_forall` (in
Widening/CheckBasisIndependence); where (dι e, w) is no basis (for n ≥ 1, ι not immersive or not
differentiable at y) there is no positive normal.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.1.2.
Catalogue: qt-def-positive-normal-vector. -/
def IsPositiveNormal (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace J y) (Fin n)) (ι : Y → M) (y : Y)
    (w : TangentSpace I (ι y)) : Prop :=
  ∃ (e : Basis (Fin n) ℝ (TangentSpace J y)) (c : Basis (Fin (n + 1)) ℝ (TangentSpace I (ι y))),
    (∀ i, c i.castSucc = mfderiv J I ι y (e i)) ∧ c (Fin.last n) = w ∧
      (c.orientation = o (ι y) ↔ e.orientation = σ y)

/-- `w ∈ T_x M` points outward (`-w` inward): in the chart at `x`, `x + t • w` leaves the model.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.1.2.
Catalogue: qt-def-in-boundary-and-out-boundary-of-a-manifold. -/
def PointsOutward (x : M) (w : TangentSpace I x) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I x x + t • @id E w ∉ range I

/-- Auxiliary: along `ι : Y → M`, at every point a positive normal points inward (the pointwise
clause of an in-boundary; no condition on `ι` itself).
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.1.2 (auxiliary; the
printed notion is `IsInBoundary`).
Catalogue: qt-def-in-boundary-and-out-boundary-of-a-manifold. -/
def PositiveNormalPointsInward (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace J y) (Fin n)) (ι : Y → M) : Prop :=
  ∀ y, ∃ w, IsPositiveNormal I J o σ ι y w ∧ PointsOutward I (ι y) (-w)

/-- Auxiliary: along `ι : Y → M`, at every point a positive normal points outward (the pointwise
clause of an out-boundary; no condition on `ι` itself).
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.1.2 (auxiliary; the
printed notion is `IsOutBoundary`).
Catalogue: qt-def-in-boundary-and-out-boundary-of-a-manifold. -/
def PositiveNormalPointsOutward (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace J y) (Fin n)) (ι : Y → M) : Prop :=
  ∀ y, ∃ w, IsPositiveNormal I J o σ ι y w ∧ PointsOutward I (ι y) w

/-- `ι : Y → M` is an in-boundary: `Y` is closed (compact, boundaryless), `ι` is a smooth
embedding whose range is a union of components of the boundary of `M`, and at every point a positive
normal points inward. For connected nonempty `Y` the range is one component, the source's clause;
the source uses unions of components in §1.1.3 and the empty one in §1.1.6.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.1.2.
Catalogue: qt-def-in-boundary-and-out-boundary-of-a-manifold. -/
def IsInBoundary (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace J y) (Fin n)) (ι : Y → M) : Prop :=
  CompactSpace Y ∧ BoundarylessManifold J Y ∧ IsSmoothEmbedding J I ∞ ι ∧
    (∀ y, connectedComponentIn (I.boundary M) (ι y) ⊆ range ι) ∧
    PositiveNormalPointsInward I J o σ ι

/-- `ι : Y → M` is an out-boundary: `Y` is closed (compact, boundaryless), `ι` is a smooth
embedding onto a union of components of `∂M`, and at every point a positive normal, the one that
completes a positive basis of `Y` to a positive basis of `M` when placed last, points outward.

See more: standard textbooks
Convention: any union of boundary components is allowed, the empty one included; `M` and `Y` are meant to be smooth manifolds with `o`, `σ` their orientations, and the predicate is also formed, unchanged, for any charted spaces and pointwise orientation families. -/
def IsOutBoundary (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace J y) (Fin n)) (ι : Y → M) : Prop :=
  CompactSpace Y ∧ BoundarylessManifold J Y ∧ IsSmoothEmbedding J I ∞ ι ∧
    (∀ y, connectedComponentIn (I.boundary M) (ι y) ⊆ range ι) ∧
    PositiveNormalPointsOutward I J o σ ι

end Normal

open Canon.Skein in
/-- `S` is a surface of genus `g`: homeomorphic to the polygon-model closed surface of genus `g`
minus the interiors of finitely many disjoint embedded discs.  This is the source's definition: a
compact surface `S` has genus `g` exactly when sewing in a disc along each boundary circle gives the
closed surface of genus `g` (`Surface.hasGenus_iff_sewnDiscs`).  The discs are topological
embeddings, not asked tame.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.3.5.
Catalogue: qt-def-genus-of-a-surface-with-boundary. -/
def Surface.HasGenus (S : Type*) [TopologicalSpace S] (g : ℕ) : Prop :=
  ∃ B : BorderedSurface, B.genus = g ∧ Nonempty (S ≃ₜ B.Carrier)

/-- The genus of a compact connected oriented surface with boundary: the genus of the closed
surface obtained by filling every boundary circle with a disc (`Surface.genus_eq_of_sewnDiscs`),
taken as the least `g` with `Surface.HasGenus S g`. Every compact connected oriented surface has a
genus (`Surface.exists_hasGenus`), and with `k` boundary circles it is the number `g` with
`χ + k = 2 - 2 g` (`Surface.eulerCharacteristic_add_card_boundary`).

See more: kock-frobenius-algebras-2d-tqft-notes p.14
Convention: the genus does not depend on the orientation, which is not carried; a space that has no genus, so none of the surfaces above, gets the default value `0`. -/
def Surface.genus (S : Type*) [TopologicalSpace S] : ℕ :=
  sInf {g | Surface.HasGenus S g}

namespace ClosedOrientedManifold
variable {n : ℕ} {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}

/-- `Z = Y ⊔ Y'` along `i`, `i'`: orientation-preserving smooth embeddings, complementary images.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.2.8.
Catalogue: qt-def-disjoint-union-monoidal-structure-on-a-cobordism-category. -/
def IsDisjointUnion {Y Y' Z : ClosedOrientedManifold.{u} n} (i : Y → Z) (i' : Y' → Z) : Prop :=
  IsSmoothEmbedding (𝓡 n) (𝓡 n) ∞ i ∧ IsSmoothEmbedding (𝓡 n) (𝓡 n) ∞ i' ∧
    Y.orientation.IsPreservedBy Z.orientation i ∧ Y'.orientation.IsPreservedBy Z.orientation i' ∧
    IsCompl (range i) (range i')

namespace Cobordism
/-- `W : Y₀ → Y₁` is the cylinder of `φ`: a diffeomorphism `Y₀ × [0, 1] ≅ W` restricting to `inclIn`
on `Y₀ × 0` and to `inclOut ∘ φ` on `Y₀ × 1`.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.2.8.
Catalogue: qt-def-mapping-cylinder-bordism-of-a-diffeomorphism, qt-def-symmetry-twist-cobordism. -/
def IsMappingCylinderFun (W : Cobordism Y₀ Y₁) (φ : Y₀ → Y₁) : Prop :=
  ∃ F : Diffeomorph (𝓑 n) (𝓑 n) (Y₀ × unitInterval) W.W ∞,
    (∀ y, F (y, 0) = W.inclIn y) ∧ ∀ y, F (y, 1) = W.inclOut (φ y)

/-- `W : Z → E` is a U-tube on `Y`: `E` is empty and `W` is a cylinder `Y × [0, 1]` with both ends
incoming, `Y × 0` along `a` (orientation-preserving), `Y × 1` along `b` (reversing): `Z = Y ⊔ Y*`.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.1.6.
Catalogue: qt-con-u-tube. -/
def IsUTube {Z E : ClosedOrientedManifold n} (W : Cobordism Z E) (Y : ClosedOrientedManifold n) :
    Prop :=
  IsEmpty E ∧ ∃ (F : Diffeomorph (𝓑 n) (𝓑 n) (Y × unitInterval) W.W ∞) (a b : Y → Z),
    Y.orientation.IsPreservedBy Z.orientation a ∧ Y.orientation.neg.IsPreservedBy Z.orientation b ∧
    ∀ y, F (y, 0) = W.inclIn (a y) ∧ F (y, 1) = W.inclIn (b y)

/-- `V = W ⊔ W'` over `Y₀ ⊔ Y₀'` (along `a`, `a'`) and `Y₁ ⊔ Y₁'` (along `b`, `b'`):
orientation-preserving embeddings of `W`, `W'` with complementary images, compatible with the ends.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.2.8.
Catalogue: qt-def-disjoint-union-monoidal-structure-on-a-cobordism-category. -/
def IsDisjointUnion {Y₀' Y₁' Z₀ Z₁ : ClosedOrientedManifold.{u} n} (V : Cobordism Z₀ Z₁)
    (W : Cobordism Y₀ Y₁) (W' : Cobordism Y₀' Y₁') (a : Y₀ → Z₀) (a' : Y₀' → Z₀) (b : Y₁ → Z₁)
    (b' : Y₁' → Z₁) : Prop :=
  ∃ (k : W.W → V.W) (k' : W'.W → V.W), IsSmoothEmbedding (𝓑 n) (𝓑 n) ∞ k ∧
    IsSmoothEmbedding (𝓑 n) (𝓑 n) ∞ k' ∧ W.orientation.IsPreservedBy V.orientation k ∧
    W'.orientation.IsPreservedBy V.orientation k' ∧ IsCompl (range k) (range k') ∧
    k ∘ W.inclIn = V.inclIn ∘ a ∧ k' ∘ W'.inclIn = V.inclIn ∘ a' ∧
    k ∘ W.inclOut = V.inclOut ∘ b ∧ k' ∘ W'.inclOut = V.inclOut ∘ b'

end Cobordism

end ClosedOrientedManifold
