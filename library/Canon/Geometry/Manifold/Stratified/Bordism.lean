import Mathlib.Topology.VectorBundle.Basic
import Canon.AlgebraicTopology.TQFT.Defect.Bordism
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!
# Stratified manifolds

Filtrations of a space whose strata are oriented smooth manifolds, with and without boundary, their
morphisms and embeddings, and the star-like discs and the cylinders over them.
-/

open Set Topology CategoryTheory Manifold
open scoped Manifold ContDiff

noncomputable section

universe v

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace TopologicalSpace

/-- A filtration `Σ = F_m ⊇ ⋯ ⊇ F_0 ⊇ F_{-1} = ∅` of `X` by (not necessarily closed) subspaces,
indexed by `ℤ`: `F_j = ∅` for `j ≤ -1` and `F_j = X` for `j ≥ m` are forced by monotonicity.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §2.1, unnumbered, p. 6.
Catalogue: qt-def-filtration-of-a-topological-space. -/
structure Filtration (X : Type*) (m : ℕ) where
  /-- The subspace `F_j`. -/
  set : ℤ → Set X
  monotone : Monotone set
  set_neg_one : set (-1) = ∅
  set_top : set m = univ

namespace Filtration

variable {X : Type*} [TopologicalSpace X] {m : ℕ} (F : Filtration X m)

/-- The `j`-stratum `Σ_j = F_j \ F_{j-1}` (empty for `j ∉ [0, m]`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §2.1, unnumbered, p. 6.
Catalogue: qt-def-filtration-of-a-topological-space. -/
def stratum (j : ℤ) : Set X := F.set j \ F.set (j - 1)

/-- The strata `Σ^α_j`: the connected components of the `Σ_j`, all `j` together.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §2.1, unnumbered, p. 6.
Catalogue: qt-def-filtration-of-a-topological-space. -/
def strata : Set (Set X) :=
  {S | ∃ j : ℤ, ∃ x ∈ F.stratum j, S = connectedComponentIn (F.stratum j) x}

/-- The induced filtration `(U ∩ F_j)` of a subspace `U`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §2.1, unnumbered, p. 6.
Catalogue: qt-def-filtration-of-a-topological-space. -/
def restrict (U : Set X) : Filtration U m :=
  ⟨fun j => Subtype.val ⁻¹' F.set j, fun _ _ h => preimage_mono (F.monotone h),
    by rw [F.set_neg_one, preimage_empty], by rw [F.set_top, preimage_univ]⟩

/-- The frontier condition (a stratum meeting the closure of another lies in that closure) and
the finiteness condition (finitely many strata in all).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 2.1.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, §2.1, unnumbered, p. 6.
Catalogue: qt-def-stratified-manifold-without-boundary. -/
def IsFrontierFinite : Prop :=
  (∀ S ∈ F.strata, ∀ T ∈ F.strata, (S ∩ closure T).Nonempty → S ⊆ closure T) ∧ F.strata.Finite

end Filtration

end TopologicalSpace

open TopologicalSpace

/-- A filtration whose `j`-stratum is a smooth manifold on the model `I j` (dimension `j`),
oriented (each of its components separately; for `j = 0`, a sign per point).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 2.1.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, §2.1, unnumbered, p. 6.
Catalogue: qt-def-stratified-manifold-without-boundary. -/
structure OrientedStrata {H : ℕ → Type} [∀ j, TopologicalSpace (H j)]
    (I : ∀ j, ModelWithCorners ℝ (𝔼 j) (H j)) (X : Type*) [TopologicalSpace X] (m : ℕ)
    extends Filtration X m where
  [chartedSpace : ∀ j : ℕ, ChartedSpace (H j) (toFiltration.stratum j)]
  [isManifold : ∀ j : ℕ, IsManifold (I j) ∞ (toFiltration.stratum j)]
  /-- The chosen orientation of `Σ_j`. -/
  orientation (j : ℕ) : TangentOrientation (I j) (toFiltration.stratum j) j

attribute [instance] OrientedStrata.chartedSpace OrientedStrata.isManifold

/-- An `m`-dimensional stratified manifold (without boundary): a topological `m`-manifold `X`
with a filtration whose `Σ_j` are oriented smooth `j`-manifolds (for `j = m` oriented by choice,
not by `X`), with the frontier and finiteness conditions.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 2.1.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, §2.1, unnumbered, p. 6.
Catalogue: qt-def-stratified-manifold-without-boundary. -/
structure StratifiedManifold (m : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (𝔼 m) X]
    extends OrientedStrata (H := fun j => 𝔼 j) (fun j => 𝓡 j) X m where
  isFrontierFinite : toFiltration.IsFrontierFinite

namespace OrientedStrata

variable {m : ℕ} {X : Type*} [TopologicalSpace X]
  (S : OrientedStrata (H := fun j => 𝔼 j) (fun j => 𝓡 j) X m) (j : ℕ)

/-- The charts of `Σ_j` (boundaryless strata).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 2.1.
Catalogue: qt-def-stratified-manifold-without-boundary. -/
instance : ChartedSpace (𝔼 j) (S.stratum j) := S.chartedSpace j

/-- `Σ_j` is smooth (boundaryless strata).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 2.1.
Catalogue: qt-def-stratified-manifold-without-boundary. -/
instance : IsManifold (𝓡 j) ∞ (S.stratum j) := S.isManifold j

end OrientedStrata

namespace OrientedStrata

variable {H : ℕ → Type} [∀ j, TopologicalSpace (H j)] {I : ∀ j, ModelWithCorners ℝ (𝔼 j) (H j)}
  {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {m m' : ℕ}

/-- A morphism: a continuous map with `f(Σ_j) ⊆ Σ'_j`, smooth and orientation-preserving on
each stratum (into, not necessarily onto, the stratum of `Σ'`). Orientations are compared where the
differential of `f` on the stratum is invertible. Elsewhere none is asked for, so a morphism may
flatten a stratum: the example that CMS gives after the definition (p. 8) is a constant map, from
the two-sphere with one stratum to a point of an open stratum.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 2.2.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, §2.1, unnumbered, p. 7.
Catalogue: qt-def-morphism-of-oriented-stratified-manifolds. -/
structure Hom (S : OrientedStrata I X m) (S' : OrientedStrata I X' m') where
  /-- The underlying map. -/
  toFun : X → X'
  continuous : Continuous toFun
  mapsTo (j : ℕ) : MapsTo toFun (S.stratum j) (S'.stratum j)
  contMDiff (j : ℕ) : ContMDiff (I j) (I j) ∞ (mapsTo j).restrict
  isPreservedBy (j : ℕ) : (S.orientation j).IsPreservedBy (S'.orientation j) (mapsTo j).restrict

/-- An embedding: on each component `Σ^α_j` of each `Σ_j` the map `f` is a diffeomorphism onto its
image. Read here as: `Σ_j → Σ'_j` is a smooth immersion (dimensions being equal), and a topological
embedding on each connected component of `Σ_j`; so `f` may identify points of different components
(two points to one point is an embedding).
Not claimed: that `f|Σ^α_j` is a smooth embedding for the charts of `Σ^α_j` as a manifold of its
own (a component need not be open in `Σ_j` for a model `H j` that is not locally connected).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 2.2.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, §2.1, unnumbered, p. 7.
Catalogue: qt-def-morphism-of-oriented-stratified-manifolds. -/
def Hom.IsEmbedding {S : OrientedStrata I X m} {S' : OrientedStrata I X' m'} (f : S.Hom S') :
    Prop :=
  ∀ j : ℕ, IsImmersion (I j) (I j) ∞ (f.mapsTo j).restrict ∧
    ∀ y : S.stratum j,
      Topology.IsEmbedding ((connectedComponent y).domRestrict (f.mapsTo j).restrict)

end OrientedStrata

namespace ModelWithCorners

variable {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace M]
  [ChartedSpace H M]

/-- A submanifold `N ⊆ M` (charts on `N`) is neat: `∂N = N ∩ ∂M` and `N` meets `M̊`
(transversality is not asked; `∅` is not neat).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §2.1, unnumbered, p. 8.
Catalogue: qt-def-neat-submanifold. -/
def IsNeat (I : ModelWithCorners ℝ E H) (N : Set M) (J : ModelWithCorners ℝ F G)
    [ChartedSpace G N] : Prop :=
  Subtype.val '' J.boundary N = N ∩ I.boundary M ∧ (N ∩ I.interior M).Nonempty

end ModelWithCorners

/-- The model space of a `j`-manifold with boundary: `ℝ⁰` for `j = 0`, else the half-space.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 2.3.
Catalogue: qt-def-stratified-manifold-with-boundary. -/
def HalfSpaceModel : ℕ → Type
  | 0 => 𝔼 0
  | j + 1 => EuclideanHalfSpace (j + 1)

/-- Its topology.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 2.3.
Catalogue: qt-def-stratified-manifold-with-boundary. -/
instance HalfSpaceModel.instTopologicalSpace : ∀ j, TopologicalSpace (HalfSpaceModel j)
  | 0 => inferInstanceAs (TopologicalSpace (𝔼 0))
  | j + 1 => inferInstanceAs (TopologicalSpace (EuclideanHalfSpace (j + 1)))

/-- The model with corners of a `j`-manifold with boundary: `𝓡 0`, else `𝓡∂ j`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 2.3.
Catalogue: qt-def-stratified-manifold-with-boundary. -/
def halfSpaceModel : ∀ j, ModelWithCorners ℝ (𝔼 j) (HalfSpaceModel j)
  | 0 => 𝓡 0
  | j + 1 => 𝓡∂ (j + 1)

/-- An `n`-dimensional stratified manifold with boundary: strata `M_j` oriented smooth
`j`-manifolds with boundary, neat (`∂M_j = M_j ∩ ∂M`, every stratum meets `M̊`); (i) `M̊` with
`(M̊ ∩ F_j)` satisfies the frontier and finiteness conditions (its strata are open in the `M_j`);
(iii) `∂M` (charts are data) with `(∂M ∩ F_{j+1})` is a stratified `(n-1)`-manifold whose
`j`-stratum is `∂M_{j+1}`, smoothly, oriented as a boundary with the outward normal LAST: a frame
`(dι e, ν)` of `M_{j+1}`, `ν` outward, is positive iff `e` is. CMS p. 7 says only that the boundary
is oriented outwards; the usual Stokes reading puts the normal first. This library puts it last, to
agree with its `ω ∧ ∂ₜ` collars and cylinders, so that `∂(Σ × [0,1]) = Σ^rev ⊔ Σ` in every stratum
dimension (normal first differs by `(-1)^j` on a `(j+1)`-stratum): a difference from the usual
reading, which the print does not fix.
Not asked: that strata meet `∂M` transversely (CRS p. 7 asks it; CMS p. 8 replaces it by collars
of the boundary parametrisations, the data of `OrientedStratified.Bord`). `M`'s own orientation is not recorded: CRS p. 6
takes the orientation of the `n`-strata from `M`, CMS Definition 2.3 lets it differ.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 2.3.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, §2.1, unnumbered, p. 7.
Catalogue: qt-def-stratified-manifold-with-boundary. -/
structure StratifiedManifoldWithBoundary (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (HalfSpaceModel n) M] extends OrientedStrata halfSpaceModel M n where
  boundary_stratum (j : ℕ) : Subtype.val '' (halfSpaceModel j).boundary (toFiltration.stratum j) =
    toFiltration.stratum j ∩ (halfSpaceModel n).boundary M
  meets_interior : ∀ S ∈ toFiltration.strata, (S ∩ (halfSpaceModel n).interior M).Nonempty
  interior_isFrontierFinite :
    (toFiltration.restrict ((halfSpaceModel n).interior M)).IsFrontierFinite
  /-- Charts making `∂M` a topological `(n-1)`-manifold. -/
  boundaryCharts : ChartedSpace (𝔼 (n - 1)) ((halfSpaceModel n).boundary M)
  /-- The stratified boundary. -/
  boundary :
    OrientedStrata (H := fun j => 𝔼 j) (fun j => 𝓡 j) ((halfSpaceModel n).boundary M) (n - 1)
  boundary_isFrontierFinite : boundary.IsFrontierFinite
  boundary_set (j : ℤ) : boundary.set j = Subtype.val ⁻¹' toFiltration.set (j + 1)
  boundary_incl (j : ℕ) : ∃ ι : boundary.stratum j → toFiltration.stratum (j + 1 : ℕ),
    (∀ y, (ι y : M) = y.1) ∧ IsSmoothEmbedding (𝓡 j) (halfSpaceModel (j + 1)) ∞ ι ∧
    ∀ y (c : Module.Basis (Fin (j + 1)) ℝ (TangentSpace (halfSpaceModel (j + 1)) (ι y)))
      (e : Module.Basis (Fin j) ℝ (TangentSpace (𝓡 j) y)),
      (∀ i, c i.castSucc = mfderiv (𝓡 j) (halfSpaceModel (j + 1)) ι y (e i)) →
      WithLp.ofLp (show 𝔼 (j + 1) from c (Fin.last j)) 0 < 0 →
        (c.orientation = (orientation (j + 1)).toFun (ι y) ↔
          e.orientation = (boundary.orientation j).toFun y)

/-- A morphism of stratified manifolds with boundary: a morphism of the strata (smooth,
orientation-preserving, `f(M_j) ⊆ M'_j`) restricting to a morphism `∂M → ∂M'` (so `f(∂M) ⊆ ∂M'`).
As in `OrientedStrata.Hom`, orientations are compared where the differentials on the strata are
invertible, and a stratum may be flattened.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 2.4.
Catalogue: qt-def-morphism-of-stratified-manifolds-with-boundary. -/
structure StratifiedManifoldWithBoundary.Hom {n n' : ℕ} {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (HalfSpaceModel n) M] [TopologicalSpace M'] [ChartedSpace (HalfSpaceModel n') M']
    (S : StratifiedManifoldWithBoundary n M) (S' : StratifiedManifoldWithBoundary n' M') extends
    OrientedStrata.Hom S.toOrientedStrata S'.toOrientedStrata where
  /-- The restriction to the boundary. -/
  boundaryHom : S.boundary.Hom S'.boundary
  boundaryHom_apply (y) : (boundaryHom.toFun y : M') = toFun y

open scoped Classical in
/-- The star-like disc `D²_{p,ε}` (open unit disc): centre a `0`-stratum signed `ε_{p+1}`, `p`
rays at angles `2π(α-1)/p` (`α = 1, …, p`) oriented outward iff `ε_α = +`, sectors oriented
as `ℝ²` iff `ε_{p+2} = +`
(`ε_α = ε (α - 1)`, `ε_{p+1} = ε p`, `ε_{p+2} = ε (p + 1)`; `p = 0`: a point defect).
The display is on CMS p. 10; the orientations on p. 11.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, p. 11, prose.
Catalogue: qt-con-standard-neighbourhood-of-a-1-stratum-cylinder-over-a-star-l. -/
def starDisc (p : ℕ) (ε : Fin (p + 2) → ℤˣ) : StratifiedModel (fun _ => PUnit.{1}) 2 :=
  let ray : Fin p → Set (Fin 2 → ℝ) := fun α => {y | ∃ r : ℝ, 0 < r ∧
    y = r • ![Real.cos (2 * Real.pi * α / p), Real.sin (2 * Real.pi * α / p)]}
  ⟨{y | y 0 ^ 2 + y 1 ^ 2 < 1},
    ⟨fun y => if y = 0 then ⟨0, ⟨⟩⟩ else if ∃ α, y ∈ ray α then ⟨1, ⟨⟩⟩ else ⟨2, ⟨⟩⟩,
    fun y => if y = 0 then algebraMap ℝ _ ((ε ⟨p, by omega⟩ : ℤ) : ℝ)
      else if h : ∃ α, y ∈ ray α then
        ((ε h.choose.castSucc.castSucc : ℤ) : ℝ) • ExteriorAlgebra.ι ℝ y
      else ((ε (Fin.last (p + 1)) : ℤ) : ℝ) •
        (ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 2 → ℝ) * ExteriorAlgebra.ι ℝ (Pi.single 1 1))⟩⟩

/-- The standard neighbourhood `D²_{p,ε} × I` of a `1`-stratum: `s × I` a `(j+1)`-stratum for `s`
a `j`-stratum of `D²_{p,ε}`, oriented `ω_s ∧ ∂_t` (the axis upward iff `ε_{p+1} = +`).
The sheet Σ₁^α × I is oriented ε_α·(outward radial ∧ ∂_t). CMS compares the sheet with the
orientation of `ℝ³` (positive iff `ε_α = +`), names no normal, and figure (2.2) has no orientation
marks, so this is the library's reading, not fixed by print. Axis and 3-strata are as printed. I is
any set; the page has [0,1], [0,1), (0,1], (0,1).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, p. 11, prose.
Catalogue: qt-con-standard-neighbourhood-of-a-1-stratum-cylinder-over-a-star-l. -/
def starCylinder (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (I : Set ℝ) :
    StratifiedModel (fun _ => PUnit.{1}) 3 :=
  ⟨{y | Fin.init y ∈ (starDisc p ε).carrier ∧ y (Fin.last 2) ∈ I},
    (StratifiedModel.cylinder (L := fun _ => PUnit.{1}) (starDisc p ε)).strat⟩

/-- The four intervals `[0, 1]`, `[0, 1)`, `(0, 1]`, `(0, 1)` of the cylinders.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, p. 11, prose.
Catalogue: qt-con-standard-neighbourhood-of-a-1-stratum-cylinder-over-a-star-l. -/
def unitIntervals : Set (Set ℝ) := {Icc 0 1, Ico 0 1, Ioc 0 1, Ioo 0 1}

namespace OrientedStratification

variable {L : ℕ → Type*} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- `x ∈ S` has a stratumwise chart from a model in `N` (an isomorphism of stratified manifolds
with boundary): `φ` is a homeomorphism from the model's carrier onto a neighbourhood of `x` in `S`,
carrying labels to labels, and on each stratum `T` of the model (a component, in the carrier, of
the points of one dimension) a smooth immersion carrying orientations to positive multiples: near
each `y`, `φ` agrees on `T` with a map `ψ` smooth at `y` with injective differential. `φ` need not
be smooth across strata.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, p. 11, prose.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Definition 2.4.
Catalogue: qt-def-the-bordism-category-borde-3-of-admissible-stratified-bordis. -/
def IsStratumwiseModelledAt {n : ℕ} (N : Set (StratifiedModel L n)) (I : ModelWithCorners ℝ E H)
    (s : OrientedStratification L E M) (S : Set M) (x : M) : Prop :=
  ∃ X ∈ N, ∃ φ : (Fin n → ℝ) → M, MapsTo φ X.carrier S ∧ InjOn φ X.carrier ∧
    IsEmbedding (X.carrier.domRestrict φ) ∧ φ '' X.carrier ∈ 𝓝[S] x ∧
    ∀ y ∈ X.carrier, s.label (φ y) = X.strat.label y ∧ ∃ ψ : (Fin n → ℝ) → M,
      ψ =ᶠ[𝓝[connectedComponentIn
        (X.carrier ∩ {z | (X.strat.label z).1 = (X.strat.label y).1}) y] y] φ ∧
      ContMDiffWithinAt 𝓘(ℝ, Fin n → ℝ) I ∞ ψ X.carrier y ∧
      Function.Injective (mfderivWithin 𝓘(ℝ, Fin n → ℝ) I ψ X.carrier y) ∧
      ∃ c : ℝ, 0 < c ∧ s.orient (φ y) = c • ExteriorAlgebra.map
        (show (Fin n → ℝ) →L[ℝ] E from mfderivWithin 𝓘(ℝ, Fin n → ℝ) I ψ X.carrier y).toLinearMap
        (X.strat.orient y)

end OrientedStratification
