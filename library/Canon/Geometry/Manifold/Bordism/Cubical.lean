import Canon.Geometry.Manifold.Bordism.TwoBordism
import Canon.Geometry.Manifold.Bordism.Collar.CompactManifold
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Canon.Geometry.Manifold.Corners
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Category.TopCat.Basic

open Set Topology Manifold CategoryTheory TopologicalSpace
open scoped ContDiff

noncomputable section

universe u

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

/-- An `⟨n⟩`-diagram: a functor `2ⁿ → Top` from the `n`-fold product of the arrow category
`0 → 1`.
See more: Lauda–Pfeiffer, Open-closed strings: Two-dimensional extended TQFTs and Frobenius
algebras, §3.1.3.
Catalogue: qt-def-n-diagram-laures. -/
abbrev TopCat.CubeDiagram (n : ℕ) : Type (u + 1) := (Fin n → Bool) ⥤ TopCat.{u}

/-- An `⟨n⟩`-diagram of inclusions: every morphism of `2ⁿ` goes to a topological embedding.
See more: Lauda–Pfeiffer, Open-closed strings: Two-dimensional extended TQFTs and Frobenius
algebras, §3.1.3.
Catalogue: qt-def-n-diagram-laures. -/
def TopCat.CubeDiagram.IsOfInclusions {n : ℕ} (D : TopCat.CubeDiagram.{u} n) : Prop :=
  ∀ ⦃a b : Fin n → Bool⦄ (f : a ⟶ b), IsEmbedding (D.map f)

namespace ChartedSpace.JanichStructure

variable {m n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

/-- The stratum `M(a) = ⋂_{aᵢ = 0} ∂ᵢM` of an `⟨n⟩`-manifold (`{i | a ≤ e'ᵢ} = {i | aᵢ = 0}`);
the empty intersection gives `M(1,…,1) = M`, the source's separate case.
See more: Lauda–Pfeiffer, Open-closed strings: two-dimensional extended TQFTs and Frobenius
algebras, §3.1.3, formula (3.4).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §8.1, unnumbered
(prose after Example 8.5).
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §3.1.1,
unnumbered.
Catalogue: qt-con-n-diagram-of-inclusions-associated-to-an-n-manifold. -/
def stratum (F : JanichStructure (m := m) X n) : (Fin n → Bool) →o Set X where
  toFun a := ⋂ (i) (_ : a i = false), F.face i
  monotone' a b hab := iInter₂_mono' fun i hi => ⟨i, by
    have h := hab i
    rw [hi] at h
    cases ha : a i
    · rfl
    · rw [ha] at h
      exact absurd Bool.false_lt_true (not_lt_of_ge h), subset_rfl⟩

/-- The `⟨n⟩`-diagram of inclusions `M : 2ⁿ → Top` of an `⟨n⟩`-manifold: `a ↦ M(a)`, with the
inclusions of strata.
See more: Lauda–Pfeiffer, Open-closed strings: two-dimensional extended TQFTs and Frobenius algebras,
§3.1.3, formula (3.4).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §8.1, unnumbered
(prose after Example 8.5).
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §3.1.1,
unnumbered.
Catalogue: qt-con-n-diagram-of-inclusions-associated-to-an-n-manifold. -/
def diagram (F : JanichStructure (m := m) X n) : TopCat.CubeDiagram.{u} n where
  obj a := TopCat.of (F.stratum a)
  map f :=
    TopCat.ofHom ⟨inclusion (F.stratum.monotone fun i => leOfHom (f i)), continuous_inclusion _⟩

end ChartedSpace.JanichStructure

/-- An `n`-dimensional cubical `k`-bordism: a compact Hausdorff smooth `⟨k⟩`-manifold `M` on
`ℝⁿ₊` with `∂ᵢM = ∂ᵢ,in M ⊔ ∂ᵢ,out M` (disjoint closed pieces). The faces of `∂ᵢ,in M` are its
intersections with the `∂ⱼM`, `j ≠ i`, decomposed by restriction, which is the source's recursive
clause.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 8.2.
Catalogue: qt-def-cubical-k-bordism. -/
structure CubicalBordism (k n : ℕ) where
  /-- The underlying manifold `M`. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanQuadrant n) carrier]
  [isManifold : IsManifold (𝓠 n) ∞ carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  /-- The faces `(∂₀M, …, ∂ₖ₋₁M)`. -/
  faces : ChartedSpace.JanichStructure (m := n) carrier k
  /-- The incoming part `∂ᵢ,in M`. -/
  faceIn : Fin k → Set carrier
  /-- The outgoing part `∂ᵢ,out M`. -/
  faceOut : Fin k → Set carrier
  isClosed_faceIn : ∀ i, IsClosed (faceIn i)
  isClosed_faceOut : ∀ i, IsClosed (faceOut i)
  union_eq : ∀ i, faceIn i ∪ faceOut i = faces.face i
  disjoint : ∀ i, Disjoint (faceIn i) (faceOut i)

attribute [instance] CubicalBordism.topologicalSpace CubicalBordism.chartedSpace
  CubicalBordism.isManifold CubicalBordism.compactSpace CubicalBordism.t2Space

/-- A cubical `0`-bordism: a closed `n`-manifold (an `⟨0⟩`-manifold has empty boundary).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 8.2.
Catalogue: qt-def-cubical-0-bordism. -/
abbrev CubicalZeroBordism (n : ℕ) : Type (u + 1) := CubicalBordism.{u} 0 n

namespace CubicalBordism

/-- An `n`-dimensional `k`-bordism: for each direction `i` (`0`-indexed, the source's `i + 1`) each
of `∂ᵢ,in M` and `∂ᵢ,out M` is, as a cubical `(k-1)`-bordism, a product `N × [0,1]^(k-1-i)` with
`N` an `(n-k+i)`-dimensional `i`-bordism. That is, it is the image of a smooth embedding `e` of this
product, in the earlier directions `j < i` the incoming and outgoing parts of `M` are those of `N`,
and in the later directions they are the ends `0` and `1` of the coordinates of the cube. So the
part is constant in the later directions. The source's range `1 ≤ i ≤ n - 1` is read `1 ≤ i ≤ k`;
no `k`-bordism has `k > n`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 8.2.
Catalogue: qt-def-k-fold-bordism-cubical-with-product-collar-condition. -/
def IsKBordism {k n : ℕ} (M : CubicalBordism.{u} k n) : Prop :=
  ∀ i : Fin k, ∀ S ∈ ({M.faceIn i, M.faceOut i} : Set (Set M.carrier)),
    ∃ d, d + (k - 1 - i) + 1 = n ∧
      ∃ N : CubicalBordism.{u} i d, N.IsKBordism ∧
        ∃ e : N.carrier × (Fin (k - 1 - i) → unitInterval) → M.carrier,
          IsSmoothEmbedding ((𝓠 d).prod (ModelWithCorners.pi fun _ : Fin (k - 1 - i) => 𝓡∂ 1))
            (𝓠 n) ∞ e ∧ range e = S ∧
          (∀ j : Fin i, e ⁻¹' M.faceIn (j.castLE i.2.le) = {p | p.1 ∈ N.faceIn j} ∧
            e ⁻¹' M.faceOut (j.castLE i.2.le) = {p | p.1 ∈ N.faceOut j}) ∧
          ∀ l : Fin (k - 1 - i), ∀ j : Fin k, (j : ℕ) = i + 1 + l →
            e ⁻¹' M.faceIn j = {p | p.2 l = 0} ∧ e ⁻¹' M.faceOut j = {p | p.2 l = 1}
termination_by k
decreasing_by exact i.2

/-- The stratum `(ℝᵐ × [0,1]ᵏ)(a)` inside `ℝᵐ × ℝᵏ`: all cube coordinates in `[0,1]`, and
`xⱼ ∈ {0,1}` whenever `aⱼ = 0`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 8.7.
Catalogue: qt-def-neat-embedding-of-a-cubical-k-bordism. -/
def ambientStratum (m : ℕ) {k : ℕ} (a : Fin k → Bool) :
    Set (EuclideanSpace ℝ (Fin m) × (Fin k → ℝ)) :=
  {p | (∀ j, p.2 j ∈ Icc 0 1) ∧ ∀ j, a j = false → p.2 j = 0 ∨ p.2 j = 1}

/-- A neat embedding `M → ℝᵐ × [0,1]ᵏ`: a smooth embedding `ι`, hence a natural transformation of
`⟨k⟩`-diagrams by restriction, with `ι⁻¹(ℝᵐ × [0,1]ᵏ)(b) = M(b)` for every `b`, carrying
`∂ⱼ,in M` to `xⱼ = 0` and `∂ⱼ,out M` to `xⱼ = 1`, transverse: along `M(b)` the differential of
`(xⱼ ∘ ι)_{bⱼ = 0}` is onto (this gives (2) for every pair `b < a`).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 8.7.
Catalogue: qt-def-neat-embedding-of-a-cubical-k-bordism. -/
structure NeatEmbedding {k n : ℕ} (M : CubicalBordism.{u} k n) (m : ℕ) where
  /-- The embedding `ι : M → ℝᵐ × ℝᵏ`. -/
  toFun : M.carrier → EuclideanSpace ℝ (Fin m) × (Fin k → ℝ)
  isSmoothEmbedding :
    IsSmoothEmbedding (𝓠 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (Fin k → ℝ)) ∞ toFun
  preimage_ambientStratum : ∀ b, toFun ⁻¹' ambientStratum m b = M.faces.stratum b
  mapsTo_faceIn : ∀ j, MapsTo toFun (M.faceIn j) {p | p.2 j = 0}
  mapsTo_faceOut : ∀ j, MapsTo toFun (M.faceOut j) {p | p.2 j = 1}
  transverse : ∀ b, ∀ x ∈ M.faces.stratum b, Function.Surjective
    (mfderiv (𝓠 n) 𝓘(ℝ, {j // b j = false} → ℝ)
      (fun y (j : {j // b j = false}) => (toFun y).2 j) x)

end CubicalBordism

/-- A representative of a `k`-morphism of a geometric bordism category (ambient dimension
`n = k + c`) on the compact `k`-manifold with corners `M` (the source's `X`): manifolds `X⁽ⁱ⁾` on
`ℝᵏ₊ × ℝ^(c-i)`, `X⁽ᶜ⁾` identified with `M`, each `X⁽ⁱ⁺¹⁾` collared in `X⁽ⁱ⁾` by an open smooth
embedding `X⁽ⁱ⁺¹⁾ × (−1, 1) → X⁽ⁱ⁾`, and the arrow of time, an orientation of the normal line
relative to `∂ₜ`. The chain sits in the fixed ambient `M × ℝᶜ`: `X⁽⁰⁾` by an open smooth
embedding, `X⁽ⁱ⁺¹⁾` through its collar at `t = 0`, and `X⁽ᶜ⁾ = M` as `M × {0}`. Two
representatives are distinct terms even when they agree near `M`; the `k`-morphism is the germ
class `GeometricBordismMorphism.Germ`, the quotient by `GeometricBordismMorphism.GermEquiv`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Remark A.1, (A.2).
Catalogue: qt-def-manifold-with-corners-stratified-by-germs-geometric-bordism. -/
structure GeometricBordismMorphism (k c : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant k) M] [IsManifold (𝓠 k) ∞ M] [CompactSpace M] [T2Space M]
    where
  /-- The manifold `X⁽ⁱ⁾`, of dimension `n - i`. -/
  X : Fin (c + 1) → Type u
  [topologicalSpace : ∀ i, TopologicalSpace (X i)]
  [chartedSpace : ∀ i : Fin (c + 1),
    ChartedSpace (ModelProd (EuclideanQuadrant k) (EuclideanSpace ℝ (Fin (c - i)))) (X i)]
  [isManifold : ∀ i : Fin (c + 1), IsManifold ((𝓠 k).prod (𝓡 (c - i))) ∞ (X i)]
  /-- The identification `X⁽ᶜ⁾ ≅ M`. -/
  ident : Diffeomorph ((𝓠 k).prod (𝓡 (c - Fin.last c))) (𝓠 k) (X (Fin.last c)) M ∞
  /-- The collar of `X⁽ⁱ⁺¹⁾` in `X⁽ⁱ⁾`. -/
  collar : ∀ i : Fin c, X i.succ × (⟨Ioo (-1) 1, isOpen_Ioo⟩ : Opens ℝ) → X i.castSucc
  isSmoothEmbedding_collar : ∀ i : Fin c,
    IsSmoothEmbedding (((𝓠 k).prod (𝓡 (c - i.succ))).prod 𝓘(ℝ)) ((𝓠 k).prod (𝓡 (c - i.castSucc)))
      ∞ (collar i)
  isOpen_range_collar : ∀ i, IsOpen (range (collar i))
  /-- The arrow of time on `X⁽ⁱ⁺¹⁾ ⊂ X⁽ⁱ⁾`, relative to `∂ₜ`. -/
  arrow : ∀ i : Fin c, X i.succ → Orientation ℝ ℝ (Fin 1)
  isLocallyConstant_arrow : ∀ i, IsLocallyConstant (arrow i)
  /-- The chain in the ambient `M × ℝᶜ`. -/
  toAmbient : ∀ i, X i → M × EuclideanSpace ℝ (Fin c)
  isSmoothEmbedding_toAmbient :
    IsSmoothEmbedding ((𝓠 k).prod (𝓡 (c - (0 : Fin (c + 1))))) ((𝓠 k).prod (𝓡 c)) ∞ (toAmbient 0)
  isOpen_range_toAmbient : IsOpen (range (toAmbient 0))
  toAmbient_collar : ∀ (i : Fin c) (y : X i.succ),
    toAmbient i.castSucc
        (collar i (y, ⟨0, show (0 : ℝ) ∈ Ioo (-1) 1 from ⟨by norm_num, by norm_num⟩⟩)) =
      toAmbient i.succ y
  toAmbient_last : ∀ x, toAmbient (Fin.last c) x = (ident x, 0)

attribute [instance] GeometricBordismMorphism.topologicalSpace
  GeometricBordismMorphism.chartedSpace GeometricBordismMorphism.isManifold

namespace GeometricBordismMorphism

variable {k c : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant k) M]
  [IsManifold (𝓠 k) ∞ M] [CompactSpace M] [T2Space M]

/-- The inclusion `M ↪ X⁽ⁱ⁾` of `M = X⁽ᶜ⁾`: the composite of the collars at `t = 0`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Remark A.1, (A.2).
Catalogue: qt-def-manifold-with-corners-stratified-by-germs-geometric-bordism. -/
def incl (B : GeometricBordismMorphism.{u} k c M) (i : Fin (c + 1)) : M → B.X i :=
  Fin.reverseInduction (motive := fun i => M → B.X i) B.ident.symm
    (fun j f x => B.collar j (f x, ⟨0, show (0 : ℝ) ∈ Ioo (-1) 1 from ⟨by norm_num, by norm_num⟩⟩))
    i

/-- The future side of `X⁽ⁱ⁺¹⁾` in `X⁽ⁱ⁾`, in the ambient `M × ℝᶜ`: the points `collar (y, t)`
with `t > 0` where the arrow of time is `∂ₜ` and with `t < 0` where it is `-∂ₜ`. It depends on the
collar only through the side of `X⁽ⁱ⁺¹⁾` the arrow points to.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Remark A.1, (A.2).
Catalogue: qt-def-manifold-with-corners-stratified-by-germs-geometric-bordism. -/
def futureSide (B : GeometricBordismMorphism.{u} k c M) (i : Fin c) :
    Set (M × EuclideanSpace ℝ (Fin c)) :=
  B.toAmbient i.castSucc '' {p | ∃ y t, B.collar i (y, t) = p ∧
    (0 < (t : ℝ) ∧ B.arrow i y = (Module.Basis.singleton (Fin 1) ℝ).orientation ∨
      (t : ℝ) < 0 ∧ B.arrow i y = -(Module.Basis.singleton (Fin 1) ℝ).orientation)}

/-- Germ equivalence of representatives (agreement near `M`), in the fixed ambient `M × ℝᶜ`: on
some neighbourhood of `M × {0}` the images of the `X⁽ⁱ⁾` coincide and so do the future sides of
the `X⁽ⁱ⁺¹⁾ ⊂ X⁽ⁱ⁾`, i.e. the oriented normal lines (eventual equality along `𝓝ˢ (M × {0})`). The
collar parametrisations are not compared.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Remark A.1, (A.2).
Catalogue: qt-def-manifold-with-corners-stratified-by-germs-geometric-bordism. -/
def GermEquiv (B B' : GeometricBordismMorphism.{u} k c M) : Prop :=
  (∀ i, range (B.toAmbient i) =ᶠ[𝓝ˢ (range fun x : M => (x, 0))] range (B'.toAmbient i)) ∧
    ∀ i, B.futureSide i =ᶠ[𝓝ˢ (range fun x : M => (x, 0))] B'.futureSide i

end GeometricBordismMorphism

/-- A `k`-morphism of a geometric bordism category (ambient dimension `n = k + c`) on the compact
manifold with corners `M` (the source's `X`): a chain of germs `X⁽⁰⁾ ⊃ ⋯ ⊃ X⁽ᶜ⁾ = M`,
`dim X⁽ⁱ⁾ = n - i`, with arrows of time on the successive normal lines; the class of a
representative `GeometricBordismMorphism` in the ambient `M × ℝᶜ` under germ equivalence
(representatives whose chains and arrows coincide near `M` define the same `k`-morphism).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Remark A.1, (A.2).
Catalogue: qt-def-manifold-with-corners-stratified-by-germs-geometric-bordism. -/
def GeometricBordismMorphism.Germ (k c : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant k) M] [IsManifold (𝓠 k) ∞ M] [CompactSpace M] [T2Space M] :
    Type (u + 1) :=
  Quot (GeometricBordismMorphism.GermEquiv.{u} (k := k) (c := c) (M := M))

/-- Auxiliary: coordinates compatible with `p : ℝ² → ℝ` near `q`, stronger than the printed
notion `KernelCoordinates`: smooth charts `y = (y₀, y₁)` of `ℝ²` near `q` and `ψ` of `ℝ` near
`p q` with `ψ ∘ p = y₁`, so `ker dp = ⟨∂/∂y₀⟩` on the chart.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §1.2.5
(auxiliary; the printed notion is `KernelCoordinates`).
Catalogue: qt-def-standard-coordinates-on-r-compatible-with-the-projection-to. -/
structure StandardCoordinates (p : ℝ × ℝ → ℝ) (q : ℝ × ℝ) where
  /-- The chart `y = (y₀, y₁)` of `ℝ²`, defined near `q`. -/
  chart : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)
  /-- The chart `ψ` of `ℝ` near `p q`, with `ψ ∘ p = y₁` on the source of `y`. -/
  lineChart : OpenPartialHomeomorph ℝ ℝ
  mem_source : q ∈ chart.source
  mapsTo : MapsTo p chart.source lineChart.source
  contDiffOn : ContDiffOn ℝ ∞ chart chart.source
  contDiffOn_symm : ContDiffOn ℝ ∞ chart.symm chart.target
  contDiffOn_line : ContDiffOn ℝ ∞ lineChart lineChart.source
  contDiffOn_line_symm : ContDiffOn ℝ ∞ lineChart.symm lineChart.target
  snd_chart : ∀ x ∈ chart.source, (chart x).2 = lineChart (p x)

namespace StandardCoordinates

variable {p : ℝ × ℝ → ℝ} {q : ℝ × ℝ}

/-- Auxiliary: `(y₀, y₁)` preserves the standard orientation of `ℝ²` (at `q`).
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §1.2.5
(auxiliary; the printed notion is `KernelCoordinates.IsPlaneOriented`).
Catalogue: qt-def-standard-coordinates-on-r-compatible-with-the-projection-to. -/
def PreservesPlaneOrientation (c : StandardCoordinates p q) : Prop :=
  0 < LinearMap.det (fderiv ℝ c.chart q : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)

/-- Auxiliary: `dp(∂/∂y₁)` at `q` is positive: the orientation of `ℝ` induced by `∂/∂y₁` is the
standard one.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §1.2.5
(auxiliary; the printed notion is `KernelCoordinates.IsLineOriented`).
Catalogue: qt-def-standard-coordinates-on-r-compatible-with-the-projection-to. -/
def PreservesLineOrientation (c : StandardCoordinates p q) : Prop :=
  0 < fderiv ℝ p q (fderiv ℝ c.chart.symm (c.chart q) (0, 1))

end StandardCoordinates

/-- Standard coordinates at `q` for `p : ℝ² → ℝ`: a chart `y = (y₀, y₁)` of `ℝ²` near `q`,
smooth with smooth inverse, in which the kernel of `dp` at `q` is the span of `∂/∂y₀`, where
`∂/∂y₀ = d(y⁻¹)(1, 0)` at `y q`. The condition is at `q` only: `y₁` need not be a function of `p`
near `q` (the stronger notion is `StandardCoordinates`). The ker of a zero `dp` is `ℝ²`, which no
span of one vector is, so there are none where `dp = 0`.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §1.2.5.
Catalogue: qt-def-standard-coordinates-on-r-compatible-with-the-projection-to. -/
structure KernelCoordinates (p : ℝ × ℝ → ℝ) (q : ℝ × ℝ) where
  /-- The chart `y = (y₀, y₁)` of `ℝ²`, defined near `q`. -/
  chart : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)
  mem_source : q ∈ chart.source
  contDiffOn : ContDiffOn ℝ ∞ chart chart.source
  contDiffOn_symm : ContDiffOn ℝ ∞ chart.symm chart.target
  /-- `ker dp_q = ⟨∂/∂y₀⟩`. -/
  ker_fderiv : LinearMap.ker (fderiv ℝ p q : (ℝ × ℝ) →ₗ[ℝ] ℝ) =
    Submodule.span ℝ {fderiv ℝ chart.symm (chart q) (1, 0)}

namespace KernelCoordinates

variable {p : ℝ × ℝ → ℝ} {q : ℝ × ℝ}

/-- `(y₀, y₁)` preserves the standard orientation of `ℝ²` (at `q`).
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §1.2.5.
Catalogue: qt-def-standard-coordinates-on-r-compatible-with-the-projection-to. -/
def IsPlaneOriented (c : KernelCoordinates p q) : Prop :=
  0 < LinearMap.det (fderiv ℝ c.chart q : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)

/-- `dp(∂/∂y₁)` at `q` is positive: the orientation of `ℝ` induced by the image of `∂/∂y₁` is
the standard one.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §1.2.5.
Catalogue: qt-def-standard-coordinates-on-r-compatible-with-the-projection-to. -/
def IsLineOriented (c : KernelCoordinates p q) : Prop :=
  0 < fderiv ℝ p q (fderiv ℝ c.chart.symm (c.chart q) (0, 1))

end KernelCoordinates
