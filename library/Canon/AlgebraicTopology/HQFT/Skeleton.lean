import Canon.AlgebraicTopology.HQFT.Cohomological
import Canon.AlgebraicTopology.HQFT.Lattice
import Canon.AlgebraicTopology.HQFT.PiSystem
import Canon.Topology.CWComplex.Classical.SurfaceSkeleton

open scoped Manifold TensorProduct
open Set Topology Topology.CWComplex

universe u v

noncomputable section

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  [DecidableEq π]

local notation "cpx" => Complex.orthonormalBasisOneI.repr

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

namespace Cobordism.Skeleton

variable {W : Cobordism.{u} 1} (Γ : W.Skeleton)

/-- `w` lists the edges of `Γ` ending at `u` once each, clockwise: in an orientation preserving
chart `ψ` at `u`, the `k`-th edge last enters the disc `ψ(B(0, r))` at `ψ(r e^{iθₖ})`, the
arguments `θₖ` strictly decreasing within one turn. The condition is topological: edges need not
be differentiable, and their last entry points into a small disc are in the cyclic order at `u`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.3, unnumbered.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems. -/
def IsVertexWord (u : cell Γ.carrier 0) (w : List (OrientedEdge Γ.carrier)) : Prop :=
  w.Nodup ∧ (∀ ε, ε ∈ w ↔ (ε.tgt : W.W) = map 0 u ![]) ∧
  ∃ (ψ : C(EuclideanSpace ℝ (Fin (1 + 1)), W.W)) (θ : Fin w.length → ℝ) (r : ℝ),
    IsOrientedChart (𝓡∂ (1 + 1)) W.orientation 1 ψ ∧ ψ 0 = map 0 u ![] ∧ StrictAnti θ ∧
    (∀ k l, θ k < θ l + 2 * Real.pi) ∧ 0 < r ∧ ∀ k, ∃ t : unitInterval,
      (w.get k).path t = ψ (cpx ((r : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I))) ∧
      ∀ s, t < s → (w.get k).path s ∈ ψ '' Metric.ball 0 r

/-- A π-system on `Γ`: `g_{e⁻¹} = g_e⁻¹`, and `g_{e₁} ⋯ g_{eₙ} = 1` over the incoming edges of
each vertex in `Int W`, read against the orientation of `W`; feet carry no condition.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.3, unnumbered.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems. -/
structure PiSystem (π : Type*) [Group π] extends Topology.CWComplex.PiSystem Γ.carrier π where
  /-- The product over the incoming edges of an interior vertex is `1`. -/
  prod_vertex : ∀ u : cell Γ.carrier 0, map 0 u ![] ∉ W.boundary →
    ∃ w, Γ.IsVertexWord u w ∧ (w.map toFun).prod = 1

/-- `Γ` is tame: every point `p` of every open edge is the centre `ψ(0) = p` of an orientation
preserving chart `ψ` with `ψ ∘ cpx` an edge chart, as for the smooth or PL skeletons of the
source. The sides of an edge are read in such charts, so homotopy is defined on tame skeletons.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.3, unnumbered.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems. -/
def IsTame : Prop :=
  ∀ (e : cell Γ.carrier 1), ∀ p ∈ openCell 1 e, ∃ ψ : C(EuclideanSpace ℝ (Fin (1 + 1)), W.W),
    IsOrientedChart (𝓡∂ (1 + 1)) W.orientation 1 ψ ∧ Γ.IsEdgeChart (ψ ∘ cpx) ∧ ψ 0 = p

/-- `U`, `V` are the components of `W \ Γ` right and left of `ε`: in an oriented edge chart `ψ`
whose diameter `ε` runs from `ψ(-1)` to `ψ(1)`, `U ∋ ψ(-i/2)` and `V ∋ ψ(i/2)`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.3, unnumbered.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems. -/
def IsSides (ε : OrientedEdge Γ.carrier) (U V : ConnectedComponents ↥Γ.carrierᶜ) : Prop :=
  ∃ (ψ : C(EuclideanSpace ℝ (Fin (1 + 1)), W.W)) (s t : unitInterval),
    IsOrientedChart (𝓡∂ (1 + 1)) W.orientation 1 ψ ∧ Γ.IsEdgeChart (ψ ∘ cpx) ∧ s < t ∧
    ε.path s = ψ (cpx (-1)) ∧ ε.path t = ψ (cpx 1) ∧ ∀ y : ↥Γ.carrierᶜ,
      ((y : W.W) = ψ (cpx (-Complex.I / 2)) → U = ConnectedComponents.mk y) ∧
      ((y : W.W) = ψ (cpx (Complex.I / 2)) → V = ConnectedComponents.mk y)

variable {Γ}

/-- On a tame skeleton `Γ`, `γ : π₀(W \ Γ) → π`, equal to `1` on every component containing a
base point of `∂W`, carries `g` to `g'`: `g'_e = γ(U) g_e γ(V)⁻¹` with `U`, `V` the components
right and left of `e`. Tameness gives every oriented edge sides, so the law binds every edge.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.3, unnumbered.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems. -/
def PiSystem.IsGaugeTransform (γ : ConnectedComponents ↥Γ.carrierᶜ → π) (g g' : Γ.PiSystem π) :
    Prop :=
  Γ.IsTame ∧
    (∀ y : ↥Γ.carrierᶜ, (y : W.W) ∈ W.boundaryBasepoints → γ (ConnectedComponents.mk y) = 1) ∧
    ∀ ε U V, Γ.IsSides ε U V → g'.toFun ε = γ U * g.toFun ε * (γ V)⁻¹

/-- Two π-systems on a tame `Γ` are homotopic if some gauge function carries one to the other.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.3, unnumbered.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems. -/
def PiSystem.IsHomotopic (g g' : Γ.PiSystem π) : Prop := ∃ γ, g.IsGaugeTransform γ g'

/-- `g'` is obtained from `g` by a homotopy move at `U`: a gauge function `1` off `U`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.3, unnumbered.
Catalogue: qt-def-system-on-a-skeleton-and-homotopy-of-systems. -/
def PiSystem.IsHomotopyMove (U : ConnectedComponents ↥Γ.carrierᶜ) (g g' : Γ.PiSystem π) : Prop :=
  ∃ γ, (∀ V, V ≠ U → γ V = 1) ∧ g.IsGaugeTransform γ g'

end Cobordism.Skeleton

/-- A splitting of `M`: on the component of each base point `b`, `n ≥ 1` points `x₁, …, xₙ` with
`h₁, …, hₙ ∈ π₁(X, x)ᵐᵒᵖ`, met in order by a loop `ℓ` once around from `b` along the orientation,
`h₁ ⋯ hₙ` the class of `charMap ∘ ℓ`. `M = ∅` has only the empty splitting.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.5, Step 1.
Catalogue: qt-def-split-1-dimensional-x-manifold-and-its-module-a-m. -/
structure XManifold.Splitting (M : XManifold.{u} X x 1) where
  /-- The number of split points on each component. -/ n : M.basepoints → ℕ
  n_pos : ∀ b, 0 < n b
  /-- The split points `x₁, …, xₙ`. -/ point : ∀ b, Fin (n b) → M.M
  /-- The attached elements `h₁, …, hₙ`. -/ label : ∀ b, Fin (n b) → (FundamentalGroup X x)ᵐᵒᵖ
  isSplit : ∀ b : M.basepoints, ∃ (ℓ : Path (b : M.M) b) (t : Fin (n b) → unitInterval),
    InjOn ℓ (Iio 1) ∧ range ℓ = connectedComponent (b : M.M) ∧
    (∀ s : unitInterval, 0 < s → s < 1 → ∀ᶠ s' in 𝓝[>] s,
      0 < (((M.orientation.sign (ℓ s) : ℤˣ) : ℤ) : ℝ) *
        (extChartAt (𝓡 1) (ℓ s) (ℓ s') 0 - extChartAt (𝓡 1) (ℓ s) (ℓ s) 0)) ∧
    StrictMono t ∧ (∀ i, 0 < t i ∧ t i < 1 ∧ ℓ (t i) = point b i) ∧
    (List.ofFn (label b)).prod = .op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((ℓ.map M.charMap.continuous).cast (M.charMap_basepoint b b.2).symm
        (M.charMap_basepoint b b.2).symm)))

/-- The split points of a splitting, indexed by their base point and position.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.5, Step 1.
Catalogue: qt-def-split-1-dimensional-x-manifold-and-its-module-a-m. -/
abbrev XManifold.Splitting.SplitPoint {M : XManifold.{u} X x 1} (s : M.Splitting) : Type u :=
  Σ b : M.basepoints, Fin (s.n b)

/-- The module `A(M) = ⨂_r L_{h_r}` over all split points (`K` for `M = ∅`).
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.5, Step 1.
Catalogue: qt-def-split-1-dimensional-x-manifold-and-its-module-a-m. -/
abbrev XManifold.Splitting.splitModule {M : XManifold.{u} X x 1} (s : M.Splitting)
    (𝒜 : π → Submodule K L) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) : Type _ :=
  ⨂[K] p : s.SplitPoint, 𝒜 (φ (s.label p.1 p.2))

/-- `s` is the splitting dual to the trivialization `t`: its split points are the centres
`Φ_e(0)` of the edges `e`, the one of `e` carrying `g_e` for `e` canonically oriented.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.5, Step 1.
Catalogue: qt-def-split-1-dimensional-x-manifold-and-its-module-a-m. -/
def XManifold.Trivialization.IsDualSplitting {M : XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]
    (t : M.Trivialization) (s : M.Splitting) : Prop :=
  ∃ e : s.SplitPoint ≃ cell (univ : Set M.M) 1, ∀ p,
    s.point p.1 p.2 = Topology.CWComplex.map 1 (e p) 0 ∧
      s.label p.1 p.2 = t.system (e p, t.positive (e p))

/-- `(Γ, g)` extends the splittings of `∂W`: the feet are the split points, and `g` is the
attached value on each leg directed into `W` at `M₀`, resp. out of `W` at `M₁`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.5, Step 2.
Catalogue: qt-def-g-extends-the-splitting-of-w. -/
def Cobordism.Skeleton.PiSystem.Extends {W : XSurface.{u} X x} {Γ : W.toCobordism.Skeleton}
    (g : Γ.PiSystem (FundamentalGroup X x)ᵐᵒᵖ) (s₀ : W.xBase₀.Splitting)
    (s₁ : W.xBase₁.Splitting) : Prop :=
  {y | ∃ v, Γ.IsFoot v ∧ map 0 v ![] = y} =
      range (fun p : s₀.SplitPoint => W.incl₀ (s₀.point p.1 p.2)) ∪
        range (fun p : s₁.SplitPoint => W.incl₁ (s₁.point p.1 p.2)) ∧
    (∀ (p : s₀.SplitPoint) ε, (ε.src : W.W) = W.incl₀ (s₀.point p.1 p.2) →
      g.toFun ε = s₀.label p.1 p.2) ∧
    ∀ (p : s₁.SplitPoint) ε, (ε.tgt : W.W) = W.incl₁ (s₁.point p.1 p.2) →
      g.toFun ε = s₁.label p.1 p.2

/-- A skeleton presentation: `(Γ, g)` extending the splittings with `g̃ ≃ charMap`, flag data
with cells the interior vertices and sides their vertex words, inputs the legs from `M₀` and
outputs the legs from `M₁` (there `g = h⁻¹`).
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.5, Step 2.
Catalogue: qt-con-cobordism-homomorphism-w-g-a-m0-a-m1-via-a-skeleton-extendin. -/
structure XSurface.SkeletonPresentation (W : XSurface.{u} X x) (s₀ : W.xBase₀.Splitting)
    (s₁ : W.xBase₁.Splitting) (k₀ m k₁ : ℕ) extends FlagData k₀ m k₁ where
  /-- The skeleton `Γ`. -/ skeleton : W.toCobordism.Skeleton
  /-- The π-system `g` on `Γ`. -/ system : skeleton.PiSystem (FundamentalGroup X x)ᵐᵒᵖ
  extends_splitting : system.Extends s₀ s₁
  isCharacteristic : ∃ (_ : CWComplex (univ : Set W.W)) (f : C(W.W, X)),
    skeleton.IsCharacteristicMap system.toPiSystem f ∧ f.HomotopicRel W.charMap W.basepoints
  /-- The split points of `M₀`, enumerated. -/ point₀ : Fin k₀ ≃ s₀.SplitPoint
  /-- The split points of `M₁`, enumerated. -/ point₁ : Fin k₁ ≃ s₁.SplitPoint
  /-- The oriented edge of a slot, directed into the vertex of its cell. -/
  edge : Fin k₀ ⊕ (Fin m × Fin 2) ⊕ Fin k₁ → OrientedEdge skeleton.carrier
  /-- The interior vertex of each cell. -/
  vertex : Cell ≃ {v : cell skeleton.carrier 0 // map 0 v ![] ∉ W.boundary}
  isVertexWord : ∀ c, skeleton.IsVertexWord (vertex c) (List.ofFn fun j => edge (flag ⟨c, j⟩))
  rev_edge : ∀ e, edge (.inr (.inl (e, 1))) = (edge (.inr (.inl (e, 0)))).rev
  src_incoming : ∀ i,
    ((edge (.inl i)).src : W.W) = W.incl₀ (s₀.point (point₀ i).1 (point₀ i).2)
  src_outgoing : ∀ i,
    ((edge (.inr (.inr i))).src : W.W) = W.incl₁ (s₁.point (point₁ i).1 (point₁ i).2)

/-- The cobordism homomorphism `τ(W) = ⟨g⟩ : A(M₀) → A(M₁)` of a skeleton presentation: the
§7.3 amplitude, inputs on the legs at `M₀`, the `L_h` factors of the legs at `M₁` left free.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.5, Step 2.
Catalogue: qt-con-cobordism-homomorphism-w-g-a-m0-a-m1-via-a-skeleton-extendin. -/
def XSurface.SkeletonPresentation.amplitude (h : IsBiangularAlgebra 𝒜) {W : XSurface.{u} X x}
    {s₀ : W.xBase₀.Splitting} {s₁ : W.xBase₁.Splitting} {k₀ m k₁ : ℕ}
    (P : W.SkeletonPresentation s₀ s₁ k₀ m k₁) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) :
    s₀.splitModule 𝒜 φ →ₗ[K] s₁.splitModule 𝒜 φ :=
  PiTensorProduct.map (fun _ => h.toIsGroupGradedAlgebra.proj _) ∘ₗ
    (PiTensorProduct.reindex K (fun _ => L) P.point₁).toLinearMap ∘ₗ
    h.amplitude P.toFlagData (fun e => φ (P.system.toFun (P.edge (.inr (.inl (e, 0))))))
      (fun i => φ (s₁.label (P.point₁ i).1 (P.point₁ i).2)) ∘ₗ
    (PiTensorProduct.reindex K (fun _ => L) P.point₀.symm).toLinearMap ∘ₗ
    PiTensorProduct.map fun _ => Submodule.subtype _

end HQFT
