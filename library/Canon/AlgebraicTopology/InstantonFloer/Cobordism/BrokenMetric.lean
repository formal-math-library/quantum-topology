import Canon.AlgebraicTopology.InstantonFloer.Cobordism.Map
import Canon.Manifold.ConeAnglePiMetric
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open Bundle Filter Topology
open scoped Manifold ContDiff ENNReal NNReal

namespace InstantonFloer.Cobordism

variable {E H W E₁ H₁ Y₁ E₀ H₀ Y₀ Ec Hc : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace W] [ChartedSpace H W] (I : ModelWithCorners ℝ E H)
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] [TopologicalSpace Y₁]
  [ChartedSpace H₁ Y₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [TopologicalSpace H₀] [TopologicalSpace Y₀] [ChartedSpace H₀ Y₀] (I₀ : ModelWithCorners ℝ E₀ H₀)
  [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [TopologicalSpace Hc] (Ic : ModelWithCorners ℝ Ec Hc)
  {N : ℕ} {Yc : Fin N → Type} [∀ i, TopologicalSpace (Yc i)] [∀ i, ChartedSpace Hc (Yc i)]

/-- A cut `Y_c = ⊔ᵢ Y_{c,i}` of `(W, S)`: each `Y_{c,i}` (`Ycc i`) is compact and connected, with
smooth part `Y_{c,i} ∖ K_{c,i}` the open set `κ i (Yc i)`; it has a normal collar
`collar i : ℝ × Y_{c,i} → W̌` (an open embedding, `Y_{c,i} = collar i (0, ·)`), the collars being
disjoint (parallel components are allowed); it meets `S = W̌ ∖ ι(W)` transversely, exactly in
`ℝ × K_{c,i}`; on smooth parts the collar is a smooth embedding `σ i : ℝ × Yc i → W`; and
`(Y_{c,i}, K_{c,i}, P_{c,i})` satisfies the non-integral condition (standing requirement).
`Pc i` stands for `P|_{Y_{c,i}}`, the restriction of the bundle data `P` of `(W, S, P)`; it is
supplied by the caller and is not tied to `P` here, because upstream there is no singular bundle
data on the 4-dimensional `W` (`Cobordism.Moduli` takes bundle data as an abstract `Bun`).
`Pc i` is a free input standing for `P|_{Y_{c,i}}`; the library defines neither singular bundle
data on the 4-dimensional `(W̌, S)` (Definition 2.1) nor its restriction.
Orientability of `Y_c` is encoded as two-sidedness (the collar `ℝ × Y_{c,i}`), equivalent to it
in the oriented `W` of the source; manifold orientations are not available upstream, and `W`
carries none here.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.9, unnumbered (prose).
Catalogue: qt-def-cut-of-a-cobordism-w-s. -/
structure IsCut {Wc : Type} [TopologicalSpace Wc] (ι : W → Wc) {Ycc : Fin N → Type}
    [∀ i, TopologicalSpace (Ycc i)] (κ : ∀ i, Yc i → Ycc i)
    (Pc : ∀ i, SingularBundleData (Ycc i) (Set.range (κ i))ᶜ) (collar : ∀ i, ℝ × Ycc i → Wc)
    (σ : ∀ i, ℝ × Yc i → W) : Prop where
  /-- `κ i` identifies `Yc i` with an open subset of `Y_{c,i}`, the complement of `K_{c,i}`. -/
  isOpenEmbedding_κ : ∀ i, IsOpenEmbedding (κ i)
  /-- Each component `Y_{c,i}` is compact and connected. -/
  compact_connected : ∀ i, CompactSpace (Ycc i) ∧ ConnectedSpace (Ycc i)
  /-- Each collar is an open embedding into `W̌`. -/
  isOpenEmbedding_collar : ∀ i, IsOpenEmbedding (collar i)
  /-- The collars of distinct components are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (Set.range (collar i)) (Set.range (collar j))
  /-- Transversality: the collar meets `S` exactly in `ℝ × K_{c,i}`. -/
  transverse : ∀ i, collar i ⁻¹' (Set.range ι)ᶜ = Set.univ ×ˢ (Set.range (κ i))ᶜ
  /-- On smooth parts the collar is `σ i`. -/
  ι_σ : ∀ i p, ι (σ i p) = collar i (p.1, κ i p.2)
  /-- `σ i` is a smooth embedding. -/
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓘(ℝ).prod Ic) I ∞ (σ i)
  /-- Each `(Y_{c,i}, K_{c,i}, P_{c,i})` satisfies the non-integral condition (Definition 3.1). -/
  nonIntegral : ∀ i, NonIntegralCondition (Pc i)

/-- The smooth part `⋃_{i ∈ B} σ i (0, Yc i)` of the components `B` of a cut.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.9, unnumbered (prose).
Catalogue: qt-def-cut-of-a-cobordism-w-s. -/
def cutSet (σ : ∀ i, ℝ × Yc i → W) (B : Set (Fin N)) : Set W :=
  ⋃ i ∈ B, Set.range fun y => σ i (0, y)

variable [IsManifold I ∞ W] [IsManifold I₁ ∞ Y₁] [IsManifold I₀ ∞ Y₀] [∀ i, IsManifold Ic ∞ (Yc i)]
  (σ : ∀ i, ℝ × Yc i → W)
  (gc : ∀ i, ContMDiffRiemannianMetric Ic ∞ Ec (fun y : Yc i => TangentSpace Ic y))
  (g₁ : ContMDiffRiemannianMetric I₁ ∞ E₁ (fun y : Y₁ => TangentSpace I₁ y))
  (g₀ : ContMDiffRiemannianMetric I₀ ∞ E₀ (fun y : Y₀ => TangentSpace I₀ y))
  (j₁ : ℝ × Y₁ → W) (j₀ : ℝ × Y₀ → W) {Wc : Type} [TopologicalSpace Wc] {ι : W → Wc}

variable (ι) in
/-- The field `b` of bilinear forms on `W` is a metric with cylindrical ends on the pair `(W̌, S)`,
broken along the components `Y_{c,i}`, `i ∈ B`, of a cut; for `B = ∅` nothing is broken.

Here `W̌` is a manifold without boundary, `W` is the complement of the surface `S = W̌ ∖ ι(W)`, and
`j₁`, `j₀` are the two ends and `σ i` the collars of the components of the cut, all with the
surface taken out.  Away from the cut `b` is an orbifold metric with cone angle `π` along `S`.  It
is `dt² + g₁` and `dt² + g₀` on the two ends, and `(dr / r)² + gc i` for `0 < |r| < ε` in the collar
of `Y_{c,i}`.  With `t = log |r|` the two sides of `Y_{c,i}` are two more cylindrical ends.  What is
left of `W̌` when all ends are cut off far out is compact, so the metric is complete.

See more: standard textbooks
See more: kronheimer-mrowka-unknot-detector p.43
Convention: near each of its points off the cut, `b` is the restriction of an orbifold metric of all of `W̌`; the ends are `t ≤ 0` and `0 ≤ t`; completeness is asked as compactness of the part between the ends; `W̌` has dimension four as soon as `S` is not empty. -/
structure IsBrokenMetric [ChartedSpace H Wc] [IsManifold I ∞ Wc] [BoundarylessManifold I Wc]
    [T2Space Wc] (B : Set (Fin N))
    (b : ∀ x : W, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- `W` is an open subset of `W̌`. -/
  isOpenEmbedding : IsOpenEmbedding ι
  /-- `W` has the smooth structure of `W̌`. -/
  isLocalDiffeomorph : IsLocalDiffeomorph I I ∞ ι
  /-- Off the cut `b` is locally an orbifold metric of `W̌` with cone angle `π` along `S`. -/
  isConeAnglePiMetric : ∀ p ∉ closure (ι '' cutSet σ B),
    ∃ g : ∀ x : Wc, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      Manifold.IsConeAnglePiMetric 2 I (Set.range ι)ᶜ g ∧ ∀ᶠ x in comap ι (𝓝 p), ∀ v w,
        b x v w = g (ι x) (mfderiv I I ι x v) (mfderiv I I ι x w)
  /-- The collars `σ i`, `i ∈ B`, are open submanifolds of `W`. -/
  isLocalDiffeomorph_collar : ∀ i ∈ B, IsLocalDiffeomorph (𝓘(ℝ).prod Ic) I ∞ (σ i)
  /-- The collars are embedded. -/
  injective_collar : ∀ i ∈ B, Function.Injective (σ i)
  /-- The collars of different components are disjoint. -/
  disjoint_collar : B.PairwiseDisjoint fun i => Set.range (σ i)
  /-- `b = (dr / r)² + gc i` on `0 < |r| < ε` in the collar of each `Y_{c,i}`, `i ∈ B`. -/
  collar : ∃ ε > 0, ∀ i ∈ B, ∀ t y, t ≠ 0 → |t| < ε → ∀ v w : ℝ × Ec,
    b (σ i (t, y)) (mfderiv (𝓘(ℝ).prod Ic) I (σ i) (t, y) v)
      (mfderiv (𝓘(ℝ).prod Ic) I (σ i) (t, y) w) = v.1 * w.1 / t ^ 2 + (gc i).inner y v.2 w.2
  /-- The incoming end `j₁` is injective on `(-∞, 0] × Y₁`. -/
  injOn₁ : Set.InjOn j₁ (Set.Iic 0 ×ˢ Set.univ)
  /-- The outgoing end `j₀` is injective on `[0, ∞) × Y₀`. -/
  injOn₀ : Set.InjOn j₀ (Set.Ici 0 ×ˢ Set.univ)
  /-- The open incoming end `j₁((-∞, 0) × Y₁)` is open in `W`. -/
  isOpen₁ : IsOpen (j₁ '' (Set.Iio 0 ×ˢ Set.univ))
  /-- The open outgoing end `j₀((0, ∞) × Y₀)` is open in `W`. -/
  isOpen₀ : IsOpen (j₀ '' (Set.Ioi 0 ×ˢ Set.univ))
  /-- The closed ends `j₁((-∞, 0] × Y₁)` and `j₀([0, ∞) × Y₀)` are disjoint. -/
  disjoint : Disjoint (j₁ '' (Set.Iic 0 ×ˢ Set.univ)) (j₀ '' (Set.Ici 0 ×ˢ Set.univ))
  /-- `b = dt² + g₁` on the incoming end. -/
  end₁ : ∀ t ≤ 0, ∀ y (v w : ℝ × E₁), b (j₁ (t, y)) (mfderiv (𝓘(ℝ).prod I₁) I j₁ (t, y) v)
    (mfderiv (𝓘(ℝ).prod I₁) I j₁ (t, y) w) = v.1 * w.1 + g₁.inner y v.2 w.2
  /-- `b = dt² + g₀` on the outgoing end. -/
  end₀ : ∀ t ≥ 0, ∀ y (v w : ℝ × E₀), b (j₀ (t, y)) (mfderiv (𝓘(ℝ).prod I₀) I j₀ (t, y) v)
    (mfderiv (𝓘(ℝ).prod I₀) I j₀ (t, y) w) = v.1 * w.1 + g₀.inner y v.2 w.2
  /-- The part of `W` before the time `T` on all ends lies in a compact subset of `W̌ ∖ Y_c`. -/
  compact : ∀ T ≥ 0, ∃ K : Set Wc, IsCompact K ∧ Disjoint K (closure (ι '' cutSet σ B)) ∧
    ι '' (j₁ '' (Set.Iio (-T) ×ˢ Set.univ) ∪ j₀ '' (Set.Ioi T ×ˢ Set.univ) ∪
      ⋃ i ∈ B, σ i '' ({r | |r| < Real.exp (-T)} ×ˢ Set.univ))ᶜ ⊆ K

/-- The conformal factor of the neck: `(1 + s²)/(1 + s² r²)` (the source's
`(1 + 1/s²)/(r² + 1/s²)` cleared of `1/s²`, so that it is `1` at `s = 0` and at `r = ±1`) for
`s < ∞`, and its limit `1/r²` at `s = ∞`. This is the formula for `|r| ≤ 1`; for larger `|r|` the
factor of the source is `1`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Equation (22), §3.9.
Catalogue: qt-con-family-of-metrics-degenerating-to-a-broken-metric-along-a-cu. -/
noncomputable def neckModel (s : ℝ≥0∞) (r : ℝ) : ℝ :=
  if s = ⊤ then 1 / r ^ 2 else (1 + s.toReal ^ 2) / (1 + s.toReal ^ 2 * r ^ 2)

/-- The perturbation at a point of a neck, or of a cylindrical end, whose distances from its two sides
are `l` and `l'`: `φ(l) φ(l') V + ψ(l) Vm + ψ(l') Vp`, with `φ(∞) = 1` and `ψ(∞) = 0`. For `l' = ∞`
this is equation (17) on an end; away from the sides of a neck it is `V`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.9, unnumbered (prose, just
after equation (22)).
Catalogue: qt-def-model-family-for-a-cut. -/
noncomputable def neckTerm {U : Type} [AddCommGroup U] [Module ℝ U] (c : EndCutoffs)
    (l l' : ℝ≥0∞) (V Vm Vp : U) : U :=
  let φ : ℝ≥0∞ → ℝ := fun x => if x = ⊤ then 1 else c.φ x.toReal
  let ψ : ℝ≥0∞ → ℝ := fun x => if x = ⊤ then 0 else c.ψ x.toReal
  (φ l * φ l') • V + ψ l • Vm + ψ l' • Vp

variable {EG HG G : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  [TopologicalSpace G] [ChartedSpace HG G] (IG : ModelWithCorners ℝ EG HG)

/-- A cut path from `β₁` to `β₀` along `(W, S, P)`: singular bundle data `P'` equivalent to `P`
(`equiv`), a continuous connection `A` on `P'` (`Conn P'`), smooth on `int(W) ∖ Y_c`
(`IsSmoothOn P' A` on the complement of `cutSet σ univ`), with restrictions `rᵢ A` to `(Yᵢ, Kᵢ)`
in the gauge classes `βᵢ` (`qᵢ (rᵢ A) = βᵢ`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.9, unnumbered (prose).
Catalogue: qt-def-cut-path-along-w-s-p. -/
structure CutPath {Bun 𝒞₁ 𝒞₀ B₁ B₀ : Type} (Conn : Bun → Type) (equiv : Bun → Prop)
    (IsSmoothOn : ∀ P, Conn P → Set W → Prop) (r₁ : ∀ P, Conn P → 𝒞₁) (r₀ : ∀ P, Conn P → 𝒞₀)
    (q₁ : 𝒞₁ → B₁) (q₀ : 𝒞₀ → B₀) (β₁ : B₁) (β₀ : B₀) where
  /-- The singular bundle data `P'`. -/
  bundle : Bun
  /-- `P'` is equivalent to `P`. -/
  equiv_bundle : equiv bundle
  /-- The continuous connection `A` on `P'`. -/
  conn : Conn bundle
  /-- `A` is smooth on `int(W) ∖ Y_c`. -/
  isSmoothOn : IsSmoothOn bundle conn (cutSet σ Set.univ)ᶜ
  /-- `A|_{Y₁}` lies in `β₁`. -/
  q₁_r₁ : q₁ (r₁ bundle conn) = β₁
  /-- `A|_{Y₀}` lies in `β₀`. -/
  q₀_r₀ : q₀ (r₀ bundle conn) = β₀

variable {σ} in
/-- A cut trajectory: a cut path whose restriction `res P' A` to `int(W) ∖ Y_c` solves the
perturbed ASD equation (16) there, `F_A^+ + V̂(A) = 0` with `V̂ = cutPerturbation` (the end terms
of `Y₁`, `Y₀` and of the new ends `(-ε, 0) × Y_c`, `(0, ε) × Y_c`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.9, unnumbered (prose).
Catalogue: qt-def-cut-trajectory-along-w-s-p. -/
def CutPath.IsCutTrajectory {Bun 𝒞₁ 𝒞₀ B₁ B₀ 𝒜 Ω' U₁ U₀ Uc : Type} {Conn : Bun → Type}
    {equiv : Bun → Prop} {IsSmoothOn : ∀ P, Conn P → Set W → Prop} {r₁ : ∀ P, Conn P → 𝒞₁}
    {r₀ : ∀ P, Conn P → 𝒞₀} {q₁ : 𝒞₁ → B₁} {q₀ : 𝒞₀ → B₀} {β₁ : B₁} {β₀ : B₀} [AddCommGroup Ω']
    [Module ℝ Ω'] [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₀] [Module ℝ U₀] [AddCommGroup Uc]
    [Module ℝ Uc] (γ : CutPath σ Conn equiv IsSmoothOn r₁ r₀ q₁ q₀ β₁ β₀)
    (res : ∀ P, Conn P → 𝒜) (curv : 𝒜 → Ω') (c : EndCutoffs) (ext₁ : (ℝ → U₁) →ₗ[ℝ] Ω')
    (ext₀ : (ℝ → U₀) →ₗ[ℝ] Ω') (extm extp : (ℝ → Uc) →ₗ[ℝ] Ω') (V₁ V₁' : 𝒜 → ℝ → U₁)
    (V₀ V₀' : 𝒜 → ℝ → U₀) (Vc Vcm Vcp : 𝒜 → ℝ → Uc) : Prop :=
  IsPerturbedASD curv (cutPerturbation c ext₁ ext₀ extm extp V₁ V₁' V₀ V₀' Vc Vcm Vcp)
    (res γ.bundle γ.conn)

variable {𝒜 Ω Ω' Ω₂ 𝒢 : Type} [AddCommGroup Ω] [Module ℝ Ω] [AddTorsor Ω 𝒜] [AddCommGroup Ω']
  [Module ℝ Ω'] [AddCommGroup Ω₂] [Module ℝ Ω₂] [Group 𝒢] [MulAction 𝒢 𝒜]

/-- `M_{z, int(G)}(β₁, β₀)`: the points `([A], γ)` of the parametrized moduli space (19) with `γ`
in the interior of the manifold with corners `G`, where the family is a smooth family of metrics.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.9, unnumbered (prose).
Catalogue: qt-con-parametrized-moduli-space-over-the-interior-of-a-family-of-b. -/
def interiorModuliSpace (𝒢₁ : Subgroup 𝒢) (A₀ : 𝒜) (L : Submodule ℝ Ω) (F : 𝒜 → Ω₂)
    (proj : G → Ω₂ →ₗ[ℝ] Ω') (pert : G → 𝒜 → Ω') : Set (ConfigurationSpace 𝒢₁ A₀ L × G) :=
  {p | p ∈ parametrizedModuliSpace 𝒢₁ A₀ L F proj pert ∧ IG.IsInteriorPoint p.2}

/-- A splitting of `W` along the image `Y = τ (0, Y)` of a map `τ : ℝ × Y → W`: the complement of
`Y` is the union of two disjoint open sets, `W'` with the far incoming end and `W''` with the far
outgoing end. Nothing here makes `τ` a cut (no embedding, compactness, connectedness or
transversality), and nothing says which side of the collar lies in `W'`, since the source gives the
normal coordinate no sign. For the collar of a one-component cut (`IsCut` with `N = 1`, as in
`SeparatingFaces`), with `W` connected and `Y₁`, `Y₀` non-empty, this is `W = W' ∪_Y W''`, with `W'`
a cobordism from `Y₁` to `Y` and `W''` one from `Y` to `Y₀`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.9, unnumbered (prose before
equation (23)).
Catalogue: qt-con-splitting-w-along-separating-cuts-indexed-by-the-faces-of-g. -/
structure IsSplitAlong {Y : Type} (τ : ℝ × Y → W) (W' W'' : Set W) : Prop where
  /-- `W'` is open. -/
  isOpen_left : IsOpen W'
  /-- `W''` is open. -/
  isOpen_right : IsOpen W''
  /-- `W'` and `W''` are disjoint. -/
  disjoint : Disjoint W' W''
  /-- `W' ∪ W'' = W ∖ Y`. -/
  union_eq : W' ∪ W'' = (Set.range fun y => τ (0, y))ᶜ
  /-- The far incoming end lies in `W'`, the far outgoing end in `W''`. -/
  ends : ∃ T : ℝ, j₁ '' (Set.Iic (-T) ×ˢ Set.univ) ⊆ W' ∧ j₀ '' (Set.Ici T ×ˢ Set.univ) ⊆ W''

/-- The image `Y = τ (0, Y)` of a map `τ : ℝ × Y → W` separates `Y₁` from `Y₀`: it splits `W` into
some `W'` and `W''` (`IsSplitAlong`). This is the separation alone; that `τ` is the collar of a
one-component cut is asked beside it (`SeparatingFaces.isCut`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.9, unnumbered (prose before
equation (23)).
Catalogue: qt-con-splitting-w-along-separating-cuts-indexed-by-the-faces-of-g. -/
def SeparatesEnds {Y : Type} (τ : ℝ × Y → W) : Prop :=
  ∃ W' W'' : Set W, IsSplitAlong j₁ j₀ τ W' W''

variable (ι) in
/-- The codimension-1 faces `G_1, …, G_l` of the manifold with corners `G`, each from a separating
one-component cut `Y_j` (`isCut`: `IsCut` with `N = 1` for the component `Yss j` with smooth part
`κ j (Ys j)`, bundle data `Pc j`, collar `collar j` and smooth collar `τ j`, so `Y_j` is compact,
connected, embedded and transverse to `S`): near `G_j`, `G` is `(0, ∞] × G_j` (`chart j`), `G_j`
lying in the boundary of `G`, the faces exhausting the boundary (it lies in the closure of their
union), and the metric at `(∞, x)` broken along `Y_j`; `Y_j` splits `W` into `W'_j`, `W''_j` (data);
`G_j = G'_j × G''_j`, the broken metric at `(∞, x)` being on `W'_j` a function of the `G'_j`
component of `x` and on `W''_j` of the `G''_j` component; and I-orientations `o'_j`, `o''_j` of
`W'_j`, `W''_j` compose (`compose j`, an untied input) to the I-orientation `o` of `W`.
The faces are disjoint, so that each of them is counted once in formula (23). They are open faces:
at a corner the metric is broken along two cuts, so the corners lie only in the closure of the union
of the faces.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.9, unnumbered (prose before
equation (23)).
Catalogue: qt-con-splitting-w-along-separating-cuts-indexed-by-the-faces-of-g. -/
structure SeparatingFaces [ChartedSpace H Wc] [IsManifold I ∞ Wc] [BoundarylessManifold I Wc]
    [T2Space Wc] [IsManifold IG ∞ G] {l : ℕ} {Ys : Fin l → Type}
    [∀ j, TopologicalSpace (Ys j)] [∀ j, ChartedSpace Hc (Ys j)] [∀ j, IsManifold Ic ∞ (Ys j)]
    {Yss : Fin l → Type} [∀ j, TopologicalSpace (Yss j)] (κ : ∀ j, Ys j → Yss j)
    (Pc : ∀ j, SingularBundleData (Yss j) (Set.range (κ j))ᶜ) (collar : ∀ j, ℝ × Yss j → Wc)
    (τ : ∀ j, ℝ × Ys j → W)
    (gs : ∀ j, ContMDiffRiemannianMetric Ic ∞ Ec (fun y : Ys j => TangentSpace Ic y))
    (metric : G → ∀ x : W, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (Face G' G'' : Fin l → Type) [∀ j, TopologicalSpace (Face j)] [∀ j, TopologicalSpace (G' j)]
    [∀ j, TopologicalSpace (G'' j)] {Λ : Type} {Λ' Λ'' : Fin l → Type}
    (compose : ∀ j, Λ' j → Λ'' j → Λ) (o : Λ) where
  /-- Each `Y_j` is a one-component cut with collar `τ j`. -/
  isCut : ∀ j, IsCut (N := 1) (Yc := fun _ => Ys j) I Ic ι (Ycc := fun _ => Yss j) (fun _ => κ j)
    (fun _ => Pc j) (fun _ => collar j) (fun _ => τ j)
  /-- The collar `(0, ∞] × G_j → G` of the face `G_j = chart j ({∞} × G_j)`. -/
  chart : ∀ j, Set.Ioi (0 : ℝ≥0∞) × Face j → G
  /-- Each collar `chart j` is an open embedding. -/
  isOpenEmbedding_chart : ∀ j, IsOpenEmbedding (chart j)
  /-- The face `G_j` lies in the boundary of `G`. -/
  isBoundaryPoint : ∀ j x, IG.IsBoundaryPoint (chart j (⟨⊤, ENNReal.zero_lt_top⟩, x))
  /-- The faces exhaust the boundary of `G`: it lies in the closure of their union. -/
  boundary_subset :
    IG.boundary G ⊆ closure (⋃ j, Set.range fun x => chart j (⟨⊤, ENNReal.zero_lt_top⟩, x))
  /-- The faces `G_1, …, G_l` are distinct: two of them share no point. -/
  disjoint_faces : Pairwise fun i j =>
    Disjoint (Set.range fun x => chart i (⟨⊤, ENNReal.zero_lt_top⟩, x))
      (Set.range fun x => chart j (⟨⊤, ENNReal.zero_lt_top⟩, x))
  /-- Each `ǧ_γ` has cone angle `π` along `S` and the two cylindrical ends. -/
  isBrokenMetric : ∀ j x, IsBrokenMetric (Yc := fun _ : Fin 1 => Ys j) I I₁ I₀ Ic
    (fun _ => τ j) (fun _ => gs j) g₁ g₀ j₁ j₀ ι Set.univ
    (metric (chart j (⟨⊤, ENNReal.zero_lt_top⟩, x)))
  /-- The incoming side `W'_j` of `Y_j`. -/
  W' : Fin l → Set W
  /-- The outgoing side `W''_j` of `Y_j`. -/
  W'' : Fin l → Set W
  /-- `Y_j` splits `W` into `W'_j` and `W''_j`. -/
  isSplitAlong : ∀ j, IsSplitAlong j₁ j₀ (τ j) (W' j) (W'' j)
  /-- `G_j = G'_j × G''_j`. -/
  product : ∀ j, Face j ≃ₜ G' j × G'' j
  /-- On `W'_j` the broken metric at `(∞, x)` depends only on the `G'_j` component of `x`. -/
  metric_left : ∀ j x y, (product j x).1 = (product j y).1 → ∀ w ∈ W' j,
    metric (chart j (⟨⊤, ENNReal.zero_lt_top⟩, x)) w =
      metric (chart j (⟨⊤, ENNReal.zero_lt_top⟩, y)) w
  /-- On `W''_j` the broken metric at `(∞, x)` depends only on the `G''_j` component of `x`. -/
  metric_right : ∀ j x y, (product j x).2 = (product j y).2 → ∀ w ∈ W'' j,
    metric (chart j (⟨⊤, ENNReal.zero_lt_top⟩, x)) w =
      metric (chart j (⟨⊤, ENNReal.zero_lt_top⟩, y)) w
  /-- The I-orientation of `W'_j`. -/
  o' : ∀ j, Λ' j
  /-- The I-orientation of `W''_j`. -/
  o'' : ∀ j, Λ'' j
  /-- The I-orientations of `W'_j` and `W''_j` compose to that of `W`. -/
  compose_eq : ∀ j, compose j (o' j) (o'' j) = o

end InstantonFloer.Cobordism
