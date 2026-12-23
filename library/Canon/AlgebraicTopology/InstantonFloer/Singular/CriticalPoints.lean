/-
The Chern-Simons functional on singular connections and its critical set.
-/
import Canon.AlgebraicTopology.InstantonFloer.Moduli.Cylinder
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.InstantonFloer.OrbifoldCylinder
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Chern-Simons functional of singular connections

Let `(Y, K)` be a closed oriented three-manifold with a link and `P` singular bundle data on it.
An `InstantonFloer.SingularGaugeSetting` for `(Y, K, P)` consists of

* the open manifold `M` left by removing `K` and a union of curves over whose complement `P` has
  a section, with such a section;
* an orbifold metric `ǧ` of cone angle `π / 2` along `K`, with a positive orthonormal frame `e`
  on `M`;
* a smooth orbifold connection on the bundle `P̌`, given by its components `B₀` along `e` in the
  section, with values in the imaginary quaternions `su(2)`.

The space `C_k (Y, K, P)` of connections then consists of the triples of components which differ
from `B₀` by a form of Sobolev class `L²_k`.

## Main definitions

* `InstantonFloer.SingularGaugeSetting`: the metric, the section and the reference connection.
* `InstantonFloer.chernSimons`: the Chern-Simons functional with a base connection.
* `InstantonFloer.criticalSet`: the gauge equivalence classes of flat connections.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory Manifold MulOpposite

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace InstantonFloer

section Components

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The components along the positive orthonormal frame `e` of the one-form `∗F_B`, for the first
derivatives `D a b` of `B b` along the field `a`: the component `i` is the value of the curvature
`dB + [B ∧ B] / 2` on `(e (i + 1), e (i + 2))`. -/
def starCurvature (he : IsLocalFrameOn I E ∞ e univ) (B : Fin 3 → M → ℍ[ℝ])
    (D : Fin 3 → Fin 3 → M → ℍ[ℝ]) (i : Fin 3) (x : M) : ℍ[ℝ] :=
  D (i + 1) (i + 2) x - D (i + 2) (i + 1) x
    - ∑ c, structureFunction he (i + 1) (i + 2) c x • B c x + ⁅B (i + 1) x, B (i + 2) x⁆

/-- The weak derivatives of the components of the one-form `B` along the frame.  They are unique
almost everywhere where they exist, and are taken to be zero where they do not. -/
def weakDerivatives (he : IsLocalFrameOn I E ∞ e univ) (B : Fin 3 → M → ℍ[ℝ]) (a b : Fin 3) :
    M → ℍ[ℝ] :=
  open Classical in if h : ∃ g, IsWeakFrameDeriv he a (B b) g then h.choose else 0

/-- The inner product `∫ -tr (∗b ∧ b')` of one-forms with values in `su(2)`, with `tr` the Killing
form and `∗` the Hodge star of the metric for which `e` is orthonormal. -/
def formPairing (e : Fin 3 → (x : M) → TangentSpace I x) (b b' : Fin 3 → M → ℍ[ℝ]) : ℝ :=
  ∫ x, -∑ i, killingForm ℝ ℍ[ℝ] (b i x) (b' i x) ∂frameVolume e

/-- The integral `∫₀¹ ⟨∗F_{B_t}, B - B₀⟩ dt` with `B_t = B₀ + t (B - B₀)`, for components along
the frame `e`.  It vanishes for `B = B₀`. -/
def chernSimonsIntegral (he : IsLocalFrameOn I E ∞ e univ) (B₀ B : Fin 3 → M → ℍ[ℝ]) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    formPairing e (starCurvature he (B₀ + t • (B - B₀)) (weakDerivatives he (B₀ + t • (B - B₀))))
      (B - B₀)

/-- The space `C_k` of the connections `B` which differ from the base connection `B₀` by a form of
class `L²_k` with values in the imaginary quaternions. -/
def singularConnections (he : IsLocalFrameOn I E ∞ e univ) (B₀ : Fin 3 → M → ℍ[ℝ]) (k : ℕ) :
    Set (Fin 3 → M → ℍ[ℝ]) :=
  {B | (∀ i, ∀ᵐ x ∂frameVolume e, (B i x).re = 0) ∧
    MemCovariantL2Sobolev he B₀ k fun J : Fin 1 → Fin 3 => B (J 0) - B₀ (J 0)}

/-- The connection `B` is flat: it has weak first derivatives with which its curvature vanishes
almost everywhere. -/
def IsFlatSingularConnection (he : IsLocalFrameOn I E ∞ e univ) (B : Fin 3 → M → ℍ[ℝ]) : Prop :=
  ∃ D : Fin 3 → Fin 3 → M → ℍ[ℝ], (∀ a b, IsWeakFrameDeriv he a (B b) (D a b)) ∧
    ∀ i, ∀ᵐ x ∂frameVolume e, starCurvature he B D i x = 0

/-- The connection `B'` is, almost everywhere, the transform `g⁻¹ B g + g⁻¹ dg` of `B` by a gauge
transformation `g` of the group `G_{k+1}`: a map to the unit quaternions whose covariant
derivative `dg + [B₀, g]` is of class `L²_k`. -/
def IsSingularGaugeTransform (he : IsLocalFrameOn I E ∞ e univ) (B₀ : Fin 3 → M → ℍ[ℝ]) (k : ℕ)
    (B B' : Fin 3 → M → ℍ[ℝ]) : Prop :=
  ∃ (g : M → ℍ[ℝ]) (G : Fin 3 → M → ℍ[ℝ]),
    (∀ᵐ x ∂frameVolume e, ‖g x‖ = 1) ∧
      IsWeakCovariantDeriv he B₀ (fun _ : Fin 0 → Fin 3 => g) (fun J => G (J 0)) ∧
      MemCovariantL2Sobolev he B₀ k (fun J : Fin 1 → Fin 3 => G (J 0)) ∧
      ∀ a, B' a =ᵐ[frameVolume e] fun x =>
        (g x)⁻¹ * B a x * g x + (g x)⁻¹ * (G a x - ⁅B₀ a x, g x⁆)

/-- The flat connections in `C_k`. -/
def flatConnections (he : IsLocalFrameOn I E ∞ e univ) (B₀ : Fin 3 → M → ℍ[ℝ]) (k : ℕ) :
    Set (Fin 3 → M → ℍ[ℝ]) :=
  {B | B ∈ singularConnections he B₀ k ∧ IsFlatSingularConnection he B}

/-- The gauge equivalence classes of the flat connections in `C_k`.  The class of `B` is the set
of the flat connections in `C_k` which are gauge transforms of `B`. -/
def criticalClasses (he : IsLocalFrameOn I E ∞ e univ) (B₀ : Fin 3 → M → ℍ[ℝ]) (k : ℕ) :
    Set (Set (Fin 3 → M → ℍ[ℝ])) :=
  (fun B => {B' ∈ flatConnections he B₀ k | IsSingularGaugeTransform he B₀ k B B'}) ''
    flatConnections he B₀ k

end Components

section Setting

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map `φ` is a diffeomorphism of a manifold modelled on `V` without boundary onto an open
set of `Y`. -/
def IsSmoothOpenEmbedding {N : Type*} [TopologicalSpace N] [ChartedSpace V N]
    (I : ModelWithCorners ℝ V V) (φ : N → Y) : Prop :=
  Topology.IsOpenEmbedding φ ∧ ContMDiff I (𝓡 3) ∞ φ ∧
    ∀ q, Function.Bijective (mfderiv I (𝓡 3) φ q)

/-- The branched cover `(t, w) ↦ (t, w⁴)` of an orbifold chart with cone angle `π / 2`. -/
def quarticSnd (q : ℝ × ℂ) : ℝ × ℂ :=
  (q.1, q.2 ^ 4)

/-- The forms `g` have cone angle `π / 2` along the axis of the chart `φ`: pulled back by
`(t, w) ↦ φ (t, w⁴)` they extend across `w = 0` to a smooth field of positive definite forms. -/
def HasConeMetric (g : ∀ y : Y, TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y →L[ℝ] ℝ)
    (φ : ℝ × ℂ → Y) : Prop :=
  ∃ Q : ℝ × ℂ → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ, ContDiff ℝ ∞ Q ∧
    (∀ q v, v ≠ 0 → 0 < Q q v v) ∧
      ∀ q, q.2 ≠ 0 → Q q = pullbackForm (𝓡 3) g (φ ∘ quarticSnd) q

/-- The frame of the orbifold bundle `P̌` in an orbifold chart, from the frame `τ` of `P` on the
first sheet of a standard local form: at `(t, w)` it is `τ` at `(t, w⁴)` turned by the clutching at
`w²`, the square root of `w⁴`.  The deck transformation `w ↦ i w` turns it by the rotation
`InstantonFloer.rotationPi` about the line of the reduction, as on `P̌`. -/
def orbifoldFrame {T : Type*} (τ : (ℝ × ℂ) × SO3 → T) (q : ℝ × ℂ) : T :=
  τ (quarticSnd q, clutchingMap (q.2 ^ 2))

/-- The matrix of `v ↦ [q, v]` on imaginary quaternions, in the basis `i`, `j`, `k`: the element
of `so(3)` given by an element of `su(2)`. -/
def adMatrix (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -2 * q.imK, 2 * q.imJ; 2 * q.imK, 0, -2 * q.imI; -2 * q.imJ, 2 * q.imI, 0]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {T : Type*} [MulAction SO3ᵐᵒᵖ T]

/-- The connection with components `B` along `e` in the section `ξ` of an `SO(3)`-bundle over `M`
is smooth in the frame `σ` of the bundle along the chart `ψ`, also at the points of the chart
outside `M`: the section is `σ · u` for a smooth map `u` and the connection form in `σ` is a
smooth form `a`, so that `ad B = u⁻¹ a u + u⁻¹ du`. -/
def IsSmoothConnectionIn (incl : M → Y) (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (ξ : M → T)
    (B : Fin 3 → M → ℍ[ℝ]) (ψ : V → Y) (σ : V → T) : Prop :=
  ∃ (u : V → SO3) (a : V → V →L[ℝ] Fin 3 → Fin 3 → ℝ), ContDiff ℝ ∞ a ∧
    ∀ q x, ψ q = incl x →
      ContDiffAt ℝ ∞ (fun p i j => (u p).1 i j) q ∧ ξ x = op (u q) • σ q ∧
        ∀ i v, mfderiv 𝓘(ℝ, V) (𝓡 3) ψ q v = mfderiv (𝓡 3) (𝓡 3) incl x (e i x) →
          adMatrix (B i x) = (u q).1.transpose *
            (Matrix.of (a q v) * (u q).1 + Matrix.of (fderiv ℝ (fun p i j => (u p).1 i j) q v))

end Setting

/-- The auxiliary choices in the gauge theory of singular bundle data `P` on `(Y, K)`.

* `M` is the open complement in `Y` of `K` and of a set covered by finitely many compact `C¹`
  curves, such as a cycle dual to the second Stiefel-Whitney class, and `trivialization` is a
  section of `P` over it;
* `metric` is an orbifold metric with cone angle `π / 2` along `K` and `frame` a positive
  orthonormal frame of it on `M`;
* `base` is a smooth orbifold connection on `P̌`, by its components along `frame` in the section.
  So it is smooth in continuous frames of `P` on charts off `K`, and in the orbifold charts of
  the metric along `K` in the frames of a standard local form of `P`.

See more: kronheimer-mrowka-unknot-detector p.27
Convention: cone angle π/2 as printed: orbifold charts (t, w) ↦ (t, w⁴), where w ↦ i w turns the frame of P̌ by a half-turn; M omits, besides K, finitely many C¹ curves off which P has a section; a connection is its components there; values of the metric on K play no role. -/
structure SingularGaugeSetting (X : ThreeManifoldWithLink)
    (P : SingularBundleData X.Y X.link) where
  /-- The open manifold on which connections are triples. -/
  M : Type
  [topM : TopologicalSpace M]
  [chartedM : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [manifoldM : IsManifold (𝓡 3) ∞ M]
  [measurableM : MeasurableSpace M]
  [borelM : BorelSpace M]
  /-- The inclusion of `M` in `Y`. -/
  incl : M → X.Y
  /-- The union of curves removed besides the link. -/
  cycle : Set X.Y
  incl_spec : IsSmoothOpenEmbedding (𝓡 3) incl ∧ range incl = (X.link ∪ cycle)ᶜ
  subset_curves : ∃ n, ∃ c : Fin n → ℝ → X.Y,
    (∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 (c i)) ∧ cycle ⊆ ⋃ i, c i '' Icc 0 1
  /-- The section of `P` over `M`. -/
  trivialization : M → P.bundle.E
  continuous_trivialization : Continuous trivialization
  proj_trivialization : ∀ x, (P.bundle.proj (trivialization x)).proj = incl x
  /-- The orbifold metric; its values on the link play no role. -/
  metric : ∀ y : X.Y, TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y →L[ℝ] ℝ
  metric_symm : ∀ y ∉ X.link, ∀ v w, metric y v w = metric y w v
  metric_pos : ∀ y ∉ X.link, ∀ v, v ≠ 0 → 0 < metric y v v
  /-- The positive orthonormal frame. -/
  frame : Fin 3 → (x : M) → TangentSpace (𝓡 3) x
  isFrame : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ
  metric_frame : ∀ x i j,
    metric (incl x) (mfderiv (𝓡 3) (𝓡 3) incl x (frame i x))
      (mfderiv (𝓡 3) (𝓡 3) incl x (frame j x)) = if i = j then 1 else 0
  frame_positive : ∀ x, 0 < ((X.orientation.sign (incl x) : ℤ) : ℝ) * Matrix.det
    (Matrix.of fun j i : Fin 3 =>
      (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) incl x (frame i x)) j)
  /-- The components of the reference connection. -/
  base : Fin 3 → M → ℍ[ℝ]
  contMDiff_base : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (base i)
  re_base : ∀ i x, (base i x).re = 0
  smooth_off_link : ∀ y ∉ X.link, ∃ φ : EuclideanSpace ℝ (Fin 3) → X.Y,
    IsSmoothOpenEmbedding (𝓡 3) φ ∧
    φ 0 = y ∧ (∀ q, φ q ∉ X.link) ∧ ContDiff ℝ ∞ (pullbackForm (𝓡 3) metric φ) ∧
    ∃ σ : EuclideanSpace ℝ (Fin 3) → P.bundle.E, Continuous σ ∧
      (∀ q, (P.bundle.proj (σ q)).proj = φ q) ∧
      IsSmoothConnectionIn incl frame trivialization base φ σ
  smooth_along_link : ∀ y ∈ X.link, ∃ φ : ℝ × ℂ → X.Y,
    IsSmoothOpenEmbedding 𝓘(ℝ, ℝ × ℂ) φ ∧ φ 0 = y ∧
    HasConeMetric metric φ ∧ ∃ hφ : ∀ q, φ q ∈ X.link ↔ q.2 = 0,
      ∃ s : Bool → ℝ → P.E, (∀ b, Continuous (s b)) ∧ (∀ t, s true t ≠ s false t) ∧
        (∀ b t, (P.cover (s b t) : X.Y) = φ (t, 0)) ∧
        ∃ τ : Bool → (ℝ × ℂ) × SO3 → P.bundle.E, (∀ b, Topology.IsOpenEmbedding (τ b)) ∧
          (∀ b q g, P.bundle.proj (τ b (q, g)) = sheetChart P.cover φ hφ (s b) q) ∧
          (∀ b q g k, τ b (q, g * k) = op k • τ b (q, g)) ∧
          (∀ b q g, τ b (q, g) ∈ P.reduction ↔ g ∈ lineStabilizer) ∧
          (∀ q g, q.2 ≠ 0 → τ false (q, g) = τ true (q, clutchingMap q.2 * g)) ∧
          IsSmoothConnectionIn incl frame trivialization base (φ ∘ quarticSnd)
            (orbifoldFrame (τ true))

variable {X : ThreeManifoldWithLink} {P : SingularBundleData X.Y X.link}

instance (G : SingularGaugeSetting X P) : TopologicalSpace G.M := G.topM

instance (G : SingularGaugeSetting X P) : ChartedSpace (EuclideanSpace ℝ (Fin 3)) G.M := G.chartedM

instance (G : SingularGaugeSetting X P) : IsManifold (𝓡 3) ∞ G.M := G.manifoldM

instance (G : SingularGaugeSetting X P) : MeasurableSpace G.M := G.measurableM

instance (G : SingularGaugeSetting X P) : BorelSpace G.M := G.borelM

/-- The space `C_k (Y, K, P)`: the connections which differ from the reference orbifold
connection of the setting by a form of class `L²_k`. -/
abbrev SingularGaugeSetting.connections (G : SingularGaugeSetting X P) (k : ℕ) :
    Set (Fin 3 → G.M → ℍ[ℝ]) :=
  singularConnections G.isFrame G.base k

/-- The Chern-Simons functional on the space `C_k (Y, K, P)` of singular connections, for a
base connection `B₀` of this space: `CS (B) = ∫₀¹ ⟨∗F_{B_t}, B - B₀⟩ dt` with
`B_t = B₀ + t (B - B₀)` and `⟨b, b'⟩ = ∫ -tr (∗b ∧ b')` for the metric of the setting.

See more: kronheimer-mrowka-unknot-detector p.27
See more: kronheimer-mrowka-unknot-detector p.28; kronheimer-mrowka-unknot-detector p.27
Convention: connections are triples off K and curves where P has a section, along a ǧ-orthonormal frame; C_k is smooth orbifold connection + L²_k; tr is the Killing form of all quaternions, that of su(2) on imaginary ones; a missing weak derivative (only for k = 0) and a divergent integral are 0. -/
def chernSimons (G : SingularGaugeSetting X P) {k : ℕ} (B₀ B : G.connections k) : ℝ :=
  chernSimonsIntegral G.isFrame B₀.1 B.1

/-- The set `C (Y, K, P)` of critical points of the Chern-Simons functional: the gauge equivalence
classes of the flat connections in `C_k (Y, K, P)`, for the group `G_{k+1} (Y, K, P)`.

See more: kronheimer-mrowka-unknot-detector p.28
See more: kronheimer-mrowka-unknot-detector p.27; kronheimer-mrowka-unknot-detector p.28
Convention: connections are triples on the complement of K and of curves where P has a section; G_{k+1} is the unit quaternion maps g there with dg + [B₀, g] in L²_k, B₀ the reference connection; a class is given as a set of connections; flat means F = 0 almost everywhere. -/
def criticalSet (G : SingularGaugeSetting X P) (k : ℕ) : Set (Set (Fin 3 → G.M → ℍ[ℝ])) :=
  criticalClasses G.isFrame G.base k

end InstantonFloer

end
