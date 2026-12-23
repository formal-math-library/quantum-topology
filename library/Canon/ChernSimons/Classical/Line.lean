/-
The Chern–Simons line of a connection on a closed oriented surface.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.FurtherTheory.PreInnerProductSubspace
import Canon.Lemmas.Geometry.Manifold.ChainCross
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Chern–Simons line

Let universal data of a level be given, and let `A` be a connection on a bundle `Q` over a closed
oriented surface `Y`. A path of classifying maps of `A` gives a cylinder in the base of the
universal bundle, and the cochain of the data gives it a phase. The sections that transform by
these phases form the Chern–Simons line. The phases have modulus one, so the values of two
sections at a classifying map give a Hermitian form that does not depend on the map.

## Main definitions

* `ChernSimons.UniversalData.cochainPhase`: `exp (2πi h(C))` of a three-chain.
* `ChernSimons.UniversalData.productPhase`, `ChernSimons.UniversalData.cylinderPhase`: the
  phases of a family and of a path.
* `ChernSimons.UniversalData.lineAt`: the line at a fixed fundamental cycle.
* `ChernSimons.UniversalData.line`: the line, as functions of classifying maps and cycles.
* `ChernSimons.UniversalData.IsPushforward`: the map of lines of a bundle map.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The smooth singular chains that represent the fundamental class of an oriented manifold.

See more: freed-quinn-finite-gauge-group p.40
See more: freed-classical-chern-simons p.29
See more: standard textbooks
Convention: chains are of smooth simplices, as forms are to be integrated over them. -/
structure SmoothFundamentalCycle (o : Orientation I M) (n : ℕ) : Type where
  /-- The smooth chain. -/
  chain : SmoothSimplex I M n →₀ ℤ
  /-- It represents the fundamental class. -/
  isFundamentalCycle : IsFundamentalCycle o (toSingularChain n chain)

end Manifold

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- The number `exp (2πi h(C))` of a three-chain `C` of the base of the universal bundle. It
depends on the cochain `h` only modulo the integers.

See more: freed-quinn-finite-gauge-group p.6
See more: freed-classical-chern-simons p.29 -/
def cochainPhase (C : Manifold.SmoothSimplex D.IB D.B 3 →₀ ℤ) : ℂ :=
  (AddCircle.toCircle (D.cochain C : AddCircle (1 : ℝ)) : ℂ)

variable {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]

variable {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]

/-- The number `exp (2πi h(k_*(s × y)))` of a map `k : X × Y → B`, a one-chain `s` of `X` and a
two-chain `y` of `Y`.

See more: freed-quinn-finite-gauge-group p.6
See more: freed-classical-chern-simons p.29
Convention: the cross product is the shuffle sum with the one-chain first. -/
def productPhase {k : X × Y → D.B} (hk : ContMDiff (IX.prod IY) D.IB ∞ k)
    (s : Manifold.SmoothSimplex IX X 1 →₀ ℤ) (y : Manifold.SmoothSimplex IY Y 2 →₀ ℤ) : ℂ :=
  D.cochainPhase (Manifold.pushChain hk 3 (Manifold.crossOne 2 s y))

/-- The number `τ = exp (2πi h(k_*(i × y)))` of a map `k : ℝ × Y → B`, with `i` the standard
simplex from `0` to `1`.

See more: freed-quinn-finite-gauge-group p.6
See more: freed-classical-chern-simons p.29 -/
def cylinderPhase {k : ℝ × Y → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ k)
    (y : Manifold.SmoothSimplex IY Y 2 →₀ ℤ) : ℂ :=
  D.productPhase hk (Finsupp.single Manifold.SmoothSimplex.unitPath 1) y

variable {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]

open Classical in
/-- The value of a function at some point, zero if there is none. -/
def someValue (X V : Type) [AddCommGroup V] [Module ℂ V] : (X → V) →ₗ[ℂ] V :=
  if h : Nonempty X then LinearMap.proj h.some else 0

/-- The form `⟨ρ, σ⟩ = conj (ρ(x)) σ(x)` of functions, for some point `x`. -/
local instance valueForm (X : Type) : Inner ℂ (X → ℂ) :=
  FurtherTheory.PreInnerProductSubspace.formOf (someValue X ℂ)

/-- The Chern–Simons line of `A` at the fundamental cycle `y`: the functions `σ` on the
classifying maps of `A` with `σ(F₁) = τ_K σ(F₀)` for every path `K` from `F₀` to `F₁`, where
`τ_K` is the phase of the map of bases of `K` on `y`, with the Hermitian form
`⟨ρ, σ⟩ = conj (ρ(F)) σ(F)` of a classifying map `F`. The integration line of a classifying map
consists of functions of the fundamental cycles, and `σ(F)` is the value at `y` of its element.

See more: freed-quinn-finite-gauge-group p.6
See more: freed-classical-chern-simons p.29
See more: freed-quinn-finite-gauge-group p.40
Convention: this is `L_Q` of (1.3) and (1.4); its integration lines are read at a fixed fundamental cycle `y`, where they are `ℂ`, as the law on chains between cycles fixes the values at all others (`line` keeps them; proved isometric); any chain `y` is allowed; a path is defined for all real parameters and read on `[0, 1]`; the form, read at a chosen `F` (zero if there is none), is the same for all `F` on a closed surface. -/
def lineAt (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G)
    (y : Manifold.SmoothSimplex IY Y 2 →₀ ℤ) :
    FurtherTheory.PreInnerProductSubspace
      (↥(PrincipalBundle.connectionMaps D.connection A) → ℂ) :=
  .ofFunctional
    { carrier := {σ | ∀ (F₀ F₁ : PrincipalBundle.connectionMaps D.connection A)
        (K : ℝ × Q.E → D.bundle.E),
        PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A K →
        (∀ q, K (0, q) = F₀.1 q) → (∀ q, K (1, q) = F₁.1 q) →
        ∀ (k : ℝ × Y → D.B) (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ k),
          (∀ t q, k (t, Q.proj q) = D.bundle.proj (K (t, q))) →
            σ F₁ = D.cylinderPhase hk y * σ F₀}
      zero_mem' := fun _ _ _ _ _ _ _ _ _ => (mul_zero _).symm
      add_mem' := fun {σ ρ} hσ hρ F₀ F₁ K hK h0 h1 k hk hkK => by
        simp only [Pi.add_apply, hσ F₀ F₁ K hK h0 h1 k hk hkK, hρ F₀ F₁ K hK h0 h1 k hk hkK,
          mul_add]
      smul_mem' := fun a σ hσ F₀ F₁ K hK h0 h1 k hk hkK => by
        simp only [Pi.smul_apply, smul_eq_mul, hσ F₀ F₁ K hK h0 h1 k hk hkK, mul_left_comm] }
    (someValue _ ℂ)

variable [IsManifold IY ∞ Y]

/-- The functions of two variables form a group. -/
local instance functionGroup (X Y : Type) : AddCommGroup (X → Y → ℂ) := Pi.addCommGroup

/-- The functions of two variables form a complex vector space. -/
local instance functionModule (X Y : Type) : Module ℂ (X → Y → ℂ) := Pi.module _ _ _

/-- The form `⟨ρ, σ⟩ = conj (ρ(x, y)) σ(x, y)` of functions of two variables, for some point
`(x, y)`. -/
local instance functionForm (X Y : Type) : Inner ℂ (X → Y → ℂ) :=
  FurtherTheory.PreInnerProductSubspace.formOf (someValue Y ℂ ∘ₗ someValue X (Y → ℂ))

/-- The Chern–Simons line of `A` on the oriented surface `Y`: the functions `σ` of a classifying
map of `A` and a fundamental cycle of `Y` with `σ(F₁, y) = τ_K σ(F₀, y)` for every path `K` from
`F₀` to `F₁`, where `τ_K` is the phase of the map of bases of `K` on `y`, and
`σ(F, y') = exp (2πi h(F̄_* w)) σ(F, y)` whenever `∂w = y' - y`, with `F̄` the map of bases of `F`:
for each `F` they are elements of the integration line of `F`, which the paths carry to each other.
The Hermitian form is `⟨ρ, σ⟩ = conj (ρ(F, y)) σ(F, y)` for a classifying map `F` and a cycle `y`.

See more: freed-quinn-finite-gauge-group p.6
See more: freed-classical-chern-simons p.29
See more: freed-quinn-finite-gauge-group p.40
Convention: the phase of a path depends on the cycle and not only on its class, so sections take the cycle as an argument; evaluation at one cycle gives the line at that cycle; for a finite group `A` is no datum; the form, read at a chosen `F` and `y` (zero if none), is the same for all on a closed surface. -/
def line (o : Manifold.Orientation IY Y)
    (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G) :
    FurtherTheory.PreInnerProductSubspace (↥(PrincipalBundle.connectionMaps D.connection A) →
      Manifold.SmoothFundamentalCycle o 2 → ℂ) :=
  .ofFunctional
    { carrier := {σ | (∀ (y : Manifold.SmoothFundamentalCycle o 2)
          (F₀ F₁ : PrincipalBundle.connectionMaps D.connection A) (K : ℝ × Q.E → D.bundle.E),
          PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A K →
          (∀ q, K (0, q) = F₀.1 q) → (∀ q, K (1, q) = F₁.1 q) →
          ∀ (k : ℝ × Y → D.B) (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ k),
            (∀ t q, k (t, Q.proj q) = D.bundle.proj (K (t, q))) →
              σ F₁ y = D.cylinderPhase hk y.chain * σ F₀ y) ∧
        ∀ (F : PrincipalBundle.connectionMaps D.connection A)
          (y y' : Manifold.SmoothFundamentalCycle o 2) (w : Manifold.SmoothSimplex IY Y 3 →₀ ℤ),
          Manifold.chainBoundary 2 w = y'.chain - y.chain →
          ∀ (f : Y → D.B) (hf : ContMDiff IY D.IB ∞ f),
            (∀ q, f (Q.proj q) = D.bundle.proj (F.1 q)) →
              σ F y' = D.cochainPhase (Manifold.pushChain hf 3 w) * σ F y}
      zero_mem' := ⟨fun _ _ _ _ _ _ _ _ _ _ => (mul_zero _).symm,
        fun _ _ _ _ _ _ _ _ => (mul_zero _).symm⟩
      add_mem' := fun {σ ρ} hσ hρ => ⟨fun y F₀ F₁ K hK h0 h1 k hk hkK => by
          simp only [Pi.add_apply, hσ.1 y F₀ F₁ K hK h0 h1 k hk hkK,
            hρ.1 y F₀ F₁ K hK h0 h1 k hk hkK, mul_add],
        fun F y y' w hw f hf hfF => by
          simp only [Pi.add_apply, hσ.2 F y y' w hw f hf hfF, hρ.2 F y y' w hw f hf hfF, mul_add]⟩
      smul_mem' := fun a σ hσ => ⟨fun y F₀ F₁ K hK h0 h1 k hk hkK => by
          simp only [Pi.smul_apply, smul_eq_mul, hσ.1 y F₀ F₁ K hK h0 h1 k hk hkK, mul_left_comm],
        fun F y y' w hw f hf hfF => by
          simp only [Pi.smul_apply, smul_eq_mul, hσ.2 F y y' w hw f hf hfF, mul_left_comm]⟩ }
    (someValue _ ℂ ∘ₗ someValue _ _)

variable {EY' HY' : Type} [NormedAddCommGroup EY'] [NormedSpace ℝ EY'] [TopologicalSpace HY']
  {IY' : ModelWithCorners ℝ EY' HY'} {Y' : Type} [TopologicalSpace Y'] [ChartedSpace HY' Y']
  [IsManifold IY' ∞ Y']
  {EQ' : Type} [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ'] {HQ' : Type} [TopologicalSpace HQ']
  {IQ' : ModelWithCorners ℝ EQ' HQ'} {Q' : PrincipalBundle.{0} G Y'} [ChartedSpace HQ' Q'.E]
  {o : Manifold.Orientation IY Y} {o' : Manifold.Orientation IY' Y'}
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {A' : ∀ q : Q'.E, TangentSpace IQ' q →L[ℝ] GroupLieAlgebra I G}

/-- The linear map `Ψ : L_{A'} → L_A` is the isometry `ψ_*` of (1.9) induced by the bundle map
`ψ : Q' → Q`, which covers the orientation-preserving diffeomorphism `φ` and pulls `A` back to
`A'`: it satisfies `(ψ_* s)(F, φ_* y') = s(F ∘ ψ, y')`.

See more: freed-quinn-finite-gauge-group p.7
See more: freed-classical-chern-simons p.17
Convention: the sources differ in direction: Freed–Quinn's (1.9) is `ψ_* : L_{Q'} → L_Q`, as here, and Freed's (2.21) is its inverse `ψ^* : L_η → L_{ψ^*η}`; with connections, a bundle map is to pull the connection back; that `ψ_*` is an isometry and respects composites follows from the formula. -/
def IsPushforward (ψ : Q'.E → Q.E) (φ : Y' ≃ₘ⟮IY', IY⟯ Y)
    (Ψ : D.line o' A' →ₗ[ℂ] D.line o A) : Prop :=
  ψ ∈ PrincipalBundle.connectionMaps A A' ∧ (∀ q, Q.proj (ψ q) = φ (Q'.proj q)) ∧
    o'.Preserves o φ ∧ ∀ (s : D.line o' A') (F : PrincipalBundle.connectionMaps D.connection A)
      (F' : PrincipalBundle.connectionMaps D.connection A')
      (y : Manifold.SmoothFundamentalCycle o 2) (y' : Manifold.SmoothFundamentalCycle o' 2),
      F'.1 = F.1 ∘ ψ → y.chain = Manifold.pushChain φ.contMDiff 2 y'.chain →
        (Ψ s).1 F y = s.1 F' y'

end ChernSimons.UniversalData
