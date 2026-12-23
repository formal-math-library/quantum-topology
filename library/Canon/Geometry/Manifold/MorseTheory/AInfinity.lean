import Canon.CategoryTheory.Linear.DifferentialGraded.Simpson
import Canon.Geometry.Manifold.Analytic.StandardSheaf
import Canon.Geometry.Manifold.MorseTheory.Choices
import Canon.Geometry.Manifold.MorseTheory.Fiberwise
import Canon.Geometry.Manifold.MorseTheory.GradientTree
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.LinearAlgebra.Alternating.DomCoprod

universe u v

open Set Filter CategoryTheory
open scoped Manifold Topology ContDiff

noncomputable section

namespace Manifold

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A `k`-form `σ` on `M` read in the chart `φ = extChartAt I x`: `e ↦ σ(φ⁻¹ e) ∘ (dφ⁻¹)_e`.
See more: nadler-zaslow-constructible-fukaya, §1.2, unnumbered (prose, p. 5).
Catalogue: rt-def-dg-category-open. -/
def formInChart {k : ℕ} (σ : M → E [⋀^Fin k]→L[ℝ] ℝ) (x : M) : E → E [⋀^Fin k]→L[ℝ] ℝ :=
  fun e => (σ ((extChartAt I x).symm e)).compContinuousLinearMap
    (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) e : E →L[ℝ] E)

/-- The relative de Rham forms `Ω^k(V ∪ Z, Z)`, forms on `V` with support in `X ∖ Z`: zero off `V`,
smooth in charts at each point of `V`, and zero on a neighbourhood of each point of `Z`.
See more: nadler-zaslow-constructible-fukaya, §4.4, unnumbered (p. 16).
See more: nadler-zaslow-constructible-fukaya, §1.2, unnumbered (prose, p. 5).
Catalogue: rt-def-dg-category-open. -/
def relativeDeRhamForms (V Z : Set M) (k : ℕ) : Submodule ℝ (M → E [⋀^Fin k]→L[ℝ] ℝ) :=
  Submodule.span ℝ {σ | (∀ x ∉ V, σ x = 0) ∧
    (∀ x ∈ V, ContDiffWithinAt ℝ ∞ (formInChart I σ x) (range I) (extChartAt I x x)) ∧
    ∀ z ∈ Z, ∀ᶠ y in 𝓝 z, σ y = 0}

/-- The exterior derivative on `Ω(V ∪ Z, Z)`, `V` open: `dσ` on `V` computed in charts, `0` off `V`.
See more: nadler-zaslow-constructible-fukaya, §1.2, unnumbered (prose, p. 5).
Catalogue: rt-def-dg-category-open. -/
def relativeExtDeriv (V : Set M) {k : ℕ} (σ : M → E [⋀^Fin k]→L[ℝ] ℝ) :
    M → E [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  V.indicator fun x => extDerivWithin (formInChart I σ x) (range I) (extChartAt I x x)

/-- `hom_{Open(X)}(U₀, U₁)` in degree `k`: `Ω^k(Ū₀ ∩ U₁, ∂U₀ ∩ U₁)`, `∂U₀ = frontier U₀`.
See more: nadler-zaslow-constructible-fukaya, §1.2, unnumbered (prose, p. 5).
Catalogue: rt-def-dg-category-open. -/
def openHomForms (U₀ U₁ : Set M) (k : ℕ) : Submodule ℝ (M → E [⋀^Fin k]→L[ℝ] ℝ) :=
  relativeDeRhamForms I (U₀ ∩ U₁) (frontier U₀ ∩ U₁) k

variable {I} in
/-- The wedge product `a ∧ b` of covectors: the shuffle sum `AlternatingMap.domCoprod`.
See more: nadler-zaslow-constructible-fukaya, §1.2, unnumbered (prose, p. 5).
Catalogue: rt-def-dg-category-open. -/
def wedgeAlt {k l : ℕ} (a : E [⋀^Fin k]→ₗ[ℝ] ℝ) (b : E [⋀^Fin l]→ₗ[ℝ] ℝ) :
    E [⋀^Fin (k + l)]→ₗ[ℝ] ℝ :=
  (TensorProduct.lid ℝ ℝ).toLinearMap.compAlternatingMap
    ((a.domCoprod b).domDomCongr finSumFinEquiv)

/-- A `±1` local system on `V`: signs `s i j`, locally constant on `O i ∩ O j`, with
`s i j s j l = s i l`, for an open cover `(O i)` of `V`.
See more: nadler-zaslow-constructible-fukaya, §7.1, unnumbered.
Catalogue: rt-def-morphisms-dg-category-sub. -/
structure SignCocycle (ι : Type*) (V : Set M) where
  /-- The charts of the cover. -/
  O : ι → Set M
  /-- Each chart is open. -/
  isOpen_O : ∀ i, IsOpen (O i)
  /-- The charts cover `V`. -/
  subset_iUnion : V ⊆ ⋃ i, O i
  /-- The transition sign from chart `j` to chart `i` (`σ i = s i j σ j`). -/
  s : ι → ι → M → ℝ
  /-- Every transition is `±1`. -/
  s_eq : ∀ i j x, s i j x = 1 ∨ s i j x = -1
  /-- The transitions are locally constant on the overlaps. -/
  eventually_s : ∀ i j, ∀ x ∈ O i ∩ O j, ∀ᶠ y in 𝓝 x, s i j y = s i j x
  /-- The cocycle condition on triple overlaps. -/
  cocycle : ∀ i j l, ∀ x ∈ O i ∩ O j ∩ O l, s i j x * s j l x = s i l x

/-- The twist `L₀^{-1} ⊗ L₁` on `V₀ ∩ V₁` of two `±1` local systems: charts `O₀ a ∩ O₁ b`, signs
`s₀ a a' · s₁ b b'` (a `±1` local system is its own inverse).
See more: nadler-zaslow-constructible-fukaya, §7.1, unnumbered.
Catalogue: rt-def-morphisms-dg-category-sub. -/
def SignCocycle.homTwist {ι₀ ι₁ : Type*} {V₀ V₁ : Set M} (L₀ : SignCocycle ι₀ V₀)
    (L₁ : SignCocycle ι₁ V₁) : SignCocycle (ι₀ × ι₁) (V₀ ∩ V₁) where
  O p := L₀.O p.1 ∩ L₁.O p.2
  isOpen_O p := (L₀.isOpen_O p.1).inter (L₁.isOpen_O p.2)
  subset_iUnion x hx := by
    obtain ⟨a, ha⟩ := mem_iUnion.1 (L₀.subset_iUnion hx.1)
    obtain ⟨b, hb⟩ := mem_iUnion.1 (L₁.subset_iUnion hx.2)
    exact mem_iUnion.2 ⟨(a, b), ha, hb⟩
  s p q x := L₀.s p.1 q.1 x * L₁.s p.2 q.2 x
  s_eq p q x := by
    rcases L₀.s_eq p.1 q.1 x with h | h <;> rcases L₁.s_eq p.2 q.2 x with h' | h' <;>
      norm_num [h, h']
  eventually_s p q x hx := by
    filter_upwards [L₀.eventually_s p.1 q.1 x ⟨hx.1.1, hx.2.1⟩,
      L₁.eventually_s p.2 q.2 x ⟨hx.1.2, hx.2.2⟩] with y h₀ h₁
    rw [h₀, h₁]
  cocycle p q r x hx := by
    rw [← L₀.cocycle p.1 q.1 r.1 x ⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.2.1⟩,
      ← L₁.cocycle p.2 q.2 r.2 x ⟨⟨hx.1.1.2, hx.1.2.2⟩, hx.2.2⟩]
    ring

/-- The twisted relative forms `Ω^k(V ∪ Z, Z; L)`: local `σ i ∈ Ω^k` on `O i`, `σ i = s i j σ j`,
and support avoiding `Z` whatever the cover: each `z ∈ Z` has one neighbourhood on which every
`σ i` vanishes (also where `z` lies in no chart).
See more: nadler-zaslow-constructible-fukaya, §7.1, unnumbered.
See more: nadler-zaslow-constructible-fukaya, §4.4, unnumbered (p. 16).
Catalogue: rt-def-morphisms-dg-category-sub. -/
def twistedRelativeForms {ι : Type*} {V : Set M} (L : SignCocycle ι V) (Z : Set M) (k : ℕ) :
    Submodule ℝ (ι → M → E [⋀^Fin k]→L[ℝ] ℝ) :=
  Submodule.span ℝ {σ | (∀ i, σ i ∈ relativeDeRhamForms I (V ∩ L.O i) (Z ∩ L.O i) k) ∧
    (∀ i j, ∀ x ∈ V ∩ L.O i ∩ L.O j, σ i x = L.s i j x • σ j x) ∧
    ∀ z ∈ Z, ∀ᶠ y in 𝓝 z, ∀ i, y ∈ L.O i → σ i y = 0}

/-- `s` is the transport of the `±1` local system `L` along a path `γ : ℝ → M` from the chart `i`
(at `-∞`) to the chart `j` (at `+∞`): charts `c₀ = i, …, cₙ = j` and times `τ₀ ≤ … ≤ τₙ₋₁` with
`γ t ∈ O cₖ` for `τₖ₋₁ ≤ t ≤ τₖ` (`τ₋₁ = -∞`, `τₙ = +∞`), and `s = ∏ₖ s cₖ cₖ₊₁ (γ τₖ)`.
See more: nadler-zaslow-constructible-fukaya, §7.2, unnumbered.
See more: nadler-zaslow-constructible-fukaya, §7.1, unnumbered.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
def SignCocycle.IsTransport {ι : Type*} {V : Set M} (L : SignCocycle ι V) (γ : ℝ → M)
    (i j : ι) (s : ℝ) : Prop :=
  ∃ (n : ℕ) (c : Fin (n + 1) → ι) (τ : Fin n → ℝ), c 0 = i ∧ c (Fin.last n) = j ∧
    Monotone τ ∧
    (∀ (k : Fin (n + 1)) (t : ℝ), (∀ l : Fin n, l.castSucc < k → τ l ≤ t) →
      (∀ l : Fin n, k ≤ l.castSucc → t ≤ τ l) → γ t ∈ L.O (c k)) ∧
    s = ∏ l : Fin n, L.s (c l.castSucc) (c l.succ) (γ (τ l))

/-- The critical points `Cr(W, F)` of `F` in `W`: `F` differentiable with `dF = 0`.
See more: nadler-zaslow-constructible-fukaya, §4.6.3-4.6.4 (pp. 21-24).
Catalogue: rt-con-morse-a∞-category-mor. -/
def criticalPoints (W : Set M) (F : M → ℝ) : Set M :=
  {x ∈ W | MDifferentiableAt I 𝓘(ℝ, ℝ) F x ∧ mfderiv I 𝓘(ℝ, ℝ) F x = 0}

variable [IsManifold I 1 M]
  (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x)

/-- `T_y W_q⁻`: the span of the chart tangent cone at `y` of the stable manifold `W_q⁻` of `q` for
the flow of `+∇F` in `W` (NZ's `W_q⁻`, of dimension `i(q)`); at `y = q`, a nondegenerate critical
point, it is the negative space of the Hessian of `F`.
See more: nadler-zaslow-constructible-fukaya, §4.6.1, unnumbered.
See more: nadler-zaslow-constructible-fukaya, §4.6.3-4.6.4 (pp. 21-24).
Catalogue: rt-con-morse-a∞-category-mor. -/
def stableTangentSpace (W : Set M) (F : M → ℝ) (q y : M) : Submodule ℝ E :=
  Submodule.span ℝ (chartTangentCone I (stableManifold I g W F q) y)

/-- The orientations of the negative space `T_p W_p⁻` of `F` at `p`, the datum fixing the signs
of `m₁` at the generator `p`.
See more: nadler-zaslow-constructible-fukaya, §4.6.3-4.6.4 (pp. 21-24).
Catalogue: rt-con-morse-a∞-category-mor. -/
abbrev MorseOrientation (W : Set M) (F : M → ℝ) (p : M) : Type _ :=
  Orientation ℝ (stableTangentSpace I g W F p p)
    (Fin (Module.finrank ℝ (stableTangentSpace I g W F p p)))

variable {I} in
/-- `b` is a basis of `V` whose sign for the orientation `o` is `s`: `b` has `dim V` members in
`V` and a top form `φ ≠ 0` representing `o` has `φ(b) > 0` (`s = 1`) or `φ(b) < 0` (`s = -1`).
See more: nadler-zaslow-constructible-fukaya, §4.6.3-4.6.4 (pp. 21-24).
Catalogue: rt-con-morse-a∞-category-mor. -/
def IsOrientedBasis {V : Submodule ℝ E} (o : Orientation ℝ V (Fin (Module.finrank ℝ V))) {n : ℕ}
    (b : Fin n → E) (s : ℤ) : Prop :=
  ∃ (h : n = Module.finrank ℝ V) (hb : ∀ i, b i ∈ V)
    (φ : V [⋀^Fin (Module.finrank ℝ V)]→ₗ[ℝ] ℝ) (hφ : φ ≠ 0), rayOfNeZero ℝ φ hφ = o ∧
    ((0 < φ fun i => ⟨b (Fin.cast h.symm i), hb _⟩) ∧ s = 1 ∨
      (φ fun i => ⟨b (Fin.cast h.symm i), hb _⟩) < 0 ∧ s = -1)

/-- `s` is the sign of the flow line `γ` from `p` to `q` induced by orientations `oₚ`, `o_q` of
`T_p W_p⁻`, `T_q W_q⁻`: along `γ` a continuous frame `(e₀, …, e_k)` of `T W_q⁻` with `e₀` a
positive multiple of `γ'`; at `-∞`, `(e₁, …, e_k)` tends to a basis `b` of `T_p W_p⁻`, at `+∞`,
`(e₀, …, e_k)` to a basis `c` of `T_q W_q⁻`, and `s = ε(oₚ, b) ε(o_q, c)`.
See more: nadler-zaslow-constructible-fukaya, §4.6.3-4.6.4 (pp. 21-24).
Catalogue: rt-con-morse-a∞-category-mor. -/
def IsInducedSign (W : Set M) (F : M → ℝ) {p q : M} (op : MorseOrientation I g W F p)
    (oq : MorseOrientation I g W F q) (γ : ℝ → M) (s : ℤ) : Prop :=
  ∃ (k : ℕ) (e : ℝ → Fin (k + 1) → E) (b : Fin k → E) (c : Fin (k + 1) → E) (sp sq : ℤ),
    (∀ t, ∃ a : ℝ, 0 < a ∧ e t 0 = a • (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E)) ∧
    (∀ t i, e t i ∈ stableTangentSpace I g W F q (γ t)) ∧ (∀ t, LinearIndependent ℝ (e t)) ∧
    (∀ i, Continuous fun t => (⟨γ t, e t i⟩ : TangentBundle I M)) ∧
    (∀ i : Fin k, Tendsto (fun t => (⟨γ t, e t i.succ⟩ : TangentBundle I M)) atBot
      (𝓝 ⟨p, b i⟩)) ∧
    (∀ i, Tendsto (fun t => (⟨γ t, e t i⟩ : TangentBundle I M)) atTop (𝓝 ⟨q, c i⟩)) ∧
    IsOrientedBasis op b sp ∧ IsOrientedBasis oq c sq ∧ s = sp * sq

/-- `c` is the signed count of the rigid `∇F`-flow lines in `W` from `p` (at `-∞`) to `q`: a finite
list of them, one per time-shift class, each with the sign induced by the orientations `oₚ`, `o_q`
(`IsInducedSign`), summing to `c`.
See more: nadler-zaslow-constructible-fukaya, §4.6.3-4.6.4 (pp. 21-24).
Catalogue: rt-con-morse-a∞-category-mor. -/
def IsSignedFlowCount (W : Set M) (F : M → ℝ) (p q : M) (op : MorseOrientation I g W F p)
    (oq : MorseOrientation I g W F q) (c : ℤ) : Prop :=
  let flow := fun γ : ℝ → M => IsGradientTrajectoryOn I g F γ univ ∧ MapsTo γ univ W ∧
    Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q)
  ∃ (T : Finset (ℝ → M)) (sign : (ℝ → M) → ℤ),
    (∀ γ ∈ T, flow γ ∧ IsInducedSign I g W F op oq γ (sign γ)) ∧
    (∀ γ, flow γ → ∃! γ', γ' ∈ T ∧ ∃ s : ℝ, ∀ t, γ t = γ' (t + s)) ∧ c = ∑ γ ∈ T, sign γ

/-- `μ` is the Morse differential `m₁` on `Cr(W, F)` for the orientations `o`: `⟨m₁ p, q⟩` is the
signed count of flow lines when `i(q) = i(p) + 1`, and `0` otherwise.
See more: nadler-zaslow-constructible-fukaya, §4.6.3-4.6.4 (pp. 21-24).
Catalogue: rt-con-morse-a∞-category-mor. -/
def IsMorseDifferential (W : Set M) (F : M → ℝ)
    (o : ∀ p : criticalPoints I W F, MorseOrientation I g W F p)
    (μ : criticalPoints I W F → criticalPoints I W F →₀ ℤ) : Prop :=
  ∀ p q : criticalPoints I W F, if morseIndex I F q = morseIndex I F p + 1 then
    IsSignedFlowCount I g W F p q (o p) (o q) (μ p q) else μ p q = 0

/-- `c` is the signed count of the rigid `∇F`-flow lines in `W` from `p` to `q` with coefficients
in the `±1` local system `L`, trivialised at `p` by its chart `i` and at `q` by its chart `j`: as
in `IsSignedFlowCount`, with each line's induced sign multiplied by the transport of `L` along it.
See more: nadler-zaslow-constructible-fukaya, §7.2, unnumbered.
See more: nadler-zaslow-constructible-fukaya, §4.6.3-4.6.4 (pp. 21-24).
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
def IsTwistedFlowCount (W : Set M) (F : M → ℝ) (p q : M) (op : MorseOrientation I g W F p)
    (oq : MorseOrientation I g W F q) {ι : Type*} {V : Set M} (L : SignCocycle ι V) (i j : ι)
    (c : ℤ) : Prop :=
  let flow := fun γ : ℝ → M => IsGradientTrajectoryOn I g F γ univ ∧ MapsTo γ univ W ∧
    Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q)
  ∃ (T : Finset (ℝ → M)) (sign : (ℝ → M) → ℤ),
    (∀ γ ∈ T, flow γ ∧ ∃ (s : ℤ) (r : ℝ), IsInducedSign I g W F op oq γ s ∧
      L.IsTransport γ i j r ∧ (sign γ : ℝ) = s * r) ∧
    (∀ γ, flow γ → ∃! γ', γ' ∈ T ∧ ∃ s : ℝ, ∀ t, γ t = γ' (t + s)) ∧ c = ∑ γ ∈ T, sign γ

/-- `μ` is the Morse differential `m₁` on `Cr(W, F)` with coefficients in the `±1` local system
`L`, for the orientations `o` and the charts `chart p ∋ p` trivialising `L` at the generators:
`⟨m₁ p, q⟩` is the twisted signed count of flow lines when `i(q) = i(p) + 1`, and `0` otherwise.
See more: nadler-zaslow-constructible-fukaya, §7.2, unnumbered.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
def IsTwistedMorseDifferential (W : Set M) (F : M → ℝ)
    (o : ∀ p : criticalPoints I W F, MorseOrientation I g W F p) {ι : Type*} {V : Set M}
    (L : SignCocycle ι V) (chart : criticalPoints I W F → ι)
    (μ : criticalPoints I W F → criticalPoints I W F →₀ ℤ) : Prop :=
  ∀ p q : criticalPoints I W F, if morseIndex I F q = morseIndex I F p + 1 then
    IsTwistedFlowCount I g W F p q (o p) (o q) L (chart p) (chart q) (μ p q) else μ p q = 0

end Forms

variable {S : AnalyticManifoldSetSystem.{u}} {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type u} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ω M]

variable (S I M) in
/-- An object `U = (U, m)` of `Open(X)` and of `Mor(X)`: `U ∈ S(X)` and a continuous `S`-function
`m ≥ 0`, smooth where positive, with zero set `X ∖ U` (so `U = {m > 0}` is open).
See more: nadler-zaslow-constructible-fukaya, §1.2, unnumbered (prose, p. 5).
See more: nadler-zaslow-constructible-fukaya, §4.6.3-4.6.4 (pp. 21-24).
Catalogue: rt-def-dg-category-open. -/
structure OpenWithDefiningFunction where
  /-- The open set `U`. -/
  carrier : Set M
  /-- `U` belongs to the set system. -/
  mem_sets : carrier ∈ S I M
  /-- The defining function `m` of `X ∖ U`. -/
  definingFunction : M → ℝ
  /-- `m ≥ 0` with zero set `X ∖ U`. -/
  isDefiningFunction : (∀ x, 0 ≤ definingFunction x) ∧ definingFunction ⁻¹' {0} = carrierᶜ
  /-- `m` is continuous; so it is a defining function for `X ∖ U` (`IsDefiningFunction`). -/
  continuous_definingFunction : Continuous definingFunction
  /-- `m` is smooth where it is positive. -/
  contMDiffOn_definingFunction :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ definingFunction {x | 0 < definingFunction x}
  /-- The graph of `m` belongs to the set system of `X × ℝ`. -/
  graph_mem_sets : range (fun x => (x, definingFunction x)) ∈ S (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)

namespace OpenWithDefiningFunction

/-- The dg category `Open(X)` on a `DGCategory` structure over the objects `(U, m)`: degree-`k`
morphisms are `Ω^k(Ū₀ ∩ U₁, ∂U₀ ∩ U₁)`, `d` is the exterior derivative, `𝟙 = 1`, and `f ≫ g` is
`(-1)^{|f||g|} f ∧ g`.
See more: nadler-zaslow-constructible-fukaya, §1.2, unnumbered (prose, p. 5).
Catalogue: rt-def-dg-category-open. -/
structure DGStructure [Category.{v} (OpenWithDefiningFunction S I M)]
    [Preadditive (OpenWithDefiningFunction S I M)] [Linear ℝ (OpenWithDefiningFunction S I M)]
    [DGCategory ℝ (OpenWithDefiningFunction S I M)] where
  /-- `Hom^k(U₀, U₁) ≃ Ω^k(Ū₀ ∩ U₁, ∂U₀ ∩ U₁)`. -/
  ι : ∀ (U₀ U₁ : OpenWithDefiningFunction S I M) k,
    DGCategory.homDeg U₀ U₁ k ≃ₗ[ℝ] openHomForms I U₀.carrier U₁.carrier k
  /-- `d` is the exterior derivative. -/
  ι_d : ∀ (U₀ U₁ : OpenWithDefiningFunction S I M) k f (hf : f ∈ DGCategory.homDeg U₀ U₁ k),
    (ι U₀ U₁ (k + 1) ⟨DGCategory.d U₀ U₁ f, DGCategory.d_mem hf⟩).1 =
      relativeExtDeriv I (U₀.carrier ∩ U₁.carrier) (ι U₀ U₁ k ⟨f, hf⟩).1
  /-- The identity of `U` is the `0`-form `1` on `U`. -/
  ι_id : ∀ U : OpenWithDefiningFunction S I M, (ι U U 0 ⟨𝟙 U, DGCategory.id_mem U⟩).1 =
    U.carrier.indicator fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  /-- Composition is `f ≫ g ↦ (-1)^{kl} f ∧ g`. -/
  ι_comp : ∀ {U₀ U₁ U₂ : OpenWithDefiningFunction S I M} {k l : ℕ} {f : U₀ ⟶ U₁} {g : U₁ ⟶ U₂}
    (hf : f ∈ DGCategory.homDeg U₀ U₁ k) (hg : g ∈ DGCategory.homDeg U₁ U₂ l) (x : M),
    ((ι U₀ U₂ (k + l) ⟨f ≫ g, DGCategory.comp_mem hf hg⟩).1 x).toAlternatingMap =
      ((-1 : ℝ) ^ (k * l)) • wedgeAlt ((ι U₀ U₁ k ⟨f, hf⟩).1 x).toAlternatingMap
        ((ι U₁ U₂ l ⟨g, hg⟩).1 x).toAlternatingMap

/-- The choices behind the morphisms `hom_{Mor(X)}(U₀, U₁)`, for `fᵢ = log mᵢ`: levels `η₀, η₁ > 0`
of `m₀` and `m₁`, a dilation `ε₀ > 0`, a Riemannian metric `g` and a perturbation `h`, such that
`(f₁ - ε₀f₀ + h, g)` is a directed pair on `X_{m₀ ≥ η₀, m₁ ≥ η₁}`. So the perturbed function is
Morse–Smale, and its gradient points inward along `m₁ = η₁` and outward along `m₀ = η₀`.

* The source perturbs the functions and the metric a little and gives no bound. Here the unperturbed
  gradient `∇(f₁ - ε₀f₀)` satisfies the same boundary conditions for the same metric, as it does in
  Lemma 4.6.2; then so does the gradient of each function between `f₁ - ε₀f₀` and
  `f₁ - ε₀f₀ + h`. No other bound on `h` is asked.
* The levels are small as on p. 21: `η₁` lies below the first `Λ_{S₀}`-critical value of `m₁` for a
  Whitney stratification `S₀` of `X` compatible with `∂U₀`, and `η₀` below the first
  `Λ_{S_{η₁}}`-critical value of `m₀` for the stratification `S_{η₁} = {{m₁ = η₁}, {m₁ ≠ η₁}}`.
* In the source `X` is compact. Here `X` is any manifold, but `cl(U₀ ∩ U₁)` and the region
  `X_{m₀ ≥ η₀, m₁ ≥ η₁}` have to be compact.

See more: nadler-zaslow-constructible-fukaya, §4.6.3-4.6.4 (pp. 21-24).
See more: nadler-zaslow-constructible-fukaya, Lemma 3.2.4.
Catalogue: rt-con-morse-a∞-category-mor. -/
structure MorsePair (U₀ U₁ : OpenWithDefiningFunction S I M) where
  /-- The truncation level `η₀` of `m₀`. -/
  η₀ : ℝ
  /-- The truncation level `η₁` of `m₁`. -/
  η₁ : ℝ
  /-- The dilation `ε₀` of `f₀`. -/
  ε : ℝ
  /-- `η₀ > 0`. -/
  η₀_pos : 0 < η₀
  /-- `η₁ > 0`. -/
  η₁_pos : 0 < η₁
  /-- `ε₀ > 0`. -/
  ε_pos : 0 < ε
  /-- The Riemannian metric `g`. -/
  metric : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x
  /-- `∇(f₁ - ε₀f₀)` points inward along `m₁ = η₁` and outward along `m₀ = η₀`. -/
  hasDirectedGradient : ComplementaryLemmas.HasDirectedGradient I (fun x => U₁.definingFunction x - η₁)
    (fun x => U₀.definingFunction x - η₀)
    (fun x => Real.log (U₁.definingFunction x) - ε * Real.log (U₀.definingFunction x)) metric
  /-- The perturbation `h` of `f₁ - ε₀f₀`. -/
  perturbation : M → ℝ
  /-- `(f₁ - ε₀f₀ + h, g)` is a directed pair on `{m₁ ≥ η₁, m₀ ≥ η₀}`. -/
  isDirectedPair : IsDirectedPair I (fun x => U₁.definingFunction x - η₁)
    (fun x => U₀.definingFunction x - η₀)
    (fun x => Real.log (U₁.definingFunction x) - ε * Real.log (U₀.definingFunction x) +
      perturbation x) metric
  /-- The truncated region `{m₀ ≥ η₀, m₁ ≥ η₁}` is compact (`X` compact in the source). -/
  isCompact_region : IsCompact {x | η₀ ≤ U₀.definingFunction x ∧ η₁ ≤ U₁.definingFunction x}
  /-- `cl(U₀ ∩ U₁)` is compact (`X` compact in the source). -/
  isCompact_closure : IsCompact (closure (U₀.carrier ∩ U₁.carrier))
  /-- `η₁` lies below the first `Λ_{S₀}`-critical value of `m₁`, for a Whitney stratification `S₀`
  compatible with `∂U₀`: there is none in `(0, η₁]`. -/
  not_isStratifiedCriticalValue₁ : ∃ Λ,
    ComplementaryLemmas.IsConormalOfStratification S I (frontier U₀.carrier) Λ ∧
      ∀ r ∈ Ioc 0 η₁, ¬ IsStratifiedCriticalValue I Λ U₁.definingFunction r
  /-- `η₀` lies below the first `Λ_{S_{η₁}}`-critical value of `m₀`, for the stratification
  `S_{η₁} = {{m₁ = η₁}, {m₁ ≠ η₁}}` by the hypersurface `{m₁ = η₁}`: none in `(0, η₀]`. -/
  not_isStratifiedCriticalValue₀ : ∀ r ∈ Ioc 0 η₀, ¬ IsStratifiedCriticalValue I
    (conicalLagrangian I ![{x | U₁.definingFunction x = η₁}, {x | U₁.definingFunction x ≠ η₁}])
    U₀.definingFunction r

variable {U₀ U₁ : OpenWithDefiningFunction S I M}

/-- The generators of `hom_{Mor(X)}(U₀, U₁)`: the critical points of `f₁ - ε₀f₀ + h` in
`X_{m₀ > η₀} ∩ X_{m₁ > η₁}`. They are written for the opposite function `ε₀f₀ - f₁ - h`, whose index
grades them and whose gradient the differential `m₁` follows.
See more: nadler-zaslow-constructible-fukaya, §4.6.3-4.6.4 (pp. 21-24).
Catalogue: rt-con-morse-a∞-category-mor. -/
def MorsePair.generators (P : MorsePair U₀ U₁) : Set M :=
  criticalPoints I {x | P.η₀ < U₀.definingFunction x ∧ P.η₁ < U₁.definingFunction x}
    fun x => P.ε * Real.log (U₀.definingFunction x) - Real.log (U₁.definingFunction x) -
      P.perturbation x

/-- The Morse complex `hom_{Mor(X)}(U₀, U₁)`: the free module on `P.generators` graded by the index
of `F = ε₀f₀ - f₁ - h`, with `m₁` counting the rigid flow lines of `∇F` (this field enters along
`m₀ = η₀`, so the complex is relative to the `∂U₀` side, as `hom_{Open}` and
`ExtendedMorseComplex` are), each line signed by the orientations of `T_p W_p⁻` chosen at the
generators (`IsInducedSign`), and `m₁ ∘ m₁ = 0` (Lemma 4.6.3, imposed).
See more: nadler-zaslow-constructible-fukaya, §4.6.3-4.6.4 (pp. 21-24).
See more: nadler-zaslow-constructible-fukaya, §1.2, unnumbered (prose, pp. 5-6).
Catalogue: rt-con-morse-a∞-category-mor. -/
structure MorseComplex (P : MorsePair U₀ U₁) where
  /-- An orientation of the negative space `T_p W_p⁻` of `F` at each generator `p`. -/
  orientation : ∀ p : P.generators, MorseOrientation I P.metric
    {x | P.η₀ < U₀.definingFunction x ∧ P.η₁ < U₁.definingFunction x}
    (fun x => P.ε * Real.log (U₀.definingFunction x) - Real.log (U₁.definingFunction x) -
      P.perturbation x) p
  /-- The matrix `⟨m₁ p, q⟩` of the Morse differential. -/
  μ₁ : P.generators → P.generators →₀ ℤ
  /-- `⟨m₁ p, q⟩` counts `∇F`-flow lines with their induced signs (index of `F` up by one) and is
  `0` otherwise. -/
  isMorseDifferential : IsMorseDifferential I P.metric _ _ orientation μ₁
  /-- `m₁ ∘ m₁ = 0`: `Σ_q ⟨m₁ p, q⟩⟨m₁ q, r⟩ = 0`. -/
  μ₁_comp_μ₁ : ∀ p r, ((μ₁ p).sum fun q c => c * μ₁ q r) = 0

end OpenWithDefiningFunction

namespace SubmanifoldWithDefiningFunctions

variable (Y : SubmanifoldWithDefiningFunctions S I M)

/-- The open tube `T = {m > η, n < κ}` around `Y`, its end `E = {m = η, n < κ}` and side
`S = {m > η, n = κ}`.
See more: nadler-zaslow-constructible-fukaya, §7.1, unnumbered.
Catalogue: rt-def-dg-category-sub-submanifolds-defining-data. -/
def tube (η κ : ℝ) : Set M :=
  {x | η < Y.boundaryDefiningFunction x ∧ Y.closureDefiningFunction x < κ}

@[inherit_doc tube] def tubeEnd (η κ : ℝ) : Set M :=
  {x | Y.boundaryDefiningFunction x = η ∧ Y.closureDefiningFunction x < κ}

@[inherit_doc tube] def tubeSide (η κ : ℝ) : Set M :=
  {x | η < Y.boundaryDefiningFunction x ∧ Y.closureDefiningFunction x = κ}

/-- `hom_{Sub(X)}(Y₀, Y₁) = Ω(T₀ ∩ T₁, E₀ ∪ S₁; ω_{T₀/Y₀}^{-1} ⊗ ω_{T₁/Y₁})`, the twist `L` given.
See more: nadler-zaslow-constructible-fukaya, §7.1, unnumbered.
Catalogue: rt-def-morphisms-dg-category-sub. -/
def subHomForms (Y₀ Y₁ : SubmanifoldWithDefiningFunctions S I M) (η₀ κ₀ η₁ κ₁ : ℝ) {ι : Type*}
    (L : SignCocycle ι (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁)) (k : ℕ) :=
  twistedRelativeForms I L ((Y₀.tubeEnd η₀ κ₀ ∪ Y₁.tubeSide η₁ κ₁) ∩
    closure (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁)) k

/-- The function `f = log m - log(κ' - n)`, smooth on the tube `{m > η, n < κ}` when `κ < κ'`.
See more: nadler-zaslow-constructible-fukaya, §7.2, unnumbered.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
def tubeMorseFunction (κ' : ℝ) (x : M) : ℝ :=
  Real.log (Y.boundaryDefiningFunction x) - Real.log (κ' - Y.closureDefiningFunction x)

/-- The Morse complex `hom_M(Y₀, Y₁)` of two submanifolds with defining functions `mᵢ` of `∂Yᵢ` and
`nᵢ` of `Ȳᵢ`, with the choices that define it. Levels `(ηᵢ, κᵢ)` cut out the tubes
`Tᵢ = {mᵢ > ηᵢ, nᵢ < κᵢ}` with their ends `Eᵢ` and sides `Sᵢ`. The generators are the critical
points of `F = f̃₀ - f₁` in `T₀ ∩ T₁`, where `f₁ = log m₁ - log(κ₁' - n₁)` for a level `κ₁'`
slightly larger than `κ₁`. The differential `m₁` counts the flow lines of `∇F` with coefficients in
the local system `L = ω_{T₀/Y₀}⁻¹ ⊗ ω_{T₁/Y₁}`: each line has the sign induced by the orientations
of the negative spaces at its ends (`IsInducedSign`) times the transport of `L` along it.

* The levels `(η₁, κ₁')` are small for a Whitney stratification of `X` compatible with `Y₀`, and
  then `(η₀, κ₀)` are small for the stratification given by `T₁` and the pieces of its boundary, in
  the sense of Lemma 7.1.1 (`ComplementaryLemmas.AreSmallLevels`).
* `∇F` points inward along `E₀` and `S₁` and outward along `E₁` and `S₀`. The source asks this of
  the opposite field `∇(f₁ - f̃₀)`, but it is `∇(f₀ - f₁)` that has this behaviour for small
  levels: `∇ log m₀` enters `T₀` across `E₀`.
* The source obtains `f̃₀` by moving the function `f₀` of `Y₀`, formed like `f₁`. Here `f̃₀` is any
  function for which `F` is smooth and `∇F` behaves as stated along the boundary.
* In the source the degree of a generator is its index plus `codim Y₀ - codim Y₁`. Here only the
  index is used; `m₁` raises both by one.
* In the source `X` is compact. Here `X` is any manifold, but `cl(T₀ ∩ T₁)` has to be compact.

See more: nadler-zaslow-constructible-fukaya, §7.2, unnumbered.
See more: nadler-zaslow-constructible-fukaya, Lemma 7.1.1.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
structure ExtendedMorseComplex (Y₀ Y₁ : SubmanifoldWithDefiningFunctions S I M) (ι : Type*) where
  /-- The end level `η₀` of the tube of `Y₀`. -/
  η₀ : ℝ
  /-- The side level `κ₀` of the tube of `Y₀`. -/
  κ₀ : ℝ
  /-- The end level `η₁` of the tube of `Y₁`. -/
  η₁ : ℝ
  /-- The side level `κ₁` of the tube of `Y₁`. -/
  κ₁ : ℝ
  /-- The level `κ₁'` of `n₁` at which `f₁` has its pole. -/
  pole₁ : ℝ
  /-- The levels of the tubes are positive. -/
  pos : 0 < η₀ ∧ 0 < κ₀ ∧ 0 < η₁ ∧ 0 < κ₁
  /-- `κ₁ < κ₁'`. -/
  lt_pole₁ : κ₁ < pole₁
  /-- `(η₁, κ₁')` is small for a Whitney stratification of `X` compatible with `Y₀`. -/
  areSmallLevels₁ : ∃ Λ, ComplementaryLemmas.IsConormalOfStratification S I Y₀.carrier Λ ∧
    ComplementaryLemmas.AreSmallLevels I Λ Y₁.boundaryDefiningFunction Y₁.closureDefiningFunction η₁ pole₁
  /-- `(η₀, κ₀)` is small for the stratification of `X` by the tube `T₁`, its end, its side, the
  corner between them, and the complement of its closure. -/
  areSmallLevels₀ : ComplementaryLemmas.AreSmallLevels I
    (conicalLagrangian I ![Y₁.tube η₁ κ₁, Y₁.tubeEnd η₁ κ₁, Y₁.tubeSide η₁ κ₁,
      {x | Y₁.boundaryDefiningFunction x = η₁ ∧ Y₁.closureDefiningFunction x = κ₁},
      (closure (Y₁.tube η₁ κ₁))ᶜ])
    Y₀.boundaryDefiningFunction Y₀.closureDefiningFunction η₀ κ₀
  /-- `cl(T₀ ∩ T₁)` is compact (`X` compact in the source). -/
  isCompact_closure : IsCompact (closure (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁))
  /-- The function `f̃₀`. -/
  perturbation : M → ℝ
  /-- `F = f̃₀ - f₁` is smooth at every point of `cl(T₀ ∩ T₁)`. -/
  contMDiffAt_perturbation : ∀ x ∈ closure (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁),
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (perturbation - Y₁.tubeMorseFunction pole₁) x
  /-- The Riemannian metric. -/
  metric : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x
  /-- `w = ∇F` is Morse–Smale on `cl(T₀ ∩ T₁)`, points inward along `E₀` and `S₁`, and outward
  along `E₁` and `S₀`. -/
  gradient : ∃ w : (x : M) → TangentSpace I x,
    (∀ x ∈ closure (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁), ∀ a,
      metric.inner x (w x) a = mfderiv I 𝓘(ℝ, ℝ) (perturbation - Y₁.tubeMorseFunction pole₁) x a) ∧
    IsMorseSmaleOn I (closure (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁))
      (perturbation - Y₁.tubeMorseFunction pole₁) w ∧
    ∀ x ∈ closure (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁),
      (Y₀.boundaryDefiningFunction x = η₀ →
        mfderiv I 𝓘(ℝ, ℝ) Y₀.boundaryDefiningFunction x (w x) ∈ Ioi (0 : ℝ)) ∧
      (Y₀.closureDefiningFunction x = κ₀ →
        mfderiv I 𝓘(ℝ, ℝ) Y₀.closureDefiningFunction x (w x) ∈ Ioi (0 : ℝ)) ∧
      (Y₁.boundaryDefiningFunction x = η₁ →
        mfderiv I 𝓘(ℝ, ℝ) Y₁.boundaryDefiningFunction x (w x) ∈ Iio (0 : ℝ)) ∧
      (Y₁.closureDefiningFunction x = κ₁ →
        mfderiv I 𝓘(ℝ, ℝ) Y₁.closureDefiningFunction x (w x) ∈ Iio (0 : ℝ))
  /-- An orientation of the negative space `T_p W_p⁻` of `F` at each generator `p`. -/
  orientation : ∀ p : criticalPoints I (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁)
      (perturbation - Y₁.tubeMorseFunction pole₁),
    MorseOrientation I metric (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁)
      (perturbation - Y₁.tubeMorseFunction pole₁) p
  /-- The coefficient local system `L` on `T₀ ∩ T₁`. -/
  twist : SignCocycle ι (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁)
  /-- `L = ω_{T₀/Y₀}⁻¹ ⊗ ω_{T₁/Y₁}`: its signs are products of signs of the two systems. -/
  isRelativeOrientation : ∃ s₀ s₁ : ι → ι → M → ℝ,
    ComplementaryLemmas.IsRelativeOrientation I Y₀.carrier (Y₀.tube η₀ κ₀)
      (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁) twist.O s₀ ∧
    ComplementaryLemmas.IsRelativeOrientation I Y₁.carrier (Y₁.tube η₁ κ₁)
      (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁) twist.O s₁ ∧
    ∀ i j, ∀ x ∈ Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁ ∩ twist.O i ∩ twist.O j,
      twist.s i j x = s₀ i j x * s₁ i j x
  /-- The chart of `L` trivialising it at each generator. -/
  chart : criticalPoints I (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁)
    (perturbation - Y₁.tubeMorseFunction pole₁) → ι
  /-- Each generator lies in its chart. -/
  mem_chart : ∀ p, (p : M) ∈ twist.O (chart p)
  /-- The matrix `⟨m₁ p, q⟩` of the Morse differential. -/
  μ₁ : criticalPoints I (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁)
      (perturbation - Y₁.tubeMorseFunction pole₁) →
    criticalPoints I (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁)
      (perturbation - Y₁.tubeMorseFunction pole₁) →₀ ℤ
  /-- `⟨m₁ p, q⟩` counts `∇F`-flow lines, each with its induced sign times the transport of `L`
  along it (index up by one), and is `0` otherwise. -/
  isMorseDifferential : IsTwistedMorseDifferential I metric _ _ orientation twist chart μ₁
  /-- `m₁ ∘ m₁ = 0`: `Σ_q ⟨m₁ p, q⟩⟨m₁ q, r⟩ = 0`. -/
  μ₁_comp_μ₁ : ∀ p r, ((μ₁ p).sum fun q c => c * μ₁ q r) = 0

end SubmanifoldWithDefiningFunctions

end Manifold
