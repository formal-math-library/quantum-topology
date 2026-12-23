import Canon.Geometry.Manifold.Analytic.DefiningFunction
import Canon.Geometry.Manifold.CotangentBundle.GeodesicFlow
import Canon.Geometry.Manifold.Symplectic.LagrangianBrane
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set Bundle
open scoped Manifold ContDiff
noncomputable section
universe u

/-- A cutoff profile on `[k, ℓ]`, `k < ℓ`: a smooth increasing `c : ℝ → ℝ`, `c r = r` for `r ≥ ℓ`,
`c r = (k + ℓ)/2` for `r ≤ k`. It is `g_{k,ℓ}` (§6.3) and, on `[log a, log b]`, `d_{a,b}` (§6.2),
whose constant `log √(ab)` is `(log a + log b)/2`.
See more: nadler-zaslow-constructible-fukaya, §6.3, unnumbered construction (preceding Lemma 6.3.3).
Catalogue: rt-con-cutoff-hamiltonian-g-k-flow. -/
structure CutoffProfile (k ℓ : ℝ) where
  /-- The profile `c : ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- The cutoff interval is nondegenerate, `k < ℓ`. -/
  lt : k < ℓ
  /-- The profile is increasing. -/
  monotone : Monotone toFun
  /-- The profile is smooth. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- `c r = r` for `r ≥ ℓ`. -/
  eq_self : ∀ r, ℓ ≤ r → toFun r = r
  /-- `c r = (k + ℓ)/2` for `r ≤ k`. -/
  eq_mid : ∀ r, r ≤ k → toFun r = (k + ℓ) / 2

/-- The radial profile `h_κ(r) = ∫₀ʳ (-1 + √(1 + 4s²κ))/(2s) ds` of §7.3.1. At `s = 0` the
integrand is Lean's `x / 0 = 0`, which is its limit.
See more: nadler-zaslow-constructible-fukaya, §7.3.1, p. 53, unnumbered.
Catalogue: rt-con-rescaled-geodesic-perturbation-flow-h-t-standard-lagrangians. -/
def rescaledGeodesicRadius (κ r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, (-1 + √(1 + 4 * s ^ 2 * κ)) / (2 * s)

/-- The parameters of the perturbation procedure for standard Lagrangians `L_i`, `i ∈ ℤ/(d+1)`, of
defining functions `m_i`: a dilation profile on `[log a_i, log b_i]`, `0 < a_i < b_i < η_i`, with
time `s_i < 1` (the dilation factor `σ_i = 1 - s_i` is positive), a cutoff profile on `[k_i, ℓ_i]`,
`0 < k_i`, a level `η_i` (`Ũ_i = {m_i > η_i}`), and a geodesic time `δ_i`.
See more: nadler-zaslow-constructible-fukaya, §6.4, p. 42-44, unnumbered. -/
structure ComplementaryLemmas.PerturbationParameters (d : ℕ) where
  /-- The lower dilation thresholds `a_i`. -/
  a : ZMod (d + 1) → ℝ
  /-- The upper dilation thresholds `b_i`. -/
  b : ZMod (d + 1) → ℝ
  /-- The inner cutoff radii `k_i`. -/
  k : ZMod (d + 1) → ℝ
  /-- The outer cutoff radii `ℓ_i`. -/
  ℓ : ZMod (d + 1) → ℝ
  /-- The dilation times `s_i` (`σ_i = 1 - s_i`). -/
  s : ZMod (d + 1) → ℝ
  /-- The levels `η_i` (`Ũ_i = {m_i > η_i}`). -/
  η : ZMod (d + 1) → ℝ
  /-- The geodesic times `δ_i`. -/
  δ : ZMod (d + 1) → ℝ
  /-- The dilation profile `d_{a_i,b_i}` on `[log a_i, log b_i]`. -/
  dilation : ∀ i, CutoffProfile (Real.log (a i)) (Real.log (b i))
  /-- The cutoff profile `g_{k_i,ℓ_i}` on `[k_i, ℓ_i]`. -/
  cutoff : ∀ i, CutoffProfile (k i) (ℓ i)
  /-- `0 < a_i`. -/
  a_pos : ∀ i, 0 < a i
  /-- `a_i < b_i` (with `a_pos`, the source's `0 < a_i < b_i`). -/
  a_lt_b : ∀ i, a i < b i
  /-- `b_i < η_i`. -/
  b_lt_η : ∀ i, b i < η i
  /-- `0 < k_i`. -/
  k_pos : ∀ i, 0 < k i
  /-- `σ_i = 1 - s_i` is positive. -/
  s_lt_one : ∀ i, s i < 1

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type*} [TopologicalSpace HY]
  (IY : ModelWithCorners ℝ EY HY) {Y : Type u} [TopologicalSpace Y] [ChartedSpace HY Y]

/-- The standard Lagrangian `L_{Y,m} = T*_Y X + Γ_{d log m} ⊆ T*X` of `j : Y → X` and `m`, a
defining function for `∂Y = Ȳ \ Y`: the covectors `(x, ξ)` with `m x > 0` and
`ξ - d(log m)_x ∈ T*_Y X`. Over `m = 0`, where `log m` is singular, it is empty. For `Y` open it
is the graph `Γ_{d log m}` over `Y`.
See more: nadler-zaslow-constructible-fukaya, §7, unnumbered (introduced just before Theorem 7.0.3).
Catalogue: rt-def-standard-lagrangian-associated-arbitrary-submanifold. -/
def standardLagrangian (j : Y → M) (m : M → ℝ) : Set (CotangentBundle I M) :=
  {p | 0 < m p.proj ∧ let ξ : E →L[ℝ] ℝ := p.2
    let dlog : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) (fun x => Real.log (m x)) p.proj
    (⟨p.proj, ξ - dlog⟩ : CotangentBundle I M) ∈ conormalBundle I IY j}

/-- A standard brane `L_{Y,m,𝓛_Y}`: `j : Y ↪ X` a submanifold, `m` a defining function for `∂Y`,
smooth where it is positive (so `d log m` is the true differential on `Y`), a Lagrangian brane with
the image `L_{Y,m}`, and a local system `𝓛_Y` on `Y`, which determines the flat bundle
`π*(𝓛_Y ⊗ or_X ⊗ or_Y⁻¹)` on `L`.
In the source all sets and functions belong to a fixed analytic-geometric category; then `L_{Y,m}`
is closed. Here no such category is fixed and closedness is a condition: a continuous `m` that
oscillates near `∂Y` can have a standard Lagrangian that is not closed. The source takes the
canonical brane structure of `L_{Y,m}`; here the brane structure is any one.
See more: nadler-zaslow-constructible-fukaya, §7.3, unnumbered.
Catalogue: rt-def-standard-lagrangian-brane. -/
structure StandardBrane [FiniteDimensional ℝ E] [IsManifold I ∞ M] (k : Type u) [Field k]
    (j : Y → M) (m : M → ℝ) {n : ℕ} (b : ComplementaryLemmas.BraneBackground I M n) {HL : Type*}
    [TopologicalSpace HL] (IL : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) HL) (L : Type*)
    [TopologicalSpace L] [ChartedSpace HL L] [IsManifold IL ∞ L] extends
    ComplementaryLemmas.LagrangianBrane b IL L where
  /-- `j : Y → X` is a smooth embedding (`Y` a submanifold of `X`). -/
  isSmoothEmbedding_j : IsSmoothEmbedding IY I ∞ j
  /-- `m` is a defining function for `∂Y = Ȳ \ Y`: it is continuous, `m ≥ 0`, and its zero set is
  `∂Y`. So `log m` tends to `-∞` at `∂Y`. -/
  isDefiningFunction : IsDefiningFunction (closure (range j) \ range j) m
  /-- `m` is smooth on `{m > 0}`, so `log m` is smooth there and `d log m` is not a junk `0`. -/
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ m {x | 0 < m x}
  /-- The image of the brane is the standard Lagrangian `L_{Y,m}`. -/
  range_eq : range toFun = standardLagrangian I IY j m
  /-- The local system `𝓛_Y` on `Y`. -/
  localSystem : TopCat.LocalSystem k (TopCat.of Y)

variable {I} (g : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ))

/-- The cutoff Hamiltonian `G_{k,ℓ}(x, ξ) = g_{k,ℓ}(|ξ|)` on `T*X`.
See more: nadler-zaslow-constructible-fukaya, §6.3, unnumbered construction (preceding Lemma 6.3.3).
Catalogue: rt-con-cutoff-hamiltonian-g-k-flow. -/
def cutoffHamiltonian {k ℓ : ℝ} (c : CutoffProfile k ℓ) (p : CotangentBundle I M) : ℝ :=
  c.toFun (CotangentSpace.covectorNorm (g p.proj) p.2)

/-- The flow `φ_{G_{k,ℓ},t} = γ_{g'_{k,ℓ}(|ξ|) t}` of the cutoff Hamiltonian, for `γ` the
normalized geodesic flow (which preserves `|ξ|`).
See more: nadler-zaslow-constructible-fukaya, §6.3, unnumbered construction (preceding Lemma 6.3.3).
Catalogue: rt-con-cutoff-hamiltonian-g-k-flow. -/
def cutoffFlow {k ℓ : ℝ} (c : CutoffProfile k ℓ) (γ : ℝ → CotangentBundle I M → CotangentBundle I M)
    (t : ℝ) (p : CotangentBundle I M) : CotangentBundle I M :=
  γ (deriv c.toFun (CotangentSpace.covectorNorm (g p.proj) p.2) * t) p

/-- The truncated graph `Z(x) = b(|d log m_x|) d log m_x`, `b = 1 - c.bump` (`1` below `r₀`, `0`
above `r₁`); it is `0` where `m = 0` (there `b = 0` near, and Lean's derivative is `0`).
See more: nadler-zaslow-constructible-fukaya, §7.3.1, unnumbered.
Catalogue: rt-con-rescaled-geodesic-perturbation-flow-h-t-standard-lagrangians. -/
def truncatedLogGraph (c : ConicalCutoff) (m : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  let ξ : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) (fun y => Real.log (m y)) x
  (1 - c.bump (CotangentSpace.covectorNorm (g x) ξ)) • ξ

/-- The Hamiltonian `H(x, ξ) = h_κ(|ξ - Z(x)|)` of §7.3.1.
See more: nadler-zaslow-constructible-fukaya, §7.3.1, unnumbered.
Catalogue: rt-con-rescaled-geodesic-perturbation-flow-h-t-standard-lagrangians. -/
def rescaledGeodesicHamiltonian (c : ConicalCutoff) (κ : ℝ) (m : M → ℝ)
    (p : CotangentBundle I M) : ℝ :=
  rescaledGeodesicRadius κ (CotangentSpace.covectorNorm (g p.proj)
    ((p.2 : E →L[ℝ] ℝ) - (truncatedLogGraph g c m p.proj : E →L[ℝ] ℝ)))

/-- The rescaled geodesic flow `φ_{H,t}`, the time `t` map of the Hamiltonian flow of
`H(x, ξ) = h_κ(|ξ - Z(x)|)`, as a relation (`ComplementaryLemmas.hamiltonianFlow`). Where the one-form `Z`
is closed, the translation `τ_Z` by `Z` in the fibres preserves the symplectic form, and `φ_{H,t}`
is `τ_Z ∘ φ ∘ τ_{-Z}` for the flow `φ` of `h_κ(|ξ|)`, a reparametrized geodesic flow. The source
says this of every `Z`; but `Z` is not closed in general, where `b` is not constant, and there the
two maps differ. The definition is the Hamiltonian flow.
See more: nadler-zaslow-constructible-fukaya, §7.3.1, p. 53, unnumbered.
Catalogue: rt-con-rescaled-geodesic-perturbation-flow-h-t-standard-lagrangians. -/
def rescaledGeodesicFlow [IsManifold I ∞ M] (c : ConicalCutoff) (κ : ℝ) (m : M → ℝ) (t : ℝ) :
    SetRel (CotangentBundle I M) (CotangentBundle I M) :=
  ComplementaryLemmas.hamiltonianFlow I (rescaledGeodesicHamiltonian g c κ m) t

/-- The variable dilation potential: `D_{a,b} = -d_{a,b}(log m)` where `m ≠ 0`, `-log √(ab)` where
`m = 0` (`d_{a,b}` a profile on `[log a, log b]`); the Hamiltonian on `T*X` is `D ∘ π`.
See more: nadler-zaslow-constructible-fukaya, §6.2, p. 39-40, unnumbered.
Catalogue: rt-con-variable-dilation-hamiltonian-flow-standard-lagrangian. -/
def variableDilationPotential {a b : ℝ} (c : CutoffProfile (Real.log a) (Real.log b))
    (m : M → ℝ) (x : M) : ℝ :=
  if m x = 0 then -((Real.log a + Real.log b) / 2) else -c.toFun (Real.log (m x))

/-- The variable dilation flow `φ_{D_{a,b},t}(x, ξ) = (x, ξ + t dD_{a,b}(x))`, as the source writes
it. With the sign of Hamilton's equations in `ComplementaryLemmas.hamiltonianFlow` it is the Hamiltonian
flow of `-D_{a,b} ∘ π`.
See more: nadler-zaslow-constructible-fukaya, §6.2, p. 39-40, unnumbered.
Catalogue: rt-con-variable-dilation-hamiltonian-flow-standard-lagrangian. -/
def variableDilationFlow {a b : ℝ} (c : CutoffProfile (Real.log a) (Real.log b)) (m : M → ℝ)
    (t : ℝ) (p : CotangentBundle I M) : CotangentBundle I M :=
  let ξ : E →L[ℝ] ℝ := p.2
  let dD : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) (variableDilationPotential c m) p.proj
  ⟨p.proj, ξ + t • dD⟩

/-- The perturbed standard Lagrangian `L̃_i = φ_{G_{k_i,ℓ_i},δ_i}(φ_{D_{a_i,b_i},s_i}(L_i))`,
`L_i = Γ_{d log m_i}` over `U_i = {m_i > 0}`: variable dilation, then geodesic separation.
See more: nadler-zaslow-constructible-fukaya, §6.4, unnumbered (the perturbation procedure).
Catalogue: rt-con-perturbation-collection-standard-lagrangians-good-position. -/
def perturbedStandardLagrangian {d : ℕ} (P : ComplementaryLemmas.PerturbationParameters d)
    (m : ZMod (d + 1) → M → ℝ) (γ : ℝ → CotangentBundle I M → CotangentBundle I M)
    (i : ZMod (d + 1)) : Set (CotangentBundle I M) :=
  cutoffFlow g (P.cutoff i) γ (P.δ i) ''
    (variableDilationFlow (P.dilation i) (m i) (P.s i) '' standardLagrangian I I id (m i))

/-- Parameters that put the standard Lagrangians `L_i = Γ_{d log m_i}`, `i ∈ ℤ/(d+1)`, into good
position, for the metric `g` with normalized geodesic flow `γ`. The geodesic times `δ` lie in a
fringed set `R` which is made for these Lagrangians: for all times `δ'` in `R` the Lagrangians,
moved by `γ` for the times `δ'_i`, have no common point at infinity. The perturbed Lagrangians
`L̃_i` meet each other only in the parts `Γ̃_i` over `Ũ_i = {m_i > η_i}`, where they are the dilated
graphs `σ_i L_i`, and in covectors shorter than `h`. Of the source's conclusions about the `L̃_i`
only these on pairs are recorded, not those on the conical Lagrangians `Λ_i`, nor that the pairs
`(Ũ_i, Γ̃_i)` form a transverse collection (Proposition 6.4.1 (2), (3)).
See more: nadler-zaslow-constructible-fukaya, §6.4, p. 42-45, unnumbered (the perturbation procedure).
Catalogue: rt-con-perturbation-collection-standard-lagrangians-good-position. -/
structure GoodPositionData [IsManifold I ∞ M] {d : ℕ}
    (γ : ℝ → CotangentBundle I M → CotangentBundle I M) (m : ZMod (d + 1) → M → ℝ) extends
    ComplementaryLemmas.PerturbationParameters d where
  /-- `g` is a Riemannian metric and `γ` its normalized geodesic flow. -/
  isNormalizedGeodesicFlow : ComplementaryLemmas.IsNormalizedGeodesicFlow g γ
  /-- `m_i` is a defining function of the complement of `U_i = {m_i > 0}`. -/
  isDefiningFunction : ∀ i, IsDefiningFunction (m i ⁻¹' {0}) (m i)
  /-- `m_i` is smooth on `U_i`. -/
  contMDiffOn : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (m i) {x | 0 < m i x}
  /-- The set `R` of admissible geodesic times. -/
  R : Set (Fin (d + 1) → ℝ)
  /-- `R` is a fringed set. -/
  isFringedSet : IsFringedSet d R
  /-- Geodesic times in `R` separate the Lagrangians at infinity. -/
  separates : ∀ δ' : ZMod (d + 1) → ℝ, δ' ∈ R → ∀ i j, i ≠ j →
    Disjoint
      (γ (δ' i) '' ComplementaryLemmas.boundaryAtInfinity isNormalizedGeodesicFlow.isRiemannianMetric
        (standardLagrangian I I id (m i)))
      (γ (δ' j) '' ComplementaryLemmas.boundaryAtInfinity isNormalizedGeodesicFlow.isRiemannianMetric
        (standardLagrangian I I id (m j)))
  /-- The geodesic times lie in `R`. -/
  δ_mem : δ ∈ R
  /-- The bound `h` for the lengths of the intersections. -/
  h : ℝ
  /-- `0 < h`. -/
  h_pos : 0 < h
  /-- `h < k_i`. -/
  h_lt_k : ∀ i, h < k i
  /-- Over `m_i ≥ η_i` the dilated graph `σ_i L_i` is shorter than `k_i`. -/
  length_lt_k : ∀ i x, η i ≤ m i x → CotangentSpace.covectorNorm (g x)
    ((1 - s i) • (mfderiv I 𝓘(ℝ, ℝ) (fun y => Real.log (m i y)) x : E →L[ℝ] ℝ)) < k i
  /-- `L̃_i ∩ L̃_j = Γ̃_i ∩ Γ̃_j ⊆ {|ξ| < h}` for `i ≠ j`. -/
  inter_subset : ∀ i j, i ≠ j →
    perturbedStandardLagrangian g toPerturbationParameters m γ i ∩
      perturbedStandardLagrangian g toPerturbationParameters m γ j ⊆
        {p | η i < m i p.proj ∧ η j < m j p.proj ∧ CotangentSpace.covectorNorm (g p.proj) p.2 < h}

/-- The three-step perturbation of `L_{Y,m}` (§7.3.1): a variable dilation `(c₁, s₁)`, the
rescaled geodesic flow `(b, κ, δ)`, and the third step, a further variable dilation `(c₂, s₂)`. All
three are Hamiltonian flows, so they carry Lagrangians to Lagrangians. The flow of the second step
need not be complete; the points of the dilated Lagrangian whose solution ends before the time `δ`
are left out.
See more: nadler-zaslow-constructible-fukaya, §7.3.1, p. 54, prose (unnumbered).
Catalogue: rt-con-third-perturbation-step-multiple-standard-lagrangians. -/
def threeStepPerturbation [IsManifold I ∞ M] (j : Y → M) (m : M → ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (c₁ : CutoffProfile (Real.log a₁) (Real.log b₁)) (s₁ : ℝ) (b : ConicalCutoff) (κ δ : ℝ)
    (c₂ : CutoffProfile (Real.log a₂) (Real.log b₂)) (s₂ : ℝ) : Set (CotangentBundle I M) :=
  variableDilationFlow c₂ m s₂ '' (rescaledGeodesicFlow g b κ m δ).image
    (variableDilationFlow c₁ m s₁ '' standardLagrangian I IY j m)

/-- A perturbation of a Lagrangian brane `B ⊆ T*X`: branes `L_t`, `t ∈ ℝ`, with `L_0 = B`, that form
a smooth family, and a radius `r > 0` such that `(t, |ξ|)` is a proper submersion from the part of
the family in `{|ξ| > r}` to `ℝ × (r, ∞)`. The family is smooth when its members are embeddings of
one manifold `L` that form a smooth embedding `ℝ × L → T*X × ℝ`, `(t, y) ↦ (point of L_t, t)`, and
when the gradings and relative pin structures vary continuously. Over a compact `X` the members of a
family of closed submanifolds with the condition at infinity are all diffeomorphic, so one manifold
`L` is enough.
See more: nadler-zaslow-constructible-fukaya, §5.4.3, p. 36, unnumbered.
Catalogue: rt-def-perturbation-brane. -/
structure BranePerturbation [FiniteDimensional ℝ E] [IsManifold I ∞ M] {n : ℕ}
    {b : ComplementaryLemmas.BraneBackground I M n} {HL : Type*} [TopologicalSpace HL]
    {IL : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) HL} {L : Type*} [TopologicalSpace L]
    [ChartedSpace HL L] [IsManifold IL ∞ L] (B : ComplementaryLemmas.LagrangianBrane b IL L) where
  /-- `g` is a Riemannian metric. -/
  isRiemannianMetric : ComplementaryLemmas.IsRiemannianMetric g
  /-- The branes `L_t`. -/
  member : ℝ → ComplementaryLemmas.LagrangianBrane b IL L
  /-- The family starts at the given brane: `L_0 = B`. -/
  member_zero : member 0 = B
  /-- The family is smoothly embedded in `T*X × ℝ`. -/
  isSmoothEmbedding : IsSmoothEmbedding (𝓘(ℝ, ℝ).prod IL)
    ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × L => ((member q.1).toFun q.2, q.1)
  /-- The gradings vary continuously. -/
  continuous_grading : Continuous fun q : ℝ × L => (member q.1).brane.grading.toFun q.2
  /-- The relative pin structures vary continuously. -/
  pin : ComplementaryLemmas.RelativePinFamily IL b.cocycle fun t => (member t).toFun
  /-- The family of pin structures consists of those of the members. -/
  restrict_pin : ∀ t, pin.restrict t = (member t).brane.pin
  /-- The radius `r` beyond which the family is controlled. -/
  r : ℝ
  /-- `0 < r`. -/
  r_pos : 0 < r
  /-- `(t, |ξ|) : {|ξ| > r} → ℝ × (r, ∞)` is proper. -/
  isProperMap : IsProperMap fun q : {q : ℝ × L // r < CotangentSpace.covectorNorm
      (g ((member q.1).toFun q.2).proj) ((member q.1).toFun q.2).2} =>
    (q.1.1, (⟨_, q.2⟩ : Ioi r))
  /-- `(t, |ξ|)` is a submersion at every point with `|ξ| > r`. -/
  surjective_mfderiv : ∀ q : ℝ × L, r < CotangentSpace.covectorNorm
      (g ((member q.1).toFun q.2).proj) ((member q.1).toFun q.2).2 →
    Function.Surjective (mfderiv (𝓘(ℝ, ℝ).prod IL) 𝓘(ℝ, ℝ × ℝ) (fun q' : ℝ × L => (q'.1,
      CotangentSpace.covectorNorm (g ((member q'.1).toFun q'.2).proj)
        ((member q'.1).toFun q'.2).2)) q)

end Manifold
