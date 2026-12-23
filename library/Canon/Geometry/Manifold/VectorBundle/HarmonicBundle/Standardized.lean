import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Topology.UniformSpace.UniformConvergence

open Bundle Filter Set Topology
open scoped Manifold ContDiff

namespace Manifold

section Fiberwise

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  (IP : ModelWithCorners ℝ EP HP) [TopologicalSpace P] [ChartedSpace HP P]
  {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  (IQ : ModelWithCorners ℝ EQ HQ) [TopologicalSpace Q] [ChartedSpace HQ Q]
  {B : Type*} [TopologicalSpace B]

/-- A family `G(·, s) : P → Q` of maps of manifolds, parametrised by a point `s` of a topological
space `B`, is `C^∞` in the fibre variable over `U ⊆ B`: `G` is jointly continuous on `P × U`, each
`G(·, s)` with `s ∈ U` is `C^∞`, and every iterated derivative of `G(·, s')` at `y'`, read in the
charts at `y` and `G(y, s)`, is jointly continuous in `(y', s')` at `(y, s)`. No smoothness in `s`
is asked: `B` may be a singular or nonreduced base, as in the source.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, pp. 119–120, prose (construction and definition of a standardized sequence of
diffeomorphisms).
Catalogue: rt-def-standardized-sequence-diffeomorphisms. -/
def FiberwiseContMDiffOn (G : P × B → Q) (U : Set B) : Prop :=
  ContinuousOn G (univ ×ˢ U) ∧ (∀ s ∈ U, ContMDiff IP IQ ∞ fun y ↦ G (y, s)) ∧
    ∀ (k : ℕ) (y : P), ∀ s ∈ U, ContinuousWithinAt
      (fun q : P × B ↦ iteratedFDerivWithin ℝ k
        (extChartAt IQ (G (y, s)) ∘ (fun z ↦ G (z, q.2)) ∘ (extChartAt IP y).symm) (range IP)
        (extChartAt IP y q.1))
      (univ ×ˢ U) (y, s)

end Fiberwise

variable {EF HF F : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
  (IF : ModelWithCorners ℝ EF HF) [TopologicalSpace F] [ChartedSpace HF F]
  {B : Type*} [TopologicalSpace B]
  {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) [TopologicalSpace M] [ChartedSpace HM M]

/-- A sequence of self-maps `g_i` of a manifold converges to the identity in the `C^∞` topology:
around every point `x` there is an open set `U` in the chart at `x` which `g_i` eventually maps into
that chart, on which `g_i` is eventually `C^∞`, and on which every derivative of `g_i`, read in the
chart at `x`, converges uniformly to the matching derivative of the identity. The smoothness is
required: where `g_i` is not differentiable, `iteratedFDerivWithin` is the junk value `0`, which is
also the identity's `k`-th derivative for `k ≥ 2`, so without it a `C^1` sequence that is not `C^2`
could pass.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, p. 120, prose (construction and definition of a standardized sequence of
diffeomorphisms).
Catalogue: rt-def-standardized-sequence-diffeomorphisms. -/
def TendstoIdCInfty (g : ℕ → F → F) : Prop :=
  ∀ x : F, ∃ U : Set F, IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt HF x).source ∧
    (∀ᶠ i in atTop, MapsTo (g i) U (chartAt HF x).source) ∧
    (∀ᶠ i in atTop, ContMDiffOn IF IF ∞ (g i) U) ∧
    ∀ k : ℕ, TendstoUniformlyOn
      (fun i ↦ iteratedFDerivWithin ℝ k (extChartAt IF x ∘ g i ∘ (extChartAt IF x).symm)
        (range IF))
      (iteratedFDerivWithin ℝ k (extChartAt IF x ∘ (extChartAt IF x).symm) (range IF)) atTop
      (extChartAt IF x '' U)

/-- A trivialization of a family `X → S` near `t ∈ S`, normalised at `t`. The base `S` is a bare
topological space `B`, and the family is a set `X ⊆ M × B` whose fibres `X_s = {x | (x, s) ∈ X}`
lie in the ambient manifold `M` (Simpson's embedding `X ⊆ ℙ^N × S`). Over an open neighbourhood
`U` of `t`, each `Φ(·, s) : X_t^∞ → M` is a diffeomorphism onto `X_s`: it is `C^∞`, lands in `X_s`,
and has the inverse `Φ⁻¹(·, s)`, `C^∞` on `X_s`. All iterated fibre derivatives of `Φ` are jointly
continuous on `X_t^∞ × U` (`FiberwiseContMDiffOn`), and `Φ(y, t) = ι y`, where `ι : X_t^∞ → M`
identifies the model fibre `F` with `X_t`. Simpson's construction from holomorphic charts and
partitions of unity produces one.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, pp. 119–120, prose (construction and definition of a standardized sequence of
diffeomorphisms).
Catalogue: rt-def-standardized-sequence-diffeomorphisms. -/
structure FamilyTrivializationAt (X : Set (M × B)) (ι : F → M) (t : B) where
  /-- The trivialization `Φ : X_t × U → M`. -/
  toFun : F × B → M
  /-- Its inverse on the fibres, `(x, s) ↦ Φ(·, s)⁻¹ x` for `x ∈ X_s`. -/
  invFun : M × B → F
  /-- The neighbourhood `U` of `t`. -/
  baseSet : Set B
  isOpen_baseSet : IsOpen baseSet
  mem_baseSet : t ∈ baseSet
  /-- Each `Φ(·, s)` is `C^∞`, with all fibre derivatives jointly continuous on `F × U`. -/
  fiberwiseContMDiffOn_toFun : FiberwiseContMDiffOn IF IM toFun baseSet
  /-- Each `Φ(·, s)⁻¹` is `C^∞` on the fibre `X_s`. -/
  contMDiffOn_invFun : ∀ s ∈ baseSet,
    ContMDiffOn IM IF ∞ (fun x ↦ invFun (x, s)) {x | (x, s) ∈ X}
  /-- `Φ(·, s)` maps into the fibre `X_s`. -/
  mem_toFun : ∀ y : F, ∀ s ∈ baseSet, (toFun (y, s), s) ∈ X
  invFun_toFun : ∀ y : F, ∀ s ∈ baseSet, invFun (toFun (y, s), s) = y
  /-- `Φ(·, s)` maps onto the fibre `X_s`. -/
  toFun_invFun : ∀ p ∈ X, p.2 ∈ baseSet → toFun (invFun p, p.2) = p.1
  /-- `Φ(·, t)` is the given identification `ι` of `X_t^∞` with the fibre over `t`. -/
  toFun_base : ∀ y : F, toFun (y, t) = ι y

variable {IF IM}

/-- The sequence `Υ_i : X_t^∞ → X_{s(i)}^∞` is standardized with respect to the trivialization `Φ`:
there are diffeomorphisms `g_i` of `X_t^∞` with `g_i → 1` in `C^∞` and `Υ_i = Φ(g_i(·), s(i))`
for `i ≫ 0`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, p. 120, prose (construction and definition of a standardized sequence of
diffeomorphisms).
Catalogue: rt-def-standardized-sequence-diffeomorphisms. -/
def FamilyTrivializationAt.IsStandardizedSeq {X : Set (M × B)} {ι : F → M} {t : B}
    (Φ : FamilyTrivializationAt IF IM X ι t) (s : ℕ → B) (Υ : ℕ → F → M) : Prop :=
  ∃ g : ℕ → F ≃ₘ⟮IF, IF⟯ F, TendstoIdCInfty IF (fun i ↦ g i) ∧
    ∀ᶠ i in atTop, ∀ y : F, Υ i y = Φ.toFun (g i y, s i)

variable (IF IM)

/-- A standardized sequence of diffeomorphisms `Υ_i : X_t^∞ ≅ X_{s(i)}^∞` for the family
`X ⊆ M × B` over the topological space `B` and the sequence `s(i) → t`: `s(i)` converges to `t`,
and for some trivialization `Φ` of the family near `t`, `Φ(·, s(i))⁻¹ ∘ Υ_i → 1` in every `C^k`
norm.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, pp. 119–120, prose (construction and definition of a standardized sequence of
diffeomorphisms).
Catalogue: rt-def-standardized-sequence-diffeomorphisms. -/
def IsStandardizedSeq (X : Set (M × B)) (ι : F → M) (s : ℕ → B) (t : B) (Υ : ℕ → F → M) :
    Prop :=
  Tendsto s atTop (𝓝 t) ∧
    ∃ Φ : FamilyTrivializationAt IF IM X ι t, Φ.IsStandardizedSeq s Υ

variable {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] (V : M → Type*)
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F₀ V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F₀ V] [VectorBundle ℝ F₀ V]
  [ContMDiffVectorBundle ∞ F₀ V IM]

/-- A lift of the trivialization `Φ` to the bundles `V_s = V|_{X_s}`, restrictions of a `C^∞`
vector bundle `V` on the ambient manifold `M`. It is a family of linear maps
`V_t|_y → V|_{Φ(y, s)}`, bijective for `s ∈ U`, which is `C^∞` on each `V_t × {s}` as a map of
total spaces `V_t × B → V`, has all fibre derivatives jointly continuous on `V_t × U`
(`FiberwiseContMDiffOn`), and is the identity over `t`. Here `V_t = ι *ᵖ V`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, p. 121, prose (construction and definition of a standardized sequence of bundle
isomorphisms).
Catalogue: rt-def-standardized-sequence-bundle-isomorphisms. -/
structure BundleFamilyTrivializationAt {X : Set (M × B)} {ι : C^∞⟮IF, F; IM, M⟯} {t : B}
    (Φ : FamilyTrivializationAt IF IM X ι t) where
  /-- The fibrewise linear maps `V_t|_y → V|_{Φ(y, s)}`. -/
  linearMap : ∀ (y : F) (s : B), V (ι y) →ₗ[ℝ] V (Φ.toFun (y, s))
  bijective : ∀ y : F, ∀ s ∈ Φ.baseSet, Function.Bijective (linearMap y s)
  /-- `C^∞` on each `V_t × {s}`, with all fibre derivatives jointly continuous on `V_t × U`. -/
  fiberwiseContMDiffOn : FiberwiseContMDiffOn (IF.prod 𝓘(ℝ, F₀)) (IM.prod 𝓘(ℝ, F₀))
    (fun p : TotalSpace F₀ (ι *ᵖ V) × B ↦
      TotalSpace.mk' F₀ (Φ.toFun (p.1.proj, p.2)) (linearMap p.1.proj p.2 p.1.2))
    Φ.baseSet
  /-- Over `t` the lift is the identity of `V_t`. -/
  base : ∀ v : TotalSpace F₀ (ι *ᵖ V),
    TotalSpace.mk' F₀ (Φ.toFun (v.proj, t)) (linearMap v.proj t v.2) = Pullback.lift ι v

variable {IF IM V}

/-- The map of total spaces `Ψ : V_t × S → V` of a lift of a trivialization.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, p. 121, prose (construction and definition of a standardized sequence of bundle
isomorphisms).
Catalogue: rt-def-standardized-sequence-bundle-isomorphisms. -/
noncomputable def BundleFamilyTrivializationAt.toFun {X : Set (M × B)} {ι : C^∞⟮IF, F; IM, M⟯}
    {t : B} {Φ : FamilyTrivializationAt IF IM X ι t}
    (Ψ : BundleFamilyTrivializationAt IF IM V (F₀ := F₀) Φ) :
    TotalSpace F₀ (ι *ᵖ V) × B → TotalSpace F₀ V :=
  fun p ↦ TotalSpace.mk' F₀ (Φ.toFun (p.1.proj, p.2)) (Ψ.linearMap p.1.proj p.2 p.1.2)

variable (IF IM V)

/-- A standardized sequence of bundle isomorphisms `ψ_i : V_t|_y ≅ V|_{Υ_i(y)}` over the maps
`Υ_i : X_t^∞ → X_{s(i)}^∞`. We need `s(i) → t` and a trivialization `Φ` of the family near `t`
with a lift `Ψ` to `V`, such that `Υ_i` is standardized for `Φ` and, for some self-maps
`h_i → 1` (in `C^∞`) of the total space of `V_t`, `ψ_i = Ψ(h_i(·), s(i))` for `i ≫ 0`. As
`TendstoIdCInfty` makes `h_i` eventually `C^∞` near each point, and `Ψ(·, s(i))` is `C^∞`, the
map `(y, v) ↦ ψ_i(y) v` of total spaces is then `C^∞` near each point for `i ≫ 0`, so a `ψ` that
is not `C^∞` is not standardized.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, p. 121, prose (construction and definition of a standardized sequence of bundle
isomorphisms).
Catalogue: rt-def-standardized-sequence-bundle-isomorphisms. -/
def IsStandardizedBundleSeq (X : Set (M × B)) (ι : C^∞⟮IF, F; IM, M⟯) (s : ℕ → B) (t : B)
    (Υ : ℕ → F → M) (ψ : ∀ (i : ℕ) (y : F), V (ι y) ≃ₗ[ℝ] V (Υ i y)) : Prop :=
  Tendsto s atTop (𝓝 t) ∧
    ∃ (Φ : FamilyTrivializationAt IF IM X ι t)
      (Ψ : BundleFamilyTrivializationAt IF IM V (F₀ := F₀) Φ), Φ.IsStandardizedSeq s Υ ∧
      ∃ h : ℕ → TotalSpace F₀ (ι *ᵖ V) → TotalSpace F₀ (ι *ᵖ V),
        TendstoIdCInfty (IF.prod 𝓘(ℝ, F₀)) h ∧ ∀ᶠ i in atTop, ∀ v : TotalSpace F₀ (ι *ᵖ V),
          TotalSpace.mk' F₀ (Υ i v.proj) (ψ i v.proj v.2) = Ψ.toFun (h i v, s i)

end Manifold
