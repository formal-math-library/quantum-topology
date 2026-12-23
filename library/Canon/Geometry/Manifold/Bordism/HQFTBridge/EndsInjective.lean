import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Back
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open Set Topology Function Manifold Filter
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Bordism.HQFTBridge

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E'' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E'' G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {k : WithTop ℕ∞} {f : M → N} {x : M}

/-- THE GENERAL FACT, with a given complement: let `f : M → N` be a map between `C^k` manifolds
with corners (`k ≠ 0`; any field, any models, boundary allowed in the source and in the target,
no finite dimension) that is an immersion at `x` in Mathlib's sense with complement `F`. Then the
derivative `mfderiv I J f x` is injective. Proof: in the immersion's charts `φ`, `ψ` the map reads
`u ↦ e (u, 0)`, so near `x` the map `(fst ∘ e⁻¹) ∘ (ψ read in the model) ∘ f` is `φ` read in the
model; by the chain rule the derivative of `f` followed by a linear map is the derivative of the
chart `φ`, which is invertible. Hypotheses: `k ≠ 0` and the two manifold structures of order `k`
(so that the charts of the maximal atlas are differentiable). The one
lemma that makes the way back total.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem injective_mfderiv_of_isImmersionAtOfComplement [IsManifold I k M] [IsManifold J k N]
    (hk : k ≠ 0) (h : IsImmersionAtOfComplement F I J k f x) :
    Injective (mfderiv I J f x) := by
  set φ := h.domChart with hφdef
  set ψ := h.codChart with hψdef
  have hxφ : x ∈ φ.source := h.mem_domChart_source
  have hfxψ : f x ∈ ψ.source := h.mem_codChart_source
  set L : E'' →L[𝕜] E :=
    (ContinuousLinearMap.fst 𝕜 E F).comp (h.equiv.symm : E'' →L[𝕜] E × F) with hL
  have heq : (L ∘ ψ.extend J) ∘ f =ᶠ[𝓝 x] φ.extend I := by
    filter_upwards [φ.open_source.mem_nhds hxφ] with y hy
    have hy' : y ∈ (φ.extend I).source := by rwa [φ.extend_source]
    have hw := h.writtenInCharts ((φ.extend I).map_source hy')
    simp only [Function.comp_apply] at hw
    rw [(φ.extend I).left_inv hy'] at hw
    show (h.equiv.symm (ψ.extend J (f y))).1 = φ.extend I y
    rw [hw]
    simp
  have hf : MDifferentiableAt I J f x := h.contMDiffAt.mdifferentiableAt hk
  have hψ : MDifferentiableAt J J ψ (f x) :=
    (contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hfxψ).mdifferentiableAt hk
  have hg : MDifferentiableAt J 𝓘(𝕜, E) (L ∘ ψ.extend J) (f x) := by
    rw [ψ.extend_coe]
    exact L.mdifferentiableAt.comp _ (J.mdifferentiableAt.comp _ hψ)
  have hφd : φ.MDifferentiable I I :=
    ⟨fun y hy => ((contMDiffAt_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hy).mdifferentiableAt
        hk).mdifferentiableWithinAt,
      fun z hz => ((contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
        hz).mdifferentiableAt hk).mdifferentiableWithinAt⟩
  have hφx : MDifferentiableAt I I φ x := hφd.mdifferentiableAt hxφ
  have hext : mfderiv I 𝓘(𝕜, E) (φ.extend I) x = mfderiv I I φ x := by
    rw [φ.extend_coe, mfderiv_comp x I.mdifferentiableAt hφx, I.hasMFDerivAt.mfderiv]
    rfl
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : mfderiv I 𝓘(𝕜, E) ((L ∘ ψ.extend J) ∘ f) x v = 0 := by
    rw [mfderiv_comp x hg hf, ContinuousLinearMap.comp_apply, hv, map_zero]
  rw [heq.mfderiv_eq, hext] at h1
  exact hφd.mfderiv_injective hxφ (h1.trans (map_zero _).symm)

/-- THE GENERAL FACT for Mathlib's `IsImmersionAt` (some complement): an immersion at `x` between
`C^k` manifolds with corners, `k ≠ 0`, has injective derivative at `x`. Hypotheses: those of
`injective_mfderiv_of_isImmersionAtOfComplement`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem injective_mfderiv_of_isImmersionAt [IsManifold I k M] [IsManifold J k N] (hk : k ≠ 0)
    (h : IsImmersionAt I J k f x) : Injective (mfderiv I J f x) :=
  injective_mfderiv_of_isImmersionAtOfComplement hk h.isImmersionAtOfComplement_complement

/-- THE GENERAL FACT for Mathlib's `IsImmersion`: a `C^k` immersion, `k ≠ 0`, has injective
derivative at every point. Hypotheses: those of `injective_mfderiv_of_isImmersionAt`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem injective_mfderiv_of_isImmersion [IsManifold I k M] [IsManifold J k N] (hk : k ≠ 0)
    (h : IsImmersion I J k f) (y : M) : Injective (mfderiv I J f y) :=
  injective_mfderiv_of_isImmersionAt hk (h.isImmersionAt y)

/-- THE GENERAL FACT for Mathlib's `IsSmoothEmbedding`: a `C^k` embedding, `k ≠ 0`, has injective
derivative at every point (it is an immersion). Hypotheses: those of
`injective_mfderiv_of_isImmersion`. This is the form in which the ends of the Cobordism
carrier are given.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem injective_mfderiv_of_isSmoothEmbedding [IsManifold I k M] [IsManifold J k N]
    (hk : k ≠ 0) (h : IsSmoothEmbedding I J k f) (y : M) : Injective (mfderiv I J f y) :=
  injective_mfderiv_of_isImmersion hk h.isImmersion y

end General

/-- The ends of every cobordism `C` of the Cobordism carrier have injective derivative at every
point (`EndsInjective C`, the hypothesis of `back`): both ends are `C^∞` smooth embeddings (fields
`isSmoothEmbedding_inclIn | inclOut`), hence have injective derivative by
`injective_mfderiv_of_isSmoothEmbedding`. No hypothesis. Clause (d): the domain of `back` is the
whole carrier.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem endsInjective {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (C : ClosedOrientedManifold.Cobordism Y₀ Y₁) : EndsInjective C :=
  ⟨injective_mfderiv_of_isSmoothEmbedding (by simp) C.isSmoothEmbedding_inclIn,
    injective_mfderiv_of_isSmoothEmbedding (by simp) C.isSmoothEmbedding_inclOut⟩

/-- THE PROPOSITION LEFT OPEN BY THE WAY BACK: every cobordism of the
Cobordism carrier, in every dimension, has ends with injective derivative at every point. It is
proved below (`endsInjectiveEverywhere`). This is what makes `back` total.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def EndsInjectiveEverywhere : Prop :=
  ∀ (n : ℕ) (Y₀ Y₁ : ClosedOrientedManifold.{u} n) (C : ClosedOrientedManifold.Cobordism Y₀ Y₁),
    EndsInjective C

/-- `EndsInjectiveEverywhere` holds: by `endsInjective` on every cobordism. No hypothesis.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem endsInjectiveEverywhere : EndsInjectiveEverywhere.{u} :=
  fun _ _ _ C => endsInjective C

/-- THE MAP BACK ON EVERY COBORDISM: `back`, with its hypothesis
`EndsInjective C` discharged by `endsInjectiveEverywhere`. Data: a cobordism `C : Y₀ → Y₁` of the
Cobordism carrier and a choice of base points `B₀ ⊆ Y₀`, `B₁ ⊆ Y₁`, one in every connected
component (`hB₀`, `hB₁`); nothing else. Gives an HQFT cobordism.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def backAll {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (C : ClosedOrientedManifold.Cobordism Y₀ Y₁)
    (B₀ : Set Y₀) (hB₀ : ∀ m : Y₀, ∃! p, p ∈ B₀ ∧ p ∈ connectedComponent m)
    (B₁ : Set Y₁) (hB₁ : ∀ m : Y₁, ∃! p, p ∈ B₁ ∧ p ∈ connectedComponent m) :
    HQFT.Cobordism.{u} n :=
  back C (endsInjectiveEverywhere n Y₀ Y₁ C) B₀ hB₀ B₁ hB₁

/-- ROUND TRIP `forgetAll ∘ backAll`, THE INCOMING END: an equality (`forgetAll_back_fst`).
Hypotheses: the base points alone. Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forgetAll_backAll_fst {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (C : ClosedOrientedManifold.Cobordism Y₀ Y₁) (B₀ : Set Y₀)
    (hB₀ : ∀ m : Y₀, ∃! p, p ∈ B₀ ∧ p ∈ connectedComponent m) (B₁ : Set Y₁)
    (hB₁ : ∀ m : Y₁, ∃! p, p ∈ B₁ ∧ p ∈ connectedComponent m) :
    (forgetAll (backAll C B₀ hB₀ B₁ hB₁)).1 = Y₀ :=
  forgetAll_back_fst C _ B₀ hB₀ B₁ hB₁

/-- ROUND TRIP `forgetAll ∘ backAll`, THE OUTGOING END: an equality (`forgetAll_back_snd_fst`).
Hypotheses: the base points alone. Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forgetAll_backAll_snd_fst {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (C : ClosedOrientedManifold.Cobordism Y₀ Y₁) (B₀ : Set Y₀)
    (hB₀ : ∀ m : Y₀, ∃! p, p ∈ B₀ ∧ p ∈ connectedComponent m) (B₁ : Set Y₁)
    (hB₁ : ∀ m : Y₁, ∃! p, p ∈ B₁ ∧ p ∈ connectedComponent m) :
    (forgetAll (backAll C B₀ hB₀ B₁ hB₁)).2.1 = Y₁ :=
  forgetAll_back_snd_fst C _ B₀ hB₀ B₁ hB₁

/-- ROUND TRIP `forgetAll ∘ backAll` ON THE TOTAL SPACE: `C` is `Diffeomorphic` (the carrier's
notion: an orientation-preserving diffeomorphism commuting with both ends) to
`forgetAll (backAll C …)`, read between `Y₀ Y₁` along the two equalities above
(`diffeomorphic_forgetAll_back`). Hypotheses: the base points alone. Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem diffeomorphic_forgetAll_backAll {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (C : ClosedOrientedManifold.Cobordism Y₀ Y₁) (B₀ : Set Y₀)
    (hB₀ : ∀ m : Y₀, ∃! p, p ∈ B₀ ∧ p ∈ connectedComponent m) (B₁ : Set Y₁)
    (hB₁ : ∀ m : Y₁, ∃! p, p ∈ B₁ ∧ p ∈ connectedComponent m) :
    C.Diffeomorphic (castEnds (forgetAll_backAll_fst C B₀ hB₀ B₁ hB₁)
      (forgetAll_backAll_snd_fst C B₀ hB₀ B₁ hB₁) (forgetAll (backAll C B₀ hB₀ B₁ hB₁)).2.2) :=
  diffeomorphic_forgetAll_back C _ B₀ hB₀ B₁ hB₁

/-- `backAll ∘ forgetAll`, with the base points of `W` chosen back, IS `backForgetAll W` , by definition (the two proofs of `EndsInjective` are equal as proofs). No
hypothesis. Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem backAll_forgetAll {n : ℕ} (W : HQFT.Cobordism.{u} n) :
    backAll (forgetAll W).2.2 W.base₀.basepoints W.base₀.existsUnique_basepoint
      W.base₁.basepoints W.base₁.existsUnique_basepoint = backForgetAll W :=
  rfl

/-- ROUND TRIP `backAll ∘ forgetAll`, THE INCOMING BASE: an equality (`backForgetAll_base₀`). No
hypothesis. Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem backAll_forgetAll_base₀ {n : ℕ} (W : HQFT.Cobordism.{u} n) :
    (backAll (forgetAll W).2.2 W.base₀.basepoints W.base₀.existsUnique_basepoint
      W.base₁.basepoints W.base₁.existsUnique_basepoint).base₀ = W.base₀ :=
  backForgetAll_base₀ W

/-- ROUND TRIP `backAll ∘ forgetAll`, THE OUTGOING BASE: an equality (`backForgetAll_base₁`). No
hypothesis. Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem backAll_forgetAll_base₁ {n : ℕ} (W : HQFT.Cobordism.{u} n) :
    (backAll (forgetAll W).2.2 W.base₀.basepoints W.base₀.existsUnique_basepoint
      W.base₁.basepoints W.base₁.existsUnique_basepoint).base₁ = W.base₁ :=
  backForgetAll_base₁ W

/-- ROUND TRIP `backAll ∘ forgetAll` ON THE TOTAL SPACE: a `C^∞` diffeomorphism over `𝓡∂ (n + 1)`
from `W.W` to the total space of `backAll (forgetAll W) …` that preserves HQFT's orientation and
commutes with both ends (`backForgetAll_sameness`). No hypothesis. Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem backAll_forgetAll_sameness {n : ℕ} (W : HQFT.Cobordism.{u} n) :
    ∃ φ : Diffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) W.W
        (backAll (forgetAll W).2.2 W.base₀.basepoints W.base₀.existsUnique_basepoint
          W.base₁.basepoints W.base₁.existsUnique_basepoint).W ∞,
      W.orientation.IsPreserving
          (backAll (forgetAll W).2.2 W.base₀.basepoints W.base₀.existsUnique_basepoint
            W.base₁.basepoints W.base₁.existsUnique_basepoint).orientation φ ∧
        (∀ m, φ (W.incl₀ m) = (backAll (forgetAll W).2.2 W.base₀.basepoints
          W.base₀.existsUnique_basepoint W.base₁.basepoints
          W.base₁.existsUnique_basepoint).incl₀ m) ∧
          ∀ m, φ (W.incl₁ m) = (backAll (forgetAll W).2.2 W.base₀.basepoints
            W.base₀.existsUnique_basepoint W.base₁.basepoints
            W.base₁.existsUnique_basepoint).incl₁ m :=
  backForgetAll_sameness W

end Bordism.HQFTBridge
