/-
Germs of smooth maps up to local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Germs of maps up to changes of coordinates

Two maps have the same germ at two points up to changes of coordinates when local diffeomorphisms
of the source and of the target carry the one to the other.

## Main definitions

* `Checks.BrokenSurface.Becomes`: the relation.

## Main results

* `Checks.BrokenSurface.isLocalDiffeomorphAt_of_injective`: the inverse function theorem.
* `Checks.BrokenSurface.Becomes.exists_parametrisation`: the first map in terms of the second.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Checks.BrokenSurface

variable {E E' E'' V V' V'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup V''] [NormedSpace ℝ V'']

/-- The inverse function theorem: a smooth map between spaces of the same dimension whose
differential at a point is injective is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_injective [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (hdim : finrank ℝ E = finrank ℝ V) {f : E → V} {p : E}
    (hf : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q) {L : E →L[ℝ] V} (hL : HasFDerivAt f L p)
    (h : ∀ z, L z = 0 → z = 0) : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f p := by
  have hinj : Injective L := (injective_iff_map_eq_zero _).2 h
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ V
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint) (hf.mono fun q hq => hq.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv, hL.fderiv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L : E →ₗ[ℝ] V)) hdim).1 hinj⟩

/-- A local diffeomorphism is smooth near the point. -/
theorem eventually_contDiffAt {f : E → V} {p : E}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f p) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q := by
  obtain ⟨Φ, hp, he⟩ := h
  filter_upwards [Φ.open_source.mem_nhds hp] with q hq
  exact (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hq, he⟩).contDiffAt

/-- The map `f` near `p` becomes the map `g` near `q` after changes of coordinates of the source
and of the target. -/
def Becomes (f : E → V) (p : E) (g : E' → V') (q : E') : Prop :=
  ∃ (χ : E → E') (Ψ : V → V'), χ p = q ∧ IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ χ p ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V') ∞ Ψ (f p) ∧ Ψ ∘ f =ᶠ[𝓝 p] g ∘ χ

/-- Changes of coordinates compose: if `f` becomes `g` and `g` becomes `h`, then `f` becomes `h`. -/
theorem Becomes.trans {f : E → V} {p : E} {g : E' → V'} {q : E'} {h : E'' → V''} {r : E''}
    (hfg : Becomes f p g q) (hgh : Becomes g q h r) : Becomes f p h r := by
  obtain ⟨χ, Ψ, rfl, hχ, hΨ, he⟩ := hfg
  obtain ⟨χ', Ψ', hr, hχ', hΨ', he'⟩ := hgh
  have h0 : Ψ (f p) = g (χ p) := he.self_of_nhds
  refine ⟨χ' ∘ χ, Ψ' ∘ Ψ, hr, hχ.comp _ _ hχ', hΨ.comp _ _ (by rwa [h0]), ?_⟩
  filter_upwards [he, hχ.contMDiffAt.continuousAt.eventually he'] with z hz hz'
  exact (congrArg Ψ' hz).trans hz'

/-- A map that becomes `g` after changes of coordinates is, in a suitable parametrisation, the map
`g` followed by a local diffeomorphism. -/
theorem Becomes.exists_parametrisation {f : E → V} {p : E} {g : E' → V'} {q : E'}
    (h : Becomes f p g q) (hf : ContinuousAt f p) :
    ∃ (φ : E' → E) (Φ : V' → V), φ q = p ∧ Φ (g q) = f p ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ q ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, V') 𝓘(ℝ, V) ∞ Φ (g q) ∧ f ∘ φ =ᶠ[𝓝 q] Φ ∘ g := by
  obtain ⟨χ, Ψ, rfl, hχ, hΨ, he⟩ := h
  have h0 : Ψ (f p) = g (χ p) := he.self_of_nhds
  have hφ : hχ.localInverse (χ p) = p := hχ.localInverse_left_inv hχ.localInverse_mem_target
  have hΦ : hΨ.localInverse (Ψ (f p)) = f p := hΨ.localInverse_left_inv hΨ.localInverse_mem_target
  have hc : Tendsto hχ.localInverse (𝓝 (χ p)) (𝓝 p) := by
    have := hχ.localInverse_contMDiffAt.continuousAt.tendsto
    rwa [hφ] at this
  refine ⟨hχ.localInverse, hΨ.localInverse, hφ, h0 ▸ hΦ, hχ.localInverse_isLocalDiffeomorphAt,
    h0 ▸ hΨ.localInverse_isLocalDiffeomorphAt, ?_⟩
  filter_upwards [hχ.localInverse_eventuallyEq_right, hc.eventually he,
    (hf.tendsto.comp hc).eventually hΨ.localInverse_eventuallyEq_left] with z h1 h2 h3
  simp only [comp_apply, id] at h1 h2 h3 ⊢
  rw [← h3, h2, h1]

/-- Changes of coordinates can be undone: if `f` becomes `g` and is continuous at the point, then
`g` becomes `f`. -/
theorem Becomes.symm {f : E → V} {p : E} {g : E' → V'} {q : E'} (h : Becomes f p g q)
    (hf : ContinuousAt f p) : Becomes g q f p := by
  obtain ⟨φ, Φ, h1, -, h2, h3, h4⟩ := h.exists_parametrisation hf
  exact ⟨φ, Φ, h1, h2, h3, h4.symm⟩

end Checks.BrokenSurface
