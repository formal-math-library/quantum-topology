/-
Bare maps whose domains contain most of the domain of a given one.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap

/-!
# Bare maps that exactly tend to a given one

When bare maps tend to a given one, the complex structures of their domains may change.  Here the
domains contain that of the given map, less small neighbourhoods of finitely many points, with its
complex structure.

## Main definitions

* `SkeinCount.BareMap.IsExactOff W U ψ`: the map is close to the given one off `W`, by a holomorphic
  embedding `ψ` of most of the domain.
* `SkeinCount.BareMap.exactApproach`: convergence in this sense.

## Main results

* `SkeinCount.BareMap.exactApproach_le_approach`: it implies convergence of bare maps.
* `SkeinCount.BareMap.pure_le_exactApproach`: isomorphic bare maps tend to each other.
* `SkeinCount.BareMap.tendsto_exactApproach`: convergence in another parametrisation.
-/

open Set Filter Topology TopologicalSpace
open BorderedRiemannSurface (IsBiholomorphism IsHolomorphic)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount.BareMap

variable {X : Type} [TopologicalSpace X] {L : Set X}

/-- The map `v`, with the part `ψ` of its domain, is close to `u` off `W`, and `ψ` is a holomorphic
open embedding there. -/
def IsExactOff {u v : BareMap L} (W : Set u.carrier) (U : Set (u.carrier × X))
    (ψ : u.carrier → v.carrier) : Prop :=
  (∃ O : Opens u.carrier, Wᶜ ⊆ O ∧ IsOpenEmbedding (fun p : O => ψ p) ∧
      IsHolomorphic fun p : O => ψ p) ∧
    (∀ p ∉ W, (p, v.toFun (ψ p)) ∈ U) ∧ ∀ q ∉ ψ '' Wᶜ, ∃ p ∈ W, (p, v.toFun q) ∈ U

/-- The bare maps `v` that **exactly tend to** `u` off the finite set `P`, each with the embedding
of most of the domain of `u` in its own: off each neighbourhood of `P` the maps converge uniformly,
and the complex structures of their domains agree with that of `u` at last. -/
def exactApproach (u : BareMap L) (P : Finset u.carrier) :
    Filter (Σ v : BareMap L, u.carrier → v.carrier) :=
  ⨅ W ∈ {W : Set u.carrier | IsOpen W ∧ ↑P ⊆ W},
    ⨅ U ∈ {U : Set (u.carrier × X) | IsOpen U ∧ ∀ p, (p, u.toFun p) ∈ U},
      𝓟 {q | IsExactOff W U q.2}

variable {u v w : BareMap L}

/-- A map that is close to another one with a holomorphic embedding is close to it. -/
theorem IsExactOff.isCloseOff {W : Set u.carrier} {U : Set (u.carrier × X)}
    {ψ : u.carrier → v.carrier} (h : IsExactOff W U ψ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsCloseOff W U δ ψ := by
  obtain ⟨⟨O, hO, he, hh⟩, h1⟩ := h
  exact ⟨⟨O, hO, he, isHolomorphicUpTo_of_isHolomorphic hh hδ⟩, h1⟩

/-- Bare maps that exactly tend to `u` tend to `u`. -/
theorem exactApproach_le_approach (P : Finset u.carrier) : u.exactApproach P ≤ u.approach P :=
  le_iInf₂ fun W hW => le_iInf₂ fun U hU => le_iInf₂ fun _ hδ =>
    ((iInf₂_le W hW).trans (iInf₂_le U hU)).trans
      (principal_mono.2 fun _ hq => IsExactOff.isCloseOff hq (le_of_lt hδ))

/-- Convergence need only be checked off smaller sets. -/
theorem IsExactOff.mono {W W' : Set u.carrier} {U : Set (u.carrier × X)}
    {ψ : u.carrier → v.carrier} (h : IsExactOff W' U ψ) (hW : W' ⊆ W) : IsExactOff W U ψ := by
  obtain ⟨⟨O, hO, he, hh⟩, h1, h2⟩ := h
  refine ⟨⟨O, (compl_subset_compl.2 hW).trans hO, he, hh⟩, fun p hp => h1 p fun hp' => hp (hW hp'),
    fun q hq => ?_⟩
  by_cases hq' : q ∈ ψ '' W'ᶜ
  · obtain ⟨p, hp, rfl⟩ := hq'
    exact ⟨p, by_contra fun hp' => hq ⟨p, hp', rfl⟩, h1 p hp⟩
  · obtain ⟨p, hp, hpU⟩ := h2 q hq'
    exact ⟨p, hW hp, hpU⟩

/-- Isomorphic bare maps exactly tend to each other off every finite set. -/
theorem pure_le_exactApproach {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier}
    (he : IsBiholomorphism e) (h : v.toFun ∘ e = u.toFun) (P : Finset u.carrier) :
    pure (⟨v, e⟩ : Σ v : BareMap L, u.carrier → v.carrier) ≤ u.exactApproach P := by
  simp only [exactApproach, le_iInf_iff, le_principal_iff, mem_pure]
  rintro W ⟨-, -⟩ U ⟨-, hU⟩
  have hg : ∀ p, (p, v.toFun (e p)) ∈ U := fun p => by
    rw [show v.toFun (e p) = u.toFun p from congrFun h p]
    exact hU p
  refine ⟨⟨⊤, fun _ _ => trivial, ?_, isHolomorphic_comp_coe he.1 _⟩, fun p _ => hg p,
    fun q hq => ⟨e.symm q, by_contra fun hW => hq ⟨_, hW, e.apply_symm_apply q⟩, ?_⟩⟩
  · exact e.toHomeomorph.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  · have := hg (e.symm q)
    rwa [e.apply_symm_apply] at this

/-- Close bare maps in another parametrisation. -/
theorem IsExactOff.comp {e : v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier} (he : IsBiholomorphism e)
    {W : Set u.carrier} {U : Set (u.carrier × X)} {ψ : u.carrier → w.carrier}
    (h : IsExactOff W U ψ) :
    IsExactOff (u := v) (e ⁻¹' W) {q | (e q.1, q.2) ∈ U} fun p => ψ (e p) := by
  obtain ⟨⟨O, hO, hψ, hh⟩, h1, h2⟩ := h
  have := borderedRiemannSurface_opens O
  have := borderedRiemannSurface_opens (O.comap ⟨e, e.continuous⟩)
  refine ⟨⟨O.comap ⟨e, e.continuous⟩, fun p hp => hO hp, ?_, isHolomorphic_iff_forall.2 fun δ hδ =>
    (isHolomorphicUpTo_of_isHolomorphic hh hδ.le).comp_diffeomorph (e := restrictOpens e O)
      (isHolomorphic_of_coe (isHolomorphic_comp_coe he.1 _))⟩, fun p hp => h1 (e p) hp,
    fun q hq => ?_⟩
  · exact hψ.comp (restrictOpens e O).toHomeomorph.isOpenEmbedding
  · obtain ⟨p, hp, hpq⟩ := h2 q fun ⟨p, hp, hpq⟩ => hq ⟨e.symm p, fun hp' => hp <| by
      rwa [mem_preimage, e.apply_symm_apply] at hp', by
        show ψ (e (e.symm p)) = q
        rwa [e.apply_symm_apply]⟩
    refine ⟨e.symm p, ?_, ?_⟩
    · rwa [mem_preimage, e.apply_symm_apply]
    · rwa [mem_ofPred_eq, e.apply_symm_apply]

/-- **Exact convergence of bare maps in another parametrisation.** -/
theorem tendsto_exactApproach {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier} (he : IsBiholomorphism e)
    (h : v.toFun ∘ e = u.toFun) (P : Finset u.carrier) :
    Tendsto (fun q : Σ w : BareMap L, u.carrier → w.carrier =>
        (⟨q.1, fun p => q.2 (e.symm p)⟩ : Σ w : BareMap L, v.carrier → w.carrier))
      (u.exactApproach P) (v.exactApproach (P.map e.toEquiv.toEmbedding)) := by
  simp only [exactApproach, tendsto_iInf, tendsto_principal]
  rintro W ⟨hW, hPW⟩ U ⟨hU, hUv⟩
  have h1 : ∀ p, (p, u.toFun p) ∈ {q : u.carrier × X | (e q.1, q.2) ∈ U} := fun p => by
    have := hUv (e p)
    rwa [show v.toFun (e p) = u.toFun p from congrFun h p] at this
  filter_upwards [mem_iInf_of_mem (e ⁻¹' W) (mem_iInf_of_mem ⟨hW.preimage e.continuous,
    fun p hp => hPW (by simpa using hp)⟩ (mem_iInf_of_mem _ (mem_iInf_of_mem
      ⟨hU.preimage ((e.continuous.comp continuous_fst).prodMk continuous_snd), h1⟩
        (mem_principal_self _))))] with q hq
  have h2 := IsExactOff.comp he.symm hq
  simpa [preimage_preimage] using h2

end SkeinCount.BareMap
