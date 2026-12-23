/-
Local operators are scalars on the gauge-invariant states of a pointed Levin–Wen model.
-/
import Canon.LatticeConjectures.LevinWen.Proofs.Configurations
import Canon.Lemmas.LatticeConjectures.LevinWen.GaugePhase
import Canon.Lemmas.LatticeConjectures.LevinWen.GaugeAveraging
import Canon.Lemmas.LatticeConjectures.Pointed.Phases

/-!
# Local operators on the gauge-invariant states of a pointed Levin–Wen model

On a trivalent map let `Fc` and `W` be a gauge region for a set `A` of edges. The gauge
transformations supported in `Fc` join any two flat labellings that agree off `A`, their phases
read only the labels on `W`, and the flat labellings show one gauge orbit of labels on `W`. So an
operator supported in `A` is a scalar on a space of states that are supported on the flat
labellings and invariant under gauge transformations.

## Main results

* `LatticeConjectures.Pointed.siteBasis_inl_ext`: the state of an edge is given by its labels.
* `LatticeConjectures.Pointed.exists_starProjection_comp_eq_of_isGaugeRegion`: `P O P = z P`.
-/

namespace LatticeConjectures.Pointed

open FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F : Type*}
  {T : FusionTheory M} (Γ : CombinatorialMapB D V E F)

omit [DecidableEq D] in
/-- Two configurations have the same state at an edge when they give the same labels to its
darts. -/
theorem siteBasis_inl_ext {c c' : (x : E ⊕ V) → T.SiteBasis Γ x} {e : E}
    (h : ∀ d, Γ.edge d = e → T.dartLabel Γ c d = T.dartLabel Γ c' d) :
    c (Sum.inl e) = c' (Sum.inl e) := by
  refine Subtype.ext (funext fun d => ?_)
  obtain ⟨d, hd⟩ := d
  have h1 := h d hd
  rwa [FullRegister.dartLabel_eq T Γ c d hd, FullRegister.dartLabel_eq T Γ c' d hd] at h1

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Group M] (hV : ∀ a b c : M, Fintype.card (T.V a b c) = if a * b = c then 1 else 0)

include hV

/-- An operator supported in a set of sites whose edges have a gauge region is a scalar on a space
of states supported on the flat labellings and invariant under gauge transformations. -/
theorem exists_starProjection_comp_eq_of_isGaugeRegion (hΓ : Γ.IsTrivalent) {dir : E → D}
    (hdir : Γ.IsBranching dir) {A : Set (E ⊕ V)} {Fc : Set F} {W : Set E}
    (hR : IsGaugeRegion Γ M {e | Sum.inl e ∈ A} Fc W)
    (K : Submodule ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)))
    (hsupp : ∀ ψ ∈ K, ∀ c, ¬ (∀ v, T.IsAdmissibleAt Γ dir c v) → ψ.ofLp c = 0)
    (hfix : ∀ ψ ∈ K, ∀ g c, (∀ v, T.IsAdmissibleAt Γ dir c v) →
      ψ.ofLp (gaugeConfig Γ hV g c) =
        ((gaugePhase Γ dir (assocPhase T) g (T.dartLabel Γ c) : Circle) : ℂ) * ψ.ofLp c)
    (O : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x))
    (hO : Quantum.support O ⊆ A) :
    ∃ z : ℂ, K.starProjection ∘L O ∘L K.starProjection = z • K.starProjection := by
  let sites : Set (E ⊕ V) := {x | Sum.elim (fun e => e ∈ W) (fun _ => True) x}
  have hblank : ∀ (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) (v : V),
      c (Sum.inr v) = c' (Sum.inr v) := fun c c' v =>
    (vertex_eq_none hV _).trans (vertex_eq_none hV _).symm
  have hlabel : ∀ (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D),
      c (Sum.inl (Γ.edge d)) = c' (Sum.inl (Γ.edge d)) →
        T.dartLabel Γ c d = T.dartLabel Γ c' d := fun c c' d h => by
    simp only [FusionTheory.dartLabel, h]
  have hflat := fun c : (x : E ⊕ V) → T.SiteBasis Γ x =>
    forall_isAdmissibleAt_iff Γ hV hΓ hdir c
  have h₁ := assocPhase_one_left hV
  have h₂ := assocPhase_one_middle hV
  have h₃ := assocPhase_one_right hV
  refine GaugeAveraging.exists_starProjection_comp_eq_of_support
    (adm := fun c => ∀ v, T.IsAdmissibleAt Γ dir c v) (act := gaugeConfig Γ hV)
    (phase := fun g c => ((gaugePhase Γ dir (assocPhase T) g (T.dartLabel Γ c) : Circle) : ℂ))
    (W := sites) ?_ (fun g => ∀ p ∉ Fc, g p = 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ K hsupp hfix O hO
  · rintro (e | v) hx
    · exact hR.subset hx
    · trivial
  · exact fun g c hc v => (isAdmissibleAt_gaugeConfig Γ hV hΓ hdir g c v).2 (hc v)
  · exact fun c _ => gaugeConfig_one Γ hV c
  · exact fun g h c _ => (gaugeConfig_gaugeConfig Γ hV g h c).symm
  · rintro g c c' - - h (e | v) hx
    · refine siteBasis_inl_ext Γ fun d hd => ?_
      subst hd
      rw [dartLabel_gaugeConfig, dartLabel_gaugeConfig]
      exact gauge_congr Γ (hlabel c c' d (h _ hx))
    · exact hblank _ _ v
  · exact fun g c _ => Circle.norm_coe _
  · rintro g c hg - (e | v) hx
    · refine siteBasis_inl_ext Γ fun d hd => ?_
      subst hd
      have h1 : Γ.face d ∉ Fc := fun h => hx (hR.star d h d rfl)
      have h2 : Γ.face (Γ.flip d) ∉ Fc := fun h => hx (by
        have := hR.star (Γ.flip d) h (Γ.flip d) rfl
        rwa [Γ.edge_flip_apply] at this)
      rw [dartLabel_gaugeConfig]
      simp [gauge, hg _ h1, hg _ h2]
    · exact absurd trivial hx
  · intro g c c' hg _ _ h
    refine congrArg (fun z : Circle => (z : ℂ))
      (gaugePhase_congr hΓ hdir h₁ h₂ h₃ fun d d' hd hne => hlabel c c' _ ?_)
    rw [hdir.1 (Γ.edge d')]
    exact h _ (hR.star d (not_imp_comm.1 (hg _) hne) d' hd)
  · intro c c' hc hc' h
    obtain ⟨g, hg, hgl⟩ := hR.reach _ _ ((hflat c).1 hc) ((hflat c').1 hc')
      fun d hd => hlabel c' c d (h _ hd)
    exact ⟨g, hg, config_ext Γ hV fun d => by rw [dartLabel_gaugeConfig, hgl]⟩
  · intro c c' hc hc'
    obtain ⟨g, hg⟩ := hR.transitive _ _ ((hflat c).1 hc) ((hflat c').1 hc')
    refine ⟨g, ?_⟩
    rintro (e | v) hx
    · refine siteBasis_inl_ext Γ fun d hd => ?_
      subst hd
      rw [dartLabel_gaugeConfig, hg d hx]
    · exact hblank _ _ v

end LatticeConjectures.Pointed
