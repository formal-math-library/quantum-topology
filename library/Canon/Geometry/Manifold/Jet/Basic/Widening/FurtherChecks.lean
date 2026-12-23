import Canon.Geometry.Manifold.Jet.Basic

open Set Filter TopologicalSpace smoothGermAt
open scoped Manifold ContDiff Topology

noncomputable section

namespace JetBasicAgreement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Smoothness on an open `U` is smoothness of the restriction `f ∘ Subtype.val : U → N`.
Catalogue: qt-def-jet-jet-space. -/
theorem contMDiffOn_iff_contMDiff_comp_val (U : Opens M) (f : M → N) :
    ContMDiffOn I I' ∞ f U ↔ ContMDiff I I' ∞ (f ∘ Subtype.val : U → N) :=
  ⟨fun h x => contMDiffAt_subtype_iff.2 (h.contMDiffAt (U.isOpen.mem_nhds x.2)),
    fun h x hx => (contMDiffAt_subtype_iff.1 (h ⟨x, hx⟩)).contMDiffWithinAt⟩

/-- `f_x^* : C_y^∞/m_y^{k+1} → C_x^∞/m_x^{k+1}` depends only on the germ of `f` at `x`.
Catalogue: qt-def-jet-jet-space. -/
theorem truncatedPullback_congr (k : ℕ) {x : M} {y : N} {f g : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hg : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ g z)
    (hfy : f x = y) (hgy : g x = y) (hfg : f =ᶠ[𝓝 x] g) :
    truncatedPullback k hf hfy = truncatedPullback k hg hgy := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext ?_)
  rintro ⟨_, φ, -, rfl⟩
  simp only [RingHom.comp_apply, truncatedPullback, Ideal.quotientMap_mk]
  congr 1
  exact Subtype.ext (Germ.coe_eq.2 (hfg.fun_comp φ))

/-- Composing with the quotient map `C_y^∞ → C_y^∞/m_y^{r+1}` loses nothing: the maps
`g ↦ [g ∘ f]` and `g ↦ [g ∘ f']` agree iff the truncated pullbacks agree.
Catalogue: qt-def-jet-jet-space. -/
theorem truncatedPullback_comp_mk_eq_iff (r : ℕ) {x : M} {y : N} {f f' : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hf' : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f' z)
    (h : f x = y) (h' : f' x = y) :
    (truncatedPullback r hf h).comp (Ideal.Quotient.mk _) =
        (truncatedPullback r hf' h').comp (Ideal.Quotient.mk _) ↔
      truncatedPullback r hf h = truncatedPullback r hf' h' :=
  RingHom.cancel_right Ideal.Quotient.mk_surjective

/-- Equality of the order-`r` data at a common point `x`, with values `y₁` and `y₂`.
Catalogue: qt-def-jet-jet-space. -/
theorem sigma_mk_eq_iff (r : ℕ) {x : M} {y₁ y₂ : N} {f g : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hg : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ g z)
    (h₁ : f x = y₁) (h₂ : g x = y₂) :
    (⟨x, y₁, (truncatedPullback r hf h₁).comp (Ideal.Quotient.mk _)⟩ : Σ x : M, Σ y : N,
        smoothGermAt I' y →+* smoothGermAt I x ⧸ maximalIdeal I x ^ (r + 1)) =
      ⟨x, y₂, (truncatedPullback r hg h₂).comp (Ideal.Quotient.mk _)⟩ ↔
    ∃ e : y₂ = y₁, truncatedPullback r hf h₁ = truncatedPullback r hg (h₂.trans e) := by
  constructor
  · intro h
    obtain rfl : y₁ = y₂ := congrArg (fun d => d.2.1) h
    refine ⟨rfl, (truncatedPullback_comp_mk_eq_iff r hf hg h₁ h₂).1 ?_⟩
    exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2
  · rintro ⟨rfl, hT⟩
    rw [hT]

/-- At order `0` the truncated pullback `C_y^∞/m_y → C_x^∞/m_x` does not depend on the map.
Catalogue: qt-def-jet-jet-space. -/
theorem truncatedPullback_zero_eq {x : M} {y : N} {f g : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hg : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ g z)
    (hfy : f x = y) (hgy : g x = y) :
    truncatedPullback 0 hf hfy = truncatedPullback 0 hg hgy := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext ?_)
  rintro ⟨_, φ, -, rfl⟩
  simp only [RingHom.comp_apply, truncatedPullback, Ideal.quotientMap_mk]
  rw [Ideal.Quotient.eq, zero_add, pow_one]
  refine RingHom.mem_ker.2 ?_
  rw [map_sub, sub_eq_zero]
  show φ (f x) = φ (g x)
  rw [hfy, hgy]

end JetBasicAgreement
