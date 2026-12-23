/-
Regularity of a disc does not depend on the chart family along it.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.RegularTransport.Multiplier
import Canon.Lemmas.FloerAnalysis.GLUA.RegularTransport.Transition
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TR.ChartStripCoeff
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth

/-!
# Regularity of a disc in two chart families

A disc that is smooth inside and is a section of two chart families with the same ends solves the
equation in one exactly when it does in the other, and then multiplication by the fibre derivative
of the change of charts conjugates the two linearisations.  So it is regular in both or in
neither, with isomorphic kernels; gluing may use any chart family that suits it.

## Main results

* `FloerAnalysis.GLUA.isRegularZero_transition`: regularity and the kernel in two chart families.
* `FloerAnalysis.GLUA.isRegularZero_of_isRegularDisc`: a regular disc is regular in every chart
  family in which it is a section.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory ContinuousLinearMap HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Slice

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {ρ R : ℝ}
  {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}

omit [Fact (1 ≤ p)] in
/-- The strip expression is differentiable in the parameter and the jet. -/
theorem differentiableAt_jetExpr (h : TR.IsStripCoeff U ρ R a b) {c : P} (hc : c ∈ U) {x : ℝ × ℝ}
    (hx : x ∈ strip) {z : TR.Jet d} (hz : z.1 ∈ ball (0 : Fin d → ℂ) ρ) :
    DifferentiableAt ℝ (TR.jetExpr a b x) (c, z) := by
  have hι : ContDiff ℝ ∞ fun q : P × (Fin d → ℂ) => (x, q) := contDiff_const.prodMk contDiff_id
  have hmaps : MapsTo (fun q : P × (Fin d → ℂ) => (x, q)) (U ×ˢ ball 0 ρ)
      (strip ×ˢ U ×ˢ ball 0 ρ) := fun q hq => ⟨hx, hq⟩
  have hn : U ×ˢ ball (0 : Fin d → ℂ) ρ ∈ 𝓝 (c, z.1) :=
    (h.isOpen.prod isOpen_ball).mem_nhds ⟨hc, hz⟩
  have ha : DifferentiableAt ℝ (a x) (c, z.1) :=
    ((h.contDiffOn_lead.comp hι.contDiffOn hmaps).contDiffAt hn).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ (b x) (c, z.1) :=
    ((h.contDiffOn_zero.comp hι.contDiffOn hmaps).contDiffAt hn).differentiableAt (by simp)
  have hπ : DifferentiableAt ℝ (fun q : P × TR.Jet d => (q.1, q.2.1)) (c, z) := by fun_prop
  exact ((differentiableAt_snd.snd.fst).add ((ha.comp (c, z) hπ).clm_apply
    differentiableAt_snd.snd.snd)).add (hb.comp (c, z) hπ)

/-- At a fixed parameter the strip expression is differentiable in the jet. -/
theorem differentiableAt_jetExpr_right (h : TR.IsStripCoeff U ρ R a b) {c : P} (hc : c ∈ U)
    {x : ℝ × ℝ} (hx : x ∈ strip) {z : TR.Jet d} (hz : z.1 ∈ ball (0 : Fin d → ℂ) ρ) :
    DifferentiableAt ℝ (fun z => TR.jetExpr a b x (c, z)) z :=
  (differentiableAt_jetExpr h hc hx hz).comp z (hasFDerivAt_prodMk_right c z).differentiableAt

/-- The derivative of the strip equation in the section is the pointwise derivative of the
expression in the jet. -/
theorem fderiv_stripMap_inr_ae [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsStripCoeff U ρ R a b) {c : P} (hc : c ∈ U) {ξ : TR.StripSections d p}
    (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r) (δ : TR.StripSections d p) :
    (fderiv ℝ (TR.stripMap a b) (c, ξ)).comp (inr ℝ P (TR.StripSections d p)) δ
      =ᵐ[volume.restrict strip]
        fun x => fderiv ℝ (fun z => TR.jetExpr a b x (c, z)) (CR.jet ξ x) (CR.jet δ x) := by
  filter_upwards [TR.fderiv_stripMap_ae hp hp' h (show (c, ξ) ∈ TR.stripDomain U ρ from ⟨hc, hξ⟩)
    (0, δ), CR.ae_mem_strip, CR.rep_ae_eq ξ] with x h₁ hx h₂
  refine h₁.trans ?_
  have hz : (CR.jet ξ x).1 ∈ ball (0 : Fin d → ℂ) ρ := by
    obtain ⟨r, hr, hle⟩ := hξ
    rw [h₂]
    exact mem_ball_zero_iff.2 ((hle x).trans_lt hr)
  have hd : fderiv ℝ (fun z => TR.jetExpr a b x (c, z)) (CR.jet ξ x) =
      (fderiv ℝ (TR.jetExpr a b x) (c, CR.jet ξ x)).comp (inr ℝ P (TR.Jet d)) :=
    ((differentiableAt_jetExpr h hc hx hz).hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right c (CR.jet ξ x))).fderiv
  rw [hd]
  rfl

end Slice

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X} {x y : X}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {ρ ρ' R R' : ℝ}

/-- The chain rule at a zero: when the second expression after the action on jets is the fibre
derivative of the change applied to the first, so are the derivatives. -/
theorem fderiv_expression_transition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set ((ℝ × ℝ) × (Fin d → ℂ))} {τ : (ℝ × ℝ) × (Fin d → ℂ) → E} (hO : IsOpen O) (hτ : ContDiffOn ℝ ∞ τ O)
    {x : ℝ × ℝ} {z : TR.Jet d} (hm : (x, z.1) ∈ O) {e : TR.Jet d → Fin d → ℂ}
    {e' : E × E × E → E}
    (hexpr : ∀ z : TR.Jet d, (x, z.1) ∈ O →
      e' (transitionJet τ x z) = fderiv ℝ τ (x, z.1) (0, e z))
    (he : DifferentiableAt ℝ e z) (he' : DifferentiableAt ℝ e' (transitionJet τ x z))
    (h0 : e z = 0) (δ : TR.Jet d) :
    fderiv ℝ e' (transitionJet τ x z) (fderiv ℝ (transitionJet τ x) z δ) =
      fderiv ℝ τ (x, z.1) (0, fderiv ℝ e z δ) := by
  have hπ : Continuous fun z : TR.Jet d => (x, z.1) := by fun_prop
  have hev : e' ∘ transitionJet τ x =ᶠ[𝓝 z] fun z => fderiv ℝ τ (x, z.1) (0, e z) :=
    mem_of_superset ((hO.preimage hπ).mem_nhds hm) fun z hz => hexpr z hz
  have hD : HasFDerivAt (fun z : TR.Jet d => fderiv ℝ τ (x, z.1))
      (fderiv ℝ (fun z : TR.Jet d => fderiv ℝ τ (x, z.1)) z) z := by
    refine (DifferentiableAt.comp z ?_ (by fun_prop)).hasFDerivAt
    exact ((hτ.fderiv_of_isOpen hO le_rfl : ContDiffOn ℝ ∞ _ O).contDiffAt (hO.mem_nhds hm)
      ).differentiableAt (by simp)
  have key := congrArg (fun T : TR.Jet d →L[ℝ] E => T δ)
    (((he'.hasFDerivAt.comp z (fderiv_transitionJet hO hτ hm).1.hasFDerivAt
      ).congr_of_eventuallyEq hev.symm).unique
      (hD.clm_apply ((hasFDerivAt_const (0 : ℝ × ℝ) z).prodMk he.hasFDerivAt)))
  simp [h0] at key
  refine key.trans ?_
  rw [show ((0 : ℝ × ℝ), (0 : Fin d → ℂ)) = 0 from rfl, map_zero, add_zero]

section Sections

variable {u : C(closedBall (0 : ℂ) 1, X)} {ξ ξ' : TR.StripSections d p}

/-- The values of the sections of one disc are changed into each other. -/
theorem transition_rep (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (h' : TR.IsDiscChart Tα Tβ x y Φ' Ψ' V' W' ρ' R') (hξ : TR.IsSectionOf Φ ρ ξ u)
    (hξ' : TR.IsSectionOf Φ' ρ' ξ' u) {q : ℝ × ℝ} (hq : q ∈ strip) :
    (q, CR.rep ξ q) ∈ transitionDomain Φ V W' ∧
      transition Φ Ψ' (q, CR.rep ξ q) = CR.rep ξ' q := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  obtain ⟨r', hr', hle'⟩ := hξ'.1
  exact transition_eq_of_eq h'.isChartFamily (q := (q, CR.rep ξ q))
    (h.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle q).trans_lt hr)⟩)
    (h'.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle' q).trans_lt hr')⟩)
    ((hξ'.2 q hq).symm.trans (hξ.2 q hq))

/-- The section of a disc that is smooth inside is smooth inside. -/
theorem contDiffOn_rep_of_isSectionOf (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hξ : TR.IsSectionOf Φ ρ ξ u) : ContDiffOn ℝ ∞ (CR.rep ξ) (interior strip) := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  have key : ∀ q ∈ interior strip, (q, stripForm u q) ∈ W ∧
      CR.rep ξ q = Ψ (q, stripForm u q) := fun q hq => by
    rw [hξ.2 q (interior_subset hq)]
    obtain ⟨h₁, h₂⟩ := h.left_inv (q, CR.rep ξ q)
      (h.subset_source ⟨interior_subset hq,
        (mem_ball_zero_iff.2 ((hle q).trans_lt hr) : CR.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ)⟩)
    exact ⟨h₁, h₂.symm⟩
  have hform : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) (interior strip) :=
    (StripDisc.contMDiffOn_stripForm hu).mono CR.interior_strip.subset
  have hpair : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      (fun q => (q, stripForm u q)) (interior strip) := contMDiffOn_id.prodMk hform
  have hmaps : MapsTo (fun q => (q, stripForm u q)) (interior strip) W := fun q hq => (key q hq).1
  have hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (Ψ ∘ fun q => (q, stripForm u q))
      (interior strip) := h.contMDiffOn_inverse.comp hpair hmaps
  exact (contMDiffOn_iff_contDiffOn.1 hc).congr fun q hq => (key q hq).2

/-- The jet of the section in the second family is the action on that in the first. -/
theorem ae_jet_eq_transitionJet (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (h' : TR.IsDiscChart Tα Tβ x y Φ' Ψ' V' W' ρ' R')
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hξ : TR.IsSectionOf Φ ρ ξ u) (hξ' : TR.IsSectionOf Φ' ρ' ξ' u) :
    ∀ᵐ q ∂volume.restrict strip,
      CR.jet ξ' q = transitionJet (transition Φ Ψ') q (CR.jet ξ q) := by
  have hsm := contDiffOn_rep_of_isSectionOf h hu hξ
  have hsm' := contDiffOn_rep_of_isSectionOf h' hu hξ'
  filter_upwards [jet_ae_eq_fderiv hsm, jet_ae_eq_fderiv hsm'] with q hh hh'
  have hq := hh.1
  have h₀ := hh.2.1
  have hs := hh.2.2.1
  have ht := hh.2.2.2
  have h₀' := hh'.2.1
  have hs' := hh'.2.2.1
  have ht' := hh'.2.2.2
  have hev : CR.rep ξ' =ᶠ[𝓝 q] fun q => transition Φ Ψ' (q, CR.rep ξ q) :=
    mem_of_superset (isOpen_interior.mem_nhds hq) fun q hq =>
      (transition_rep h h' hξ hξ' (interior_subset hq)).2.symm
  have hτd : HasFDerivAt (transition Φ Ψ') (fderiv ℝ (transition Φ Ψ') (q, CR.rep ξ q))
      (q, CR.rep ξ q) :=
    (((contDiffOn_transition h.isChartFamily h'.isChartFamily).contDiffAt
      ((isOpen_transitionDomain h.isChartFamily h'.isChartFamily).mem_nhds
        (transition_rep h h' hξ hξ' (interior_subset hq)).1)).differentiableAt
      (by simp)).hasFDerivAt
  have hd : HasFDerivAt (fun q => transition Φ Ψ' (q, CR.rep ξ q)) _ q :=
    hτd.comp (f := fun q => (q, CR.rep ξ q)) q ((hasFDerivAt_id q).prodMk
      ((hsm.contDiffAt (isOpen_interior.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt)
  rw [hev.fderiv_eq, hd.fderiv] at hs' ht'
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [transitionJet, h₀', h₀, (transition_rep h h' hξ hξ' (interior_subset hq)).2]
  · simp only [transitionJet, h₀, hs', hs]
    rfl
  · simp only [transitionJet, h₀, ht', ht]
    rfl

end Sections

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
  {R₁ R₁' : ℝ} {a a' : TR.LeadCoeff d P} {b b' : TR.ZeroCoeff d P}
  {K : ℝ × ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {u : C(closedBall (0 : ℂ) 1, X)} {c : P} {ξ ξ' : TR.StripSections d p}

/-- At a zero the change of charts conjugates the two linearisations: by an injective map of
sections and by an injective map of `L^p`. -/
theorem exists_conjugation (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (h' : TR.IsDiscChart Tα Tβ x y Φ' Ψ' V' W' ρ' R')
    (hab : TR.IsStripCoeff U ρ R₁ a b)
    (hab' : TR.IsStripCoeff U ρ' R₁' a' b') (hc : c ∈ U)
    (hK : ∀ q ∈ strip, ∀ v, a q (c, v) = GLUB.chartA Φ (K q) (q, v) ∧
      b q (c, v) = GLUB.chartB Φ (K q) (q, v))
    (hK' : ∀ q ∈ strip, ∀ v, a' q (c, v) = GLUB.chartA Φ' (K q) (q, v) ∧
      b' q (c, v) = GLUB.chartB Φ' (K q) (q, v))
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hξ : TR.IsSectionOf Φ ρ ξ u) (hξ' : TR.IsSectionOf Φ' ρ' ξ' u)
    (hzero : TR.stripMap a b (c, ξ) = 0) :
    TR.stripMap a' b' (c, ξ') = 0 ∧
      ∃ (G : TR.StripSections d p →ₗ[ℝ] TR.StripSections d p)
        (M : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ]
          Lp (Fin d → ℂ) p (volume.restrict strip)),
        Function.Injective G ∧ Function.Surjective M ∧ ∀ δ,
          (fderiv ℝ (TR.stripMap a' b') (c, ξ')).comp
              (inr ℝ P _) (G δ) =
            M ((fderiv ℝ (TR.stripMap a b) (c, ξ)).comp
              (inr ℝ P _) δ) := by
  set τ := transition Φ Ψ'
  set τ' := transition Φ' Ψ
  have hO : IsOpen (transitionDomain Φ V W') :=
    isOpen_transitionDomain h.isChartFamily h'.isChartFamily
  have hτ : ContDiffOn ℝ ∞ τ (transitionDomain Φ V W') :=
    contDiffOn_transition h.isChartFamily h'.isChartFamily
  have hball : ∀ q, CR.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    let ⟨_, hr, hle⟩ := hξ.1
    mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  have hball' : ∀ q, CR.rep ξ' q ∈ ball (0 : Fin d → ℂ) ρ' := fun q =>
    let ⟨_, hr, hle⟩ := hξ'.1
    mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  have hgraph : ∀ q ∈ strip, (q, CR.rep ξ q) ∈ transitionDomain Φ V W' ∧
      τ (q, CR.rep ξ q) = CR.rep ξ' q := fun q hq => transition_rep h h' hξ hξ' hq
  have hgraph' : ∀ q ∈ strip, (q, CR.rep ξ' q) ∈ transitionDomain Φ' V' W :=
    fun q hq => (transition_rep h' h hξ' hξ hq).1
  have hsm := contDiffOn_rep_of_isSectionOf h hu hξ
  have hjet := ae_jet_eq_transitionJet h h' hu hξ hξ'
  have hend : ∀ ε > 0, ∃ T : ℝ, ∀ q ∈ strip, T ≤ |q.2| → ‖CR.rep ξ q‖ ≤ ε :=
    fun ε hε => TR.exists_norm_rep_le_of_large hp hp' ξ hε
  have hend' : ∀ ε > 0, ∃ T : ℝ, ∀ q ∈ strip, T ≤ |q.2| → ‖CR.rep ξ' q‖ ≤ ε :=
    fun ε hε => TR.exists_norm_rep_le_of_large hp hp' ξ' hε
  have hreal : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → ∀ w ∈ realVectors d,
      fderiv ℝ τ (q, CR.rep ξ q) (0, w) ∈ realVectors d := by
    rintro ⟨s, t⟩ hq he w hw
    have hv' : τ ((s, t), CR.rep ξ (s, t)) ∈ ball 0 ρ' := by
      rw [(hgraph _ hq).2]
      exact hball' _
    rcases he with hs | hs <;> obtain rfl : s = _ := hs
    · exact fderiv_transition_mem_realVectors h.isChartFamily h'.isChartFamily
        (h.edge_zero t) (h'.edge_zero t) (hball _) (CR.rep_mem_left ξ t) (hgraph _ hq).1 hv' hw
    · exact fderiv_transition_mem_realVectors h.isChartFamily h'.isChartFamily
        (h.edge_one t) (h'.edge_one t) (hball _) (CR.rep_mem_right ξ t) (hgraph _ hq).1 hv' hw
  obtain ⟨C, hC⟩ := exists_bound_transition h h' (CR.continuousOn_rep ξ)
    (fun q hq => (hgraph q hq).1) hend
  obtain ⟨C', hC'⟩ := exists_bound_transition h' h (CR.continuousOn_rep ξ') hgraph' hend'
  have hinv : ∀ q ∈ strip, ∀ w, fderiv ℝ τ' (q, CR.rep ξ' q)
      (0, fderiv ℝ τ (q, CR.rep ξ q) (0, w)) = w := fun q hq w => by
    rw [← (hgraph q hq).2]
    exact fderiv_transition_fderiv_transition h.isChartFamily h'.isChartFamily
      (hgraph q hq).1 w
  have hinj : ∀ q ∈ strip, Function.Injective fun w => fderiv ℝ τ (q, CR.rep ξ q) (0, w) :=
    fun q hq => Function.LeftInverse.injective
      (g := fun w => fderiv ℝ τ' (q, CR.rep ξ' q) (0, w)) (hinv q hq)
  obtain ⟨G, hG, hGe⟩ := exists_transitionMap hO hτ (fun q hq => (hgraph q hq).1) hsm ⟨C, hC⟩
    hreal hp hp'
  replace hG := hG hinj
  let L : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun q => (fderiv ℝ τ (q, CR.rep ξ q)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))
  let L' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun q => (fderiv ℝ τ' (q, CR.rep ξ' q)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))
  have hLc : ContinuousOn L strip :=
    ((hτ.continuousOn_fderiv_of_isOpen hO (by simp)).comp
      (continuousOn_id.prodMk (CR.continuousOn_rep ξ))
      fun q hq => (hgraph q hq).1).clm_comp continuousOn_const
  have hLc' : ContinuousOn L' strip :=
    (((contDiffOn_transition h'.isChartFamily h.isChartFamily).continuousOn_fderiv_of_isOpen
      (isOpen_transitionDomain h'.isChartFamily h.isChartFamily) (by simp)).comp
      (continuousOn_id.prodMk (CR.continuousOn_rep ξ')) hgraph').clm_comp continuousOn_const
  have hone : ‖(inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun w => by simp [Prod.norm_def]
  have hLb : ∃ C, ∀ q ∈ strip, ‖L q‖ ≤ C := ⟨C, fun q hq => (opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hone).trans (hC q hq).1)⟩
  have hLb' : ∃ C, ∀ q ∈ strip, ‖L' q‖ ≤ C := ⟨C', fun q hq => (opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hone).trans (hC' q hq).1)⟩
  have hs := TR.stripMap_ae hp hp' hab (z := (c, ξ)) ⟨hc, hξ.1⟩
  have hs' := TR.stripMap_ae hp hp' hab' (z := (c, ξ')) ⟨hc, hξ'.1⟩
  have hds := fderiv_stripMap_inr_ae hp hp' hab hc hξ.1
  have hds' := fderiv_stripMap_inr_ae hp hp' hab' hc hξ'.1
  -- the expression in the second family
  have hexpr : ∀ q ∈ strip, ∀ z : TR.Jet d, (q, z.1) ∈ transitionDomain Φ V W' →
      TR.jetExpr a' b' q (c, transitionJet τ q z) =
        fderiv ℝ τ (q, z.1) (0, TR.jetExpr a b q (c, z)) := fun q hq z hz => by
    simp only [TR.jetExpr, (hK q hq _).1, (hK q hq _).2, (hK' q hq _).1, (hK' q hq _).2]
    exact chart_expression_transition h.isChartFamily h'.isChartFamily (K q) hz z.2.1 z.2.2
  have hexpr0 : ∀ᵐ q ∂volume.restrict strip, q ∈ strip ∧ (CR.jet ξ q).1 = CR.rep ξ q ∧
      (q, (CR.jet ξ q).1) ∈ transitionDomain Φ V W' ∧
      TR.jetExpr a b q (c, CR.jet ξ q) = 0 := by
    rw [hzero] at hs
    filter_upwards [hs, Lp.coeFn_zero (Fin d → ℂ) p (volume.restrict strip), CR.rep_ae_eq ξ,
      CR.ae_mem_strip]
      with q hq₁ hq₂ hq₃ hq₄
    exact ⟨hq₄, hq₃, hq₃.symm ▸ (hgraph q hq₄).1, hq₁.symm.trans hq₂⟩
  have hzero' : TR.stripMap a' b' (c, ξ') = 0 := by
    refine Lp.ext ?_
    filter_upwards [hs', hjet, hexpr0, Lp.coeFn_zero (Fin d → ℂ) p (volume.restrict strip)]
      with q h₁ h₂ h₃ h₄
    rw [h₁, h₄, h₂, hexpr q h₃.1 _ h₃.2.2.1, h₃.2.2.2]
    exact map_zero (fderiv ℝ τ (q, (CR.jet ξ q).1))
  refine ⟨hzero', G, CR.coeffMap L, hG, fun f => ⟨CR.coeffMap L' f, Lp.ext ?_⟩,
    fun δ => Lp.ext ?_⟩
  · filter_upwards [CR.coeffMap_ae_eq hLc hLb (CR.coeffMap (p := p) L' f),
      CR.coeffMap_ae_eq hLc' hLb' f, CR.ae_mem_strip] with q h₁ h₂ hq
    refine h₁.trans ?_
    rw [h₂]
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective
      (f := (L q : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ))) (hinj q hq) (f q)
    refine (congrArg (fun a => L q (L' q a)) hw.symm).trans ?_
    exact (congrArg (L q) (hinv q hq w)).trans hw
  filter_upwards [hds' (G δ), hds δ, CR.coeffMap_ae_eq (p := p) hLc hLb _, hGe δ, hjet, hexpr0]
    with q h₁ h₂ h₃ h₄ h₅ h₆
  have hq := h₆.1
  have hrep := h₆.2.1
  have hm := h₆.2.2.1
  have he := h₆.2.2.2
  refine h₁.trans (Eq.trans ?_ h₃.symm)
  refine Eq.trans ?_ (congrArg (L q) h₂.symm)
  rw [h₄, h₅]
  have hdiff : DifferentiableAt ℝ
      (fun z => TR.jetExpr a' b' q (c, z))
      (transitionJet τ q (CR.jet ξ q)) := by
    refine differentiableAt_jetExpr_right hab' hc hq ?_
    show τ (q, (CR.jet ξ q).1) ∈ ball 0 ρ'
    rw [hrep, (hgraph q hq).2]
    exact hball' q
  refine (fderiv_expression_transition hO hτ hm (fun z hz => hexpr q hq z hz)
    (differentiableAt_jetExpr_right hab hc hq (hrep ▸ hball q)) hdiff he _).trans ?_
  simp only [L, ContinuousLinearMap.comp_apply, inr_apply, hrep]

/-- **Regularity does not depend on the chart family.**  A disc that is smooth inside and is a
section of two chart families with the same ends, a regular zero in the first, is a regular zero
in the second, and the kernels of the two linearisations are isomorphic.  The paths `K` of
structures may depend on the point of the strip. -/
theorem isRegularZero_transition (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (h' : TR.IsDiscChart Tα Tβ x y Φ' Ψ' V' W' ρ' R')
    (hab : TR.IsStripCoeff U ρ R₁ a b)
    (hab' : TR.IsStripCoeff U ρ' R₁' a' b') (hc : c ∈ U)
    (hK : ∀ q ∈ strip, ∀ v, a q (c, v) = GLUB.chartA Φ (K q) (q, v) ∧
      b q (c, v) = GLUB.chartB Φ (K q) (q, v))
    (hK' : ∀ q ∈ strip, ∀ v, a' q (c, v) = GLUB.chartA Φ' (K q) (q, v) ∧
      b' q (c, v) = GLUB.chartB Φ' (K q) (q, v))
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hξ : TR.IsSectionOf Φ ρ ξ u) (hξ' : TR.IsSectionOf Φ' ρ' ξ' u)
    (hreg : TR.IsRegularZero a b (c, ξ)) :
    TR.IsRegularZero a' b' (c, ξ') ∧
      Nonempty (((fderiv ℝ (TR.stripMap a' b') (c, ξ')).comp
          (inr ℝ P _)).ker ≃ₗ[ℝ]
        ((fderiv ℝ (TR.stripMap a b) (c, ξ)).comp
          (inr ℝ P _)).ker) := by
  obtain ⟨hzero', G, M, hG, hM, hGM⟩ :=
    exists_conjugation hp hp' h h' hab hab' hc hK hK' hu hξ hξ' hreg.1
  obtain ⟨-, G', M', hG', -, hGM'⟩ :=
    exists_conjugation hp hp' h' h hab' hab hc hK' hK hu hξ' hξ hzero'
  refine ⟨⟨hzero', fun f => ?_⟩, ?_⟩
  · obtain ⟨g, rfl⟩ := hM f
    obtain ⟨δ, rfl⟩ := hreg.2 g
    exact ⟨G δ, hGM δ⟩
  have := Module.Free.of_divisionRing ℝ
    ((fderiv ℝ (TR.stripMap a b) (c, ξ)).comp (inr ℝ P _)).ker
  have := Module.Free.of_divisionRing ℝ
    ((fderiv ℝ (TR.stripMap a' b') (c, ξ')).comp (inr ℝ P _)).ker
  refine nonempty_linearEquiv_of_rank_eq (le_antisymm ?_ ?_)
  · refine LinearMap.rank_le_of_injective (G'.restrict fun δ hδ => LinearMap.mem_ker.2 ?_)
      fun δ δ' he => Subtype.ext (hG' (congrArg Subtype.val he))
    exact (hGM' δ).trans ((congrArg M' (LinearMap.mem_ker.1 hδ)).trans (map_zero M'))
  · refine LinearMap.rank_le_of_injective (G.restrict fun δ hδ => LinearMap.mem_ker.2 ?_)
      fun δ δ' he => Subtype.ext (hG (congrArg Subtype.val he))
    exact (hGM δ).trans ((congrArg M (LinearMap.mem_ker.1 hδ)).trans (map_zero M))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- A regular disc is regular in every chart family in which it is a section. -/
theorem isRegularZero_of_isRegularDisc [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hp : 2 < p)
    (hp' : p ≠ ⊤) {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀)
    (hβ : ∀ z ∈ Tβ, ∃ G, TorusChart.IsStraightening J₀ z Tβ (TorusChart.coordIm d) G)
    (hα : ∀ z ∈ Tα, ∃ G, TorusChart.IsStraightening J₀ z Tα (TorusChart.coordIm d) G)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hreg : TR.IsRegularDisc p J₀ Tα Tβ x y u)
    (h' : TR.IsDiscChart Tα Tβ x y Φ' Ψ' V' W' ρ' R') (hξ' : TR.IsSectionOf Φ' ρ' ξ' u) :
    TR.IsRegularZero (TR.chartLead Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J₀)
      (TR.chartZero Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J₀) (0, ξ') := by
  obtain ⟨Φ₁, Ψ₁, V₁, W₁, ρ₁, S₁, h₁, ξ₁, hξ₁, hreg₁⟩ := hreg
  have hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : EuclideanSpace ℝ (Fin 0) × (ℝ × (Fin d → ℂ)) =>
        PathCoefficients.coefficients J₀ x₀ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := fun x₀ =>
    (PathCoefficients.contDiffOn_coefficients hJ.2 x₀).comp contDiff_snd.contDiffOn
      fun b hb => hb.2
  exact (isRegularZero_transition hp hp' h₁ h'
    (TR.isStripCoeff_chart h₁ isOpen_univ (fun _ => J₀) (fun _ _ => hJ) hsm (fun _ _ => hβ)
      fun _ _ => hα)
    (TR.isStripCoeff_chart h' isOpen_univ (fun _ => J₀) (fun _ _ => hJ) hsm (fun _ _ => hβ)
      fun _ _ => hα)
    (mem_univ _) (K := fun _ => J₀) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
    hu hξ₁ hξ' hreg₁).1

end FloerAnalysis.GLUA
