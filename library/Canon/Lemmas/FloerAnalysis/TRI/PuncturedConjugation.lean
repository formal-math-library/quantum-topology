/-
A bounded change of charts conjugates two equations on the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.RegularTransport
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedMultiplier
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular

/-!
# Equations on the punctured strip in two chart families

Two families of inverse charts give two sets of coefficients of one equation.  If along a section
`ξ` the change of charts gives `ξ'`, keeps real vectors on the edges and has a fibre derivative
that is bounded together with its scaled derivative, then multiplication by this fibre derivative
conjugates the linearisations at the two sections.  So both are regular zeros or neither is, with
isomorphic kernels.

## Main definitions

* `FloerAnalysis.Punctured.scaleJet`: stored jets from classical ones.
* `FloerAnalysis.Punctured.IsBoundedChange`: the hypotheses on the change along a section.

## Main results

* `FloerAnalysis.Punctured.exists_graphMap`: multiplication by a bounded field along a section.
* `FloerAnalysis.Punctured.exists_conjugation`: the conjugation.
* `FloerAnalysis.Punctured.isRegularZero_change`: regularity in both families.
-/

open MeasureTheory Set Filter Metric ContinuousLinearMap HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ}

/-- The jet with scaled derivatives. -/
def scaleJet (σ : ℝ) : TR.Jet d →L[ℝ] TR.Jet d :=
  (fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).prod
    (σ • snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))

/-- The value of the scaling. -/
theorem scaleJet_apply (σ : ℝ) (z : TR.Jet d) :
    scaleJet σ z = (z.1, σ • z.2.1, σ • z.2.2) :=
  rfl

/-- The inverse scaling. -/
theorem scaleJet_inv {σ : ℝ} (hσ : σ ≠ 0) (z : TR.Jet d) : scaleJet σ (scaleJet σ⁻¹ z) = z := by
  simp [scaleJet_apply, smul_smul, hσ]

section Slice

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {C : Finset ℝ} {U : Set P} {ρ R : ℝ}
  {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The stored expression is the scale times the classical one. -/
theorem jetExpr_scaleJet (x : ℝ × ℝ) (c : P) (z : TR.Jet d) :
    TR.jetExpr a (scaledZero C b) x (c, scaleJet (scale C x) z) =
      scale C x • TR.jetExpr a b x (c, z) := by
  simp [TR.jetExpr, scaleJet_apply, scaledZero, smul_add]

/-- Both expressions are differentiable in the parameter and the jet. -/
theorem differentiableAt_jetExpr (h : IsPuncturedCoeff C U ρ R a b) {c : P} (hc : c ∈ U)
    {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) {z : TR.Jet d}
    (hz : z.1 ∈ ball (0 : Fin d → ℂ) ρ) :
    DifferentiableAt ℝ (TR.jetExpr a b x) (c, z) ∧
      DifferentiableAt ℝ (TR.jetExpr a (scaledZero C b) x) (c, z) := by
  have hι : ContDiff ℝ ∞ fun q : P × (Fin d → ℂ) => (x, q) := contDiff_const.prodMk contDiff_id
  have hmaps : MapsTo (fun q : P × (Fin d → ℂ) => (x, q)) (U ×ˢ ball 0 ρ)
      (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) := fun q hq => ⟨hx, hq⟩
  have hn : U ×ˢ ball (0 : Fin d → ℂ) ρ ∈ 𝓝 (c, z.1) :=
    (h.isOpen.prod isOpen_ball).mem_nhds ⟨hc, hz⟩
  have ha : DifferentiableAt ℝ (a x) (c, z.1) :=
    ((h.contDiffOn_lead.comp hι.contDiffOn hmaps).contDiffAt hn).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ (b x) (c, z.1) :=
    ((h.contDiffOn_zero.comp hι.contDiffOn hmaps).contDiffAt hn).differentiableAt (by simp)
  have hπ : DifferentiableAt ℝ (fun q : P × TR.Jet d => (q.1, q.2.1)) (c, z) := by fun_prop
  have hlead : DifferentiableAt ℝ
      (fun q : P × TR.Jet d => q.2.2.1 + a x (q.1, q.2.1) q.2.2.2) (c, z) :=
    (differentiableAt_snd.snd.fst).add ((ha.comp (c, z) hπ).clm_apply
      differentiableAt_snd.snd.snd)
  exact ⟨hlead.add (hb.comp (c, z) hπ), hlead.add ((hb.comp (c, z) hπ).const_smul (scale C x))⟩

/-- The derivative of the stored expression on scaled jets is the scaled one of the classical
expression. -/
theorem fderiv_jetExpr_scaleJet (h : IsPuncturedCoeff C U ρ R a b) {c : P} (hc : c ∈ U)
    {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) {z : TR.Jet d}
    (hz : z.1 ∈ ball (0 : Fin d → ℂ) ρ) (δ : TR.Jet d) :
    fderiv ℝ (fun z => TR.jetExpr a (scaledZero C b) x (c, z)) (scaleJet (scale C x) z)
        (scaleJet (scale C x) δ) =
      scale C x • fderiv ℝ (fun z => TR.jetExpr a b x (c, z)) z δ := by
  have hF : DifferentiableAt ℝ (fun z => TR.jetExpr a (scaledZero C b) x (c, z))
      (scaleJet (scale C x) z) :=
    ((differentiableAt_jetExpr h hc hx (z := scaleJet (scale C x) z) hz).2).comp
      (scaleJet (scale C x) z) (hasFDerivAt_prodMk_right c _).differentiableAt
  have hf : DifferentiableAt ℝ (fun z => TR.jetExpr a b x (c, z)) z :=
    (differentiableAt_jetExpr h hc hx hz).1.comp z (hasFDerivAt_prodMk_right c z).differentiableAt
  exact congrArg (fun T : TR.Jet d →L[ℝ] (Fin d → ℂ) => T δ)
    (((hF.hasFDerivAt.comp z (scaleJet (scale C x)).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (jetExpr_scaleJet x c z).symm)).unique
        (hf.hasFDerivAt.const_smul (scale C x)))

/-- At a zero of the classical expression the derivatives of the two stored expressions are
related as the expressions are. -/
theorem fderiv_jetExpr_change {U' : Set P} {ρ' R' : ℝ} {a' : TR.LeadCoeff d P}
    {b' : TR.ZeroCoeff d P} {O : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {τ : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ} (hO : IsOpen O) (hτ : ContDiffOn ℝ ∞ τ O)
    (h : IsPuncturedCoeff C U ρ R a b) (h' : IsPuncturedCoeff C U' ρ' R' a' b') {c : P}
    (hc : c ∈ U) (hc' : c ∈ U') {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) {z : TR.Jet d}
    (hz : z.1 ∈ ball (0 : Fin d → ℂ) ρ) (hz' : τ (x, z.1) ∈ ball (0 : Fin d → ℂ) ρ')
    (hm : (x, z.1) ∈ O)
    (hexpr : ∀ z : TR.Jet d, (x, z.1) ∈ O →
      TR.jetExpr a' b' x (c, GLUA.transitionJet τ x z) =
        fderiv ℝ τ (x, z.1) (0, TR.jetExpr a b x (c, z)))
    (h0 : TR.jetExpr a b x (c, z) = 0) (δ : TR.Jet d) :
    fderiv ℝ (fun z => TR.jetExpr a' (scaledZero C b') x (c, z))
        (scaleJet (scale C x) (GLUA.transitionJet τ x z))
        (scaleJet (scale C x) (fderiv ℝ (GLUA.transitionJet τ x) z δ)) =
      (fderiv ℝ τ (x, z.1)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))
        (fderiv ℝ (fun z => TR.jetExpr a (scaledZero C b) x (c, z)) (scaleJet (scale C x) z)
          (scaleJet (scale C x) δ)) := by
  set L := (fderiv ℝ τ (x, z.1)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))
  refine (fderiv_jetExpr_scaleJet h' hc' hx (z := GLUA.transitionJet τ x z) hz'
    (fderiv ℝ (GLUA.transitionJet τ x) z δ)).trans (Eq.trans ?_
      (congrArg L (fderiv_jetExpr_scaleJet h hc hx hz δ)).symm)
  refine Eq.trans (congrArg (scale C x • ·) ?_) (L.map_smul _ _).symm
  exact GLUA.fderiv_expression_transition hO hτ hm hexpr
    ((differentiableAt_jetExpr h hc hx hz).1.comp z
      (hasFDerivAt_prodMk_right c z).differentiableAt)
    ((differentiableAt_jetExpr h' hc' hx (z := GLUA.transitionJet τ x z) hz').1.comp
      (GLUA.transitionJet τ x z)
      (hasFDerivAt_prodMk_right c (GLUA.transitionJet τ x z)).differentiableAt) h0 δ

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced C}

/-- The derivative of the equation in the section is the pointwise derivative in the jet. -/
theorem fderiv_puncturedMap_inr_ae [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsPuncturedCoeff C U ρ R a b) {c : P} (hc : c ∈ U) {ξ : PuncturedSections d hC p}
    (hξ : ∃ r < ρ, ∀ q, ‖rep ξ q‖ ≤ r) (δ : PuncturedSections d hC p) :
    (fderiv ℝ (puncturedMap a b) (c, ξ)).comp (inr ℝ P (PuncturedSections d hC p)) δ
      =ᵐ[puncturedMeasure C] fun x =>
        fderiv ℝ (fun z => TR.jetExpr a (scaledZero C b) x (c, z))
          ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x)
          ((δ : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  filter_upwards [fderiv_puncturedMap_ae hp hp' h
    (show (c, ξ) ∈ puncturedDomain U ρ from ⟨hc, hξ⟩) (0, δ), ae_mem_puncturedStrip C,
    rep_ae_eq ξ] with x h₁ hx h₂
  refine h₁.trans ?_
  set z : TR.Jet d := (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x
  have hz : z.1 ∈ ball (0 : Fin d → ℂ) ρ := by
    obtain ⟨r, hr, hle⟩ := hξ
    exact mem_ball_zero_iff.2 (((congrArg norm h₂).trans_le (hle x)).trans_lt hr)
  have hd : HasFDerivAt (fun z => TR.jetExpr a (scaledZero C b) x (c, z))
      ((fderiv ℝ (TR.jetExpr a (scaledZero C b) x) (c, z)).comp (inr ℝ P (TR.Jet d))) z :=
    (differentiableAt_jetExpr h hc hx hz).2.hasFDerivAt.comp z (hasFDerivAt_prodMk_right c z)
  rw [hd.fderiv]
  rfl

end Slice

/-- Multiplication of `L^p` classes by a field that is continuous inside and bounded. -/
theorem exists_mulMap {C : Finset ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hL : ContinuousOn L (interior strip))
    (hb : ∃ B, ∀ x ∈ interior strip, ‖L x‖ ≤ B) :
    ∃ M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C),
      ∀ f, ⇑(M f) =ᵐ[puncturedMeasure C] fun x => L x (f x) := by
  obtain ⟨B, hB⟩ := hb
  have hmem : MemLp L ⊤ (puncturedMeasure C) := by
    refine memLp_top_of_bound (AEStronglyMeasurable.mono_ac
      (withDensity_absolutelyContinuous _ _) ?_) B
      ((ae_mem_interior C).mono fun x hx => hB x hx)
    rw [← Measure.restrict_congr_set interior_strip_ae_eq]
    exact hL.aestronglyMeasurable isOpen_interior.measurableSet
  refine ⟨(ContinuousLinearMap.id ℝ ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))).holderL (puncturedMeasure C)
    ⊤ p p (hmem.toLp L), fun f => ?_⟩
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := p)
    (ContinuousLinearMap.id ℝ ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) (hmem.toLp L) f,
    hmem.coeFn_toLp] with x h₁ h₂
  rw [ContinuousLinearMap.holderL_apply_apply, h₁, h₂]
  rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The derivative of the change of charts along the fibre. -/
def fibreField (τ : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ) (q : (ℝ × ℝ) × (Fin d → ℂ)) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (fderiv ℝ τ q).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))

/-- Along `ξ` the change from `Φ` to the family with inverse `Ψ'` gives `ξ'`, keeps real vectors
on the edges, and its fibre derivative, the fibre derivative of that and the scaled derivative
along the strip of that are bounded. -/
structure IsBoundedChange (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ' : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W' : Set ((ℝ × ℝ) × X))
    (ξ ξ' : PuncturedSections d hC p) : Prop where
  mem : ∀ x ∈ puncturedStrip C, (x, rep ξ x) ∈ GLUA.transitionDomain Φ V W'
  eq_rep : ∀ x ∈ puncturedStrip C, GLUA.transition Φ Ψ' (x, rep ξ x) = rep ξ' x
  bounded : ∃ B : ℝ, ∀ x ∈ interior strip,
    ‖fibreField (GLUA.transition Φ Ψ') (x, rep ξ x)‖ ≤ B ∧
      ‖(fderiv ℝ (fibreField (GLUA.transition Φ Ψ')) (x, rep ξ x)).comp
        (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
      scale C x * ‖(fderiv ℝ (fibreField (GLUA.transition Φ Ψ')) (x, rep ξ x)).comp
        (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B
  real : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → ∀ w ∈ realVectors d,
    fderiv ℝ (GLUA.transition Φ Ψ') (x, rep ξ x) (0, w) ∈ realVectors d

/-- The derivative of a smooth map along a section. -/
theorem fderiv_graph {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set ((ℝ × ℝ) × (Fin d → ℂ))} {f : (ℝ × ℝ) × (Fin d → ℂ) → F} {ξ : ℝ × ℝ → Fin d → ℂ}
    {x : ℝ × ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hξ : DifferentiableAt ℝ ξ x)
    (hm : (x, ξ x) ∈ O) (e : ℝ × ℝ) :
    fderiv ℝ (fun y => f (y, ξ y)) x e = fderiv ℝ f (x, ξ x) (e, fderiv ℝ ξ x e) := by
  have h := ((hf.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun y => (y, ξ y)) x ((hasFDerivAt_id x).prodMk hξ.hasFDerivAt)
  exact congrArg (fun T : ℝ × ℝ →L[ℝ] F => T e) h.fderiv

section Field

variable {O : Set ((ℝ × ℝ) × (Fin d → ℂ))} {τ : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ}
  {ξ : ℝ × ℝ → Fin d → ℂ} (hO : IsOpen O) (hτ : ContDiffOn ℝ ∞ τ O) {x : ℝ × ℝ}
  (hξ : DifferentiableAt ℝ ξ x) (hm : (x, ξ x) ∈ O)

include hO hτ hξ hm

/-- The derivative of the fibre field along a section. -/
theorem fderiv_fibreField_graph (e : ℝ × ℝ) :
    fderiv ℝ (fun y => fibreField τ (y, ξ y)) x e =
      fderiv ℝ (fibreField τ) (x, ξ x) (e, fderiv ℝ ξ x e) :=
  fderiv_graph hO ((hτ.fderiv_of_isOpen hO le_rfl).clm_comp contDiffOn_const) hξ hm e

/-- Multiplication by the fibre field is the derivative of the action of the change on jets, in
stored jets. -/
theorem fieldJet_scaleJet (σ : ℝ) (δ : TR.Jet d) :
    fieldJet (fibreField τ (x, ξ x)) (σ • fderiv ℝ (fun y => fibreField τ (y, ξ y)) x)
        (scaleJet σ δ) =
      scaleJet σ (fderiv ℝ (GLUA.transitionJet τ x)
        (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1)) δ) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ τ) O := hτ.fderiv_of_isOpen hO le_rfl
  have hD : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) (x, ξ x)) (x, ξ x) :=
    ((hd.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have hF : ∀ w a, fderiv ℝ (fibreField τ) (x, ξ x) w a =
      fderiv ℝ (fderiv ℝ τ) (x, ξ x) (0, a) w := fun w a => by
    have hG : HasFDerivAt (fibreField τ) _ (x, ξ x) :=
      hD.clm_comp (hasFDerivAt_const (inr ℝ (ℝ × ℝ) (Fin d → ℂ)) (x, ξ x))
    rw [hG.fderiv]
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, zero_apply,
      map_zero, zero_add, ContinuousLinearMap.flip_apply, compL_apply]
    exact ((hτ.contDiffAt (hO.mem_nhds hm)).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) _ _
  rw [(GLUA.fderiv_transitionJet hO hτ (z := (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1)))
    hm).2]
  simp only [fieldJet, scaleJet_apply, smul_apply, fderiv_fibreField_graph hO hτ hξ hm, hF,
    map_smul, smul_add]
  simp only [fibreField, ContinuousLinearMap.comp_apply, inr_apply]
  exact Prod.ext rfl (Prod.ext (add_comm _ _) (add_comm _ _))

end Field

variable {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)}
  {ξ ξ' : PuncturedSections d hC p}

/-- Multiplication by a smooth field along a section is a linear map of sections when the field,
its derivative along the fibre and the scaled one along the strip are bounded there. -/
theorem exists_graphMap (hp : 2 < p) (hp' : p ≠ ⊤) {O : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {F : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hO : IsOpen O)
    (hG : ContDiffOn ℝ ∞ F O) (hsm : ContDiffOn ℝ ∞ (rep ξ) (interior strip))
    (hmem : ∀ x ∈ puncturedStrip C, (x, rep ξ x) ∈ O)
    (hb : ∃ B : ℝ, ∀ x ∈ interior strip, ‖F (x, rep ξ x)‖ ≤ B ∧
      ‖(fderiv ℝ F (x, rep ξ x)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
      scale C x * ‖(fderiv ℝ F (x, rep ξ x)).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B)
    (hreal : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → ∀ w ∈ realVectors d,
      F (x, rep ξ x) w ∈ realVectors d)
    (hinj : ∀ x ∈ interior strip, Function.Injective (F (x, rep ξ x))) :
    ∃ G : PuncturedSections d hC p →ₗ[ℝ] PuncturedSections d hC p, Function.Injective G ∧
      ∀ δ, ∀ᵐ x ∂puncturedMeasure C,
        (G δ : Lp (TR.Jet d) p (puncturedMeasure C)) x =
          fieldJet (F (x, rep ξ x)) (scale C x • fderiv ℝ (fun y => F (y, rep ξ y)) x)
            ((δ : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  have hGs : ContDiffOn ℝ ∞ (fun y => F (y, rep ξ y)) (interior strip) :=
    hG.comp (contDiffOn_id.prodMk hsm) fun y hy => hmem y (interior_strip_subset hy)
  have hGc : ContinuousOn (fun y => F (y, rep ξ y)) (puncturedStrip C) :=
    hG.continuousOn.comp (continuousOn_id.prodMk (continuousOn_rep ξ)) hmem
  refine exists_multiplierMap hGs hGc hreal (fun δ => ?_) ((ae_mem_interior C).mono hinj)
  obtain ⟨B, hB⟩ := hb
  obtain ⟨K, hK, hKb⟩ := exists_norm_rep_le (d := d) (hC := hC) hp hp'
  set z := (δ : Lp (TR.Jet d) p (puncturedMeasure C))
  set T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun y => F (y, rep ξ y)
  have hmz := Lp.aestronglyMeasurable z
  have hmeas : ∀ {E : Type} [NormedAddCommGroup E] {f : ℝ × ℝ → E},
      ContinuousOn f (interior strip) → AEStronglyMeasurable f (puncturedMeasure C) := by
    intro E _ f hf
    refine AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _) ?_
    rw [← Measure.restrict_congr_set interior_strip_ae_eq]
    exact hf.aestronglyMeasurable isOpen_interior.measurableSet
  have hTm := hmeas hGs.continuousOn
  have hDm : ∀ e : ℝ × ℝ, AEStronglyMeasurable (fun x => fderiv ℝ T x e) (puncturedMeasure C) :=
    fun e => hmeas ((hGs.continuousOn_fderiv_of_isOpen isOpen_interior (by simp)).clm_apply
      continuousOn_const)
  have happ : ∀ {L : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : ℝ × ℝ → Fin d → ℂ},
      AEStronglyMeasurable L (puncturedMeasure C) → AEStronglyMeasurable a (puncturedMeasure C) →
        AEStronglyMeasurable (fun x => L x (a x)) (puncturedMeasure C) := fun hL ha =>
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hL.prodMk ha)
  have hσm := ((measurable_scale C).1.aestronglyMeasurable (μ := puncturedMeasure C))
  have hm : AEStronglyMeasurable (fun x => fieldJet (T x) (scale C x • fderiv ℝ T x) (z x))
      (puncturedMeasure C) := by
    simp only [fieldJet, smul_apply]
    exact (happ hTm hmz.fst).prodMk
      (((happ hTm hmz.snd.fst).add (hσm.smul (happ (hDm (1, 0)) hmz.fst))).prodMk
        ((happ hTm hmz.snd.snd).add (hσm.smul (happ (hDm (0, 1)) hmz.fst))))
  set N := B + B + B * (K * ‖δ‖)
  refine ((Lp.memLp z).norm.add
    (Lp.memLp (ξ : Lp (TR.Jet d) p (puncturedMeasure C))).norm |>.const_mul N).mono hm ?_
  filter_upwards [ae_mem_interior C, rep_ae_eq δ,
    jet_ae_eq_fderiv ξ ((hsm.of_le (by simp)).mono fun x hx => by
      rwa [interior_strip_eq_openStrip])] with x hx hδ hjet
  obtain ⟨hB₀, hB₁, hB₂⟩ := hB x hx
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB₀
  obtain ⟨hσ0, hσ1, -⟩ := scale_spec C x
  have hd : DifferentiableAt ℝ (rep ξ) x :=
    (hsm.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt (by simp)
  set j := z x
  set k := (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x
  have hv : ‖j.1‖ ≤ ‖j‖ := _root_.norm_fst_le j
  have hvK : ‖j.1‖ ≤ K * ‖δ‖ := (congrArg norm hδ).trans_le (hKb δ x)
  have hder : ∀ (e : ℝ × ℝ), ‖e‖ ≤ 1 → ‖scale C x • fderiv ℝ (rep ξ) x e‖ ≤ ‖k‖ →
      ‖scale C x • fderiv ℝ T x e j.1‖ ≤ B * ‖j‖ + B * (K * ‖δ‖) * ‖k‖ := by
    intro e he hk
    set D := fderiv ℝ F (x, rep ξ x)
    have hsplit : scale C x • fderiv ℝ T x e j.1 =
        scale C x • (D.comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))) e j.1 +
          (D.comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))) (scale C x • fderiv ℝ (rep ξ) x e) j.1 := by
      rw [fderiv_graph hO hG hd (hmem x (interior_strip_subset hx)), map_smul,
        smul_apply, ← smul_add]
      simp only [ContinuousLinearMap.comp_apply, inl_apply, inr_apply, ← add_apply, ← map_add,
        Prod.mk_add_mk, add_zero, zero_add]
      rfl
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg hσ0.le]
      have h₁ : ‖(D.comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))) e j.1‖ ≤
          ‖D.comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ * ‖j‖ := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul ?_ hv (norm_nonneg _) (opNorm_nonneg _))
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_right (opNorm_nonneg _) he)
      refine (mul_le_mul_of_nonneg_left h₁ hσ0.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hB₂ (norm_nonneg _)
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hB₁ hk (norm_nonneg _) hB0)) hvK (norm_nonneg _) (by positivity)).trans ?_
      exact le_of_eq (by ring)
  have hTle : ∀ w : Fin d → ℂ, ‖w‖ ≤ ‖j‖ → ‖T x w‖ ≤ B * ‖j‖ := fun w hw =>
    ((T x).le_of_opNorm_le hB₀ w).trans (mul_le_mul_of_nonneg_left hw hB0)
  have hk1 : k.2.1 = scale C x • fderiv ℝ (rep ξ) x (1, 0) := congrArg (fun w => w.2.1) hjet
  have hk2 : k.2.2 = scale C x • fderiv ℝ (rep ξ) x (0, 1) := congrArg (fun w => w.2.2) hjet
  have hKδ : 0 ≤ B * (K * ‖δ‖) := by positivity
  have e1 : B * ‖j‖ + (B * ‖j‖ + B * (K * ‖δ‖) * ‖k‖) ≤ N * (‖j‖ + ‖k‖) := by
    nlinarith [mul_nonneg hB0 (norm_nonneg k), mul_nonneg hKδ (norm_nonneg j)]
  rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · exact (hTle _ hv).trans (le_trans (le_add_of_nonneg_right (by positivity)) e1)
  · refine ((norm_add_le _ _).trans (add_le_add
      (hTle _ ((_root_.norm_fst_le _).trans (_root_.norm_snd_le _))) ?_)).trans e1
    rw [smul_apply]
    exact hder _ (by simp [Prod.norm_def])
      (hk1 ▸ (_root_.norm_fst_le _).trans (_root_.norm_snd_le _))
  · refine ((norm_add_le _ _).trans (add_le_add
      (hTle _ ((_root_.norm_snd_le _).trans (_root_.norm_snd_le _))) ?_)).trans e1
    rw [smul_apply]
    exact hder _ (by simp [Prod.norm_def])
      (hk2 ▸ (_root_.norm_snd_le _).trans (_root_.norm_snd_le _))

/-- Multiplication by the derivative of a bounded change is a linear map of sections. -/
theorem exists_changeMap (hp : 2 < p) (hp' : p ≠ ⊤) (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') (hT : IsBoundedChange Φ Ψ' V W' ξ ξ')
    (hsm : ContDiffOn ℝ ∞ (rep ξ) (interior strip))
    (hinj : ∀ x ∈ interior strip,
      Function.Injective (fibreField (GLUA.transition Φ Ψ') (x, rep ξ x))) :
    ∃ G : PuncturedSections d hC p →ₗ[ℝ] PuncturedSections d hC p, Function.Injective G ∧
      ∀ δ, ∀ᵐ x ∂puncturedMeasure C,
        (G δ : Lp (TR.Jet d) p (puncturedMeasure C)) x =
          fieldJet (fibreField (GLUA.transition Φ Ψ') (x, rep ξ x))
            (scale C x • fderiv ℝ (fun y => fibreField (GLUA.transition Φ Ψ') (y, rep ξ y)) x)
            ((δ : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  have hτ := GLUA.contDiffOn_transition hf hf'
  exact exists_graphMap hp hp' (GLUA.isOpen_transitionDomain hf hf')
    ((hτ.fderiv_of_isOpen (GLUA.isOpen_transitionDomain hf hf') le_rfl).clm_comp contDiffOn_const)
    hsm hT.mem hT.bounded hT.real hinj

/-- The stored jets of the two sections are those of one classical jet and of its change. -/
theorem IsBoundedChange.jet_ae_eq (hT : IsBoundedChange Φ Ψ' V W' ξ ξ')
    (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hsm : ContDiffOn ℝ ∞ (rep ξ) (interior strip))
    (hsm' : ContDiffOn ℝ ∞ (rep ξ') (interior strip)) :
    ∀ᵐ x ∂puncturedMeasure C, x ∈ interior strip ∧
      (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x =
        scaleJet (scale C x) (rep ξ x, fderiv ℝ (rep ξ) x (1, 0), fderiv ℝ (rep ξ) x (0, 1)) ∧
      (ξ' : Lp (TR.Jet d) p (puncturedMeasure C)) x =
        scaleJet (scale C x) (GLUA.transitionJet (GLUA.transition Φ Ψ') x
          (rep ξ x, fderiv ℝ (rep ξ) x (1, 0), fderiv ℝ (rep ξ) x (0, 1))) := by
  filter_upwards [jet_ae_eq_fderiv ξ ((hsm.of_le (by simp)).mono interior_strip_eq_openStrip.ge),
    jet_ae_eq_fderiv ξ' ((hsm'.of_le (by simp)).mono interior_strip_eq_openStrip.ge),
    ae_mem_interior C] with x h₁ h₂ hx
  refine ⟨hx, h₁, h₂.trans (congrArg (scaleJet (scale C x))
    (a₁ := (rep ξ' x, fderiv ℝ (rep ξ') x (1, 0), fderiv ℝ (rep ξ') x (0, 1))) ?_)⟩
  set τ := GLUA.transition Φ Ψ'
  have hxs := interior_strip_subset (C := C) hx
  have hτd : DifferentiableAt ℝ τ (x, rep ξ x) :=
    ((GLUA.contDiffOn_transition hf hf').contDiffAt
      ((GLUA.isOpen_transitionDomain hf hf').mem_nhds (hT.mem x hxs))).differentiableAt (by simp)
  have hd : HasFDerivAt (fun y => τ (y, rep ξ y)) _ x :=
    hτd.hasFDerivAt.comp (f := fun y => (y, rep ξ y)) x ((hasFDerivAt_id x).prodMk
      ((hsm.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
  have hev : rep ξ' =ᶠ[𝓝 x] fun y => τ (y, rep ξ y) :=
    mem_of_superset (isOpen_interior.mem_nhds hx) fun y hy =>
      (hT.eq_rep y (interior_strip_subset hy)).symm
  rw [hev.fderiv_eq, hd.fderiv, hev.eq_of_nhds]
  rfl

/-- The fibre derivative of a bounded change multiplies `L^p` classes. -/
theorem IsBoundedChange.exists_fieldMap (hT : IsBoundedChange Φ Ψ' V W' ξ ξ')
    (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hsm : ContDiffOn ℝ ∞ (rep ξ) (interior strip)) :
    ∃ M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C),
      ∀ f, ⇑(M f) =ᵐ[puncturedMeasure C]
        fun x => fibreField (GLUA.transition Φ Ψ') (x, rep ξ x) (f x) :=
  exists_mulMap ((((GLUA.contDiffOn_transition hf hf').fderiv_of_isOpen (m := ∞)
    (GLUA.isOpen_transitionDomain hf hf') le_rfl).clm_comp contDiffOn_const).continuousOn.comp
      (continuousOn_id.prodMk hsm.continuousOn) fun x hx => hT.mem x (interior_strip_subset hx))
    (hT.bounded.imp fun _ hB x hx => (hB x hx).1)

/-- The fibre derivatives of a change and of the change back are inverse along the sections. -/
theorem IsBoundedChange.fibreField_inverse (hT : IsBoundedChange Φ Ψ' V W' ξ ξ')
    (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip C) (w : Fin d → ℂ) :
    fibreField (GLUA.transition Φ' Ψ) (x, rep ξ' x)
      (fibreField (GLUA.transition Φ Ψ') (x, rep ξ x) w) = w := by
  simp only [fibreField, ContinuousLinearMap.comp_apply, inr_apply, ← hT.eq_rep x hx]
  exact GLUA.fderiv_transition_fderiv_transition hf hf' (hT.mem x hx) w

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
  {ρ ρ' R R' : ℝ} {a a' : TR.LeadCoeff d P} {b b' : TR.ZeroCoeff d P}
  {K : ℝ × ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {c : P}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fact (1 ≤ p)] in
/-- The two classical expressions differ by the fibre derivative of the change. -/
theorem jetExpr_change (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hK : ∀ x ∈ puncturedStrip C, ∀ v, a x (c, v) = GLUB.chartA Φ (K x) (x, v) ∧
      b x (c, v) = GLUB.chartB Φ (K x) (x, v))
    (hK' : ∀ x ∈ puncturedStrip C, ∀ v, a' x (c, v) = GLUB.chartA Φ' (K x) (x, v) ∧
      b' x (c, v) = GLUB.chartB Φ' (K x) (x, v))
    {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) {z : TR.Jet d}
    (hz : (x, z.1) ∈ GLUA.transitionDomain Φ V W') :
    TR.jetExpr a' b' x (c, GLUA.transitionJet (GLUA.transition Φ Ψ') x z) =
      fderiv ℝ (GLUA.transition Φ Ψ') (x, z.1) (0, TR.jetExpr a b x (c, z)) := by
  simp only [TR.jetExpr, GLUA.transitionJet, (hK x hx _).1, (hK x hx _).2, (hK' x hx _).1,
    (hK' x hx _).2]
  exact GLUA.chart_expression_transition hf hf' (K x) hz z.2.1 z.2.2

/-- The changed section of a zero is a zero, and the classical jets of both are zeros. -/
theorem IsBoundedChange.eq_zero (hT : IsBoundedChange Φ Ψ' V W' ξ ξ') (hp : 2 < p) (hp' : p ≠ ⊤)
    (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hab : IsPuncturedCoeff C U ρ R a b) (hab' : IsPuncturedCoeff C U ρ' R' a' b') (hc : c ∈ U)
    (hξ : ∃ r < ρ, ∀ x, ‖rep ξ x‖ ≤ r) (hξ' : ∃ r < ρ', ∀ x, ‖rep ξ' x‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (rep ξ) (interior strip))
    (hsm' : ContDiffOn ℝ ∞ (rep ξ') (interior strip))
    (hK : ∀ x ∈ puncturedStrip C, ∀ v, a x (c, v) = GLUB.chartA Φ (K x) (x, v) ∧
      b x (c, v) = GLUB.chartB Φ (K x) (x, v))
    (hK' : ∀ x ∈ puncturedStrip C, ∀ v, a' x (c, v) = GLUB.chartA Φ' (K x) (x, v) ∧
      b' x (c, v) = GLUB.chartB Φ' (K x) (x, v))
    (hzero : puncturedMap a b (c, ξ) = 0) :
    puncturedMap a' b' (c, ξ') = 0 ∧ ∀ᵐ x ∂puncturedMeasure C,
      TR.jetExpr a b x
        (c, (rep ξ x, fderiv ℝ (rep ξ) x (1, 0), fderiv ℝ (rep ξ) x (0, 1))) = 0 := by
  have hs := puncturedMap_ae hp hp' hab (z := (c, ξ)) ⟨hc, hξ⟩
  rw [hzero] at hs
  have h0 : ∀ᵐ x ∂puncturedMeasure C, TR.jetExpr a b x
      (c, (rep ξ x, fderiv ℝ (rep ξ) x (1, 0), fderiv ℝ (rep ξ) x (0, 1))) = 0 := by
    filter_upwards [hs, Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure C),
      hT.jet_ae_eq hf hf' hsm hsm'] with x h₁ h₂ h₃
    have h0 := h₁.symm.trans h₂
    rw [h₃.2.1, jetExpr_scaleJet, Pi.zero_apply, smul_eq_zero] at h0
    exact h0.resolve_left (scale_spec C x).1.ne'
  refine ⟨Lp.ext ?_, h0⟩
  filter_upwards [puncturedMap_ae hp hp' hab' (z := (c, ξ')) ⟨hc, hξ'⟩, h0,
    hT.jet_ae_eq hf hf' hsm hsm', Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure C)]
    with x h₁ h₂ h₃ h₄
  have hxs := interior_strip_subset (C := C) h₃.1
  rw [h₁, h₄, h₃.2.2, jetExpr_scaleJet, jetExpr_change hf hf' hK hK' hxs (hT.mem x hxs), h₂,
    Prod.mk_zero_zero, map_zero, smul_zero]
  rfl

/-- At a zero the derivative of the second expression on the changed jet of a section is the
change of that of the first. -/
theorem IsBoundedChange.fderiv_ae (hT : IsBoundedChange Φ Ψ' V W' ξ ξ') (hp : 2 < p)
    (hp' : p ≠ ⊤) (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hab : IsPuncturedCoeff C U ρ R a b) (hab' : IsPuncturedCoeff C U ρ' R' a' b') (hc : c ∈ U)
    (hξ : ∃ r < ρ, ∀ x, ‖rep ξ x‖ ≤ r) (hξ' : ∃ r < ρ', ∀ x, ‖rep ξ' x‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (rep ξ) (interior strip))
    (hsm' : ContDiffOn ℝ ∞ (rep ξ') (interior strip))
    (hK : ∀ x ∈ puncturedStrip C, ∀ v, a x (c, v) = GLUB.chartA Φ (K x) (x, v) ∧
      b x (c, v) = GLUB.chartB Φ (K x) (x, v))
    (hK' : ∀ x ∈ puncturedStrip C, ∀ v, a' x (c, v) = GLUB.chartA Φ' (K x) (x, v) ∧
      b' x (c, v) = GLUB.chartB Φ' (K x) (x, v))
    (h0 : ∀ᵐ x ∂puncturedMeasure C, TR.jetExpr a b x
      (c, (rep ξ x, fderiv ℝ (rep ξ) x (1, 0), fderiv ℝ (rep ξ) x (0, 1))) = 0)
    {δ δ' : PuncturedSections d hC p}
    (hδ : ∀ᵐ x ∂puncturedMeasure C, (δ' : Lp (TR.Jet d) p (puncturedMeasure C)) x =
      fieldJet (fibreField (GLUA.transition Φ Ψ') (x, rep ξ x))
        (scale C x • fderiv ℝ (fun y => fibreField (GLUA.transition Φ Ψ') (y, rep ξ y)) x)
        ((δ : Lp (TR.Jet d) p (puncturedMeasure C)) x)) :
    ∀ᵐ x ∂puncturedMeasure C,
      fderiv ℝ (fun z => TR.jetExpr a' (scaledZero C b') x (c, z))
          ((ξ' : Lp (TR.Jet d) p (puncturedMeasure C)) x)
          ((δ' : Lp (TR.Jet d) p (puncturedMeasure C)) x) =
        fibreField (GLUA.transition Φ Ψ') (x, rep ξ x)
          ((fderiv ℝ (puncturedMap a b) (c, ξ)).comp
            (inr ℝ P (PuncturedSections d hC p)) δ x) := by
  set τ := GLUA.transition Φ Ψ'
  filter_upwards [fderiv_puncturedMap_inr_ae hp hp' hab hc hξ δ, hδ,
    hT.jet_ae_eq hf hf' hsm hsm', h0] with x h₂ h₄ h₅ h₆
  obtain ⟨hx, e, e'⟩ := h₅
  have hxs := interior_strip_subset (C := C) hx
  set σ := scale C x
  set δ₀ := scaleJet σ⁻¹ ((δ : Lp (TR.Jet d) p (puncturedMeasure C)) x)
  have eδ : (δ : Lp (TR.Jet d) p (puncturedMeasure C)) x = scaleJet σ δ₀ :=
    (scaleJet_inv (scale_spec C x).1.ne' _).symm
  have eG := (h₄.trans (congrArg (fieldJet _ _) eδ)).trans
    (fieldJet_scaleJet (GLUA.isOpen_transitionDomain hf hf') (GLUA.contDiffOn_transition hf hf')
      ((hsm.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt (by simp))
      (hT.mem x hxs) σ δ₀)
  have hb : rep ξ x ∈ ball (0 : Fin d → ℂ) ρ :=
    let ⟨_, hr, hle⟩ := hξ
    mem_ball_zero_iff.2 ((hle x).trans_lt hr)
  have hb' : τ (x, rep ξ x) ∈ ball (0 : Fin d → ℂ) ρ' :=
    let ⟨_, hr, hle⟩ := hξ'
    mem_ball_zero_iff.2 (((congrArg norm (hT.eq_rep x hxs)).trans_le (hle x)).trans_lt hr)
  have key := fderiv_jetExpr_change (GLUA.isOpen_transitionDomain hf hf')
    (GLUA.contDiffOn_transition hf hf') hab hab' hc hc hxs
    (z := (rep ξ x, fderiv ℝ (rep ξ) x (1, 0), fderiv ℝ (rep ξ) x (0, 1))) hb hb'
    (hT.mem x hxs) (fun z hz => jetExpr_change hf hf' hK hK' hxs hz) h₆ δ₀
  refine Eq.trans ?_ (congrArg (fun w => fibreField τ (x, rep ξ x) w) h₂.symm)
  rw [e, e', eG, eδ]
  exact key

/-- At a zero the change of charts conjugates the two linearisations: by an injective map of
sections and by a surjective map of `L^p`. -/
theorem exists_conjugation (hp : 2 < p) (hp' : p ≠ ⊤) (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') (hT : IsBoundedChange Φ Ψ' V W' ξ ξ')
    (hT' : IsBoundedChange Φ' Ψ V' W ξ' ξ) (hab : IsPuncturedCoeff C U ρ R a b)
    (hab' : IsPuncturedCoeff C U ρ' R' a' b') (hc : c ∈ U)
    (hξ : ∃ r < ρ, ∀ x, ‖rep ξ x‖ ≤ r) (hξ' : ∃ r < ρ', ∀ x, ‖rep ξ' x‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (rep ξ) (interior strip))
    (hsm' : ContDiffOn ℝ ∞ (rep ξ') (interior strip))
    (hK : ∀ x ∈ puncturedStrip C, ∀ v, a x (c, v) = GLUB.chartA Φ (K x) (x, v) ∧
      b x (c, v) = GLUB.chartB Φ (K x) (x, v))
    (hK' : ∀ x ∈ puncturedStrip C, ∀ v, a' x (c, v) = GLUB.chartA Φ' (K x) (x, v) ∧
      b' x (c, v) = GLUB.chartB Φ' (K x) (x, v))
    (hzero : puncturedMap a b (c, ξ) = 0) :
    puncturedMap a' b' (c, ξ') = 0 ∧
      ∃ (G : PuncturedSections d hC p →ₗ[ℝ] PuncturedSections d hC p)
        (M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure C)),
        Function.Injective G ∧ Function.Surjective M ∧ ∀ δ,
          (fderiv ℝ (puncturedMap a' b') (c, ξ')).comp (inr ℝ P _) (G δ) =
            M ((fderiv ℝ (puncturedMap a b) (c, ξ)).comp (inr ℝ P _) δ) := by
  set τ := GLUA.transition Φ Ψ'
  have hinj : ∀ x ∈ puncturedStrip C, Function.Injective (fibreField τ (x, rep ξ x)) :=
    fun x hx => Function.LeftInverse.injective (hT.fibreField_inverse hf hf' hx)
  obtain ⟨G, hG, hGe⟩ := exists_changeMap hp hp' hf hf' hT hsm
    fun x hx => hinj x (interior_strip_subset hx)
  obtain ⟨M, hM⟩ := hT.exists_fieldMap hf hf' hsm
  obtain ⟨M', hM'⟩ := hT'.exists_fieldMap hf' hf hsm'
  obtain ⟨hzero', h0⟩ := hT.eq_zero hp hp' hf hf' hab hab' hc hξ hξ' hsm hsm' hK hK' hzero
  refine ⟨hzero', G, M, hG, fun f => ⟨M' f, Lp.ext ?_⟩, fun δ => Lp.ext ?_⟩
  · filter_upwards [hM (M' f), hM' f, ae_mem_interior C] with x h₁ h₂ hx
    rw [h₁, h₂]
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective
      (f := (fibreField τ (x, rep ξ x) : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)))
      (hinj x (interior_strip_subset hx)) (f x)
    refine (congrArg (fun a => fibreField τ (x, rep ξ x)
      (fibreField (GLUA.transition Φ' Ψ) (x, rep ξ' x) a)) hw.symm).trans ?_
    exact (congrArg _ (hT.fibreField_inverse hf hf' (interior_strip_subset hx) w)).trans hw
  filter_upwards [fderiv_puncturedMap_inr_ae hp hp' hab' hc hξ' (G δ),
    hM ((fderiv ℝ (puncturedMap a b) (c, ξ)).comp (inr ℝ P (PuncturedSections d hC p)) δ),
    hT.fderiv_ae hp hp' hf hf' hab hab' hc hξ hξ' hsm hsm' hK hK' h0 (hGe δ)] with x h₁ h₂ h₃
  exact h₁.trans (h₃.trans h₂.symm)

/-- **Regularity does not depend on the chart family.**  If the change of charts and its inverse
are bounded along a regular zero, the changed section is a regular zero, and the kernels of the two
linearisations are isomorphic. -/
theorem isRegularZero_change (hp : 2 < p) (hp' : p ≠ ⊤) (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') (hT : IsBoundedChange Φ Ψ' V W' ξ ξ')
    (hT' : IsBoundedChange Φ' Ψ V' W ξ' ξ) (hab : IsPuncturedCoeff C U ρ R a b)
    (hab' : IsPuncturedCoeff C U ρ' R' a' b') (hc : c ∈ U)
    (hξ : ∃ r < ρ, ∀ x, ‖rep ξ x‖ ≤ r) (hξ' : ∃ r < ρ', ∀ x, ‖rep ξ' x‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (rep ξ) (interior strip))
    (hsm' : ContDiffOn ℝ ∞ (rep ξ') (interior strip))
    (hK : ∀ x ∈ puncturedStrip C, ∀ v, a x (c, v) = GLUB.chartA Φ (K x) (x, v) ∧
      b x (c, v) = GLUB.chartB Φ (K x) (x, v))
    (hK' : ∀ x ∈ puncturedStrip C, ∀ v, a' x (c, v) = GLUB.chartA Φ' (K x) (x, v) ∧
      b' x (c, v) = GLUB.chartB Φ' (K x) (x, v))
    (hreg : IsRegularZero a b (c, ξ)) :
    IsRegularZero a' b' (c, ξ') ∧
      Nonempty (((fderiv ℝ (puncturedMap a' b') (c, ξ')).comp (inr ℝ P _)).ker ≃ₗ[ℝ]
        ((fderiv ℝ (puncturedMap a b) (c, ξ)).comp (inr ℝ P _)).ker) := by
  obtain ⟨hzero', G, M, hG, hM, hGM⟩ := exists_conjugation hp hp' hf hf' hT hT' hab hab' hc hξ hξ'
    hsm hsm' hK hK' hreg.1
  obtain ⟨-, G', M', hG', -, hGM'⟩ := exists_conjugation hp hp' hf' hf hT' hT hab' hab hc hξ' hξ
    hsm' hsm hK' hK hzero'
  refine ⟨⟨hzero', fun f => ?_⟩, ?_⟩
  · obtain ⟨g, rfl⟩ := hM f
    obtain ⟨δ, rfl⟩ := hreg.2 g
    exact ⟨G δ, hGM δ⟩
  have := Module.Free.of_divisionRing ℝ
    ((fderiv ℝ (puncturedMap a b) (c, ξ)).comp (inr ℝ P _)).ker
  have := Module.Free.of_divisionRing ℝ
    ((fderiv ℝ (puncturedMap a' b') (c, ξ')).comp (inr ℝ P _)).ker
  refine nonempty_linearEquiv_of_rank_eq (le_antisymm ?_ ?_)
  · refine LinearMap.rank_le_of_injective (G'.restrict fun δ hδ => LinearMap.mem_ker.2 ?_)
      fun δ δ' he => Subtype.ext (hG' (congrArg Subtype.val he))
    exact (hGM' δ).trans ((congrArg M' (LinearMap.mem_ker.1 hδ)).trans (map_zero M'))
  · refine LinearMap.rank_le_of_injective (G.restrict fun δ hδ => LinearMap.mem_ker.2 ?_)
      fun δ δ' he => Subtype.ext (hG (congrArg Subtype.val he))
    exact (hGM δ).trans ((congrArg M (LinearMap.mem_ker.1 hδ)).trans (map_zero M))

end FloerAnalysis.Punctured
