/-
Sections of the strip under a smooth change of the values.
-/
import Canon.Lemmas.FloerAnalysis.CR.GaugeIso
import Canon.Lemmas.FloerAnalysis.LP.Embedding
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Rep
import Canon.Lemmas.FloerAnalysis.TR.StripEquation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Sections of the strip under a smooth change of the values

A smooth family `τ (p, v)` of changes of the values acts on one-jets.  Its derivative along a
section `ξ` that is smooth inside is multiplication of sections by `D_v τ (p, ξ p)`; this keeps
the class `W^{1,p}` as soon as the first two derivatives of `τ` are bounded along `ξ`, without a
bound on the derivatives of `ξ`.

## Main results

* `FloerAnalysis.GLUA.transitionJet`: the action on jets.
* `FloerAnalysis.GLUA.hasWeakPartial_apply_of_contDiffOn`: the product rule inside the strip.
* `FloerAnalysis.GLUA.exists_transitionMap`: the linear map of sections.
-/

open scoped ContDiff Topology ENNReal Manifold
open Set Filter MeasureTheory ContinuousLinearMap HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

variable {d e : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The one-jet of a changed section in terms of that of the section; the new values may lie in
another space. -/
def transitionJet (τ : (ℝ × ℝ) × (Fin d → ℂ) → E) (x : ℝ × ℝ) (z : TR.Jet d) : E × E × E :=
  (τ (x, z.1), fderiv ℝ τ (x, z.1) ((1, 0), z.2.1), fderiv ℝ τ (x, z.1) ((0, 1), z.2.2))

section Jet

variable {O : Set ((ℝ × ℝ) × (Fin d → ℂ))} {τ : (ℝ × ℝ) × (Fin d → ℂ) → E}
  (hO : IsOpen O) (hτ : ContDiffOn ℝ ∞ τ O)

include hO hτ

/-- The action on jets is differentiable, with the derivative of the product rule. -/
theorem fderiv_transitionJet {x : ℝ × ℝ} {z : TR.Jet d} (hm : (x, z.1) ∈ O) :
    DifferentiableAt ℝ (transitionJet τ x) z ∧ ∀ δ : TR.Jet d,
      fderiv ℝ (transitionJet τ x) z δ =
        (fderiv ℝ τ (x, z.1) (0, δ.1),
          fderiv ℝ (fderiv ℝ τ) (x, z.1) (0, δ.1) ((1, 0), z.2.1) +
            fderiv ℝ τ (x, z.1) (0, δ.2.1),
          fderiv ℝ (fderiv ℝ τ) (x, z.1) (0, δ.1) ((0, 1), z.2.2) +
            fderiv ℝ τ (x, z.1) (0, δ.2.2)) := by
  have hτd : HasFDerivAt τ (fderiv ℝ τ (x, z.1)) (x, z.1) :=
    ((hτ.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have hD : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) (x, z.1)) (x, z.1) :=
    (((hτ.fderiv_of_isOpen hO le_rfl : ContDiffOn ℝ ∞ _ O).contDiffAt (hO.mem_nhds hm)
      ).differentiableAt (by simp)).hasFDerivAt
  have hπ : HasFDerivAt (fun z : TR.Jet d => (x, z.1))
      ((0 : TR.Jet d →L[ℝ] ℝ × ℝ).prod (fst ℝ _ _)) z :=
    (hasFDerivAt_const x z).prodMk hasFDerivAt_fst
  have h₁ := hτd.comp z hπ
  have h₂ := (hD.comp z hπ).clm_apply ((hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) z).prodMk
    (hasFDerivAt_fst.comp z hasFDerivAt_snd))
  have h₃ := (hD.comp z hπ).clm_apply ((hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) z).prodMk
    (hasFDerivAt_snd.comp z hasFDerivAt_snd))
  have h := h₁.prodMk (h₂.prodMk h₃)
  replace h : HasFDerivAt (transitionJet τ x) _ z := h
  refine ⟨h.differentiableAt, fun δ => ?_⟩
  rw [h.fderiv]
  simp [add_comm]

end Jet

/-- The product rule for a field of linear maps that is smooth inside the strip. -/
theorem hasWeakPartial_apply_of_contDiffOn {p : ℝ≥0∞} (hp : 1 ≤ p) {v : ℝ × ℝ}
    {f g : ℝ × ℝ → Fin d → ℂ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin e → ℂ)}
    (hG : ContDiffOn ℝ ∞ G (interior strip)) (hf : MemLp f p (volume.restrict strip))
    (h : HasWeakPartial strip v f g) :
    HasWeakPartial strip v (fun x => G x (f x)) fun x => G x (g x) + fderiv ℝ G x v (f x) := by
  intro w hw hc hs
  obtain ⟨L, hL, hwL, hLs⟩ := exists_compact_between hc isOpen_interior hs
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ × ℝ) (isClosed_tsupport w) hwL
  have hχs : ContDiff ℝ ∞ (χ : ℝ × ℝ → ℝ) := contMDiff_iff_contDiff.1 χ.contMDiff
  have hH : ContDiff ℝ ∞ fun x => χ x • G x := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ L
    · exact hχs.contDiffAt.smul (hG.contDiffAt (isOpen_interior.mem_nhds (hLs hx)))
    · exact contDiffAt_const.congr_of_eventuallyEq (mem_of_superset
        (hL.isClosed.isOpen_compl.mem_nhds hx) fun y hy =>
          show χ y • G y = 0 by rw [hχ0 y hy]; exact zero_smul ℝ (G y) :
        (fun x => χ x • G x) =ᶠ[𝓝 x] fun _ => (0 : (Fin d → ℂ) →L[ℝ] (Fin e → ℂ)))
  obtain ⟨h₁, h₂, he⟩ := LP.hasWeakPartial_clm_apply CR.measurableSet_strip subset_rfl
    isClosed_univ (fun _ hx => hx.2) hH (fun _ hx => absurd (mem_univ _) hx)
    (hf.locallyIntegrable hp) h w hw hc hs
  have hev : ∀ x ∈ tsupport w, (fun x => χ x • G x) =ᶠ[𝓝 x] G := fun x hx => by
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ1) x hx] with y hy
    simp [hy]
  have e₁ : (fun x => w x • (χ x • G x) (g x) +
      w x • fderiv ℝ (fun x => χ x • G x) x v (f x)) =
      fun x => w x • (G x (g x) + fderiv ℝ G x v (f x)) := funext fun x => by
    by_cases hx : x ∈ tsupport w
    · rw [smul_add, (hev x hx).fderiv_eq, show χ x • G x = G x from (hev x hx).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have e₂ : (fun x => fderiv ℝ w x v • (χ x • G x) (f x)) =
      fun x => fderiv ℝ w x v • G x (f x) := funext fun x => by
    by_cases hx : x ∈ tsupport w
    · rw [show χ x • G x = G x from (hev x hx).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport
        fun hm => hx (tsupport_fderiv_apply_subset ℝ v hm)]
  simp only [smul_add] at h₁ he
  rw [e₁] at h₁ he
  rw [e₂] at h₂ he
  exact ⟨h₁, h₂, he⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {O : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {τ : (ℝ × ℝ) × (Fin d → ℂ) → Fin e → ℂ} {ξ : TR.StripSections d p}

/-- The derivative of a smooth section inside is its weak derivative. -/
theorem jet_ae_eq_fderiv (hsm : ContDiffOn ℝ ∞ (CR.rep ξ) (interior strip)) :
    ∀ᵐ x ∂volume.restrict strip, x ∈ interior strip ∧
      (CR.jet ξ x).1 = CR.rep ξ x ∧ (CR.jet ξ x).2.1 = fderiv ℝ (CR.rep ξ) x (1, 0) ∧
      (CR.jet ξ x).2.2 = fderiv ℝ (CR.rep ξ) x (0, 1) := by
  have hm := Lp.memLp (CR.jet ξ)
  have hRI : ae ((volume : Measure (ℝ × ℝ)).restrict strip) ≤
      ae (volume.restrict (interior strip)) :=
    le_of_eq (congrArg ae LP.restrict_interior_strip.symm)
  have key : ∀ (v : ℝ × ℝ) (g : ℝ × ℝ → Fin d → ℂ), MemLp g p (volume.restrict strip) →
      HasWeakPartial strip v (fun x => (CR.jet ξ x).1) g →
      g =ᵐ[volume.restrict strip] fun x => fderiv ℝ (CR.rep ξ) x v := by
    intro v g hg h
    have h' : HasWeakPartial (interior strip) v (CR.rep ξ) g :=
      (h.congr (CR.rep_ae_eq ξ) EventuallyEq.rfl).mono interior_subset
    have hd : HasWeakPartial (interior strip) v (CR.rep ξ) fun x => fderiv ℝ (CR.rep ξ) x v :=
      hasWeakPartial_fderiv (by
        rw [interior_interior]
        exact hsm.of_le (by simp))
    suffices hs : g =ᵐ[volume.restrict (interior strip)] fun x => fderiv ℝ (CR.rep ξ) x v from
      hs.filter_mono hRI
    have hli : LocallyIntegrableOn (g - fun x => fderiv ℝ (CR.rep ξ) x v) (interior strip) :=
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((hg.mono_measure
        (Measure.restrict_mono interior_subset le_rfl)).locallyIntegrable Fact.out)).sub
      (ContinuousOn.locallyIntegrableOn ((hsm.continuousOn_fderiv_of_isOpen isOpen_interior
        (by simp)).clm_apply continuousOn_const) isOpen_interior.measurableSet)
    have hzero := isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero hli
      fun w hw hc hs => by
        obtain ⟨h₁, -, he⟩ := h' w hw hc (by rwa [interior_interior])
        obtain ⟨h₁', -, he'⟩ := hd w hw hc (by rwa [interior_interior])
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := interior strip) fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport fun hm => hx (hs hm)]]
        simp only [Pi.sub_apply, smul_sub]
        rw [integral_sub h₁ h₁', he, he', sub_self]
    refine (ae_restrict_iff' isOpen_interior.measurableSet).2 ?_
    filter_upwards [hzero] with x hx hxm using sub_eq_zero.1 (hx hxm)
  have hint : ∀ᵐ x ∂volume.restrict strip, x ∈ interior strip :=
    (ae_restrict_mem isOpen_interior.measurableSet).filter_mono hRI
  filter_upwards [hint, CR.rep_ae_eq ξ,
    key _ _ (((fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' hm) ξ.2.1.1,
    key _ _ (((snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' hm) ξ.2.1.2]
    with x h₀ h₁ h₂ h₃ using ⟨h₀, h₁, h₂, h₃⟩

variable (hO : IsOpen O) (hτ : ContDiffOn ℝ ∞ τ O)
  (hgraph : ∀ x ∈ strip, (x, CR.rep ξ x) ∈ O)

section Field

include hO hτ hgraph

/-- The derivative inside of the field of derivatives along the fibre. -/
theorem fderiv_fibreField (hsm : ContDiffOn ℝ ∞ (CR.rep ξ) (interior strip)) {x : ℝ × ℝ}
    (hx : x ∈ interior strip) (e : ℝ × ℝ) (a : Fin d → ℂ) :
    fderiv ℝ (fun x => (fderiv ℝ τ (x, CR.rep ξ x)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))) x e a =
      fderiv ℝ (fderiv ℝ τ) (x, CR.rep ξ x) (0, a) (e, fderiv ℝ (CR.rep ξ) x e) := by
  have hm := hgraph x (interior_subset hx)
  have hc : HasFDerivAt (fun x => (x, CR.rep ξ x))
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ (CR.rep ξ) x)) x :=
    (hasFDerivAt_id x).prodMk
      ((hsm.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ τ) O := hτ.fderiv_of_isOpen hO le_rfl
  have hD : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) (x, CR.rep ξ x)) (x, CR.rep ξ x) :=
    ((hd.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have hG : HasFDerivAt
      (fun x => (fderiv ℝ τ (x, CR.rep ξ x)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))) _ x :=
    (hD.comp x hc).clm_comp (hasFDerivAt_const (inr ℝ (ℝ × ℝ) (Fin d → ℂ)) x)
  rw [hG.fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, zero_apply,
    map_zero, zero_add, ContinuousLinearMap.flip_apply, compL_apply]
  exact ((hτ.contDiffAt (hO.mem_nhds hm)).isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) _ _

/-- Along a section, the derivative of the action on jets at the jet of another one is in
`L^p` when the first two derivatives of the change are bounded there. -/
theorem memLp_fderiv_transitionJet (hp : 2 < p) (hp' : p ≠ ⊤)
    (hb : ∃ C : ℝ, ∀ x ∈ strip, ‖fderiv ℝ τ (x, CR.rep ξ x)‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ τ) (x, CR.rep ξ x)‖ ≤ C)
    (δ : TR.StripSections d p) :
    MemLp (fun x => fderiv ℝ (transitionJet τ x) (CR.jet ξ x) (CR.jet δ x)) p
      (volume.restrict strip) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨M, hM0, hM⟩ := TR.exists_norm_rep_le (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) hp hp'
  set μ := (volume : Measure (ℝ × ℝ)).restrict strip
  set c : ℝ × ℝ → (ℝ × ℝ) × (Fin d → ℂ) := fun x => (x, CR.rep ξ x)
  set T : ℝ × ℝ → _ := fun x => fderiv ℝ τ (c x)
  set H : ℝ × ℝ → _ := fun x => fderiv ℝ (fderiv ℝ τ) (c x)
  have hcs : ContinuousOn c strip := continuousOn_id.prodMk (CR.continuousOn_rep ξ)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ τ) O := hτ.fderiv_of_isOpen hO le_rfl
  have hTc : ContinuousOn T strip := hd.continuousOn.comp hcs hgraph
  have hHc : ContinuousOn H strip :=
    (hd.continuousOn_fderiv_of_isOpen hO (by simp)).comp hcs hgraph
  set F : ℝ × ℝ → TR.Jet e := fun x => (T x (0, CR.rep δ x),
    H x (0, CR.rep δ x) ((1, 0), (CR.jet ξ x).2.1) + T x (0, (CR.jet δ x).2.1),
    H x (0, CR.rep δ x) ((0, 1), (CR.jet ξ x).2.2) + T x (0, (CR.jet δ x).2.2))
  have hF : (fun x => fderiv ℝ (transitionJet τ x) (CR.jet ξ x) (CR.jet δ x)) =ᵐ[μ] F := by
    filter_upwards [CR.ae_mem_strip, CR.rep_ae_eq ξ, CR.rep_ae_eq δ] with x hx h₁ h₂
    have hm : (x, (CR.jet ξ x).1) ∈ O := by simpa only [h₁] using hgraph x hx
    rw [(fderiv_transitionJet hO hτ hm).2]
    simp only [h₁, h₂]
    rfl
  refine MemLp.ae_eq hF.symm ?_
  have hjξ := Lp.aestronglyMeasurable (CR.jet ξ)
  have hjδ := Lp.aestronglyMeasurable (CR.jet δ)
  have happ : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      {L : ℝ × ℝ → A →L[ℝ] (Fin e → ℂ)} {a : ℝ × ℝ → A}, AEStronglyMeasurable L μ →
      AEStronglyMeasurable a μ → AEStronglyMeasurable (fun x => L x (a x)) μ :=
    fun hL ha => isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hL.prodMk ha)
  have hTm : AEStronglyMeasurable T μ := CR.aestronglyMeasurable_strip hTc
  have hH₀ : AEStronglyMeasurable (fun x => H x (0, CR.rep δ x)) μ :=
    CR.aestronglyMeasurable_strip
      (hHc.clm_apply (continuousOn_const.prodMk (CR.continuousOn_rep δ)))
  have hFm : AEStronglyMeasurable F μ :=
    (happ hTm (aestronglyMeasurable_const.prodMk
        (CR.aestronglyMeasurable_strip (CR.continuousOn_rep δ)))).prodMk
      (((happ hH₀ (aestronglyMeasurable_const.prodMk hjξ.snd.fst)).add
          (happ hTm (aestronglyMeasurable_const.prodMk hjδ.snd.fst))).prodMk
        ((happ hH₀ (aestronglyMeasurable_const.prodMk hjξ.snd.snd)).add
          (happ hTm (aestronglyMeasurable_const.prodMk hjδ.snd.snd))))
  set K := C + C + C * (M * ‖δ‖) with hK
  have hbig : MemLp (fun x => K * (‖CR.jet δ x‖ + ‖CR.jet ξ x‖)) p μ :=
    ((Lp.memLp (CR.jet δ)).norm.add (Lp.memLp (CR.jet ξ)).norm).const_mul K
  refine hbig.mono hFm ?_
  filter_upwards [CR.ae_mem_strip, CR.rep_ae_eq δ] with x hx h₂
  obtain ⟨hC₁, hC₂⟩ := hC x hx
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC₁
  set N := ‖CR.jet δ x‖ + ‖CR.jet ξ x‖
  have hδ₀ : ‖CR.rep δ x‖ ≤ ‖CR.jet δ x‖ := h₂ ▸ _root_.norm_fst_le _
  have hz : ∀ a : Fin d → ℂ, ‖((0 : ℝ × ℝ), a)‖ = ‖a‖ := fun a => by simp [Prod.norm_def]
  have hT : ∀ a, ‖a‖ ≤ ‖CR.jet δ x‖ → ‖T x (0, a)‖ ≤ C * ‖CR.jet δ x‖ := fun a ha =>
    ((T x).le_of_opNorm_le hC₁ _).trans (mul_le_mul_of_nonneg_left ((hz a).le.trans ha) hC0)
  have hHle : ∀ (e : ℝ × ℝ) (a : Fin d → ℂ), ‖e‖ ≤ 1 → ‖a‖ ≤ ‖CR.jet ξ x‖ →
      ‖H x (0, CR.rep δ x) (e, a)‖ ≤
        C * ‖CR.jet δ x‖ + C * (M * ‖δ‖) * ‖CR.jet ξ x‖ := by
    intro e a he ha
    have h1 : ‖H x (0, CR.rep δ x)‖ ≤ C * ‖CR.rep δ x‖ :=
      ((H x).le_of_opNorm_le hC₂ _).trans_eq (by rw [hz])
    have h2 : ‖(e, a)‖ ≤ 1 + ‖CR.jet ξ x‖ :=
      norm_prod_le_iff.2 ⟨he.trans (le_add_of_nonneg_right (norm_nonneg _)),
        ha.trans (le_add_of_nonneg_left zero_le_one)⟩
    calc ‖H x (0, CR.rep δ x) (e, a)‖ ≤ ‖H x (0, CR.rep δ x)‖ * ‖(e, a)‖ :=
          (H x (0, CR.rep δ x)).le_opNorm _
      _ ≤ C * ‖CR.rep δ x‖ * (1 + ‖CR.jet ξ x‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = C * ‖CR.rep δ x‖ + C * ‖CR.rep δ x‖ * ‖CR.jet ξ x‖ := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hδ₀ hC0)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM δ x hx) hC0) (norm_nonneg _))
  have h0 : 0 ≤ C * (M * ‖δ‖) := by positivity
  have e1 : C * ‖CR.jet δ x‖ + C * (M * ‖δ‖) * ‖CR.jet ξ x‖ + C * ‖CR.jet δ x‖ ≤ K * N := by
    rw [hK]
    nlinarith [mul_nonneg hC0 (norm_nonneg (CR.jet ξ x)),
      mul_nonneg h0 (norm_nonneg (CR.jet δ x))]
  rw [Real.norm_of_nonneg (by positivity)]
  refine norm_prod_le_iff.2 ⟨(hT _ hδ₀).trans (le_trans (le_add_of_nonneg_left (by positivity)) e1),
    norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · exact ((norm_add_le _ _).trans (add_le_add (hHle _ _ (by simp [Prod.norm_def])
      ((_root_.norm_fst_le _).trans (_root_.norm_snd_le _)))
      (hT _ ((_root_.norm_fst_le _).trans (_root_.norm_snd_le _))))).trans e1
  · exact ((norm_add_le _ _).trans (add_le_add (hHle _ _ (by simp [Prod.norm_def])
      ((_root_.norm_snd_le _).trans (_root_.norm_snd_le _)))
      (hT _ ((_root_.norm_snd_le _).trans (_root_.norm_snd_le _))))).trans e1

end Field

variable (hsm : ContDiffOn ℝ ∞ (CR.rep ξ) (interior strip))
  (hb : ∃ C : ℝ, ∀ x ∈ strip, ‖fderiv ℝ τ (x, CR.rep ξ x)‖ ≤ C ∧
    ‖fderiv ℝ (fderiv ℝ τ) (x, CR.rep ξ x)‖ ≤ C)
  (hreal : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ w ∈ realVectors d,
    fderiv ℝ τ (x, CR.rep ξ x) (0, w) ∈ realVectors e)

include hO hτ hgraph hsm hb hreal

/-- The derivative of the action on jets along a section carries the jet of a section to that of
a section. -/
theorem exists_transition_section (hp : 2 < p) (hp' : p ≠ ⊤) (δ : TR.StripSections d p) :
    ∃ η : TR.StripSections e p, ∀ᵐ x ∂volume.restrict strip,
      CR.jet η x = fderiv ℝ (transitionJet τ x) (CR.jet ξ x) (CR.jet δ x) := by
  have hFp := memLp_fderiv_transitionJet hO hτ hgraph hp hp' hb δ
  set G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin e → ℂ) :=
    fun x => (fderiv ℝ τ (x, CR.rep ξ x)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ τ) O := hτ.fderiv_of_isOpen hO le_rfl
  have hGc : ContinuousOn G strip :=
    (hd.continuousOn.comp (continuousOn_id.prodMk (CR.continuousOn_rep ξ)) hgraph).clm_comp
      continuousOn_const
  have hGs : ContDiffOn ℝ ∞ G (interior strip) :=
    (hd.comp (contDiffOn_id.prodMk hsm) fun x hx => hgraph x (interior_subset hx)).clm_comp
      contDiffOn_const
  have hf : MemLp (fun x => (CR.jet δ x).1) p (volume.restrict strip) :=
    (fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp_memLp' (Lp.memLp _)
  have hmain : ∀ᵐ x ∂volume.restrict strip, x ∈ interior strip ∧
      (hFp.toLp _ x).1 = G x (CR.jet δ x).1 ∧
      (hFp.toLp _ x).2.1 = G x (CR.jet δ x).2.1 + fderiv ℝ G x (1, 0) (CR.jet δ x).1 ∧
      (hFp.toLp _ x).2.2 = G x (CR.jet δ x).2.2 + fderiv ℝ G x (0, 1) (CR.jet δ x).1 := by
    filter_upwards [hFp.coeFn_toLp, jet_ae_eq_fderiv hsm] with x hx ⟨hxi, h₁, hs, ht⟩
    have hm : (x, (CR.jet ξ x).1) ∈ O := by
      simpa only [h₁] using hgraph x (interior_subset hxi)
    rw [hx, (fderiv_transitionJet hO hτ hm).2, fderiv_fibreField hO hτ hgraph hsm hxi,
      fderiv_fibreField hO hτ hgraph hsm hxi]
    simp only [h₁, hs, ht, G, ContinuousLinearMap.comp_apply, inr_apply]
    exact ⟨hxi, trivial, add_comm _ _, add_comm _ _⟩
  have hmem : hFp.toLp _ ∈ TR.StripSections e p := by
    refine ⟨⟨(hasWeakPartial_apply_of_contDiffOn Fact.out hGs hf δ.2.1.1).congr ?_ ?_,
      (hasWeakPartial_apply_of_contDiffOn Fact.out hGs hf δ.2.1.2).congr ?_ ?_⟩,
      fun x => G x (CR.rep δ x), hGc.clm_apply (CR.continuousOn_rep δ), ?_, fun t => ⟨?_, ?_⟩⟩
    · exact hmain.mono fun x hx => hx.2.1.symm
    · exact hmain.mono fun x hx => hx.2.2.1.symm
    · exact hmain.mono fun x hx => hx.2.1.symm
    · exact hmain.mono fun x hx => hx.2.2.2.symm
    · filter_upwards [hmain, CR.rep_ae_eq δ] with x hx h₂
      exact hx.2.1.trans (congrArg (G x) h₂)
    · exact hreal (0, t) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩ (Or.inl rfl) _ (CR.rep_mem_left δ t)
    · exact hreal (1, t) ⟨⟨zero_le_one, le_rfl⟩, trivial⟩ (Or.inr rfl) _ (CR.rep_mem_right δ t)
  exact ⟨⟨_, hmem⟩, hFp.coeFn_toLp⟩

/-- Along a section, the derivative of the action on jets is a linear map of sections; it is
injective when the derivatives of the change along the fibre are. -/
theorem exists_transitionMap (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ G : TR.StripSections d p →ₗ[ℝ] TR.StripSections e p,
      ((∀ x ∈ strip, Function.Injective fun w => fderiv ℝ τ (x, CR.rep ξ x) (0, w)) →
        Function.Injective G) ∧
      ∀ δ, ∀ᵐ x ∂volume.restrict strip,
        CR.jet (G δ) x = fderiv ℝ (transitionJet τ x) (CR.jet ξ x) (CR.jet δ x) := by
  choose g hg using exists_transition_section hO hτ hgraph hsm hb hreal hp hp'
  refine ⟨{ toFun := g, map_add' := fun δ δ' => ?_, map_smul' := fun c δ => ?_ }, ?_, hg⟩
  · refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hg (δ + δ'), hg δ, hg δ', Lp.coeFn_add (CR.jet δ) (CR.jet δ'),
      Lp.coeFn_add (CR.jet (g δ)) (CR.jet (g δ'))] with x h₁ h₂ h₃ h₄ h₅
    refine h₁.trans (Eq.trans ?_ h₅.symm)
    rw [show CR.jet (δ + δ') x = (CR.jet δ x + CR.jet δ' x) from h₄, map_add, Pi.add_apply, h₂, h₃]
  · refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hg (c • δ), hg δ, Lp.coeFn_smul c (CR.jet δ),
      Lp.coeFn_smul c (CR.jet (g δ))] with x h₁ h₂ h₄ h₅
    refine h₁.trans (Eq.trans ?_ h₅.symm)
    rw [show CR.jet (c • δ) x = c • CR.jet δ x from h₄, map_smul, Pi.smul_apply, h₂]
  · refine fun hinj δ δ' he => Subtype.ext (Lp.ext ?_)
    filter_upwards [hg δ, hg δ', CR.ae_mem_strip, CR.rep_ae_eq ξ] with x h₁ h₂ hx h₃
    have h := h₁.symm.trans ((congrArg (fun η => CR.jet η x) (show g δ = g δ' from he)).trans h₂)
    have hm : (x, (CR.jet ξ x).1) ∈ O := by simpa only [h₃] using hgraph x hx
    simp only [(fderiv_transitionJet hO hτ hm).2, Prod.mk.injEq, h₃] at h
    have e₀ : (CR.jet δ x).1 = (CR.jet δ' x).1 := hinj x hx h.1
    rw [e₀, add_right_inj, add_right_inj] at h
    exact Prod.ext e₀ (Prod.ext (hinj x hx h.2.1) (hinj x hx h.2.2))

end FloerAnalysis.GLUA
