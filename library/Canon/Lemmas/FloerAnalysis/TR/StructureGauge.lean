/-
Changes of frame for first order operators `∂_s + J ∂_t + A` on the strip.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.FloerAnalysis.CR.GaugeIso

/-!
# Changes of frame for linearised operators

The linearised equation of a disc is `ξ ↦ ∂ξ/∂s + J ∂ξ/∂t + A ξ` with a field `J` of complex
structures.  A field `G` of invertible linear maps, smooth up to the edges of the strip, bounded
with its derivative and with `G ∘ J' = J ∘ G`, conjugates the operator of `J` to one of `J'`.

## Main results

* `FloerAnalysis.TR.exists_extension_strip`: a map smooth on the strip up to the edges extends.
* `FloerAnalysis.TR.linOperator J A`: the operator, on sections of class `W^{1,p}`.
* `FloerAnalysis.TR.exists_structureGaugeEquiv`: the conjugation.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace FloerAnalysis.TR

/-- The strip has unique derivatives at its points. -/
theorem uniqueDiffOn_stripSet : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

/-- A map that is smooth on the strip up to the edges agrees there, with its derivative, with a
smooth map of the plane. -/
theorem exists_extension_strip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ × ℝ → E}
    (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :
    ∃ F : ℝ × ℝ → E, ContDiff ℝ ∞ F ∧ ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      F x = f x ∧ fderiv ℝ F x = fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) x := by
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := ℝ) convex_univ (by rw [interior_univ]; exact univ_nonempty) isClosed_univ zero_lt_one
    (f := fun q : ℝ × ℝ => f q.swap)
    (hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq => ⟨hq.2, trivial⟩)
  rw [univ_prod_univ, contDiffOn_univ] at hg
  have hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => g x.swap :=
    hg.comp (contDiff_snd.prodMk contDiff_fst)
  have heq : EqOn (fun x : ℝ × ℝ => g x.swap) f (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    fun x hx => hgf x.2 trivial x.1 hx.1
  refine ⟨_, hF, fun x hx => ⟨heq hx, ?_⟩⟩
  rw [← (hF.differentiable (by simp) x).fderivWithin (uniqueDiffOn_stripSet x hx)]
  exact fderivWithin_congr heq (heq hx)

variable {d : ℕ}

/-- The linear map `(u, a, b) ↦ a + J b + A u` on jets. -/
def linJet (J A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) →L[ℝ] (Fin d → ℂ) :=
  let P₁ := ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  let P₂ := ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp P₂ +
    J.comp ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp P₂) + A.comp P₁

/-- The value of the linear map on jets. -/
@[simp]
theorem linJet_apply (J A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (q : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    linJet J A q = q.2.1 + J q.2.2 + A q.1 :=
  rfl

/-- The linear map on jets is bounded by the two coefficients. -/
theorem norm_linJet_le (J A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ‖linJet J A‖ ≤ 1 + ‖J‖ + ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  rw [linJet_apply, add_mul, add_mul, one_mul]
  refine (norm_add₃_le).trans (add_le_add (add_le_add
    ((norm_fst_le q.2).trans (norm_snd_le q)) ?_) ?_)
  · exact (J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_snd_le q.2).trans (norm_snd_le q)) (norm_nonneg _))
  · exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le q) (norm_nonneg _))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ F₀' F₁' : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- The operator `ξ ↦ ∂ξ/∂s + J ∂ξ/∂t + A ξ` on sections of the strip of class `W^{1,p}`. -/
def linOperator (J A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    stripBoundarySpace F₀ F₁ p →L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
  (CR.coeffMap fun x => linJet (J x) (A x)).comp (stripBoundarySpace F₀ F₁ p).subtypeL

/-- The linear maps on jets depend continuously on the coefficients and are bounded with them. -/
theorem continuousOn_linJet {J A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {s : Set (ℝ × ℝ)}
    (hJ : ContinuousOn J s) (hA : ContinuousOn A s) :
    ContinuousOn (fun x => linJet (J x) (A x)) s :=
  (continuousOn_const.add (hJ.clm_comp continuousOn_const)).add (hA.clm_comp continuousOn_const)

/-- The operator acts pointwise on jets. -/
theorem linOperator_ae_eq {J A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hJ : ContinuousOn J (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hb : ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖J x‖ ≤ C ∧ ‖A x‖ ≤ C)
    (ξ : stripBoundarySpace F₀ F₁ p) :
    ⇑(linOperator J A ξ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x =>
      (CR.jet ξ x).2.1 + J x (CR.jet ξ x).2.2 + A x (CR.jet ξ x).1 := by
  obtain ⟨C, hC⟩ := hb
  exact (CR.coeffMap_ae_eq (continuousOn_linJet hJ hA) ⟨1 + C + C, fun x hx =>
    (norm_linJet_le _ _).trans (add_le_add (add_le_add le_rfl (hC x hx).1) (hC x hx).2)⟩
    (CR.jet ξ)).trans (Filter.Eventually.of_forall fun _ => linJet_apply _ _ _)

/-- For the constant structure `i` the operator is the Cauchy-Riemann operator. -/
theorem linOperator_eq_crOperator {J A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hJ : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, J x v = Complex.I • v)
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hb : ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖A x‖ ≤ C) :
    linOperator (F₀ := F₀) (F₁ := F₁) (p := p) J A = CR.crOperator A := by
  set i₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ
  have hJ' : EqOn J (fun _ => i₀) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun x hx =>
    ContinuousLinearMap.ext fun v => hJ x hx v
  obtain ⟨C, hC⟩ := hb
  refine ContinuousLinearMap.ext fun ξ => Lp.ext ?_
  filter_upwards [linOperator_ae_eq (continuousOn_const.congr hJ') hA
      ⟨max ‖i₀‖ C, fun x hx => ⟨(congrArg _ (hJ' hx)).trans_le (le_max_left _ _),
        (hC x hx).trans (le_max_right _ _)⟩⟩ ξ,
    CR.isCauchyRiemannOperator_crOperator hA ⟨C, hC⟩ ξ, CR.ae_mem_strip] with x h₁ h₂ hx
  rw [h₁, h₂, hJ x hx]

/-- **Change of frame.** A field `G` of invertible linear maps, smooth up to the edges, bounded
with its inverse `G'` and their derivatives, with `G ∘ J' = J ∘ G` and carrying `F₀'`, `F₁'` onto
`F₀`, `F₁` on the edges, conjugates `∂_s + J ∂_t + A` to `∂_s + J' ∂_t + S` with
`S = G' (∂_s G + J ∂_t G + A G)`. -/
theorem exists_structureGaugeEquiv {G G' J J' A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ContDiffOn ℝ ∞ G (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hG' : ContDiffOn ℝ ∞ G' (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hinv : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v,
      G' x (G x v) = v ∧ G x (G' x v) = v)
    (hJG : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, G x (J' x v) = J x (G x v))
    {C : ℝ} (hb : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖G x‖ ≤ C ∧
      ‖fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) x‖ ≤ C)
    (hb' : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖G' x‖ ≤ C ∧
      ‖fderivWithin ℝ G' (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) x‖ ≤ C)
    (h0 : ∀ t v, G (0, t) v ∈ F₀ t ↔ v ∈ F₀' t) (h1 : ∀ t v, G (1, t) v ∈ F₁ t ↔ v ∈ F₁' t)
    (hJ : ContinuousOn J (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hJ' : ContinuousOn J' (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hJAb : ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖J x‖ ≤ C ∧ ‖J' x‖ ≤ C ∧ ‖A x‖ ≤ C) :
    ∃ (e : stripBoundarySpace F₀' F₁' p ≃L[ℝ] stripBoundarySpace F₀ F₁ p)
      (e' : Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ≃L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
      (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      ContinuousOn S (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      (∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖S x‖ ≤ C) ∧
      (∀ x, S x = (G' x).comp
        (fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) x (1, 0) +
          (J x).comp (fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) x (0, 1)) +
          (A x).comp (G x))) ∧
      ∀ η, linOperator J A (e η) = e' (linOperator J' S η) := by
  obtain ⟨P, hP, hPG⟩ := exists_extension_strip hG
  obtain ⟨Q, hQ, hQG⟩ := exists_extension_strip hG'
  have hPb : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖P x‖ ≤ C ∧ ‖fderiv ℝ P x‖ ≤ C :=
    fun x hx => by rw [(hPG x hx).1, (hPG x hx).2]; exact hb x hx
  have hQb : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖Q x‖ ≤ C ∧ ‖fderiv ℝ Q x‖ ≤ C :=
    fun x hx => by rw [(hQG x hx).1, (hQG x hx).2]; exact hb' x hx
  have e0 : ∀ t : ℝ, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun t =>
    ⟨left_mem_Icc.2 zero_le_one, trivial⟩
  have e1 : ∀ t : ℝ, ((1 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun t =>
    ⟨right_mem_Icc.2 zero_le_one, trivial⟩
  obtain ⟨hc, hcb⟩ := CR.continuousOn_gaugeJet hP hPb
  obtain ⟨hc', hcb'⟩ := CR.continuousOn_gaugeJet hQ hQb
  set L := fun x => CR.gaugeJet (P x) (fderiv ℝ P x (1, 0)) (fderiv ℝ P x (0, 1)) with hL
  set L' := fun x => CR.gaugeJet (Q x) (fderiv ℝ Q x (1, 0)) (fderiv ℝ Q x (0, 1)) with hL'
  have hdd : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ e v,
      Q x (fderiv ℝ P x e v) + fderiv ℝ Q x e (P x v) = 0 ∧
      P x (fderiv ℝ Q x e v) + fderiv ℝ P x e (Q x v) = 0 := by
    intro x hx e v
    have aux : ∀ {M N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContDiff ℝ ∞ M →
        ContDiff ℝ ∞ N → (∀ y ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), M y (N y v) = v) →
        M x (fderiv ℝ N x e v) + fderiv ℝ M x e (N x v) = 0 := fun {M N} hM hN hMN => by
      have h1 := (hM.differentiable (by simp) x).hasFDerivAt.clm_apply
        ((hN.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const v x))
      have h2 : HasFDerivWithinAt (fun y => M y (N y v)) (0 : ℝ × ℝ →L[ℝ] (Fin d → ℂ))
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) x :=
        (hasFDerivWithinAt_const v x _).congr hMN (hMN x hx)
      simpa using congrArg (fun T : ℝ × ℝ →L[ℝ] (Fin d → ℂ) => T e)
        ((uniqueDiffOn_stripSet x hx).eq h1.hasFDerivWithinAt h2)
    exact ⟨aux hQ hP fun y hy => by rw [(hPG y hy).1, (hQG y hy).1, (hinv y hy v).1],
      aux hP hQ fun y hy => by rw [(hPG y hy).1, (hQG y hy).1, (hinv y hy v).2]⟩
  have hLL : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ q, L' x (L x q) = q ∧ L x (L' x q) = q :=
    fun x hx q => by
    have h1 : ∀ v, Q x (P x v) = v ∧ P x (Q x v) = v := fun v => by
      rw [(hPG x hx).1, (hQG x hx).1]; exact hinv x hx v
    constructor
    · simp only [hL, hL', CR.gaugeJet_apply, map_add, (h1 _).1, add_assoc]
      simp [(hdd x hx _ _).1]
    · simp only [hL, hL', CR.gaugeJet_apply, map_add, (h1 _).2, add_assoc]
      simp [(hdd x hx _ _).2]
  have hm : ∀ η : stripBoundarySpace F₀' F₁' p,
      CR.coeffMap L (CR.jet η) ∈ stripBoundarySpace F₀ F₁ p :=
    CR.gauge_mem hP hPb (fun t v hv => by rw [(hPG _ (e0 t)).1]; exact (h0 t v).2 hv)
      (fun t v hv => by rw [(hPG _ (e1 t)).1]; exact (h1 t v).2 hv)
  have hm' : ∀ ξ : stripBoundarySpace F₀ F₁ p,
      CR.coeffMap L' (CR.jet ξ) ∈ stripBoundarySpace F₀' F₁' p :=
    CR.gauge_mem hQ hQb
      (fun t v hv => by
        rw [(hQG _ (e0 t)).1]
        exact (h0 t _).1 (by rwa [(hinv _ (e0 t) v).2]))
      (fun t v hv => by
        rw [(hQG _ (e1 t)).1]
        exact (h1 t _).1 (by rwa [(hinv _ (e1 t) v).2]))
  set E := ((CR.coeffMap L).comp (stripBoundarySpace F₀' F₁' p).subtypeL).codRestrict _ hm with hE
  set E' := ((CR.coeffMap L').comp (stripBoundarySpace F₀ F₁ p).subtypeL).codRestrict _ hm' with hE'
  have cancel : ∀ {M N : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
      [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
      {P : ℝ × ℝ → M →L[ℝ] N} {Q : ℝ × ℝ → N →L[ℝ] M},
      ContinuousOn P (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) →
      (∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖P x‖ ≤ C) →
      ContinuousOn Q (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) →
      (∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖Q x‖ ≤ C) →
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ q, Q x (P x q) = q) →
      ∀ f : Lp M p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
        CR.coeffMap Q (CR.coeffMap P f) = f := by
    intro M N _ _ _ _ _ _ P Q hP hPb hQ hQb hQP f
    refine Lp.ext ((CR.coeffMap_ae_eq hQ hQb _).trans ?_)
    filter_upwards [CR.coeffMap_ae_eq hP hPb f, CR.ae_mem_strip] with x hx hxs
    rw [hx, hQP x hxs]
  have hgb : ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖G x‖ ≤ C :=
    ⟨C, fun x hx => (hb x hx).1⟩
  have hgb' : ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖G' x‖ ≤ C :=
    ⟨C, fun x hx => (hb' x hx).1⟩
  let e' := ContinuousLinearEquiv.equivOfInverse
    (CR.coeffMap (p := p) G) (CR.coeffMap (p := p) G')
    (cancel hG.continuousOn hgb hG'.continuousOn hgb' fun x hx q => (hinv x hx q).1)
    (cancel hG'.continuousOn hgb' hG.continuousOn hgb fun x hx q => (hinv x hx q).2)
  let e := ContinuousLinearEquiv.equivOfInverse E E'
    (fun η => Subtype.ext (cancel hc hcb hc' hcb' (fun x hx q => (hLL x hx q).1) (CR.jet η)))
    (fun ξ => Subtype.ext (cancel hc' hcb' hc hcb (fun x hx q => (hLL x hx q).2) (CR.jet ξ)))
  let S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x => (G' x).comp
    (fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) x (1, 0) +
      (J x).comp (fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) x (0, 1)) + (A x).comp (G x))
  have hdG := hG.continuousOn_fderivWithin uniqueDiffOn_stripSet (by simp)
  have hS : ContinuousOn S (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    hG'.continuousOn.clm_comp (((hdG.clm_apply continuousOn_const).add
      (hJ.clm_comp (hdG.clm_apply continuousOn_const))).add (hA.clm_comp hG.continuousOn))
  obtain ⟨CA, hCA⟩ := hJAb
  have hSb : ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖S x‖ ≤ C := by
    refine ⟨C * (C + CA * C + CA * C), fun x hx => ?_⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hb x hx).1
    have hd : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 →
        ‖fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) x v‖ ≤ C := fun v hv =>
      ((ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_of_le_one_right (norm_nonneg _) hv)).trans (hb x hx).2
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hb' x hx).1 ?_ (norm_nonneg _) hC0)
    refine norm_add₃_le.trans (add_le_add (add_le_add (hd _ (by simp [Prod.norm_def])) ?_) ?_)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hCA x hx).1
        (hd _ (by simp [Prod.norm_def])) (norm_nonneg _) ((norm_nonneg _).trans (hCA x hx).1))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hCA x hx).2.2
        (hb x hx).1 (norm_nonneg _) ((norm_nonneg _).trans (hCA x hx).2.2))
  refine ⟨e, e', S, hS, hSb, fun x => rfl, fun η => Lp.ext ?_⟩
  change ⇑(linOperator J A (E η)) =ᵐ[_] ⇑(CR.coeffMap G (linOperator J' S η))
  obtain ⟨CS, hCS⟩ := hSb
  filter_upwards [linOperator_ae_eq hJ hA ⟨CA, fun x hx => ⟨(hCA x hx).1, (hCA x hx).2.2⟩⟩ (E η),
    CR.coeffMap_ae_eq hc hcb (CR.jet η),
    CR.coeffMap_ae_eq hG.continuousOn hgb (linOperator J' S η),
    linOperator_ae_eq (F₀ := F₀') (F₁ := F₁') hJ' hS ⟨max CA CS, fun x hx =>
      ⟨(hCA x hx).2.1.trans (le_max_left _ _), (hCS x hx).trans (le_max_right _ _)⟩⟩ η,
    CR.ae_mem_strip] with x h₁ h₂ h₃ h₄ hx
  rw [h₁, h₃, h₄, show CR.jet (E η) = CR.coeffMap L (CR.jet η) from rfl, h₂]
  simp only [hL, CR.gaugeJet_apply, S, (hPG x hx).1, (hPG x hx).2, map_add, hJG x hx,
    ContinuousLinearMap.comp_apply, add_apply, (hinv x hx _).2]
  abel

end FloerAnalysis.TR
