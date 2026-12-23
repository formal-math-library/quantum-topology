/-
Multiplication by a smooth field of invertible complex-linear maps on sections of the strip.
-/
import Canon.Lemmas.FloerAnalysis.CR.Space
import Canon.Lemmas.FloerAnalysis.LP.WeakMultiplier
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Changes of frame along the strip

Multiplication by a smooth field `G` of invertible real-linear maps, bounded with its derivative
on the strip, is an isomorphism between the spaces of sections with the boundary conditions that
`G` carries into one another; if `G` commutes with `i`, it conjugates Cauchy-Riemann operators.

## Main results

* `FloerAnalysis.CR.hasWeakPartial_apply`: the product rule for weak derivatives.
* `FloerAnalysis.CR.exists_gaugeEquiv`: the isomorphisms and the conjugated operator.
-/

open scoped ENNReal Topology ContDiff
open MeasureTheory Set

noncomputable section

namespace FloerAnalysis.CR

variable {d : ℕ}

/-- The product rule on the strip: a smooth field of linear maps applied to a map in `L^p` with a
weak derivative. -/
theorem hasWeakPartial_apply {p : ℝ≥0∞} (hp : 1 ≤ p) {v : ℝ × ℝ}
    {f g : ℝ × ℝ → Fin d → ℂ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ContDiff ℝ ∞ G) (hf : MemLp f p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (h : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) v f g) :
    HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) v (fun x => G x (f x))
      (fun x => G x (g x) + fderiv ℝ G x v (f x)) :=
  LP.hasWeakPartial_clm_apply measurableSet_strip subset_rfl isClosed_univ
    (fun _ hx => hx.2) hG (fun _ hx => absurd (mem_univ _) hx) (hf.locallyIntegrable hp) h

/-- The linear map that multiplication by `G` induces on jets. -/
def gaugeJet (G Gs Gt : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) →L[ℝ]
      ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :=
  let π₁ := ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  let π₂ := (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  let π₃ := (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  (ContinuousLinearMap.inl ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp (G.comp π₁) +
    (ContinuousLinearMap.inr ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp
      ((ContinuousLinearMap.inl ℝ (Fin d → ℂ) (Fin d → ℂ)).comp (G.comp π₂ + Gs.comp π₁) +
        (ContinuousLinearMap.inr ℝ (Fin d → ℂ) (Fin d → ℂ)).comp (G.comp π₃ + Gt.comp π₁))

/-- The value of the linear map on jets. -/
theorem gaugeJet_apply (G Gs Gt : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (q : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    gaugeJet G Gs Gt q = (G q.1, G q.2.1 + Gs q.1, G q.2.2 + Gt q.1) := by
  simp [gaugeJet]

/-- A field of linear maps on jets with a bounded continuous field and derivative is continuous
and bounded on the strip. -/
theorem continuousOn_gaugeJet {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG : ContDiff ℝ ∞ G)
    {C : ℝ} (hb : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖G x‖ ≤ C ∧ ‖fderiv ℝ G x‖ ≤ C) :
    ContinuousOn (fun x => gaugeJet (G x) (fderiv ℝ G x (1, 0)) (fderiv ℝ G x (0, 1)))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      ∃ C', ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
        ‖gaugeJet (G x) (fderiv ℝ G x (1, 0)) (fderiv ℝ G x (0, 1))‖ ≤ C' := by
  have hfd := hG.continuous_fderiv (by simp)
  refine ⟨?_, 3 * C, fun x hx => ?_⟩
  · simp only [gaugeJet]
    have h1 := hG.continuous
    have h2 : Continuous fun x => fderiv ℝ G x (1, 0) := hfd.clm_apply continuous_const
    have h3 : Continuous fun x => fderiv ℝ G x (0, 1) := hfd.clm_apply continuous_const
    exact Continuous.continuousOn (by fun_prop)
  · have hC : 0 ≤ C := (norm_nonneg _).trans (hb x hx).1
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
    have hd : ∀ e : ℝ × ℝ, ‖e‖ ≤ 1 → ∀ y, ‖fderiv ℝ G x e y‖ ≤ C * ‖y‖ := fun e he y =>
      (((fderiv ℝ G x e).le_opNorm y).trans (mul_le_mul_of_nonneg_right
        ((((fderiv ℝ G x).le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)).trans
          (hb x hx).2) (norm_nonneg _)))
    have hg : ∀ y, ‖G x y‖ ≤ C * ‖y‖ := fun y =>
      ((G x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hb x hx).1 (norm_nonneg _))
    have hq1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
    have hq2 : ‖q.2.1‖ ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
    have hq3 : ‖q.2.2‖ ≤ ‖q‖ := (norm_snd_le q.2).trans (norm_snd_le q)
    have hmono : ∀ y : Fin d → ℂ, ‖y‖ ≤ ‖q‖ → C * ‖y‖ ≤ C * ‖q‖ := fun y hy =>
      mul_le_mul_of_nonneg_left hy hC
    rw [gaugeJet_apply, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_)
    · nlinarith [hg q.1, hmono _ hq1, mul_nonneg hC (norm_nonneg q)]
    · refine (norm_add_le _ _).trans ?_
      nlinarith [hg q.2.1, hd (1, 0) (by simp [Prod.norm_def]) q.1, hmono _ hq1, hmono _ hq2,
        mul_nonneg hC (norm_nonneg q)]
    · refine (norm_add_le _ _).trans ?_
      nlinarith [hg q.2.2, hd (0, 1) (by simp [Prod.norm_def]) q.1, hmono _ hq1, hmono _ hq3,
        mul_nonneg hC (norm_nonneg q)]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ F₀' F₁' : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- Multiplication by a field that maps the boundary conditions into others maps the spaces of
sections into each other. -/
theorem gauge_mem {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG : ContDiff ℝ ∞ G) {C : ℝ}
    (hb : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖G x‖ ≤ C ∧ ‖fderiv ℝ G x‖ ≤ C)
    (h0 : ∀ t, ∀ v ∈ F₀ t, G (0, t) v ∈ F₀' t) (h1 : ∀ t, ∀ v ∈ F₁ t, G (1, t) v ∈ F₁' t)
    (ξ : stripBoundarySpace F₀ F₁ p) :
    coeffMap (fun x => gaugeJet (G x) (fderiv ℝ G x (1, 0)) (fderiv ℝ G x (0, 1))) (jet ξ) ∈
      stripBoundarySpace F₀' F₁' p := by
  obtain ⟨hc, hcb⟩ := continuousOn_gaugeJet hG hb
  have he := coeffMap_ae_eq (p := p) hc hcb (jet ξ)
  have hf : MemLp (fun x => (jet ξ x).1) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp_memLp' (Lp.memLp _)
  have e0 : (fun x => G x (jet ξ x).1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x
      =>
      ((coeffMap (fun x => gaugeJet (G x) (fderiv ℝ G x (1, 0)) (fderiv ℝ G x (0, 1)))
        (jet ξ)) x).1 := by
    filter_upwards [he] with x hx
    rw [hx, gaugeJet_apply]
  refine ⟨⟨(hasWeakPartial_apply Fact.out hG hf ξ.2.1.1).congr e0 ?_,
    (hasWeakPartial_apply Fact.out hG hf ξ.2.1.2).congr e0 ?_⟩,
    fun x => G x (rep ξ x), hG.continuous.continuousOn.clm_apply (continuousOn_rep ξ), ?_,
    fun t => ⟨h0 t _ (rep_mem_left ξ t), h1 t _ (rep_mem_right ξ t)⟩⟩
  · filter_upwards [he] with x hx
    rw [hx, gaugeJet_apply]
  · filter_upwards [he] with x hx
    rw [hx, gaugeJet_apply]
  · filter_upwards [e0, rep_ae_eq ξ] with x hx h2
    rw [← hx, h2]

/-- A smooth field `G` of invertible real-linear maps, bounded with its inverse `G'` and their
derivatives on the strip, commuting with `i` and carrying `F₀'`, `F₁'` onto `F₀`, `F₁` on the two
edges, gives isomorphisms of the spaces of sections and of `L^p` that conjugate the
Cauchy-Riemann operator of `A` to that of `G' (∂G/∂s + i ∂G/∂t + A G)`. -/
theorem exists_gaugeEquiv {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ContDiff ℝ ∞ G) (hG' : ContDiff ℝ ∞ G')
    (hinv : ∀ x v, G' x (G x v) = v) (hinv' : ∀ x v, G x (G' x v) = v)
    (hI : ∀ x v, G x (Complex.I • v) = Complex.I • G x v) {C : ℝ}
    (hb : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖G x‖ ≤ C ∧ ‖fderiv ℝ G x‖ ≤ C)
    (hb' : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖G' x‖ ≤ C ∧ ‖fderiv ℝ G' x‖ ≤ C)
    (h0 : ∀ t v, G (0, t) v ∈ F₀ t ↔ v ∈ F₀' t) (h1 : ∀ t v, G (1, t) v ∈ F₁ t ↔ v ∈ F₁' t)
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContinuousOn A
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hAb : ∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖A x‖ ≤ C) :
    ∃ (e : stripBoundarySpace F₀' F₁' p ≃L[ℝ] stripBoundarySpace F₀ F₁ p)
      (e' : Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ≃L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
      (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      ContinuousOn S (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧ (∃ C, ∀ x ∈
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖S x‖ ≤ C) ∧
      (∀ x v, S x v = G' x (fderiv ℝ G x (1, 0) v + Complex.I • fderiv ℝ G x (0, 1) v +
        A x (G x v))) ∧
      ∀ η, crOperator A (e η) = e' (crOperator S η) := by
  obtain ⟨hc, hcb⟩ := continuousOn_gaugeJet hG hb
  obtain ⟨hc', hcb'⟩ := continuousOn_gaugeJet hG' hb'
  set L := fun x => gaugeJet (G x) (fderiv ℝ G x (1, 0)) (fderiv ℝ G x (0, 1)) with hL
  set L' := fun x => gaugeJet (G' x) (fderiv ℝ G' x (1, 0)) (fderiv ℝ G' x (0, 1)) with hL'
  have hdd : ∀ x e v, G' x (fderiv ℝ G x e v) + fderiv ℝ G' x e (G x v) = 0 ∧
      G x (fderiv ℝ G' x e v) + fderiv ℝ G x e (G' x v) = 0 := by
    intro x e v
    have aux : ∀ {P Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContDiff ℝ ∞ P →
        ContDiff ℝ ∞ Q → (∀ y v, P y (Q y v) = v) →
        P x (fderiv ℝ Q x e v) + fderiv ℝ P x e (Q x v) = 0 := fun {P Q} hP hQ hPQ => by
      have h1 := (hP.differentiable (by simp) x).hasFDerivAt.clm_apply
        ((hQ.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const v x))
      simp only [hPQ] at h1
      simpa using congrArg (fun T : ℝ × ℝ →L[ℝ] (Fin d → ℂ) => T e)
        (h1.unique (hasFDerivAt_const v x))
    exact ⟨aux hG' hG hinv, aux hG hG' hinv'⟩
  have hLL : ∀ x q, L' x (L x q) = q := fun x q => by
    simp only [hL, hL', gaugeJet_apply, map_add, hinv, add_assoc]
    simp [(hdd x _ _).1]
  have hLL' : ∀ x q, L x (L' x q) = q := fun x q => by
    simp only [hL, hL', gaugeJet_apply, map_add, hinv', add_assoc]
    simp [(hdd x _ _).2]
  -- the maps in both directions
  have hm : ∀ η : stripBoundarySpace F₀' F₁' p,
      coeffMap L (jet η) ∈ stripBoundarySpace F₀ F₁ p :=
    gauge_mem hG hb (fun t v hv => (h0 t v).2 hv) (fun t v hv => (h1 t v).2 hv)
  have hm' : ∀ ξ : stripBoundarySpace F₀ F₁ p,
      coeffMap L' (jet ξ) ∈ stripBoundarySpace F₀' F₁' p :=
    gauge_mem hG' hb' (fun t v hv => (h0 t _).1 (by rwa [hinv']))
      (fun t v hv => (h1 t _).1 (by rwa [hinv']))
  set E := ((coeffMap L).comp (stripBoundarySpace F₀' F₁' p).subtypeL).codRestrict _ hm with hE
  set E' := ((coeffMap L').comp (stripBoundarySpace F₀ F₁ p).subtypeL).codRestrict _ hm' with hE'
  have cancel : ∀ {M N : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
      [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
      {P : ℝ × ℝ → M →L[ℝ] N} {Q : ℝ × ℝ → N →L[ℝ] M}, ContinuousOn P
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) →
      (∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖P x‖ ≤ C) → ContinuousOn Q
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) → (∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖Q x‖ ≤
          C) →
      (∀ x q, Q x (P x q) = q) →
      ∀ f : Lp M p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))), coeffMap Q (coeffMap P f)
        = f := by
    intro M N _ _ _ _ _ _ P Q hP hPb hQ hQb hQP f
    refine Lp.ext ((coeffMap_ae_eq hQ hQb _).trans ?_)
    filter_upwards [coeffMap_ae_eq hP hPb f] with x hx
    rw [hx, hQP]
  have hgb : ∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖G x‖ ≤ C := ⟨C, fun x hx => (hb x hx).1⟩
  have hgb' : ∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖G' x‖ ≤ C := ⟨C, fun x hx => (hb' x
      hx).1⟩
  have hgc := hG.continuous.continuousOn (s := (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
  have hgc' := hG'.continuous.continuousOn (s := (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
  let e' := ContinuousLinearEquiv.equivOfInverse
    (coeffMap (p := p) G) (coeffMap (p := p) G') (cancel hgc hgb hgc' hgb' hinv)
    (cancel hgc' hgb' hgc hgb hinv')
  let e := ContinuousLinearEquiv.equivOfInverse E E'
    (fun η => Subtype.ext (cancel hc hcb hc' hcb' hLL (jet η)))
    (fun ξ => Subtype.ext (cancel hc' hcb' hc hcb hLL' (jet ξ)))
  -- the conjugated term of order zero
  let S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x =>
    (G' x).comp (fderiv ℝ G x (1, 0) + Complex.I • fderiv ℝ G x (0, 1) + (A x).comp (G x))
  have hS : ContinuousOn S (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    hgc'.clm_comp (((((hG.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).add
      (((hG.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.const_smul
        Complex.I)).add (hA.clm_comp hgc))
  have hSb : ∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖S x‖ ≤ C := by
    obtain ⟨CA, hCA⟩ := hAb
    refine ⟨C * (C + C + CA * C), fun x hx => ?_⟩
    have hC : 0 ≤ C := (norm_nonneg _).trans (hb x hx).1
    have hd : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ‖fderiv ℝ G x v‖ ≤ C := fun v hv =>
      (((fderiv ℝ G x).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)).trans
        (hb x hx).2
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hb' x hx).1 ?_ (norm_nonneg _) hC)
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (hd _ (by simp [Prod.norm_def])) ?_)) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hCA x hx) (hb x hx).1 (norm_nonneg _) ((norm_nonneg _).trans (hCA x hx)))))
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hd _ (by simp [Prod.norm_def])
  refine ⟨e, e', S, hS, hSb, fun x v => rfl, fun η => Lp.ext ?_⟩
  change ⇑(crOperator A (E η)) =ᵐ[_] ⇑(coeffMap G (crOperator S η))
  filter_upwards [isCauchyRiemannOperator_crOperator hA hAb (E η),
    coeffMap_ae_eq hc hcb (jet η), coeffMap_ae_eq hgc hgb (crOperator S η),
    isCauchyRiemannOperator_crOperator (F₀ := F₀') (F₁ := F₁') hS hSb η] with x h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄, show (↑(E η) : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
    (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) = coeffMap L (jet η) from rfl, h₂]
  simp only [hL, gaugeJet_apply, S, map_add, smul_add, hI, hinv', ContinuousLinearMap.comp_apply,
      add_apply, smul_apply]
  abel

end FloerAnalysis.CR
