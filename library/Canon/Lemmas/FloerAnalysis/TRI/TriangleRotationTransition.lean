/-
The change from a turned chart family to one along the rotated triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationRegion

/-!
# The change to a chart family along the rotated triangle

A chart family along a triangle and one along the rotated triangle differ by `F ((x, y), v)`,
taken at `y` the turned point of `x`.  In each end `x` and its turn enter through two abscissas
only, whose derivatives are bounded by the density.  So along a section that tends to zero the
fibre derivative of the change and its first derivatives, along the strip multiplied by the
scale, are bounded.

## Main results

* `FloerAnalysis.turnTransition`, `FloerAnalysis.turnDomain`: the change and its domain.
* `FloerAnalysis.exists_bound_abscissae`: bounds on a function of two abscissas.
* `FloerAnalysis.contDiffOn_turnField`, `FloerAnalysis.turnField_real`: smoothness and the edges.
* `FloerAnalysis.exists_bound_turnField`: the bounds along a section, for the fibre derivative
  and smooth functions of it such as its inverse.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric ContinuousLinearMap HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {d : ℕ}

section Bound

variable {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth function along a smooth surface over two abscissas is bounded near the zero section
with its derivative along the fibre and, for abscissas with derivative bounded by the density,
its derivative along the strip multiplied by the scale. -/
theorem exists_bound_abscissae {O : Set (A × E)} (hO : IsOpen O) {H : A × E → F}
    (hH : ContDiffOn ℝ ∞ H O) {c : ℝ × ℝ → A}
    (hc : ∀ σ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ c σ)
    (hc0 : ∀ σ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (c σ, (0 : E)) ∈ O) (K : ℝ) :
    ∃ r > 0, ∃ C : ℝ, ∀ (θ : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) (v : E), DifferentiableAt ℝ θ x →
      θ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → Punctured.scale {0} x * ‖fderiv ℝ θ x‖ ≤ K →
      ‖v‖ ≤ r → (c (θ x), v) ∈ O ∧ ‖H (c (θ x), v)‖ ≤ C ∧
        ‖(fderiv ℝ H (c (θ x), v)).comp (inr ℝ A E)‖ ≤ C ∧
        Punctured.scale {0} x * ‖fderiv ℝ (fun p => H (c (θ p), v)) x‖ ≤ C := by
  set S := c '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    fun σ hσ => (hc σ hσ).continuousAt.continuousWithinAt
  have hS0 : S ×ˢ ({0} : Set E) ⊆ O := by
    rintro ⟨p, v⟩ ⟨⟨σ, hσ, rfl⟩, hv⟩
    obtain rfl : v = 0 := hv
    exact hc0 σ hσ
  obtain ⟨S', B, -, hB, hS', hB0, hSB⟩ := generalized_tube_lemma hS isCompact_singleton hO hS0
  obtain ⟨r, hr, hrB⟩ :=
    nhds_basis_closedBall.mem_iff.1 (hB.mem_nhds (hB0 (mem_singleton (0 : E))))
  have hsub : S ×ˢ closedBall (0 : E) r ⊆ O := (prod_mono hS' hrB).trans hSB
  have hK : IsCompact (S ×ˢ closedBall (0 : E) r) := hS.prod (isCompact_closedBall (0 : E) r)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (hH.continuousOn.mono hsub)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    ((hH.continuousOn_fderiv_of_isOpen hO (by simp)).mono hsub)
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fderiv ℝ c) fun σ hσ =>
      (((hc σ hσ).fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt
  refine ⟨r, hr, max C₀ (max C₁ (C₁ * L * K)), fun θ x v hθ hθI hθK hv => ?_⟩
  have hm : (c (θ x), v) ∈ S ×ˢ closedBall (0 : E) r :=
    ⟨mem_image_of_mem c hθI, mem_closedBall_zero_iff.2 hv⟩
  have h₁ := hC₁ _ hm
  have hC₁' : 0 ≤ C₁ := (norm_nonneg _).trans h₁
  refine ⟨hsub hm, (hC₀ _ hm).trans (le_max_left _ _),
    ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (norm_inr_le_one ℝ A E))).trans (h₁.trans ((le_max_left _ _).trans (le_max_right _ _))), ?_⟩
  have hd : HasFDerivAt (fun p => H (c (θ p), v))
      ((fderiv ℝ H (c (θ x), v)).comp
        ((inl ℝ A E).comp ((fderiv ℝ c (θ x)).comp (fderiv ℝ θ x)))) x :=
    ((hH.contDiffAt (hO.mem_nhds (hsub hm))).differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_prodMk_left (c (θ x)) v).comp x
        (((hc _ hθI).differentiableAt (by simp)).hasFDerivAt.comp x hθ.hasFDerivAt))
  rw [hd.fderiv]
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL _ hθI)
  have hle : ‖(fderiv ℝ H (c (θ x), v)).comp
      ((inl ℝ A E).comp ((fderiv ℝ c (θ x)).comp (fderiv ℝ θ x)))‖ ≤
        C₁ * L * ‖fderiv ℝ θ x‖ := by
    refine (opNorm_comp_le _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul h₁ ((opNorm_comp_le _ _).trans ?_) (opNorm_nonneg _) hC₁'
    refine (mul_le_of_le_one_left (opNorm_nonneg _) (norm_inl_le_one ℝ A E)).trans ?_
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hL _ hθI) (opNorm_nonneg _))
  refine le_trans ?_ ((le_max_right C₁ _).trans (le_max_right _ _))
  calc Punctured.scale {0} x * _ ≤ Punctured.scale {0} x * (C₁ * L * ‖fderiv ℝ θ x‖) :=
        mul_le_mul_of_nonneg_left hle (Punctured.scale_spec {0} x).1.le
    _ = C₁ * L * (Punctured.scale {0} x * ‖fderiv ℝ θ x‖) := by ring
    _ ≤ C₁ * L * K := mul_le_mul_of_nonneg_left hθK (mul_nonneg hC₁' hL0)

end Bound

variable {X : Type*} [TopologicalSpace X]

/-- The change from the family `Φ` at the second point to the family with inverse `Ψ'` at the
first. -/
def turnTransition (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ' : (ℝ × ℝ) × X → Fin d → ℂ)
    (q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ)) : Fin d → ℂ :=
  Ψ' (q.1.1, Φ (q.1.2, q.2))

/-- Where the change is defined. -/
def turnDomain (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (V : Set ((ℝ × ℝ) × (Fin d → ℂ)))
    (W' : Set ((ℝ × ℝ) × X)) : Set (((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ)) :=
  (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ) => (q.1.2, q.2)) ⁻¹' V ∩
    (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ) => (q.1.1, Φ (q.1.2, q.2))) ⁻¹' W'

/-- The derivative of the change along the fibre. -/
def turnField (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ' : (ℝ × ℝ) × X → Fin d → ℂ)
    (q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (fderiv ℝ (turnTransition Φ Ψ') q).comp (inr ℝ ((ℝ × ℝ) × (ℝ × ℝ)) (Fin d → ℂ))

variable [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {ρ ρ' R R' : ℝ}
  (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (h' : IsTriangleChart Tγ Tα Tβ v x y Φ' Ψ' V' W' ρ' R')

include h h'

/-- The change is defined on an open set and is smooth there, with its fibre derivative. -/
theorem contDiffOn_turnField :
    IsOpen (turnDomain Φ V W') ∧ ContDiffOn ℝ ∞ (turnTransition Φ Ψ') (turnDomain Φ V W') ∧
      ContDiffOn ℝ ∞ (turnField Φ Ψ') (turnDomain Φ V W') := by
  have hπ : ContDiff ℝ ∞ fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ) => (q.1.2, q.2) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hf : ContDiff ℝ ∞ fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ) => q.1.1 :=
    contDiff_fst.comp contDiff_fst
  have hΦ : ContMDiffOn 𝓘(ℝ, ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ) => Φ (q.1.2, q.2))
      ((fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ) => (q.1.2, q.2)) ⁻¹' V) :=
    h.contMDiffOn.comp hπ.contMDiff.contMDiffOn fun _ hq => hq
  have hO : IsOpen (turnDomain Φ V W') :=
    (hf.continuous.continuousOn.prodMk hΦ.continuousOn).isOpen_inter_preimage
      (h.isOpen_source.preimage hπ.continuous) h'.isOpen_target
  have hF : ContDiffOn ℝ ∞ (turnTransition Φ Ψ') (turnDomain Φ V W') :=
    contMDiffOn_iff_contDiffOn.1 <| h'.contMDiffOn_inverse.comp
      (hf.contMDiff.contMDiffOn.prodMk (hΦ.mono inter_subset_left)) fun _ hq => hq.2
  exact ⟨hO, hF, (hF.fderiv_of_isOpen hO le_rfl).clm_comp contDiffOn_const⟩

omit h in
/-- Two values of one point are changed into each other. -/
theorem turnTransition_eq_of_eq {p p' : ℝ × ℝ} {w w' : Fin d → ℂ} (hw : (p', w) ∈ V)
    (hw' : (p, w') ∈ V') (he : Φ' (p, w') = Φ (p', w)) :
    ((p, p'), w) ∈ turnDomain Φ V W' ∧ turnTransition Φ Ψ' ((p, p'), w) = w' := by
  obtain ⟨hW, hΨ⟩ := h'.left_inv _ hw'
  rw [he] at hW hΨ
  exact ⟨⟨hw, hW⟩, hΨ⟩

omit h in
/-- Where both points may be moved so may the change. -/
theorem turnTransition_congr {p p' q q' : ℝ × ℝ} {w : Fin d → ℂ}
    (hm : ((p, p'), w) ∈ turnDomain Φ V W')
    (hΦ : ∀ w, (p', w) ∈ V → (q', w) ∈ V ∧ Φ (p', w) = Φ (q', w))
    (hΦ' : ∀ w, (p, w) ∈ V' → (q, w) ∈ V' ∧ Φ' (p, w) = Φ' (q, w)) :
    ((q, q'), w) ∈ turnDomain Φ V W' ∧
      turnTransition Φ Ψ' ((q, q'), w) = turnTransition Φ Ψ' ((p, p'), w) := by
  obtain ⟨hV, he⟩ := hΦ w hm.1
  obtain ⟨hV', he'⟩ := h'.right_inv _ hm.2
  obtain ⟨hq, heq⟩ := hΦ' _ hV'
  exact turnTransition_eq_of_eq h' hV hq (heq.symm.trans (he'.trans he))

/-- Where both points may be moved so may the fibre derivative. -/
theorem turnField_congr {p p' q q' : ℝ × ℝ} {w : Fin d → ℂ}
    (hm : ((p, p'), w) ∈ turnDomain Φ V W')
    (hΦ : ∀ w, (p', w) ∈ V → (q', w) ∈ V ∧ Φ (p', w) = Φ (q', w))
    (hΦ' : ∀ w, (p, w) ∈ V' → (q, w) ∈ V' ∧ Φ' (p, w) = Φ' (q, w)) :
    turnField Φ Ψ' ((p, p'), w) = turnField Φ Ψ' ((q, q'), w) := by
  obtain ⟨hO, hF, -⟩ := contDiffOn_turnField h h'
  have hd : ∀ {a : (ℝ × ℝ) × (ℝ × ℝ)}, (a, w) ∈ turnDomain Φ V W' →
      HasFDerivAt (fun w => turnTransition Φ Ψ' (a, w)) (turnField Φ Ψ' (a, w)) w :=
    fun {a} ha => ((hF.contDiffAt (hO.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right a w)
  have hev : (fun w => turnTransition Φ Ψ' ((q, q'), w)) =ᶠ[𝓝 w]
      fun w => turnTransition Φ Ψ' ((p, p'), w) := by
    filter_upwards [(hO.preimage (Continuous.prodMk continuous_const continuous_id)).mem_nhds
      (x := w) hm] with z hz using (turnTransition_congr h' hz hΦ hΦ').2
  exact ((hd hm).congr_of_eventuallyEq hev).unique (hd (turnTransition_congr h' hm hΦ hΦ').1)

/-- The fibre derivative of the change is invertible. -/
theorem isInvertible_turnField {q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ)}
    (hq : q ∈ turnDomain Φ V W') : (turnField Φ Ψ' q).IsInvertible := by
  obtain ⟨hO, hF, -⟩ := contDiffOn_turnField h h'
  obtain ⟨⟨a, b⟩, w⟩ := q
  set τ := fun w => turnTransition Φ Ψ' ((a, b), w)
  have hτ : HasFDerivAt τ (turnField Φ Ψ' ((a, b), w)) w :=
    ((hF.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right _ w)
  have hV' : (a, τ w) ∈ V' := (h'.right_inv _ hq.2).1
  have hev : (fun w => Φ (b, w)) =ᶠ[𝓝 w] fun w => Φ' (a, τ w) := by
    filter_upwards [(hO.preimage (Continuous.prodMk continuous_const continuous_id)).mem_nhds
      (x := w) hq] with z hz using (h'.right_inv _ hz.2).2.symm
  have hd : ∀ {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {a : ℝ × ℝ}
      {g : (Fin d → ℂ) → Fin d → ℂ} {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {w : Fin d → ℂ},
      ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V → IsOpen V →
      (a, g w) ∈ V → HasFDerivAt g L w → ∀ e,
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun w => Φ (a, g w)) w e : Fin d → ℂ) =
        GLUB.fibreDeriv Φ (a, g w) (L e) := fun {Φ V a g L w} hΦ hV hm hg e => by
    have hg' := (hasFDerivAt_prodMk_right a (g w)).comp w hg
    have h := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
      (I'' := 𝓘(ℝ, Fin d → ℂ)) w ((hΦ.contMDiffAt (hV.mem_nhds hm)).mdifferentiableAt (by simp))
      hg'.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hg'.fderiv] at h
    exact ContinuousLinearMap.ext_iff.1 h e
  have key : GLUB.fibreDeriv Φ (b, w) =
      (GLUB.fibreDeriv Φ' (a, τ w)).comp (turnField Φ Ψ' ((a, b), w)) :=
    ContinuousLinearMap.ext fun e => by
      have h₁ := hd h.contMDiffOn h.isOpen_source hq.1 (g := fun w => w)
        (hasFDerivAt_id (𝕜 := ℝ) w) e
      rw [hev.mfderiv_eq] at h₁
      exact h₁.symm.trans (hd h'.contMDiffOn h'.isOpen_source hV' hτ e)
  obtain ⟨A, hA⟩ := h'.isInvertible _ hV'
  obtain ⟨B, hB⟩ := h.isInvertible _ hq.1
  refine ⟨B.trans A.symm, ContinuousLinearMap.ext fun e => A.injective ?_⟩
  have h₂ := ContinuousLinearMap.ext_iff.1 key e
  rw [← hA, ← hB] at h₂
  simpa using h₂

/-- On the edges the fibre derivative takes real vectors to real vectors. -/
theorem turnField_real {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (he : p.1 = 0 ∨ p.1 = 1)
    {w : Fin d → ℂ} (hw : w ∈ ball 0 ρ) (hwr : w ∈ realVectors d)
    (hm : ((p, cornerCoord p), w) ∈ turnDomain Φ V W')
    (hw' : turnTransition Φ Ψ' ((p, cornerCoord p), w) ∈ ball 0 ρ') {e : Fin d → ℂ}
    (hre : e ∈ realVectors d) : turnField Φ Ψ' ((p, cornerCoord p), w) e ∈ realVectors d := by
  obtain ⟨hO, hF, -⟩ := contDiffOn_turnField h h'
  obtain ⟨S, hS, hS'⟩ : ∃ S : Set X,
      (∀ v ∈ ball (0 : Fin d → ℂ) ρ, Φ (cornerCoord p, v) ∈ S ↔ v ∈ realVectors d) ∧
      ∀ v ∈ ball (0 : Fin d → ℂ) ρ', Φ' (p, v) ∈ S ↔ v ∈ realVectors d := by
    obtain ⟨s, t⟩ := p
    have hpair : ∀ c : ℝ, (cornerCoord (s, t)).1 = c →
        cornerCoord (s, t) = (c, (cornerCoord (s, t)).2) := fun c hc => Prod.ext hc rfl
    rcases he with hs | hs <;> obtain rfl : s = _ := hs
    · rcases lt_trichotomy t 0 with ht | ht | ht
      · exact ⟨Tα, hpair 1 (cornerCoord_fst_lower ht) ▸ h.edge_one _, h'.edge_lower t ht⟩
      · exact absurd (by rw [ht]; rfl) hp.2
      · exact ⟨Tβ, hpair 0 (cornerCoord_upper ht).1 ▸
          h.edge_lower _ (cornerCoord_upper ht).2, h'.edge_upper t ht⟩
    · exact ⟨Tγ, hpair 0 (cornerCoord_right t).1 ▸
        h.edge_upper _ (cornerCoord_right t).2, h'.edge_one t⟩
  set τ := fun v => turnTransition Φ Ψ' ((p, cornerCoord p), v)
  set c : ℝ → Fin d → ℂ := fun r => w + r • e
  have hc : HasDerivAt c e 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add w
    rw [one_smul] at h1
    exact h1
  have hc0 : c 0 = w := by simp [c]
  have hτ : HasFDerivAt τ (turnField Φ Ψ' ((p, cornerCoord p), w)) w :=
    ((hF.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right _ w)
  have hd : HasDerivAt (fun r => τ (c r)) (turnField Φ Ψ' ((p, cornerCoord p), w) e) 0 :=
    hτ.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have hcont : Tendsto c (𝓝 0) (𝓝 w) := hc0 ▸ hc.continuousAt.tendsto
  have hreal : ∀ᶠ r in 𝓝 (0 : ℝ), τ (c r) ∈ realVectors d := by
    filter_upwards [hcont.eventually_mem (isOpen_ball.mem_nhds hw),
      (hτ.continuousAt.tendsto.comp hcont).eventually_mem (isOpen_ball.mem_nhds hw'),
      hcont.eventually_mem ((hO.preimage
        (Continuous.prodMk continuous_const continuous_id)).mem_nhds (x := w) hm)] with r hr hr' hrO
    have hrv : c r ∈ realVectors d := fun k => by simp [c, hwr k, hre k]
    exact (hS' _ hr').1 ((h'.right_inv _ hrO.2).2 ▸ (hS _ hr).2 hrv)
  intro k
  have him := (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k)
    ).hasFDerivAt.comp_hasDerivAt 0 hd
  exact him.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (hreal.mono fun r hr => hr k))

/-- Along a section that tends to zero at the ends a smooth function of the fibre derivative of
the change, its derivative along the fibre and, times the scale, that along the strip are
bounded. -/
theorem exists_bound_turnField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → F)
    (hφ : ContDiffOn ℝ ∞ (fun q => φ (turnField Φ Ψ' q)) (turnDomain Φ V W'))
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContinuousOn ξ triangleStrip)
    (hgraph : ∀ p ∈ triangleStrip, ((p, cornerCoord p), ξ (cornerCoord p)) ∈ turnDomain Φ V W')
    (hend : ∀ ε > 0, ∃ T : ℝ, ∀ p ∈ triangleStrip,
      (T ≤ |p.2| ∨ (cornerCoord p).2 ≤ -T) → ‖ξ p‖ ≤ ε) :
    ∃ C : ℝ, ∀ p ∈ interior strip,
      let G := fun q : (ℝ × ℝ) × (Fin d → ℂ) => φ (turnField Φ Ψ' ((q.1, cornerCoord q.1), q.2))
      let q := (p, ξ (cornerCoord p))
      ‖G q‖ ≤ C ∧ ‖(fderiv ℝ G q).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ C ∧
        Punctured.scale {0} p * ‖(fderiv ℝ G q).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ C := by
  have hH := hφ
  obtain ⟨hO, -, -⟩ := contDiffOn_turnField h h'
  set O := turnDomain Φ V W'
  set H := fun q => φ (turnField Φ Ψ' q)
  set G := fun q : (ℝ × ℝ) × (Fin d → ℂ) => H ((q.1, cornerCoord q.1), q.2) with hG
  have hint : interior strip ⊆ triangleStrip := fun p hp => ⟨interior_subset hp, fun h0 => by
    rw [mem_singleton_iff.1 h0, mem_interior_strip_iff] at hp
    simp [complexStrip] at hp⟩
  set T₁ := max R R' + 1 with hT₁
  have hR : R < T₁ := (le_max_left R R').trans_lt (lt_add_one _)
  have hR' : R' < T₁ := (le_max_right R R').trans_lt (lt_add_one _)
  have hT₁' : 0 < T₁ := by linarith [h.time_nonneg]
  have hvert : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t ≠ 0 → ((σ, t) : ℝ × ℝ) ∈ triangleStrip :=
    fun σ hσ t ht => ⟨⟨hσ, trivial⟩, fun h0 => ht (congrArg Prod.snd (mem_singleton_iff.1 h0))⟩
  have hinv : ∀ σ ∈ Icc (0 : ℝ) 1, _ := fun σ hσ =>
    cornerInv_point (w := (σ, -T₁)) hσ (neg_lt_zero.2 hT₁')
  -- the three surfaces over two abscissas
  set c₁ := fun σ : ℝ × ℝ => (((σ.1, T₁) : ℝ × ℝ), holoMap (cornerInv 0) (σ.2, -T₁))
  set c₂ := fun σ : ℝ × ℝ => (((σ.1, -T₁) : ℝ × ℝ), ((σ.2, T₁) : ℝ × ℝ))
  set c₃ := fun σ : ℝ × ℝ => (holoMap (cornerInv 0) (σ.1, -T₁), ((σ.2, -T₁) : ℝ × ℝ))
  have hcur : ∀ (s : ℝ × ℝ →L[ℝ] ℝ) {σ : ℝ × ℝ}, s σ ∈ Icc (0 : ℝ) 1 →
      ContDiffAt ℝ ∞ (fun σ => holoMap (cornerInv 0) (s σ, -T₁)) σ := fun s σ hσ =>
    ContDiffAt.comp (g := holoMap (cornerInv 0)) (f := fun σ => (s σ, -T₁)) σ (hinv _ hσ).2.2
      (s.contDiff.prodMk contDiff_const).contDiffAt
  have hzero : ∀ {a b : ℝ × ℝ} {z : X}, a ∈ triangleStrip → b ∈ triangleStrip →
      Φ' (a, 0) = z → Φ (b, 0) = z → ((a, b), (0 : Fin d → ℂ)) ∈ O := fun {a b z} ha hb h₁ h₂ =>
    (turnTransition_eq_of_eq h' (h.zero_mem hb) (h'.zero_mem ha) (h₁.trans h₂.symm)).1
  obtain ⟨r₁, hr₁, C₁, hC₁⟩ := exists_bound_abscissae (K := 4) hO hH (c := c₁)
    (fun σ hσ => (contDiff_fst.prodMk contDiff_const).contDiffAt.prodMk
      (hcur (ContinuousLinearMap.snd ℝ ℝ ℝ) hσ.2))
    (fun σ hσ => hzero (hvert _ hσ.1 _ hT₁'.ne') (hinv _ hσ.2).1
      (h'.zero_pos _ (h'.zero_mem (hvert _ hσ.1 _ hT₁'.ne')) hR')
      (h.zero_corner _ (hinv _ hσ.2).1 (by rw [(hinv _ hσ.2).2.1]; linarith)))
  obtain ⟨r₂, hr₂, C₂, hC₂⟩ := exists_bound_abscissae (K := 4) hO hH (c := c₂)
    (fun σ _ => ((contDiff_fst.prodMk contDiff_const).prodMk
      (contDiff_snd.prodMk contDiff_const)).contDiffAt)
    (fun σ hσ => hzero (hvert _ hσ.1 _ (neg_ne_zero.2 hT₁'.ne')) (hvert _ hσ.2 _ hT₁'.ne')
      (h'.zero_neg _ (h'.zero_mem (hvert _ hσ.1 _ (neg_ne_zero.2 hT₁'.ne')))
        (neg_lt_neg hR'))
      (h.zero_pos _ (h.zero_mem (hvert _ hσ.2 _ hT₁'.ne')) hR))
  obtain ⟨r₃, hr₃, C₃, hC₃⟩ := exists_bound_abscissae (K := 4) hO hH (c := c₃)
    (fun σ hσ => (hcur (ContinuousLinearMap.fst ℝ ℝ ℝ) hσ.1).prodMk
      (contDiff_snd.prodMk contDiff_const).contDiffAt)
    (fun σ hσ => hzero (hinv _ hσ.1).1 (hvert _ hσ.2 _ (neg_ne_zero.2 hT₁'.ne'))
      (h'.zero_corner _ (hinv _ hσ.1).1 (by rw [(hinv _ hσ.1).2.1]; linarith))
      (h.zero_neg _ (h.zero_mem (hvert _ hσ.2 _ (neg_ne_zero.2 hT₁'.ne'))) (neg_lt_neg hR)))
  have hgd : ∀ p ∈ interior strip, ∀ w, ((p, cornerCoord p), w) ∈ O →
      HasFDerivAt G ((fderiv ℝ H ((p, cornerCoord p), w)).comp
        ((((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod
          (planeMul (cornerDeriv 0 (Complex.equivRealProdCLM.symm p)))).comp
            (fst ℝ (ℝ × ℝ) (Fin d → ℂ))).prod (snd ℝ (ℝ × ℝ) (Fin d → ℂ)))) (p, w) :=
    fun p hp w hm => by
      have hT : HasFDerivAt cornerCoord
          (planeMul (cornerDeriv 0 (Complex.equivRealProdCLM.symm p))) p :=
        hasFDerivAt_holoMap (hasDerivAt_cornerMap (mem_interior_strip_iff.1 hp))
      have hT' : HasFDerivAt (fun x => (x, cornerCoord x))
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod
            (planeMul (cornerDeriv 0 (Complex.equivRealProdCLM.symm p)))) p :=
        (hasFDerivAt_id p).prodMk hT
      have hpair : HasFDerivAt (fun q : (ℝ × ℝ) × (Fin d → ℂ) => ((q.1, cornerCoord q.1), q.2))
          ((((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod
            (planeMul (cornerDeriv 0 (Complex.equivRealProdCLM.symm p)))).comp
              (fst ℝ (ℝ × ℝ) (Fin d → ℂ))).prod (snd ℝ (ℝ × ℝ) (Fin d → ℂ))) (p, w) :=
        (hT'.comp (f := Prod.fst) (p, w) hasFDerivAt_fst).prodMk hasFDerivAt_snd
      exact ((hH.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp
        (g := H) (p, w) hpair
  -- in an end the change is that on a surface
  have hendbound : ∀ {D : Set (ℝ × ℝ)} {c : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ)} {θ : ℝ × ℝ → ℝ × ℝ}
      {r B : ℝ},
      (∀ (θ : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) (v : Fin d → ℂ), DifferentiableAt ℝ θ x →
        θ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → Punctured.scale {0} x * ‖fderiv ℝ θ x‖ ≤ 4 →
        ‖v‖ ≤ r → (c (θ x), v) ∈ O ∧ ‖H (c (θ x), v)‖ ≤ B ∧
          ‖(fderiv ℝ H (c (θ x), v)).comp (inr ℝ _ (Fin d → ℂ))‖ ≤ B ∧
          Punctured.scale {0} x * ‖fderiv ℝ (fun p => H (c (θ p), v)) x‖ ≤ B) →
      IsOpen D → D ⊆ interior strip →
      (∀ p ∈ D, DifferentiableAt ℝ θ p ∧ θ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
        Punctured.scale {0} p * ‖fderiv ℝ θ p‖ ≤ 4) →
      (∀ p ∈ D, ∀ w, ((p, cornerCoord p), w) ∈ O →
        H ((p, cornerCoord p), w) = H (c (θ p), w)) →
      ∀ p ∈ D, ‖ξ (cornerCoord p)‖ ≤ r → ‖G (p, ξ (cornerCoord p))‖ ≤ B ∧
        ‖(fderiv ℝ G (p, ξ (cornerCoord p))).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
        Punctured.scale {0} p *
          ‖(fderiv ℝ G (p, ξ (cornerCoord p))).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B := by
    intro D c θ r B hB hD hDsub hθ heq p hp hsmall
    obtain ⟨hθd, hθI, hθK⟩ := hθ p hp
    set w := ξ (cornerCoord p)
    have hmem : ((p, cornerCoord p), w) ∈ O := hgraph p (hint (hDsub hp))
    obtain ⟨hm, b₀, b₁, b₂⟩ := hB θ p w hθd hθI hθK hsmall
    have hd := hgd p (hDsub hp) w hmem
    refine ⟨by rw [hG]; simpa only [heq p hp w hmem] using b₀, ?_, ?_⟩
    · have h₁ : HasFDerivAt (fun w => G (p, w))
          ((fderiv ℝ G (p, w)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))) w :=
        hd.differentiableAt.hasFDerivAt.comp (g := G) w (hasFDerivAt_prodMk_right p w)
      have h₂ : HasFDerivAt (fun w => G (p, w))
          ((fderiv ℝ H (c (θ p), w)).comp (inr ℝ _ (Fin d → ℂ))) w := by
        refine (((hH.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp w
          (hasFDerivAt_prodMk_right (c (θ p)) w)).congr_of_eventuallyEq ?_
        filter_upwards [(hO.preimage (Continuous.prodMk continuous_const continuous_id)).mem_nhds
          (x := w) hmem] with z hz using heq p hp z hz
      rwa [h₁.unique h₂]
    · have h₁ : HasFDerivAt (fun p => G (p, w))
          ((fderiv ℝ G (p, w)).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))) p :=
        hd.differentiableAt.hasFDerivAt.comp (g := G) (f := fun p => (p, w)) p
          (hasFDerivAt_prodMk_left p w)
      have hev : (fun p => G (p, w)) =ᶠ[𝓝 p] fun p => H (c (θ p), w) := by
        have hc : ContinuousAt (fun p => ((p, cornerCoord p), w)) p :=
          (continuousAt_id.prodMk (hasFDerivAt_holoMap
            (hasDerivAt_cornerMap (mem_interior_strip_iff.1 (hDsub hp)))).continuousAt).prodMk
              continuousAt_const
        filter_upwards [hD.mem_nhds hp, hc.eventually_mem (hO.mem_nhds hmem)] with z hz hz'
          using heq z hz w hz'
      rw [← h₁.fderiv, hev.fderiv_eq]
      exact b₂
  obtain ⟨S₀, hS₀⟩ := exists_cornerCoord_ends T₁
  set S₁ := max S₀ T₁
  have hfst : ∀ x : ℝ × ℝ, Punctured.scale {0} x * ‖fderiv ℝ Prod.fst x‖ ≤ 1 := fun x =>
    mul_le_one₀ (Punctured.scale_spec _ x).2.1 (norm_nonneg _) (by
      rw [fderiv_fst]
      exact norm_fst_le ℝ ℝ ℝ)
  have hcc : ContinuousOn cornerCoord triangleStrip := contDiffOn_cornerCoord.continuousOn
  have hθ : ∀ {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}, DifferentiableAt ℝ f p → DifferentiableAt ℝ g p →
      Punctured.scale {0} p * ‖fderiv ℝ f p‖ ≤ 4 → Punctured.scale {0} p * ‖fderiv ℝ g p‖ ≤ 4 →
      DifferentiableAt ℝ (fun p => (f p, g p)) p ∧
        Punctured.scale {0} p * ‖fderiv ℝ (fun p => (f p, g p)) p‖ ≤ 4 := fun {f g p} hf hg a b =>
    ⟨hf.prodMk hg, by
      rw [hf.fderiv_prodMk hg, opNorm_prod, Prod.norm_def,
        mul_max_of_nonneg _ _ (Punctured.scale_spec _ p).1.le]
      exact max_le a b⟩
  have b₁ := hendbound (D := interior strip ∩ {p | S₁ < p.2}) hC₁
    (isOpen_interior.inter (isOpen_lt continuous_const continuous_snd)) inter_subset_left
    (θ := fun p => (p.1, (cornerCoord (cornerCoord p)).1))
    (fun p hp => by
      obtain ⟨hd, hb⟩ := scale_mul_norm_fderiv_cornerCoord_two_fst hp.1
      obtain ⟨h₁, h₂⟩ := hθ differentiableAt_fst hd ((hfst p).trans (by norm_num)) hb
      exact ⟨h₁, ⟨(interior_subset hp.1).1,
        cornerCoord_fst_mem (cornerCoord_mem_triangleStrip (hint hp.1))⟩, h₂⟩)
    (fun p hp w hm => by
      have hp2 : T₁ < p.2 := (le_max_right S₀ T₁).trans_lt hp.2
      have hT2 := (hS₀ p (hint hp.1)).2 ((le_max_left S₀ T₁).trans_lt hp.2)
      have hmem := cornerCoord_mem_triangleStrip (hint hp.1)
      have hw := hinv _ (cornerCoord_fst_mem hmem)
      exact congrArg φ <| turnField_congr h h' hm
        (fun z hz => h.static_corner (cornerCoord p, z) _ hz hmem hw.1 (by dsimp only; linarith)
          (by rw [hw.2.1]; linarith) (by rw [hw.2.1]))
        fun z hz => h'.static_pos (p, z) T₁ hz (by dsimp only; linarith) hR')
  have b₂ := hendbound (D := interior strip ∩ {p | p.2 < -S₁}) hC₂
    (isOpen_interior.inter (isOpen_lt continuous_snd continuous_const)) inter_subset_left
    (θ := fun p => (p.1, (cornerCoord p).1))
    (fun p hp => by
      obtain ⟨hd, hb⟩ := scale_mul_norm_fderiv_cornerCoord_fst hp.1
      obtain ⟨h₁, h₂⟩ := hθ differentiableAt_fst hd ((hfst p).trans (by norm_num))
        (hb.trans (by norm_num))
      exact ⟨h₁, ⟨(interior_subset hp.1).1, cornerCoord_fst_mem (hint hp.1)⟩, h₂⟩)
    (fun p hp w hm => by
      have hp2 : p.2 < -T₁ := hp.2.out.trans_le (neg_le_neg (le_max_right S₀ T₁))
      have hT := (hS₀ p (hint hp.1)).1 (hp.2.out.trans_le (neg_le_neg (le_max_left S₀ T₁)))
      exact congrArg φ <| turnField_congr h h' hm
        (fun z hz => h.static_pos (cornerCoord p, z) T₁ hz (by dsimp only; linarith) hR)
        fun z hz => h'.static_neg (p, z) (-T₁) hz (by dsimp only; linarith) (by linarith))
  have b₃ := hendbound (D := interior strip ∩ (fun p => (cornerCoord p).2) ⁻¹' Iio (-T₁)) hC₃
    ((continuous_snd.comp_continuousOn (hcc.mono hint)).isOpen_inter_preimage isOpen_interior
      isOpen_Iio) inter_subset_left
    (θ := fun p => ((cornerCoord p).1, (cornerCoord p).1))
    (fun p hp => by
      obtain ⟨hd, hb⟩ := scale_mul_norm_fderiv_cornerCoord_fst hp.1
      obtain ⟨h₁, h₂⟩ := hθ hd hd (hb.trans (by norm_num)) (hb.trans (by norm_num))
      exact ⟨h₁, ⟨cornerCoord_fst_mem (hint hp.1), cornerCoord_fst_mem (hint hp.1)⟩, h₂⟩)
    (fun p hp w hm => by
      have hp2 : (cornerCoord p).2 < -T₁ := hp.2
      have hw := hinv _ (cornerCoord_fst_mem (hint hp.1))
      exact congrArg φ <| turnField_congr h h' hm
        (fun z hz => h.static_neg (cornerCoord p, z) (-T₁) hz (by dsimp only; linarith)
          (by linarith))
        fun z hz => h'.static_corner (p, z) _ hz (hint hp.1) hw.1 (by dsimp only; linarith)
          (by rw [hw.2.1]; linarith) (by rw [hw.2.1]))
  -- the compact part
  obtain ⟨T', hT'⟩ := hend (min r₁ (min r₂ r₃)) (lt_min hr₁ (lt_min hr₂ hr₃))
  obtain ⟨S', hS'⟩ := exists_cornerCoord_ends T'
  set M := max S₁ S'
  obtain ⟨δ, hδ, hdeep⟩ := exists_corner_deep (max T₁ T')
  set S := (Icc (0 : ℝ) 1 ×ˢ Icc (-M) M) \ ball 0 δ
  have hSt : S ⊆ triangleStrip := fun p hp => ⟨⟨hp.1.1, trivial⟩, fun h0 => hp.2 (by
    rw [mem_singleton_iff.1 h0]; exact mem_ball_self hδ)⟩
  have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).diff isOpen_ball
  have hgc : ContinuousOn (fun p => ((p, cornerCoord p), ξ (cornerCoord p))) S :=
    ((continuousOn_id.prodMk hcc).prodMk
      (hξ.comp hcc fun p hp => cornerCoord_mem_triangleStrip hp)).mono hSt
  have hgm : MapsTo (fun p => ((p, cornerCoord p), ξ (cornerCoord p))) S O :=
    fun p hp => hgraph p (hSt hp)
  obtain ⟨C₄, hC₄⟩ := hSc.exists_bound_of_continuousOn (hH.continuousOn.comp hgc hgm)
  obtain ⟨C₅, hC₅⟩ := hSc.exists_bound_of_continuousOn
    ((hH.continuousOn_fderiv_of_isOpen hO (by simp)).comp hgc hgm)
  set B := max (max C₁ (max C₂ C₃)) (max C₄ (3 * C₅))
  have hmax : ∀ {a b : ℝ}, a ≤ b → b ≤ max C₁ (max C₂ C₃) → a ≤ B := fun hab hb =>
    hab.trans (hb.trans (le_max_left _ _))
  refine ⟨B, fun p hp => ?_⟩
  show ‖G _‖ ≤ B ∧ _
  have hpt := hint hp
  have hsmall : (M < p.2 ∨ p.2 < -M ∨ (cornerCoord p).2 < -max T₁ T') →
      ‖ξ (cornerCoord p)‖ ≤ min r₁ (min r₂ r₃) := fun hh =>
    hT' _ (cornerCoord_mem_triangleStrip hpt) <| by
      rcases hh with hh | hh | hh
      · exact Or.inr ((hS' p hpt).2 ((le_max_right _ _).trans_lt hh)).le
      · exact Or.inl (((hS' p hpt).1 (hh.trans_le (neg_le_neg (le_max_right _ _)))).le.trans
          (le_abs_self _))
      · refine Or.inl (le_trans ?_ (neg_le_abs _))
        linarith [le_max_right T₁ T']
  by_cases hpS : p ∈ S
  · have h₅ := hC₅ p hpS
    have hC₅0 : 0 ≤ C₅ := (norm_nonneg _).trans h₅
    obtain ⟨hs0, hs1, hsu⟩ := Punctured.scale_spec {0} p
    have h₅B : 3 * C₅ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨(hC₄ p hpS).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_, ?_⟩ <;>
      rw [(hgd p hp _ (hgraph p hpt)).fderiv, ContinuousLinearMap.comp_assoc]
    · refine ((opNorm_comp_le _ _).trans ?_).trans h₅B
      calc _ ≤ C₅ * 1 := mul_le_mul h₅ (opNorm_le_bound _ zero_le_one fun e => by
              simp [Prod.norm_def]) (norm_nonneg _) hC₅0
        _ ≤ 3 * C₅ := by linarith
    · set k := cornerDeriv 0 (Complex.equivRealProdCLM.symm p)
      have hk : ‖k‖ ≤ Punctured.unscale {0} p := by
        rw [Punctured.unscale, puncturedDensity, Finset.sum_singleton]
        exact (Real.sqrt_sq (norm_nonneg k)).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one))
      refine le_trans (mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
        (mul_le_mul h₅ (opNorm_le_bound _ (by positivity : (0 : ℝ) ≤ 1 + 2 * ‖k‖) fun e => ?_)
          (norm_nonneg _) hC₅0)) hs0.le) ?_
      · simp only [ContinuousLinearMap.comp_apply, inl_apply, prod_apply, coe_fst',
          coe_snd', coe_id', id_eq, planeMul_apply, Prod.norm_def, norm_zero,
          Real.norm_eq_abs]
        have h1 := abs_sub (e.1 * k.re) (e.2 * k.im)
        have h2 := abs_add_le (e.1 * k.im) (e.2 * k.re)
        rw [abs_mul, abs_mul] at h1 h2
        have a1 : |e.1| ≤ max |e.1| |e.2| := le_max_left _ _
        have a2 : |e.2| ≤ max |e.1| |e.2| := le_max_right _ _
        have k1 := Complex.abs_re_le_norm k
        have k2 := Complex.abs_im_le_norm k
        have hn := norm_nonneg k
        have hm : 0 ≤ max |e.1| |e.2| := (abs_nonneg _).trans a1
        refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) (by positivity) <;>
          nlinarith [abs_nonneg e.1, abs_nonneg e.2, abs_nonneg k.re, abs_nonneg k.im]
      · calc Punctured.scale {0} p * (C₅ * (1 + 2 * ‖k‖))
            ≤ C₅ * (Punctured.scale {0} p * (1 + 2 * Punctured.unscale {0} p)) := by
              rw [← mul_assoc, mul_comm (Punctured.scale {0} p) C₅, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ hC₅0
              gcongr
          _ ≤ C₅ * 3 := mul_le_mul_of_nonneg_left (by linarith) hC₅0
          _ ≤ B := by linarith
  simp only [S, Set.mem_sdiff, mem_prod, not_and_or, not_not, mem_Icc, not_le] at hpS
  rcases hpS with ((hs | hs) | (hlo | hhi)) | hball
  · exact absurd (interior_subset hp).1.1 (not_le.2 hs)
  · exact absurd (interior_subset hp).1.2 (not_le.2 hs)
  · obtain ⟨a, b, e⟩ := b₂ p ⟨hp, hlo.trans_le (neg_le_neg (le_max_left _ _))⟩
      ((hsmall (Or.inr (Or.inl hlo))).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact ⟨hmax a ((le_max_left _ _).trans (le_max_right _ _)),
      hmax b ((le_max_left _ _).trans (le_max_right _ _)),
      hmax e ((le_max_left _ _).trans (le_max_right _ _))⟩
  · obtain ⟨a, b, e⟩ := b₁ p ⟨hp, (le_max_left S₁ S').trans_lt hhi⟩
      ((hsmall (Or.inl hhi)).trans (min_le_left _ _))
    exact ⟨hmax a (le_max_left _ _), hmax b (le_max_left _ _), hmax e (le_max_left _ _)⟩
  · have hlt := hdeep p hpt (mem_ball_zero_iff.1 hball)
    obtain ⟨a, b, e⟩ := b₃ p ⟨hp, hlt.trans_le (neg_le_neg (le_max_left _ _))⟩
      ((hsmall (Or.inr (Or.inr hlt))).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨hmax a ((le_max_right _ _).trans (le_max_right _ _)),
      hmax b ((le_max_right _ _).trans (le_max_right _ _)),
      hmax e ((le_max_right _ _).trans (le_max_right _ _))⟩

end FloerAnalysis
