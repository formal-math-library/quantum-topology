/-
The linearised level at an end.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.EndInsertion

/-!
# The linearised level at an end

The derivative at zero of the equation of the neck commutes with the translations and, up to the
slope, with cut-offs.  Cut off far along an end a section of the neck tends to zero.  So the
derivative of the glued equation of a level tends at the end to that operator.

## Main results

* `BorderedFloer.Strips.Gluing.contDiffOn_neckEquation`: smoothness.
* `BorderedFloer.Strips.Gluing.fderiv_neckEquation_shift`: translation invariance of the limit.
* `BorderedFloer.Strips.Gluing.exists_bound_fderiv_neckEquation_cut`: cut-offs and the limit.
* `BorderedFloer.Strips.Gluing.exists_endCutoff_top`, `exists_endCutoff_bot`: cut-offs at the ends.
* `BorderedFloer.Strips.Gluing.isEndLimit_gluedMap`: the limit.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter Metric FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Gluing

open Linear

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : Type*} [Fintype γ]
  {P₀ : Type} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
  {a₀ : γ → TR.LeadCoeff d P₀} {b₀ : γ → TR.ZeroCoeff d P₀} {U₀ : Set P₀} {ρ₀ R₀ : γ → ℝ}

omit [Fintype γ] [FiniteDimensional ℝ P₀] in
/-- The zero section lies in the domain of the neck. -/
theorem zero_mem_neckDomain (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m))
    (hU : (0 : P₀) ∈ U₀) : (0 : γ → TR.StripSections d p) ∈ neckDomain U₀ ρ₀ := fun m =>
  ⟨hU, 0, (h₀ m).radius_pos, fun x => by simp⟩

/-- **The equation of the neck is smooth.** -/
theorem contDiffOn_neckEquation (hp2 : 2 < p) (hp : p ≠ ⊤)
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m)) :
    ContDiffOn ℝ ∞ (neckEquation (p := p) a₀ b₀) (neckDomain U₀ ρ₀) := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  refine contDiffOn_pi.2 fun m => ?_
  have hm : ContDiff ℝ ∞ fun w : γ → TR.StripSections d p => ((0 : P₀), w m) :=
    contDiff_const.prodMk (contDiff_apply ℝ (TR.StripSections d p) m)
  exact ((h₀ m).contDiffOn_stripMap hp2 hp).comp hm.contDiffOn fun w hw => hw m

/-- The derivative of the equation of the neck, at a point of the domain. -/
theorem hasFDerivAt_neckEquation (hp2 : 2 < p) (hp : p ≠ ⊤) (hU : IsOpen U₀)
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m))
    {w : γ → TR.StripSections d p} (hw : w ∈ neckDomain U₀ ρ₀) :
    HasFDerivAt (neckEquation a₀ b₀) (fderiv ℝ (neckEquation a₀ b₀) w) w :=
  (((contDiffOn_neckEquation hp2 hp h₀).contDiffAt
    ((isOpen_neckDomain hp2 hp hU).mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt

/-- The components of the derivative. -/
theorem fderiv_neckEquation_apply (hp2 : 2 < p) (hp : p ≠ ⊤) (hU : IsOpen U₀)
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m))
    {w : γ → TR.StripSections d p} (hw : w ∈ neckDomain U₀ ρ₀) (v : γ → TR.StripSections d p)
    (m : γ) :
    fderiv ℝ (neckEquation a₀ b₀) w v m =
      fderiv ℝ (TR.stripMap (a₀ m) (b₀ m)) ((0 : P₀), w m) ((0 : P₀), v m) := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  have h₁ := hasFDerivAt_pi'.1 (hasFDerivAt_neckEquation hp2 hp hU h₀ hw) m
  have h₂ : HasFDerivAt (fun w : γ → TR.StripSections d p => ((0 : P₀), w m))
      ((0 : (γ → TR.StripSections d p) →L[ℝ] P₀).prod
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : γ => TR.StripSections d p) m)) w :=
    (hasFDerivAt_const (0 : P₀) w).prodMk (hasFDerivAt_apply m w)
  have h₃ := ((((h₀ m).contDiffOn_stripMap hp2 hp).contDiffAt
    ((TR.isOpen_stripDomain hp2 hp hU _).mem_nhds (hw m))).differentiableAt
      (by simp)).hasFDerivAt.comp w h₂
  exact congrArg (fun L : (γ → TR.StripSections d p) →L[ℝ] _ => L v) (h₁.unique h₃)

omit [Fintype γ] [FiniteDimensional ℝ P₀] in
/-- The derivative of the expression of a strip at the zero jet. -/
theorem fderiv_jetExpr_zero (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m))
    (hU : (0 : P₀) ∈ U₀) (m : γ) {x : ℝ × ℝ} (hx : x ∈ strip) (j : TR.Jet d) :
    fderiv ℝ (TR.jetExpr (a₀ m) (b₀ m) x) 0 (0, j) =
      j.2.1 + a₀ m x 0 j.2.2 + fderiv ℝ (b₀ m x) 0 (0, j.1) := by
  have hmem : ((x, (0 : P₀ × (Fin d → ℂ))) : (ℝ × ℝ) × P₀ × (Fin d → ℂ)) ∈
      strip ×ˢ U₀ ×ˢ ball (0 : Fin d → ℂ) (ρ₀ m) :=
    ⟨hx, hU, mem_ball_self (h₀ m).radius_pos⟩
  have hin : MapsTo (fun q : P₀ × (Fin d → ℂ) => (x, q)) (U₀ ×ˢ ball (0 : Fin d → ℂ) (ρ₀ m))
      (strip ×ˢ U₀ ×ˢ ball (0 : Fin d → ℂ) (ρ₀ m)) := fun q hq => ⟨hx, hq⟩
  have hopen := ((h₀ m).isOpen.prod (isOpen_ball (x := (0 : Fin d → ℂ)) (ε := ρ₀ m))).mem_nhds
    hmem.2
  have ha : HasFDerivAt (a₀ m x) (fderiv ℝ (a₀ m x) 0) (0 : P₀ × (Fin d → ℂ)) :=
    ((((h₀ m).contDiffOn_lead.comp (contDiff_prodMk_right x).contDiffOn hin).contDiffAt
      hopen).differentiableAt (by simp)).hasFDerivAt
  have hb : HasFDerivAt (b₀ m x) (fderiv ℝ (b₀ m x) 0) (0 : P₀ × (Fin d → ℂ)) :=
    ((((h₀ m).contDiffOn_zero.comp (contDiff_prodMk_right x).contDiffOn hin).contDiffAt
      hopen).differentiableAt (by simp)).hasFDerivAt
  set F₁ := ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  set L : P₀ × TR.Jet d →L[ℝ] P₀ × (Fin d → ℂ) :=
    (ContinuousLinearMap.fst ℝ P₀ (TR.Jet d)).prod
      (F₁.comp (ContinuousLinearMap.snd ℝ P₀ (TR.Jet d)))
  set Ls : P₀ × TR.Jet d →L[ℝ] (Fin d → ℂ) :=
    ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp
      (ContinuousLinearMap.snd ℝ P₀ (TR.Jet d))
  set Lt : P₀ × TR.Jet d →L[ℝ] (Fin d → ℂ) :=
    ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp
      (ContinuousLinearMap.snd ℝ P₀ (TR.Jet d))
  have hA := HasFDerivAt.comp (g := a₀ m x) (f := L) (0 : P₀ × TR.Jet d)
    (by rw [map_zero]; exact ha) L.hasFDerivAt
  have hB := HasFDerivAt.comp (g := b₀ m x) (f := L) (0 : P₀ × TR.Jet d)
    (by rw [map_zero]; exact hb) L.hasFDerivAt
  have h := (Ls.hasFDerivAt.add (hA.clm_apply Lt.hasFDerivAt)).add hB
  rw [(show HasFDerivAt (TR.jetExpr (a₀ m) (b₀ m) x) _ (0 : P₀ × TR.Jet d) from h).fderiv]
  simp [L, Ls, Lt, F₁, Prod.mk_zero_zero]

omit [Fintype γ] [FiniteDimensional ℝ P₀] in
/-- On one strip an operator with the jets of the derivative at zero commutes with a cut-off up
to its slope. -/
theorem norm_cut_sub_le_of_ae (hU : (0 : P₀) ∈ U₀)
    {K : ℝ} (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m)) (m : γ) {C η : ℝ}
    (hC : ∀ x ∈ strip, ‖a₀ m x 0‖ ≤ C) {f : slowFunctions}
    (hη : ∀ t, |deriv (f : ℝ → ℝ) t| ≤ η)
    {D : TR.StripSections d p → Lp (Fin d → ℂ) p (volume.restrict strip)}
    (hD : ∀ ξ, D ξ =ᵐ[volume.restrict strip]
      fun x => fderiv ℝ (TR.jetExpr (a₀ m) (b₀ m) x) 0 (0, CR.jet ξ x))
    (ξ : TR.StripSections d p) :
    ‖D (jetMul hW f ξ) - timeMul (volume.restrict strip) p (Fin d → ℂ) f (D ξ)‖ ≤
      C * η * ‖ξ‖ := by
  rw [Submodule.coe_norm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (D (jetMul hW f ξ))
      (timeMul (volume.restrict strip) p (Fin d → ℂ) f (D ξ)),
    coeFn_timeMul f (D ξ), hD (jetMul hW f ξ), hD ξ, coeFn_jetMul hW f ξ, CR.ae_mem_strip]
    with x h₁ h₂ h₃ h₄ hj hx
  have hj' : CR.jet (jetMul hW f ξ) x = GLUA.cutField (f : ℝ → ℝ) x (CR.jet ξ x) := hj
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄, hj', fderiv_jetExpr_zero h₀ hU m hx,
    fderiv_jetExpr_zero h₀ hU m hx, GLUA.cutField_apply]
  refine (congrArg norm (jetOp_cut_sub (a₀ m x 0)
    ((fderiv ℝ (b₀ m x) 0).comp (ContinuousLinearMap.inr ℝ P₀ (Fin d → ℂ))) _ _
    (CR.jet ξ x).1 (CR.jet ξ x).2.1 (CR.jet ξ x).2.2)).trans_le ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc |deriv (f : ℝ → ℝ) x.2| * ‖a₀ m x 0 (CR.jet ξ x).1‖ ≤ η * (C * ‖CR.jet ξ x‖) :=
        mul_le_mul (hη _) (ContinuousLinearMap.le_of_opNorm_le_of_le _ (hC x hx) (norm_fst_le _))
          (norm_nonneg _) ((abs_nonneg _).trans (hη 0))
    _ = C * η * ‖CR.jet ξ x‖ := by ring

/-- **Cut-offs and the limit.**  The derivative at zero of the equation of the neck commutes with
cut-offs up to a multiple of their slopes. -/
theorem exists_bound_fderiv_neckEquation_cut (hp2 : 2 < p) (hp : p ≠ ⊤) (hUo : IsOpen U₀)
    (hU : (0 : P₀) ∈ U₀) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m)) :
    ∃ C, ∀ (f : slowFunctions) (η : ℝ), (∀ t, |deriv (f : ℝ → ℝ) t| ≤ η) →
      ∀ w : γ → TR.StripSections d p,
        ‖fderiv ℝ (neckEquation a₀ b₀) 0 (neckMul γ hW f w) -
          neckValueMul d p γ f (fderiv ℝ (neckEquation a₀ b₀) 0 w)‖ ≤ C * η * ‖w‖ := by
  choose C hC using fun m => TR.exists_bound_of_static
    (Z := P₀ × (Fin d → ℂ)) (isCompact_singleton (x := (0 : P₀ × (Fin d → ℂ)))) (f := a₀ m)
    ((h₀ m).contDiffOn_lead.continuousOn.mono (prod_mono le_rfl
      (singleton_subset_iff.2 ⟨hU, mem_ball_self (h₀ m).radius_pos⟩)))
    (fun s hs t ht z hz => ((h₀ m).static_pos s hs t ht z
      (hz ▸ ⟨hU, mem_ball_self (h₀ m).radius_pos⟩)).1)
    (fun s hs t ht z hz => ((h₀ m).static_neg s hs t ht z
      (hz ▸ ⟨hU, mem_ball_self (h₀ m).radius_pos⟩)).1)
  refine ⟨∑ m, |C m|, fun f η hη w => ?_⟩
  have hη₀ : 0 ≤ η := (abs_nonneg _).trans (hη 0)
  have hz := zero_mem_neckDomain (p := p) h₀ hU
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun m => ?_
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right
    ((le_abs_self (C m)).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C i))
      (Finset.mem_univ m))) hη₀) (norm_le_pi_norm w m) (norm_nonneg _) (by positivity))
  simp only [Pi.sub_apply, neckValueMul, piMul_apply, fderiv_neckEquation_apply hp2 hp hUo h₀ hz]
  refine norm_cut_sub_le_of_ae hU hW h₀ m (fun x hx => hC m x hx 0 rfl) hη
    (D := fun ξ => fderiv ℝ (TR.stripMap (a₀ m) (b₀ m))
      ((0 : P₀), (0 : γ → TR.StripSections d p) m) ((0 : P₀), ξ)) (fun ξ => ?_) (w m)
  filter_upwards [(h₀ m).fderiv_stripMap_ae hp2 hp (hz m) ((0 : P₀), ξ),
    Lp.coeFn_zero (TR.Jet d) p (volume.restrict strip)] with x hx h0
  rw [hx, show CR.jet ((0 : γ → TR.StripSections d p) m) x = 0 from h0]
  rfl

/-- **Translation invariance of the limit.** -/
theorem fderiv_neckEquation_shift (hp2 : 2 < p) (hp : p ≠ ⊤) (hUo : IsOpen U₀)
    (hU : (0 : P₀) ∈ U₀) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m))
    (hstat : ∀ m, ∀ x ∈ strip, ∀ c, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ m),
      a₀ m (GLUA.timeShift c x) (0, v) = a₀ m x (0, v) ∧
      b₀ m (GLUA.timeShift c x) (0, v) = b₀ m x (0, v))
    (c : ℝ) (w : γ → TR.StripSections d p) :
    fderiv ℝ (neckEquation a₀ b₀) 0 (piIsometry γ (hW.shiftEquiv c) w) =
      piIsometry γ (GLUA.translationEquiv GLUA.isTimeInvariant_strip c (Fin d → ℂ))
        (fderiv ℝ (neckEquation a₀ b₀) 0 w) := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  have hz := zero_mem_neckDomain (p := p) h₀ hU
  set S : (γ → TR.StripSections d p) →L[ℝ] (γ → TR.StripSections d p) :=
    (piIsometry γ (hW.shiftEquiv c)).toContinuousLinearEquiv.toContinuousLinearMap
  set T : (γ → Lp (Fin d → ℂ) p (volume.restrict strip)) →L[ℝ]
      (γ → Lp (Fin d → ℂ) p (volume.restrict strip)) :=
    (piIsometry γ (GLUA.translationEquiv GLUA.isTimeInvariant_strip c
      (Fin d → ℂ))).toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ := HasFDerivAt.comp (g := neckEquation a₀ b₀) (f := S) (0 : γ → TR.StripSections d p)
    (by rw [map_zero]; exact hasFDerivAt_neckEquation hp2 hp hUo h₀ hz) S.hasFDerivAt
  have h₂ := T.hasFDerivAt.comp (0 : γ → TR.StripSections d p)
    (hasFDerivAt_neckEquation hp2 hp hUo h₀ hz)
  have hev : (fun w => neckEquation a₀ b₀ (S w)) =ᶠ[𝓝 0] fun w => T (neckEquation a₀ b₀ w) :=
    eventually_of_mem ((isOpen_neckDomain hp2 hp hUo).mem_nhds hz) fun w hw =>
      neckEquation_shift hp2 hp hW h₀ hstat c hw
  exact congrArg (fun L : (γ → TR.StripSections d p) →L[ℝ] _ => L w)
    ((h₁.congr_of_eventuallyEq hev.symm).unique h₂)

/-- Cut-offs that are one late at the upper end, with bounded slope. -/
theorem exists_endCutoff_top :
    ∃ (χ : ℝ → slowFunctions) (C : ℝ), (∀ r, ∀ a ∈ supportedIn (Ici r), a * χ r = a) ∧
      (∀ r, χ r * χ (r - 1) = χ r) ∧ ∀ r, χ r ∈ supportedIn (Ici (r - 1)) ∧
        ∀ t, |(χ r : ℝ → ℝ) t| ≤ C ∧ |deriv (χ r : ℝ → ℝ) t| ≤ C := by
  obtain ⟨C, -, hC⟩ := GLUA.exists_slope_upperCut
  have h1 : ∀ r t : ℝ, r ≤ t → GLUA.upperCut (1 - r) 4 t = 1 := fun r t h =>
    step_eq_one (by norm_num) (by linarith)
  have h0 : ∀ r t : ℝ, t ≤ r - 1 → GLUA.upperCut (1 - r) 4 t = 0 := fun r t h =>
    step_eq_zero (by norm_num) (by linarith)
  refine ⟨fun r => step (1 - r) 4, max 1 (C / |(4 : ℝ)|), fun r a ha => ?_, fun r => ?_,
    fun r => ⟨fun t ht => ?_, fun t => ⟨(GLUA.abs_upperCut_le _ _ t).trans (le_max_left _ _),
      (hC _ _ t).trans (le_max_right _ _)⟩⟩⟩
  · refine Subtype.ext (funext fun t => ?_)
    show (a : ℝ → ℝ) t * GLUA.upperCut (1 - r) 4 t = (a : ℝ → ℝ) t
    by_cases ht : t ∈ Ici r
    · rw [h1 r t ht, mul_one]
    · rw [ha t ht, zero_mul]
  · refine Subtype.ext (funext fun t => ?_)
    show GLUA.upperCut (1 - r) 4 t * GLUA.upperCut (1 - (r - 1)) 4 t = GLUA.upperCut (1 - r) 4 t
    rcases le_total t (r - 1) with ht | ht
    · rw [h0 r t ht, zero_mul]
    · rw [h1 _ t ht, mul_one]
  · rw [mem_Ici, not_le] at ht
    exact h0 r t ht.le

/-- Cut-offs that are one early at the lower end, with bounded slope. -/
theorem exists_endCutoff_bot :
    ∃ (χ : ℝ → slowFunctions) (C : ℝ), (∀ r, ∀ a ∈ supportedIn (Iic (-r)), a * χ r = a) ∧
      (∀ r, χ r * χ (r - 1) = χ r) ∧ ∀ r, χ r ∈ supportedIn (Iic (-(r - 1))) ∧
        ∀ t, |(χ r : ℝ → ℝ) t| ≤ C ∧ |deriv (χ r : ℝ → ℝ) t| ≤ C := by
  obtain ⟨C, -, hC⟩ := GLUA.exists_slope_upperCut
  have h1 : ∀ r t : ℝ, t ≤ -r → 1 - GLUA.upperCut r 4 t = 1 := fun r t h => by
    rw [step_eq_zero (by norm_num) (by linarith), sub_zero]
  have h0 : ∀ r t : ℝ, -(r - 1) ≤ t → 1 - GLUA.upperCut r 4 t = 0 := fun r t h => by
    rw [step_eq_one (by norm_num) (by linarith), sub_self]
  refine ⟨fun r => 1 - step r 4, max 1 (C / |(4 : ℝ)|), fun r a ha => ?_, fun r => ?_,
    fun r => ⟨fun t ht => ?_, fun t => ⟨(GLUA.abs_lowerCut_le _ _ t).trans (le_max_left _ _), ?_⟩⟩⟩
  · refine Subtype.ext (funext fun t => ?_)
    show (a : ℝ → ℝ) t * (1 - GLUA.upperCut r 4 t) = (a : ℝ → ℝ) t
    by_cases ht : t ∈ Iic (-r)
    · rw [h1 r t ht, mul_one]
    · rw [ha t ht, zero_mul]
  · refine Subtype.ext (funext fun t => ?_)
    show (1 - GLUA.upperCut r 4 t) * (1 - GLUA.upperCut (r - 1) 4 t) = 1 - GLUA.upperCut r 4 t
    rcases le_total (-(r - 1)) t with ht | ht
    · rw [h0 r t ht, zero_mul]
    · rw [h1 _ t ht, mul_one]
  · rw [mem_Iic, not_le] at ht
    exact h0 r t ht.le
  · show |deriv (GLUA.lowerCut r 4) t| ≤ _
    rw [GLUA.deriv_lowerCut, abs_neg]
    exact (hC _ _ t).trans (le_max_right _ _)

variable {ι : Type*} [Fintype ι] {ch : γ ↪ ι} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] {r G : ι → ι → Transfer d} {a : ι → TR.LeadCoeff d Q}
  {b : ι → TR.ZeroCoeff d Q} {U : Set Q} {ρ R : ι → ℝ} {S S' : GluingSystem ι d}

/-- **The limit at an end** of the derivative of the glued equation of a level. -/
theorem isEndLimit_gluedMap (hp2 : 2 < p) (hp : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    {far : ℝ → Set ℝ} (hfar : Antitone far) (hclosed : ∀ s, IsClosed (far s))
    (hout : ∀ t, ∀ᶠ s in atTop, t ∉ far s) {χ : ℝ → slowFunctions} {C : ℝ}
    (hχ : ∀ s, ∀ f ∈ supportedIn (far s), f * χ s = f) (hχ' : ∀ s, χ s * χ (s - 1) = χ s)
    (hχb : ∀ s, χ s ∈ supportedIn (far (s - 1)) ∧
      ∀ t, |(χ s : ℝ → ℝ) t| ≤ C ∧ |deriv (χ s : ℝ → ℝ) t| ≤ C)
    {r₀ : ℝ} (hI' : volume (frontier (far r₀)) = 0) (hUo : IsOpen U) (hU₀o : IsOpen U₀)
    (hU₀ : (0 : P₀) ∈ U₀)
    (hS : IsIsolatedCharts S.glue ch (far r₀)) (hS' : IsIsolatedCharts S'.glue ch (far r₀))
    (hr : IsIsolatedCharts r ch (far r₀)) (hG : IsIsolatedCharts G ch (far r₀))
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m))
    (hend : ∀ m, ∀ x ∈ strip, x.2 ∈ far r₀ → ∀ q ∈ U, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ m),
      a (ch m) x (q, v) = a₀ m x (0, v) ∧ b (ch m) x (q, v) = b₀ m x (0, v))
    {z₀ : Q × (ι → TR.StripSections d p)} (hz₀ : z₀ ∈ gluedDomain r U ρ)
    (hc₀ : (fun m => z₀.2 (ch m)) ∈ neckDomain U₀ ρ₀) {N : Q × S.sections p → S'.values p}
    (hN : ∀ x, (N x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r G a b (z₀ + (x.1, (x.2 : ι → TR.StripSections d p))))
    {D : Q × S.sections p →L[ℝ] S'.values p} (hD : HasFDerivAt N D 0) :
    IsEndLimit (W := γ → TR.StripSections d p)
      (V := γ → Lp (Fin d → ℂ) p (volume.restrict strip))
      ((sectionEnd hp hp2 hW hS.1).withParam Q) (valueEnd hp hS'.1)
      (fderiv ℝ (neckEquation a₀ b₀) 0) D far := by
  have hO : {x : Q × S.sections p | z₀ + (x.1, (x.2 : ι → TR.StripSections d p)) ∈
      gluedDomain r U ρ} ∈ 𝓝 0 := by
    have hcont : Continuous fun x : Q × S.sections p =>
        z₀ + (x.1, (x.2 : ι → TR.StripSections d p)) :=
      continuous_const.add (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    exact hcont.continuousAt.preimage_mem_nhds ((isOpen_gluedDomain hp2 hp r hUo ρ).mem_nhds
      ((show z₀ + ((0 : Q × S.sections p).1,
        ((0 : Q × S.sections p).2 : ι → TR.StripSections d p)) = z₀ from add_zero z₀).symm ▸ hz₀))
  obtain ⟨C', hC'⟩ := exists_bound_fderiv_neckEquation_cut (p := p) hp2 hp hU₀o hU₀ hW h₀
  have hcont : ContinuousAt (fderiv ℝ (neckEquation (p := p) a₀ b₀)) 0 :=
    ((contDiffOn_neckEquation hp2 hp h₀).continuousOn_fderiv_of_isOpen
      (isOpen_neckDomain hp2 hp hU₀o) (by simp)).continuousAt
      ((isOpen_neckDomain hp2 hp hU₀o).mem_nhds (zero_mem_neckDomain h₀ hU₀))
  have htail : Tendsto (fun s => neckMul γ hW (χ s) fun m => z₀.2 (ch m)) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun m => tendsto_jetMul_tail hW hp (I := fun s => far (s - 1))
      (fun s => (hclosed _).measurableSet)
      (fun t => (tendsto_atTop_add_const_right _ (-1) tendsto_id).eventually (hout t) |>.mono
        fun s hs => by simpa [sub_eq_add_neg] using hs)
      (.of_forall fun s => hχb s)
      (.of_forall fun s t => deriv_eq_zero_of_mem_supportedIn (hclosed _) (hχb s).1) _
  exact isEndLimit_of_equation (isNeck_neckMul hW) isNeck_neckValueMul hfar
    (isLevelEquation_gluedMap hp2 hp hW hS.1 hS'.1 hr.1 hG.1 h h₀ hend z₀ hN)
    (isEndInsertion_gluedMap hp2 hp hW (hclosed _) hI' hS hS' hr hG h h₀ hend hz₀ hc₀ hN)
    (isLocalEquation_neckEquation hp2 hp hW h₀) hO (isOpen_neckDomain hp2 hp hU₀o)
    (zero_mem_neckDomain h₀ hU₀) hc₀ hD (fun w hw => hasFDerivAt_neckEquation hp2 hp hU₀o h₀ hw)
    hcont hC' hχ hχ' htail

end BorderedFloer.Strips.Gluing
