/-
The glued equation of a level is the equation of the neck at an end.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Pregluing
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Strips
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Map

/-!
# The equation of a level at an end

At an end a level reads and glues each chart by itself and its coefficients are those of the
middle generator, which depend neither on the parameters nor on the time.  So there its glued
equation is the equation of the neck, which is local and commutes with the translations.

## Main definitions

* `BorderedFloer.Strips.Gluing.End.withParam`: an end of a space with parameters.
* `BorderedFloer.Strips.Gluing.neckEquation`, `neckDomain`: the equation of the neck.

## Main results

* `BorderedFloer.Strips.Gluing.isLocalEquation_neckEquation`: locality.
* `BorderedFloer.Strips.Gluing.neckEquation_shift`: translation invariance.
* `BorderedFloer.Strips.Gluing.isLevelEquation_gluedMap`: the level at the end.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter Metric FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Gluing

open Linear

section Param

variable {A : Type*} [CommRing A] [Algebra ℝ A] {W X : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] {ρ : A →ₐ[ℝ] W →L[ℝ] W} {U : Ideal A}

/-- An end of the second factor as an end of the product with parameters that the end does not
see. -/
def End.withParam (e : End ρ U X) (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q] :
    End ρ U (Q × X) where
  out := e.out.comp (ContinuousLinearMap.snd ℝ Q X)
  inn := (ContinuousLinearMap.inr ℝ Q X).comp e.inn
  cut_out_inn a ha b hb w := e.cut_out_inn a ha b hb w

end Param

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Where the field is the identity and the change is the identity, a transfer keeps jets. -/
theorem jetField_eq_self (τ : Transfer d) {x : ℝ × ℝ}
    (hm : τ.mult =ᶠ[𝓝 x] fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ))
    (hT : holoMap τ.map =ᶠ[𝓝 x] id) (j : TR.Jet d) : τ.jetField x j = j := by
  have hT' : (τ.map : ℂ → ℂ) =ᶠ[𝓝 (Complex.equivRealProdCLM.symm x)] id := by
    have hc := Complex.equivRealProdCLM.continuous.tendsto' (Complex.equivRealProdCLM.symm x) x
      (by simp)
    filter_upwards [hc.eventually hT] with z hz
    rw [holoMap, ContinuousLinearEquiv.symm_apply_apply] at hz
    exact Complex.equivRealProdCLM.injective hz
  rw [Transfer.jetField_apply, hm.fderiv_eq, hT'.deriv_eq, deriv_id, hm.eq_of_nhds]
  simp

/-- Where the field vanishes nearby, a transfer has no jets. -/
theorem jetField_eq_zero (τ : Transfer d) {x : ℝ × ℝ} (hm : τ.mult =ᶠ[𝓝 x] fun _ => 0)
    (j : TR.Jet d) : τ.jetField x j = 0 := by
  rw [Transfer.jetField_apply, hm.fderiv_eq, hm.eq_of_nhds]
  simp

variable {γ ι : Type*} [Fintype γ] [Fintype ι] {ch : γ ↪ ι} {I : Set ℝ}

omit [Fintype γ] in
/-- At the inner times of an end the jets read on its charts are those of the family. -/
theorem ae_jet_combine_end (hp : p ≠ ⊤) {M : ι → ι → Transfer d} (hM : IsEndCharts M ch I)
    (η : ι → TR.StripSections d p) (m : γ) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x.2 ∈ interior I →
      CR.jet (combine M p η (ch m)) x = CR.jet (η (ch m)) x := by
  classical
  have hsum : CR.jet (combine M p η (ch m)) =ᵐ[volume.restrict strip]
      fun x => ∑ i, (M (ch m) i).jetField x (CR.jet (η i) (holoMap (M (ch m) i).map x)) := by
    rw [combine_apply, show CR.jet (∑ i, (M (ch m) i).pullSection p (η i)) =
      ∑ i, CR.jet ((M (ch m) i).pullSection p (η i)) from Submodule.coe_sum _ _ _]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i =>
        CR.jet ((M (ch m) i).pullSection p (η i)),
      ae_all_iff.2 fun i => (M (ch m) i).jet_pullSection hp (η i)] with x hx hx'
    rw [hx, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hx' i
  filter_upwards [hsum, ae_restrict_mem_interior] with x hx hxi hI
  have hev : ∀ᶠ y in 𝓝 x, y ∈ strip ∧ y.2 ∈ I := by
    filter_upwards [isOpen_interior.mem_nhds hxi,
      (isOpen_interior.preimage continuous_snd).mem_nhds hI] with y hy hy'
    exact ⟨interior_subset hy, interior_subset hy'⟩
  rw [hx, Finset.sum_eq_single (ch m) (fun i _ hi => ?_) (by simp)]
  · rw [jetField_eq_self _ (hev.mono fun y hy => (hM m y hy.1 hy.2).1.1)
      (hev.mono fun y hy => (hM m y hy.1 hy.2).1.2)]
    rw [(hM m x (interior_subset hxi) (interior_subset hI)).1.2]
  · exact jetField_eq_zero _ (hev.mono fun y hy => (hM m y hy.1 hy.2).2 i hi) _

variable {P₀ : Type} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
  {a₀ : γ → TR.LeadCoeff d P₀} {b₀ : γ → TR.ZeroCoeff d P₀} {U₀ : Set P₀} {ρ₀ R₀ : γ → ℝ}

/-- The equation of the strips of a neck. -/
def neckEquation (a₀ : γ → TR.LeadCoeff d P₀) (b₀ : γ → TR.ZeroCoeff d P₀)
    (w : γ → TR.StripSections d p) : γ → Lp (Fin d → ℂ) p (volume.restrict strip) :=
  fun m => TR.stripMap (a₀ m) (b₀ m) (0, w m)

/-- The sections of the neck with values in the balls of its coefficients. -/
def neckDomain (U₀ : Set P₀) (ρ₀ : γ → ℝ) : Set (γ → TR.StripSections d p) :=
  {w | ∀ m, ((0 : P₀), w m) ∈ TR.stripDomain U₀ (ρ₀ m)}

omit [NormedSpace ℝ P₀] in
/-- The domain of the neck is open. -/
theorem isOpen_neckDomain (hp2 : 2 < p) (hp : p ≠ ⊤) (hU : IsOpen U₀) :
    IsOpen (neckDomain (d := d) (p := p) U₀ ρ₀) := by
  rw [neckDomain, ofPred_forall]
  exact isOpen_iInter_of_finite fun m => (TR.isOpen_stripDomain hp2 hp hU _).preimage
    (continuous_const.prodMk (continuous_apply m))

variable [FiniteDimensional ℝ P₀]

omit [Fintype γ] in
/-- The equation of the neck, pointwise on jets. -/
theorem neckEquation_ae (hp2 : 2 < p) (hp : p ≠ ⊤)
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m))
    {w : γ → TR.StripSections d p} (hw : w ∈ neckDomain U₀ ρ₀) (m : γ) :
    neckEquation a₀ b₀ w m =ᵐ[volume.restrict strip]
      fun x => TR.jetExpr (a₀ m) (b₀ m) x (0, CR.jet (w m) x) :=
  (h₀ m).stripMap_ae hp2 hp (hw m)

/-- **Locality.**  Sections with the same product with a cut-off have equations with the same
product. -/
theorem isLocalEquation_neckEquation (hp2 : 2 < p) (hp : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m)) :
    IsLocalEquation (W := γ → TR.StripSections d p)
      (V := γ → Lp (Fin d → ℂ) p (volume.restrict strip)) (neckMul γ hW) (neckValueMul d p γ)
      (neckEquation a₀ b₀) (neckDomain U₀ ρ₀) := by
  intro a w hw w' hw' h
  funext m
  have hm : jetMul hW a (w m) = jetMul hW a (w' m) := congrFun h m
  simp only [neckValueMul, piMul_apply]
  refine Lp.ext ?_
  filter_upwards [coeFn_timeMul a (neckEquation a₀ b₀ w m),
    coeFn_timeMul a (neckEquation a₀ b₀ w' m), neckEquation_ae hp2 hp h₀ hw m,
    neckEquation_ae hp2 hp h₀ hw' m, coeFn_jetMul hW a (w m), coeFn_jetMul hW a (w' m)]
    with x e₁ e₂ e₃ e₄ e₅ e₆
  rw [e₁, e₂, e₃, e₄]
  by_cases ha : (a : ℝ → ℝ) x.2 = 0
  · simp [ha]
  rw [hm, e₆, GLUA.cutField_apply, GLUA.cutField_apply] at e₅
  simp only [Prod.mk.injEq] at e₅
  obtain ⟨hv, hs, ht⟩ := e₅
  have hv' := smul_right_injective _ ha hv
  have hs' := smul_right_injective _ ha hs
  rw [hv'] at ht
  have hj : CR.jet (w' m) x = CR.jet (w m) x :=
    Prod.ext hv' (Prod.ext hs' (smul_right_injective _ ha (add_right_cancel ht)))
  rw [hj]

/-- The representative of a translated section. -/
theorem rep_shift {K : ℝ} (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (c : ℝ) (ξ : TR.StripSections d p) {x : ℝ × ℝ} (hx : x ∈ strip) :
    CR.rep (hW.shift c ξ) x = CR.rep ξ (GLUA.timeShift c x) := by
  refine CR.rep_eqOn _ ((CR.continuousOn_rep ξ).comp (by fun_prop)
    fun y hy => GLUA.timeShift_mem_strip_iff.2 hy) ?_ hx
  filter_upwards [GLUA.coeFn_translation (hμ := GLUA.isTimeInvariant_strip) c (CR.jet ξ),
    (GLUA.isTimeInvariant_strip c).quasiMeasurePreserving.ae (CR.rep_ae_eq ξ)] with y h₁ h₂
  exact (congrArg Prod.fst h₁).trans h₂

omit [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀] in
/-- Translations keep the domain of the neck. -/
theorem shift_mem_neckDomain {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) (c : ℝ)
    {w : γ → TR.StripSections d p} (hw : w ∈ neckDomain U₀ ρ₀) :
    piIsometry γ (hW.shiftEquiv c) w ∈ neckDomain U₀ ρ₀ := by
  intro m
  obtain ⟨hU, r, hr, hb⟩ := hw m
  refine ⟨hU, r, hr, fun x => ?_⟩
  show ‖CR.rep (hW.shift c (w m)) x‖ ≤ r
  by_cases hx : x ∈ strip
  · rw [rep_shift hW c (w m) hx]
    exact hb _
  · rw [CR.rep_of_notMem _ hx, norm_zero]
    exact (norm_nonneg _).trans (hb x)

/-- **Translation invariance** for coefficients that do not depend on the time. -/
theorem neckEquation_shift (hp2 : 2 < p) (hp : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m))
    (hstat : ∀ m, ∀ x ∈ strip, ∀ c, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ m),
      a₀ m (GLUA.timeShift c x) (0, v) = a₀ m x (0, v) ∧
      b₀ m (GLUA.timeShift c x) (0, v) = b₀ m x (0, v))
    (c : ℝ) {w : γ → TR.StripSections d p} (hw : w ∈ neckDomain U₀ ρ₀) :
    neckEquation a₀ b₀ (piIsometry γ (hW.shiftEquiv c) w) =
      piIsometry γ (GLUA.translationEquiv GLUA.isTimeInvariant_strip c (Fin d → ℂ))
        (neckEquation a₀ b₀ w) := by
  funext m
  obtain ⟨-, r, hr, hb⟩ := hw m
  refine Lp.ext ?_
  show _ =ᵐ[_] ⇑(GLUA.translation GLUA.isTimeInvariant_strip c (neckEquation a₀ b₀ w m))
  filter_upwards [neckEquation_ae hp2 hp h₀ (shift_mem_neckDomain hW c hw) m,
    GLUA.coeFn_translation (hμ := GLUA.isTimeInvariant_strip) c (neckEquation a₀ b₀ w m),
    (GLUA.isTimeInvariant_strip c).quasiMeasurePreserving.ae (neckEquation_ae hp2 hp h₀ hw m),
    (GLUA.isTimeInvariant_strip c).quasiMeasurePreserving.ae (CR.rep_ae_eq (w m)),
    GLUA.coeFn_translation (hμ := GLUA.isTimeInvariant_strip) c (CR.jet (w m)),
    CR.ae_mem_strip] with x h₁ h₂ h₃ h₄ h₅ hx
  have hjet : CR.jet ((piIsometry γ (hW.shiftEquiv c) w) m) x =
      CR.jet (w m) (GLUA.timeShift c x) := h₅
  refine h₁.trans (Eq.trans ?_ (h₂.trans h₃).symm)
  rw [hjet]
  have hball : (CR.jet (w m) (GLUA.timeShift c x)).1 ∈ ball (0 : Fin d → ℂ) (ρ₀ m) :=
    mem_ball_zero_iff.2 ((congrArg norm h₄).trans_lt ((hb _).trans_lt hr))
  obtain ⟨hA, hB⟩ := hstat m x hx c _ hball
  simp only [TR.jetExpr, hA, hB]

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {r G : ι → ι → Transfer d} {a : ι → TR.LeadCoeff d Q} {b : ι → TR.ZeroCoeff d Q}
  {U : Set Q} {ρ R : ι → ℝ} {S S' : GluingSystem ι d}

omit [Fintype γ] in
/-- Cut off at an end, the glued equation is that of the neck at the family read there. -/
theorem timeMul_gluedMap_end (hp2 : 2 < p) (hp : p ≠ ⊤) (hr : IsEndCharts r ch I)
    (hG : IsEndCharts G ch I)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m))
    (hend : ∀ m, ∀ x ∈ strip, x.2 ∈ I → ∀ q ∈ U, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ m),
      a (ch m) x (q, v) = a₀ m x (0, v) ∧ b (ch m) x (q, v) = b₀ m x (0, v))
    {f : slowFunctions} (hf : f ∈ supportedIn I) {z : Q × (ι → TR.StripSections d p)}
    (hx : z ∈ gluedDomain r U ρ) (hD : (fun m => z.2 (ch m)) ∈ neckDomain U₀ ρ₀) (m : γ) :
    timeMul (volume.restrict strip) p (Fin d → ℂ) f (Strips.gluedMap r G a b z (ch m)) =
      timeMul (volume.restrict strip) p (Fin d → ℂ) f
        (neckEquation a₀ b₀ (fun m => z.2 (ch m)) m) := by
  obtain ⟨-, r₀, hr₀, hb₀⟩ := hD m
  refine Lp.ext ?_
  filter_upwards [coeFn_timeMul f (Strips.gluedMap r G a b z (ch m)),
    coeFn_timeMul f (neckEquation a₀ b₀ (fun m => z.2 (ch m)) m),
    coeFn_combineValue hp G (fun j => TR.stripMap (a j) (b j) (readAt r j z)) (ch m),
    (h (ch m)).stripMap_ae hp2 hp (hx.2 (ch m)), neckEquation_ae hp2 hp h₀ hD m,
    ae_jet_combine_end hp hr z.2 m, CR.rep_ae_eq (z.2 (ch m)), CR.ae_mem_strip]
    with y e₁ e₂ e₃ e₄ e₅ e₆ e₇ hy
  rw [e₁, e₂]
  by_cases hf0 : (f : ℝ → ℝ) y.2 = 0
  · simp [hf0]
  have hyI : y.2 ∈ interior I := by
    refine interior_maximal (fun t ht => ?_)
      ((f.2.1.continuous).isOpen_preimage _ isOpen_ne) (mem_preimage.2 hf0)
    by_contra htI
    exact ht (hf t htI)
  obtain ⟨⟨k₁, k₂⟩, k₃⟩ := hG m y hy (interior_subset hyI)
  congr 1
  refine e₃.trans ?_
  rw [Finset.sum_eq_single (ch m) (fun i _ hi => by simp [k₃ i hi]) (by simp), k₁, k₂,
    ContinuousLinearMap.id_apply, e₄, e₅]
  simp only [readAt_apply, TR.jetExpr, e₆ hyI]
  obtain ⟨hA, hB⟩ := hend m y hy (interior_subset hyI) z.1 hx.1 (CR.jet (z.2 (ch m)) y).1
    (mem_ball_zero_iff.2 ((congrArg norm e₇).trans_lt ((hb₀ y).trans_lt hr₀)))
  rw [hA, hB]

/-- **The level at an end.**  Where the charts of the end read and glue by themselves and carry
the coefficients of the neck, the glued equation at the centre plus an increment is the equation
of the neck at the centre read there plus the increment read there. -/
theorem isLevelEquation_gluedMap (hp2 : 2 < p) (hp : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (hS : IsEndCharts S.glue ch I) (hS' : IsEndCharts S'.glue ch I) (hr : IsEndCharts r ch I)
    (hG : IsEndCharts G ch I)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m))
    (hend : ∀ m, ∀ x ∈ strip, x.2 ∈ I → ∀ q ∈ U, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ m),
      a (ch m) x (q, v) = a₀ m x (0, v) ∧ b (ch m) x (q, v) = b₀ m x (0, v))
    (z₀ : Q × (ι → TR.StripSections d p)) {N : Q × S.sections p → S'.values p}
    (hN : ∀ x, (N x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r G a b (z₀ + (x.1, (x.2 : ι → TR.StripSections d p)))) :
    IsLevelEquation (W := γ → TR.StripSections d p)
      (V := γ → Lp (Fin d → ℂ) p (volume.restrict strip))
      ((sectionEnd hp hp2 hW hS).withParam Q) (valueEnd hp hS') (neckEquation a₀ b₀)
      (neckDomain U₀ ρ₀)
      {x | z₀ + (x.1, (x.2 : ι → TR.StripSections d p)) ∈ gluedDomain r U ρ} N
      fun m => z₀.2 (ch m) := by
  intro f hf x hx hD
  funext m
  simp only [neckValueMul, piMul_apply]
  refine (congrArg (timeMul (volume.restrict strip) p (Fin d → ℂ) f) (congrFun (hN x) (ch m))).trans
    (timeMul_gluedMap_end hp2 hp hr hG h h₀ hend hf hx hD m)

end BorderedFloer.Strips.Gluing
