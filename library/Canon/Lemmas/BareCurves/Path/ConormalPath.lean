/-
The path from the Lagrangian of a knot to the shifted conormal.
-/
import Canon.Lemmas.BareCurves.Path.ConormalForms
import Canon.Lemmas.BareCurves.Path.Embeddings
import Canon.Lemmas.BareCurves.Path.MovingForms
import Canon.Lemmas.BareCurves.Path.NearConormal
import Canon.Lemmas.BareCurves.Path.Restriction
import Canon.Lemmas.BareCurves.Path.StandardStructure
import Canon.Lemmas.BareCurves.Path.TorusLagrangian

/-!
# The path to the shifted conormal

The Lagrangian of a knot in the resolved conifold deforms to the shifted conormal, with the Kähler
form.  We read this as a path of embeddings, forms and complex structures on a fixed manifold in
which one threefold stays Lagrangian.

## Main result

* `BareCurves.exists_isLagrangianPath_conormal`
-/

open ConifoldTransition Function Manifold Set SkeinCount Topology
open ConifoldTransition.ResolvedConifoldTest (coneForm twoForm_ext)
open Supplements (IsTorusDeformation)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The times at which the multiple of the area form is switched on. -/
private theorem exists_cutoff {r : ℝ} (hr : 0 < r) : ∃ χ : ℝ → ℝ, Continuous χ ∧
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧ χ 0 = 0 ∧ χ 1 = 1 ∧
      (∀ t, χ t ≠ 0 → 1 - Real.smoothTransition t ≤ r) ∧
        ∃ κ > 0, ∀ t, κ ≤ 1 - Real.smoothTransition t + min (Real.smoothTransition t) (χ t) := by
  have hl : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  have hl1 : ∀ t ≥ 1, Real.smoothTransition t = 1 := fun t => Real.smoothTransition.one_of_one_le
  obtain ⟨t₀, h0, h1, ht₀⟩ : ∃ t₀, 0 ≤ t₀ ∧ t₀ < 1 ∧ ∀ t > t₀, 1 - Real.smoothTransition t ≤ r := by
    have h1 : ∀ᶠ t in 𝓝 (1 : ℝ), 1 - Real.smoothTransition t < r :=
      (continuous_const.sub hl).continuousAt.eventually_lt_const (by simpa using hr)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨max 0 (1 - ε), le_max_left _ _, max_lt one_pos (by linarith), fun t ht => ?_⟩
    rcases le_total 1 t with h3 | h3
    · rw [hl1 t h3, sub_self]
      exact hr.le
    · refine (h2 ?_).le
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [(le_max_right 0 (1 - ε)).trans_lt ht]
  have h2 : 0 < 1 - t₀ := sub_pos.2 h1
  let χ (t : ℝ) := Real.smoothTransition ((t - t₀) / (1 - t₀))
  have hχ : Continuous χ := hl.comp (by fun_prop)
  have hχ1 : ∀ t ≥ 1, χ t = 1 := fun t ht => hl1 _ (by
    rw [ge_iff_le, le_div_iff₀ h2]
    linarith)
  refine ⟨χ, hχ, fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le),
    hχ1 1 le_rfl, fun t ht => ht₀ t ?_, ?_⟩
  · by_contra! h3
    exact ht (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le))
  · have hχ0 : ∀ t, 0 ≤ χ t := fun t => Real.smoothTransition.nonneg _
    let k (t : ℝ) := 1 - Real.smoothTransition t + min (Real.smoothTransition t) (χ t)
    have hk : Continuous k := (continuous_const.sub hl).add (hl.min hχ)
    have hk1 : ∀ t ≥ 1, k t = 1 := fun t ht => by simp [k, hl1 t ht, hχ1 t ht]
    have hk0 : ∀ t ≤ 0, k t = 1 := fun t ht => by
      simp [k, Real.smoothTransition.zero_of_nonpos ht, hχ0 t]
    obtain ⟨t₁, ht₁, h3⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
      hk.continuousOn
    refine ⟨k t₁, ?_, fun t => ?_⟩
    · rcases eq_or_lt_of_le ht₁.2 with rfl | h4
      · simp [hk1 1 le_rfl]
      · have h5 := Real.smoothTransition.lt_one_of_lt_one h4
        have h6 : 0 ≤ min (Real.smoothTransition t₁) (χ t₁) :=
          le_min (Real.smoothTransition.nonneg _) (hχ0 _)
        change 0 < 1 - Real.smoothTransition t₁ + min (Real.smoothTransition t₁) (χ t₁)
        linarith
    · rcases le_total t 0 with h4 | h4
      · exact (h3 (left_mem_Icc.2 zero_le_one)).trans_eq ((hk0 0 le_rfl).trans (hk0 t h4).symm)
      · rcases le_total t 1 with h5 | h5
        · exact h3 ⟨h4, h5⟩
        · exact (h3 (right_mem_Icc.2 zero_le_one)).trans_eq ((hk1 1 le_rfl).trans (hk1 t h5).symm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {i : thickening Homfly.Annulus.region → X} {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
  {β : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {e : X → Coord} {σ : SymplecticForm 𝓘(ℝ, E) X}

omit [FiniteDimensional ℝ E] in
/-- Symplectic forms with the same values are equal. -/
theorem symplecticForm_ext {σ σ' : SymplecticForm 𝓘(ℝ, E) X}
    (h : ∀ x v w, σ.toFun x ![v, w] = σ'.toFun x ![v, w]) : σ = σ' := by
  have h1 : σ.toFun = σ'.toFun := funext fun x => twoForm_ext (V := E) (h x)
  cases σ
  cases σ'
  congr

/-- A Kähler form that is asymptotic to the form of the cone bounds the energy of complex curves. -/
theorem exists_forall_sq_norm_le (he : IsResolvedConifold β e σ) (hβ : IsAsymptoticToConeForm β) :
    ∃ m > 0, ∀ x ∈ resolvedConifold, ∀ u ∈ resolvedConifoldTangent x,
      ‖u‖ ^ 2 ≤ m * β x ![u, complexStructure x u] := by
  have hs := he.isSmoothEmbedding
  obtain ⟨A, hA, hAt, hAσ, hAe⟩ := exists_complexStructure hs he.range_eq he.isKahlerForm
    he.form_apply
  have hA' : IsConifoldStructure e σ A := ⟨hA, ⟨β, he⟩, hAt, hAσ, exists_isCompact_of hs
    he.range_eq (A := complexLinear) isCompact_empty (fun x _ => hAe x) (r := 0)
    fun y _ _ s _ v => complexLinear_flow s y v⟩
  obtain ⟨b, hb, h⟩ := StatementNotions.exists_uniform_tame hβ he hA'
  refine ⟨8 / b, by positivity, fun y hy u hu => ?_⟩
  obtain ⟨x, rfl⟩ := he.range_eq.ge hy
  obtain ⟨v, rfl⟩ := (range_mfderiv_eq hs he.range_eq x).ge hu
  have hAA (v : TangentSpace 𝓘(ℝ, E) x) : A x (A x v) = -v := congrArg (· v) (hA.comp_self x)
  let D : E →L[ℝ] Coord := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x
  have h1 : ‖D v‖ ^ 2 ≤ 8 / b * σ.toFun x ![v, A x v] :=
    sq_norm_le_of_mul_norm_le (E := E) (D := D) hb hAA (h x) v
  rw [he.form_apply, hAe] at h1
  exact h1

/-- **The path from the Lagrangian of a knot to the shifted conormal.** -/
theorem exists_isLagrangianPath_conormal (he : IsResolvedConifold β e σ)
    (hβ : IsAsymptoticToConeForm β) {δ : ℝ} {C : ℕ → ℝ}
    {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (h : IsTorusDeformation β γ δ C F)
    (hi : ∀ x, conifoldMap (F 1 x) = e (i (torusPoint x)))
    {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} (hτ : IsCutArea τ (F 0)) :
    ∃ (e' : ℝ → X → Coord) (J' : ℝ → EndoField E X), e' 0 = e ∧
      (∀ t, IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ (e' t) ∧ range (e' t) = resolvedConifold ∧
        IsStandard (e' t) (J' t)) ∧
      (∀ t x, e' t (i (torusPoint x)) = conifoldMap (F (1 - Real.smoothTransition t) x)) ∧
      ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∃ σ' : ℝ → SymplecticForm 𝓘(ℝ, E) X, σ' 0 = σ ∧
        IsRestriction (e' 1) (σ' 1) (fun x => coneForm + a • τ x) ∧
          IsLagrangianPath i e' σ' J' := by
  obtain ⟨e', he', hp', he0, hee⟩ := exists_embeddings h he.isSmoothEmbedding he.range_eq hi
  obtain ⟨J', hJ', hJe⟩ := exists_isSmoothFamily he' fun t => ⟨(hee t).1, (hee t).2.1⟩
  obtain ⟨m, hm, hβm⟩ := exists_forall_sq_norm_le he hβ
  obtain ⟨a₀, ha₀, H⟩ := exists_forall_energy (E := E) he.isKahlerForm hm hβm hτ
  obtain ⟨ε, hε, hτ0⟩ := hτ.eq_zero
  obtain ⟨r, hr, hF⟩ := exists_pos_forall_norm_sub_lt h hε
  obtain ⟨χ, hχ, hχ1, hχ0, hχ1', hχr, κ, hκ, hχκ⟩ := exists_cutoff hr
  refine ⟨e', J', he0 0 le_rfl, fun t => ⟨(hee t).1, (hee t).2.1, hJe t⟩, fun t => (hee t).2.2, a₀,
    ha₀, fun a ha => ?_⟩
  obtain ⟨M, hM, HM⟩ := H a ha κ hκ
  let l := Real.smoothTransition
  have hl : ∀ t, l t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hes := fun t => (hee t).1
  have her := fun t => (hee t).2.1
  have hm' : ∀ t x, e' t x ∈ resolvedConifold := fun t x => her t ▸ mem_range_self x
  let η (t : ℝ) : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ := blendedForm β τ (l t) (a * χ t)
  -- the forms bound the energy
  let D (t : ℝ) (x : X) : E →L[ℝ] Coord := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) (e' t) x
  have hJA : ∀ t, IsAlmostComplexStructure (J' t) := fun t => by
    obtain ⟨O, hO, h, -⟩ := hJ' t
    exact h t (mem_of_mem_nhds hO)
  have hE : ∀ t x, (∀ v w, |η t (e' t x) ![D t x v, D t x w]| ≤
      M * √(η t (e' t x) ![D t x v, D t x (J' t x v)]) *
        √(η t (e' t x) ![D t x w, D t x (J' t x w)])) ∧
          ∀ v, ‖D t x v‖ ^ 2 ≤ M * η t (e' t x) ![D t x v, D t x (J' t x v)] := fun t x =>
    HM (l t) (hl t) (χ t) (hχ1 t) (hχκ t) (e' t x) (hm' t x) (D t x) (J' t x)
      (fun v => congrArg (· v) ((hJA t).comp_self x))
      (fun v => (range_mfderiv_eq (hes t) (her t) x).le (mem_range_self v)) fun v => hJe t x v
  have hη : ∀ t x, x ∈ resolvedConifold → _ := fun t x hx =>
    contDiffAt_blendedForm he.isKahlerForm hτ (l t) (a * χ t) hx
  have hσ : ∀ t, ∃ σ' : SymplecticForm 𝓘(ℝ, E) X, IsRestriction (e' t) σ' (η t) := fun t => by
    refine exists_isRestriction (hη t) (fun x hx v hv h0 => ?_) (hes t) (her t)
    obtain ⟨y, rfl⟩ := (her t).ge hx
    obtain ⟨v, rfl⟩ := (range_mfderiv_eq (hes t) (her t) y).ge hv
    have h1 := (hE t y).2 v
    have h2 : η t (e' t y) ![D t y v, D t y (J' t y v)] = 0 :=
      h0 _ ((range_mfderiv_eq (hes t) (her t) y).le (mem_range_self _))
    rw [h2, mul_zero] at h1
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
  choose σ' hσ' using hσ
  have hEσ : ∀ t, ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
      ‖D t x v‖ ^ 2 ≤ M * (σ' t).toFun x ![v, J' t x v] := fun t x v =>
    ((hE t x).2 v).trans_eq (congrArg (M * ·) (hσ' t x v (J' t x v)).symm)
  have hdef : ∀ t, IsTorusDeformation (η t) γ δ C fun u => F (u * (1 - l t)) := fun t =>
    h.blendedForm (hl t) fun hc u hu hut x => hτ0 x _
      (conifoldMap_mem (h.mem_cotangentSphere u hu x).1 (h.mem_cotangentSphere u hu x).2).1
        (hF u hu (hut.trans (hχr t (right_ne_zero_of_mul hc))) x)
  refine ⟨σ', ?_, fun x v w => (hσ' 1 x v w).trans ?_, ⟨⟨he',
    fun t => (hes t).isEmbedding.injective, hp', hJA, fun t => ⟨hJA t, fun x v hv => ?_⟩,
      ⟨M, fun t _ x => ⟨fun v w => ?_, hEσ t x⟩⟩, ?_⟩, hJ', ?_, fun t => ?_⟩⟩
  · refine symplecticForm_ext fun x v w => ?_
    have h1 : η 0 = β := funext fun x => by simp [η, l, hχ0, blendedForm]
    rw [hσ' 0 x v w, he.form_apply, he0 0 le_rfl, h1]
  · simp [η, l, hχ1', blendedForm]
  · have h1 : 0 < ‖D t x v‖ := norm_pos_iff.2 fun h1 =>
      hv ((hes t).isImmersion.injective_mfderiv (by simp) x (h1.trans (map_zero _).symm))
    exact pos_of_mul_pos_right ((pow_pos h1 2).trans_le (hEσ t x v)) hM.le
  · rw [hσ' t x v w, hσ' t x v, hσ' t x w]
    exact (hE t x).1 v w
  · have h1 : IsConicalOn η (Icc 0 1) := by
      have h2 : ∀ s ∈ Icc (0 : ℝ) 1, |a * χ s| ≤ |a| := fun s _ => by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg a) (abs_le.2 ⟨by linarith [(hχ1 s).1], (hχ1 s).2⟩)
      exact (((isConicalOn_const he.isKahlerForm hβ _).smul (c := fun s => 1 - l s) (M := 1)
        fun s _ => abs_le.2 ⟨by linarith [(hl s).2], by linarith [(hl s).1]⟩).add
          ((isConicalOn_coneForm _).smul (c := l) (M := 1)
            fun s _ => abs_le.2 ⟨by linarith [(hl s).1], (hl s).2⟩)).add
              (IsConicalOn.smul (η := fun _ => τ) (c := fun s => a * χ s) (M := |a|) (by
                obtain ⟨r, hr, B, R, hR, h3⟩ := hτ.isConicalOn
                exact ⟨r, hr, B, R, hR, fun s _ => h3 s trivial⟩) h2)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => F (q.2.1 * (1 - l q.1)) q.2.2 :=
      h.contDiff.comp ((contDiff_snd.fst.mul (contDiff_const.sub
        (Real.smoothTransition.contDiff.comp contDiff_fst))).prodMk contDiff_snd.snd)
    obtain ⟨c, hc, C', R, -, h3⟩ := exists_forall_hasPrimitiveNear_end
      (F := fun s u => F (u * (1 - l s))) (γ := fun _ => γ) h2 hdef
        (fun t => ⟨hes t, her t⟩) hσ' (j := i) (fun t x => by
          rw [one_mul]
          exact ((hee t).2.2 x).symm) h1
    exact ⟨c, hc, C', R, h3⟩
  · refine isContinuousFamily_of_restriction he'
      (fun t x => (hes t).isImmersion.injective_mfderiv (by simp) x) (fun t x => ?_) hσ' hM hEσ
    have h1 : ContinuousAt (fun q : ℝ × Coord => β q.2) (t, e' t x) :=
      (he.isKahlerForm.1.continuous.comp continuous_snd).continuousAt
    have h2 : ContinuousAt (fun q : ℝ × Coord => τ q.2) (t, e' t x) :=
      ContinuousAt.comp (g := τ) (x := (t, e' t x)) (hτ.contDiffAt _ (hm' t x)).continuousAt
        continuousAt_snd
    have h3 : Continuous fun q : ℝ × Coord => l q.1 :=
      Real.smoothTransition.continuous.comp continuous_fst
    exact (((continuousAt_const.sub h3.continuousAt).smul h1).add
      (h3.continuousAt.smul continuousAt_const)).add
        ((continuous_const.mul (hχ.comp continuous_fst)).continuousAt.smul h2)
  · have h1 := (hdef t).isLagrangianImmersion 1 (by simp)
    have h2 := (hdef t).mem_cotangentSphere 1 (by simp)
    have h3 := (hdef t).isProperSolidTorus 1 (by simp)
    simp only [one_mul, one_smul] at h1 h2 h3
    refine isLagrangianEmbedding_of_torusPoint (hes t) (isProperSolidTorus_conifoldMap h3 h2)
      (hee t).2.2 (her t) (hσ' t) fun x u v => ?_
    have h4 := h1.isotropic x u v
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, conifoldDiscrepancy_tangent _ (h2 x).1
      (h2 x).2 (h1.fderiv_mem x u) (h1.fderiv_mem x v), add_sub_cancel] at h4
    rw [fderiv_conifoldMap_comp h1.1 h2]
    exact h4

end BareCurves

end
