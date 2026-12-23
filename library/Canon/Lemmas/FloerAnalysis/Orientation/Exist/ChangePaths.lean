/-
Paths of changes of frame that move the places near an edge towards it.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeHomotopy

/-!
# Paths of changes of frame

A field of invertible complex linear maps on the strip that is real on an edge, and is joined there
to one by real maps, is joined to a field that is one near the edge: the places near the edge are
moved towards it.  The path is continuous with its first derivatives, uniformly on the strip, and
its limits at the ends are given by those of the field.

## Main definitions

* `FloerAnalysis.Orientation.IsFramePath`: the paths.

## Main results

* `FloerAnalysis.Orientation.EndLimit.comp_fst`: changes of the first coordinate.
* `FloerAnalysis.Orientation.exists_edgePath`: **the path at one edge**.
-/

open Set Filter HeegaardFloer FloerAnalysis.Transverse
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- The derivatives of a change of the first coordinate are bounded. -/
theorem exists_norm_iteratedFDerivWithin_le {χ : ℝ → ℝ} (hχ : ContDiffOn ℝ ∞ χ (Icc 0 1)) (T : ℝ)
    (n : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ p ∈ halfStrip T, ∀ j, 1 ≤ j → j ≤ n →
      ‖iteratedFDerivWithin ℝ j (fun p : ℝ × ℝ => (χ p.1, p.2)) (halfStrip T) p‖ ≤ D ^ j := by
  have hU := uniqueDiffOn_halfStrip T
  have h₁ := (((hasUniformDerivBounds_comp_fst hχ).clm_comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
    TR.uniqueDiffOn_strip).mono (halfStrip_subset_strip T) hU TR.uniqueDiffOn_strip)
  obtain ⟨C, hC, h⟩ := h₁.exists_forall_le n le_top
  have hL : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ((0 : ℝ), p.2)) (halfStrip T) :=
    (contDiff_const.prodMk contDiff_snd).contDiffOn
  have hA : ∀ q ∈ halfStrip T, HasFDerivWithinAt (fun p : ℝ × ℝ => ((0 : ℝ), p.2))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (halfStrip T) q := fun q _ =>
    (hasFDerivWithinAt_const 0 q _).prodMk hasFDerivWithinAt_snd
  refine ⟨C + 1, by linarith, fun p hp j hj hjn => ?_⟩
  have hs : (fun p : ℝ × ℝ => (χ p.1, p.2)) =
      (fun p => ContinuousLinearMap.inl ℝ ℝ ℝ (χ p.1)) + fun p : ℝ × ℝ => ((0 : ℝ), p.2) := by
    funext p; simp
  refine le_trans ?_ (le_self_pow₀ (by linarith : (1 : ℝ) ≤ C + 1) (by omega : j ≠ 0))
  rw [hs, iteratedFDerivWithin_add_apply (((h₁.1 ()).of_le (by exact_mod_cast le_top)) p hp)
    ((hL.of_le (by exact_mod_cast le_top)) p hp) hU hp]
  refine (norm_add_le _ _).trans (add_le_add (h j hjn () p hp) ?_)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [← norm_iteratedFDerivWithin_fderivWithin hU hp,
    iteratedFDerivWithin_congr (fun q hq => (hA q hq).fderivWithin (hU q hq)) hp]
  rcases eq_or_ne i 0 with rfl | hi
  · rw [norm_iteratedFDerivWithin_zero]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp [Prod.norm_def]
  · simp [iteratedFDerivWithin_const_of_ne hi]

/-- **Change of the first coordinate.** -/
theorem EndLimit.comp_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
    {l : ℝ → F} {σ : ℤˣ} (h : EndLimit f l σ) {χ : ℝ → ℝ} (hχ : ContDiffOn ℝ ∞ χ (Icc 0 1))
    (hm : MapsTo χ (Icc 0 1) (Icc 0 1)) :
    EndLimit (fun p => f (χ p.1, p.2)) (fun s => l (χ s)) σ := by
  obtain ⟨T, δ, C, hδ, hb, hd⟩ := h.exists_bounds
  have hU := uniqueDiffOn_halfStrip T
  have hmaps : MapsTo (fun p : ℝ × ℝ => (χ p.1, p.2)) (halfStrip T) (halfStrip T) := fun p hp =>
    ⟨hm hp.1, hp.2⟩
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (χ p.1, p.2)) (halfStrip T) :=
    (hχ.comp contDiff_fst.contDiffOn fun p hp => hp.1).prodMk contDiff_snd.contDiffOn
  refine ⟨h.contDiffOn_limit.comp hχ hm, T, δ, C, hδ, ⟨(hb.1.comp hs
    hmaps).congr fun p _ => ?_, fun n => ?_⟩, fun p hp => ?_⟩
  · simp [endMap_apply]
  · obtain ⟨D, -, hD⟩ := (uniformBounds_of_hasBoundedDerivs hb).exists_forall_le n le_top
    obtain ⟨E, -, hE⟩ := exists_norm_iteratedFDerivWithin_le hχ T n
    refine ⟨n.factorial * D * E ^ n, fun p hp => ?_⟩
    rw [iteratedFDerivWithin_congr (f := (f ∘ endMap σ) ∘ fun p : ℝ × ℝ => (χ p.1, p.2))
      (f₁ := (fun p => f (χ p.1, p.2)) ∘ endMap σ) (fun p _ => by simp [endMap_apply]) hp]
    exact norm_iteratedFDerivWithin_comp_le hb.1 hs (by exact_mod_cast le_top) hU hU hmaps hp
      (fun j hj => hD j hj () _ (hmaps hp)) fun j => hE p hp j
  · have := hd (χ p.1, p.2) ⟨hm hp.1, hp.2⟩
    simpa [endMap_apply] using this

/-- The limit at an end is unique. -/
theorem EndLimit.unique {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
    {l m : ℝ → F} {σ : ℤˣ} (h : EndLimit f l σ) (h' : EndLimit f m σ) : EqOn l m (Icc 0 1) := by
  intro s hs
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨T, hT⟩ := h.exists_norm_sub_le (half_pos hε)
  obtain ⟨T', hT'⟩ := h'.exists_norm_sub_le (half_pos hε)
  have e : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * max T T') = max T T' := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hp : (s, ((σ : ℤ) : ℝ) * max T T') ∈ strip := ⟨hs, mem_univ _⟩
  have h1 := hT _ hp ((le_max_left _ _).trans_eq e.symm)
  have h2 := hT' _ hp ((le_max_right _ _).trans_eq e.symm)
  rw [dist_eq_norm]
  calc ‖l s - m s‖ = ‖(f (s, ((σ : ℤ) : ℝ) * max T T') - m s) -
        (f (s, ((σ : ℤ) : ℝ) * max T T') - l s)‖ := by congr 1; abel
    _ ≤ ε / 2 + ε / 2 := (norm_sub_le _ _).trans (add_le_add h2 h1)
    _ = ε := add_halves ε

section Families

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- A continuous function of the parameter and of `s`. -/
theorem isSupContinuous_fst {h : ℝ × ℝ → F} (hh : Continuous h) :
    IsSupContinuous (fun σ p => h (σ, p.1)) (Icc (0 : ℝ) 1) := by
  intro σ₀ hσ₀ ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc.prod
    isCompact_Icc).uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      hh.continuousOn) ε hε
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds σ₀ hδ)]
    with σ hσ hσδ p hp
  rw [← dist_eq_norm]
  exact (hu (σ, p.1) ⟨hσ, hp.1⟩ (σ₀, p.1) ⟨hσ₀, hp.1⟩ (by
    rw [Prod.dist_eq, dist_self, max_lt_iff]; exact ⟨hσδ, hδ⟩)).le

/-- A function of the time and of a place that moves with the parameter. -/
theorem isSupContinuous_moved {f : ℝ × ℝ → F} {l m : ℝ → F} (hf : ContDiffOn ℝ ∞ f strip)
    (hl : EndLimit f l 1) (hm : EndLimit f m (-1)) {h : ℝ × ℝ → ℝ} (hh : Continuous h)
    (hI : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, h (σ, s) ∈ Icc (0 : ℝ) 1) :
    IsSupContinuous (fun σ p => f (h (σ, p.1), p.2)) (Icc 0 1) := by
  obtain ⟨C, hC⟩ := (hasBoundedDeriv_of_endLimits hf hl hm).2 1
  have hlip : ∀ p ∈ strip, ∀ q ∈ strip, ‖f q - f p‖ ≤ C * ‖q - p‖ := fun p hp q hq => by
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := fderivWithin ℝ f strip)
      (fun x hx => ((hf x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt) (fun x hx => ?_)
      ((convex_Icc 0 1).prod convex_univ) hp hq
    rw [← norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip x hx)]
    exact hC x hx
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩)
  intro σ₀ hσ₀ ε hε
  filter_upwards [self_mem_nhdsWithin, isSupContinuous_fst hh σ₀ hσ₀ (ε / (C + 1)) (by positivity)]
    with σ hσ h1 p hp
  refine (hlip _ ⟨hI σ₀ hσ₀ _ hp.1, mem_univ _⟩ _ ⟨hI σ hσ _ hp.1, mem_univ _⟩).trans ?_
  have h2 : ‖((h (σ, p.1), p.2) : ℝ × ℝ) - (h (σ₀, p.1), p.2)‖ ≤ ε / (C + 1) := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact h1 p hp
  calc C * _ ≤ C * (ε / (C + 1)) := by gcongr
    _ ≤ (C + 1) * (ε / (C + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- Multiples of uniformly continuous families. -/
theorem IsSupContinuous.smul {P : Type*} [TopologicalSpace P] {K : Set P} {c : P → ℝ × ℝ → ℝ}
    {S : P → ℝ × ℝ → F} (hc : IsSupContinuous c K) (hS : IsSupContinuous S K)
    (hb : ∀ τ ∈ K, ∃ C, ∀ p ∈ strip, ‖c τ p‖ ≤ C) (hb' : ∀ τ ∈ K, ∃ C, ∀ p ∈ strip, ‖S τ p‖ ≤ C) :
    IsSupContinuous (fun τ p => c τ p • S τ p) K := by
  intro τ₀ hτ₀ ε hε
  obtain ⟨C, hC⟩ := hb τ₀ hτ₀
  obtain ⟨C', hC'⟩ := hb' τ₀ hτ₀
  set k := |C| + |C'| + 1
  have hk : 0 < k := by positivity
  set η := min 1 (ε / k)
  have hη : 0 < η := lt_min one_pos (by positivity)
  filter_upwards [hc τ₀ hτ₀ η hη, hS τ₀ hτ₀ η hη] with τ h h' p hp
  have e : c τ p • S τ p - c τ₀ p • S τ₀ p = (c τ p - c τ₀ p) • (S τ p - S τ₀ p) +
      (c τ p - c τ₀ p) • S τ₀ p + c τ₀ p • (S τ p - S τ₀ p) := by module
  rw [e]
  refine norm_add₃_le.trans ?_
  rw [norm_smul, norm_smul, norm_smul]
  calc ‖c τ p - c τ₀ p‖ * ‖S τ p - S τ₀ p‖ + ‖c τ p - c τ₀ p‖ * ‖S τ₀ p‖ +
        ‖c τ₀ p‖ * ‖S τ p - S τ₀ p‖
      ≤ η * 1 + η * |C'| + |C| * η := by
        gcongr
        · exact h p hp
        · exact (h' p hp).trans (min_le_left _ _)
        · exact h p hp
        · exact (hC' p hp).trans (le_abs_self _)
        · exact (hC p hp).trans (le_abs_self _)
        · exact h' p hp
    _ = η * k := by ring
    _ ≤ ε / k * k := by gcongr; exact min_le_right _ _
    _ = ε := by field_simp

/-- A function of the time and of a place that moves with the parameter, with its derivatives. -/
theorem isSupContinuousC1_moved {f : ℝ × ℝ → F} {l m : ℝ → F} (hf : ContDiffOn ℝ ∞ f strip)
    (hl : EndLimit f l 1) (hm : EndLimit f m (-1)) {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hI : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, h (σ, s) ∈ Icc (0 : ℝ) 1) :
    IsSupContinuousC1 (fun σ p => f (h (σ, p.1), p.2)) (Icc 0 1) := by
  refine ⟨isSupContinuous_moved hf hl hm hh.continuous hI, fun v => ?_⟩
  have hf' : ∀ w : ℝ × ℝ, ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ f strip p w) strip := fun w =>
    (hf.fderivWithin uniqueDiffOn_strip (m := ∞) le_rfl).clm_apply contDiffOn_const
  have hb : ∀ w : ℝ × ℝ, ∃ C, ∀ p ∈ strip, ‖fderivWithin ℝ f strip p w‖ ≤ C := fun w => by
    obtain ⟨C, hC⟩ := (hasBoundedDeriv_of_endLimits (hf' w) (hl.fderivWithin_apply w)
      (hm.fderivWithin_apply w)).2 0
    exact ⟨C, fun p hp => by simpa using hC p hp⟩
  have hc : Continuous fun q : ℝ × ℝ => fderiv ℝ h q (0, v.1) :=
    (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have hq : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, (h (σ, p.1), p.2) ∈ strip := fun σ hσ p hp =>
    ⟨hI σ hσ _ hp.1, mem_univ _⟩
  refine (((isSupContinuous_fst hc).smul (isSupContinuous_moved (hf' (1, 0))
    (hl.fderivWithin_apply _) (hm.fderivWithin_apply _) hh.continuous hI) (fun σ hσ => ?_)
    fun σ hσ => ?_).add (isSupContinuous_moved (hf' (0, v.2)) (hl.fderivWithin_apply _)
      (hm.fderivWithin_apply _) hh.continuous hI)).congr fun σ hσ p hp => ?_
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      (hc.comp (continuous_const.prodMk continuous_id)).continuousOn (f := fun s =>
        fderiv ℝ h (σ, s) (0, v.1))
    exact ⟨C, fun p hp => hC p.1 hp.1⟩
  · obtain ⟨C, hC⟩ := hb (1, 0)
    exact ⟨C, fun p hp => hC _ (hq σ hσ p hp)⟩
  · have h1 : HasFDerivWithinAt (fun q : ℝ × ℝ => (h (σ, q.1), q.2))
        (((fderiv ℝ h (σ, p.1)).comp ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (.fst ℝ ℝ ℝ))).prod (.snd ℝ ℝ ℝ))
        strip p :=
      ((hh.differentiable (by simp) (σ, p.1)).hasFDerivAt.comp_hasFDerivWithinAt p
        ((hasFDerivWithinAt_const σ p _).prodMk hasFDerivWithinAt_fst)).prodMk
        hasFDerivWithinAt_snd
    have h2 := (((hf _ (hq σ hσ p hp)).differentiableWithinAt
      (by simp)).hasFDerivWithinAt).comp p h1 fun q hq' => hq σ hσ q hq'
    beta_reduce
    rw [show (fun q : ℝ × ℝ => f (h (σ, q.1), q.2)) = f ∘ fun q : ℝ × ℝ => (h (σ, q.1), q.2) from
      rfl, h2.fderivWithin (uniqueDiffOn_strip p hp)]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [← map_smul, ← map_add]
    congr 1
    simp

/-- Products of families in the algebra of linear maps. -/
theorem IsSupContinuousC1.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S S' : ℝ → ℝ × ℝ → E →L[ℝ] E} {K : Set ℝ} (hS : IsSupContinuousC1 S K)
    (hS' : IsSupContinuousC1 S' K) (hb : ∀ σ ∈ K, HasBoundedDeriv (S σ) strip)
    (hb' : ∀ σ ∈ K, HasBoundedDeriv (S' σ) strip) :
    IsSupContinuousC1 (fun σ p => S σ p * S' σ p) K := by
  have hn : ∀ {S : ℝ → ℝ × ℝ → E →L[ℝ] E}, (∀ σ ∈ K, HasBoundedDeriv (S σ) strip) →
      ∀ σ ∈ K, ∃ C, ∀ p ∈ strip, ‖S σ p‖ ≤ C := fun h σ hσ => by
    obtain ⟨C, hC⟩ := (h σ hσ).2 0
    exact ⟨C, fun p hp => by simpa using hC p hp⟩
  have hd : ∀ {S : ℝ → ℝ × ℝ → E →L[ℝ] E} (v : ℝ × ℝ), (∀ σ ∈ K, HasBoundedDeriv (S σ) strip) →
      ∀ σ ∈ K, ∃ C, ∀ p ∈ strip, ‖fderivWithin ℝ (S σ) strip p v‖ ≤ C := fun {S} v h σ hσ => by
    obtain ⟨C, hC⟩ := (h σ hσ).2 1
    refine ⟨C * ‖v‖, fun p hp => ((fderivWithin ℝ (S σ) strip p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))⟩
    rw [← norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip p hp)]
    exact hC p hp
  refine ⟨hS.1.mul hS'.1 (hn hb) (hn hb'), fun v => (((hS.2 v).mul hS'.1 (hd v hb) (hn hb')).add
    (hS.1.mul (hS'.2 v) (hn hb) (hd v hb'))).congr fun σ hσ p hp => ?_⟩
  have h1 := (((hb σ hσ).1 p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h2 := (((hb' σ hσ).1 p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  show fderivWithin ℝ (S σ * S' σ) strip p v = _
  rw [(h1.mul' h2).fderivWithin (uniqueDiffOn_strip p hp)]
  simp [add_comm]

end Families

/-! ### Paths of changes -/

/-- A path of changes of frame, uniformly continuous with its first derivatives: fields of
invertible complex linear maps, real on the edges, with invertible limits at the ends. -/
structure IsFramePath (W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (l m : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  isSupContinuousC1 : IsSupContinuousC1 W (Icc 0 1)
  contDiffOn : ∀ σ ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (W σ) strip
  isUnit : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, IsUnit (W σ p)
  commute : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, Commute (W σ p) (Gauge.mulI d)
  mem_realVectors : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ realVectors d,
    W σ p v ∈ realVectors d ∧ Ring.inverse (W σ p) v ∈ realVectors d
  left : ∀ σ ∈ Icc (0 : ℝ) 1, EndLimit (W σ) (l σ) (-1)
  right : ∀ σ ∈ Icc (0 : ℝ) 1, EndLimit (W σ) (m σ) 1
  isUnit_end : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l σ s) ∧ IsUnit (m σ s)

namespace IsFramePath

variable {W W' : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {l l' m m' : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The derivatives of the changes are bounded. -/
theorem hasBoundedDeriv (h : IsFramePath W l m) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    HasBoundedDeriv (W σ) strip :=
  hasBoundedDeriv_of_endLimits (h.contDiffOn σ hσ) (h.right σ hσ) (h.left σ hσ)

/-- Products of paths. -/
theorem mul (h : IsFramePath W l m) (h' : IsFramePath W' l' m') :
    IsFramePath (fun σ p => W σ p * W' σ p) (fun σ s => l σ s * l' σ s)
      fun σ s => m σ s * m' σ s where
  isSupContinuousC1 := h.isSupContinuousC1.mul h'.isSupContinuousC1
    (fun _ hσ => h.hasBoundedDeriv hσ) fun _ hσ => h'.hasBoundedDeriv hσ
  contDiffOn σ hσ := (h.contDiffOn σ hσ).mul (h'.contDiffOn σ hσ)
  isUnit σ hσ p hp := (h.isUnit σ hσ p hp).mul (h'.isUnit σ hσ p hp)
  commute σ hσ p hp := (h.commute σ hσ p hp).mul_left (h'.commute σ hσ p hp)
  mem_realVectors σ hσ p hp he v hv := by
    refine ⟨(h.mem_realVectors σ hσ p hp he _ (h'.mem_realVectors σ hσ p hp he v hv).1).1, ?_⟩
    have e : Ring.inverse (W σ p * W' σ p) = Ring.inverse (W' σ p) * Ring.inverse (W σ p) := by
      refine ((h.isUnit σ hσ p hp).mul (h'.isUnit σ hσ p hp)).mul_right_inj.1 ?_
      rw [Ring.mul_inverse_cancel _ ((h.isUnit σ hσ p hp).mul (h'.isUnit σ hσ p hp)), mul_assoc,
        ← mul_assoc (W' σ p), Ring.mul_inverse_cancel _ (h'.isUnit σ hσ p hp), one_mul,
        Ring.mul_inverse_cancel _ (h.isUnit σ hσ p hp)]
    rw [e]
    exact (h'.mem_realVectors σ hσ p hp he _ (h.mem_realVectors σ hσ p hp he v hv).2).2
  left σ hσ := (h.left σ hσ).mul (h'.left σ hσ)
  right σ hσ := (h.right σ hσ).mul (h'.right σ hσ)
  isUnit_end σ hσ s hs := ⟨(h.isUnit_end σ hσ s hs).1.mul (h'.isUnit_end σ hσ s hs).1,
    (h.isUnit_end σ hσ s hs).2.mul (h'.isUnit_end σ hσ s hs).2⟩

end IsFramePath

/-- A family that does not depend on the parameter. -/
theorem isSupContinuousC1_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set ℝ}
    (S : ℝ × ℝ → F) : IsSupContinuousC1 (fun _ : ℝ => S) K :=
  ⟨isSupContinuous_const S, fun v => isSupContinuous_const fun p => fderivWithin ℝ S strip p v⟩

/-- **Moving the place.** Fields `U` and `V` at places that move with the parameter give a path of
changes, if it is real on the edges. -/
theorem isFramePath_moved {U V : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {um up vm vp : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hU : ContDiffOn ℝ ∞ U strip) (hV : ContDiffOn ℝ ∞ V strip)
    (hUu : ∀ p ∈ strip, IsUnit (U p) ∧ Commute (U p) (Gauge.mulI d))
    (hVu : ∀ p ∈ strip, IsUnit (V p) ∧ Commute (V p) (Gauge.mulI d))
    (hum : EndLimit U um (-1)) (hup : EndLimit U up 1) (hvm : EndLimit V vm (-1))
    (hvp : EndLimit V vp 1)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (um s) ∧ IsUnit (up s))
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (vm s) ∧ IsUnit (vp s))
    {h k : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k)
    (hhI : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, h (σ, s) ∈ Icc (0 : ℝ) 1)
    (hkI : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, k (σ, s) ∈ Icc (0 : ℝ) 1)
    {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hW : ∀ σ p, W σ p = Ring.inverse (U p) * U (h (σ, p.1), p.2) *
      (Ring.inverse (V (1, p.2)) * V (k (σ, p.1), p.2)))
    (hr : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ realVectors d,
      W σ p v ∈ realVectors d ∧ Ring.inverse (W σ p) v ∈ realVectors d) :
    IsFramePath W
      (fun σ s => Ring.inverse (um s) * um (h (σ, s)) * (Ring.inverse (vm 1) * vm (k (σ, s))))
      fun σ s => Ring.inverse (up s) * up (h (σ, s)) *
        (Ring.inverse (vp 1) * vp (k (σ, s))) := by
  obtain rfl : W = fun σ p => Ring.inverse (U p) * U (h (σ, p.1), p.2) *
      (Ring.inverse (V (1, p.2)) * V (k (σ, p.1), p.2)) := funext fun σ => funext fun p => hW σ p
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hs1 : ∀ p : ℝ × ℝ, ((1 : ℝ), p.2) ∈ strip := fun p => ⟨h1, mem_univ _⟩
  -- the four factors
  have hc {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (σ : ℝ) :
      ContDiffOn ℝ ∞ (fun s => g (σ, s)) (Icc 0 1) :=
    (hg.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  have hm {g : ℝ × ℝ → ℝ} (hgI : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, g (σ, s) ∈ Icc (0 : ℝ) 1)
      {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ) (hp : p ∈ strip) : (g (σ, p.1), p.2) ∈ strip :=
    ⟨hgI σ hσ _ hp.1, mem_univ _⟩
  have hsm {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
      (hgI : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, g (σ, s) ∈ Icc (0 : ℝ) 1)
      {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hf : ContDiffOn ℝ ∞ f strip) {σ : ℝ}
      (hσ : σ ∈ Icc (0 : ℝ) 1) : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f (g (σ, p.1), p.2)) strip :=
    hf.comp ((hg.comp (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd).contDiffOn
      fun p hp => hm hgI hσ p hp
  have hUi : ContDiffOn ℝ ∞ (fun p => Ring.inverse (U p)) strip :=
    contDiffOn_inverse hU fun p hp => (hUu p hp).1
  have hVi : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ring.inverse (V (1, p.2))) strip :=
    (contDiffOn_inverse hV fun p hp => (hVu p hp).1).comp
      (contDiff_const.prodMk contDiff_snd).contDiffOn fun p _ => hs1 p
  have hb {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {l m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      (hf : ContDiffOn ℝ ∞ f strip) (hl : EndLimit f l (-1)) (hm : EndLimit f m 1) :
      HasBoundedDeriv f strip := hasBoundedDeriv_of_endLimits hf hm hl
  have hum' := hum.inverse fun s hs => (hu s hs).1
  have hup' := hup.inverse fun s hs => (hu s hs).2
  have hvm' := (hvm.atEdge h1).inverse fun _ _ => (hv 1 h1).1
  have hvp' := (hvp.atEdge h1).inverse fun _ _ => (hv 1 h1).2
  have hU1 (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) := hum.comp_fst (hc hh σ) (hhI σ hσ)
  have hU2 (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) := hup.comp_fst (hc hh σ) (hhI σ hσ)
  have hV1 (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) := hvm.comp_fst (hc hk σ) (hkI σ hσ)
  have hV2 (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) := hvp.comp_fst (hc hk σ) (hkI σ hσ)
  refine ⟨?_, fun σ hσ => (hUi.mul (hsm hh hhI hU hσ)).mul (hVi.mul (hsm hk hkI hV hσ)),
    fun σ hσ p hp => ((hUu p hp).1.ringInverse.mul (hUu _ (hm hhI hσ p hp)).1).mul
      ((hVu _ (hs1 p)).1.ringInverse.mul (hVu _ (hm hkI hσ p hp)).1), fun σ hσ p hp =>
    ((commute_inverse (hUu p hp).2 (hUu p hp).1).mul_left (hUu _ (hm hhI hσ p hp)).2).mul_left
      ((commute_inverse (hVu _ (hs1 p)).2 (hVu _ (hs1 p)).1).mul_left (hVu _ (hm hkI hσ p hp)).2),
    hr,
    fun σ hσ => (hum'.mul (hU1 σ hσ)).mul (hvm'.mul (hV1 σ hσ)),
    fun σ hσ => (hup'.mul (hU2 σ hσ)).mul (hvp'.mul (hV2 σ hσ)), fun σ hσ s hs =>
    ⟨((hu s hs).1.ringInverse.mul (hu _ (hhI σ hσ s hs)).1).mul
      ((hv 1 h1).1.ringInverse.mul (hv _ (hkI σ hσ s hs)).1),
    ((hu s hs).2.ringInverse.mul (hu _ (hhI σ hσ s hs)).2).mul
      ((hv 1 h1).2.ringInverse.mul (hv _ (hkI σ hσ s hs)).2)⟩⟩
  refine ((isSupContinuousC1_const fun p => Ring.inverse (U p)).mul
    (isSupContinuousC1_moved hU hup hum hh hhI) (fun σ hσ => hb hUi hum' hup')
    fun σ hσ => hb (hsm hh hhI hU hσ) (hU1 σ hσ) (hU2 σ hσ)).mul
    ((isSupContinuousC1_const fun p : ℝ × ℝ => Ring.inverse (V (1, p.2))).mul
      (isSupContinuousC1_moved hV hvp hvm hk hkI) (fun σ hσ => hb hVi hvm' hvp')
      fun σ hσ => hb (hsm hk hkI hV hσ) (hV1 σ hσ) (hV2 σ hσ)) (fun σ hσ => ?_) fun σ hσ => ?_
  · exact hb (hUi.mul (hsm hh hhI hU hσ)) (hum'.mul (hU1 σ hσ)) (hup'.mul (hU2 σ hσ))
  · exact hb (hVi.mul (hsm hk hkI hV hσ)) (hvm'.mul (hV1 σ hσ)) (hvp'.mul (hV2 σ hσ))

/-! ### The path at one edge -/

/-- The factor by which the places near the edge `s = 0` are moved towards it. -/
def edgeFactor (ℓ : ℝ) (q : ℝ × ℝ) : ℝ :=
  1 - q.1 * (1 - Real.smoothTransition (q.2 / ℓ - 1))

theorem contDiff_edgeFactor (ℓ : ℝ) : ContDiff ℝ ∞ (edgeFactor ℓ) :=
  contDiff_const.sub (contDiff_fst.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_snd.div_const _).sub contDiff_const))))

theorem edgeFactor_mem {ℓ σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    edgeFactor ℓ (σ, s) ∈ Icc (0 : ℝ) 1 := by
  have h0 := Real.smoothTransition.nonneg (s / ℓ - 1)
  have h1 := Real.smoothTransition.le_one (s / ℓ - 1)
  simp only [edgeFactor]
  constructor <;> nlinarith [hσ.1, hσ.2]

theorem edgeFactor_of_le {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : s ≤ ℓ) (σ : ℝ) :
    edgeFactor ℓ (σ, s) = 1 - σ := by
  simp only [edgeFactor]
  rw [Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hℓ]; exact hs), sub_zero,
    mul_one]

theorem edgeFactor_of_ge {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 2 * ℓ ≤ s) (σ : ℝ) :
    edgeFactor ℓ (σ, s) = 1 := by
  simp only [edgeFactor]
  rw [Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hℓ]; linarith), sub_self, mul_zero, sub_zero]

/-- A field of invertible real maps that joins one, at `s = 0`, to the path `U`, at `s = 1`, with
invertible limits at the ends. -/
structure IsRealHomotopy (V : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (vm vp : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (U : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    Prop where
  contDiffOn : ContDiffOn ℝ ∞ V strip
  isUnit : ∀ p ∈ strip, IsUnit (V p)
  commute : ∀ p ∈ strip, Commute (V p) (Gauge.mulI d)
  mem_realVectors : ∀ p ∈ strip, ∀ v ∈ realVectors d,
    V p v ∈ realVectors d ∧ Ring.inverse (V p) v ∈ realVectors d
  left : EndLimit V vm (-1)
  right : EndLimit V vp 1
  isUnit_end : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (vm s) ∧ IsUnit (vp s)
  zero : ∀ t, V (0, t) = 1
  one : ∀ t, V (1, t) = U t

/-- The limit of the path at one edge, for the limits `u` and `v`. -/
def edgeEnd (ℓ : ℝ) (u v : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (σ s : ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (u s) * u (edgeFactor ℓ (σ, s) * s) *
    (Ring.inverse (v 1) * v (edgeFactor ℓ (σ, s)))

/-- **The path at one edge.** A field `U` that is real on the edge `s = 0`, and is joined there to
one by real maps, is joined to a field that is one near the edge. -/
theorem exists_edgePath {U V : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {um up vm vp : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hU : ContDiffOn ℝ ∞ U strip)
    (hUu : ∀ p ∈ strip, IsUnit (U p) ∧ Commute (U p) (Gauge.mulI d)) (hum : EndLimit U um (-1))
    (hup : EndLimit U up 1) (hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (um s) ∧ IsUnit (up s))
    (hV : IsRealHomotopy V vm vp fun t => U (0, t)) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : 2 * ℓ ≤ 1) :
    ∃ W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsFramePath W (edgeEnd ℓ um vm) (edgeEnd ℓ up vp) ∧ (∀ p ∈ strip, W 0 p = 1) ∧
      (∀ σ, ∀ p ∈ strip, 2 * ℓ ≤ p.1 → W σ p = 1) ∧
      ∀ p ∈ strip, p.1 ≤ ℓ → U p * W 1 p = 1 := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hs1 : ∀ t : ℝ, ((1 : ℝ), t) ∈ strip := fun t => ⟨h1m, mem_univ _⟩
  have hs0 : ∀ t : ℝ, ((0 : ℝ), t) ∈ strip := fun t => ⟨h0m, mem_univ _⟩
  have hone : ∀ p ∈ strip, ∀ σ, edgeFactor ℓ (σ, p.1) = 1 →
      Ring.inverse (U p) * U (edgeFactor ℓ (σ, p.1) * p.1, p.2) *
        (Ring.inverse (V (1, p.2)) * V (edgeFactor ℓ (σ, p.1), p.2)) = 1 := fun p hp σ h => by
    rw [h, one_mul, Ring.inverse_mul_cancel _ (hUu p hp).1,
      Ring.inverse_mul_cancel _ (hV.isUnit _ (hs1 p.2)), one_mul]
  refine ⟨fun σ p => Ring.inverse (U p) * U (edgeFactor ℓ (σ, p.1) * p.1, p.2) *
    (Ring.inverse (V (1, p.2)) * V (edgeFactor ℓ (σ, p.1), p.2)),
    isFramePath_moved (h := fun q => edgeFactor ℓ q * q.2) hU hV.contDiffOn hUu
      (fun p hp => ⟨hV.isUnit p hp, hV.commute p hp⟩) hum hup hV.left hV.right hu
      hV.isUnit_end ((contDiff_edgeFactor ℓ).mul contDiff_snd) (contDiff_edgeFactor ℓ)
      (fun σ hσ s hs => ⟨mul_nonneg (edgeFactor_mem hσ s).1 hs.1,
        mul_le_one₀ (edgeFactor_mem hσ s).2 hs.1 hs.2⟩)
      (fun σ hσ s _ => edgeFactor_mem hσ s) (fun _ _ => rfl) ?_,
    fun p hp => hone p hp 0 (by simp [edgeFactor]),
    fun σ p hp h => hone p hp σ (edgeFactor_of_ge hℓ h σ), fun p hp h => ?_⟩
  · rintro σ hσ ⟨s, t⟩ hp (rfl | rfl) v hv
    · have hk : ((edgeFactor ℓ (σ, 0), t) : ℝ × ℝ) ∈ strip := ⟨edgeFactor_mem hσ 0, mem_univ _⟩
      simp only [mul_zero]
      rw [Ring.inverse_mul_cancel _ (hUu _ (hs0 t)).1, one_mul]
      have e : Ring.inverse (Ring.inverse (V (1, t)) * V (edgeFactor ℓ (σ, 0), t)) =
          Ring.inverse (V (edgeFactor ℓ (σ, 0), t)) * V (1, t) := by
        have hu := (hV.isUnit _ (hs1 t)).ringInverse.mul (hV.isUnit _ hk)
        refine hu.mul_right_inj.1 ?_
        rw [Ring.mul_inverse_cancel _ hu, mul_assoc, ← mul_assoc (V (edgeFactor ℓ (σ, 0), t)),
          Ring.mul_inverse_cancel _ (hV.isUnit _ hk), one_mul,
          Ring.inverse_mul_cancel _ (hV.isUnit _ (hs1 t))]
      rw [e]
      exact ⟨(hV.mem_realVectors _ (hs1 t) _ (hV.mem_realVectors _ hk v hv).1).2,
        (hV.mem_realVectors _ hk _ (hV.mem_realVectors _ (hs1 t) v hv).1).2⟩
    · rw [hone (1, t) hp σ (edgeFactor_of_ge hℓ hℓ1 σ), Ring.inverse_one]
      exact ⟨hv, hv⟩
  · beta_reduce
    rw [edgeFactor_of_le hℓ h, sub_self, zero_mul, hV.zero, hV.one, mul_one, mul_assoc,
      Ring.mul_inverse_cancel _ (hUu _ (hs0 p.2)).1, mul_one,
      Ring.mul_inverse_cancel _ (hUu p hp).1]

/-- **Reflection.** The path at the other edge. -/
theorem IsFramePath.reflect {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {l m : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsFramePath W l m) :
    IsFramePath (fun σ p => W σ (1 - p.1, p.2)) (fun σ s => l σ (1 - s))
      fun σ s => m σ (1 - s) := by
  have hI : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hp : ∀ p ∈ strip, (1 - p.1, p.2) ∈ strip := fun p hp => ⟨hI hp.1, mem_univ _⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1, p.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hr : ∀ {F : Type _} [NormedAddCommGroup F] {S : ℝ → ℝ × ℝ → F},
      IsSupContinuous S (Icc 0 1) → IsSupContinuous (fun σ p => S σ (1 - p.1, p.2)) (Icc 0 1) :=
    fun hS σ₀ hσ₀ ε hε => (hS σ₀ hσ₀ ε hε).mono fun σ h p hp' => h _ (hp p hp')
  refine ⟨⟨hr h.isSupContinuousC1.1, fun v => (hr (h.isSupContinuousC1.2 (-v.1, v.2))).congr
    fun σ hσ p hp' => ?_⟩, fun σ hσ => (h.contDiffOn σ hσ).comp hs.contDiffOn hp,
    fun σ hσ p hp' => h.isUnit σ hσ _ (hp p hp'), fun σ hσ p hp' => h.commute σ hσ _ (hp p hp'),
    fun σ hσ p hp' he v hv => h.mem_realVectors σ hσ _ (hp p hp') ?_ v hv,
    fun σ hσ => (h.left σ hσ).comp_fst (contDiff_const.sub contDiff_id).contDiffOn hI,
    fun σ hσ => (h.right σ hσ).comp_fst (contDiff_const.sub contDiff_id).contDiffOn hI,
    fun σ hσ s hs => h.isUnit_end σ hσ _ (hI hs)⟩
  · have h1 : HasFDerivWithinAt (fun q : ℝ × ℝ => (1 - q.1, q.2))
        ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) strip p :=
      (hasFDerivWithinAt_fst.const_sub 1).prodMk hasFDerivWithinAt_snd
    have h2 := (((h.contDiffOn σ hσ _ (hp p hp')).differentiableWithinAt
      (by simp)).hasFDerivWithinAt).comp p h1 hp
    beta_reduce
    rw [show (fun q : ℝ × ℝ => W σ (1 - q.1, q.2)) = W σ ∘ fun q : ℝ × ℝ => (1 - q.1, q.2) from rfl,
      h2.fderivWithin (uniqueDiffOn_strip p hp')]
    rfl
  · rcases he with h | h
    · exact .inr (by simp [h])
    · exact .inl (by simp [h])

end FloerAnalysis.Orientation
