/-
The members of a space of perturbations as a family of structures for compactness.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.FamilySpace
import Canon.Lemmas.FloerAnalysis.CPT.Estimates
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular
import Canon.Lemmas.FloerAnalysis.TR.PiecesCompact

/-!
# Compactness over the parameters of a space of perturbations

The members of a space of perturbations, read as structures that depend on the point of the
strip, have in every chart coefficients with all derivatives bounded independently of the
parameters, and the two tori are uniformly totally real for them: a member enters only through
the values of the series, which fill a compact ball, and a time in a compact interval.  So the
discs of the members in a piece, between two fixed generators, form a sequentially compact family
over the parameters.

## Main definitions and results

* `FloerAnalysis.Continuation.IsPerturbation.isStructureFamily_member`: the family.
* `FloerAnalysis.Continuation.IsPerturbation.tendsto_chartCoeff_member`: convergent parameters
  give coefficients that converge continuously.
* `FloerAnalysis.Continuation.familyPiece`: the discs of a family in a piece.
* `FloerAnalysis.Continuation.IsPerturbation.isSeqCompactFamily_familyPiece`: compactness.
-/

open Set Filter Function Metric HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Continuation

/-- A smooth function of the time that is the identity on `[-T, T]`, stays beyond `T`, resp.
`-T`, there, and has bounded values. -/
def timeClamp (T t : ℝ) : ℝ :=
  t + (T + 1 - t) * Real.smoothTransition (t - T) +
    (-T - 1 - t) * Real.smoothTransition (-T - t)

/-- It is smooth. -/
theorem contDiff_timeClamp (T : ℝ) : ContDiff ℝ ∞ (timeClamp T) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (t - T) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (-T - t) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  exact (contDiff_id.add ((contDiff_const.sub contDiff_id).mul h1)).add
    ((contDiff_const.sub contDiff_id).mul h2)

/-- Its values: the identity inside, beyond the end outside. -/
theorem timeClamp_cases {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    t ∈ Icc (-T) T ∧ timeClamp T t = t ∨ T ≤ t ∧ timeClamp T t ∈ Icc T (T + 1) ∨
      t ≤ -T ∧ timeClamp T t ∈ Icc (-T - 1) (-T) := by
  have h0 := @Real.smoothTransition.zero_of_nonpos
  rcases le_or_gt T t with h | h
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    rw [timeClamp, h0 (show -T - t ≤ 0 by linarith), mul_zero, add_zero]
    rcases le_or_gt (T + 1) t with h' | h'
    · rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ t - T by linarith)]
      constructor <;> linarith
    · have := Real.smoothTransition.le_one (t - T)
      have := Real.smoothTransition.nonneg (t - T)
      constructor <;> nlinarith
  rcases le_or_gt t (-T) with h' | h'
  · refine Or.inr (Or.inr ⟨h', ?_⟩)
    rw [timeClamp, h0 (show t - T ≤ 0 by linarith), mul_zero, add_zero]
    rcases le_or_gt t (-T - 1) with h'' | h''
    · rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -T - t by linarith)]
      constructor <;> linarith
    · have := Real.smoothTransition.le_one (-T - t)
      have := Real.smoothTransition.nonneg (-T - t)
      constructor <;> nlinarith
  · refine Or.inl ⟨⟨h'.le, h.le⟩, ?_⟩
    rw [timeClamp, h0 (show -T - t ≤ 0 by linarith), h0 (show t - T ≤ 0 by linarith)]
    ring

/-- Its values are bounded. -/
theorem timeClamp_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : timeClamp T t ∈ Icc (-T - 1) (T + 1) := by
  rcases timeClamp_cases hT t with ⟨h, e⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · rw [e]
    constructor <;> linarith [h.1, h.2]
  all_goals constructor <;> linarith [h.1, h.2]

/-- All its derivatives are bounded. -/
theorem exists_bound_iteratedFDeriv_timeClamp {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    ∃ C, ∀ t, ‖iteratedFDeriv ℝ k (timeClamp T) t‖ ≤ C := by
  cases k with
  | zero =>
    refine ⟨T + 1, fun t => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_le]
    obtain ⟨h1, h2⟩ := timeClamp_mem hT t
    constructor <;> linarith
  | succ k =>
    have hc : HasCompactSupport (fderiv ℝ (timeClamp T)) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := -T - 1) (b := T + 1)) fun t ht => ?_
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [(show timeClamp T =ᶠ[𝓝 t] fun _ => -T - 1 from
          (eventually_lt_nhds h).mono fun a ha => ?_).fderiv_eq, fderiv_const_apply]
        rw [timeClamp, Real.smoothTransition.zero_of_nonpos (show a - T ≤ 0 by linarith),
          Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -T - a by linarith)]
        ring
      · rw [(show timeClamp T =ᶠ[𝓝 t] fun _ => T + 1 from
          (eventually_gt_nhds h).mono fun a ha => ?_).fderiv_eq, fderiv_const_apply]
        rw [timeClamp, Real.smoothTransition.zero_of_nonpos (show -T - a ≤ 0 by linarith),
          Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ a - T by linarith)]
        ring
    obtain ⟨C, hC⟩ := (((contDiff_timeClamp T).fderiv_right (m := ∞) (by simp)
      ).continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)
      ).bounded_above_of_compact_support (hc.iteratedFDeriv k)
    exact ⟨C, fun t => norm_iteratedFDeriv_fderiv.symm.trans_le (hC t)⟩

/-- Functions of `L q` with global bounds have uniform bounds on every set. -/
theorem hasUniformDerivBounds_comp_clm {κ V Y G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : κ → Y → G} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ k, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ k (f i) y‖ ≤ C) (L : V →L[ℝ] Y) {s : Set V}
    (hs : UniqueDiffOn ℝ s) : HasUniformDerivBounds ⊤ (fun i q => f i (L q)) s := by
  refine ⟨fun i => ((hf i).comp L.contDiff).contDiffOn, fun k _ => ?_⟩
  obtain ⟨C, hC⟩ := hb k
  refine ⟨max C 0 * ‖L‖ ^ k, fun i q hq => ?_⟩
  show ‖iteratedFDerivWithin ℝ k (f i ∘ L) s q‖ ≤ _
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs
      (((hf i).comp L.contDiff).of_le (by exact_mod_cast le_top)).contDiffAt hq,
    L.iteratedFDeriv_comp_right (hf i) q (i := k) (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right ((hC i _).trans (le_max_left _ _)) (by positivity)

/-- The discs of the family `K` from `x` to `y` in the piece of level `L`: Whitney discs whose
strip forms solve the equation of the family. -/
def familyPiece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T₁ T₀ : Set X) (e : X → W) (x y : X) (L : ℝ)
    (K : ℝ → EndomorphismPath 𝓘(ℝ, E) X) : Set C(closedBall (0 : ℂ) 1, X) :=
  {u | IsWhitneyDisk T₁ T₀ x y u ∧
    IsStripSolution T₀ T₁ (pointFamily K) univ (stripForm u) ∧ IsPieceDisk e x y L u}

namespace IsPerturbation

variable {D : PointedDiagram} {A : NearlySymmetricData D} {m : ℕ}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {T : ℝ} {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {δ : ℝ} {h : ℕ → ℝ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
  (H : IsPerturbation A J T Y δ h O)
  {φ : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ)}

include H

/-- A member through the clamped time. -/
theorem member_eq_timeClamp (c : ℕ → Fin m → ℝ) (z : ℝ × ℝ) :
    member J Y h c z.2 z.1 = perturbed Y (series h c z) (J (timeClamp T z.2) z.1) := by
  have hJ : J z.2 = J (timeClamp T z.2) := by
    rcases timeClamp_cases H.time_pos.le z.2 with ⟨-, e⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [e]
    · rw [H.eq_top _ h1, H.eq_top _ h2.1]
    · rw [H.eq_bot _ h1, H.eq_bot _ h2.2]
  funext x
  rw [member, hJ]

/-- The coefficients in any chart are smooth in the value of the series, the point of the strip
and the coordinates. -/
theorem contDiffOn_chartCoeff_perturbed
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin D.d → ℂ) ∞ (SymmetricProductSpace D.Surface D.d)) :
    ContDiffOn ℝ ∞ (fun b : (Fin m → ℝ) × ((ℝ × ℝ) × (Fin D.d → ℂ)) =>
        chartCoeff φ (fun _ => perturbed Y b.1 (J b.2.1.2 b.2.1.1)) (0, b.2.2))
      (ball 0 (2 * δ) ×ˢ ((Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ φ.target)) := by
  refine contDiffOn_of_locally_contDiffOn fun b hb => ?_
  set x₀ := φ.symm b.2.2
  set ψ := chartAt (Fin D.d → ℂ) x₀ with hψ
  have hψa := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Fin D.d → ℂ)) (n := ∞) x₀
  refine ⟨univ ×ˢ (univ ×ˢ chartOverlap φ ψ),
    isOpen_univ.prod (isOpen_univ.prod (isOpen_chartOverlap φ ψ)),
    ⟨mem_univ _, mem_univ _, hb.2.2, mem_chart_source (Fin D.d → ℂ) x₀⟩, ?_⟩
  have h1 : ContDiffOn ℝ ∞
      (fun b : (Fin m → ℝ) × ((ℝ × ℝ) × (Fin D.d → ℂ)) => chartConjugation φ ψ b.2.2)
      ((ball 0 (2 * δ) ×ˢ ((Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ φ.target)) ∩
        univ ×ˢ (univ ×ˢ chartOverlap φ ψ)) :=
    (contDiffOn_chartConjugation hφ hψa).comp (contDiff_snd.comp contDiff_snd).contDiffOn
      fun q hq => hq.2.2.2
  have hch : ContDiffOn ℝ ∞ (fun b : (Fin m → ℝ) × ((ℝ × ℝ) × (Fin D.d → ℂ)) =>
        (b.1, (b.2.1, ψ (φ.symm b.2.2))))
      ((ball 0 (2 * δ) ×ˢ ((Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ φ.target)) ∩
        univ ×ˢ (univ ×ˢ chartOverlap φ ψ)) :=
    contDiff_fst.contDiffOn.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      ((contDiffOn_chartChange hφ hψa).comp (contDiff_snd.comp contDiff_snd).contDiffOn
        fun q hq => hq.2.2.2))
  refine (h1.clm_apply ((H.contDiffOn_perturbed x₀).comp hch fun q hq =>
    ⟨hq.1.1, hq.1.2.1, by
      rw [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id, modelWithCornersSelf_coe,
        range_id, inter_univ]
      exact ψ.map_source hq.2.2.2.2⟩)).congr fun q hq => ?_
  rw [chartCoeff_change hφ hψa _ _ hq.2.2.2]
  simp only [Function.comp_apply]
  congr 1

/-- The coefficients of a member are those of the conjugate at the value of the series. -/
theorem chartCoeff_member (c : ℕ → Fin m → ℝ) (z : ℝ × ℝ) (y : Fin D.d → ℂ) :
    chartCoeff φ (pointFamily (member J Y h c)) (z, y) =
      chartCoeff φ (fun _ => perturbed Y (series h c z) (J (timeClamp T z.2) z.1)) (0, y) := by
  rw [← H.member_eq_timeClamp c z]
  rfl

/-- The value of a conjugate in the range of the parameters is a nearly symmetric path. -/
theorem isPath_perturbed {β : Fin m → ℝ} (hβ : β ∈ closedBall (0 : Fin m → ℝ) δ) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-T) T) : A.IsPath fun _ => perturbed Y β (J z.2 z.1) :=
  H.tame β ((mem_closedBall_zero_iff.1 hβ).trans_lt (by linarith [H.delta_pos])) z hz

/-- The two tori are uniformly totally real on their lines. -/
theorem exists_totallyReal {ι : Type*} (c : ι → ℕ → Fin m → ℝ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    {L : Submodule ℝ (Fin D.d → ℂ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin D.d → ℂ) ∞ (SymmetricProductSpace D.Surface D.d))
    (htr : ∀ P, A.IsPath P → ∀ y ∈ φ.target, y ∈ L → ∀ v ∈ L,
      chartCoeff φ (fun z => P z.1) ((σ, 0), y) v ∈ L → v = 0)
    {K : Set (Fin D.d → ℂ)} (hK : K ⊆ φ.target) (hKc : IsCompact K) :
    ∃ C : ℝ, ∀ (i : ι) (t : ℝ), ∀ y ∈ K, y ∈ L → ∀ v ∈ L, ∀ w ∈ L,
      ‖v‖ ≤ C * ‖chartCoeff φ (pointFamily (member J Y h (c i))) ((σ, t), y) v - w‖ := by
  have hLc : IsClosed (L : Set (Fin D.d → ℂ)) := L.closed_of_finiteDimensional
  set Cc : Set ((Fin m → ℝ) × ℝ × (Fin D.d → ℂ) × (Fin D.d → ℂ)) :=
    closedBall 0 δ ×ˢ (Icc (-T) T ×ˢ ((K ∩ L) ×ˢ ((L : Set (Fin D.d → ℂ)) ∩ sphere 0 1))) with hC
  have hCc : IsCompact Cc := (isCompact_closedBall _ _).prod (isCompact_Icc.prod
    ((hKc.inter_right hLc).prod ((isCompact_sphere 0 1).inter_left hLc)))
  set g : (Fin m → ℝ) × ℝ × (Fin D.d → ℂ) × (Fin D.d → ℂ) → ℝ := fun a => infDist
    (chartCoeff φ (fun _ => perturbed Y a.1 (J a.2.1 σ)) (0, a.2.2.1) a.2.2.2)
    (L : Set (Fin D.d → ℂ)) with hg
  have hgc : ContinuousOn g Cc := by
    refine (continuous_infDist_pt _).comp_continuousOn (ContinuousOn.clm_apply ?_ (by fun_prop))
    exact (H.contDiffOn_chartCoeff_perturbed hφ).continuousOn.comp
      (f := fun a : (Fin m → ℝ) × ℝ × (Fin D.d → ℂ) × (Fin D.d → ℂ) =>
        (a.1, ((σ, a.2.1), a.2.2.1))) (by fun_prop)
      fun a ha => ⟨closedBall_subset_ball (by linarith [H.delta_pos]) ha.1,
        ⟨hσ, mem_univ _⟩, hK ha.2.2.1.1⟩
  have hpos : ∀ a ∈ Cc, 0 < g a := fun a ha => by
    refine (hLc.notMem_iff_infDist_pos ⟨0, L.zero_mem⟩).1 fun hmem => ?_
    have hv := htr _ (H.isPath_perturbed (z := (σ, a.2.1)) ha.1 ⟨hσ, ha.2.1⟩) _ (hK ha.2.2.1.1)
      ha.2.2.1.2 _ ha.2.2.2.1 hmem
    simpa [hv] using ha.2.2.2.2
  obtain ⟨C, hCp, hCle⟩ : ∃ C > 0, ∀ a ∈ Cc, C ≤ g a := by
    rcases Cc.eq_empty_or_nonempty with hCe | hCn
    · exact ⟨1, one_pos, fun a ha => absurd ha (hCe ▸ notMem_empty a)⟩
    · obtain ⟨a, ha, hmin⟩ := hCc.exists_isMinOn hCn hgc
      exact ⟨g a, hpos a ha, fun b hb => hmin hb⟩
  refine ⟨1 / C, fun i t y hy hyL v hv w hw => ?_⟩
  rw [one_div_mul_eq_div, le_div_iff₀ hCp]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  obtain ⟨τ, hτ, hJt⟩ : ∃ τ ∈ Icc (-T) T, J (timeClamp T t) = J τ := by
    rcases timeClamp_cases H.time_pos.le t with ⟨h1, e⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
    · exact ⟨t, h1, by rw [e]⟩
    · exact ⟨T, ⟨by linarith [H.time_pos], le_rfl⟩, H.eq_top _ h2.1⟩
    · exact ⟨-T, ⟨le_rfl, by linarith [H.time_pos]⟩, H.eq_bot _ h2.2⟩
  have hA : chartCoeff φ (pointFamily (member J Y h (c i))) ((σ, t), y) =
      chartCoeff φ (fun _ => perturbed Y (series h (c i) (σ, t)) (J τ σ)) (0, y) := by
    rw [H.chartCoeff_member]
    simp only [hJt]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hm : (series h (c i) (σ, t), τ, y, ‖v‖⁻¹ • v) ∈ Cc :=
    ⟨mem_closedBall_zero_iff.2 (H.bumps.norm_series_le _ _), hτ, ⟨hy, hyL⟩, L.smul_mem _ hv, by
      simp [norm_smul, hn.ne']⟩
  have hle : C ≤ ‖chartCoeff φ (pointFamily (member J Y h (c i))) ((σ, t), y) (‖v‖⁻¹ • v) -
      ‖v‖⁻¹ • w‖ := by
    refine (hCle _ hm).trans ?_
    rw [← dist_eq_norm, hA]
    exact infDist_le_dist_of_mem (L.smul_mem _ hw)
  rw [map_smul, ← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hn] at hle
  linarith [mul_comm C ‖v‖]

/-- **The members form a family of structures**, with bounds independent of the parameters. -/
theorem isStructureFamily_member {ι : Type*} (c : ι → ℕ → Fin m → ℝ) :
    IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      fun i => pointFamily (member J Y h (c i)) := by
  refine ⟨fun i z hz x v => (H.isPath_member (c i) z.2).1.1 z.1 hz.1 x v,
    fun φ hφ y r hr hsub => ?_,
    fun φ L hφ K hK hKc => H.exists_totallyReal c ⟨le_rfl, zero_le_one⟩ hφ.1
      (fun P hP y hy hyL v hv hmem => A.totallyReal_upper hP hφ hy hyL hv hmem) hK hKc,
    fun φ L hφ K hK hKc => H.exists_totallyReal c ⟨zero_le_one, le_rfl⟩ hφ.1
      (fun P hP y hy hyL v hv hmem => A.totallyReal_lower hP hφ hy hyL hv hmem) hK hKc⟩
  set X := (ℝ × ℝ) × (Fin D.d → ℂ)
  set S : Set X := (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall y r with hS
  set I := Icc (-T - 1) (T + 1)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith [H.time_pos])
  have hB : UniqueDiffOn ℝ (closedBall y r) := uniqueDiffOn_convex (convex_closedBall y r)
    ⟨y, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ hr)⟩
  have hIu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hSu : UniqueDiffOn ℝ S := (hIu.prod uniqueDiffOn_univ).prod hB
  set P : Set ((Fin m → ℝ) × X) :=
    closedBall 0 δ ×ˢ ((Icc (0 : ℝ) 1 ×ˢ I) ×ˢ closedBall y r) with hP
  have hPu : UniqueDiffOn ℝ P := (uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ H.delta_pos)⟩).prod
      ((hIu.prod hI).prod hB)
  have hPc : IsCompact P := (isCompact_closedBall _ _).prod
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))
  have hG : HasUniformDerivBounds ⊤ (fun _ : ι => fun b : (Fin m → ℝ) × X =>
      chartCoeff φ (fun _ => perturbed Y b.1 (J b.2.1.2 b.2.1.1)) (0, b.2.2)) P :=
    HasUniformDerivBounds.of_contDiffOn_isCompact (H.contDiffOn_chartCoeff_perturbed hφ)
      (isOpen_ball.uniqueDiffOn.prod ((hIu.prod uniqueDiffOn_univ).prod
        φ.open_target.uniqueDiffOn)) hPc
      (fun b hb => ⟨closedBall_subset_ball (by linarith [H.delta_pos]) hb.1,
        ⟨hb.2.1.1, mem_univ _⟩, hsub hb.2.2⟩) Subset.rfl hPu
  have hβ : HasUniformDerivBounds ⊤
      (fun (i : ι) (q : X) => series h (c i) (ContinuousLinearMap.fst ℝ (ℝ × ℝ) _ q)) S :=
    hasUniformDerivBounds_comp_clm (fun i => H.bumps.contDiff_series (c i))
      (fun k => (H.bumps.exists_series_bound k).imp fun C hC i => hC (c i)) _ hSu
  have hτ : HasUniformDerivBounds ⊤ (fun (_ : ι) (q : X) => timeClamp T
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) _) q)) S :=
    hasUniformDerivBounds_comp_clm (f := fun _ : ι => timeClamp T)
      (fun _ => contDiff_timeClamp T)
      (fun k => (exists_bound_iteratedFDeriv_timeClamp H.time_pos.le k).imp fun C hC _ => hC) _ hSu
  have hlin : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : X →L[ℝ] G) (C : ℝ),
      (∀ q ∈ S, ‖L q‖ ≤ C) → HasUniformDerivBounds ⊤ (fun _ : ι => (L : X → G)) S := by
    intro G _ _ L C hC
    exact (HasUniformDerivBounds.of_fderivWithin (n := ⊤) hSu (fun _ => hC)
      (fun _ => L.differentiable.differentiableOn)
      ((HasUniformDerivBounds.of_const (c := fun _ : ι => L) fun _ => le_rfl).congr
        fun _ q hq => L.fderivWithin (hSu q hq))).of_le (by simp)
  have hs : HasUniformDerivBounds ⊤ (fun (_ : ι) (q : X) =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) _) q)) S :=
    hlin _ 1 fun q hq => abs_le.2 ⟨(by linarith [hq.1.1.1] : -1 ≤ q.1.1), hq.1.1.2⟩
  have hy' : HasUniformDerivBounds ⊤
      (fun (_ : ι) (q : X) => ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin D.d → ℂ) q) S :=
    hlin _ (‖y‖ + r) fun q hq => norm_le_of_mem_closedBall hq.2
  refine ((hG.comp (hβ.prodMk ((hs.prodMk hτ hSu).prodMk hy' hSu) hSu) hPu hSu fun i q hq =>
    ⟨mem_closedBall_zero_iff.2 (H.bumps.norm_series_le _ _),
      ⟨hq.1.1, timeClamp_mem H.time_pos.le _⟩, hq.2⟩)).congr fun i q _ => ?_
  exact H.chartCoeff_member (c i) q.1 q.2

/-- Convergent parameters give coefficients that converge continuously. -/
theorem tendsto_chartCoeff_member {c : ℕ → ℕ → Fin m → ℝ} {c₀ : ℕ → Fin m → ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) (x : SymmetricProductSpace D.Surface D.d) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {y : Fin D.d → ℂ}
    (hy : y ∈ (chartAt (Fin D.d → ℂ) x).target) :
    Tendsto (fun p : ℕ × (Fin D.d → ℂ) =>
        chartCoeff (chartAt (Fin D.d → ℂ) x) (pointFamily (member J Y h (c p.1))) (z, p.2))
      (atTop ×ˢ 𝓝 y)
      (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x) (pointFamily (member J Y h c₀)) (z, y))) := by
  set ψ := chartAt (Fin D.d → ℂ) x with hψ
  set f : ℕ × (Fin D.d → ℂ) → (Fin m → ℝ) × ((ℝ × ℝ) × (Fin D.d → ℂ)) :=
    fun p => (series h (c p.1) z, ((z.1, timeClamp T z.2), p.2)) with hf
  set G : (Fin m → ℝ) × ((ℝ × ℝ) × (Fin D.d → ℂ)) → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) :=
    fun b => chartCoeff ψ (fun _ => perturbed Y b.1 (J b.2.1.2 b.2.1.1)) (0, b.2.2) with hG
  set S₀ := ball (0 : Fin m → ℝ) (2 * δ) ×ˢ ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ ψ.target)
  have hGc : ContinuousWithinAt G S₀ (series h c₀ z, ((z.1, timeClamp T z.2), y)) :=
    (H.contDiffOn_chartCoeff_perturbed (IsManifold.chart_mem_maximalAtlas x)).continuousOn _
      ⟨mem_ball_zero_iff.2 (H.norm_series_lt _ _), ⟨hz.1, mem_univ _⟩, hy⟩
  have hser : Tendsto (fun p : ℕ × (Fin D.d → ℂ) => series h (c p.1) z) (atTop ×ˢ 𝓝 y)
      (𝓝 (series h c₀ z)) :=
    (H.bumps.continuous_series.tendsto (c₀, z)).comp
      ((hc.comp tendsto_fst).prodMk_nhds tendsto_const_nhds)
  have hft : Tendsto f (atTop ×ˢ 𝓝 y)
      (𝓝[S₀] (series h c₀ z, ((z.1, timeClamp T z.2), y))) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨hser.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_snd), ?_⟩
    filter_upwards [tendsto_snd.eventually (ψ.open_target.mem_nhds hy)] with p hp
    exact ⟨mem_ball_zero_iff.2 (H.norm_series_lt _ _), ⟨hz.1, mem_univ _⟩, hp⟩
  have hlim := hGc.tendsto.comp hft
  rw [H.chartCoeff_member]
  exact hlim.congr fun p => (H.chartCoeff_member (c p.1) z p.2).symm

/-- **The pieces between two generators are compact over the parameters.** -/
theorem isSeqCompactFamily_familyPiece {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (x y : D.Generator) {L : ℝ} (hL : 0 < L) :
    TR.IsSeqCompactFamily fun c : ℕ → Fin m → ℝ => familyPiece (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) e x.1 y.1 L (member J Y h c) := by
  intro c c₀ hc u hu
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  choose hW hsol hp using hu
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hbd : ∀ k : ℕ, ∃ C, ∀ n, ∀ z ∈ S,
      ‖iteratedFDerivWithin ℝ k (e ∘ stripForm (u n)) S z‖ ≤ C :=
    exists_deriv_bound_of_gradient_bound he (H.isStructureFamily_member c) hsol isCompact_univ
      (fun _ _ _ => mem_univ _) (G := L) fun n z hz => ((hp n).norm_fderiv_le z hz).trans
        (mul_le_of_le_one_right hL.le (Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (abs_nonneg _)) hL.le)))
  obtain ⟨ψ, w, hψ, hw, hval, hder⟩ := he.exists_subseq_isStripSolution
    (J := fun n => pointFamily (member J Y h (c n))) (J' := pointFamily (member J Y h c₀))
    (v := fun n => stripForm (u n)) (Dn := fun _ => univ) (D := univ)
    (fun x z hz y hy => H.tendsto_chartCoeff_member hc x hz hy) hsol isOpen_univ convex_univ
    fun z _ => ⟨1, one_pos, Eventually.of_forall fun n => subset_univ _,
      fun k => (hbd k).imp fun C hC => Eventually.of_forall fun n p hp => hC n p hp.1⟩
  rw [univ_inter] at hval
  have hd1 : TendstoLocallyUniformlyOn (fun n => fderivWithin ℝ (e ∘ stripForm (u (ψ n))) S)
      (fderivWithin ℝ (fun p => e (w p)) S) atTop S := by
    have h1 := (hder 1).mono (show S ⊆ univ ∩ S from fun p hp => ⟨trivial, hp⟩)
    let cu := continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W
    have hcu : ∀ (f : ℝ × ℝ → W) p, p ∈ S →
        cu (iteratedFDerivWithin ℝ 1 f S p) = fderivWithin ℝ f S p := fun f p hp => by
      ext <;> simp [cu, iteratedFDerivWithin_one_apply (hSu p hp)]
    intro U hU p hp
    obtain ⟨t, ht, hev⟩ := h1 _ (cu.isometry.uniformContinuous hU) p hp
    refine ⟨t ∩ S, inter_mem ht self_mem_nhdsWithin, hev.mono fun n hn q hq => ?_⟩
    have h2 := hn q hq.1
    simp only [mem_preimage] at h2
    rw [hcu _ q hq.2, hcu _ q hq.2] at h2
    exact h2
  obtain ⟨v, hv, hlim, hvp, hvw⟩ := exists_pieceDisk_limit he.isClosedEmbedding he.isClosed_one
    he.isClosed_zero x.2 y.2 hL (fun n => hW (ψ n)) (fun n => hp (ψ n)) (g := fun p => e (w p))
    hval hd1
  have heq : EqOn (stripForm v) w S := fun z hz => he.isClosedEmbedding.injective (hvw z hz)
  refine ⟨ψ, v, hψ, ⟨hv, ⟨isOpen_univ, ?_, fun z hz => ?_,
    fun t _ => StripDisc.stripForm_mem_of_zero hv t,
    fun t _ => StripDisc.stripForm_mem_of_one hv t⟩,
    hvp⟩, hlim⟩
  · rw [univ_inter]
    exact (hw.contMDiffOn.mono fun z hz => ⟨trivial, hz⟩).congr fun z hz => heq hz
  · have hev : stripForm v =ᶠ[𝓝 z] w := mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz.2) fun p hp =>
        heq ⟨Ioo_subset_Icc_self hp.1, trivial⟩
    rw [hev.mfderiv_eq, hev.self_of_nhds]
    exact hw.equation z hz

end IsPerturbation

end FloerAnalysis.Continuation
