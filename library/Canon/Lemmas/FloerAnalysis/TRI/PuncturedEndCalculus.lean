/-
Fields along a decaying map in the ends of the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedChartFamilies
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedDecay

/-!
# Limits of fields in the ends

A smooth field evaluated at a point that tends, with its derivative, to a point depending only on
the parameter and the abscissa tends with its derivative to its values there.  A map with
exponential decay in the charts of the punctured strip tends to zero with its derivative in every
end, in the coordinate of that end.

## Main results

* `FloerAnalysis.Punctured.tendsto_comp_end`: the limit of a field.
* `FloerAnalysis.Punctured.HasPuncturedDecay.tendsto_zero`: the decaying map in the ends.
-/

open Set Filter Topology HeegaardFloer
open scoped Real ContDiff

noncomputable section

namespace FloerAnalysis.Punctured

open TR

/-- **The limit of a field in an end.**  If near the end `K x = F (b + L x + ι (δ (π x)))`, where
`L x` tends to `L z` and `δ` tends to zero with its derivative, then `K` and its derivative tend
to those of `F (b + L x)` at `z`. -/
theorem tendsto_comp_end {P H E W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {Dom N : Set P} (hDom : UniqueDiffOn ℝ Dom)
    (hN : IsOpen N) {S : Set H} (hS : UniqueDiffOn ℝ S) {F : H → W} (hF : ContDiffOn ℝ ∞ F S)
    (L : P →L[ℝ] H) (b : H) (ι : E →L[ℝ] H) (π₂ : P →L[ℝ] ℝ × ℝ) (hπ : MapsTo π₂ Dom strip)
    (hS₀ : ∀ x ∈ Dom, b + L x ∈ S) {δ : ℝ × ℝ → E}
    (hδ : ∀ x ∈ Dom ∩ N, DifferentiableWithinAt ℝ δ strip (π₂ x)) {K : P → W}
    (hK : ∀ x ∈ Dom ∩ N, K x = F (b + L x + ι (δ (π₂ x))) ∧ b + L x + ι (δ (π₂ x)) ∈ S)
    {lf : Filter P} (hlf : ∀ᶠ x in lf, x ∈ Dom ∩ N) {z : P} (hz : z ∈ Dom)
    (hL : Tendsto L lf (𝓝 (L z))) (hδ₀ : Tendsto (fun x => δ (π₂ x)) lf (𝓝 0))
    (hδ₁ : Tendsto (fun x => fderivWithin ℝ δ strip (π₂ x)) lf (𝓝 0)) :
    Tendsto K lf (𝓝 (F (b + L z))) ∧
      Tendsto (fderivWithin ℝ K Dom) lf
        (𝓝 (fderivWithin ℝ (fun x => F (b + L x)) Dom z)) := by
  set k : P → H := fun x => b + L x + ι (δ (π₂ x)) with hk
  have hk₀ : Tendsto k lf (𝓝[S] (b + L z)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hlf.mono fun x hx => (hK x hx).2⟩
    simpa [hk] using (tendsto_const_nhds.add hL).add ((ι.continuous.tendsto 0).comp hδ₀)
  have hkd : ∀ x ∈ Dom ∩ N,
      HasFDerivWithinAt k (L + (ι.comp (fderivWithin ℝ δ strip (π₂ x))).comp π₂) Dom x :=
    fun x hx => (L.hasFDerivWithinAt.const_add b).add
      ((ι.hasFDerivAt.comp_hasFDerivWithinAt (π₂ x) (hδ x hx).hasFDerivWithinAt).comp x
        π₂.hasFDerivWithinAt hπ)
  have hnear : ∀ x ∈ Dom ∩ N, ∀ᶠ y in 𝓝[Dom] x, y ∈ Dom ∩ N := fun x hx =>
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hN.mem_nhds hx.2))
  set DF := fderivWithin ℝ F S
  refine ⟨(((hF.continuousOn _ (hS₀ _ hz)).tendsto).comp hk₀).congr'
    (hlf.mono fun x hx => (hK x hx).1.symm), ?_⟩
  have hlim : fderivWithin ℝ (fun x => F (b + L x)) Dom z = (DF (b + L z)).comp L :=
    ((hF.differentiableOn (by simp) _ (hS₀ _ hz)).hasFDerivWithinAt.comp z
      (L.hasFDerivWithinAt.const_add b) hS₀).fderivWithin (hDom _ hz)
  rw [hlim]
  have hdk : Tendsto (fun x => L + (ι.comp (fderivWithin ℝ δ strip (π₂ x))).comp π₂) lf (𝓝 L) := by
    have hc : Continuous fun A : ℝ × ℝ →L[ℝ] E => L + (ι.comp A).comp π₂ :=
      continuous_const.add ((continuous_const.clm_comp continuous_id).clm_comp continuous_const)
    simpa [Function.comp_def] using (hc.tendsto 0).comp hδ₁
  refine ((isBoundedBilinearMap_comp.continuous.tendsto (DF (b + L z), L)).comp
    ((((hF.continuousOn_fderivWithin hS (by simp)) _ (hS₀ _ hz)).tendsto.comp hk₀).prodMk_nhds
      hdk)).congr' (hlf.mono fun x hx => ?_)
  have hmaps : Tendsto k (𝓝[Dom] x) (𝓝[S] (k x)) := tendsto_nhdsWithin_iff.2
    ⟨(hkd x hx).continuousWithinAt, (hnear x hx).mono fun y h => (hK y h).2⟩
  have hev : K =ᶠ[𝓝[Dom] x] F ∘ k := (hnear x hx).mono fun y h => (hK y h).1
  rw [hev.fderivWithin_eq (hK x hx).1]
  exact ((((hF.differentiableOn (by simp) _ (hK x hx).2).hasFDerivWithinAt.comp_of_tendsto x
    (hkd x hx) hmaps)).fderivWithin (hDom _ hx.1)).symm

/-- An exponential bound at an end gives the limit zero there. -/
theorem tendsto_zero_of_exp_bound {W : Type*} [NormedAddCommGroup W] {g : ℝ × ℝ → W} {K k : ℝ}
    (hk : 0 < k) {l : Filter ℝ} {h : ℝ → ℝ} (hh : Tendsto h l atBot) {U : Set ℝ} (hU : U ∈ l)
    (hle : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U, ‖g x‖ ≤ K * Real.exp (k * h x.2)) (s : ℝ) :
    Tendsto g ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) := by
  refine squeeze_zero_norm' ((eventually_mem_nhdsWithin.prod_inl l).and
      (Filter.Eventually.prod_inr (p := (· ∈ U)) hU _) |>.mono fun x hx => hle x ⟨hx.1, hx.2⟩) ?_
  simpa [Function.comp_def] using
    (((Real.tendsto_exp_atBot.comp (hh.const_mul_atBot hk)).const_mul K).comp
      (tendsto_snd (f := 𝓝[Icc (0 : ℝ) 1] s) (g := l)))

/-- **A decaying map in the ends.**  It tends to zero with its differential as `t → ±∞`, and in the
coordinate at each puncture as `t → -∞`. -/
theorem HasPuncturedDecay.tendsto_zero {C : Finset ℝ} {d : ℕ} {K k : ℝ}
    {f : ℝ × ℝ → Fin d → ℂ} (h : HasPuncturedDecay C K k f) (hk : 0 < k) (s : ℝ) :
    (∀ l : Filter ℝ, l = atTop ∨ l = atBot →
      Tendsto f ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) ∧
        Tendsto (fderivWithin ℝ f strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0)) ∧
      ∀ c ∈ C, Tendsto (fun w => f (holoMap (cornerInv c) w))
          ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot) (𝓝 0) ∧
        Tendsto (fderivWithin ℝ (fun w => f (holoMap (cornerInv c) w)) strip)
          ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot) (𝓝 0) := by
  obtain ⟨R, -, hR⟩ := exists_heightBound C
  refine ⟨fun l hl => ?_, fun c hc => ?_⟩
  · have hU : {t : ℝ | R < |t|} ∈ l := by
      rcases hl with rfl | rfl
      · exact mem_of_superset (Ioi_mem_atTop R) fun t ht => lt_of_lt_of_le ht (le_abs_self t)
      · exact mem_of_superset (Iio_mem_atBot (-R)) fun t ht =>
          lt_of_lt_of_le (lt_neg.1 ht) (neg_le_abs t)
    have habs : Tendsto (fun t : ℝ => -|t|) l atBot := by
      rcases hl with rfl | rfl
      · exact tendsto_neg_atTop_atBot.comp tendsto_abs_atTop_atTop
      · exact tendsto_neg_atTop_atBot.comp tendsto_abs_atBot_atTop
    have hb : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ {t : ℝ | R < |t|},
        ‖f x‖ ≤ K * Real.exp (k * -|x.2|) ∧
          ‖fderivWithin ℝ f strip x‖ ≤ K * Real.exp (k * -|x.2|) := fun x hx => by
      have hfar : ∀ c ∈ C, 1 / 4 ≤ cornerSize c (Complex.equivRealProdCLM.symm x) := fun c hc =>
        not_lt.1 fun hlt => (show R < |x.2| from hx.2).not_ge (abs_le_of_cornerSize_lt (hR c hc) hlt)
      have hmem : x ∈ puncturedStrip C := ⟨⟨hx.1, trivial⟩, fun c hc => ne_of_gt
        (lt_of_lt_of_le (by norm_num) (hfar c hc))⟩
      simpa [mul_neg, neg_mul] using
        h.main_le x hmem fun c hc => le_trans (by norm_num) (hfar c hc)
    exact ⟨tendsto_zero_of_exp_bound hk habs hU (fun x hx => (hb x hx).1) s,
      tendsto_zero_of_exp_bound hk habs hU (fun x hx => (hb x hx).2) s⟩
  · obtain ⟨R', hR'⟩ := exists_depth (ε := 1 / 16) (by norm_num)
    have hb := fun x (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Iio R') =>
      h.corner_le c hc x ⟨hx.1, trivial⟩ (hR' x.2 hx.2)
    exact ⟨tendsto_zero_of_exp_bound hk tendsto_id (Iio_mem_atBot R') (fun x hx => (hb x hx).1) s,
      tendsto_zero_of_exp_bound hk tendsto_id (Iio_mem_atBot R') (fun x hx => (hb x hx).2) s⟩

end FloerAnalysis.Punctured
