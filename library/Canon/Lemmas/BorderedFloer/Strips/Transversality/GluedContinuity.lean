/-
The glued equation is continuous in the structures.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Map
import Canon.Lemmas.FloerAnalysis.TR.StripMapParameter

/-!
# The glued equation in a parameter

Let the coefficients on the strips depend on a parameter, uniformly with their derivatives in the
other parameters and the value on compact sets of those, with the terms of order zero fixed far up
and down.  Then on a ball of small readings the glued equation is uniformly continuous in the
parameter, and its derivative is continuous in the parameter and the point.  This is what the
pieces of solutions over a space of structures need.

## Main results

* `BorderedFloer.Strips.IsContinuousStripFamily`: the hypotheses.
* `BorderedFloer.Strips.exists_ball_gluedMap_continuous`: the continuity.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter Metric FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

open Linear

variable {ι : Type*} [Fintype ι] {d : ℕ} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝒥 : Type*} [TopologicalSpace 𝒥]

/-- Smooth coefficients on the strips that depend on a parameter in `N`, uniformly with their
derivatives on compact sets of parameters and values, the terms of order zero fixed beyond `T`. -/
structure IsContinuousStripFamily (N : Set 𝒥) (U : Set Q) (ρ R : ι → ℝ) (T : ℝ)
    (a : 𝒥 → ι → TR.LeadCoeff d Q) (b : 𝒥 → ι → TR.ZeroCoeff d Q) : Prop where
  /-- The coefficients are smooth. -/
  smooth : ∀ J ∈ N, ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a J j) (b J j)
  /-- Far up and down the terms of order zero are fixed. -/
  fixed : ∀ J ∈ N, ∀ J' ∈ N, ∀ j, ∀ x ∈ strip, T ≤ |x.2| → ∀ y ∈ U ×ˢ ball 0 (ρ j),
    b J' j x y = b J j x y
  /-- They depend continuously on the parameter. -/
  tendsto : ∀ J ∈ N, ∀ j, ∀ K ⊆ U ×ˢ ball (0 : Fin d → ℂ) (ρ j), IsCompact K → ∀ ε > (0 : ℝ),
    ∀ᶠ J' in 𝓝 J, ∀ x ∈ strip, ∀ y ∈ K,
      ‖a J' j x y - a J j x y‖ ≤ ε ∧ ‖b J' j x y - b J j x y‖ ≤ ε ∧
      ‖fderiv ℝ (a J' j x) y - fderiv ℝ (a J j x) y‖ ≤ ε ∧
      ‖fderiv ℝ (b J' j x) y - fderiv ℝ (b J j x) y‖ ≤ ε

variable [FiniteDimensional ℝ Q] {N : Set 𝒥} {U : Set Q} {ρ R : ι → ℝ} {T : ℝ}
  {r G : ι → ι → Transfer d} {a : 𝒥 → ι → TR.LeadCoeff d Q} {b : 𝒥 → ι → TR.ZeroCoeff d Q}

omit [Fintype ι] in
/-- On bounded sets of small sections the equations of one strip and their derivatives are
uniformly continuous in the parameter. -/
theorem IsContinuousStripFamily.eventually_stripMap (hp : 2 < p) (hp' : p ≠ ⊤) (hN : IsOpen N)
    (h : IsContinuousStripFamily N U ρ R T a b) (j : ι) {J : 𝒥} (hJ : J ∈ N) {B : Set Q}
    (hB : IsCompact B) (hBU : B ⊆ U) {c : ℝ} (hc : c < ρ j) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J' in 𝓝 J, ∀ z : Q × TR.StripSections d p, z.1 ∈ B → (∀ x, ‖CR.rep z.2 x‖ ≤ c) →
      ‖z.2‖ ≤ M →
      ‖TR.stripMap (a J' j) (b J' j) z - TR.stripMap (a J j) (b J j) z‖ ≤ ε ∧
        ‖fderiv ℝ (TR.stripMap (a J' j) (b J' j)) z -
          fderiv ℝ (TR.stripMap (a J j) (b J j)) z‖ ≤ ε := by
  obtain ⟨K, hK0, hK⟩ := TR.exists_norm_stripMap_sub_le (d := d) (P := Q) hp hp' T
  set ε' := ε / (K * (1 + max M 0) + 1)
  have hε' : 0 < ε' := by positivity
  filter_upwards [hN.eventually_mem hJ, h.tendsto J hJ j (B ×ˢ closedBall 0 c)
    (prod_mono hBU (closedBall_subset_ball hc)) (hB.prod (isCompact_closedBall _ _)) ε' hε']
    with J' hJ' hclose z hz hrep hM
  have key := hK (h.smooth J hJ j) (h.smooth J' hJ' j) (h.fixed J hJ J' hJ' j) z c (hBU hz) hc
    hrep ε' hε'.le fun x hx v hv => hclose x hx (z.1, v) ⟨hz, mem_closedBall_zero_iff.2 hv⟩
  have hb : K * ε' * (1 + ‖z.2‖) ≤ ε := by
    calc K * ε' * (1 + ‖z.2‖) ≤ K * ε' * (1 + max M 0) :=
          mul_le_mul_of_nonneg_left (by linarith [le_max_left M 0]) (by positivity)
      _ ≤ ε' * (K * (1 + max M 0) + 1) := by nlinarith
      _ = ε := div_mul_cancel₀ _ (by positivity)
  exact ⟨key.1.trans hb, key.2.trans hb⟩

omit [FiniteDimensional ℝ Q] in
/-- The readings near a point of the domain have values in smaller balls. -/
theorem exists_ball_readings (hp : 2 < p) (hp' : p ≠ ⊤) (hU : IsOpen U)
    {z₀ : Q × (ι → TR.StripSections d p)} (hz₀ : z₀ ∈ gluedDomain r U ρ) :
    ∃ r₀ > (0 : ℝ), ∃ c : ι → ℝ, (∀ j, c j < ρ j) ∧ closedBall z₀.1 r₀ ⊆ U ∧
      ball z₀ r₀ ⊆ gluedDomain r U ρ ∧ ∀ z ∈ ball z₀ r₀, z.1 ∈ closedBall z₀.1 r₀ ∧ ∀ j,
        (∀ x, ‖CR.rep (readAt r j z).2 x‖ ≤ c j) ∧
        ‖(readAt r j z).2‖ ≤ ‖combine r p‖ * (‖z₀‖ + r₀) := by
  obtain ⟨C, hC0, hC⟩ := TR.exists_norm_rep_le (d := d) (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) hp hp'
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  choose c₀ hc₀ hrep using fun j => (hz₀.2 j).2
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀.1)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ closedBall z₀.1 δ ⊆ U ∧
      ∀ j, C * (‖combine r p‖ * δ) < ρ j - c₀ j := by
    refine eventually_mem_nhdsWithin.and (Filter.Eventually.and ?_ (eventually_all.2 fun j => ?_))
    · filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
      exact (closedBall_subset_closedBall hδ.2.le).trans hsub₀
    · refine (Tendsto.eventually_lt_const (sub_pos.2 (hc₀ j)) ?_)
      exact (by fun_prop : Continuous fun δ : ℝ => C * (‖combine r p‖ * δ)).tendsto' 0 0 (by simp)
        |>.mono_left nhdsWithin_le_nhds
  obtain ⟨r₀, hr₀, hsub, hsmall⟩ := hev.exists
  set c := fun j => c₀ j + C * (‖combine r p‖ * r₀)
  have hc : ∀ j, c j < ρ j := fun j => by linarith [hsmall j]
  have hz : ∀ z ∈ ball z₀ r₀, z.1 ∈ closedBall z₀.1 r₀ ∧ ∀ j,
      (∀ x, ‖CR.rep (readAt r j z).2 x‖ ≤ c j) ∧
      ‖(readAt r j z).2‖ ≤ ‖combine r p‖ * (‖z₀‖ + r₀) := fun z hz => by
    have hd : ‖z - z₀‖ ≤ r₀ := (mem_ball_iff_norm.1 hz).le
    have hsnd : ∀ (w : Q × (ι → TR.StripSections d p)) (j : ι),
        ‖(readAt r j w).2‖ ≤ ‖combine r p‖ * ‖w‖ := fun w j =>
      (norm_le_pi_norm (combine r p w.2) j).trans (((combine r p).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le w) (norm_nonneg _)))
    refine ⟨mem_closedBall_iff_norm.2 ((norm_fst_le (z - z₀)).trans hd), fun j => ⟨fun x => ?_, ?_⟩⟩
    · by_cases hx : x ∈ strip
      · have he : (readAt r j z).2 = (readAt r j z₀).2 + (readAt r j (z - z₀)).2 := by
          rw [← Prod.snd_add, ← map_add, add_sub_cancel]
        rw [he, map_add, Pi.add_apply]
        refine (norm_add_le _ _).trans (add_le_add (hrep j x) ((hC _ x hx).trans ?_))
        exact mul_le_mul_of_nonneg_left ((hsnd _ j).trans
          (mul_le_mul_of_nonneg_left hd (norm_nonneg _))) hC0
      · rw [CR.rep_of_notMem _ hx, norm_zero]
        exact add_nonneg ((norm_nonneg _).trans (hrep j x)) (by positivity)
    · exact (hsnd z j).trans (mul_le_mul_of_nonneg_left
        ((norm_le_norm_add_norm_sub' z z₀).trans (by linarith)) (norm_nonneg _))
  exact ⟨r₀, hr₀, c, hc, hsub, fun z h => mem_gluedDomain_of_bound (hsub (hz z h).1) hc
    fun j => ((hz z h).2 j).1, hz⟩

omit [FiniteDimensional ℝ Q] in
/-- An operator glued from small operators is small. -/
private theorem norm_le_of_glued {E F W V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (S : (ι → F) →L[ℝ] E) (L : ι → W →L[ℝ] V)
    (T : ι → V →L[ℝ] F) {ε : ℝ} (hε : 0 ≤ ε) (hT : ∀ j, ‖T j‖ ≤ ε) (D : W →L[ℝ] E)
    (hD : ∀ w, D w = S fun j => T j (L j w)) : ‖D‖ ≤ ‖S‖ * ε * (∑ j, ‖L j‖) := by
  refine D.opNorm_le_bound (by positivity) fun w => ?_
  rw [hD]
  refine (S.le_opNorm _).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_)
    (norm_nonneg _)
  exact (ContinuousLinearMap.le_of_opNorm_le _ (hT j) _).trans (mul_le_mul_of_nonneg_left
    (((L j).le_opNorm w).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun j => ‖L j‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)) (norm_nonneg w))) hε)

/-- The difference of the derivatives of two glued equations is glued from those of the strips. -/
private theorem norm_fderiv_gluedMap_sub_le (hp : 2 < p) (hp' : p ≠ ⊤) (hU : IsOpen U)
    {a a' : ι → TR.LeadCoeff d Q} {b b' : ι → TR.ZeroCoeff d Q}
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    (h' : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a' j) (b' j))
    {z : Q × (ι → TR.StripSections d p)} (hz : z ∈ gluedDomain r U ρ) {ε : ℝ} (hε : 0 ≤ ε)
    (hj : ∀ j, ‖fderiv ℝ (TR.stripMap (a' j) (b' j)) (readAt r j z) -
      fderiv ℝ (TR.stripMap (a j) (b j)) (readAt r j z)‖ ≤ ε) :
    ‖fderiv ℝ (gluedMap r G a' b') z - fderiv ℝ (gluedMap r G a b) z‖ ≤
      ‖combineValue G p‖ * ε * (∑ j, ‖readAt (p := p) (Q := Q) r j‖) := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  exact norm_le_of_glued (E := ι → Lp (Fin d → ℂ) p (volume.restrict strip))
    (W := Q × (ι → TR.StripSections d p)) (V := Q × TR.StripSections d p)
    (combineValue G p) (fun j => readAt r j) (fun j =>
      fderiv ℝ (TR.stripMap (a' j) (b' j)) (readAt r j z) -
        fderiv ℝ (TR.stripMap (a j) (b j)) (readAt r j z)) hε hj _
    fun w => (congrArg₂ (· - ·) (fderiv_gluedMap hp hp' h' hU hz w)
      (fderiv_gluedMap hp hp' h hU hz w)).trans (map_sub (combineValue G p) _ _).symm

/-- On a ball of small readings the glued equations of nearby parameters and their derivatives
are close. -/
theorem IsContinuousStripFamily.eventually_gluedMap (hp : 2 < p) (hp' : p ≠ ⊤) (hN : IsOpen N)
    (h : IsContinuousStripFamily N U ρ R T a b) (hU : IsOpen U) {B : Set Q} (hB : IsCompact B)
    (hBU : B ⊆ U) {c : ι → ℝ} (hc : ∀ j, c j < ρ j) (M : ℝ)
    {O : Set (Q × (ι → TR.StripSections d p))} (hdom : O ⊆ gluedDomain r U ρ)
    (hz : ∀ z ∈ O, z.1 ∈ B ∧ ∀ j, (∀ x, ‖CR.rep (readAt r j z).2 x‖ ≤ c j) ∧
      ‖(readAt r j z).2‖ ≤ M)
    {J : 𝒥} (hJ : J ∈ N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J' in 𝓝 J, ∀ z ∈ O,
      ‖gluedMap r G (a J') (b J') z - gluedMap r G (a J) (b J) z‖ ≤ ε ∧
      ‖fderiv ℝ (gluedMap r G (a J') (b J')) z - fderiv ℝ (gluedMap r G (a J) (b J)) z‖ ≤ ε := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  set σ := ∑ j, ‖readAt (p := p) (Q := Q) r j‖
  have hσ : 0 ≤ σ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ‖combineValue G p‖ * δ ≤ ε ∧
      ‖combineValue G p‖ * δ * σ ≤ ε := by
    refine eventually_mem_nhdsWithin.and (Filter.Eventually.and ?_ ?_)
    · exact ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left
        nhdsWithin_le_nhds |>.eventually (ge_mem_nhds hε)
    · exact (((continuous_const.mul continuous_id).mul continuous_const).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds |>.eventually (ge_mem_nhds hε)
  obtain ⟨δ, hδ, h1, h2⟩ := hev.exists
  filter_upwards [hN.eventually_mem hJ, eventually_all.2 fun j => h.eventually_stripMap (p := p)
    hp hp' hN j hJ hB hBU (hc j) M hδ] with J' hJ' hj z hzb
  have hj' := fun j => hj j (readAt r j z) (hz z hzb).1 ((hz z hzb).2 j).1 ((hz z hzb).2 j).2
  refine ⟨?_, (norm_fderiv_gluedMap_sub_le hp hp' hU (h.smooth J hJ) (h.smooth J' hJ') (hdom hzb)
    hδ.le fun j => (hj' j).2).trans h2⟩
  rw [gluedMap, gluedMap, ← map_sub]
  exact (((combineValue G p).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hδ.le).2 fun j => (hj' j).1) (norm_nonneg _))).trans h1

/-- **The glued equation is continuous in the parameter**, uniformly on a ball, and its derivative
is continuous in the parameter and the point. -/
theorem exists_ball_gluedMap_continuous (hp : 2 < p) (hp' : p ≠ ⊤) (hN : IsOpen N)
    (h : IsContinuousStripFamily N U ρ R T a b) (hU : IsOpen U)
    {z₀ : Q × (ι → TR.StripSections d p)} (hz₀ : z₀ ∈ gluedDomain r U ρ) :
    ∃ r₀ > (0 : ℝ), ball z₀ r₀ ⊆ gluedDomain r U ρ ∧
      (∀ J ∈ N, ∀ ε > (0 : ℝ), ∀ᶠ J' in 𝓝 J, ∀ z ∈ ball z₀ r₀,
        ‖gluedMap r G (a J') (b J') z - gluedMap r G (a J) (b J) z‖ ≤ ε) ∧
      ∀ J ∈ N, ∀ z ∈ ball z₀ r₀, ContinuousAt
        (fun q : 𝒥 × (Q × (ι → TR.StripSections d p)) =>
          fderiv ℝ (gluedMap (p := p) r G (a q.1) (b q.1)) q.2) (J, z) := by
  obtain ⟨r₀, hr₀, c, hc, hsub, hdom, hz⟩ := exists_ball_readings (r := r) hp hp' hU hz₀
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  have hev := fun {J : 𝒥} (hJ : J ∈ N) {ε : ℝ} (hε : 0 < ε) =>
    h.eventually_gluedMap (G := G) hp hp' hN hU (isCompact_closedBall z₀.1 r₀) hsub hc
      (‖combine r p‖ * (‖z₀‖ + r₀)) hdom hz hJ hε
  refine ⟨r₀, hr₀, hdom, fun J hJ ε hε => (hev hJ hε).mono fun J' hJ' z hz => (hJ' z hz).1,
    fun J hJ z hzb => ?_⟩
  have hc₀ : ContinuousAt (fderiv ℝ (gluedMap (p := p) r G (a J) (b J))) z :=
    (((contDiffOn_gluedMap hp hp' (h.smooth J hJ)).mono hdom).continuousOn_fderiv_of_isOpen
      isOpen_ball (by simp)).continuousAt (isOpen_ball.mem_nhds hzb)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  rw [nhds_prod_eq]
  filter_upwards [(hev hJ (half_pos hε)).prod_mk
    ((isOpen_ball.eventually_mem hzb).and (Metric.tendsto_nhds.1 hc₀ (ε / 2) (half_pos hε)))]
    with q hq
  refine (dist_triangle _ (fderiv ℝ (gluedMap r G (a J) (b J)) q.2) _).trans_lt ?_
  rw [dist_eq_norm]
  exact (add_lt_add_of_le_of_lt (hq.1 q.2 hq.2.1).2 hq.2.2).trans_eq (add_halves ε)

end BorderedFloer.Strips
