/-
Making a set a product near one of its regular levels in a slab.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Straight.Slab
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Manifold.NormalisedField
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A product near a regular level

Let a closed subset of a slab be, near the middle disc, the zeros of a smooth function whose
restriction to the middle disc is regular at these zeros and which does not change with the height
near the rim. The flow of a field of vertical speed one that is tangent to the zeros, and vertical
near the rim, carries neighbouring levels onto one another, and stopped in proportion to the
height it makes the set a product near the middle disc without moving the points near the rim.

## Main results

* `SkeinStructure.Guts.exists_product_of_regular`: the set made a product.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace SkeinStructure.Guts

/-- A curve whose velocity vanishes whenever it is in a neighbourhood of its starting point stands
still. -/
theorem eq_of_deriv_eq_zero_near {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g g' : ℝ → G} (hg : ∀ s, HasDerivAt g (g' s) s) {U : Set G} (hU : IsOpen U) {a : ℝ}
    (ha : g a ∈ U) (h0 : ∀ s, g s ∈ U → g' s = 0) (s : ℝ) : g s = g a := by
  have hc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  have hclopen : IsClopen {s | g s = g a} := by
    refine ⟨isClosed_eq hc continuous_const, isOpen_iff_mem_nhds.2 fun s hs => ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      ((hU.preimage hc).mem_nhds (show g s ∈ U from (show g s = g a from hs) ▸ ha))
    refine Filter.mem_of_superset (Metric.ball_mem_nhds s hr) fun u hu => ?_
    exact (Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s r).isPreconnected
      (fun v _ => (hg v).differentiableAt.differentiableWithinAt)
      (fun v hv => (hg v).deriv.trans (h0 v (hball hv))) hu (mem_ball_self hr)).trans hs
  exact eq_univ_iff_forall.1 ((isClopen_iff.1 hclopen).resolve_left
    (nonempty_iff_ne_empty.1 ⟨a, rfl⟩)) s

/-- The gradient along the discs of a function, as a point of the plane. -/
private def levelGradient (F : ℂ × ℝ → ℝ) (x : ℂ × ℝ) : ℂ :=
  (fderiv ℝ F x (1, 0) : ℂ) + fderiv ℝ F x (Complex.I, 0) * Complex.I

private theorem fderiv_horizontal (F : ℂ × ℝ → ℝ) (x : ℂ × ℝ) (u : ℂ) :
    fderiv ℝ F x (u, 0) = inner ℝ (levelGradient F x) u := by
  have : ((u, 0) : ℂ × ℝ) = u.re • ((1 : ℂ), (0 : ℝ)) + u.im • (Complex.I, (0 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, Complex.inner]
  simp [levelGradient]

/-- The field: horizontal, cancelling the change of `F` upwards where the cut-off is one, plus a
cut-off upward unit. -/
private def levelField (F : ℂ × ℝ → ℝ) (χ : ℂ × ℝ → ℝ) (β : ℂ → ℝ) (γ : ℝ → ℝ) (x : ℂ × ℝ) :
    ℂ × ℝ :=
  ((-(χ x * fderiv ℝ F x (0, 1)) / ‖levelGradient F x‖ ^ 2) • levelGradient F x, β x.1 * γ x.2)

/-- **A product near a regular level.** -/
theorem exists_product_of_regular {T : Set SlabModel} (hT : IsClosed T) {O : Set (ℂ × ℝ)}
    (hO : IsOpen O) {F : ℂ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F O)
    (hTO : ∀ z : closedBall (0 : ℂ) 1, (z, (0 : ℝ)) ∈ T → ((z : ℂ), (0 : ℝ)) ∈ O)
    (hiff : ∀ p : SlabModel, ((p.1 : ℂ), p.2) ∈ O → (p ∈ T ↔ F (p.1, p.2) = 0))
    {η : ℝ} (hη : 0 < η) (hvert : ∀ x ∈ O, 1 - η < ‖x.1‖ → fderiv ℝ F x (0, 1) = 0)
    (hreg : ∀ z : closedBall (0 : ℂ) 1, (z, (0 : ℝ)) ∈ T →
      ∃ u : ℂ, fderiv ℝ F ((z : ℂ), 0) (u, 0) ≠ 0)
    : ∃ h : unitInterval → SlabModel ≃ₜ SlabModel,
        Continuous (fun p : unitInterval × SlabModel => h p.1 p.2) ∧
      h 0 = Homeomorph.refl SlabModel ∧ (∀ t p, 1 ≤ |p.2| → h t p = p) ∧
      (∀ t p, 1 - η < ‖(p.1 : ℂ)‖ → h t p = p) ∧
      ∃ ε > (0 : ℝ), ∀ z : closedBall (0 : ℂ) 1,
        ((z, (0 : ℝ)) ∈ h 1 '' T ↔ (z, (0 : ℝ)) ∈ T) ∧
        ∀ t : ℝ, |t| ≤ ε → ((z, t) ∈ h 1 '' T ↔ (z, (0 : ℝ)) ∈ T) := by
  classical
  set Z : Set (ℂ × ℝ) :=
    (fun z : closedBall (0 : ℂ) 1 => ((z : ℂ), (0 : ℝ))) '' {z | (z, (0 : ℝ)) ∈ T} with hZdef
  have hcd : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hZc : IsCompact Z :=
    ((hT.preimage (continuous_id.prodMk continuous_const)).isCompact).image (by fun_prop)
  have hd : ContinuousOn (fun x => levelGradient F x) O ∧
      ContDiffOn ℝ ∞ (fun x => levelGradient F x) O ∧
      ContDiffOn ℝ ∞ (fun x => fderiv ℝ F x (0, 1)) O := by
    have h1 : ContDiffOn ℝ ∞ (fderiv ℝ F) O := hF.fderiv_of_isOpen hO (by simp)
    have h2 : ∀ v, ContDiffOn ℝ ∞ (fun x => fderiv ℝ F x v) O := fun v =>
      h1.clm_apply contDiffOn_const
    have h3 : ContDiffOn ℝ ∞ (fun x => levelGradient F x) O :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (h2 _)).add
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn (h2 _)).mul contDiffOn_const)
    exact ⟨h3.continuousOn, h3, h2 _⟩
  -- where the field may live
  set G : Set (ℂ × ℝ) := (O ∩ (fun x => levelGradient F x) ⁻¹' {0}ᶜ) ∩ ball 0 3 with hGdef
  have hG : IsOpen G := (hd.1.isOpen_inter_preimage hO isOpen_compl_singleton).inter isOpen_ball
  have hZG : Z ⊆ G := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨hTO z hz, fun h => ?_⟩, mem_ball_zero_iff.2 ?_⟩
    · obtain ⟨u, hu⟩ := hreg z hz
      exact hu (by
        rw [fderiv_horizontal, show levelGradient F ((z : ℂ), 0) = 0 from h, inner_zero_left])
    · have := mem_closedBall_zero_iff.1 z.2
      simp [Prod.norm_def]
      linarith
  obtain ⟨K₁, hK₁, hZK₁, hK₁G⟩ := exists_compact_between hZc hG hZG
  obtain ⟨K₀, hK₀, hZK₀, hK₀K₁⟩ := exists_compact_between hZc isOpen_interior hZK₁
  obtain ⟨χ', hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (I := 𝓘(ℝ, ℂ × ℝ))
    (n := ⊤) isOpen_interior.isClosed_compl hK₀.isClosed
    (disjoint_left.2 fun x hx hx' => hx (hK₀K₁ hx'))
  set χ : ℂ × ℝ → ℝ := fun x => χ' x with hχdef
  have hχ : ContDiff ℝ ∞ χ := χ'.contMDiff.contDiff
  have hχK : ∀ x ∉ K₁, χ x = 0 := fun x hx => hχ0 fun h => hx (interior_subset h)
  let β : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let γ : ContDiffBump (0 : ℝ) := ⟨2, 3, two_pos, by norm_num⟩
  set v : ℂ × ℝ → ℂ × ℝ := levelField F χ β γ with hvdef
  have hv1 : ∀ x ∉ K₁, (v x).1 = 0 := fun x hx => by simp [hvdef, levelField, hχK x hx]
  have hvG : ∀ x, x ∉ G → (v x).1 = 0 := fun x hx => hv1 x fun h => hx (hK₁G h)
  have hvs : ContDiff ℝ ∞ v := by
    refine ContDiff.prodMk (contDiff_iff_contDiffAt.2 fun x => ?_)
      ((β.contDiff.comp contDiff_fst).mul (γ.contDiff.comp contDiff_snd))
    by_cases hx : x ∈ G
    · have hO' := hO.mem_nhds hx.1.1
      exact (((hχ.contDiffAt.mul (hd.2.2.contDiffAt hO')).neg).div
        ((hd.2.1.contDiffAt hO').norm_sq ℝ)
        (pow_ne_zero 2 (norm_ne_zero_iff.2 hx.1.2))).smul (hd.2.1.contDiffAt hO')
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK₁.isClosed.isOpen_compl.mem_nhds fun h => hx (hK₁G h)] with y hy
      exact hv1 y hy
  have hvsupp : HasCompactSupport v := by
    refine HasCompactSupport.intro
      (hK₁.union ((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_closedBall (0 : ℝ) 3)))
      fun x hx => ?_
    rw [mem_union, not_or] at hx
    refine Prod.ext (hv1 x hx.1) ?_
    show β x.1 * γ x.2 = 0
    rw [mem_prod, not_and_or] at hx
    rcases hx.2 with h | h
    · rw [β.zero_of_le_dist (not_le.1 h).le, zero_mul]
    · rw [γ.zero_of_le_dist (not_le.1 h).le, mul_zero]
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘadd, -⟩ := SmoothFlow.exists_contDiff_flow hvs hvsupp
  have hΘc : Continuous fun p : ℝ × (ℂ × ℝ) => Θ p.1 p.2 := hΘ.continuous
  -- the field is vertical near the rim
  have hrim : ∀ x : ℂ × ℝ, 1 - η < ‖x.1‖ → (v x).1 = 0 := fun x hx => by
    by_cases hxG : x ∈ G
    · simp [hvdef, levelField, hvert x hxG.1.1 hx]
    · exact hvG x hxG
  have hfst : ∀ x s, HasDerivAt (fun s => (Θ s x).1) (v (Θ s x)).1 s := fun x s =>
    (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt s (hΘd s x)
  have hfix : ∀ (x : ℂ × ℝ) a s, 1 - η < ‖(Θ a x).1‖ → (Θ s x).1 = (Θ a x).1 := fun x a s hx =>
    eq_of_deriv_eq_zero_near (hfst x) (isOpen_lt continuous_const continuous_norm) hx
      (fun u hu => hrim _ hu) s
  have hdisc : ∀ (x : ℂ × ℝ) s, ‖x.1‖ ≤ 1 → ‖(Θ s x).1‖ ≤ 1 := by
    intro x s hx
    by_contra hs
    have := hfix x s 0 (by linarith [not_le.1 hs])
    rw [hΘ0] at this
    exact hs (this ▸ hx)
  -- the heights
  have hheight : ∀ (x : ℂ × ℝ) r, ‖x.1‖ ≤ 1 → |x.2| ≤ 2 → |x.2 + r| ≤ 2 →
      (Θ r x).2 = x.2 + r := by
    intro x r hx h2 h2r
    have hu : ∀ s, HasDerivAt (fun s => (Θ s x).2) (γ (Θ s x).2) s := fun s => by
      have h := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt s (hΘd s x)
      have hβ : β (Θ s x).1 = 1 :=
        β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hdisc x s hx))
      simpa [hvdef, levelField, hβ, Function.comp_def] using h
    have h := Manifold.eq_add_of_hasDerivAt_comp (c := -2) (d := 2) (r := r) hu
      (fun _ => γ.nonneg) (fun _ => γ.le_one)
      (fun y hy => γ.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact abs_le.2 hy))
    simp only [hΘ0] at h
    exact h (abs_le.1 h2) (abs_le.1 h2r)
  -- the stopped flow
  let lam : ℝ → ℝ := fun t => max 0 (min 1 (2 - 2 * |t|))
  have hlam : Continuous lam := by fun_prop
  have hlam01 : ∀ t, lam t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hlam1 : ∀ t : ℝ, |t| ≤ 1 / 2 → lam t = 1 := fun t ht => by
    simp only [lam]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hlam0 : ∀ t : ℝ, 1 ≤ |t| → lam t = 0 := fun t ht => by
    simp only [lam]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  let amt : unitInterval → ℝ → ℝ := fun τ t => (τ : ℝ) * lam t * t
  have hamtc : Continuous fun q : unitInterval × ℝ => amt q.1 q.2 := by fun_prop
  have hamt : ∀ τ t, |amt τ t| ≤ 1 ∧ |t - amt τ t| ≤ |t| := fun τ t => by
    have hk0 : 0 ≤ (τ : ℝ) * lam t := mul_nonneg τ.2.1 (hlam01 t).1
    have hk1 : (τ : ℝ) * lam t ≤ 1 := mul_le_one₀ τ.2.2 (hlam01 t).1 (hlam01 t).2
    refine ⟨?_, ?_⟩
    · show |(τ : ℝ) * lam t * t| ≤ 1
      rcases le_or_gt 1 |t| with h | h
      · simp [hlam0 t h]
      · rw [abs_mul, abs_of_nonneg hk0]
        exact mul_le_one₀ hk1 (abs_nonneg _) h.le
    · show |t - (τ : ℝ) * lam t * t| ≤ |t|
      rw [show t - (τ : ℝ) * lam t * t = (1 - (τ : ℝ) * lam t) * t by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.2 hk1)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  let mapTo : unitInterval → SlabModel → SlabModel := fun τ p =>
    (⟨(Θ (-amt τ p.2) ((p.1 : ℂ), p.2)).1,
      mem_closedBall_zero_iff.2 (hdisc _ _ (mem_closedBall_zero_iff.1 p.1.2))⟩, p.2)
  let mapBack : unitInterval → SlabModel → SlabModel := fun τ p =>
    (⟨(Θ (amt τ p.2) ((p.1 : ℂ), p.2 - amt τ p.2)).1,
      mem_closedBall_zero_iff.2 (hdisc _ _ (mem_closedBall_zero_iff.1 p.1.2))⟩, p.2)
  have hamtc' : Continuous fun q : unitInterval × SlabModel => amt q.1 q.2.2 :=
    hamtc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hΦc : Continuous fun q : unitInterval × SlabModel => mapTo q.1 q.2 :=
    ((continuous_fst.comp (hΘc.comp (hamtc'.neg.prodMk (by fun_prop)))).subtype_mk _).prodMk
      (by fun_prop)
  have hΨc : Continuous fun q : unitInterval × SlabModel => mapBack q.1 q.2 :=
    ((continuous_fst.comp (hΘc.comp (hamtc'.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_snd.comp continuous_snd).sub hamtc'))))).subtype_mk _).prodMk (by fun_prop)
  have hamt0 : ∀ τ t, 1 ≤ |t| → amt τ t = 0 := fun τ t ht => by simp [amt, hlam0 t ht]
  have hbound : ∀ τ (t : ℝ), amt τ t ≠ 0 → |t| ≤ 2 ∧ |t - amt τ t| ≤ 2 := fun τ t h => by
    have ht : |t| < 1 := not_le.1 fun h' => h (hamt0 τ t h')
    exact ⟨by linarith, ((hamt τ t).2).trans (by linarith)⟩
  have hΨΦ : ∀ τ p, mapBack τ (mapTo τ p) = p := by
    rintro τ ⟨z, t⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    show (Θ (amt τ t) ((Θ (-amt τ t) ((z : ℂ), t)).1, t - amt τ t)).1 = (z : ℂ)
    by_cases ha : amt τ t = 0
    · simp [ha, hΘ0]
    obtain ⟨h1, h2⟩ := hbound τ t ha
    have h := hheight ((z : ℂ), t) (-amt τ t) (mem_closedBall_zero_iff.1 z.2) h1
      (by rwa [← sub_eq_add_neg])
    rw [show ((Θ (-amt τ t) ((z : ℂ), t)).1, t - amt τ t) = Θ (-amt τ t) ((z : ℂ), t) from
      Prod.ext rfl (by rw [h]; ring), ← hΘadd, add_neg_cancel, hΘ0]
  have hΦΨ : ∀ τ p, mapTo τ (mapBack τ p) = p := by
    rintro τ ⟨z, t⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    show (Θ (-amt τ t) ((Θ (amt τ t) ((z : ℂ), t - amt τ t)).1, t)).1 = (z : ℂ)
    by_cases ha : amt τ t = 0
    · simp [ha, hΘ0]
    obtain ⟨h1, h2⟩ := hbound τ t ha
    have h := hheight ((z : ℂ), t - amt τ t) (amt τ t) (mem_closedBall_zero_iff.1 z.2) h2
      (by simpa using h1)
    rw [show ((Θ (amt τ t) ((z : ℂ), t - amt τ t)).1, t) = Θ (amt τ t) ((z : ℂ), t - amt τ t) from
      Prod.ext rfl (by rw [h]; ring), ← hΘadd, neg_add_cancel, hΘ0]
  let h : unitInterval → SlabModel ≃ₜ SlabModel := fun τ =>
    ⟨⟨mapTo τ, mapBack τ, hΨΦ τ, hΦΨ τ⟩, hΦc.comp (continuous_const.prodMk continuous_id),
      hΨc.comp (continuous_const.prodMk continuous_id)⟩
  -- the level is only followed where the field is tangent to the zeros
  set G₁ : Set (ℂ × ℝ) := interior K₀ with hG₁def
  have hG₁ : ∀ x ∈ G₁, x ∈ G ∧ χ x = 1 := fun x hx =>
    ⟨hK₁G (interior_subset (hK₀K₁ (interior_subset hx))), hχ1 (interior_subset hx)⟩
  obtain ⟨u, w, hu, hw, hu0, hZw, huw⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : ℝ)))
    hZc (isOpen_interior.preimage hΘc) (by
      rintro ⟨s, x⟩ ⟨rfl, hx⟩
      show Θ 0 x ∈ G₁
      rw [hΘ0]
      exact hZK₀ hx)
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.1 (hu.mem_nhds (hu0 rfl))
  obtain ⟨a, ha, haw⟩ : ∃ a > (0 : ℝ), ∀ (z : closedBall (0 : ℂ) 1) (t : ℝ), |t| ≤ a →
      (z, t) ∈ T → ((z : ℂ), t) ∈ w := by
    have hB : IsClosed {p : SlabModel | p ∈ T ∧ ((p.1 : ℂ), p.2) ∉ w} :=
      hT.inter ((hw.preimage (by fun_prop)).isClosed_compl)
    obtain ⟨v₁, v₂, hv₁, hv₂, hzv, h0v, hvv⟩ := generalized_tube_lemma (isCompact_univ
      (X := closedBall (0 : ℂ) 1)) (isCompact_singleton (x := (0 : ℝ))) hB.isOpen_compl (by
        rintro ⟨z, t⟩ ⟨-, rfl⟩ ⟨hz, hzw⟩
        exact hzw (hZw ⟨z, hz, rfl⟩))
    obtain ⟨a, ha, hav⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hv₂.mem_nhds (h0v rfl))
    exact ⟨a, ha, fun z t ht hz => by_contra fun hzw =>
      hvv (mk_mem_prod (hzv (mem_univ z)) (hav (by simpa using ht))) ⟨hz, hzw⟩⟩
  -- the function is constant along the flow there
  have hconst : ∀ x ∈ w, ‖x.1‖ ≤ 1 → |x.2| ≤ 1 → ∀ s : ℝ, |s| < r → |s| ≤ 1 →
      F (Θ s x) = F x ∧ Θ s x ∈ O := by
    intro x hxw hx hx2 s hs hs1
    have hin : ∀ σ : ℝ, |σ| < r → Θ σ x ∈ G₁ := fun σ hσ =>
      huw (mk_mem_prod (hru (by simpa using hσ)) hxw)
    have hder : ∀ σ : ℝ, |σ| ≤ |s| → HasDerivAt (fun σ => F (Θ σ x)) 0 σ := by
      intro σ hσ
      obtain ⟨hxG, hχx⟩ := hG₁ _ (hin σ (hσ.trans_lt hs))
      have hh := hheight x σ hx (hx2.trans one_le_two)
        ((abs_add_le _ _).trans (by linarith))
      have hdiff := (hF.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hxG.1.1)
      refine (hdiff.hasFDerivAt.comp_hasDerivAt σ (hΘd σ x)).congr_deriv ?_
      have hβ : β (Θ σ x).1 = 1 :=
        β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hdisc x σ hx))
      have hγ : γ (Θ σ x).2 = 1 := γ.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, hh]
        exact (abs_add_le _ _).trans (by linarith))
      set y := Θ σ x
      have hne : ‖levelGradient F y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hxG.1.2)
      rw [show v y = ((v y).1, (0 : ℝ)) + (v y).2 • ((0 : ℂ), (1 : ℝ)) by ext <;> simp, map_add,
        map_smul, fderiv_horizontal]
      simp only [hvdef, levelField, hβ, hγ, hχx, real_inner_smul_right,
        real_inner_self_eq_norm_sq, smul_eq_mul, one_mul]
      rw [neg_div, neg_mul, div_mul_cancel₀ _ hne, neg_add_cancel]
    refine ⟨?_, (hG₁ _ (hin s hs)).1.1.1⟩
    have hmem : ∀ σ ∈ uIcc 0 s, |σ| ≤ |s| := fun σ hσ => by
      simpa using abs_sub_left_of_mem_uIcc hσ
    have h := (convex_uIcc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun σ hσ => (hder σ (hmem σ hσ)).hasDerivWithinAt) (fun _ _ => by simp) left_mem_uIcc
      right_mem_uIcc
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hΘ0] at h
    exact h
  refine ⟨h, hΦc, Homeomorph.ext fun p => ?_, fun τ p hp => ?_, fun τ p hp => ?_,
    min (1 / 2) (min a (r / 2)), by positivity, ?_⟩
  · show mapTo 0 p = p
    simp [mapTo, amt, hΘ0]
  · show mapTo τ p = p
    simp [mapTo, hamt0 τ p.2 hp, hΘ0]
  · show mapTo τ p = p
    refine Prod.ext (Subtype.ext ?_) rfl
    show (Θ (-amt τ p.2) ((p.1 : ℂ), p.2)).1 = (p.1 : ℂ)
    rw [hfix _ 0 _ (by rwa [hΘ0]), hΘ0]
  have key : ∀ (p : SlabModel), |p.2| ≤ min (1 / 2) (min a (r / 2)) →
      (p ∈ T ↔ ((mapTo 1 p).1, (0 : ℝ)) ∈ T) := by
    rintro ⟨z, t⟩ ht
    simp only [le_min_iff] at ht
    obtain ⟨ht1, hta, htr⟩ := ht
    have hz := mem_closedBall_zero_iff.1 z.2
    have hamt1 : amt 1 t = t := by simp [amt, hlam1 t ht1]
    set y := Θ (-t) ((z : ℂ), t) with hy
    set w₁ := (mapTo 1 (z, t)).1 with hw₁
    have hy2 : ((w₁ : ℂ), (0 : ℝ)) = y := Prod.ext
      (show (Θ (-amt 1 t) ((z : ℂ), t)).1 = y.1 by rw [hamt1])
      (by rw [hy, hheight _ _ hz (by linarith) (by simp)]; simp)
    have hback : Θ t y = ((z : ℂ), t) := by rw [hy, ← hΘadd, add_neg_cancel, hΘ0]
    refine ⟨fun hp => ?_, fun hq => ?_⟩
    · obtain ⟨hFy, hyO⟩ := hconst _ (haw z t hta hp) hz (by linarith) (-t)
        (by rw [abs_neg]; linarith) (by rw [abs_neg]; linarith)
      have hzO : ((z : ℂ), t) ∈ O := by
        have := (hG₁ _ (huw (mk_mem_prod (hru (mem_ball_self hr)) (haw z t hta hp)))).1.1.1
        simpa only [hΘ0] using this
      rw [hiff _ (show ((w₁ : ℂ), (0 : ℝ)) ∈ O from hy2 ▸ hyO),
        show ((w₁ : ℂ), (0 : ℝ)) = y from hy2, hFy]
      exact (hiff (z, t) hzO).1 hp
    · have hyw : y ∈ w := hy2 ▸ hZw ⟨w₁, hq, rfl⟩
      obtain ⟨hFy, hzO⟩ := hconst y hyw (hy2 ▸ mem_closedBall_zero_iff.1 w₁.2)
        (by rw [← hy2]; simp) t (by linarith) (by linarith)
      rw [hback] at hFy hzO
      refine (hiff (z, t) hzO).2 ?_
      rw [hFy, ← hy2]
      exact (hiff (w₁, 0) (hTO w₁ hq)).1 hq
  intro z
  have main : ∀ t : ℝ, |t| ≤ min (1 / 2) (min a (r / 2)) →
      ((z, t) ∈ h 1 '' T ↔ (z, (0 : ℝ)) ∈ T) := fun t ht => by
    rw [Homeomorph.image_eq_preimage_symm]
    show mapBack 1 (z, t) ∈ T ↔ _
    rw [key _ ht]
    exact iff_of_eq (congrArg (fun q : SlabModel => (q.1, (0 : ℝ)) ∈ T) (hΦΨ 1 (z, t)))
  exact ⟨main 0 (by simp [ha.le, (half_pos hr).le]), main⟩

end SkeinStructure.Guts

end
