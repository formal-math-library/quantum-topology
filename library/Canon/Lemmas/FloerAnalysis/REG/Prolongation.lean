/-
The system satisfied by a solution of a Cauchy-Riemann system together with its tangential
derivative.
-/
import Canon.Lemmas.FloerAnalysis.REG.BoundedDerivs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Prolongation of an edge family

If `u` solves `∂u/∂s + A (z, u) ∂u/∂t = B (z, u)` with `P u = 0` on the edge, then the pair of
`u` and `v = ∂u/∂t` solves a system of the same kind on the doubled space: the coefficient is
`A ⊕ A`, the edge condition `P ⊕ P`, and the right-hand side gains
`D B ((0, 1), v) - D A ((0, 1), v) v`.  Hence a bound on `v` turns an edge family into an edge
family of one derivative more, which is the induction step of the regularity theory.
-/

open Set Filter
open scoped ContDiff Topology

namespace FloerAnalysis

variable {ι E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {P : E →L[ℝ] W} {O : Set E} {a b R : ℝ}
  {A : ι → (ℝ × ℝ) × E → E →L[ℝ] E} {B : ι → (ℝ × ℝ) × E → E} {u v : ι → ℝ × ℝ → E}

/-- The coefficient `A ⊕ A` of the prolonged system. -/
def prolongedCoeff (A : ι → (ℝ × ℝ) × E → E →L[ℝ] E) (i : ι) (x : (ℝ × ℝ) × E × E) :
    E × E →L[ℝ] E × E :=
  (A i (x.1, x.2.1)).prodMap (A i (x.1, x.2.1))

/-- The right-hand side of the prolonged system: `B` and the terms of order zero in the derivative
in `t` of the equation, with derivatives of the coefficients taken within `S`. -/
noncomputable def prolongedInhom (S : Set ((ℝ × ℝ) × E)) (A : ι → (ℝ × ℝ) × E → E →L[ℝ] E)
    (B : ι → (ℝ × ℝ) × E → E) (i : ι) (x : (ℝ × ℝ) × E × E) : E × E :=
  (B i (x.1, x.2.1), fderivWithin ℝ (B i) S (x.1, x.2.1) ((0, 1), x.2.2) -
    fderivWithin ℝ (A i) S (x.1, x.2.1) ((0, 1), x.2.2) x.2.2)

/-- A map `g` that vanishes on the edge and is differentiable in `t` next to it, with a derivative
`c` that is continuous up to the edge, has `c = 0` on the edge. -/
theorem eq_zero_of_edge_eq_zero {g c : ℝ × ℝ → W} (ha : 0 < a) (hb : 0 < b)
    (hg : ContinuousOn g (closedRect a b)) (hc : ContinuousOn c (closedRect a b))
    (h0 : ∀ t ∈ Icc (-b) b, g (0, t) = 0)
    (hd : ∀ z ∈ openRect a b, HasDerivAt (fun t => g (z.1, t)) (c z) z.2) :
    ∀ t ∈ Icc (-b) b, c (0, t) = 0 := by
  have hopen : ∀ t ∈ Ioo (-b) b, c (0, t) = 0 := by
    intro t ht
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    have hmem : ((0 : ℝ), t) ∈ closedRect a b := ⟨⟨le_rfl, ha.le⟩, Ioo_subset_Icc_self ht⟩
    obtain ⟨δ, hδ, hcδ⟩ := Metric.continuousWithinAt_iff.1 (hc _ hmem) ε hε
    obtain ⟨h, hh, hhδ, hhb⟩ : ∃ h : ℝ, 0 < h ∧ h < δ ∧ t + h < b :=
      ⟨min δ (b - t) / 2, half_pos (lt_min hδ (sub_pos.2 ht.2)),
        (half_lt_self (lt_min hδ (sub_pos.2 ht.2))).trans_le (min_le_left _ _), by
          have := min_le_right δ (b - t)
          linarith [ht.2]⟩
    have hsub : ∀ r ∈ Icc t (t + h), r ∈ Ioo (-b) b := fun r hr =>
      ⟨ht.1.trans_le hr.1, hr.2.trans_lt hhb⟩
    have hest : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ‖g (s, t + h) - g (s, t) - h • c (0, t)‖ ≤ ε * h := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min ha hδ)] with s hs
      have hder : ∀ r ∈ Icc t (t + h), HasDerivWithinAt (fun r => g (s, r) - r • c (0, t))
          (c (s, r) - c (0, t)) (Icc t (t + h)) r := fun r hr => by
        have h1 := hd (s, r) ⟨⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩, hsub r hr⟩
        simpa using (h1.fun_sub ((hasDerivAt_id r).smul_const (c (0, t)))).hasDerivWithinAt
      have hbd : ∀ r ∈ Ico t (t + h), ‖c (s, r) - c (0, t)‖ ≤ ε := fun r hr => by
        have hr' := hsub r (Ico_subset_Icc_self hr)
        have hz : (s, r) ∈ closedRect a b :=
          ⟨⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩, Ioo_subset_Icc_self hr'⟩
        have hdist : dist (s, r) ((0 : ℝ), t) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨?_, ?_⟩
          · rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
            exact hs.2.trans_le (min_le_right _ _)
          · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]
            linarith [hr.2]
        exact (dist_eq_norm (c (s, r)) (c (0, t))).symm.trans_le (hcδ hz hdist).le
      have := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd (t + h)
        (right_mem_Icc.2 (by linarith))
      simp only [add_sub_cancel_left] at this
      refine le_trans (le_of_eq (congrArg norm ?_)) this
      rw [add_smul]
      abel
    have hlim : ∀ r ∈ Ioo (-b) b, Tendsto (fun s => g (s, r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro r hr
      rw [← h0 r (Ioo_subset_Icc_self hr)]
      refine (hg (0, r) ⟨⟨le_rfl, ha.le⟩, Ioo_subset_Icc_self hr⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨((Continuous.prodMk_left r).tendsto 0).mono_left
          nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [Ioo_mem_nhdsGT ha] with s hs
      exact ⟨⟨hs.1.le, hs.2.le⟩, Ioo_subset_Icc_self hr⟩
    have hle := le_of_tendsto (((hlim (t + h) (hsub _ (right_mem_Icc.2 (by linarith)))).sub
      (hlim t ht)).sub_const (h • c (0, t))).norm hest
    rw [sub_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hh,
      mul_comm ε h] at hle
    exact le_of_mul_le_mul_left hle hh
  intro t ht
  have hcont : ContinuousOn (fun t => c (0, t)) (Icc (-b) b) :=
    hc.comp (Continuous.prodMk_right (0 : ℝ)).continuousOn fun r hr => ⟨⟨le_rfl, ha.le⟩, hr⟩
  exact EqOn.of_subset_closure hopen hcont continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (by linarith : (-b : ℝ) ≠ b)]) ht

namespace IsEdgeFamily

/-- The prolonged coefficient and right-hand side have bounded derivatives. -/
theorem hasUniformDerivBounds_prolonged (h : IsEdgeFamily P O a b A B u) :
    HasUniformDerivBounds ⊤ (prolongedCoeff A) (closedRect a b ×ˢ O ×ˢ Metric.ball (0 : E) R) ∧
      HasUniformDerivBounds ⊤ (prolongedInhom (closedRect a b ×ˢ O) A B)
        (closedRect a b ×ˢ O ×ˢ Metric.ball (0 : E) R) := by
  set S := closedRect a b ×ˢ O with hSdef
  set S' := closedRect a b ×ˢ O ×ˢ Metric.ball (0 : E) R with hS'def
  have hS : UniqueDiffOn ℝ S := h.uniqueDiffOn
  have hS' : UniqueDiffOn ℝ S' :=
    uniqueDiffOn_closedRect_prod h.pos_left h.pos_right (h.isOpen_range.prod Metric.isOpen_ball)
  have hb : Bornology.IsBounded S' :=
    isCompact_closedRect.isBounded.prod (h.isBounded_range.prod Metric.isBounded_ball)
  let π : (ℝ × ℝ) × E × E →L[ℝ] (ℝ × ℝ) × E :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (E × E)).prod
      ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E × E)))
  let σ : (ℝ × ℝ) × E × E →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E × E))
  have hπ : ∀ _i : ι, MapsTo (fun x : (ℝ × ℝ) × E × E => π x) S' S :=
    fun _ x hx => ⟨hx.1, hx.2.1⟩
  have hπb : HasUniformDerivBounds ⊤ (fun _ : ι => (π : (ℝ × ℝ) × E × E → (ℝ × ℝ) × E)) S' :=
    .of_clm π hb hS'
  have hσb : HasUniformDerivBounds ⊤ (fun _ : ι => (σ : (ℝ × ℝ) × E × E → E)) S' :=
    .of_clm σ hb hS'
  have hdir : HasUniformDerivBounds ⊤
      (fun _ : ι => fun x : (ℝ × ℝ) × E × E => (((0 : ℝ), (1 : ℝ)), σ x)) S' :=
    (HasUniformDerivBounds.of_const (c := fun _ : ι => ((0 : ℝ), (1 : ℝ))) (C := 1)
      fun _ => by simp).prodMk hσb hS'
  have hA := h.coeff.comp hπb hS hS' hπ
  have hB := h.inhom.comp hπb hS hS' hπ
  have hdA := ((h.coeff.fderivWithin (m := ⊤) hS le_top).comp hπb hS hS' hπ).clm_apply hdir hS'
  have hdB := ((h.inhom.fderivWithin (m := ⊤) hS le_top).comp hπb hS hS' hπ).clm_apply hdir hS'
  exact ⟨((hA.prodMk hA hS').clm_comp (ContinuousLinearMap.prodMapL ℝ E E E E) hS').congr
      fun i x _ => by rfl,
    (hB.prodMk (hdB.sub (hdA.clm_apply hσb hS') hS') hS').congr fun i x _ => by rfl⟩

/-- The derivative in `t` of the equation of an edge family, at an interior point. -/
theorem dirDeriv_partialT_equation (h : IsEdgeFamily P O a b A B u) (i : ι) {z : ℝ × ℝ}
    (hz : z ∈ openRect a b) :
    dirDeriv (1, 0) (dirDeriv (0, 1) (u i)) z +
        A i (z, u i z) (dirDeriv (0, 1) (dirDeriv (0, 1) (u i)) z) =
      fderivWithin ℝ (B i) (closedRect a b ×ˢ O) (z, u i z) ((0, 1), dirDeriv (0, 1) (u i) z) -
        fderivWithin ℝ (A i) (closedRect a b ×ˢ O) (z, u i z) ((0, 1), dirDeriv (0, 1) (u i) z)
          (dirDeriv (0, 1) (u i) z) := by
  set e : ℝ × ℝ := (0, 1)
  have hu : ContDiffAt ℝ ∞ (u i) z :=
    (h.contDiffOn i).contDiffAt (isOpen_openRect.mem_nhds hz)
  have hu1 : DifferentiableAt ℝ (u i) z := hu.differentiableAt (by simp)
  have hd (e' : ℝ × ℝ) : DifferentiableAt ℝ (dirDeriv e' (u i)) z :=
    (contDiffAt_dirDeriv (m := 1) hu (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
  have hnhds : closedRect a b ×ˢ O ∈ 𝓝 (z, u i z) :=
    mem_of_superset ((isOpen_openRect.prod h.isOpen_range).mem_nhds
      ⟨hz, h.mapsTo i (openRect_subset_closedRect hz)⟩)
      (prod_mono openRect_subset_closedRect Subset.rfl)
  have hA : DifferentiableAt ℝ (A i) (z, u i z) :=
    ((h.coeff.1 i).differentiableOn (by simp)).differentiableAt hnhds
  have hB : DifferentiableAt ℝ (B i) (z, u i z) :=
    ((h.inhom.1 i).differentiableOn (by simp)).differentiableAt hnhds
  have hg : DifferentiableAt ℝ (fun q => (q, u i q)) z := differentiableAt_id.prodMk hu1
  have hdg : dirDeriv e (fun q => (q, u i q)) z = (e, dirDeriv e (u i) z) := by
    simp [dirDeriv, DifferentiableAt.fderiv_prodMk differentiableAt_fun_id hu1]
  have hAc : DifferentiableAt ℝ (fun q => A i (q, u i q)) z :=
    DifferentiableAt.fun_comp' (x := z) hA hg
  have heq : (fun q => dirDeriv (1, 0) (u i) q + A i (q, u i q) (dirDeriv e (u i) q))
      =ᶠ[𝓝 z] fun q => B i (q, u i q) :=
    mem_of_superset (isOpen_openRect.mem_nhds hz) fun q hq => h.equation i q hq
  have key := (dirDeriv_congr (e := e) heq).eq_of_nhds
  rw [dirDeriv_add (hd _) (hAc.clm_apply (hd e)), dirDeriv_clm_apply hAc (hd e),
    dirDeriv_comp (φ := A i) (f := fun q => (q, u i q)) hA hg,
    dirDeriv_comp (φ := B i) (f := fun q => (q, u i q)) hB hg, hdg,
    dirDeriv_comm (hu.of_le (WithTop.coe_le_coe.2 le_top))] at key
  rw [fderivWithin_of_mem_nhds hnhds, fderivWithin_of_mem_nhds hnhds, eq_sub_iff_add_eq]
  rw [← key]
  abel

/-- **Prolongation**: if the derivatives in `t` of an edge family extend continuously up to the
edge by `v`, with a bound independent of the index, then the pairs `(u, v)` form an edge family
for the prolonged system. -/
theorem prolong (h : IsEdgeFamily P O a b A B u)
    (hv : ∀ i, ContinuousOn (v i) (closedRect a b))
    (hv' : ∀ i, ∀ z ∈ openRect a b, v i z = dirDeriv (0, 1) (u i) z)
    (hR : ∀ i, ∀ z ∈ closedRect a b, ‖v i z‖ < R) :
    IsEdgeFamily (P.prodMap P) (O ×ˢ Metric.ball (0 : E) R) a b (prolongedCoeff A)
      (prolongedInhom (closedRect a b ×ˢ O) A B) (fun i z => (u i z, v i z)) := by
  have hbd := h.hasUniformDerivBounds_prolonged (R := R)
  have hvsmooth : ∀ i, ContDiffOn ℝ ∞ (v i) (openRect a b) := fun i =>
    (((h.contDiffOn i).fderiv_of_isOpen isOpen_openRect (m := ∞) le_rfl).clm_apply
      contDiffOn_const).congr fun z hz => hv' i z hz
  refine
    { pos_left := h.pos_left
      pos_right := h.pos_right
      isOpen_range := h.isOpen_range.prod Metric.isOpen_ball
      convex_range := h.convex_range.prod (convex_ball _ _)
      isBounded_range := h.isBounded_range.prod Metric.isBounded_ball
      coeff := hbd.1
      inhom := hbd.2
      sq_apply := fun i x hx w => Prod.ext (h.sq_apply i _ ⟨hx.1, hx.2.1⟩ w.1)
        (h.sq_apply i _ ⟨hx.1, hx.2.1⟩ w.2)
      injective_bound := ?_
      continuousOn := fun i => (h.continuousOn i).prodMk (hv i)
      mapsTo := fun i z hz => ⟨h.mapsTo i hz, mem_ball_zero_iff.2 (hR i z hz)⟩
      contDiffOn := fun i => (h.contDiffOn i).prodMk (hvsmooth i)
      equation := ?_
      boundary := ?_ }
  · obtain ⟨c, hc⟩ := h.injective_bound
    refine ⟨max c 0, fun i x hx w => ?_⟩
    set L := A i (x.1, x.2.1)
    have key : ∀ w₀ : E, ‖P w₀‖ ≤ ‖P.prodMap P w‖ →
        ‖P (L w₀)‖ ≤ ‖P.prodMap P (L.prodMap L w)‖ →
        ‖w₀‖ ≤ max c 0 * (‖P.prodMap P w‖ + ‖P.prodMap P (L.prodMap L w)‖) := fun w₀ h₁ h₂ =>
      (hc i _ ⟨hx.1, hx.2.1⟩ w₀).trans (mul_le_mul (le_max_left _ _) (add_le_add h₁ h₂)
        (by positivity) (le_max_right _ _))
    exact max_le (key w.1 (le_max_left _ _) (le_max_left _ _))
      (key w.2 (le_max_right _ _) (le_max_right _ _))
  · intro i z hz
    have hu1 : DifferentiableAt ℝ (u i) z :=
      ((h.contDiffOn i).contDiffAt (isOpen_openRect.mem_nhds hz)).differentiableAt (by simp)
    have hv1 : DifferentiableAt ℝ (v i) z :=
      ((hvsmooth i).contDiffAt (isOpen_openRect.mem_nhds hz)).differentiableAt (by simp)
    have hev : v i =ᶠ[𝓝 z] dirDeriv (0, 1) (u i) :=
      mem_of_superset (isOpen_openRect.mem_nhds hz) (hv' i)
    have hpair (e : ℝ × ℝ) : dirDeriv e (fun q => (u i q, v i q)) z =
        (dirDeriv e (u i) z, dirDeriv e (dirDeriv (0, 1) (u i)) z) := by
      rw [← (dirDeriv_congr hev).eq_of_nhds]
      simp [dirDeriv, DifferentiableAt.fderiv_prodMk hu1 hv1]
    have h2 := h.dirDeriv_partialT_equation i hz
    rw [← hv' i z hz] at h2
    simp only [hpair, prolongedCoeff, prolongedInhom, ContinuousLinearMap.coe_prodMap',
      Prod.map_apply, Prod.mk_add_mk]
    exact Prod.ext (h.equation i z hz) h2
  · intro i t ht
    refine Prod.ext (h.boundary i t ht) ?_
    refine eq_zero_of_edge_eq_zero (g := fun z => P (u i z)) (c := fun z => P (v i z))
      h.pos_left h.pos_right (P.continuous.comp_continuousOn (h.continuousOn i))
      (P.continuous.comp_continuousOn (hv i)) (h.boundary i) (fun z hz => ?_) t ht
    have h1 : DifferentiableAt ℝ (u i) z :=
      ((h.contDiffOn i).contDiffAt (isOpen_openRect.mem_nhds hz)).differentiableAt (by simp)
    have hline : HasDerivAt (fun r : ℝ => ((z.1, r) : ℝ × ℝ)) (0, 1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    rw [hv' i z hz]
    have hP : HasFDerivAt (fun q => P (u i q)) (P.comp (fderiv ℝ (u i) z)) (z.1, z.2) :=
      P.hasFDerivAt.comp z h1.hasFDerivAt
    exact hP.comp_hasDerivAt z.2 hline

end IsEdgeFamily

end FloerAnalysis
