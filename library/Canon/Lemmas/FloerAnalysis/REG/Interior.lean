/-
The doubled edge family of a family of solutions in the interior.
-/
import Canon.Lemmas.FloerAnalysis.REG.BoundedDerivs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Interior estimates by doubling

A solution `u` of `∂u/∂s + A (z, u) ∂u/∂t = B (z, u)` near a point `c` gives, with
`σ (s, t) = (-s, t)`, the pair of `u (c + z)` and `u (c + σ z)` on a half rectangle, which solves
the system with coefficient `A ⊕ -A` and is in the kernel of `(p, q) ↦ p - q` on the edge.  On a
small rectangle the two components are close, so this is an edge family, uniformly in `c`, and
the theory at the edge contains the interior one.
-/

open Set Filter
open scoped ContDiff Topology

namespace FloerAnalysis

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The reflection `(s, t) ↦ (-s, t)` of the plane. -/
noncomputable def flipS : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem flipS_apply (z : ℝ × ℝ) : flipS z = (-z.1, z.2) := rfl

theorem norm_flipS_apply (z : ℝ × ℝ) : ‖flipS z‖ = ‖z‖ := by
  simp [flipS_apply, Prod.norm_def]

/-- The coefficient of the doubled system at the centre `k.2`. -/
noncomputable def doubledCoeff (A : ι → (ℝ × ℝ) × E → E →L[ℝ] E)
    (k : ι × ℝ × ℝ) (x : (ℝ × ℝ) × E × E) : E × E →L[ℝ] E × E :=
  (A k.1 (k.2 + x.1, x.2.1)).prodMap (-A k.1 (k.2 + flipS x.1, x.2.2))

/-- The right-hand side of the doubled system at the centre `k.2`. -/
noncomputable def doubledInhom (B : ι → (ℝ × ℝ) × E → E)
    (k : ι × ℝ × ℝ) (x : (ℝ × ℝ) × E × E) : E × E :=
  (B k.1 (k.2 + x.1, x.2.1), -B k.1 (k.2 + flipS x.1, x.2.2))

/-- The doubled map at the centre `k.2`. -/
noncomputable def doubledMap (u : ι → ℝ × ℝ → E) (k : ι × ℝ × ℝ) (z : ℝ × ℝ) : E × E :=
  (u k.1 (k.2 + z), u k.1 (k.2 + flipS z))

/-- The derivative of a map moved by `c` and read through a linear map. -/
theorem hasFDerivAt_comp_translate {u : ℝ × ℝ → E} {c z : ℝ × ℝ} (σ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hu : DifferentiableAt ℝ u (c + σ z)) :
    HasFDerivAt (fun q => u (c + σ q)) ((fderiv ℝ u (c + σ z)).comp σ) z :=
  hu.hasFDerivAt.comp z (σ.hasFDerivAt.const_add c)

variable {O : Set E} {r r' L : ℝ} {A : ι → (ℝ × ℝ) × E → E →L[ℝ] E}
  {B : ι → (ℝ × ℝ) × E → E} {u : ι → ℝ × ℝ → E}

/-- Solutions on the square of radius `r`, with values in the convex set `O` and bounded
gradient, give on a small half rectangle one edge family over all centres in the square of radius
`r'`, with the same bound on the gradient. -/
theorem exists_isEdgeFamily_doubled (hO : IsOpen O) (hOc : Convex ℝ O)
    (hOb : Bornology.IsBounded O) (hr : r' < r) (hA : HasUniformDerivBounds ⊤ A (Metric.ball (0 : ℝ × ℝ) r ×ˢ O))
    (hB : HasUniformDerivBounds ⊤ B (Metric.ball (0 : ℝ × ℝ) r ×ˢ O))
    (hsq : ∀ i, ∀ x ∈ Metric.ball (0 : ℝ × ℝ) r ×ˢ O, ∀ v, A i x (A i x v) = -v)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) (Metric.ball 0 r))
    (hmaps : ∀ i, MapsTo (u i) (Metric.ball 0 r) O)
    (hL : ∀ i, ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, ‖fderiv ℝ (u i) z‖ ≤ L)
    (heq : ∀ i, ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r,
      dirDeriv (1, 0) (u i) z + A i (z, u i z) (dirDeriv (0, 1) (u i) z) = B i (z, u i z)) :
    ∃ ρ > 0, ∃ ε > 0,
      IsEdgeFamily (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)
        ({w : E × E | ‖w.1 - w.2‖ < ε} ∩ O ×ˢ O) ρ ρ
        (fun k : ι × Metric.closedBall (0 : ℝ × ℝ) r' => doubledCoeff A (k.1, k.2.1))
        (fun k => doubledInhom B (k.1, k.2.1)) (fun k => doubledMap u (k.1, k.2.1)) ∧
      ∀ (k : ι × Metric.closedBall (0 : ℝ × ℝ) r'), ∀ z ∈ openRect ρ ρ,
        ‖fderiv ℝ (doubledMap u (k.1, k.2.1)) z‖ ≤ L := by
  have hopen : IsOpen (Metric.ball (0 : ℝ × ℝ) r ×ˢ O) := Metric.isOpen_ball.prod hO
  obtain ⟨C₁, hC₁0, hC₁⟩ := hA.exists_norm_fderivWithin_le le_top hopen.uniqueDiffOn
  obtain ⟨M, hM0, hM⟩ := hA.exists_norm_le
  set ε := 1 / (2 * (M + 1) * (C₁ + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hμ : M * (C₁ * (2 * ε)) ≤ 1 := by
    have h1 : (M + 1) * (C₁ + 1) * (2 * ε) ≤ 1 := by
      rw [hεdef]
      field_simp
      exact le_refl _
    nlinarith
  obtain ⟨ρ, hρ, hρε, hρr, hρL⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ ε ∧ ρ + r' < r ∧ (|L| + 1) * ρ ≤ ε / 4 :=
    ⟨min (min ε ((r - r') / 2)) (ε / (4 * (|L| + 1))),
      lt_min (lt_min hε (half_pos (sub_pos.2 hr))) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _),
      lt_sub_iff_add_lt.1 (((min_le_left _ _).trans (min_le_right _ _)).trans_lt
        (half_lt_self (sub_pos.2 hr))),
      by
        calc (|L| + 1) * min (min ε ((r - r') / 2)) (ε / (4 * (|L| + 1)))
            ≤ (|L| + 1) * (ε / (4 * (|L| + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = ε / 4 := by field_simp⟩
  have hflip : ∀ {z : ℝ × ℝ}, z ∈ closedRect ρ ρ → ‖z‖ ≤ ρ ∧ ‖flipS z‖ ≤ ρ := fun {z} hz => by
    have : ‖z‖ ≤ ρ := max_le
      (abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩) (abs_le.2 ⟨hz.2.1, hz.2.2⟩)
    exact ⟨this, (norm_flipS_apply z).trans_le this⟩
  have hin : ∀ (c : Metric.closedBall (0 : ℝ × ℝ) r') (y : ℝ × ℝ), ‖y‖ ≤ ρ →
      c.1 + y ∈ Metric.ball (0 : ℝ × ℝ) r := fun c y hy => by
    rw [mem_ball_zero_iff]
    linarith [norm_add_le c.1 y, mem_closedBall_zero_iff.1 c.2]
  have hcen : ∀ c : Metric.closedBall (0 : ℝ × ℝ) r', c.1 ∈ Metric.ball (0 : ℝ × ℝ) r :=
    fun c => by simpa using hin c 0 (by simpa using hρ.le)
  have hstep : ∀ (k : ι × Metric.closedBall (0 : ℝ × ℝ) r') (y : ℝ × ℝ), ‖y‖ ≤ ρ →
      ‖u k.1 (k.2.1 + y) - u k.1 k.2.1‖ < ε / 2 := fun k y hy => by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x hx => ((hu k.1).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt
        (by simp)) (hL k.1) (convex_ball _ _) (hcen k.2) (hin k.2 y hy)
    rw [add_sub_cancel_left] at this
    calc _ ≤ L * ‖y‖ := this
      _ ≤ (|L| + 1) * ρ := mul_le_mul (by linarith [le_abs_self L]) hy (norm_nonneg _)
          (by positivity)
      _ < ε / 2 := by linarith
  have hdiff : ∀ (k : ι × Metric.closedBall (0 : ℝ × ℝ) r') (y : ℝ × ℝ), ‖y‖ ≤ ρ →
      DifferentiableAt ℝ (u k.1) (k.2.1 + y) := fun k y hy =>
    ((hu k.1).contDiffAt (Metric.isOpen_ball.mem_nhds (hin k.2 y hy))).differentiableAt
      (by simp)
  have hderiv : ∀ (k : ι × Metric.closedBall (0 : ℝ × ℝ) r'), ∀ z ∈ openRect ρ ρ,
      HasFDerivAt (doubledMap u (k.1, k.2.1))
        ((fderiv ℝ (u k.1) (k.2.1 + z)).prod
          ((fderiv ℝ (u k.1) (k.2.1 + flipS z)).comp flipS)) z := fun k z hz => by
    have h := hflip (openRect_subset_closedRect hz)
    have h1 := hasFDerivAt_comp_translate (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (z := z)
      (c := k.2.1) (hdiff k z h.1)
    have h2 := hasFDerivAt_comp_translate flipS (z := z) (c := k.2.1) (hdiff k _ h.2)
    exact HasFDerivAt.prodMk (by simpa using h1) h2
  refine ⟨ρ, hρ, ε, hε, ?_, fun k z hz => ?_⟩
  · set O' := {w : E × E | ‖w.1 - w.2‖ < ε} ∩ O ×ˢ O with hO'def
    set S' := closedRect ρ ρ ×ˢ O' with hS'def
    set S := Metric.ball (0 : ℝ × ℝ) r ×ˢ O with hSdef
    have hO' : IsOpen O' := (isOpen_lt (by fun_prop) continuous_const).inter (hO.prod hO)
    have hO'c : Convex ℝ O' := by
      refine Convex.inter ?_ (hOc.prod hOc)
      intro w hw w' hw' p q hp hq hpq
      have := convex_ball (0 : E) ε (mem_ball_zero_iff.2 hw) (mem_ball_zero_iff.2 hw') hp hq hpq
      rw [mem_ball_zero_iff] at this
      refine lt_of_eq_of_lt (congrArg norm ?_) this
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_sub]
      abel
    have hO'b : Bornology.IsBounded O' := (hOb.prod hOb).subset inter_subset_right
    have hS' : UniqueDiffOn ℝ S' := uniqueDiffOn_closedRect_prod hρ hρ hO'
    have hS'b : Bornology.IsBounded S' :=
      isCompact_closedRect.isBounded.prod hO'b
    let π₁ : (ℝ × ℝ) × E × E →L[ℝ] (ℝ × ℝ) × E :=
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap (ContinuousLinearMap.fst ℝ E E)
    let π₂ : (ℝ × ℝ) × E × E →L[ℝ] (ℝ × ℝ) × E :=
      flipS.prodMap (ContinuousLinearMap.snd ℝ E E)
    have hbase : HasUniformDerivBounds ⊤
        (fun k : ι × Metric.closedBall (0 : ℝ × ℝ) r' => fun _ : (ℝ × ℝ) × E × E =>
          (k.2.1, (0 : E))) S' :=
      .of_const (C := max r' 0) fun k => max_le_max (mem_closedBall_zero_iff.1 k.2.2)
        norm_zero.le
    have hπ₁ := hbase.add (.of_clm π₁ hS'b hS') hS'
    have hπ₂ := hbase.add (.of_clm π₂ hS'b hS') hS'
    have hm₁ : ∀ k : ι × Metric.closedBall (0 : ℝ × ℝ) r',
        MapsTo (fun x => (k.2.1, (0 : E)) + π₁ x) S' S := fun k x hx =>
      ⟨hin k.2 x.1 (hflip hx.1).1, by simpa [π₁] using hx.2.2.1⟩
    have hm₂ : ∀ k : ι × Metric.closedBall (0 : ℝ × ℝ) r',
        MapsTo (fun x => (k.2.1, (0 : E)) + π₂ x) S' S := fun k x hx =>
      ⟨hin k.2 _ (hflip hx.1).2, by simpa [π₂] using hx.2.2.2⟩
    have hA₁ := (hA.comp_index Prod.fst).comp hπ₁ hopen.uniqueDiffOn hS' hm₁
    have hA₂ := (hA.comp_index Prod.fst).comp hπ₂ hopen.uniqueDiffOn hS' hm₂
    have hB₁ := (hB.comp_index Prod.fst).comp hπ₁ hopen.uniqueDiffOn hS' hm₁
    have hB₂ := (hB.comp_index Prod.fst).comp hπ₂ hopen.uniqueDiffOn hS' hm₂
    refine
      { pos_left := hρ
        pos_right := hρ
        isOpen_range := hO'
        convex_range := hO'c
        isBounded_range := hO'b
        coeff := ((hA₁.prodMk (hA₂.neg hS') hS').clm_comp
          (ContinuousLinearMap.prodMapL ℝ E E E E) hS').congr fun k x _ => by
            simp [doubledCoeff, π₁, π₂, Prod.map_def]
        inhom := (hB₁.prodMk (hB₂.neg hS') hS').congr fun k x _ => by
          simp [doubledInhom, π₁, π₂, Prod.map_def]
        sq_apply := fun k x hx w => ?_
        injective_bound := ⟨1 + M, fun k x hx w => ?_⟩
        continuousOn := fun k => ?_
        mapsTo := fun k z hz => ⟨lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ _ _)
          ((add_lt_add (hstep k z (hflip hz).1) ((norm_sub_rev _ _).trans_lt
            (hstep k _ (hflip hz).2))).trans_eq (add_halves ε)),
          hmaps k.1 (hin k.2 z (hflip hz).1), hmaps k.1 (hin k.2 _ (hflip hz).2)⟩
        contDiffOn := fun k => ?_
        equation := fun k z hz => ?_
        boundary := fun k t _ => ?_ }
    · have h1 : A k.1 (k.2.1 + x.1, x.2.1) (A k.1 (k.2.1 + x.1, x.2.1) w.1) = -w.1 :=
        hsq k.1 _ ⟨hin k.2 x.1 (hflip hx.1).1, hx.2.2.1⟩ w.1
      have h2 : A k.1 (k.2.1 + flipS x.1, x.2.2) (A k.1 (k.2.1 + flipS x.1, x.2.2) w.2) = -w.2 :=
        hsq k.1 _ ⟨hin k.2 _ (hflip hx.1).2, hx.2.2.2⟩ w.2
      refine Prod.ext h1 ?_
      simpa [doubledCoeff] using h2
    · set A₁ := A k.1 (k.2.1 + x.1, x.2.1) with hA₁def
      set A₂ := A k.1 (k.2.1 + flipS x.1, x.2.2) with hA₂def
      have hx₁ : (k.2.1 + x.1, x.2.1) ∈ S := ⟨hin k.2 x.1 (hflip hx.1).1, hx.2.2.1⟩
      have hx₂ : (k.2.1 + flipS x.1, x.2.2) ∈ S := ⟨hin k.2 _ (hflip hx.1).2, hx.2.2.2⟩
      have hdist : ‖A₂ - A₁‖ ≤ C₁ * (2 * ε) := by
        refine (((convex_ball _ _).prod hOc).norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ)
          ((hA.1 k.1).differentiableOn (by simp)) (hC₁ k.1) hx₁ hx₂).trans
          (mul_le_mul_of_nonneg_left ?_ hC₁0)
        have h1 := hflip hx.1
        have h2 : ‖x.2.2 - x.2.1‖ < ε := (norm_sub_rev _ _).trans_lt hx.2.1
        simp only [Prod.mk_sub_mk, add_sub_add_left_eq_sub]
        exact max_le ((norm_sub_le _ _).trans (by linarith [h1.1, h1.2])) (by linarith)
      have hA₁n : ‖A₁‖ ≤ M := hM _ _ hx₁
      set d := w.1 - w.2 with hd
      have hsum : w.1 + w.2 = -A₁ ((A₁ w.1 + A₂ w.2) - (A₂ - A₁) w.2) := by
        rw [sub_apply, show A₁ w.1 + A₂ w.2 - (A₂ w.2 - A₁ w.2) = A₁ (w.1 + w.2) by
          rw [map_add]; abel, hsq k.1 _ hx₁, neg_neg]
      set N := ‖w‖ with hN
      have hw1 : ‖w.1‖ ≤ N := le_max_left _ _
      have hw2 : ‖w.2‖ ≤ N := le_max_right _ _
      have hsb : ‖w.1 + w.2‖ ≤ M * ‖A₁ w.1 + A₂ w.2‖ + N := by
        rw [hsum, norm_neg]
        refine (A₁.le_of_opNorm_le hA₁n _).trans ?_
        refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl
          (((A₂ - A₁).le_of_opNorm_le hdist _).trans
            (mul_le_mul_of_nonneg_left hw2 (by positivity))))) hM0).trans ?_
        rw [mul_add, ← mul_assoc]
        nlinarith [norm_nonneg w]
      have hboth : 2 * N ≤ ‖d‖ + ‖w.1 + w.2‖ := by
        have h1 : ‖(2 : ℝ) • w.1‖ ≤ ‖d‖ + ‖w.1 + w.2‖ := by
          refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le d (w.1 + w.2))
          rw [hd, two_smul]; abel
        have h2 : ‖(2 : ℝ) • w.2‖ ≤ ‖d‖ + ‖w.1 + w.2‖ := by
          refine le_trans (le_of_eq (congrArg norm ?_))
            ((norm_sub_le (w.1 + w.2) d).trans_eq (add_comm _ _))
          rw [hd, two_smul]; abel
        rw [norm_smul, Real.norm_eq_abs, abs_two] at h1 h2
        rcases max_choice ‖w.1‖ ‖w.2‖ with hc | hc <;> rw [hN, Prod.norm_def, hc] <;> assumption
      have hP₁ : (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E) w = d := by
        simp [hd]
      have hP₂ : (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)
          (doubledCoeff A (k.1, k.2.1) x w) = A₁ w.1 + A₂ w.2 := by
        simp [doubledCoeff, hA₁def, hA₂def]
      rw [hP₁, hP₂]
      nlinarith [norm_nonneg d, norm_nonneg (A₁ w.1 + A₂ w.2)]
    · have h : MapsTo (fun z => k.2.1 + z) (closedRect ρ ρ) (Metric.ball 0 r) := fun z hz =>
        hin k.2 z (hflip hz).1
      have h' : MapsTo (fun z => k.2.1 + flipS z) (closedRect ρ ρ) (Metric.ball 0 r) :=
        fun z hz => hin k.2 _ (hflip hz).2
      exact ((hu k.1).continuousOn.comp (by fun_prop) h).prodMk
        ((hu k.1).continuousOn.comp (by fun_prop) h')
    · have h : MapsTo (fun z => k.2.1 + z) (openRect ρ ρ) (Metric.ball 0 r) := fun z hz =>
        hin k.2 z (hflip (openRect_subset_closedRect hz)).1
      have h' : MapsTo (fun z => k.2.1 + flipS z) (openRect ρ ρ) (Metric.ball 0 r) :=
        fun z hz => hin k.2 _ (hflip (openRect_subset_closedRect hz)).2
      exact ((hu k.1).comp (contDiff_const.add contDiff_id).contDiffOn h).prodMk
        ((hu k.1).comp (contDiff_const.add flipS.contDiff).contDiffOn h')
    · have hh := hflip (openRect_subset_closedRect hz)
      have h1 := heq k.1 _ (hin k.2 z hh.1)
      have h2 := heq k.1 _ (hin k.2 _ hh.2)
      have hf1 : flipS ((1, 0) : ℝ × ℝ) = -(1, 0) := by simp [flipS_apply]
      have hf2 : flipS ((0, 1) : ℝ × ℝ) = (0, 1) := by simp [flipS_apply]
      simp only [dirDeriv] at h1 h2 ⊢
      rw [(hderiv k z hz).fderiv]
      simp only [doubledCoeff, doubledInhom, doubledMap, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
        Prod.mk_add_mk, neg_apply, hf1, hf2, map_neg]
      rw [← neg_add, h1, h2]
    · simp [doubledMap, flipS_apply]
  · rw [(hderiv k z hz).fderiv]
    have hh := hflip (openRect_subset_closedRect hz)
    have hLp : 0 ≤ L := (norm_nonneg _).trans (hL k.1 _ (hcen k.2))
    refine ContinuousLinearMap.opNorm_le_bound _ hLp fun y => ?_
    refine max_le ((fderiv ℝ (u k.1) _).le_of_opNorm_le (hL k.1 _ (hin k.2 z hh.1)) y) ?_
    rw [← norm_flipS_apply y]
    exact (fderiv ℝ (u k.1) _).le_of_opNorm_le (hL k.1 _ (hin k.2 _ hh.2)) (flipS y)

end FloerAnalysis
