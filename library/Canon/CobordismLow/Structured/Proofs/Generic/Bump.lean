import Canon.CobordismLow.Structured.Proofs.Generic.SmallMove

/-!
# Universal small moves over a window

Given a family of bordisms, a window inside its box and a space of smooth perturbations with
parameters in `ℝ^K`, there is one move over the parameters of the family times `ℝ^K`: cut off to a
compact part of the box, it is the perturbation itself near all points of the members that it
brings into the window, and it keeps the family submersive over the intervals.  It does nothing
over times outside a compact part of the box.

## Main results

* `CobordismLow.Generic.exists_bumpMove`.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.Generic

open DimensionOne (pullFamily)

variable {n m N K : ℕ} {k : Fin n → ℕ} {b : SimplexCategory}

/-- The numbers that cut a perturbation off: ends and steepness of both walls in each direction,
and the parameter of the perturbation. -/
abbrev CutParams (n K : ℕ) : Type :=
  (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin K → ℝ)

/-- Some positive number lies below finitely many positive continuous functions on a simplex. -/
theorem exists_pos_le {l : ℕ} {f : Fin n → TopologicalSimplex l → ℝ} (hf : ∀ i, Continuous (f i))
    (hpos : ∀ i s, 0 < f i s) : ∃ δ > 0, ∀ i s, δ ≤ f i s := by
  have h : ∀ i, ∃ δ > 0, ∀ s, δ ≤ f i s := fun i => by
    obtain ⟨s₀, -, hs₀⟩ := isCompact_univ.exists_isMinOn
      ⟨stdSimplex.vertex (S := ℝ) (0 : Fin (l + 1)), trivial⟩ (hf i).continuousOn
    exact ⟨_, hpos i s₀, fun s => hs₀ (mem_univ s)⟩
  choose δ hδ hle using h
  rcases isEmpty_or_nonempty (Fin n) with he | he
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · exact ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun i _ => hδ i,
      fun i s => (Finset.inf'_le _ (Finset.mem_univ i)).trans (hle i s)⟩

/-- The points between continuous bounds over a compact space form a compact set. -/
theorem isCompact_setOf_between {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {a b : Fin n → S → ℝ} (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i)) :
    IsCompact {q : (Fin n → ℝ) × S | ∀ i, a i q.2 ≤ q.1 i ∧ q.1 i ≤ b i q.2} := by
  choose A hA using fun i => (isCompact_range (ha i)).bddBelow
  choose B hB using fun i => (isCompact_range (hb i)).bddAbove
  refine ((isCompact_Icc (a := A) (b := B)).prod isCompact_univ).of_isClosed_subset ?_
    fun q hq => ⟨⟨fun i => (hA i ⟨q.2, rfl⟩).trans (hq i).1,
      fun i => (hq i).2.trans (hB i ⟨q.2, rfl⟩)⟩, trivial⟩
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i =>
    (isClosed_le ((ha i).comp continuous_snd) ((continuous_apply i).comp continuous_fst)).inter
      (isClosed_le ((continuous_apply i).comp continuous_fst) ((hb i).comp continuous_snd))

/-- A linear space of smooth perturbations has a cut-off: the perturbation itself near the origin
within the inner walls, nothing outside the outer walls. -/
theorem exists_cutPerturbation {S : Type*} [TopologicalSpace S]
    (ev : (Fin K → ℝ) →ₗ[ℝ] ((Fin N → ℝ) × (Fin n → ℝ)) → ((Fin N → ℝ) × (Fin n → ℝ)))
    (hev : ContDiff ℝ ∞ fun z : (Fin K → ℝ) × ((Fin N → ℝ) × (Fin n → ℝ)) => ev z.1 z.2)
    {R : ℝ} (hR : 0 ≤ R) {a b g h : Fin n → S → ℝ} (ha : ∀ i, Continuous (a i))
    (hb : ∀ i, Continuous (b i)) (hg : ∀ i, Continuous (g i)) (hh : ∀ i, Continuous (h i))
    (hg₀ : ∀ i s, 0 < g i s) (hh₀ : ∀ i s, 0 < h i s) :
    ∃ raw : ((Fin N → ℝ) × (Fin n → ℝ)) × (S × (Fin K → ℝ)) → (Fin N → ℝ) × (Fin n → ℝ),
      IsSmoothAlongFibres raw univ ∧
      (∀ (t : ℝ) x s c, raw (x, (s, t • c)) = t • raw (x, (s, c))) ∧
      (∀ x s c, ¬(‖x.1‖ ≤ R + 2 ∧ ∀ i, a i s ≤ x.2 i ∧ x.2 i ≤ b i s) → raw (x, (s, c)) = 0) ∧
      ∀ x s c, ‖x.1‖ ≤ R + 1 → (∀ i, a i s + g i s ≤ x.2 i ∧ x.2 i ≤ b i s - h i s) →
        raw (x, (s, c)) = ev c x := by
  let bump : ContDiffBump (0 : Fin N → ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let cut : ((Fin N → ℝ) × (Fin n → ℝ)) × CutParams n K → ℝ := fun z => bump z.1.1 *
    ∏ i, Real.smoothTransition ((z.1.2 i - z.2.1 i) * z.2.2.1 i) *
      Real.smoothTransition ((z.2.2.2.1 i - z.1.2 i) * z.2.2.2.2.1 i)
  let φ : S × (Fin K → ℝ) → CutParams n K := fun p =>
    (fun i => a i p.1, fun i => (g i p.1)⁻¹, fun i => b i p.1, fun i => (h i p.1)⁻¹, p.2)
  have hφ : Continuous φ := by
    refine (continuous_pi fun i => ?_).prodMk ((continuous_pi fun i => ?_).prodMk
      ((continuous_pi fun i => ?_).prodMk ((continuous_pi fun i => ?_).prodMk continuous_snd)))
    · exact (ha i).comp continuous_fst
    · exact ((hg i).inv₀ fun s => (hg₀ i s).ne').comp continuous_fst
    · exact (hb i).comp continuous_fst
    · exact ((hh i).inv₀ fun s => (hh₀ i s).ne').comp continuous_fst
  have hcut : ContDiff ℝ ∞ cut := by
    refine ((bump.contDiff).comp (contDiff_fst.comp contDiff_fst)).mul
      (contDiff_prod fun i _ => ?_)
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  refine ⟨fun q => cut (q.1, φ q.2) • ev q.2.2 q.1, ?_, fun t x s c => ?_,
    fun x s c hx => ?_, fun x s c hx₁ hx₂ => ?_⟩
  · exact IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : ((Fin N → ℝ) × (Fin n → ℝ)) × CutParams n K => cut z • ev z.2.2.2.2.2 z.1)
      (hcut.smul (hev.comp
        (f := fun z : ((Fin N → ℝ) × (Fin n → ℝ)) × CutParams n K => (z.2.2.2.2.2, z.1))
        (by fun_prop)))
      hφ univ
  · show cut (x, φ (s, c)) • ev (t • c) x = t • (cut (x, φ (s, c)) • ev c x)
    rw [map_smul, Pi.smul_apply, smul_comm]
  · refine smul_eq_zero_of_left ?_ _
    by_cases hu : ‖x.1‖ ≤ R + 2
    · obtain ⟨i, hi⟩ := not_forall.1 fun h => hx ⟨hu, h⟩
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      rcases not_and_or.1 hi with hi | hi
      · refine mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_le.1 hi).le)
          (inv_nonneg.2 (hg₀ i s).le)
      · refine mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos ?_)
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_le.1 hi).le)
          (inv_nonneg.2 (hh₀ i s).le)
    · exact mul_eq_zero_of_left (bump.zero_of_le_dist (by
        rw [dist_zero_right]; exact (not_le.1 hu).le)) _
  · have h1 : cut (x, φ (s, c)) = 1 := by
      simp only [cut]
      rw [bump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx₁), one_mul]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
      · show 1 ≤ (b i s - x.2 i) * (h i s)⁻¹
        rw [← div_eq_mul_inv, one_le_div (hh₀ i s)]
        linarith [(hx₂ i).2]
      · show 1 ≤ (x.2 i - a i s) * (g i s)⁻¹
        rw [← div_eq_mul_inv, one_le_div (hg₀ i s)]
        linarith [(hx₂ i).1]
    show cut (x, φ (s, c)) • ev c x = _
    rw [h1, one_smul]

/-- Maps smooth along fibres which are homogeneous in a parameter and vanish outside a compact
set are bounded, with their derivatives along fibres, by a multiple of the parameter. -/
theorem exists_bound_of_homogeneous {E F S P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace S] [T2Space S]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P] {raw : E × (S × P) → F}
    (hraw : IsSmoothAlongFibres raw univ) {T : Set (E × S)} (hT : IsCompact T)
    (hzero : ∀ x s c, (x, s) ∉ T → raw (x, (s, c)) = 0)
    (hhom : ∀ (t : ℝ) x s c, raw (x, (s, t • c)) = t • raw (x, (s, c))) :
    ∃ C, 0 < C ∧ ∀ x s c, ‖c‖ ≤ 1 →
      ‖raw (x, (s, c))‖ ≤ C * ‖c‖ ∧ ‖fibreDeriv raw (x, (s, c))‖ ≤ C * ‖c‖ := by
  let m : (E × S) × P → E × (S × P) := fun z => (z.1.1, (z.1.2, z.2))
  have hTk : IsCompact (m '' (T ×ˢ Metric.closedBall 0 1)) :=
    (hT.prod (isCompact_closedBall _ _)).image (by fun_prop)
  obtain ⟨C₁, hC₁⟩ :=
    (hTk.image (continuousOn_univ.1 hraw.continuousOn)).isBounded.exists_norm_le
  obtain ⟨C₂, hC₂⟩ := (hTk.image
    (continuousOn_univ.1 (hraw.fibreDeriv isOpen_univ).continuousOn)).isBounded.exists_norm_le
  let C := max (max C₁ C₂) 1
  have hC : ∀ x s c, ‖c‖ ≤ 1 →
      ‖raw (x, (s, c))‖ ≤ C ∧ ‖fibreDeriv raw (x, (s, c))‖ ≤ C := fun x s c hc => by
    by_cases hx : (x, s) ∈ T
    · have hm : (x, (s, c)) ∈ m '' (T ×ˢ Metric.closedBall 0 1) :=
        ⟨((x, s), c), ⟨hx, mem_closedBall_zero_iff.2 hc⟩, rfl⟩
      exact ⟨(hC₁ _ ⟨_, hm, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (hC₂ _ ⟨_, hm, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    · have h : (fun y => raw (y, (s, c))) =ᶠ[𝓝 x] fun _ => 0 :=
        ((hT.isClosed.preimage (Continuous.prodMk_left s)).isOpen_compl.eventually_mem hx).mono
          fun y hy => hzero y s c hy
      have hd : fibreDeriv raw (x, (s, c)) = 0 := by
        show fderiv ℝ (fun y => raw (y, (s, c))) x = 0
        rw [h.fderiv_eq]
        exact fderiv_const_apply 0
      rw [hzero x s c hx, hd, norm_zero, norm_zero]
      exact ⟨by positivity, by positivity⟩
  refine ⟨C, lt_max_of_lt_right one_pos, fun x s c hc => ?_⟩
  by_cases h0 : c = 0
  · subst h0
    have h : (fun y => raw (y, (s, (0 : P)))) = fun _ => 0 :=
      funext fun y => by simpa using hhom 0 y s 0
    have hd : fibreDeriv raw (x, (s, (0 : P))) = 0 := by
      show fderiv ℝ (fun y => raw (y, (s, (0 : P)))) x = 0
      rw [h]
      exact fderiv_const_apply 0
    rw [show raw (x, (s, (0 : P))) = 0 from congrFun h x, hd]
    simp
  · have hn := norm_pos_iff.2 h0
    have e : c = ‖c‖ • (‖c‖⁻¹ • c) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    obtain ⟨h₁, h₂⟩ := hC x s (‖c‖⁻¹ • c) (le_of_eq (norm_smul_inv_norm h0))
    have hd : fibreDeriv raw (x, (s, c)) = ‖c‖ • fibreDeriv raw (x, (s, ‖c‖⁻¹ • c)) := by
      show fderiv ℝ (fun y => raw (y, (s, c))) x =
        ‖c‖ • fderiv ℝ (fun y => raw (y, (s, ‖c‖⁻¹ • c))) x
      conv_lhs => rw [e]
      rw [show (fun y => raw (y, (s, ‖c‖ • ‖c‖⁻¹ • c))) =
        ‖c‖ • fun y => raw (y, (s, ‖c‖⁻¹ • c)) from funext fun y => hhom _ y s _]
      exact fderiv_const_smul ((hraw.1 (x, (s, ‖c‖⁻¹ • c)) trivial).differentiableAt (by simp)) _
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [e, hhom, norm_smul, norm_norm]
      rw [mul_comm C]
      gcongr
    · rw [hd, norm_smul, norm_norm, mul_comm C]
      gcongr

/-- A continuous retraction of a normed space onto a closed ball. -/
theorem exists_clamp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ε : ℝ} (hε : 0 < ε) :
    ∃ f : P → P, Continuous f ∧ (∀ c, ‖f c‖ ≤ ε) ∧ ∀ c, ‖c‖ ≤ ε → f c = c := by
  refine ⟨fun c => (ε / max ε ‖c‖) • c, (continuous_const.div (continuous_const.max continuous_norm)
    fun c => (hε.trans_le (le_max_left _ _)).ne').smul continuous_id, fun c => ?_,
    fun c hc => by simp [max_eq_left hc, hε.ne']⟩
  have hm : 0 < max ε ‖c‖ := hε.trans_le (le_max_left _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε hm), div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le

/-- The heights of a family of bordisms are bounded in the first coordinates of a chart. -/
theorem exists_norm_le_of_mem_total (σ : BordismFamily n m k b.len) :
    ∃ R, 0 ≤ R ∧ ∀ (x : (Fin N → ℝ) × (Fin n → ℝ)) (s : TopologicalSimplex b.len),
      inclPoint N (x, s) ∈ σ.total → ‖x.1‖ ≤ R := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1
    (show Bornology.IsBounded ((fun p : ((Fin N → ℝ) × (Fin n → ℝ)) ×
        TopologicalSimplex b.len => p.1.1) '' (inclPoint N ⁻¹' σ.total)) by
      refine Bornology.forall_isBounded_image_eval_iff.1 fun j => ?_
      refine (Bornology.forall_isBounded_image_eval_iff.2
        σ.isBordismFamily_total.bounded (j : ℕ)).subset ?_
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, hq, rfl⟩, by simp [inclPoint]⟩)
  exact ⟨max R 0, le_max_right _ _, fun x s hx =>
    (hR _ ⟨(x, s), hx, rfl⟩).trans (le_max_left _ _)⟩

/-- The points with bounded first coordinates over a compact set of times form a compact set. -/
theorem isCompact_setOf_norm_le_and_mem {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] (R : ℝ) {Kt : Set ((Fin n → ℝ) × S)} (hKt : IsCompact Kt) :
    IsCompact {q : ((Fin N → ℝ) × (Fin n → ℝ)) × S | ‖q.1.1‖ ≤ R ∧ (q.1.2, q.2) ∈ Kt} := by
  refine ((((isCompact_closedBall (0 : Fin N → ℝ) R).prod
    (hKt.image continuous_fst)).prod isCompact_univ)).of_isClosed_subset ?_ fun q hq =>
      ⟨⟨mem_closedBall_zero_iff.2 hq.1, ⟨(q.1.2, q.2), hq.2, rfl⟩⟩, trivial⟩
  exact (isClosed_le (continuous_fst.comp continuous_fst).norm continuous_const).inter
    (hKt.isClosed.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

/-- Some positive number is at most one, and its multiple by a positive number is small. -/
theorem exists_small_radius {C ε₀ δ : ℝ} (hC : 0 < C) (hε₀ : 0 < ε₀) (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ C * ε ≤ ε₀ ∧ C * ε < δ := by
  refine ⟨min (min 1 (ε₀ / C)) (δ / (2 * C)), by positivity,
    (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
  · rw [mul_comm, ← le_div_iff₀ hC]
    exact (min_le_left _ _).trans (min_le_right _ _)
  · have h := min_le_right (min 1 (ε₀ / C)) (δ / (2 * C))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith

/-- **The universal move.** -/
theorem exists_bumpMove (σ : BordismFamily n m k b.len) (hN : IsChartBound σ N)
    (ev : (Fin K → ℝ) →ₗ[ℝ] ((Fin N → ℝ) × (Fin n → ℝ)) → ((Fin N → ℝ) × (Fin n → ℝ)))
    (hev : ContDiff ℝ ∞ fun z : (Fin K → ℝ) × ((Fin N → ℝ) × (Fin n → ℝ)) => ev z.1 z.2)
    (lo hi : C(TopologicalSimplex b.len, Fin n → ℝ))
    (hlo : ∀ s i, (σ.intervals i).lo 0 s < lo s i)
    (hhi : ∀ s i, hi s i < (σ.intervals i).hi (Fin.last _) s) :
    ∃ ε > 0, ∃ F : Move n N (TopologicalSimplex b.len × (Fin K → ℝ)),
      (∀ x s, F.change (x, (s, 0)) = 0) ∧
      (∀ (a : SimplexCategory)
        (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × (Fin K → ℝ))),
        (F.pull w).Fits (pullFamily ((ContinuousMap.mk Prod.fst continuous_fst).comp w) σ)) ∧
      (∀ (s : TopologicalSimplex b.len) (c : Fin K → ℝ) (x : ((Fin N → ℝ) × (Fin n → ℝ))),
        ‖c‖ ≤ ε → inclPoint N (x, s) ∈ σ.total → (x + F.change (x, (s, c))).2 ∈ Icc (lo s) (hi s) →
          ∀ᶠ y in 𝓝 x, F.change (y, (s, c)) = ev c y) ∧
      ∃ Kt, IsCompact Kt ∧ Kt ⊆ σ.intervals.box ∧
        ∀ x s c, (x.2, s) ∉ Kt → F.change (x, (s, c)) = 0 := by
  obtain ⟨R, hR₀, hR⟩ := exists_norm_le_of_mem_total (N := N) σ
  -- the window inside the box
  let B₀ : Fin n → TopologicalSimplex b.len → ℝ := fun i s => (σ.intervals i).lo 0 s
  let B₁ : Fin n → TopologicalSimplex b.len → ℝ :=
    fun i s => (σ.intervals i).hi (Fin.last _) s
  let gL : Fin n → TopologicalSimplex b.len → ℝ := fun i s => (lo s i - B₀ i s) / 3
  let gR : Fin n → TopologicalSimplex b.len → ℝ := fun i s => (B₁ i s - hi s i) / 3
  have hgL : ∀ i, Continuous (gL i) := fun i => by
    have : Continuous (B₀ i) := (σ.intervals i).continuous_lo 0
    fun_prop
  have hgR : ∀ i, Continuous (gR i) := fun i => by
    have : Continuous (B₁ i) := (σ.intervals i).continuous_hi _
    fun_prop
  have gLpos : ∀ i s, 0 < gL i s := fun i s => div_pos (sub_pos.2 (hlo s i)) three_pos
  have gRpos : ∀ i s, 0 < gR i s := fun i s => div_pos (sub_pos.2 (hhi s i)) three_pos
  obtain ⟨δ₁, hδ₁, hδL⟩ := exists_pos_le hgL gLpos
  obtain ⟨δ₂, hδ₂, hδR⟩ := exists_pos_le hgR gRpos
  have ha : ∀ i, Continuous fun s => B₀ i s + gL i s := fun i =>
    ((σ.intervals i).continuous_lo 0).add (hgL i)
  have hb : ∀ i, Continuous fun s => B₁ i s - gR i s := fun i =>
    ((σ.intervals i).continuous_hi _).sub (hgR i)
  obtain ⟨raw, hraw, hhom, hzero, hone⟩ :=
    exists_cutPerturbation ev hev hR₀ ha hb hgL hgR gLpos gRpos
  -- outside a compact part of the box nothing moves
  let Kt : Set ((Fin n → ℝ) × TopologicalSimplex b.len) :=
    {q | ∀ i, B₀ i q.2 + gL i q.2 ≤ q.1 i ∧ q.1 i ≤ B₁ i q.2 - gR i q.2}
  have hKt : IsCompact Kt := isCompact_setOf_between ha hb
  let T : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len) :=
    {q | ‖q.1.1‖ ≤ R + 2 ∧ (q.1.2, q.2) ∈ Kt}
  have hTc : IsCompact T := isCompact_setOf_norm_le_and_mem (R + 2) hKt
  have hKbox : Kt ⊆ σ.intervals.box := fun q hq i =>
    ⟨by linarith [(hq i).1, gLpos i q.2], by linarith [(hq i).2, gRpos i q.2]⟩
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_homogeneous hraw hTc hzero hhom
  -- the radius
  obtain ⟨ε₀, hε₀, hmove⟩ := exists_smallMove σ hN hTc fun q hq => hKbox hq.2
  obtain ⟨ε, hε, hε1, hεC, hεδ⟩ := exists_small_radius hC0 hε₀ (lt_min hδ₁ hδ₂)
  obtain ⟨clamp, hclamp, hclamp_le, hclamp_self⟩ := exists_clamp (P := Fin K → ℝ) hε
  let g : ((Fin N → ℝ) × (Fin n → ℝ)) × (TopologicalSimplex b.len × (Fin K → ℝ)) →
      (Fin N → ℝ) × (Fin n → ℝ) := fun q => raw (q.1, (q.2.1, clamp q.2.2))
  have hg : IsSmoothAlongFibres g univ :=
    (hraw.pullback (g := fun p : TopologicalSimplex b.len × (Fin K → ℝ) =>
      (p.1, clamp p.2)) (by fun_prop)).mono (by simp)
  have hgε : ∀ q, ‖g q‖ ≤ C * ε ∧ ‖fibreDeriv g q‖ ≤ C * ε := fun q => by
    have h := hC q.1 q.2.1 _ ((hclamp_le q.2.2).trans hε1)
    have hm := mul_le_mul_of_nonneg_left (hclamp_le q.2.2) hC0.le
    exact ⟨h.1.trans hm, h.2.trans hm⟩
  obtain ⟨F, hFg, hfit⟩ := hmove ⟨Prod.fst, continuous_fst⟩ g hg (fun q hq => hzero _ _ _ hq)
    (fun q => (hgε q).1.trans hεC) fun q => (hgε q).2.trans hεC
  refine ⟨ε, hε, F, fun x s => ?_, fun a w => hfit a w, fun s c x hc hx hwin => ?_, Kt, hKt, hKbox,
    fun x s c h => by rw [hFg]; exact hzero _ _ _ fun h' => h h'.2⟩
  · simpa [hFg, g, hclamp_self 0 (by simpa using hε.le)] using hhom 0 x s 0
  have hx₂ : ∀ i, B₀ i s + gL i s + gL i s < x.2 i ∧ x.2 i < B₁ i s - gR i s - gR i s := fun i => by
    have hb : |(F.change (x, (s, c))).2 i| < min δ₁ δ₂ := by
      refine lt_of_le_of_lt ?_ hεδ
      rw [← Real.norm_eq_abs]
      refine ((norm_le_pi_norm (F.change (x, (s, c))).2 i).trans
        (norm_snd_le (F.change (x, (s, c))))).trans ?_
      rw [hFg]
      exact (hgε _).1
    have hL : lo s i = B₀ i s + 3 * gL i s := by simp only [gL, B₀]; ring
    have hH : hi s i = B₁ i s - 3 * gR i s := by simp only [gR, B₁]; ring
    have w₁ := hwin.1 i
    have w₂ := hwin.2 i
    simp only [Prod.snd_add, Pi.add_apply] at w₁ w₂
    have := abs_lt.1 hb
    constructor <;> linarith [hδL i s, hδR i s, min_le_left δ₁ δ₂, min_le_right δ₁ δ₂]
  filter_upwards [continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
      ((hR x s hx).trans_lt (lt_add_one R)),
    eventually_all.2 fun i => (continuousAt_const.eventually_lt
      (((continuous_apply i).comp continuous_snd).continuousAt) (hx₂ i).1).and
        ((((continuous_apply i).comp continuous_snd).continuousAt).eventually_lt
          continuousAt_const (hx₂ i).2)] with y hy₁ hy₂
  rw [hFg]
  show raw (y, (s, clamp c)) = _
  rw [hclamp_self c hc]
  exact hone y s c hy₁.le fun i => ⟨(hy₂ i).1.le, (hy₂ i).2.le⟩

end CobordismLow.Generic
