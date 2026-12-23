/-
Repairing a quartic section at finitely many centres where it is the fourth power of a linear
field, so that all its zeros become simple.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionFields
import Canon.Lemmas.FloerAnalysis.IND.RegionLocalForm

/-!
# Repairing at the centres

At a centre a quartic section is, in a real chart `x + i y`, a positive function times the fourth
power of `x A + y B` for two independent fields.  Inside a disc of the chart it is replaced by
the local form, which has four simple zeros, one on each half diagonal, all of the same index.

## Main results

* `FloerAnalysis.RegionIndex.exists_repair`: the repaired section.
-/

noncomputable section

namespace FloerAnalysis

namespace RegionIndex

open Set Filter Metric Asymptotics
open scoped Manifold ContDiff Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The open disc of radius `r` in a chart. -/
def chartDisc (w : OpenPartialHomeomorph S ℂ) (r : ℝ) : Set S := w.source ∩ w ⁻¹' ball 0 r

/-- The points of a chart where the repaired section vanishes. -/
def zeroPoint (w : OpenPartialHomeomorph S ℂ) (r : ℝ) (j : ZMod 4) : S :=
  w.symm (((r / 8 : ℝ) : ℂ) * ((1 + Complex.I) / 2 * Complex.I ^ j.val))

/-- Near the centre `c` of the chart `w` the section `P` is a positive function times the fourth
power of `x A + y B`, and `s` is the index of that linear field at `c`. -/
structure IsLinearCentre (P : S → ℂ) (c : S) (w : OpenPartialHomeomorph S ℂ) (r e : ℝ) (s : ℤ)
    (m : S → ℝ) (A B : S → ℂ) : Prop where
  /-- The chart is a smooth one. -/
  mem : w ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S
  /-- The centre is in the chart. -/
  mem_source : c ∈ w.source
  /-- The centre has coordinate zero. -/
  apply_self : w c = 0
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- The disc lies in the chart. -/
  closedBall_subset : closedBall 0 r ⊆ w.target
  /-- The turn is by a right angle to one of the two sides. -/
  sign : e = 1 ∨ e = -1
  /-- The factor is continuous. -/
  continuousOn : ContinuousOn m (chartDisc w r)
  /-- The factor is positive. -/
  pos : ∀ p ∈ chartDisc w r, 0 < m p
  /-- The first coefficient is a field. -/
  fst : IsField A (chartDisc w r)
  /-- The second coefficient is a field. -/
  snd : IsField B (chartDisc w r)
  /-- The coefficients are independent, `A` on the side `e` of `B`. -/
  side : ∀ p ∈ chartDisc w r, 0 < e * (conj (B p) * A p).im
  /-- The index. -/
  index : ∀ p ∈ chartDisc w r, 0 < (s : ℝ) * (e *
    (conj (chartGradient (fun q => (w q).im) p) * chartGradient (fun q => (w q).re) p).im)
  /-- The section near the centre. -/
  eq : ∀ p ∈ chartDisc w r, p ≠ c →
    P p = m p * (((w p).re : ℂ) * A p + ((w p).im : ℂ) * B p) ^ 4

omit [ChartedSpace ℂ S] in
/-- The disc is open. -/
theorem isOpen_chartDisc (w : OpenPartialHomeomorph S ℂ) (r : ℝ) : IsOpen (chartDisc w r) :=
  w.isOpen_inter_preimage isOpen_ball

omit [ChartedSpace ℂ S] in
/-- A disc in the chart is connected. -/
theorem isPreconnected_chartDisc {w : OpenPartialHomeomorph S ℂ} {r : ℝ}
    (h : ball 0 r ⊆ w.target) : IsPreconnected (chartDisc w r) := by
  rw [show chartDisc w r = w.symm '' ball 0 r from
    Subset.antisymm (fun p hp => ⟨w p, hp.2, w.left_inv hp.1⟩) (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨w.map_target (h hz), by rwa [mem_preimage, w.right_inv (h hz)]⟩)]
  exact (convex_ball _ _).isPreconnected.image _ (w.continuousOn_symm.mono h)

omit [ChartedSpace ℂ S] in
/-- Small discs about a centre lie in any of its neighbourhoods. -/
theorem eventually_chartDisc_subset {w : OpenPartialHomeomorph S ℂ} {c : S} (hc : c ∈ w.source)
    (h0 : w c = 0) {O : Set S} (hO : O ∈ 𝓝 c) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall 0 r ⊆ w.target ∧ chartDisc w r ⊆ O := by
  have hmem : w.target ∩ w.symm ⁻¹' O ∈ 𝓝 (0 : ℂ) := by
    have ht : (0 : ℂ) ∈ w.target := h0 ▸ w.map_source hc
    refine inter_mem (w.open_target.mem_nhds ht) ((w.continuousAt_symm ht).preimage_mem_nhds ?_)
    rwa [← h0, w.left_inv hc]
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hmem
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  refine ⟨fun z hz => (hεs (closedBall_subset_ball hr.2 hz)).1, fun p hp => ?_⟩
  have := (hεs (ball_subset_ball hr.2.le hp.2)).2
  rwa [mem_preimage, w.left_inv hp.1] at this

/-- The derivative of a product of a continuous function and one that vanishes. -/
theorem hasFDerivAt_mul_of_eq_zero {M G : ℂ → ℂ} {x : ℂ} {G' : ℂ →L[ℝ] ℂ} (hM : ContinuousAt M x)
    (hG : HasFDerivAt G G' x) (h0 : G x = 0) :
    HasFDerivAt (fun z => M z * G z) (M x • G') x := by
  rw [hasFDerivAt_iff_isLittleO] at hG ⊢
  have hb : G =O[𝓝 x] fun z => z - x := by
    have h := ((hasFDerivAt_iff_isLittleO.2 hG) : HasFDerivAt G G' x).isBigO_sub
    simpa [h0] using h
  have h1 : (fun z => M z - M x) =o[𝓝 x] fun _ => (1 : ℂ) :=
    (isLittleO_one_iff ℂ).2 (by simpa using hM.tendsto.sub_const (M x))
  have h2 := (h1.mul_isBigO hb).congr_right fun z => one_mul _
  refine (h2.add (hG.const_mul_left (M x))).congr_left fun z => ?_
  simp only [h0, sub_zero, smul_apply, smul_eq_mul, mul_zero]
  ring

/-- The determinant of a real linear map of the plane. -/
theorem det_eq_im_conj_mul (L : ℂ →L[ℝ] ℂ) :
    L.det = (conj (L 1) * L Complex.I).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.mul_im]
  ring

variable [RiemannSurface S]

open scoped Classical in
/-- **The repair.** -/
theorem exists_repair {ι : Finset S} {P : S → ℂ} (hP : IsQuartic P (↑ι)ᶜ)
    (hP0 : ∀ p ∉ ι, P p ≠ 0) {w : S → OpenPartialHomeomorph S ℂ} {r e : S → ℝ} {s : S → ℤ}
    {m : S → S → ℝ} {A B : S → S → ℂ}
    (hc : ∀ c ∈ ι, IsLinearCentre P c (w c) (r c) (e c) (s c) (m c) (A c) (B c))
    (hd : ∀ c ∈ ι, ∀ c' ∈ ι, c ≠ c' →
      Disjoint (chartDisc (w c) (r c)) (chartDisc (w c') (r c'))) :
    ∃ σ : S → ℂ, IsQuartic σ univ ∧
      (∀ c ∈ ι, ∀ p ∈ chartDisc (w c) (r c),
        σ p = m c p * localForm (e c) (r c) (r c / 8) (w c p) (A c p) (B c p)) ∧
      (∀ p, (∀ c ∈ ι, p ∉ chartDisc (w c) (r c)) → σ p = P p) ∧
      (∀ p, σ p = 0 ↔ ∃ c ∈ ι, ∃ j : ZMod 4, p = zeroPoint (w c) (r c) j) ∧
      ∀ c ∈ ι, ∀ j : ZMod 4, ∀ q, q = zeroPoint (w c) (r c) j →
        ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt
          (fun z => toChart (chartAt ℂ q) ((chartAt ℂ q).symm z) ^ 4 * σ ((chartAt ℂ q).symm z))
          L (chartAt ℂ q q) ∧ 0 < (s c : ℝ) * L.det := by
  set D : S → Set S := fun c => chartDisc (w c) (r c) with hD
  set loc : S → S → ℂ := fun c p =>
    m c p * localForm (e c) (r c) (r c / 8) (w c p) (A c p) (B c p) with hloc
  set σ : S → ℂ := fun p => if h : ∃ c ∈ ι, p ∈ D c then loc h.choose p else P p with hσ
  have hin : ∀ c ∈ ι, ∀ p ∈ D c, σ p = loc c p := fun c hci p hp => by
    have h : ∃ c ∈ ι, p ∈ D c := ⟨c, hci, hp⟩
    simp only [hσ, dif_pos h]
    congr 1
    by_contra hne
    exact disjoint_left.1 (hd _ h.choose_spec.1 c hci hne) h.choose_spec.2 hp
  have hout : ∀ p, (∀ c ∈ ι, p ∉ D c) → σ p = P p := fun p hp =>
    dif_neg fun ⟨c, hci, hpc⟩ => hp c hci hpc
  have hcen : ∀ c ∈ ι, c ∈ D c := fun c hci =>
    ⟨(hc c hci).mem_source, by
      simp [(hc c hci).apply_self, (hc c hci).radius_pos]⟩
  have hzero : ∀ c ∈ ι, ∀ j : ZMod 4, zeroPoint (w c) (r c) j ∈ D c ∧
      w c (zeroPoint (w c) (r c) j) =
        ((r c / 8 : ℝ) : ℂ) * ((1 + Complex.I) / 2 * Complex.I ^ j.val) := fun c hci j => by
    have h := hc c hci
    have hr := h.radius_pos
    have hn := norm_quarter (δ := r c / 8) (by linarith) j
    have ht := h.closedBall_subset (mem_closedBall_zero_iff.2 (hn.trans (by linarith)))
    refine ⟨⟨(w c).map_target ht, ?_⟩, (w c).right_inv ht⟩
    rw [mem_preimage, zeroPoint, (w c).right_inv ht, mem_ball_zero_iff]
    linarith
  refine ⟨σ, isQuartic_of_forall_exists fun p _ => ?_, fun c hci p hp => hin c hci p hp,
    hout, fun p => ?_, fun c hci j q hq => ?_⟩
  · by_cases hp : ∃ c ∈ ι, p ∈ D c
    · obtain ⟨c, hci, hpc⟩ := hp
      refine ⟨D c, isOpen_chartDisc _ _, hpc, IsQuartic.congr (σ := loc c) ?_ (hin c hci)⟩
      intro φ hφ
      have h := hc c hci
      have hF : Continuous fun x : ℂ × ℂ × ℂ =>
          localForm (e c) (r c) (r c / 8) x.1 x.2.1 x.2.2 := by
        have := continuous_cutOff (r c)
        unfold localForm turned
        fun_prop
      refine (((Complex.continuous_ofReal.comp_continuousOn h.continuousOn).mono
        inter_subset_right).mul (hF.comp_continuousOn
          ((((w c).continuousOn.mono inter_subset_left).mono inter_subset_right).prodMk
            ((h.fst φ hφ).prodMk (h.snd φ hφ))))).congr fun x _ => ?_
      simp only [hloc, Pi.mul_apply, Function.comp_apply, localForm_mul]
      ring
    · push Not at hp
      set K : S → Set S := fun c => (w c).symm '' closedBall 0 (3 * r c / 4) with hK
      have hsub : ∀ c ∈ ι, closedBall 0 (3 * r c / 4) ⊆ (w c).target := fun c hci =>
        (closedBall_subset_closedBall (by linarith [(hc c hci).radius_pos])).trans
          (hc c hci).closedBall_subset
      have hKD : ∀ c ∈ ι, K c ⊆ D c := fun c hci => by
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨(w c).map_target (hsub c hci hz), ?_⟩
        rw [mem_preimage, (w c).right_inv (hsub c hci hz), mem_ball_zero_iff]
        linarith [mem_closedBall_zero_iff.1 hz, (hc c hci).radius_pos]
      have hKc : IsClosed (⋃ c ∈ (ι : Set S), K c) :=
        ι.finite_toSet.isClosed_biUnion fun c hci =>
          ((isCompact_closedBall _ _).image_of_continuousOn
            ((w c).continuousOn_symm.mono (hsub c hci))).isClosed
      refine ⟨(⋃ c ∈ (ι : Set S), K c)ᶜ, hKc.isOpen_compl, ?_, IsQuartic.congr (σ := P) ?_ ?_⟩
      · simp only [mem_compl_iff, mem_iUnion₂, not_exists]
        exact fun c hci hpK => hp c hci (hKD c hci hpK)
      · refine fun φ hφ => (hP φ hφ).mono (inter_subset_inter_right _ ?_)
        intro x hx hxι
        refine hx (mem_iUnion₂.2 ⟨x, hxι, 0,
          mem_closedBall_self (by linarith [(hc x hxι).radius_pos]), ?_⟩)
        have := (w x).left_inv (hc x hxι).mem_source
        rwa [(hc x hxι).apply_self] at this
      · intro x hx
        by_cases hxd : ∃ c ∈ ι, x ∈ D c
        · obtain ⟨c, hci, hxc⟩ := hxd
          have h := hc c hci
          have hn : 3 * r c / 4 ≤ ‖w c x‖ := le_of_not_gt fun hlt => hx (mem_iUnion₂.2
            ⟨c, hci, w c x, mem_closedBall_zero_iff.2 hlt.le, (w c).left_inv hxc.1⟩)
          have hne : x ≠ c := fun he => by
            rw [he, h.apply_self, norm_zero] at hn
            linarith [h.radius_pos]
          rw [hin c hci x hxc, h.eq x hxc hne]
          simp only [hloc, localForm_eq_pow h.radius_pos hn]
        · exact hout x fun c hci hxc => hxd ⟨c, hci, hxc⟩
  · by_cases hp : ∃ c ∈ ι, p ∈ D c
    · obtain ⟨c, hci, hpc⟩ := hp
      have h := hc c hci
      have hr := h.radius_pos
      rw [hin c hci p hpc, hloc, mul_eq_zero, Complex.ofReal_eq_zero,
        or_iff_right (h.pos p hpc).ne',
        localForm_eq_zero_iff h.sign hr (h.side p hpc) (by linarith) (by linarith)]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨c, hci, j, ?_⟩
        rw [zeroPoint, ← hj, (w c).left_inv hpc.1]
      · rintro ⟨c', hc', j, rfl⟩
        obtain rfl : c = c' := by
          by_contra hne
          exact disjoint_left.1 (hd c hci c' hc' hne) hpc (hzero c' hc' j).1
        exact ⟨j, (hzero c hci j).2⟩
    · push Not at hp
      rw [hout p hp]
      refine ⟨fun h => absurd h (hP0 p fun hpi => hp p hpi (hcen p hpi)), ?_⟩
      rintro ⟨c, hci, j, rfl⟩
      exact absurd (hzero c hci j).1 (hp c hci)
  · subst hq
    obtain ⟨hqD, hwq⟩ := hzero c hci j
    set q := zeroPoint (w c) (r c) j with hq
    have h := hc c hci
    have hr := h.radius_pos
    set φ := chartAt ℂ q with hφ
    have hqs := mem_chart_source ℂ q
    obtain ⟨hW, -⟩ := injective_fderiv_chart h.mem hqD.1
    rw [← hφ] at hW
    set W' := fderiv ℝ (w c ∘ φ.symm) (φ q) with hW'
    -- the coordinate with the turn
    set Λ : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM +
      (Complex.I * (e c : ℂ)) • Complex.ofRealCLM.comp Complex.reCLM with hΛ
    set G : ℂ → ℂ := fun z =>
      Λ ((w c ∘ φ.symm) z) ^ 4 + (((r c / 8) ^ 4 / 4 : ℝ) : ℂ) with hG
    set M : ℂ → ℂ := fun z => (m c (φ.symm z) : ℂ) *
      (toChart φ (φ.symm z) * B c (φ.symm z)) ^ 4 with hM
    have hΛeq : ∀ z : ℂ, Λ z = (z.im : ℂ) + Complex.I * ((e c * z.re : ℝ) : ℂ) := fun z => by
      simp [hΛ]
      ring
    have hmem : φ.source ∩ D c ∈ 𝓝 q :=
      (φ.open_source.inter (isOpen_chartDisc _ _)).mem_nhds ⟨hqs, hqD⟩
    have hMc : ContinuousAt M (φ q) := by
      have h1 : ContinuousOn (fun x => (m c x : ℂ) * (toChart φ x * B c x) ^ 4)
          (φ.source ∩ D c) :=
        ((Complex.continuous_ofReal.comp_continuousOn h.continuousOn).mono
          inter_subset_right).mul ((h.snd φ (chartAt_mem q)).pow 4)
      refine ContinuousAt.comp (g := fun x => (m c x : ℂ) * (toChart φ x * B c x) ^ 4)
        (f := φ.symm) ?_ (φ.continuousAt_symm (φ.map_source hqs))
      rw [φ.left_inv hqs]
      exact h1.continuousAt hmem
    have hsymm : Tendsto φ.symm (𝓝 (φ q)) (𝓝 q) := by
      simpa [φ.left_inv hqs] using (φ.continuousAt_symm (φ.map_source hqs)).tendsto
    have hn : ‖w c q‖ < r c / 4 := by
      rw [hwq]
      linarith [norm_quarter (δ := r c / 8) (by linarith) j]
    have hev : (fun z => toChart φ (φ.symm z) ^ 4 * σ (φ.symm z)) =ᶠ[𝓝 (φ q)]
        fun z => M z * G z := by
      have h1 : ∀ᶠ x in 𝓝 q, ‖w c x‖ < r c / 4 :=
        ((w c).continuousAt hqD.1).norm.eventually (gt_mem_nhds hn)
      filter_upwards [hsymm.eventually h1, hsymm.eventually hmem] with z hz hz'
      have hnorm : ‖(2 : ℂ) * w c (φ.symm z)‖ ≤ r c / 2 := by simp; linarith
      rw [hin c hci _ hz'.2]
      simp only [hloc, hM, hG, Function.comp_apply, hΛeq,
        localForm_eq_mul hr (show ‖w c (φ.symm z)‖ ≤ r c / 2 by linarith),
        cutOff_eq_one hr hnorm, mul_one]
      ring
    have hval : (w c ∘ φ.symm) (φ q) = w c q := by simp [φ.left_inv hqs]
    have hG0 : G (φ q) = 0 := by
      have h0 := (localForm_eq_zero_iff (A := A c q) (B := B c q) (δ := r c / 8) h.sign hr
        (h.side q hqD) (by linarith) (by linarith)).2 ⟨j, hwq⟩
      rw [localForm_eq_mul hr (by linarith),
        cutOff_eq_one hr (by simp; linarith), mul_one, mul_eq_zero,
        or_iff_right (pow_ne_zero 4 fun hB => by simpa [hB] using h.side q hqD)] at h0
      simpa only [hG, hval, hΛeq] using h0
    have hderG : HasFDerivAt G
        ((4 • Λ (w c q) ^ 3) • Λ.comp W') (φ q) := by
      have h1 : HasFDerivAt (fun z => Λ ((w c ∘ φ.symm) z)) (Λ.comp W') (φ q) :=
        Λ.hasFDerivAt.comp (φ q) hW.hasFDerivAt
      have h2 := (h1.pow 4).add_const (((r c / 8) ^ 4 / 4 : ℝ) : ℂ)
      rw [hval] at h2
      simpa [hG] using h2
    set cst : ℂ := M (φ q) * (4 * Λ (w c q) ^ 3) with hcst
    refine ⟨_, (hasFDerivAt_mul_of_eq_zero hMc hderG hG0).congr_of_eventuallyEq hev, ?_⟩
    have hcne : cst ≠ 0 := by
      refine mul_ne_zero ?_ (mul_ne_zero (by norm_num) (pow_ne_zero 3 fun h0 => ?_))
      · simp only [hM, φ.left_inv hqs]
        refine mul_ne_zero (Complex.ofReal_ne_zero.2 (h.pos q hqD).ne') (pow_ne_zero 4
          (mul_ne_zero (toChart_ne_zero (chartAt_mem q) hqs) fun hB => ?_))
        simpa [hB] using h.side q hqD
      · rw [hG] at hG0
        simp only [hval, h0, zero_pow four_ne_zero, zero_add, Complex.ofReal_eq_zero] at hG0
        have : 0 < (r c / 8) ^ 4 / 4 := by positivity
        linarith
    have hgrad := fun v => apply_chartGradient h.mem hqD.1 v
    rw [← hφ, ← hW'] at hgrad
    have key : ∀ v, (M (φ q) • ((4 • Λ (w c q) ^ 3) • Λ.comp W')) v = cst * Λ (W' v) :=
      fun v => by simp [hcst]; ring
    rw [det_eq_im_conj_mul, key, key, hΛeq, hΛeq]
    obtain ⟨hx1, hy1⟩ := hgrad 1
    obtain ⟨hxI, hyI⟩ := hgrad Complex.I
    simp only [mul_one, Complex.conj_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.conj_im,
      Complex.I_im, zero_sub, neg_neg] at hx1 hy1 hxI hyI
    have hidx := h.index q hqD
    set gx := chartGradient (fun q => (w c q).re) q
    set gy := chartGradient (fun q => (w c q).im) q
    rw [← hx1, ← hy1, ← hxI, ← hyI]
    have : (conj (cst * ((gy.re : ℂ) + Complex.I * ((e c * gx.re : ℝ) : ℂ))) *
        (cst * ((gy.im : ℂ) + Complex.I * ((e c * gx.im : ℝ) : ℂ)))).im =
        Complex.normSq cst * (e c * (conj gy * gx).im) := by
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
      ring
    rw [this, mul_left_comm]
    exact mul_pos (Complex.normSq_pos.2 hcne) hidx

end RegionIndex

end FloerAnalysis

end
