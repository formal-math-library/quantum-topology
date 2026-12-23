/-
The depths at finitely many places of the picture moved to the middle.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RayMotion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.DepthShear
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RunLevel

/-!
# Depths moved to the middle

About finitely many places of the picture a coupon is drawn at a depth of its own, affine in the
picture.  A motion that keeps the picture moves the depth by a shift and a shear to one half:
there it has the derivative one along the depth, so the coupon becomes upright at the middle
depth and framings stay on the side of the viewer.

## Main results

* `FurtherProofs.Orbifold.keepsViewer_comp`: two maps that keep the viewer keep it together.
* `FurtherProofs.Orbifold.eventually_exists_depthCentred`: the motion.
-/

open Set Filter Topology RibbonGraphB FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- **Two maps that keep the viewer keep it one after the other.** -/
theorem keepsViewer_comp {M N : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} (hM : KeepsViewer M)
    (hN : KeepsViewer N) : KeepsViewer (N.comp M) := by
  have e : M (1, 0, 0) = (M (1, 0, 0)).1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    refine Prod.ext (by simp) ?_
    rw [hM.axis, Prod.smul_snd]
    exact (smul_zero (M (1, 0, 0)).1).symm
  refine ⟨?_, ?_, hN.injective.comp hM.injective⟩ <;>
    rw [ContinuousLinearMap.comp_apply, e, map_smul]
  · rw [Prod.smul_snd, hN.axis, smul_zero]
  · simpa using mul_pos hM.pos hN.pos

/-- **The depths about places `o i` moved to the middle**: near the place the depth `d i + δ`
becomes `1 / 2 + δ` plus `L i` of the picture measured from `o i`. -/
theorem eventually_exists_depthCentred {ι : Type*} [Fintype ι] {o : ι → ℝ × ℝ}
    (ho : ∀ i, o i ∈ openSquare) (hinj : Function.Injective o) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ Ioo (0 : ℝ) 1) (L : ι → (ℝ × ℝ) →L[ℝ] ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Function.Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ t x, (G t x).2 = x.2) ∧ (∀ t x, KeepsViewer (fderiv ℝ (G t) x)) ∧
      (∀ t (x : ℝ × ℝ × ℝ), (∀ i, 2 * r < dist x.2 (o i)) → G t x = x) ∧
      ∀ i (x : ℝ × ℝ × ℝ), |x.1 - d i| ≤ r → dist x.2 (o i) ≤ r →
        G 1 x = (1 / 2 + (x.1 - d i) + L i (x.2 - o i), x.2) := by
  -- one margin for all depths
  obtain ⟨e, he, he8, hed⟩ :
      ∃ e : ℝ, 0 < e ∧ 8 * e ≤ 1 ∧ ∀ i, 4 * e ≤ d i ∧ 4 * e ≤ 1 - d i := by
    have hc : ∀ (a : ℝ) {y : ℝ}, 0 < y → ∀ᶠ e in 𝓝 (0 : ℝ), a * e ≤ y := fun a y hy =>
      (continuous_const.mul continuous_id).continuousAt.eventually
        (eventually_le_nhds (by simpa using hy))
    obtain ⟨e, he, he'⟩ := ((((hc 8 one_pos).and (eventually_all.2 fun i =>
      (hc 4 (hd i).1).and (hc 4 (by linarith [(hd i).2] : (0 : ℝ) < 1 - d i)))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
    exact ⟨e, he', he⟩
  -- the shift of the depth line of each place
  have hshift : ∀ i, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧
      (∀ y ∉ Ioo e (1 - e), g y = y) ∧
      ∀ t ∈ Icc (d i - e) (d i + e), g t = 1 / 2 + (t - d i) := fun i => by
    obtain ⟨g, hg, hg', hgid, hgF⟩ := exists_linearHeight (F := fun t => t) (a₀ := d i - 2 * e)
      (a := d i - e) (b := d i + e) (b₀ := d i + 2 * e) (p := e) (q := 1 - e) (α := 1 / 2 - d i)
      (β := 1) (by linarith) (by linarith) (by linarith) contDiff_id.contDiffOn
      (fun t _ => by simp) one_pos (by linarith [(hed i).1]) (by linarith [(hed i).2])
      (by linarith) (by linarith)
    exact ⟨g, hg, hg', hgid, fun t ht => by rw [hgF t ht]; ring⟩
  choose g hg hg' hgid hgF using hshift
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ e ∧ (∀ i j, i ≠ j → 5 * r < dist (o i) (o j)) ∧
      ∀ i, Metric.closedBall (o i) (2 * r) ⊆ openSquare := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ((eventually_le_nhds he).and
      ((eventually_all.2 fun i => eventually_all.2 fun j => ?_).and (eventually_all.2 fun i => ?_)))
    · rcases eq_or_ne i j with rfl | h
      · simp
      · exact ((continuous_const.mul continuous_id).continuousAt.eventually
          (eventually_lt_nhds (by simpa using hinj.ne h))).mono fun r hr _ => hr
    · obtain ⟨η, hη, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        ((isOpen_Ioo.prod isOpen_Ioo : IsOpen openSquare).mem_nhds (ho i))
      exact ((continuous_const.mul continuous_id).continuousAt.eventually
        (eventually_lt_nhds (by simpa using hη))).mono
        fun r hr => (Metric.closedBall_subset_closedBall hr.le).trans hsub
  filter_upwards [hsmall, self_mem_nhdsWithin,
    eventually_exists_depthShear ho hinj L (d₁ := 1 / 2 - e) (d₂ := 1 / 2 + e) (by linarith)
      (by linarith)]
    with r ⟨hre, hsep, hbox⟩ (hr : 0 < r)
      ⟨G₂, K₂, s₂, c₂, u₂, z₂, i₂, j₂, d₂, p₂, _, v₂, o₂, e₂⟩
  set W : ι → ℝ × ℝ → ℝ := fun i z =>
    bandWeight ((o i).1 - 2 * r) ((o i).1 - r) ((o i).1 + r) ((o i).1 + 2 * r) z.1 *
      bandWeight ((o i).2 - 2 * r) ((o i).2 - r) ((o i).2 + r) ((o i).2 + 2 * r) z.2 with hWdef
  have hW01 : ∀ i z, W i z ∈ Icc (0 : ℝ) 1 := fun i z =>
    ⟨mul_nonneg (bandWeight_mem _).1 (bandWeight_mem _).1,
      mul_le_one₀ (bandWeight_mem _).2 (bandWeight_mem _).1 (bandWeight_mem _).2⟩
  have hW1 : ∀ i z, dist z (o i) ≤ r → W i z = 1 := fun i z hz => by
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hz
    obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := hz
    simp only [W]
    rw [bandWeight_eq_one (by linarith) (by linarith) ⟨by linarith, by linarith⟩,
      bandWeight_eq_one (by linarith) (by linarith) ⟨by linarith, by linarith⟩, one_mul]
  have hW0 : ∀ i z, 2 * r ≤ dist z (o i) → W i z = 0 := fun i z hz => by
    rw [Prod.dist_eq, le_max_iff, Real.dist_eq, Real.dist_eq] at hz
    simp only [W]
    rcases hz with hz | hz
    · rw [bandWeight_eq_zero (by linarith) (by linarith) (T := z.1) fun h => hz.not_gt
        (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩), zero_mul]
    · rw [bandWeight_eq_zero (by linarith) (by linarith) (T := z.2) fun h => hz.not_gt
        (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩), mul_zero]
  have hWs : ∀ i, ContDiff ℝ ∞ (W i) := fun i =>
    ((contDiff_bandWeight ..).comp contDiff_fst).mul
      ((contDiff_bandWeight ..).comp contDiff_snd)
  -- at most one weight is not zero
  have hWsum : ∀ z, ∑ i, W i z ≤ 1 := fun z => by
    by_cases h : ∃ i, W i z ≠ 0
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i (fun j _ hj => hW0 j z ?_) (by simp)]
      · exact (hW01 i z).2
      · by_contra hlt
        have hi' : dist z (o i) < 2 * r := not_le.1 fun h => hi (hW0 i z h)
        linarith [hsep i j (Ne.symm hj), dist_triangle_left (o i) (o j) z, not_le.1 hlt]
    · push Not at h
      simp [h]
  -- the shift as a motion
  set lam : ℝ → ℝ := Real.smoothTransition with hlam
  set f : ℝ → ℝ × ℝ × ℝ → ℝ :=
    fun t x => x.1 + lam t * ∑ i, W i x.2 * (g i x.1 - x.1) with hfdef
  have hfs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => f z.1 z.2 :=
    (contDiff_fst.comp contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (ContDiff.sum fun i _ => ((hWs i).comp (contDiff_snd.comp contDiff_snd)).mul
        (((hg i).comp (contDiff_fst.comp contDiff_snd)).sub (contDiff_fst.comp contDiff_snd))))
  have hfd : ∀ t (z : ℝ × ℝ) y, ∃ D, 0 < D ∧ HasDerivAt (fun s => f t (s, z)) D y := fun t z y => by
    refine ⟨1 + lam t * ∑ i, W i z * (deriv (g i) y - 1), ?_, (hasDerivAt_id y).add
      ((HasDerivAt.fun_sum fun i _ => ((((hg i).differentiable (by simp) y).hasDerivAt.sub
        (hasDerivAt_id y)).const_mul (W i z))).const_mul (lam t))⟩
    have h₁ : ∑ i, W i z * (deriv (g i) y - 1) = ∑ i, W i z * deriv (g i) y - ∑ i, W i z := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h₂ : 0 ≤ ∑ i, W i z * deriv (g i) y :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hW01 i z).1 (hg' i y).le
    have l₀ := Real.smoothTransition.nonneg t
    have l₁ := Real.smoothTransition.le_one t
    rw [h₁]
    rcases (mul_le_one₀ l₁ (Finset.sum_nonneg fun i _ => (hW01 i z).1) (hWsum z)).lt_or_eq with
      h | h
    · simp only [hlam]
      nlinarith [mul_nonneg l₀ h₂]
    · have hl : Real.smoothTransition t = 1 := le_antisymm l₁ (by nlinarith [hWsum z])
      have hs : ∑ i, W i z = 1 := by rwa [hl, one_mul] at h
      obtain ⟨i, hi, hne⟩ : ∃ i ∈ Finset.univ, W i z ≠ 0 := by
        refine Finset.exists_ne_zero_of_sum_ne_zero ?_
        rw [hs]
        exact one_ne_zero
      have : 0 < ∑ i, W i z * deriv (g i) y := Finset.sum_pos'
        (fun i _ => mul_nonneg (hW01 i z).1 (hg' i y).le)
        ⟨i, hi, mul_pos ((hW01 i z).1.lt_of_ne' hne) (hg' i y)⟩
      simp only [hlam, hl, one_mul]
      linarith
  set G₁ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x => (f t x, x.2) with hG₁
  set K₁ : Set (ℝ × ℝ × ℝ) := Icc e (1 - e) ×ˢ ⋃ i, Metric.closedBall (o i) (2 * r)
  have h₁s : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G₁ z.1 z.2 :=
    hfs.prodMk (contDiff_snd.comp contDiff_snd)
  have h₁d : ∀ t, Differentiable ℝ (f t) := fun t =>
    (hfs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have h₁v : ∀ t x v, fderiv ℝ (G₁ t) x v = (fderiv ℝ (f t) x v, v.2) := fun t x v => by
    rw [((h₁d t x).hasFDerivAt.prodMk hasFDerivAt_snd).fderiv (f := G₁ t)]
    rfl
  have h₁e : ∀ t x, 0 < fderiv ℝ (f t) x (1, 0, 0) := fun t x => by
    obtain ⟨D, hD, h⟩ := hfd t x.2 x.1
    have h' : HasDerivAt (fun s => f t (s, x.2)) (fderiv ℝ (f t) x (1, 0)) x.1 :=
      HasFDerivAt.comp_hasDerivAt (l := f t) (f := fun s => (s, x.2)) x.1 (h₁d t x).hasFDerivAt
        ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
    rw [show ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (1, (0 : ℝ × ℝ)) from rfl, h'.unique h]
    exact hD
  have h₁k : ∀ t x, KeepsViewer (fderiv ℝ (G₁ t) x) := fun t x => by
    refine ⟨by rw [h₁v]; rfl, by rw [h₁v]; exact h₁e t x,
      (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
    rw [h₁v, Prod.mk_eq_zero] at hv
    obtain ⟨h1, h2⟩ := hv
    have hv' : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) :=
      Prod.ext (by simp) (h2.trans (by simp [Prod.mk_zero_zero]))
    rw [hv', map_smul, smul_eq_mul] at h1
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_right (h₁e t x).ne') h2
  have h₁id : ∀ t, ∀ x ∉ K₁, G₁ t x = x := fun t x hx => by
    rw [mem_prod, not_and_or] at hx
    have h : ∑ i, W i x.2 * (g i x.1 - x.1) = 0 := Finset.sum_eq_zero fun i _ => by
      rcases hx with hx | hx
      · rw [hgid i _ fun hm => hx (Ioo_subset_Icc_self hm), sub_self, mul_zero]
      · rw [hW0 i _ (not_le.1 fun h => hx (mem_iUnion.2 ⟨i, h⟩)).le, zero_mul]
    simp [hG₁, hfdef, h]
  obtain ⟨G, K, hG, hKc, hK, hG0, hGid, hGi, hGd, hGe, hGf⟩ := exists_motion_comp h₁s s₂
    ⟨isCompact_Icc.prod (isCompact_iUnion fun i => isCompact_closedBall _ _), by
      rintro ⟨y, z⟩ ⟨hy, hz⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      obtain ⟨hu, hT⟩ := hbox i hi
      exact ⟨⟨⟨he.trans_le hy.1, hy.2.trans_lt (by linarith)⟩, hu⟩, hT⟩⟩ ⟨c₂, u₂⟩
    (fun x => by simp [hG₁, hfdef, hlam]) z₂ h₁id i₂
    (fun t x y h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext ((strictMono_of_deriv_pos (f := fun s => f t (s, x.2)) fun s => ?_).injective
        (show f t (x.1, x.2) = f t (y.1, x.2) by rw [Prod.mk.eta, h2]; exact h1)) h2
      obtain ⟨D, hD, hd'⟩ := hfd t x.2 s
      rwa [hd'.deriv])
    j₂ (fun t x => by simpa [det3, h₁v, Prod.mk_zero_zero] using h₁e t x) d₂
  refine ⟨G, K, hG, hKc, hK, hG0, hGid, hGi, hGd, fun t x => by rw [hGe, p₂], fun t x => ?_,
    fun t x hx => ?_, fun i x hd' hx => ?_⟩
  · rw [show fderiv ℝ (G t) x = (fderiv ℝ (G₂ t) (G₁ t x)).comp (fderiv ℝ (G₁ t) x) from
      ContinuousLinearMap.ext fun v => hGf t x v]
    exact keepsViewer_comp (h₁k t x) (v₂ t _)
  · have h : G₁ t x = x := h₁id t x fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm.2
      exact (hx i).not_ge hi
    rw [hGe, h, o₂ t x hx]
  · obtain ⟨a₁, a₂⟩ := abs_le.1 hd'
    have h : G₁ 1 x = (1 / 2 + (x.1 - d i), x.2) := by
      refine Prod.ext ?_ rfl
      simp only [hG₁, hfdef, hlam, Real.smoothTransition.one]
      rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), hW1 i _ hx,
        hgF i _ ⟨by linarith, by linarith⟩]
      · ring
      · rw [hW0 j _ (by linarith [hsep i j hj.symm, dist_triangle_left (o i) (o j) x.2]), zero_mul]
    rw [hGe, h, e₂ i (1 / 2 + (x.1 - d i), x.2) ⟨by linarith, by linarith⟩ hx]

end FurtherProofs.Orbifold

end
