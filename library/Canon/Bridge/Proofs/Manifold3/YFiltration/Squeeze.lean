import Canon.Bridge.Proofs.Manifold3.YFiltration.FlatModel
import Canon.Bridge.Proofs.Manifold3.YFiltration.PlaneSqueeze
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.HeightSqueeze
import Canon.Lemmas.Clasper.NodeWinding

/-!
# A squeeze into the region of the flat Y-clasper

Space less the three vertical lines through the centres of the holes of the leaves embeds in the
region covered by the charts of the flat Y-clasper by a map which preserves orientation and fixes
an open set around the six solid tori: the plane is squeezed into the union of the flattened chart
domains, the holes are pushed open to radius `43/100`, and the heights are squeezed.

## Main definitions and results

* `Clasper.flatYPunctured`: space less the three lines.
* `Clasper.flatYTubeRegion`: the open set around the solid tori.
* `Clasper.flatYDomain_subset_flatYPunctured`, `Clasper.flatYTube_mem_flatYTubeRegion`.
* `Clasper.exists_flatYSqueeze`: the squeeze.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- Space less the three vertical lines through the centres of the holes of the leaves of the flat
Y-clasper. -/
def flatYPunctured : Set (ℝ × ℂ) := {p | ∀ k : Fin 3, p.2 ≠ 26 / 5 * slotDir k}

/-- An open set around the six solid tori of the flat Y-clasper: heights less than `9/20` over
the six annuli of half width `3/25` about the circles under their cores. -/
def flatYTubeRegion : Set (ℝ × ℂ) :=
  {p | |p.1| < 9 / 20 ∧ ∃ k : Fin 3,
    |‖p.2 - slotDir k‖ - 2| < 3 / 25 ∨ |‖p.2 - 21 / 5 * slotDir k‖ - 2| < 3 / 25}

theorem isOpen_flatYPunctured : IsOpen flatYPunctured := by
  simp only [flatYPunctured, ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_ne_fun continuous_snd continuous_const

/-! ### The directions of the slots -/

/-- A point seen from a slot. -/
private def seen (k : Fin 3) (z : ℂ) : ℂ := (starRingEnd ℂ) (slotDir k) * z

private theorem slotDir_mul_seen (k : Fin 3) (z : ℂ) : slotDir k * seen k z = z := by
  rw [seen, ← mul_assoc, slotDir_mul_conj, one_mul]

private theorem seen_slotDir_mul (k : Fin 3) (z : ℂ) : seen k (slotDir k * z) = z := by
  rw [seen, ← mul_assoc, mul_comm ((starRingEnd ℂ) _), slotDir_mul_conj, one_mul]

private theorem norm_seen (k : Fin 3) (z : ℂ) : ‖seen k z‖ = ‖z‖ := by
  rw [seen, norm_mul, RCLike.norm_conj, norm_slotDir, one_mul]

private theorem seen_sub (k : Fin 3) (z w : ℂ) : seen k (z - w) = seen k z - seen k w :=
  mul_sub _ _ _

private theorem norm_seen_sub (k : Fin 3) (z c : ℂ) :
    ‖seen k z - c‖ = ‖z - c * slotDir k‖ := by
  rw [← norm_seen k (z - c * slotDir k), seen_sub, mul_comm c, seen_slotDir_mul]

private theorem re_seen_of_ne {i j : Fin 3} (h : i ≠ j) (t : ℝ) :
    (seen i ((t : ℂ) * slotDir j)).re = -(t / 2) := by
  have e : slotDir j = slotDir i * slotDir (j - i) := by rw [← slotDir_add, add_sub_cancel]
  rw [e, mul_left_comm, seen_slotDir_mul, Complex.re_ofReal_mul,
    slotDir_re_of_ne_zero (sub_ne_zero.2 h.symm)]
  ring

/-- A point near `s` times a direction is far from `t` times another direction. -/
private theorem lt_norm_sub_of_ne {i j : Fin 3} (h : i ≠ j) (s t : ℝ) (z : ℂ) :
    s + t / 2 - ‖z - (s : ℂ) * slotDir i‖ ≤ ‖z - (t : ℂ) * slotDir j‖ := by
  have h1 : (seen i z).re ≥ s - ‖z - (s : ℂ) * slotDir i‖ := by
    rw [← norm_seen_sub]
    have := Complex.abs_re_le_norm (seen i z - (s : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at this
    linarith [this.1]
  have h2 : (seen i (z - (t : ℂ) * slotDir j)).re ≤ ‖z - (t : ℂ) * slotDir j‖ := by
    rw [← norm_seen i (z - (t : ℂ) * slotDir j)]
    exact Complex.re_le_norm _
  rw [seen_sub, Complex.sub_re, re_seen_of_ne h] at h2
  linarith

/-! ### The region in the plane -/

/-- The union of the flattened chart domains of the flat Y-clasper, the holes filled. -/
private def planeRegion : Set ℂ :=
  {z | ‖z‖ < 3 ∨ ∃ k : Fin 3, (0 < (seen k z).re ∧ (seen k z).re < 7 / 2 ∧
    |(seen k z).im| < 11 / 5) ∨ ‖z - 26 / 5 * slotDir k‖ < 3 ∨
      (17 / 10 < (seen k z).re ∧ (seen k z).re < 26 / 5 ∧ |(seen k z).im| < 11 / 5)}

private theorem continuous_seen (k : Fin 3) : Continuous (seen k) := continuous_const.mul continuous_id

private theorem isOpen_planeRegion : IsOpen planeRegion := by
  have hs := continuous_seen
  simp only [planeRegion, ofPred_or, ofPred_exists, ofPred_and]
  refine (isOpen_lt continuous_norm continuous_const).union (isOpen_iUnion fun k => ?_)
  have hre : Continuous fun z => (seen k z).re := Complex.continuous_re.comp (hs k)
  have him : Continuous fun z => |(seen k z).im| := (Complex.continuous_im.comp (hs k)).abs
  exact ((isOpen_lt continuous_const hre).inter ((isOpen_lt hre continuous_const).inter
    (isOpen_lt him continuous_const))).union ((isOpen_lt (by fun_prop) continuous_const).union
      ((isOpen_lt continuous_const hre).inter ((isOpen_lt hre continuous_const).inter
        (isOpen_lt him continuous_const))))

/-- The discs of the six circles, a little widened. -/
private def planeCore : Set ℂ :=
  ⋃ k : Fin 3, closedBall (slotDir k) (53 / 25) ∪ closedBall (21 / 5 * slotDir k) (53 / 25)

private theorem smul_mem_planeRegion {z : ℂ} (hz : z ∈ planeCore) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s • z ∈ planeRegion := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz
  have hsw : seen k (s • z) = s • seen k z := mul_smul_comm s _ z
  by_cases h3 : ‖s • z‖ < 3
  · exact Or.inl h3
  refine Or.inr ⟨k, ?_⟩
  rw [← norm_seen k, hsw] at h3
  rw [← norm_seen_sub, hsw]
  simp only [mem_union, mem_closedBall, dist_eq_norm] at hk
  rw [← norm_seen_sub k z (21 / 5), ← one_mul (slotDir k), ← norm_seen_sub] at hk
  set w := seen k z
  have h9 : 9 ≤ (s * w.re) ^ 2 + (s * w.im) ^ 2 := by
    have h := mul_self_le_mul_self (by norm_num) (not_lt.1 h3)
    rw [← sq ‖s • w‖, Complex.sq_norm, Complex.normSq_apply] at h
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at h
    linarith
  have key : ∀ {c : ℂ}, ‖w - c‖ ≤ 53 / 25 →
      |w.re - c.re| ≤ 53 / 25 ∧ |w.im - c.im| ≤ 53 / 25 ∧
        (w.re - c.re) ^ 2 + (w.im - c.im) ^ 2 ≤ (53 / 25) ^ 2 := fun {c} h =>
    ⟨(by rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans h),
      (by rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans h), by
        have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h'
        linarith⟩
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  obtain ⟨hs0, hs1⟩ := hs
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs1
  rcases hk with hk | hk
  · obtain ⟨hx, hy, hsq⟩ := key hk
    simp only [Complex.one_re, Complex.one_im, sub_zero] at hx hy hsq
    rw [abs_le] at hx hy
    left
    refine ⟨?_, by nlinarith, ?_⟩
    · rcases eq_or_lt_of_le hs0 with rfl | hs0'
      · nlinarith
      · refine mul_pos hs0' ?_
        nlinarith [mul_nonneg (sub_nonneg.2 hs2) (add_nonneg (sq_nonneg w.re) (sq_nonneg w.im))]
    · rw [abs_lt]
      constructor <;> nlinarith
  · obtain ⟨hx, hy, hsq⟩ := key hk
    norm_num at hx hy hsq
    rw [abs_le] at hx hy
    have hy' : |s * w.im| < 11 / 5 := by rw [abs_lt]; constructor <;> nlinarith
    rcases lt_or_ge (s * w.re) (7 / 2) with h | h
    · refine Or.inl ⟨?_, h, hy'⟩
      rcases eq_or_lt_of_le hs0 with rfl | hs0'
      · nlinarith
      · exact mul_pos hs0' (by linarith)
    rcases lt_or_ge (s * w.re) (26 / 5) with h' | h'
    · exact Or.inr (Or.inr ⟨by linarith, h', hy'⟩)
    · refine Or.inr (Or.inl ?_)
      have h4 : (s * w.re - 26 / 5) ^ 2 ≤ (28 / 25) ^ 2 := sq_le_sq' (by linarith) (by nlinarith)
      have h5 : (s * w.im) ^ 2 ≤ (53 / 25) ^ 2 := sq_le_sq' (by nlinarith) (by nlinarith)
      refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
      nlinarith

/-- A point of height less than `1` over the region, outside the closed holes, lies in the region
of the flat Y-clasper. -/
private theorem mem_flatYDomain {p : ℝ × ℂ} (hh : |p.1| < 1) (hp : p.2 ∈ planeRegion)
    (hole : ∀ k : Fin 3, 2 / 5 < ‖p.2 - 26 / 5 * slotDir k‖) : p ∈ flatYDomain := by
  have hleaf : ∀ k : Fin 3, ((p.1, 26 / 5 - seen k p.2) : ℝ × ℂ) ∈ diskLeafDomain →
      p ∈ flatYDomain := fun k hk => by
    refine mem_iUnion.2 ⟨Sum.inl k, (p.1, 26 / 5 - seen k p.2), ⟨hk, ?_⟩, ?_⟩
    · show 2 / 5 < ‖26 / 5 - seen k p.2‖
      rw [norm_sub_rev, norm_seen_sub]
      exact hole k
    · show slotRot k (stdFlip false (p.1, 26 / 5 - seen k p.2)) = p
      simp [slotRot, stdFlip, slotDir_mul_seen]
  have hnode : p ∈ nodeDomain → p ∈ flatYDomain := fun h =>
    mem_iUnion.2 ⟨Sum.inr (Sum.inr 0), p, h, rfl⟩
  rcases hp with h | ⟨k, h | h | ⟨h1, h2, h3⟩⟩
  · exact hnode (Or.inl ⟨hh, h⟩)
  · exact hnode (Or.inr (mem_iUnion.2 ⟨k, (p.1, seen k p.2), ⟨hh, h⟩,
      Prod.ext rfl (slotDir_mul_seen k p.2)⟩))
  · refine hleaf k (Or.inl ⟨hh, ?_⟩)
    show ‖26 / 5 - seen k p.2‖ < 3
    rwa [norm_sub_rev, norm_seen_sub]
  · refine hleaf k (Or.inr ⟨hh, ?_, ?_, ?_⟩) <;> norm_num <;> linarith

/-- The region of the flat Y-clasper misses the three lines. -/
theorem flatYDomain_subset_flatYPunctured : flatYDomain ⊆ flatYPunctured := by
  intro p hp j hj
  obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
  rcases c with k | d | v
  · obtain ⟨hq, h2⟩ := hq
    have e : slotDir k * (26 / 5 - q.2) = 26 / 5 * slotDir j := by
      simpa [flatYChart, slotRot, stdFlip] using hj
    have e2 : (26 / 5 : ℂ) - q.2 = seen k (((26 / 5 : ℝ) : ℂ) * slotDir j) := by
      rw [← seen_slotDir_mul k (26 / 5 - q.2), e]
      norm_num
    by_cases hkj : k = j
    · subst hkj
      rw [mul_comm _ (slotDir k), seen_slotDir_mul] at e2
      norm_num at e2
      rw [e2, norm_zero] at h2
      norm_num at h2
    · have e3 : (26 / 5 : ℝ) - q.2.re = -(13 / 5) := by
        have h := congrArg Complex.re e2
        rw [re_seen_of_ne hkj] at h
        norm_num at h
        linarith
      rcases hq with ⟨-, hn⟩ | ⟨-, -, hr, -⟩
      · linarith [Complex.re_le_norm q.2]
      · linarith
  · exact d.elim0
  · have hj' : q.2 = 26 / 5 * slotDir j := hj
    rcases hq with ⟨-, hn⟩ | hq
    · rw [hj', norm_mul, norm_slotDir] at hn
      norm_num at hn
    · obtain ⟨k, r, ⟨-, hr0, hr, -⟩, rfl⟩ := mem_iUnion.1 hq
      have e : r.2 = seen k (((26 / 5 : ℝ) : ℂ) * slotDir j) := by
        rw [← seen_slotDir_mul k r.2]
        norm_num
        exact congrArg (seen k) hj'
      by_cases hkj : k = j
      · subst hkj
        rw [e, mul_comm _ (slotDir k), seen_slotDir_mul] at hr
        norm_num at hr
      · rw [e, re_seen_of_ne hkj] at hr0
        norm_num at hr0

/-- The solid tori of the flat Y-clasper lie in the open set around them. -/
theorem flatYTube_mem_flatYTubeRegion (c : Bool × Fin 3) (p : ℝ × ℂ) :
    flatYTube c p ∈ flatYTubeRegion := by
  obtain ⟨t, w⟩ := p
  have hw := norm_discCompress_le_two w
  set v := discCompress w
  have hre := abs_le.1 ((Complex.abs_re_le_norm v).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm v).trans hw)
  obtain ⟨h1, -, -⟩ := stdTube_coords t v
  have hh : |(stdTube (t, v)).1| < 9 / 20 := by
    rw [h1, abs_lt]
    constructor <;> linarith [Real.sin_le_one (3 * t), Real.neg_one_le_sin (3 * t)]
  have hr : |‖(stdTube (t, v)).2 - 1‖ - 2| < 3 / 25 := by
    rw [show (stdTube (t, v)).2 - 1 =
      ((2 + v.re / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) from add_sub_cancel_left _ _,
      norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), abs_lt]
    constructor <;> linarith
  obtain ⟨b, k⟩ := c
  cases b
  · refine ⟨hh, k, Or.inl ?_⟩
    show |‖slotDir k * (stdTube (t, v)).2 - slotDir k‖ - 2| < 3 / 25
    rwa [← mul_sub_one, norm_mul, norm_slotDir, one_mul]
  · have e : flatYTube (true, k) (t, w) =
        slotRot k (stdFlip false (slotRot 0 (stdTube (t, v)))) := rfl
    rw [e, show slotRot 0 (stdTube (t, v)) = stdTube (t, v) by simp [slotRot, slotDir_zero]]
    refine ⟨by simpa [slotRot, stdFlip] using hh, k, Or.inr ?_⟩
    show |‖slotDir k * (stdFlip false (stdTube (t, v))).2 - 21 / 5 * slotDir k‖ - 2| < 3 / 25
    rw [mul_comm (21 / 5 : ℂ), ← mul_sub, norm_mul, norm_slotDir, one_mul]
    simp only [stdFlip, Bool.false_eq_true, if_false]
    rw [← norm_neg, show -(26 / 5 - (stdTube (t, v)).2 - 21 / 5 : ℂ) = (stdTube (t, v)).2 - 1 by ring]
    exact hr

/-! ### Pushing a hole open -/

/-- The distance from the centre of a hole after the push. -/
private def holeRadius (r : ℝ) : ℝ := -radiusSqueeze (-(17 / 20)) (21 / 50) (-r)

private theorem holeRadius_ge (r : ℝ) : 43 / 100 ≤ holeRadius r := by
  have := radiusSqueeze_le (a := -(17 / 20)) (η := (21 / 50 : ℝ)) (by norm_num) (-r)
  rw [holeRadius]
  linarith

private theorem holeRadius_of_ge {r : ℝ} (h : 17 / 20 ≤ r) : holeRadius r = r := by
  rw [holeRadius, radiusSqueeze_of_le (by norm_num) (by linarith), neg_neg]

private theorem strictMono_holeRadius : StrictMono holeRadius := fun _ _ h =>
  neg_lt_neg (strictMono_radiusSqueeze _ (by norm_num) (neg_lt_neg h))

/-- The push of the hole about `c`. -/
private def holePush (c z : ℂ) : ℂ := c + radialMap (fun _ => holeRadius) (z - c)

private theorem holeRadius_pos : ∀ (u : ℂ) (r : ℝ), ‖u‖ = 1 → 0 < r → 0 < holeRadius r :=
  fun _ r _ _ => lt_of_lt_of_le (by norm_num) (holeRadius_ge r)

private theorem smooth_holeRadius : ∀ (u : ℂ) (r : ℝ), ‖u‖ = 1 → 0 < r →
    ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => holeRadius q.2) (u, r) := fun _ _ _ _ =>
  ((contDiff_const.add (contDiff_const.mul (contDiff_compressProfile.comp
    (((contDiff_snd.neg).sub contDiff_const).div_const _)))).neg).contDiffAt

private theorem holePush_of_le {c z : ℂ} (h : 17 / 20 ≤ ‖z - c‖) : holePush c z = z := by
  rw [holePush, radialMap, holeRadius_of_ge h,
    div_self (ne_of_gt (lt_of_lt_of_le (by norm_num) h)), one_smul, add_sub_cancel]

private theorem norm_holePush_sub {c z : ℂ} (h : z ≠ c) :
    ‖holePush c z - c‖ = holeRadius ‖z - c‖ := by
  rw [holePush, add_sub_cancel_left, norm_radialMap holeRadius_pos (sub_ne_zero.2 h)]

private theorem holePush_injOn (c : ℂ) : InjOn (holePush c) {c}ᶜ := fun _ hz _ hw h =>
  sub_left_inj.1 (radialMap_injOn holeRadius_pos (fun _ _ => strictMono_holeRadius.strictMonoOn _)
    (sub_ne_zero.2 hz) (sub_ne_zero.2 hw) (add_left_cancel h))

private theorem smooth_holePush {c z : ℂ} (h : z ≠ c) :
    ContDiffAt ℝ ∞ (holePush c) z ∧ 0 < (fderiv ℝ (holePush c) z).det := by
  have hz := sub_ne_zero.2 h
  have hs : ContDiffAt ℝ ∞ (radialMap fun _ => holeRadius) (z - c) :=
    contDiffAt_radialMap smooth_holeRadius hz
  refine ⟨contDiffAt_const.add (hs.comp z (contDiffAt_id.sub contDiffAt_const)), ?_⟩
  have hd : HasFDerivAt (holePush c) (fderiv ℝ (radialMap fun _ => holeRadius) (z - c)) z := by
    have h1 := ((hs.differentiableAt (by simp)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const c)).const_add c
    rwa [ContinuousLinearMap.comp_id] at h1
  rw [hd.fderiv]
  refine det_fderiv_radialMap_pos holeRadius_pos smooth_holeRadius (fun _ r _ _ => ?_) hz
  obtain ⟨d, hd0, hd'⟩ := exists_hasDerivAt_radiusSqueeze (-(17 / 20))
    (η := (21 / 50 : ℝ)) (by norm_num) (-r)
  refine ⟨d, hd0, ?_⟩
  exact ((hd'.comp r (hasDerivAt_id r).neg).neg).congr_deriv (by ring)

/-- The centre of the hole of a leaf. -/
private def hole (k : Fin 3) : ℂ := 26 / 5 * slotDir k

/-- A push either fixes a point or leaves it near its centre. -/
private theorem holePush_cases {c z : ℂ} (h : z ≠ c) :
    holePush c z = z ∨ ‖holePush c z - c‖ ≤ 17 / 20 := by
  rcases le_or_gt (17 / 20) ‖z - c‖ with h' | h'
  · exact Or.inl (holePush_of_le h')
  · refine Or.inr ?_
    rw [norm_holePush_sub h, ← holeRadius_of_ge (le_refl (17 / 20))]
    exact strictMono_holeRadius.monotone h'.le

/-- The push of one hole keeps a point away from the other holes and in the region. -/
private theorem holePush_mem {i : Fin 3} {z : ℂ} (hz : z ∈ planeRegion) (hne : ∀ k, z ≠ hole k)
    (s : Finset (Fin 3)) (hs : ∀ k ∈ s, 43 / 100 ≤ ‖z - hole k‖) :
    holePush (hole i) z ∈ planeRegion ∧ (∀ k, holePush (hole i) z ≠ hole k) ∧
      ∀ k ∈ insert i s, 43 / 100 ≤ ‖holePush (hole i) z - hole k‖ := by
  have hi : 43 / 100 ≤ ‖holePush (hole i) z - hole i‖ :=
    (norm_holePush_sub (hne i)).symm ▸ holeRadius_ge _
  rcases holePush_cases (hne i) with he | he
  · rw [he] at hi ⊢
    exact ⟨hz, hne, Finset.forall_mem_insert .. |>.2 ⟨hi, hs⟩⟩
  · have hfar : ∀ k, 43 / 100 ≤ ‖holePush (hole i) z - hole k‖ := fun k => by
      by_cases hk : i = k
      · exact hk ▸ hi
      · have := lt_norm_sub_of_ne hk (26 / 5) (26 / 5) (holePush (hole i) z)
        norm_num at this
        simp only [hole] at he this ⊢
        linarith
    exact ⟨Or.inr ⟨i, Or.inr (Or.inl (he.trans_lt (by norm_num)))⟩,
      fun k e => by have := hfar k; rw [e, sub_self, norm_zero] at this; norm_num at this,
      fun k _ => hfar k⟩

/-- The three pushes, one after another. -/
private def holePushes (z : ℂ) : ℂ := holePush (hole 2) (holePush (hole 1) (holePush (hole 0) z))

private theorem holePushes_spec {z : ℂ} (hz : z ∈ planeRegion) (hne : ∀ k, z ≠ hole k) :
    (ContDiffAt ℝ ∞ holePushes z ∧ 0 < (fderiv ℝ holePushes z).det) ∧
      holePushes z ∈ planeRegion ∧ ∀ k, 2 / 5 < ‖holePushes z - hole k‖ := by
  obtain ⟨r0, n0, f0⟩ := holePush_mem (i := 0) hz hne ∅ (by simp)
  obtain ⟨r1, n1, f1⟩ := holePush_mem (i := 1) r0 n0 _ f0
  obtain ⟨r2, -, f2⟩ := holePush_mem (i := 2) r1 n1 _ f1
  refine ⟨?_, r2, fun k => lt_of_lt_of_le (by norm_num) (f2 k (by fin_cases k <;> simp))⟩
  obtain ⟨s0, d0⟩ := smooth_holePush (hne 0)
  obtain ⟨s1, d1⟩ := smooth_holePush (n0 1)
  obtain ⟨s2, d2⟩ := smooth_holePush (n1 2)
  refine ⟨s2.comp z (s1.comp z s0), ?_⟩
  have h := (s2.differentiableAt (by simp)).hasFDerivAt.comp z
    ((s1.differentiableAt (by simp)).hasFDerivAt.comp z (s0.differentiableAt (by simp)).hasFDerivAt)
  rw [show holePushes = holePush (hole 2) ∘ holePush (hole 1) ∘ holePush (hole 0) from rfl,
    h.fderiv]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos d2 (mul_pos d1 d0)

private theorem holePushes_injOn : InjOn holePushes {z | z ∈ planeRegion ∧ ∀ k, z ≠ hole k} := by
  rintro z ⟨hz, hne⟩ w ⟨hw, hne'⟩ h
  obtain ⟨r0, n0, -⟩ := holePush_mem (i := 0) hz hne ∅ (by simp)
  obtain ⟨r0', n0', -⟩ := holePush_mem (i := 0) hw hne' ∅ (by simp)
  obtain ⟨-, n1, -⟩ := holePush_mem (i := 1) r0 n0 ∅ (by simp)
  obtain ⟨-, n1', -⟩ := holePush_mem (i := 1) r0' n0' ∅ (by simp)
  exact holePush_injOn _ (hne 0) (hne' 0)
    (holePush_injOn _ (n0 1) (n0' 1) (holePush_injOn _ (n1 2) (n1' 2) h))

/-- The points over the six annuli are moved by none of the pushes, and lie in the core. -/
private theorem annulus_spec {z : ℂ} {k : Fin 3}
    (h : |‖z - slotDir k‖ - 2| < 3 / 25 ∨ |‖z - 21 / 5 * slotDir k‖ - 2| < 3 / 25) :
    z ∈ planeCore ∧ ∀ i, 17 / 20 ≤ ‖z - hole i‖ := by
  simp only [abs_lt] at h
  constructor
  · refine mem_iUnion.2 ⟨k, ?_⟩
    simp only [mem_union, mem_closedBall, dist_eq_norm]
    rcases h with h | h
    · exact Or.inl (by linarith [h.2])
    · exact Or.inr (by linarith [h.2])
  intro i
  by_cases hi : k = i
  · subst hi
    rcases h with h | h
    · have := norm_sub_norm_le (slotDir k - hole k) (slotDir k - z)
      rw [sub_sub_sub_cancel_left, norm_sub_rev (slotDir k) z] at this
      have e : ‖slotDir k - hole k‖ = 21 / 5 := by
        rw [hole, show slotDir k - 26 / 5 * slotDir k = -(21 / 5) * slotDir k by ring, norm_mul,
          norm_slotDir]
        norm_num
      linarith [h.2]
    · have := norm_sub_norm_le (z - 21 / 5 * slotDir k) (hole k - 21 / 5 * slotDir k)
      rw [sub_sub_sub_cancel_right] at this
      have e : ‖hole k - 21 / 5 * slotDir k‖ = 1 := by
        rw [hole, show 26 / 5 * slotDir k - 21 / 5 * slotDir k = slotDir k by ring, norm_slotDir]
      linarith [h.1]
  · rcases h with h | h
    · have := lt_norm_sub_of_ne hi 1 (26 / 5) z
      norm_num [hole] at this h ⊢
      linarith [h.2]
    · have := lt_norm_sub_of_ne hi (21 / 5) (26 / 5) z
      norm_num [hole] at this h ⊢
      linarith [h.2]

/-- **The squeeze into the region of the flat Y-clasper**: an orientation-preserving embedding of
space less the three lines, which is the identity on the open set around the solid tori. -/
theorem exists_flatYSqueeze :
    ∃ S : ℝ × ℂ → ℝ × ℂ, InjOn S flatYPunctured ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ S flatYPunctured ∧
      (∀ p ∈ flatYPunctured, stdOr.PreservesAt stdOr S p) ∧
      MapsTo S flatYPunctured flatYDomain ∧ EqOn S id flatYTubeRegion := by
  have hcore : IsCompact planeCore :=
    isCompact_iUnion fun k => (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  obtain ⟨g, hg, hginj, hgd, hgU, hgK⟩ := exists_planeSqueeze isOpen_planeRegion
    (Or.inl (by simp)) hcore fun z hz s hs => smul_mem_planeRegion hz hs
  have hgc : ∀ k, g (hole k) = hole k := fun k => hgK <| mem_iUnion.2 ⟨k, Or.inr <| by
    rw [mem_closedBall, dist_eq_norm, hole,
      show 26 / 5 * slotDir k - 21 / 5 * slotDir k = slotDir k by ring, norm_slotDir]
    norm_num⟩
  have hgne : ∀ p ∈ flatYPunctured, ∀ k, g p.2 ≠ hole k := fun p hp k e =>
    hp k (hginj (e.trans (hgc k).symm))
  let S : ℝ × ℂ → ℝ × ℂ :=
    (fun q => (q.1, holePushes q.2)) ∘ heightMap (heightSqueeze (9 / 20)) ∘ fun q => (q.1, g q.2)
  have hS : ∀ p, S p = (heightSqueeze (9 / 20) p.1, holePushes (g p.2)) := fun p => rfl
  have hpos : ∀ p ∈ flatYPunctured, SmoothPosAt S p := fun p hp => by
    obtain ⟨⟨hs, hd⟩, -, -⟩ := holePushes_spec (hgU p.2) (hgne p hp)
    exact (smoothPosAt_planeMap (p := (heightSqueeze (9 / 20) p.1, g p.2)) hs hd).comp
      ((smoothPosAt_heightMap (contDiff_heightSqueeze _)
        (exists_hasDerivAt_heightSqueeze (by norm_num)) _).comp
        (smoothPosAt_planeMap hg.contDiffAt (hgd p.2)))
  refine ⟨S, fun p hp q hq h => ?_, fun p hp => (hpos p hp).contMDiffAt.contMDiffWithinAt,
    fun p hp => (hpos p hp).preservesAt, fun p hp => ?_, ?_⟩
  · rw [hS, hS, Prod.mk.injEq] at h
    exact Prod.ext ((strictMono_heightSqueeze (by norm_num)).injective h.1)
      (hginj (holePushes_injOn ⟨hgU _, hgne p hp⟩ ⟨hgU _, hgne q hq⟩ h.2))
  · obtain ⟨-, hr, hh⟩ := holePushes_spec (hgU p.2) (hgne p hp)
    rw [hS]
    refine mem_flatYDomain ?_ hr hh
    have := abs_heightSqueeze_le (r := 9 / 20) (by norm_num) p.1
    show |heightSqueeze (9 / 20) p.1| < 1
    linarith
  · rintro p ⟨hh, k, hk⟩
    obtain ⟨hmem, hfar⟩ := annulus_spec hk
    rw [hS, hgK hmem, heightSqueeze_of_abs_le (by norm_num) hh.le, holePushes, id_eq,
      holePush_of_le (hfar 0), holePush_of_le (hfar 1), holePush_of_le (hfar 2), id_eq]

end Clasper

end
