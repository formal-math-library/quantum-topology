/-
A compact set outside which the surgery map of the clasp is the identity, and the surgery maps
of the clasps at the three slots of a node, performed together.
-/
import Canon.Lemmas.Clasper.HopfClasp
import Canon.Lemmas.Clasper.LeafLoops
import Canon.Lemmas.Clasper.SurgeryGlue
import Mathlib.RingTheory.Complex

/-!
# The support of the surgery map of the clasp

The surgery map `Clasper.claspSurgery` of the clasp moves only points of the compact set
`Clasper.claspSupport`: the closed standard tube around the first core together with a closed
box on the side `2 ≤ Re ζ`, which contains the bridge and the tube around the second core.  The
images of this set under the rotations to the three slots of a node are pairwise disjoint, so
that the surgery maps of the three clasps at a node, `Clasper.slotSurgery k`, can be performed
together.

## Main definitions and results

* `Clasper.claspSupport`, `Clasper.claspSurgery_of_not_mem_claspSupport`,
  `Clasper.isCompact_claspSupport`: the compact set and the support of the surgery map.
* `Clasper.disjoint_slotRot_claspSupport`: the rotated copies are pairwise disjoint.
* `Clasper.slotSurgery`, `Clasper.slotTube`, `Clasper.slotNu`: the surgery map, the two standard
  tubes and the two new solid tori of the clasp, rotated to the slot `k`.
* `Clasper.exists_slotSurgery`: one map which is `slotSurgery k` near the clasp at the slot `k`
  for each of the three slots, and which satisfies the conditions on a surgery map with the six
  tubes and the six new solid tori.
-/

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Clasper

/-! ### The closed set -/

/-- The closed box `|h| ≤ 1`, `2 ≤ Re ζ ≤ 41/5`, `|Im ζ| ≤ 3`: it contains the bridge of the
clasp and the standard tube around its second core. -/
def claspBox : Set (ℝ × ℂ) :=
  {q | |q.1| ≤ 1 ∧ 2 ≤ q.2.re ∧ q.2.re ≤ 41 / 5 ∧ |q.2.im| ≤ 3}

/-- The closed set outside which the surgery map of the clasp is the identity: the closed
standard tube around the first core together with the box `claspBox`. -/
def claspSupport : Set (ℝ × ℂ) :=
  stdTube '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1) ∪ claspBox

/-- The box is closed. -/
theorem isClosed_claspBox : IsClosed claspBox := by
  have h1 : Continuous fun q : ℝ × ℂ => |q.1| := continuous_fst.abs
  have h2 : Continuous fun q : ℝ × ℂ => q.2.re := Complex.continuous_re.comp continuous_snd
  have h3 : Continuous fun q : ℝ × ℂ => |q.2.im| :=
    (Complex.continuous_im.comp continuous_snd).abs
  exact (isClosed_le h1 continuous_const).inter ((isClosed_le continuous_const h2).inter
    ((isClosed_le h2 continuous_const).inter (isClosed_le h3 continuous_const)))

/-- The closed standard tube is the image of a compact set. -/
theorem stdTube_image_closedBall :
    stdTube '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1) =
      stdTube '' (Set.Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) 1) := by
  refine Set.Subset.antisymm ?_ (Set.image_mono (Set.prod_mono (Set.subset_univ _) subset_rfl))
  rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨(t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi), w), ⟨⟨?_, ?_⟩, hw⟩, ?_⟩
  · have := Int.floor_le (t / (2 * Real.pi))
    rw [le_div_iff₀ hpi] at this
    show 0 ≤ t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi)
    linarith
  · have := Int.lt_floor_add_one (t / (2 * Real.pi))
    rw [div_lt_iff₀ hpi] at this
    show t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) ≤ 2 * Real.pi
    linarith
  · exact stdTube_congr (Real.cos_sub_int_mul_two_pi t _) (Real.sin_sub_int_mul_two_pi t _) w

/-- The set `claspSupport` is compact. -/
theorem isCompact_claspSupport : IsCompact claspSupport := by
  refine IsCompact.union ?_ ?_
  · rw [stdTube_image_closedBall]
    exact (isCompact_Icc.prod (isCompact_closedBall 0 1)).image contDiff_stdTube.continuous
  · refine Metric.isCompact_of_isClosed_isBounded isClosed_claspBox
      ((Metric.isBounded_closedBall (x := (0 : ℝ × ℂ)) (r := 12)).subset ?_)
    rintro q ⟨h1, h2, h3, h4⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    refine ⟨by rw [Real.norm_eq_abs]; linarith, ?_⟩
    have h5 : ‖q.2‖ ≤ |q.2.re| + |q.2.im| := Complex.norm_le_abs_re_add_abs_im q.2
    have h6 : |q.2.re| ≤ 41 / 5 := abs_le.2 ⟨by linarith, h3⟩
    linarith

/-- The points with `2 ≤ Re ζ` of the neighbourhood of the clasper lie in the box. -/
theorem mem_claspBox_of_mem {q : ℝ × ℂ}
    (hq : q ∈ diskLeafDomain ∪ stdFlip false '' diskLeafDomain) (h2 : 2 ≤ q.2.re) :
    q ∈ claspBox := by
  have key : ∀ p ∈ diskLeafDomain, |p.1| < 1 ∧ -3 < p.2.re ∧ p.2.re < 7 / 2 ∧ |p.2.im| < 3 := by
    rintro p (⟨h1, h3⟩ | ⟨h1, h3, h4, h5⟩)
    · have hre := abs_le.1 ((Complex.abs_re_le_norm p.2).trans h3.le)
      have him := (Complex.abs_im_le_norm p.2).trans_lt h3
      have hre' := (Complex.abs_re_le_norm p.2).trans_lt h3
      rw [abs_lt] at hre'
      exact ⟨h1, hre'.1, by linarith [hre'.2], him⟩
    · exact ⟨h1, by linarith, h4, lt_of_lt_of_le h5 (by norm_num)⟩
  rcases hq with hq | ⟨p, hp, rfl⟩
  · obtain ⟨a1, -, a3, a4⟩ := key q hq
    exact ⟨a1.le, h2, by linarith, a4.le⟩
  · obtain ⟨a1, a2, -, a4⟩ := key p hp
    rw [stdFlip_false_apply] at h2 ⊢
    have hre : ((26 / 5 : ℂ) - p.2).re = 26 / 5 - p.2.re := by simp
    have him : ((26 / 5 : ℂ) - p.2).im = -p.2.im := by simp
    refine ⟨a1.le, h2, ?_, ?_⟩
    · show ((26 / 5 : ℂ) - p.2).re ≤ 41 / 5
      rw [hre]
      linarith
    · show |((26 / 5 : ℂ) - p.2).im| ≤ 3
      rw [him, abs_neg]
      exact a4.le

/-- The surgery map of the clasp is the identity outside the closed set `claspSupport`. -/
theorem claspSurgery_of_not_mem_claspSupport {q : ℝ × ℂ} (hq : q ∉ claspSupport) :
    claspSurgery q = q := by
  by_contra hne
  by_cases h : ∃ p ∈ claspDom, claspXi p = q
  · obtain ⟨p, hp, rfl⟩ := h
    rw [claspSurgery_claspXi hp] at hne
    have hbox : p.2 ∈ slideBox := by
      by_contra hb
      exact hne (by rw [claspSlide_of_not_mem hb])
    apply hq
    by_cases hn : ‖p.2‖ ≤ 1
    · left
      rw [claspXi_eq_polar (by linarith)]
      exact ⟨(Complex.arg p.2, (‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))),
        ⟨Set.mem_univ _, by rw [mem_closedBall_zero_iff, norm_claspPolar_arg]; exact hn⟩, rfl⟩
    · right
      have hn1 : 1 < ‖p.2‖ := not_le.1 hn
      refine mem_claspBox_of_mem (claspXi_mem hp) ?_
      by_cases hn' : ‖p.2‖ < 21 / 20
      · rw [claspXi_eq_polar hn']
        show 2 ≤ (stdTube (Complex.arg p.2,
          (‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I)))).2.re
        rw [(stdTube_coords _ _).2.1]
        have hv0 : p.2 ≠ 0 := hp.1
        have hW : |((‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))).re| ≤ ‖p.2‖ :=
          (Complex.abs_re_le_norm _).trans (norm_claspPolar_arg p).le
        rw [abs_le] at hW
        obtain ⟨b1, -, b3⟩ := hbox
        rw [abs_le] at b3
        have hsq : ‖p.2‖ ^ 2 = p.2.re ^ 2 + p.2.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          ring
        have hre : 99 / 100 ≤ p.2.re := by
          by_contra hc
          have hc := not_le.1 hc
          nlinarith
        have hcos : Real.cos (Complex.arg p.2) * ‖p.2‖ = p.2.re := by
          rw [Complex.cos_arg hv0]
          field_simp
        have hc : 9 / 10 ≤ Real.cos (Complex.arg p.2) := by
          by_contra hc
          have hc := not_le.1 hc
          nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < ‖p.2‖)]
        nlinarith [mul_nonneg (by linarith [hW.1] : (0 : ℝ) ≤
          2 + ((‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))).re / 20 - 19 / 10)
          (by linarith : (0 : ℝ) ≤ Real.cos (Complex.arg p.2))]
      · have hs := mem_claspSector_of_le_norm hp.2 (not_lt.1 hn')
        rw [claspXi_eq_bridge hs]
        exact (two_lt_claspBridge_snd_re hs).le
  · exact hne (claspSurgery_of_not_mem h)

/-- The closed standard tube around the first core lies in `claspSupport`. -/
theorem stdTube_mem_claspSupport (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    stdTube (t, w) ∈ claspSupport :=
  Or.inl ⟨(t, w), ⟨Set.mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩

/-- The closed standard tube around the second core lies in `claspSupport`. -/
theorem stdFlip_stdTube_mem_claspSupport (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    stdFlip false (stdTube (t, w)) ∈ claspSupport := by
  right
  obtain ⟨a1, a2, a3⟩ := stdTube_coords t w
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hs3 := Real.sin_le_one (3 * t)
  have hs3' := Real.neg_one_le_sin (3 * t)
  have hc := Real.cos_le_one t
  have hc' := Real.neg_one_le_cos t
  have hs := Real.sin_le_one t
  have hs' := Real.neg_one_le_sin t
  have hρ : (0 : ℝ) ≤ 2 + w.re / 20 := by linarith [hre.1]
  rw [stdFlip_false_apply]
  have e1 : ((26 / 5 : ℂ) - (stdTube (t, w)).2).re = 26 / 5 - (stdTube (t, w)).2.re := by simp
  have e2 : ((26 / 5 : ℂ) - (stdTube (t, w)).2).im = -(stdTube (t, w)).2.im := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · show |(stdTube (t, w)).1| ≤ 1
    rw [a1, abs_le]
    constructor <;> linarith [him.1, him.2]
  · show 2 ≤ ((26 / 5 : ℂ) - (stdTube (t, w)).2).re
    rw [e1, a2]
    nlinarith [mul_nonneg hρ (sub_nonneg.2 hc)]
  · show ((26 / 5 : ℂ) - (stdTube (t, w)).2).re ≤ 41 / 5
    rw [e1, a2]
    nlinarith [mul_nonneg hρ (by linarith : (0 : ℝ) ≤ Real.cos t + 1)]
  · show |((26 / 5 : ℂ) - (stdTube (t, w)).2).im| ≤ 3
    rw [e2, a3, abs_neg, abs_le]
    constructor
    · nlinarith [mul_nonneg hρ (by linarith : (0 : ℝ) ≤ Real.sin t + 1)]
    · nlinarith [mul_nonneg hρ (sub_nonneg.2 hs)]

/-! ### The rotated copies are disjoint -/

/-- A point of the box at one slot is not a point of the closed set at another slot. -/
theorem slotRot_claspBox_ne {k k' : Fin 3} (h : k ≠ k') {q q' : ℝ × ℂ} (hq : q ∈ claspBox)
    (hq' : q' ∈ claspSupport) : slotRot k q ≠ slotRot k' q' := by
  intro heq
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hr2 : Real.sqrt 3 ≤ 7 / 4 := by nlinarith
  have hsnd : slotDir k * q.2 = slotDir k' * q'.2 := congrArg Prod.snd heq
  have hk0 : slotDir k ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨-, b2, -, -⟩ := hq
  have main : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      q.2 = (⟨-1 / 2, σ * (Real.sqrt 3 / 2)⟩ : ℂ) * q'.2 → False := by
    intro σ hσ hz
    have hR : q.2.re = -1 / 2 * q'.2.re - σ * (Real.sqrt 3 / 2) * q'.2.im := by
      rw [hz, Complex.mul_re]
    rw [hR] at b2
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rcases hq' with ⟨⟨t', w'⟩, ⟨-, hw'⟩, rfl⟩ | ⟨-, c2, -, c4⟩
    · obtain ⟨-, a2, a3⟩ := stdTube_coords t' w'
      obtain ⟨hρ1, hρ2, -⟩ := stdTube_radius_mem
        ((mem_closedBall_zero_iff.1 hw').trans (by norm_num : (1 : ℝ) ≤ 2))
      rw [a2, a3] at b2
      have e1 := Real.cos_sq_add_sin_sq t'
      set c := Real.cos t'
      set s := Real.sin t'
      set u : ℝ := -1 / 2 * c - σ * (Real.sqrt 3 / 2) * s with hu
      have hu2 : u ^ 2 ≤ 1 := by
        have : 1 - u ^ 2 = (Real.sqrt 3 / 2 * c - σ * (1 / 2) * s) ^ 2 := by
          rw [hu]
          linear_combination (-1 : ℝ) * e1 - s ^ 2 * hσ2 - (c ^ 2 + σ ^ 2 * s ^ 2) / 4 * hr
        nlinarith [sq_nonneg (Real.sqrt 3 / 2 * c - σ * (1 / 2) * s)]
      have hu1 : u ≤ 1 := by
        by_contra hc
        have hc := not_le.1 hc
        nlinarith [sq_nonneg (u - 1)]
      have hb : 2 ≤ -1 / 2 + (2 + w'.re / 20) * u := by
        rw [hu]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hu1 (by linarith : (0 : ℝ) ≤ 2 + w'.re / 20)]
    · rw [abs_le] at c4
      rcases hσ with rfl | rfl
      · nlinarith [mul_nonneg hr0 (by linarith [c4.1] : (0 : ℝ) ≤ q'.2.im + 3)]
      · nlinarith [mul_nonneg hr0 (sub_nonneg.2 c4.2)]
  rcases slotDir_eq_mul_of_ne h with hk | hk
  · rw [hk, mul_assoc] at hsnd
    refine main 1 (Or.inl rfl) ?_
    rw [one_mul]
    exact mul_left_cancel₀ hk0 hsnd
  · rw [hk, mul_assoc] at hsnd
    refine main (-1) (Or.inr rfl) ?_
    rw [neg_one_mul]
    exact mul_left_cancel₀ hk0 hsnd

/-- The images of the closed set `claspSupport` under the rotations to two distinct slots of a
node are disjoint. -/
theorem disjoint_slotRot_claspSupport {k k' : Fin 3} (h : k ≠ k') :
    Disjoint (slotRot k '' claspSupport) (slotRot k' '' claspSupport) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', heq⟩
  rcases hq with ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ | hq
  · rcases hq' with ⟨⟨t', w'⟩, ⟨-, hw'⟩, rfl⟩ | hq'
    · exact slotRot_stdTube_ne_of_ne h t t'
        ((mem_closedBall_zero_iff.1 hw).trans (by norm_num))
        ((mem_closedBall_zero_iff.1 hw').trans (by norm_num)) heq.symm
    · exact slotRot_claspBox_ne h.symm hq'
        (stdTube_mem_claspSupport t (mem_closedBall_zero_iff.1 hw)) heq
  · exact slotRot_claspBox_ne h hq hq' heq.symm

/-! ### The clasp at a slot of a node -/

/-- The directions of the slots have norm one. -/
theorem slotDir_mul_conj (k : Fin 3) : slotDir k * (starRingEnd ℂ) (slotDir k) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold slotDir
  rw [Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The inverse of the rotation to the slot `k`. -/
def slotRotInv (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, (starRingEnd ℂ) (slotDir k) * p.2)

/-- The rotation to a slot undoes its inverse. -/
theorem slotRot_slotRotInv (k : Fin 3) (p : ℝ × ℂ) : slotRot k (slotRotInv k p) = p := by
  refine Prod.ext rfl ?_
  show slotDir k * ((starRingEnd ℂ) (slotDir k) * p.2) = p.2
  rw [← mul_assoc, slotDir_mul_conj, one_mul]

/-- The inverse of the rotation to a slot undoes the rotation. -/
theorem slotRotInv_slotRot (k : Fin 3) (p : ℝ × ℂ) : slotRotInv k (slotRot k p) = p := by
  refine Prod.ext rfl ?_
  show (starRingEnd ℂ) (slotDir k) * (slotDir k * p.2) = p.2
  rw [← mul_assoc, mul_comm _ (slotDir k), slotDir_mul_conj, one_mul]

/-- A point is the rotated image of its image under the inverse rotation only. -/
theorem slotRot_eq_iff (k : Fin 3) {p q : ℝ × ℂ} : slotRot k p = q ↔ p = slotRotInv k q :=
  ⟨fun h => by rw [← h, slotRotInv_slotRot], fun h => by rw [h, slotRot_slotRotInv]⟩

/-- The image of a set under the rotation to a slot is its preimage under the inverse. -/
theorem mem_slotRot_image (k : Fin 3) {S : Set (ℝ × ℂ)} {p : ℝ × ℂ} :
    p ∈ slotRot k '' S ↔ slotRotInv k p ∈ S :=
  ⟨fun ⟨q, hq, e⟩ => by rw [← e, slotRotInv_slotRot]; exact hq,
    fun h => ⟨_, h, slotRot_slotRotInv k p⟩⟩

/-- Multiplication of the plane coordinate by a nonzero complex number is smooth with positive
Jacobian determinant. -/
theorem smoothPosAt_mulSnd {a : ℂ} (ha : a ≠ 0) (z : ℝ × ℂ) :
    SmoothPosAt (fun p : ℝ × ℂ => (p.1, a * p.2)) z := by
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, a * p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (a • ContinuousLinearMap.snd ℝ ℝ ℂ)) z :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul a)
  refine ⟨(contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffAt, ?_⟩
  rw [hd.fderiv]
  have h3 : (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (a • ContinuousLinearMap.snd ℝ ℝ ℂ) :
      ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
      LinearMap.prodMap LinearMap.id (Algebra.lmul ℝ ℂ a) := by
    ext p <;> simp
  rw [ContinuousLinearMap.det, h3, LinearMap.det_prodMap, LinearMap.det_id, ← Algebra.norm_apply,
    Algebra.norm_complex_apply, one_mul]
  exact Complex.normSq_pos.2 ha

/-- The rotation to a slot is smooth with positive Jacobian determinant. -/
theorem smoothPosAt_slotRot (k : Fin 3) (z : ℝ × ℂ) : SmoothPosAt (slotRot k) z :=
  smoothPosAt_mulSnd (Complex.exp_ne_zero _) z

/-- The inverse of the rotation to a slot is smooth with positive Jacobian determinant. -/
theorem smoothPosAt_slotRotInv (k : Fin 3) (z : ℝ × ℂ) : SmoothPosAt (slotRotInv k) z :=
  smoothPosAt_mulSnd ((map_ne_zero (starRingEnd ℂ)).2 (Complex.exp_ne_zero _)) z

/-- The surgery map of the clasp at the slot `k` of a node: the surgery map of the clasp,
conjugated by the rotation to the slot. -/
def slotSurgery (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ := slotRot k (claspSurgery (slotRotInv k p))

/-- The standard tubes of the clasp at the slots of a node: for the end `false` of the edge at
the slot `k` the standard tube rotated to the slot, for the end `true` its image under the half
turn of the band, rotated to the slot. -/
def slotTube (x : Fin 3 × Bool) (p : ℝ × ℂ) : ℝ × ℂ :=
  slotRot x.1 (if x.2 then stdFlip false (stdTube p) else stdTube p)

/-- The new solid tori of the surgery on the clasp at the slots of a node. -/
def slotNu (x : Fin 3 × Bool) (p : ℝ × ℂ) : ℝ × ℂ := slotRot x.1 (claspNu (0, x.2) p)

/-- The cores of the two tubes at the slot `k` are the rotated cores of the clasp. -/
theorem mem_tubeCores_slotTube {k : Fin 3} {p : ℝ × ℂ} :
    p ∈ GraphClasper.tubeCores (fun b : Bool => slotTube (k, b)) ↔
      slotRotInv k p ∈ claspCores := by
  rw [mem_claspCores]
  simp only [GraphClasper.tubeCores, Set.mem_iUnion, Set.mem_range, slotTube]
  constructor
  · rintro ⟨b, t, ht⟩
    cases b
    · exact Or.inl ⟨t, (slotRot_eq_iff k).1 (by simpa using ht)⟩
    · exact Or.inr ⟨t, (slotRot_eq_iff k).1 (by simpa using ht)⟩
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact ⟨false, t, by simpa using (slotRot_eq_iff k).2 ht⟩
    · exact ⟨true, t, by simpa using (slotRot_eq_iff k).2 ht⟩

/-- The surgery map at the slot `k` is the identity outside the rotated closed set. -/
theorem slotSurgery_of_not_mem (k : Fin 3) {p : ℝ × ℂ} (hp : p ∉ slotRot k '' claspSupport) :
    slotSurgery k p = p := by
  rw [slotSurgery, claspSurgery_of_not_mem_claspSupport fun h => hp ((mem_slotRot_image k).2 h),
    slotRot_slotRotInv]

/-- There is a compact subset `K` of the neighbourhood of the clasper such that the surgery map
at each slot `k` is the identity outside the rotated copy of `K`. -/
theorem exists_isCompact_slotSurgery :
    ∃ K : Set (ℝ × ℂ), IsCompact K ∧ K ⊆ diskLeafDomain ∪ stdFlip false '' diskLeafDomain ∧
      ∀ (k : Fin 3) (p : ℝ × ℂ), p ∉ slotRot k '' K → slotSurgery k p = p := by
  obtain ⟨K, hK, hKN, hid⟩ := exists_isCompact_claspSurgery_nhd
  refine ⟨K, hK, hKN, fun k p hp => ?_⟩
  rw [slotSurgery, hid _ fun h => hp ((mem_slotRot_image k).2 h), slotRot_slotRotInv]

/-- The closed standard tubes at the slot `k` lie in the rotated closed set. -/
theorem slotTube_mem (x : Fin 3 × Bool) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    slotTube x (t, w) ∈ slotRot x.1 '' claspSupport := by
  obtain ⟨k, b⟩ := x
  cases b
  · exact ⟨_, stdTube_mem_claspSupport t hw, rfl⟩
  · exact ⟨_, stdFlip_stdTube_mem_claspSupport t hw, rfl⟩

/-- The standard tubes at the slot `k`, punctured along their cores, do not meet the cores. -/
theorem slotTube_not_mem_cores (k : Fin 3) (b : Bool) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2)
    (h0 : w ≠ 0) : slotTube (k, b) (t, w) ∉ GraphClasper.tubeCores fun b => slotTube (k, b) := by
  rw [mem_tubeCores_slotTube]
  have hr : 0 < ‖w‖ := norm_pos_iff.2 h0
  have hw' : w = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w).symm
  have hn : ‖(‖w‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ≤ 2 := by
    rw [norm_ofReal_mul_exp hr]
    exact hw
  have h0' : (‖w‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := by
    rw [← norm_pos_iff, norm_ofReal_mul_exp hr]
    exact hr
  have e : stdTube (t, w) =
      claspPolar (-Complex.arg w, (‖w‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    rw [← stdTube_eq_claspPolar hr, ← hw']
  cases b
  · show slotRotInv k (slotRot k (stdTube (t, w))) ∉ claspCores
    rw [slotRotInv_slotRot, e]
    exact claspPolar_not_mem_cores h0' hn
  · show slotRotInv k (slotRot k (stdFlip false (stdTube (t, w)))) ∉ claspCores
    rw [slotRotInv_slotRot, e]
    exact stdFlip_claspPolar_not_mem_cores h0' hn

/-- The surgery map at the slot `k` is smooth with positive Jacobian determinant off the cores
of its two tubes. -/
theorem smoothPosAt_slotSurgery (k : Fin 3) {p : ℝ × ℂ}
    (hp : p ∉ GraphClasper.tubeCores fun b => slotTube (k, b)) : SmoothPosAt (slotSurgery k) p :=
  (smoothPosAt_slotRot k _).comp
    ((smoothPosAt_claspSurgery fun h => hp (mem_tubeCores_slotTube.2 h)).comp
      (smoothPosAt_slotRotInv k p))

/-- The surgery map at the slot `k` is injective off the cores of its two tubes. -/
theorem injOn_slotSurgery (k : Fin 3) :
    Set.InjOn (slotSurgery k) (GraphClasper.tubeCores fun b => slotTube (k, b))ᶜ := by
  intro p hp p' hp' h
  have h1 := slotRot_injective k h
  have h2 := injOn_claspSurgery (fun h => hp (mem_tubeCores_slotTube.2 h))
    (fun h => hp' (mem_tubeCores_slotTube.2 h)) h1
  rw [← slotRot_slotRotInv k p, h2, slotRot_slotRotInv]

/-- The new solid tori at the slots are smooth with positive Jacobian determinant. -/
theorem smoothPosAt_slotNu (x : Fin 3 × Bool) {q : ℝ × ℂ} (hq : ‖q.2‖ < 1) :
    SmoothPosAt (slotNu x) q := by
  obtain ⟨k, b⟩ := x
  cases b
  · exact (smoothPosAt_slotRot k _).comp (smoothPosAt_claspNuOne hq)
  · exact (smoothPosAt_slotRot k _).comp (smoothPosAt_claspNuTwo hq)

/-- The two new solid tori at the slot `k` are embedded and disjoint. -/
theorem slotNu_inj (k : Fin 3) (b b' : Bool) {q q' : ℝ × ℂ}
    (hq : q ∈ (Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1)
    (hq' : q' ∈ (Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1)
    (h : slotNu (k, b) q = slotNu (k, b') q') :
    b = b' ∧ q.2 = q'.2 ∧
      Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) := by
  obtain ⟨e1, e2⟩ := claspSurgery_spec.2.2.2.2.2.2.1 (0, b) (0, b') q hq q' hq'
    (slotRot_injective k h)
  exact ⟨congrArg Prod.snd e1, e2⟩

/-- The cores of the new solid tori at the slot `k` are not in the image of the surgery map. -/
theorem slotNu_core_not_mem (k : Fin 3) (b : Bool) (s : ℝ) :
    slotNu (k, b) (s, 0) ∉
      slotSurgery k '' (GraphClasper.tubeCores fun b => slotTube (k, b))ᶜ := by
  rintro ⟨p, hp, hps⟩
  exact claspSurgery_spec.2.2.2.2.2.2.2.1 (0, b) s
    ⟨slotRotInv k p, fun h => hp (mem_tubeCores_slotTube.2 h), slotRot_injective k hps⟩

/-- The image of the surgery map at the slot `k` and the new solid tori cover the space. -/
theorem slotSurgery_cover (k : Fin 3) :
    (slotSurgery k '' (GraphClasper.tubeCores fun b => slotTube (k, b))ᶜ ∪
      ⋃ b, slotNu (k, b) '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1)) = Set.univ := by
  refine Set.eq_univ_of_forall fun q => ?_
  have hq : slotRotInv k q ∈ claspSurgery '' claspCoresᶜ ∪
      ⋃ x, claspNu x '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) := by
    rw [claspSurgery_spec.2.2.2.2.2.2.2.2.1]
    exact Set.mem_univ _
  rcases hq with ⟨z, hz, hzq⟩ | hq
  · refine Or.inl ⟨slotRot k z, ?_, ?_⟩
    · intro h
      rw [mem_tubeCores_slotTube, slotRotInv_slotRot] at h
      exact hz h
    · rw [slotSurgery, slotRotInv_slotRot, hzq, slotRot_slotRotInv]
  · obtain ⟨⟨i, b⟩, p, hp, hpq⟩ := Set.mem_iUnion.1 hq
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact Or.inr (Set.mem_iUnion.2 ⟨b, p, hp, (slotRot_eq_iff k).2 hpq⟩)

/-- The surgery map at the slot `k` carries the punctured standard tubes onto the punctured new
solid tori, with the two angular coordinates exchanged. -/
theorem slotSurgery_slotTube (k : Fin 3) (b : Bool) (t φ r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    slotSurgery k (slotTube (k, b) (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
      slotNu (k, b) (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  have h := claspSurgery_spec.2.2.2.2.2.2.2.2.2 (0, b) t φ r hr
  rw [slotSurgery, slotTube, slotRotInv_slotRot, slotNu]
  congr 1
  rw [← h]
  cases b <;> rfl

/-! ### The three clasps at a node, together -/

/-- The union of the three rotated copies of the closed set `claspSupport` is compact. -/
theorem isCompact_iUnion_slotRot_claspSupport :
    IsCompact (⋃ k : Fin 3, slotRot k '' claspSupport) :=
  isCompact_iUnion fun k => isCompact_claspSupport.image
    (continuous_iff_continuousAt.2 fun z => (smoothPosAt_slotRot k z).continuousAt)

/-- **The three clasps at a node, together.**  There is a map `f` of `ℝ × ℂ` which on the closed
set `slotRot k '' claspSupport` around the clasp at the slot `k` is the surgery map
`slotSurgery k` of that clasp, and which is the identity outside these three sets, so outside a
compact set.  With the six standard tubes `slotTube x` and the six new solid tori `slotNu x` it
satisfies the conditions on a surgery map of `Clasper.GraphClasper.IsSurgeryMap`: it is a smooth
orientation-preserving embedding of the complement of the six cores; the new solid tori are
smooth, orientation preserving, embedded and pairwise disjoint; their cores are not in the
image of `f`, which together with them covers the space; and
`f (slotTube x (t, r e^{iφ})) = slotNu x (-φ, r e^{it})`. -/
theorem exists_slotSurgery :
    ∃ f : ℝ × ℂ → ℝ × ℂ,
      (∀ k, ∀ p ∈ slotRot k '' claspSupport, f p = slotSurgery k p) ∧
      (∀ p, (∀ k, p ∉ slotRot k '' claspSupport) → f p = p) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ f (GraphClasper.tubeCores slotTube)ᶜ ∧
      Set.InjOn f (GraphClasper.tubeCores slotTube)ᶜ ∧
      (∀ p ∈ (GraphClasper.tubeCores slotTube)ᶜ,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) f p) ∧
      (∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (slotNu x)
        (Set.univ ×ˢ Metric.ball (0 : ℂ) 1)) ∧
      (∀ x, ∀ q ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
          (slotNu x) q) ∧
      (∀ x x', ∀ q ∈ (Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
        ∀ q' ∈ (Set.univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, slotNu x q = slotNu x' q' →
          x = x' ∧ q.2 = q'.2 ∧
            Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I)) ∧
      (∀ x (s : ℝ), slotNu x (s, 0) ∉ f '' (GraphClasper.tubeCores slotTube)ᶜ) ∧
      (f '' (GraphClasper.tubeCores slotTube)ᶜ ∪
        ⋃ x, slotNu x '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1)) = Set.univ ∧
      ∀ (x : Fin 3 × Bool) (t φ r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 →
        f (slotTube x (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
          slotNu x (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  obtain ⟨f, hfS, hfout, hsm, hinj, hor, hνinj, hcore, hcover, hex⟩ :=
    exists_surgery_of_disjoint (ε := Fin 3) (β := Bool)
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      slotTube slotNu slotSurgery (fun k => slotRot k '' claspSupport)
      (fun k => (isCompact_claspSupport.image
        (continuous_iff_continuousAt.2 fun z => (smoothPosAt_slotRot k z).continuousAt)).isClosed)
      (fun k k' h => disjoint_slotRot_claspSupport h)
      (fun k p hp => slotSurgery_of_not_mem k hp)
      (fun k b t w hw => slotTube_mem (k, b) t hw.le)
      (fun k b t w hw h0 => slotTube_not_mem_cores k b t (hw.le.trans (by norm_num)) h0)
      (fun k p hp => (smoothPosAt_slotSurgery k hp).contMDiffAt.contMDiffWithinAt)
      (fun k => injOn_slotSurgery k)
      (fun k p hp => (smoothPosAt_slotSurgery k hp).preservesAt)
      (fun x q hq =>
        (smoothPosAt_slotNu x (mem_ball_zero_iff.1 hq.2)).contMDiffAt.contMDiffWithinAt)
      (fun k b b' q hq q' hq' h => slotNu_inj k b b' hq hq' h)
      (fun k b s => slotNu_core_not_mem k b s)
      (fun k => slotSurgery_cover k)
      (fun k b t φ r hr => slotSurgery_slotTube k b t φ r hr)
  exact ⟨f, hfS, hfout, hsm, hinj, hor,
    fun x q hq => (smoothPosAt_slotNu x (mem_ball_zero_iff.1 hq.2)).contMDiffAt.contMDiffWithinAt,
    fun x q hq => (smoothPosAt_slotNu x (mem_ball_zero_iff.1 hq.2)).preservesAt,
    hνinj, hcore, hcover, hex⟩

end Clasper
