/-
The flat Y-clasper in `ℝ × ℂ`: a graph clasper with one node and three leaves.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.Complex

/-!
# The flat Y-clasper

The standard model of a graph clasper lives in `ℝ × ℂ`: the standard disc with the three bands
that leave it at the slots.  Putting a copy of the standard annulus at the far end of each of
the three bands gives a graph clasper with one node, three leaves and three edges which lies in
the plane of height `0`: the flat Y-clasper `Clasper.flatY`.

## Main definitions and results

* `Clasper.flatYChart`, `Clasper.flatYEnds`: the star charts and the incidences.
* `Clasper.isAtlas_flatY`: they form an atlas, in standard position with respect to every set
  that misses the chart images.
* `Clasper.flatY`: the flat Y-clasper, with its counts `Clasper.flatY_numNodes`, ...
* `Clasper.flatY_carrier`, `Clasper.isConnected_flatY_carrier`: its surface, which is connected.
* `Clasper.isSurgeryTube_flatY`: tubes around its associated framed link, from the charts.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### The slots -/

private theorem slotDir_zero' : slotDir 0 = 1 := by
  simp [slotDir]

private theorem slotDir_one' : slotDir 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  have h : (2 * Real.pi * ((1 : ℕ) : ℝ) / 3 : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
  unfold slotDir
  rw [show ((1 : Fin 3) : ℕ) = 1 from rfl, h, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext
  · simp
    ring
  · simp

private theorem slotDir_two' : slotDir 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  have h : (2 * Real.pi * ((2 : ℕ) : ℝ) / 3 : ℝ) = Real.pi / 3 + Real.pi := by push_cast; ring
  unfold slotDir
  rw [show ((2 : Fin 3) : ℕ) = 2 from rfl, h, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext
  · simp
    ring
  · simp

private theorem norm_slotDir' (k : Fin 3) : ‖slotDir k‖ = 1 := by
  unfold slotDir
  exact Complex.norm_exp_ofReal_mul_I _

private theorem conj_slotDir_mul_self (k : Fin 3) :
    (starRingEnd ℂ) (slotDir k) * slotDir k = 1 := by
  rw [Complex.conj_mul', norm_slotDir']
  simp

private theorem sqrt_three : 0 < Real.sqrt 3 ∧ Real.sqrt 3 * Real.sqrt 3 = 3 :=
  ⟨Real.sqrt_pos.2 (by norm_num), Real.mul_self_sqrt (by norm_num)⟩

/-- The quotient of the directions of two different slots is a primitive third root of unity. -/
private theorem conj_slotDir_mul_of_ne {k k' : Fin 3} (h : k ≠ k') :
    ((starRingEnd ℂ) (slotDir k') * slotDir k).re = -1 / 2 ∧
      (((starRingEnd ℂ) (slotDir k') * slotDir k).im = Real.sqrt 3 / 2 ∨
        ((starRingEnd ℂ) (slotDir k') * slotDir k).im = -(Real.sqrt 3 / 2)) := by
  have hs := sqrt_three.2
  fin_cases k <;> fin_cases k'
  all_goals first | exact absurd rfl h | skip
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, slotDir_zero', slotDir_one',
      slotDir_two', Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, map_one]
    constructor
    · nlinarith
    · first
        | (left; nlinarith)
        | (right; nlinarith)

/-- A point lies in the rotated copy of a set at slot `j` if and only if the point rotated back
lies in the set. -/
private theorem mem_slotRot_image (j : Fin 3) (T : Set (ℝ × ℂ)) (p : ℝ × ℂ) :
    p ∈ slotRot j '' T ↔ (p.1, (starRingEnd ℂ) (slotDir j) * p.2) ∈ T := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have : (starRingEnd ℂ) (slotDir j) * (slotDir j * t.2) = t.2 := by
      rw [← mul_assoc, conj_slotDir_mul_self, one_mul]
    show (t.1, (starRingEnd ℂ) (slotDir j) * (slotDir j * t.2)) ∈ T
    rw [this]
    exact ht
  · intro h
    refine ⟨_, h, ?_⟩
    show (p.1, slotDir j * ((starRingEnd ℂ) (slotDir j) * p.2)) = p
    rw [← mul_assoc, mul_comm (slotDir j), conj_slotDir_mul_self, one_mul]

/-! ### Plane geometry of the chart domains -/

/-- A point of the strip at a slot other than `0` has real part less than `2`. -/
private theorem re_lt_two_of_rot {x y s a b : ℝ} (hs : 0 < s) (hs2 : s * s = 3) (ha : a = -1 / 2)
    (hb : b = s / 2 ∨ b = -(s / 2)) (h1 : 0 < a * x - b * y) (h2 : |a * y + b * x| < 11 / 5) :
    x < 2 := by
  rw [abs_lt] at h2
  have hs3 : s < 7 / 4 := by nlinarith
  rcases hb with hb | hb
  · subst ha hb
    nlinarith [mul_pos hs h1]
  · subst ha hb
    nlinarith [mul_pos hs h1]

/-- The planar core of the overlap of the chart of the node with the chart of a leaf. -/
private theorem overlap_core {x y s : ℝ} (hs : 0 < s) (hs2 : s * s = 3)
    (hF : (x - 26 / 5) * (x - 26 / 5) + y * y < 9 ∨ (17 / 10 < x ∧ x < 26 / 5 ∧ |y| < 11 / 5))
    (hN : x * x + y * y < 9 ∨ (0 < x ∧ x < 7 / 2 ∧ |y| < 11 / 5) ∨
      ∃ a b, a = -1 / 2 ∧ (b = s / 2 ∨ b = -(s / 2)) ∧ 0 < a * x - b * y ∧
        |a * y + b * x| < 11 / 5) :
    17 / 10 < x ∧ x < 7 / 2 ∧ |y| < 11 / 5 := by
  rcases hF with hF | ⟨hF1, hF2, hF3⟩
  · have hx : 11 / 5 < x := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [mul_nonneg (sub_nonneg.2 hcon) (by linarith : (0 : ℝ) ≤ 41 / 5 - x),
        mul_self_nonneg y]
    rcases hN with hN | ⟨hN1, hN2, hN3⟩ | ⟨a, b, ha, hb, hN1, hN2⟩
    · refine ⟨by linarith, by nlinarith, ?_⟩
      rw [abs_lt]
      constructor <;> nlinarith
    · exact ⟨by linarith, hN2, hN3⟩
    · have := re_lt_two_of_rot hs hs2 ha hb hN1 hN2
      linarith
  · rcases hN with hN | ⟨hN1, hN2, hN3⟩ | ⟨a, b, ha, hb, hN1, hN2⟩
    · exact ⟨hF1, by nlinarith, hF3⟩
    · exact ⟨hF1, hN2, hF3⟩
    · have := re_lt_two_of_rot hs hs2 ha hb hN1 hN2
      exact ⟨hF1, by linarith, hF3⟩

/-- The flipped chart domain of a leaf lies in the open sector of half angle `60` degrees about
the positive real axis. -/
private theorem sector_core {x y s : ℝ} (hs : 0 < s) (hs2 : s * s = 3)
    (hF : (x - 26 / 5) * (x - 26 / 5) + y * y < 9 ∨ (17 / 10 < x ∧ x < 26 / 5 ∧ |y| < 11 / 5)) :
    |y| < s * x := by
  have hs3 : 17 / 10 < s := by nlinarith
  rcases hF with hF | ⟨hF1, hF2, hF3⟩
  · have hx : 11 / 5 < x := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [mul_nonneg (sub_nonneg.2 hcon) (by linarith : (0 : ℝ) ≤ 41 / 5 - x),
        mul_self_nonneg y]
    apply abs_lt_of_sq_lt_sq _ (by positivity)
    nlinarith [sq_nonneg (2 * x - 13 / 5)]
  · calc |y| < 11 / 5 := hF3
      _ < s * x := by nlinarith

/-- A turn by `120` degrees in either sense moves the open sector of half angle `60` degrees
off itself. -/
private theorem rot_sector {x y s a b : ℝ} (hs2 : s * s = 3) (ha : a = -1 / 2)
    (hb : b = s / 2 ∨ b = -(s / 2)) (h : |y| < s * x) :
    ¬ |a * y + b * x| < s * (a * x - b * y) := by
  intro h'
  rw [abs_lt] at h h'
  rcases hb with hb | hb
  · subst ha hb
    nlinarith
  · subst ha hb
    nlinarith

private theorem stdFlip_false' (p : ℝ × ℂ) : stdFlip false p = (p.1, 26 / 5 - p.2) := by
  simp [stdFlip]

private theorem stdFlip_false_involutive (p : ℝ × ℂ) : stdFlip false (stdFlip false p) = p := by
  simp [stdFlip]

/-- The flipped chart domain of a disk-leaf, in coordinates. -/
private theorem stdFlip_mem_of_mem_diskLeafDomain {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    |(stdFlip false p).1| < 1 ∧
      (((stdFlip false p).2.re - 26 / 5) * ((stdFlip false p).2.re - 26 / 5) +
          (stdFlip false p).2.im * (stdFlip false p).2.im < 9 ∨
        (17 / 10 < (stdFlip false p).2.re ∧ (stdFlip false p).2.re < 26 / 5 ∧
          |(stdFlip false p).2.im| < 11 / 5)) := by
  rw [stdFlip_false']
  have hre : (26 / 5 - p.2 : ℂ).re = 26 / 5 - p.2.re := by simp
  have him : (26 / 5 - p.2 : ℂ).im = -p.2.im := by simp
  simp only [hre, him, abs_neg]
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨h1, Or.inl ?_⟩
    have hn := Complex.sq_norm p.2
    rw [Complex.normSq_apply] at hn
    nlinarith [norm_nonneg p.2]
  · exact ⟨h1, Or.inr ⟨by linarith, by linarith, h4⟩⟩

/-- The chart domain of a node, seen from slot `k`, in coordinates. -/
private theorem of_slotRot_mem_nodeDomain {k : Fin 3} {q : ℝ × ℂ} (h : slotRot k q ∈ nodeDomain) :
    q.2.re * q.2.re + q.2.im * q.2.im < 9 ∨ (0 < q.2.re ∧ q.2.re < 7 / 2 ∧ |q.2.im| < 11 / 5) ∨
      ∃ a b, a = -1 / 2 ∧ (b = Real.sqrt 3 / 2 ∨ b = -(Real.sqrt 3 / 2)) ∧
        0 < a * q.2.re - b * q.2.im ∧ |a * q.2.im + b * q.2.re| < 11 / 5 := by
  rcases h with ⟨-, h2⟩ | h
  · left
    have h2' : ‖slotDir k * q.2‖ < 3 := h2
    rw [norm_mul, norm_slotDir', one_mul] at h2'
    have hn := Complex.sq_norm q.2
    rw [Complex.normSq_apply] at hn
    nlinarith [norm_nonneg q.2]
  · right
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
    rw [mem_slotRot_image] at hj
    have hj' : (q.1, (starRingEnd ℂ) (slotDir j) * slotDir k * q.2) ∈ stdStrip := by
      rw [mul_assoc]
      exact hj
    by_cases hjk : k = j
    · subst hjk
      rw [conj_slotDir_mul_self, one_mul] at hj'
      exact Or.inl hj'.2
    · right
      obtain ⟨ha, hb⟩ := conj_slotDir_mul_of_ne hjk
      obtain ⟨-, h2, -, h4⟩ := hj'
      refine ⟨_, _, ha, hb, ?_, ?_⟩
      · rw [← Complex.mul_re]
        exact h2
      · have e : ((starRingEnd ℂ) (slotDir j) * slotDir k).re * q.2.im +
            ((starRingEnd ℂ) (slotDir j) * slotDir k).im * q.2.re =
            ((starRingEnd ℂ) (slotDir j) * slotDir k * q.2).im :=
          (Complex.mul_im _ _).symm
        rw [e]
        exact h4

/-- The chart of the node meets the chart of a leaf only in the box around the band. -/
private theorem stdFlip_mem_stdOverlap_of_mem_nodeDomain {k : Fin 3} {p : ℝ × ℂ}
    (hp : p ∈ diskLeafDomain) (h : slotRot k (stdFlip false p) ∈ nodeDomain) :
    stdFlip false p ∈ stdOverlap := by
  obtain ⟨h1, hF⟩ := stdFlip_mem_of_mem_diskLeafDomain hp
  exact ⟨h1, overlap_core sqrt_three.1 sqrt_three.2 hF (of_slotRot_mem_nodeDomain h)⟩

/-- The charts of two different leaves do not meet. -/
private theorem slotRot_stdFlip_ne {k k' : Fin 3} (hk : k ≠ k') {p p' : ℝ × ℂ}
    (hp : p ∈ diskLeafDomain) (hp' : p' ∈ diskLeafDomain) :
    slotRot k (stdFlip false p) ≠ slotRot k' (stdFlip false p') := by
  intro h
  obtain ⟨-, hF⟩ := stdFlip_mem_of_mem_diskLeafDomain hp
  obtain ⟨-, hF'⟩ := stdFlip_mem_of_mem_diskLeafDomain hp'
  have h2 : slotDir k * (stdFlip false p).2 = slotDir k' * (stdFlip false p').2 :=
    congrArg Prod.snd h
  have h3 : (stdFlip false p').2 =
      (starRingEnd ℂ) (slotDir k') * slotDir k * (stdFlip false p).2 := by
    rw [mul_assoc, h2, ← mul_assoc, conj_slotDir_mul_self, one_mul]
  obtain ⟨ha, hb⟩ := conj_slotDir_mul_of_ne hk
  have hS := sector_core sqrt_three.1 sqrt_three.2 hF
  have hS' := sector_core sqrt_three.1 sqrt_three.2 hF'
  rw [h3, Complex.mul_re, Complex.mul_im] at hS'
  exact rot_sector sqrt_three.2 ha hb hS hS'

private theorem slotRot_zero' (p : ℝ × ℂ) : slotRot 0 p = p := by
  simp [slotRot, slotDir_zero']

private theorem slotRot_injective (k : Fin 3) : Function.Injective (slotRot k) := by
  intro p q h
  have h2 : slotDir k * p.2 = slotDir k * q.2 := congrArg Prod.snd h
  have h3 := congrArg (fun z => (starRingEnd ℂ) (slotDir k) * z) h2
  simp only [← mul_assoc, conj_slotDir_mul_self, one_mul] at h3
  have h1 : (slotRot k p).1 = (slotRot k q).1 := congrArg Prod.fst h
  exact Prod.ext h1 h3

private theorem stdFlip_false_mem_stdOverlap {p : ℝ × ℂ} (hp : p ∈ stdOverlap) :
    stdFlip false p ∈ stdOverlap := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  rw [stdFlip_false']
  have hre : (26 / 5 - p.2 : ℂ).re = 26 / 5 - p.2.re := by simp
  have him : (26 / 5 - p.2 : ℂ).im = -p.2.im := by simp
  refine ⟨h1, ?_, ?_, ?_⟩
  · show 17 / 10 < (26 / 5 - p.2 : ℂ).re
    rw [hre]
    linarith
  · show (26 / 5 - p.2 : ℂ).re < 7 / 2
    rw [hre]
    linarith
  · show |(26 / 5 - p.2 : ℂ).im| < 11 / 5
    rw [him, abs_neg]
    exact h4

private theorem stdFlip_false_image_stdBand : stdFlip false '' stdBand = stdBand := by
  have key : ∀ p ∈ stdBand, stdFlip false p ∈ stdBand := by
    rintro p ⟨h1, h2, h3, h4⟩
    rw [stdFlip_false']
    have hre : (26 / 5 - p.2 : ℂ).re = 26 / 5 - p.2.re := by simp
    have him : (26 / 5 - p.2 : ℂ).im = -p.2.im := by simp
    refine ⟨h1, ?_, ?_, ?_⟩
    · show 2 ≤ (26 / 5 - p.2 : ℂ).re
      rw [hre]
      linarith
    · show (26 / 5 - p.2 : ℂ).re ≤ 16 / 5
      rw [hre]
      linarith
    · show |(26 / 5 - p.2 : ℂ).im| ≤ 21 / 10
      rw [him, abs_neg]
      exact h4
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact key q hq
  · intro hp
    exact ⟨stdFlip false p, key p hp, stdFlip_false_involutive p⟩

/-! ### The charts -/

/-- The star charts of the flat Y-clasper: the identity for the node, and for the `k`-th leaf
the half turn of the band followed by the rotation to slot `k`, that is
`(h, ζ) ↦ (h, e^{2πik/3} (26/5 - ζ))`. -/
def flatYChart : Fin 3 ⊕ Fin 0 ⊕ Fin 1 → ℝ × ℂ → ℝ × ℂ :=
  Sum.elim (fun k p => slotRot k (stdFlip false p)) (Sum.elim (fun d => d.elim0) (fun _ => id))

/-- The incidences of the flat Y-clasper: the `k`-th edge joins the `k`-th slot of the node, at
its end `false`, with the `k`-th leaf, at its end `true`. -/
def flatYEnds : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3 ≃ Fin 3 × Bool where
  toFun := Sum.elim (fun k => (k, true)) (Sum.elim (fun d => d.elim0) (fun vk => (vk.2, false)))
  invFun eb := if eb.2 then Sum.inl eb.1 else Sum.inr (Sum.inr (0, eb.1))
  left_inv := by
    rintro (k | d | ⟨v, k⟩)
    · rfl
    · exact d.elim0
    · have hv : v = 0 := Subsingleton.elim _ _
      subst hv
      rfl
  right_inv := by
    rintro ⟨e, b⟩
    cases b <;> rfl

private theorem endConstituent_eq_inl {x : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3} {k : Fin 3}
    (h : endConstituent x = Sum.inl k) : x = Sum.inl k := by
  rcases x with l | d | ⟨v, j⟩
  · simpa [endConstituent] using h
  · exact d.elim0
  · simp [endConstituent] at h

private theorem endConstituent_eq_inr {x : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3} {v : Fin 1}
    (h : endConstituent x = Sum.inr (Sum.inr v)) : ∃ j, x = Sum.inr (Sum.inr (v, j)) := by
  rcases x with l | d | ⟨w, j⟩
  · simp [endConstituent] at h
  · exact d.elim0
  · exact ⟨j, by rw [Subsingleton.elim w v]⟩

private theorem contDiff_leafChart (k : Fin 3) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => slotRot k (stdFlip false p) := by
  have h2 : (fun p : ℝ × ℂ => slotRot k (stdFlip false p)) =
      fun p : ℝ × ℂ => (p.1, slotDir k * ((26 / 5 : ℂ) - p.2)) := by
    funext p
    rw [stdFlip_false']
    rfl
  rw [h2]
  exact contDiff_fst.prodMk (contDiff_const.mul (contDiff_const.sub contDiff_snd))

private theorem det_fderiv_leafChart (k : Fin 3) (z : ℝ × ℂ) :
    0 < (fderiv ℝ (fun p : ℝ × ℂ => slotRot k (stdFlip false p)) z).det := by
  have h2 : (fun p : ℝ × ℂ => slotRot k (stdFlip false p)) =
      fun p : ℝ × ℂ => (p.1, slotDir k * ((26 / 5 : ℂ) - p.2)) := by
    funext p
    rw [stdFlip_false']
    rfl
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, slotDir k * ((26 / 5 : ℂ) - p.2)))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (slotDir k • (0 - ContinuousLinearMap.snd ℝ ℝ ℂ))) z :=
    hasFDerivAt_fst.prodMk (((hasFDerivAt_const _ _).sub hasFDerivAt_snd).const_mul (slotDir k))
  rw [h2, hd.fderiv]
  have h3 : (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (slotDir k • (0 - ContinuousLinearMap.snd ℝ ℝ ℂ)) : ℝ × ℂ →L[ℝ] ℝ × ℂ) :
      ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) = LinearMap.prodMap LinearMap.id (Algebra.lmul ℝ ℂ (-slotDir k)) := by
    ext p <;> simp
  rw [ContinuousLinearMap.det, h3, LinearMap.det_prodMap, LinearMap.det_id, ← Algebra.norm_apply,
    Algebra.norm_complex_apply, Complex.normSq_neg, Complex.normSq_eq_norm_sq, norm_slotDir']
  norm_num

/-- The standard disc, the three rotated bands and the three annuli at their far ends, with the
charts `Clasper.flatYChart`, form an atlas in `ℝ × ℂ` with its standard orientation, in standard
position with respect to every set `γ` which misses the images of the four charts. -/
theorem isAtlas_flatY (γ : Set (ℝ × ℂ))
    (hl : ∀ k : Fin 3, ∀ p ∈ leafDomain, slotRot k (stdFlip false p) ∉ γ)
    (hn : ∀ p ∈ nodeDomain, p ∉ γ) :
    IsAtlas (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) γ
      (fun k : Fin 3 => (fun p => slotRot k (stdFlip false p)) '' stdAnnulus)
      (fun d : Fin 0 => d.elim0) (fun _ : Fin 1 => stdDisc)
      (fun k : Fin 3 => slotRot k '' stdBand) flatYEnds (fun _ => false) flatYChart := by
  refine ⟨?_, ?_, fun l => rfl, fun d => d.elim0, fun v => (Set.image_id _).symm, ?_, ?_,
    fun l p hp => hl l p hp, fun v p hp => hn p hp, fun d => d.elim0⟩
  · rintro (k | d | v)
    · exact (contDiff_leafChart k).contMDiff.contMDiffOn
    · exact d.elim0
    · exact contMDiffOn_id
  · rintro (k | d | v) p -
    · exact ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial,
        Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_leafChart k p)⟩
    · exact d.elim0
    · exact ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial,
        Manifold.Orientation.preservesAt_id _ p⟩
  · rintro (k | d | ⟨v, k⟩)
    · show slotRot k '' stdBand =
        (fun p => slotRot k (stdFlip false p)) '' (slotRot 0 '' stdBand)
      have h0 : slotRot 0 = id := funext slotRot_zero'
      rw [h0, Set.image_id, ← Set.image_image (slotRot k) (stdFlip false),
        stdFlip_false_image_stdBand]
    · exact d.elim0
    · exact (Set.image_id _).symm
  · rintro (k | d | v) (k' | d' | v') p p' hp hp'
    all_goals first | exact d.elim0 | exact d'.elim0 | skip
    · -- two leaves
      show slotRot k (stdFlip false p) = slotRot k' (stdFlip false p') ↔ _
      by_cases hkk : k = k'
      · subst hkk
        constructor
        · intro h
          have h1 := slotRot_injective k h
          have h2 := congrArg (stdFlip false) h1
          rw [stdFlip_false_involutive, stdFlip_false_involutive] at h2
          exact Or.inl ⟨rfl, h2⟩
        · rintro (⟨-, h⟩ | ⟨x, y, hxy, -, hx, hy, -⟩)
          · rw [h]
          · exact absurd ((endConstituent_eq_inl hx).trans (endConstituent_eq_inl hy).symm) hxy
      · constructor
        · intro h
          exact absurd h (slotRot_stdFlip_ne hkk hp.1 hp'.1)
        · rintro (⟨hc, -⟩ | ⟨x, y, -, he, hx, hy, -⟩)
          · exact absurd (Sum.inl.inj hc) hkk
          · rw [endConstituent_eq_inl hx, endConstituent_eq_inl hy] at he
            exact absurd he hkk
    · -- a leaf and the node
      show slotRot k (stdFlip false p) = p' ↔ _
      have hp1 : p ∈ diskLeafDomain := hp.1
      have hp1' : p' ∈ nodeDomain := hp'
      constructor
      · intro h
        have hq : p ∈ stdOverlap := by
          have := stdFlip_false_mem_stdOverlap
            (stdFlip_mem_stdOverlap_of_mem_nodeDomain hp1 (k := k) (h ▸ hp1'))
          rwa [stdFlip_false_involutive] at this
        exact Or.inr ⟨Sum.inl k, Sum.inr (Sum.inr (v', k)), by simp, rfl, rfl, rfl, p, hq,
          (slotRot_zero' p).symm, h.symm⟩
      · rintro (⟨hc, -⟩ | ⟨x, y, -, he, hx, hy, q, -, rfl, rfl⟩)
        · simp at hc
        · obtain ⟨j, rfl⟩ := endConstituent_eq_inr hy
          rw [endConstituent_eq_inl hx] at he ⊢
          have hkj : k = j := he
          subst hkj
          show slotRot k (stdFlip false (slotRot 0 q)) = slotRot k (stdFlip false q)
          rw [slotRot_zero']
    · -- the node and a leaf
      show p = slotRot k' (stdFlip false p') ↔ _
      have hp1 : p ∈ nodeDomain := hp
      have hp1' : p' ∈ diskLeafDomain := hp'.1
      constructor
      · intro h
        have hq : stdFlip false p' ∈ stdOverlap :=
          stdFlip_mem_stdOverlap_of_mem_nodeDomain hp1' (k := k') (h ▸ hp1)
        refine Or.inr ⟨Sum.inr (Sum.inr (v, k')), Sum.inl k', by simp, rfl, rfl, rfl,
          stdFlip false p', hq, h, ?_⟩
        show p' = slotRot 0 (stdFlip false (stdFlip false p'))
        rw [slotRot_zero', stdFlip_false_involutive]
      · rintro (⟨hc, -⟩ | ⟨x, y, -, he, hx, hy, q, -, rfl, rfl⟩)
        · simp at hc
        · obtain ⟨j, rfl⟩ := endConstituent_eq_inr hx
          rw [endConstituent_eq_inl hy] at he ⊢
          have hkj : j = k' := he
          subst hkj
          show slotRot j q = slotRot j (stdFlip false (slotRot 0 (stdFlip false q)))
          rw [slotRot_zero', stdFlip_false_involutive]
    · -- the node twice
      show p = p' ↔ _
      constructor
      · intro h
        exact Or.inl ⟨by rw [Subsingleton.elim v v'], h⟩
      · rintro (⟨-, h⟩ | ⟨x, y, hxy, he, hx, hy, -⟩)
        · exact h
        · obtain ⟨j, rfl⟩ := endConstituent_eq_inr hx
          obtain ⟨j', rfl⟩ := endConstituent_eq_inr hy
          have hjj : j = j' := he
          subst hjj
          rw [Subsingleton.elim v v'] at hxy
          exact absurd rfl hxy

/-! ### Connectedness of the standard pieces -/

private theorem mem_stdDisc_of_norm_le_two {z : ℂ} (hz : ‖z‖ ≤ 2) : ((0 : ℝ), z) ∈ stdDisc := by
  refine ⟨rfl, hz.trans (by norm_num), fun k => ?_⟩
  calc ((starRingEnd ℂ) (slotDir k) * z).re ≤ ‖(starRingEnd ℂ) (slotDir k) * z‖ :=
        Complex.re_le_norm _
    _ = ‖z‖ := by rw [norm_mul, RCLike.norm_conj, norm_slotDir', one_mul]
    _ ≤ 2 := hz

/-- The standard disc is star-shaped about its centre. -/
private theorem smul_mem_stdDisc {ζ : ℂ} (h : ((0 : ℝ), ζ) ∈ stdDisc) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : ((0 : ℝ), (t : ℂ) * ζ) ∈ stdDisc := by
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨rfl, ?_, fun k => ?_⟩
  · show ‖(t : ℂ) * ζ‖ ≤ 29 / 10
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    nlinarith [norm_nonneg ζ]
  · have e : ((starRingEnd ℂ) (slotDir k) * ((t : ℂ) * ζ)).re =
        t * ((starRingEnd ℂ) (slotDir k) * ζ).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    show ((starRingEnd ℂ) (slotDir k) * ((t : ℂ) * ζ)).re ≤ 2
    rw [e]
    have := h3 k
    rcases le_total ((starRingEnd ℂ) (slotDir k) * ζ).re 0 with hneg | hpos
    · nlinarith
    · nlinarith

private theorem continuous_ray (ζ : ℂ) : Continuous fun t : ℝ => ((0 : ℝ), (t : ℂ) * ζ) :=
  continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const)

private theorem isPreconnected_stdDisc : IsPreconnected stdDisc := by
  refine isPreconnected_of_forall ((0 : ℝ), (0 : ℂ)) fun p hp => ?_
  obtain ⟨h, ζ⟩ := p
  have hh : h = 0 := hp.1
  subst hh
  refine ⟨(fun t : ℝ => ((0 : ℝ), (t : ℂ) * ζ)) '' Set.Icc 0 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, isPreconnected_Icc.image _ (continuous_ray ζ).continuousOn⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact smul_mem_stdDisc hp ht.1 ht.2
  · simp
  · simp

/-- The standard annulus is connected: every point of it is joined to the circle of radius
`1/2` by a radial segment. -/
theorem isPreconnected_stdAnnulus : IsPreconnected stdAnnulus := by
  -- the circle of radius `1/2`
  have hcont : Continuous fun θ : ℝ => ((0 : ℝ), ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) :=
    continuous_const.prodMk (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have hC : IsPreconnected
      (Set.range fun θ : ℝ => ((0 : ℝ), ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))) :=
    isPreconnected_range hcont
  have hnorm : ∀ θ : ℝ, ‖((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ = 1 / 2 := by
    intro θ
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hCsub : (Set.range fun θ : ℝ =>
      ((0 : ℝ), ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))) ⊆ stdAnnulus := by
    rintro _ ⟨θ, rfl⟩
    refine ⟨mem_stdDisc_of_norm_le_two ?_, ?_⟩
    · rw [hnorm]
      norm_num
    · show 1 / 2 ≤ ‖((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖
      rw [hnorm]
  refine isPreconnected_of_forall ((0 : ℝ), ((1 / 2 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I))
    fun p hp => ?_
  obtain ⟨h, ζ⟩ := p
  have hh : h = 0 := hp.1.1
  subst hh
  have hζ : 1 / 2 ≤ ‖ζ‖ := hp.2
  have hζ0 : 0 < ‖ζ‖ := by linarith
  -- the radial segment from the circle to the point
  have hT : IsPreconnected ((fun t : ℝ => ((0 : ℝ), (t : ℂ) * ζ)) '' Set.Icc (1 / (2 * ‖ζ‖)) 1) :=
    isPreconnected_Icc.image _ (continuous_ray ζ).continuousOn
  have hle : 1 / (2 * ‖ζ‖) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hTsub : (fun t : ℝ => ((0 : ℝ), (t : ℂ) * ζ)) '' Set.Icc (1 / (2 * ‖ζ‖)) 1 ⊆
      stdAnnulus := by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have ht0 : 0 ≤ t := le_trans (by positivity) ht1
    refine ⟨smul_mem_stdDisc hp.1 ht0 ht2, ?_⟩
    show 1 / 2 ≤ ‖(t : ℂ) * ζ‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    calc (1 : ℝ) / 2 = 1 / (2 * ‖ζ‖) * ‖ζ‖ := by field_simp
      _ ≤ t * ‖ζ‖ := by gcongr
  have hmeet : ((0 : ℝ), ((1 / (2 * ‖ζ‖) : ℝ) : ℂ) * ζ) =
      ((0 : ℝ), ((1 / 2 : ℝ) : ℂ) * Complex.exp ((Complex.arg ζ : ℝ) * Complex.I)) := by
    refine Prod.ext rfl ?_
    show ((1 / (2 * ‖ζ‖) : ℝ) : ℂ) * ζ =
      ((1 / 2 : ℝ) : ℂ) * Complex.exp ((Complex.arg ζ : ℝ) * Complex.I)
    have h1 := Complex.norm_mul_exp_arg_mul_I ζ
    have h2 : ((1 / (2 * ‖ζ‖) : ℝ) : ℂ) * (‖ζ‖ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    calc ((1 / (2 * ‖ζ‖) : ℝ) : ℂ) * ζ
        = ((1 / (2 * ‖ζ‖) : ℝ) : ℂ) *
            ((‖ζ‖ : ℂ) * Complex.exp ((Complex.arg ζ : ℝ) * Complex.I)) := by
          rw [h1]
      _ = ((1 / 2 : ℝ) : ℂ) * Complex.exp ((Complex.arg ζ : ℝ) * Complex.I) := by
          rw [← mul_assoc, h2]
  refine ⟨_, Set.union_subset hCsub hTsub, Or.inl ⟨0, rfl⟩, Or.inr ⟨1, ⟨hle, le_rfl⟩, ?_⟩,
    IsPreconnected.union _ ⟨Complex.arg ζ, rfl⟩ ⟨1 / (2 * ‖ζ‖), ⟨le_rfl, hle⟩, hmeet⟩ hC hT⟩
  simp

private theorem isPreconnected_stdBand : IsPreconnected stdBand := by
  refine Convex.isPreconnected ?_
  rintro p ⟨hp1, hp2, hp3, hp4⟩ q ⟨hq1, hq2, hq3, hq4⟩ a b ha hb hab
  rw [abs_le] at hp4 hq4
  have e1 : (a • p + b • q).2.re = a * p.2.re + b * q.2.re := by simp
  have e2 : (a • p + b • q).2.im = a * p.2.im + b * q.2.im := by simp
  refine ⟨by simp [hp1, hq1], ?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e1]; nlinarith
  · rw [e2, abs_le]; constructor <;> nlinarith

private theorem continuous_slotRot (k : Fin 3) : Continuous (slotRot k) :=
  continuous_fst.prodMk (continuous_const.mul continuous_snd)

private theorem continuous_stdFlip_false : Continuous (stdFlip false) := by
  have h : stdFlip false = fun p : ℝ × ℂ => (p.1, (26 / 5 : ℂ) - p.2) := funext stdFlip_false'
  rw [h]
  exact continuous_fst.prodMk (continuous_const.sub continuous_snd)

private theorem two_mem_stdBand' : ((0 : ℝ), (2 : ℂ)) ∈ stdBand := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> norm_num

/-! ### The clasper -/

/-- The flat Y-clasper in `ℝ × ℂ` with its standard orientation, a graph clasper for every set
`γ` that misses its four charts: the node is the standard disc, the edges are the three rotated
standard bands, and at the far end of the `k`-th band sits a leaf, the image of the standard
annulus under the half turn of the band followed by the rotation to slot `k`.  The whole
surface lies in the plane of height `0`. -/
def flatY (γ : Set (ℝ × ℂ)) (hl : ∀ k : Fin 3, ∀ p ∈ leafDomain, slotRot k (stdFlip false p) ∉ γ)
    (hn : ∀ p ∈ nodeDomain, p ∉ γ) :
    GraphClasper (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      γ where
  numLeaves := 3
  numDiskLeaves := 0
  numNodes := 1
  numEdges := 3
  leaf := fun k => (fun p => slotRot k (stdFlip false p)) '' stdAnnulus
  diskLeaf := fun d => d.elim0
  node := fun _ => stdDisc
  edge := fun k => slotRot k '' stdBand
  exists_atlas' := ⟨flatYEnds, fun _ => false, flatYChart, isAtlas_flatY γ hl hn⟩

section

variable {γ : Set (ℝ × ℂ)} {hl : ∀ k : Fin 3, ∀ p ∈ leafDomain, slotRot k (stdFlip false p) ∉ γ}
  {hn : ∀ p ∈ nodeDomain, p ∉ γ}

@[simp]
theorem flatY_numLeaves : (flatY γ hl hn).numLeaves = 3 := rfl

@[simp]
theorem flatY_numDiskLeaves : (flatY γ hl hn).numDiskLeaves = 0 := rfl

@[simp]
theorem flatY_numNodes : (flatY γ hl hn).numNodes = 1 := rfl

@[simp]
theorem flatY_numEdges : (flatY γ hl hn).numEdges = 3 := rfl

/-- The surface of the flat Y-clasper: the standard disc, the three bands and the three annuli. -/
theorem flatY_carrier : (flatY γ hl hn).carrier =
    (⋃ k : Fin 3, (fun p => slotRot k (stdFlip false p)) '' stdAnnulus) ∪ stdDisc ∪
      ⋃ k : Fin 3, slotRot k '' stdBand := by
  unfold GraphClasper.carrier
  have h1 : (⋃ d, (flatY γ hl hn).diskLeaf d) = ∅ := by
    rw [Set.iUnion_eq_empty]
    exact fun d => d.elim0
  have h2 : (⋃ v, (flatY γ hl hn).node v) = stdDisc := by
    ext p
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩
  rw [h1, h2, Set.union_empty]
  rfl

/-- The surface of the flat Y-clasper is connected. -/
theorem isConnected_flatY_carrier : IsConnected (flatY γ hl hn).carrier := by
  have h0 : ((0 : ℝ), (0 : ℂ)) ∈ stdDisc := mem_stdDisc_of_norm_le_two (by simp)
  have hU : ∀ k : Fin 3, IsPreconnected
      (stdDisc ∪ slotRot k '' stdBand ∪ (fun p => slotRot k (stdFlip false p)) '' stdAnnulus) := by
    intro k
    have hB : IsPreconnected (slotRot k '' stdBand) :=
      isPreconnected_stdBand.image _ (continuous_slotRot k).continuousOn
    have hL : IsPreconnected ((fun p => slotRot k (stdFlip false p)) '' stdAnnulus) :=
      isPreconnected_stdAnnulus.image _
        ((continuous_slotRot k).comp continuous_stdFlip_false).continuousOn
    have h2 : ((0 : ℝ), (2 : ℂ)) ∈ stdDisc := mem_stdDisc_of_norm_le_two (by simp)
    have hDB : IsPreconnected (stdDisc ∪ slotRot k '' stdBand) := by
      refine IsPreconnected.union (slotRot k (0, 2)) ?_ ⟨_, two_mem_stdBand', rfl⟩
        isPreconnected_stdDisc hB
      refine mem_stdDisc_of_norm_le_two ?_
      rw [norm_mul, norm_slotDir']
      simp
    refine IsPreconnected.union (slotRot k (stdFlip false (0, 2))) (Or.inr ⟨_, ?_, rfl⟩)
      ⟨_, ⟨h2, ?_⟩, rfl⟩ hDB hL
    · rw [← stdFlip_false_image_stdBand]
      exact ⟨_, two_mem_stdBand', rfl⟩
    · show 1 / 2 ≤ ‖(2 : ℂ)‖
      simp
      norm_num
  have hpre : IsPreconnected (⋃ k : Fin 3,
      (stdDisc ∪ slotRot k '' stdBand ∪ (fun p => slotRot k (stdFlip false p)) '' stdAnnulus)) :=
    isPreconnected_iUnion ⟨(0, 0), Set.mem_iInter.2 fun k => Or.inl (Or.inl h0)⟩ hU
  have he : (flatY γ hl hn).carrier = ⋃ k : Fin 3,
      (stdDisc ∪ slotRot k '' stdBand ∪ (fun p => slotRot k (stdFlip false p)) '' stdAnnulus) := by
    rw [flatY_carrier]
    ext p
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ((⟨k, h⟩ | h) | ⟨k, h⟩)
      · exact ⟨k, Or.inr h⟩
      · exact ⟨0, Or.inl (Or.inl h)⟩
      · exact ⟨k, Or.inl (Or.inr h)⟩
    · rintro ⟨k, (h | h) | h⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨k, h⟩
      · exact Or.inl (Or.inl ⟨k, h⟩)
  rw [he]
  exact ⟨⟨(0, 0), Set.mem_iUnion.2 ⟨0, Or.inl (Or.inl h0)⟩⟩, hpre⟩

/-- A family of solid tori which follows the standard solid tori in the charts
`Clasper.flatYChart` is a system of tubes around the framed link associated with the flat
Y-clasper, inside the union of the images of the four chart domains. -/
theorem isSurgeryTube_flatY (κ : Fin 3 × Bool → ℝ × ℂ → ℝ × ℂ)
    (hκ : ∀ x t w, ‖w‖ ≤ 1 → κ (flatYEnds x) (t, w) =
      flatYChart (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) :
    (flatY γ hl hn).IsSurgeryTube (⋃ c, flatYChart c '' chartDomain c) κ :=
  ⟨flatYEnds, fun _ => false, flatYChart, isAtlas_flatY γ hl hn, rfl, hκ⟩

end

end Clasper
