import Canon.Bridge.Proofs.CGP.Picture.OneWord.Reparametrised
import Canon.Bridge.Proofs.CGP.Picture.OneWord.Word
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedIsotopy

/-!
# Two graphs in space drawn by one word are isotopic

Two closed graphs in space whose pictures are drawings of one sliced diagram have agreeing
pictures. Their framings turn, in the plane, to the left normals of their cores, and then the
straight segments between corresponding points, along changes of parameter near the matching
ones, are a family of closed graphs from the one to a reparametrisation of the other.

## Main results

* `Canon.Skein.OneWord.isIsotopic_of_isDrawing`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.OneWord

open RibbonTangle (Space speed framing SameParam bundlePoint contMDiffOn_bundlePoint
  contDiffOn_curve contDiffOn_framing contDiffOn_speed periodic_framing speed_eq_derivWithin
  uniqueDiffOn_domain)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The normal to the left, in the plane, of a vector seen in the plane. -/
def leftNormal (v : Space) : Space :=
  (-v 1) • EuclideanSpace.single 0 1 + v 0 • EuclideanSpace.single 1 1

lemma contDiff_leftNormal : ContDiff ℝ ∞ leftNormal := by
  unfold leftNormal
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.neg.smul contDiff_const).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.smul contDiff_const)

/-- Vectors that span an area in the plane are independent. -/
lemma linearIndependent_of_area {v f : Space} (h : 0 < v 0 * f 1 - v 1 * f 0) :
    LinearIndependent ℝ ![v, f] :=
  LinearIndependent.pair_iff.2 fun x y hxy => by
    have h0 : x * v 0 + y * f 0 = 0 := by simpa using congrArg (fun z : Space => z 0) hxy
    have h1 : x * v 1 + y * f 1 = 0 := by simpa using congrArg (fun z : Space => z 1) hxy
    constructor
    · exact (mul_eq_zero.1 (show x * (v 0 * f 1 - v 1 * f 0) = 0 by
        linear_combination f 1 * h0 - f 0 * h1)).resolve_right h.ne'
    · exact (mul_eq_zero.1 (show y * (v 0 * f 1 - v 1 * f 0) = 0 by
        linear_combination v 0 * h1 - v 1 * h0)).resolve_right h.ne'

/-- A number between positive ones is positive. -/
lemma blend_pos {s x y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - s) * x + s * y := by
  rcases hs.1.eq_or_lt with rfl | h
  · simpa using hx
  · nlinarith [mul_pos h hy, mul_nonneg (sub_nonneg.2 hs.2) hx.le]

section Weights

/-- How far the cores have moved at a time. -/
def progress (s : ℝ) : ℝ := Real.smoothTransition (3 * s - 1)

/-- The weight of the first framings at a time. -/
def weight₀ (s : ℝ) : ℝ := 1 - Real.smoothTransition (3 * s)

/-- The weight of the last framings at a time. -/
def weight₂ (s : ℝ) : ℝ := Real.smoothTransition (3 * s - 2)

lemma progress_mem (s : ℝ) : progress s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma progress_eq_zero {s : ℝ} (h : 0 < weight₀ s) : progress s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (le_of_lt (lt_of_not_ge fun h' => ?_))
  simp [weight₀, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * s by linarith)] at h

lemma progress_eq_one {s : ℝ} (h : 0 < weight₂ s) : progress s = 1 := by
  refine Real.smoothTransition.one_of_one_le (le_of_not_gt fun h' => ?_)
  simp [weight₂, Real.smoothTransition.zero_of_nonpos (show 3 * s - 2 ≤ 0 by linarith)] at h

lemma weights_nonneg (s : ℝ) : 0 ≤ weight₀ s ∧ 0 ≤ weight₂ s ∧ 0 ≤ 1 - weight₀ s - weight₂ s := by
  have := Real.smoothTransition.monotone (show 3 * s - 2 ≤ 3 * s by linarith)
  refine ⟨?_, Real.smoothTransition.nonneg _, ?_⟩ <;>
    simp only [weight₀, weight₂] <;> linarith [Real.smoothTransition.le_one (3 * s)]

lemma weights_cases (s : ℝ) :
    0 < weight₀ s ∨ 0 < 1 - weight₀ s - weight₂ s ∨ 0 < weight₂ s := by
  obtain ⟨h0, h2, h1⟩ := weights_nonneg s
  by_contra! h
  linarith

end Weights

variable {G G' : RibbonTangle.Tangle κ Coupon} {g : ℝ → ℝ} {a b a' b' : ℝ} {R : Set (Space × Space)}
  {C : Set (CouponPair κ Coupon)}

namespace Matching

variable (M : Matching G G' R C) (ρ : G.Strand → ℝ → ℝ)

/-- The framings along the family. -/
def blendFraming (s : ℝ) (e : G.Strand) (t : ℝ) : Space :=
  weight₀ s • framing G e t +
    (1 - weight₀ s - weight₂ s) • leftNormal (M.blendSpeed ρ (progress s) e t) +
    weight₂ s • framing G' (M.strand e) (ρ e t)

variable {M ρ}

lemma blendFraming_apply (s : ℝ) (e : G.Strand) (t : ℝ) (i : Fin 3) :
    M.blendFraming ρ s e t i = weight₀ s * framing G e t i +
      (1 - weight₀ s - weight₂ s) * leftNormal (M.blendSpeed ρ (progress s) e t) i +
      weight₂ s * framing G' (M.strand e) (ρ e t) i := by
  simp [blendFraming]

/-- The velocity of the segment between strands. -/
lemma hasDerivWithinAt_blendPoint (hρ : IsReparam ρ) (s : ℝ) (e : G.Strand) {t : ℝ}
    (ht : t ∈ G.domain e) :
    HasDerivWithinAt (M.blendPoint ρ s e) (M.blendSpeed ρ s e t) (G.domain e) t := by
  have h1 : HasDerivWithinAt (G.curve e) (speed G e t) (G.domain e) t := by
    rw [speed_eq_derivWithin]
    exact ((contDiffOn_curve G e).differentiableOn (by simp) t ht).hasDerivWithinAt
  have h2 : HasDerivWithinAt (G'.curve (M.strand e)) (speed G' (M.strand e) (ρ e t))
      (G'.domain (M.strand e)) (ρ e t) := by
    rw [speed_eq_derivWithin]
    exact ((contDiffOn_curve G' _).differentiableOn (by simp) _
      (hρ.mapsTo e ht)).hasDerivWithinAt
  have h3 := h2.scomp t (((hρ.smooth e).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
    (hρ.mapsTo e)
  exact h1.add ((h3.sub h1).const_smul s)

lemma velocity_blendPoint (hρ : IsReparam ρ) (s : ℝ) (e : G.Strand) {t : ℝ}
    (ht : t ∈ G.domain e) :
    (mfderivWithin 𝓘(ℝ) (𝓡 3) (M.blendPoint ρ s e) (G.domain e) t (1 : ℝ) : Space) =
      M.blendSpeed ρ s e t := by
  rw [mfderivWithin_eq_fderivWithin]
  exact (hasDerivWithinAt_blendPoint hρ s e ht).derivWithin (uniqueDiffOn_domain G e t ht)

/-- On its square the segment between corresponding coupons is a flat coupon. -/
lemma blendCoupon_eqOn {c : Fin G.numCoupons} {d : CouponPair κ Coupon}
    (h1 : EqOn (G.coupon c) d.point (Icc 0 1)) (h2 : EqOn (G'.coupon (M.eC c)) d.point' (Icc 0 1))
    (s : ℝ) :
    EqOn (M.blendCoupon s c) (flatCoupon ((1 - s) • d.corner + s • d.corner')
      ((1 - s) * d.width + s * d.width') ((1 - s) * d.height + s * d.height')) (Icc 0 1) :=
  fun p hp => by
    simp only [blendCoupon, h1 hp, h2 hp, CouponPair.point, CouponPair.point', flatCoupon]
    module

lemma contDiff_blendCoupon (c : Fin G.numCoupons) :
    ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => M.blendCoupon q.1 c q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => G.coupon c q.2 :=
    (contMDiff_iff_contDiff.1 (G.smooth_coupon c)).comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => G'.coupon (M.eC c) q.2 :=
    (contMDiff_iff_contDiff.1 (G'.smooth_coupon (M.eC c))).comp contDiff_snd
  exact h1.add (contDiff_fst.smul (h2.sub h1))

lemma periodic_blendFraming (hρ : IsReparam ρ) (s : ℝ) (i : Fin G.numLoops) :
    Periodic (M.blendFraming ρ s (.inl i)) 1 := fun t => by
  have h : framing G' (M.strand (.inl i)) (ρ (.inl i) t + 1) =
      framing G' (M.strand (.inl i)) (ρ (.inl i) t) := periodic_framing G' (M.eL i) _
  simp only [blendFraming, hρ.periodic_blendSpeed _ i t, periodic_framing G i t, hρ.add_one, h]

end Matching

/-- A smooth map that is a flat coupon on the square has the derivative of the coupon there. -/
lemma differential_eq_of_eqOn_flatCoupon {f : ℝ × ℝ → Space} (hf : ContDiff ℝ ∞ f) {q : Space}
    {r h : ℝ} (he : EqOn f (flatCoupon q r h) (Icc 0 1)) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (w : ℝ × ℝ) :
    (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p w : Space) =
      (r * w.1) • EuclideanSpace.single 0 1 + (h * w.2) • EuclideanSpace.single 1 1 := by
  have hs : UniqueDiffWithinAt ℝ (Icc (0 : ℝ × ℝ) 1) p := by
    rw [Icc_prod_eq]
    exact ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) p
      (by rwa [Icc_prod_eq] at hp)
  rw [← RibbonExamples.differential_flatCoupon q r h p w, differential, differential,
    mfderiv_eq_fderiv, mfderiv_eq_fderiv, ← (hf.differentiable (by simp) p).fderivWithin hs,
    ← ((RibbonExamples.contDiff_flatCoupon q r h).differentiable (by simp) p).fderivWithin hs,
    fderivWithin_congr he (he hp)]

variable (hA : Agrees (RibbonPicture.ofGraph G) (RibbonPicture.ofGraph G') g a b a' b' R C)
  (hG : G.numEnds = 0) (M : Matching G G' R C) {ρ : G.Strand → ℝ → ℝ}

include hA in
/-- The family of framings is to the left in the plane of the drawing. -/
lemma Agrees.area_blendFraming (hρ : Matching.IsReparam ρ) (s : ℝ) (e : G.Strand) {t : ℝ}
    (ht : t ∈ G.domain e) (himm : M.blendSpeed ρ (progress s) e t 0 ≠ 0 ∨
      M.blendSpeed ρ (progress s) e t 1 ≠ 0) :
    0 < M.blendSpeed ρ (progress s) e t 0 * M.blendFraming ρ s e t 1 -
      M.blendSpeed ρ (progress s) e t 1 * M.blendFraming ρ s e t 0 := by
  set v := M.blendSpeed ρ (progress s) e t with hv
  obtain ⟨h0, h2, h1⟩ := weights_nonneg s
  have hG0 : 0 < speed G e t 0 * framing G e t 1 - speed G e t 1 * framing G e t 0 :=
    (hA.framed (G.band e t, ⟨G.curve e t, G.velocity e t⟩, G.strandColour e)
      ⟨e, t, ht, 1, one_pos, by rw [one_smul]⟩).2
  have hG2 : 0 < speed G' (M.strand e) (ρ e t) 0 * framing G' (M.strand e) (ρ e t) 1 -
      speed G' (M.strand e) (ρ e t) 1 * framing G' (M.strand e) (ρ e t) 0 :=
    (hA.framed' (G'.band (M.strand e) (ρ e t),
      ⟨G'.curve (M.strand e) (ρ e t), G'.velocity (M.strand e) (ρ e t)⟩,
      G'.strandColour (M.strand e))
      ⟨_, _, hρ.mapsTo e ht, 1, one_pos, by rw [one_smul]⟩).2
  have hsq : 0 < v 0 * v 0 + v 1 * v 1 := by
    rcases himm with h | h <;> nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 0),
      mul_self_nonneg (v 1)]
  have t0 : 0 ≤ weight₀ s * (v 0 * framing G e t 1 - v 1 * framing G e t 0) ∧
      (0 < weight₀ s → 0 < weight₀ s * (v 0 * framing G e t 1 - v 1 * framing G e t 0)) := by
    rcases h0.eq_or_lt with h | h
    · simp [← h]
    · have : 0 < weight₀ s * (v 0 * framing G e t 1 - v 1 * framing G e t 0) := by
        rw [hv, progress_eq_zero h]
        simpa [Matching.blendSpeed] using mul_pos h hG0
      exact ⟨this.le, fun _ => this⟩
  have t2 : 0 ≤ weight₂ s * (v 0 * framing G' (M.strand e) (ρ e t) 1 -
        v 1 * framing G' (M.strand e) (ρ e t) 0) ∧
      (0 < weight₂ s → 0 < weight₂ s * (v 0 * framing G' (M.strand e) (ρ e t) 1 -
        v 1 * framing G' (M.strand e) (ρ e t) 0)) := by
    rcases h2.eq_or_lt with h | h
    · simp [← h]
    · have : 0 < weight₂ s * (v 0 * framing G' (M.strand e) (ρ e t) 1 -
          v 1 * framing G' (M.strand e) (ρ e t) 0) := by
        rw [hv, progress_eq_one h]
        simp only [Matching.blendSpeed_apply]
        nlinarith [mul_pos (mul_pos h (hρ.deriv_pos e t)) hG2]
      exact ⟨this.le, fun _ => this⟩
  have key : v 0 * M.blendFraming ρ s e t 1 - v 1 * M.blendFraming ρ s e t 0 =
      weight₀ s * (v 0 * framing G e t 1 - v 1 * framing G e t 0) +
        (1 - weight₀ s - weight₂ s) * (v 0 * v 0 + v 1 * v 1) +
        weight₂ s * (v 0 * framing G' (M.strand e) (ρ e t) 1 -
          v 1 * framing G' (M.strand e) (ρ e t) 0) := by
    simp only [Matching.blendFraming_apply, leftNormal, ← hv]
    simp
    ring
  rw [key]
  have t1 := mul_nonneg h1 hsq.le
  rcases weights_cases s with h | h | h
  · linarith [t0.2 h, t2.1]
  · linarith [mul_pos h hsq, t0.1, t2.1]
  · linarith [t2.2 h, t0.1]

include hA in
/-- At an end on a coupon the family runs vertically, in the direction of the end, and is framed
along the side, to the left. -/
lemma Agrees.exists_blend_end (hρ : Matching.IsReparam ρ) (s : ℝ) {i : Fin G.numEdges}
    {bb : Fin 2} {c : Fin G.numCoupons} {q : (G.label c).Port} {d : CouponPair κ Coupon}
    (h1 : EqOn (G.coupon c) d.point (Icc 0 1)) (h2 : EqOn (G'.coupon (M.eC c)) d.point' (Icc 0 1))
    (hd : d ∈ C) (hx : G.endpoint (i, bb) = Sum.inl ⟨c, q⟩) :
    ∃ x y : ℝ, (0 < if ((G.label c).portEnd q).2 then x else -x) ∧ x * y < 0 ∧
      M.blendSpeed ρ (progress s) (.inr i) ((bb : ℕ) : ℝ) =
        (x * ((1 - progress s) * d.height + progress s * d.height')) •
          EuclideanSpace.single 1 1 ∧
      M.blendFraming ρ s (.inr i) ((bb : ℕ) : ℝ) =
        (y * ((1 - progress s) * d.width + progress s * d.width')) •
          EuclideanSpace.single 0 1 := by
  set σ := progress s
  have hσ := progress_mem s
  have F := hA.fits d hd
  have hpos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - σ) * x + σ * y := fun _ _ => blend_pos hσ
  have hh := hpos _ _ F.height_pos F.height'_pos
  have hr := hpos _ _ F.width_pos F.width'_pos
  have hρb : ρ (.inr i) ((bb : ℕ) : ℝ) = ((bb : ℕ) : ℝ) := by
    fin_cases bb <;> simp [hρ.map_zero, hρ.map_one]
  obtain ⟨-, -, hat, α, -, hα, -, hvα, -⟩ := G.attached i bb c q hx
  have hp := (G.label c).portPoint_mem q
  set σ₀ := (1 - 2 * ((bb : ℕ) : ℝ)) * (2 * ((G.label c).portPoint q).2 - 1)
  obtain ⟨-, v0, v2, v1, E, hE, hn⟩ := end_speed F.width_pos F.height_pos h1 hp hat
  obtain ⟨-, v0', v2', v1', E', hE', hn'⟩ := end_speed F.width'_pos F.height'_pos h2 hp
    (hA.end_eq M hx)
  have hαh : speed G (.inr i) ((bb : ℕ) : ℝ) 1 = α * d.height := by
    have h := hvα.trans (congrArg (α • ·)
      (RibbonTangle.differential_coupon_of_flat (fun p hp => h1 hp) hp (0, 1)))
    have h' : speed G (.inr i) ((bb : ℕ) : ℝ) =
        α • ((d.height * (1 : ℝ)) • (EuclideanSpace.single 1 1 : Space)) :=
      (show speed G (.inr i) ((bb : ℕ) : ℝ) = _ from h).trans (by simp; rfl)
    simp [h']
  set A := (1 - σ) * speed G (.inr i) ((bb : ℕ) : ℝ) 1 +
    σ * deriv (ρ (.inr i)) ((bb : ℕ) : ℝ) * speed G' (.inr (M.eE i)) ((bb : ℕ) : ℝ) 1 with hA'
  have hA0 : 0 < σ₀ * A := by
    have := hpos _ _ v1 (mul_pos (hρ.deriv_pos (.inr i) ((bb : ℕ) : ℝ)) v1')
    rw [hA']
    linarith
  set B := weight₀ s * (d.width * E) - (1 - weight₀ s - weight₂ s) * A +
    weight₂ s * (d.width' * E') with hB'
  have hB0 : σ₀ * B < 0 := by
    obtain ⟨w0, w2, w1⟩ := weights_nonneg s
    have e0 : 0 < -(σ₀ * (d.width * E)) := by linarith
    have e2 : 0 < -(σ₀ * (d.width' * E')) := by linarith
    have n0 := mul_nonneg w0 e0.le
    have n2 := mul_nonneg w2 e2.le
    have n1 := mul_nonneg w1 hA0.le
    rw [hB']
    rcases weights_cases s with hw | hw | hw
    · linarith [mul_pos hw e0]
    · linarith [mul_pos hw hA0]
    · linarith [mul_pos hw e2]
  clear_value A B
  refine ⟨A / ((1 - σ) * d.height + σ * d.height'), B / ((1 - σ) * d.width + σ * d.width'),
    ?_, ?_, ?_, ?_⟩
  · have hαA : 0 < α * A := by
      have hm : 0 < (σ₀ * speed G (.inr i) ((bb : ℕ) : ℝ) 1) * (σ₀ * A) := mul_pos v1 hA0
      rw [hαh] at hm
      by_contra! hle
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hle
        (neg_nonpos.2 (mul_nonneg (mul_self_nonneg σ₀) F.height_pos.le))]
    revert hα
    show (0 < if ((G.label c).portEnd q).2 then α else -α) →
      0 < if ((G.label c).portEnd q).2 then A / _ else -(A / _)
    split <;> intro hα
    · exact div_pos ((pos_iff_pos_of_mul_pos hαA).1 hα) hh
    · exact neg_pos.2 (div_neg_of_neg_of_pos ((neg_iff_neg_of_mul_pos hαA).1 (by linarith)) hh)
  · rw [div_mul_div_comm]
    refine div_neg_of_neg_of_pos ?_ (mul_pos hh hr)
    have : σ₀ * A * (σ₀ * B) < 0 := mul_neg_of_pos_of_neg hA0 hB0
    by_contra! hle
    nlinarith [mul_nonneg (mul_self_nonneg σ₀) hle]
  · rw [div_mul_cancel₀ _ hh.ne']
    refine PiLp.ext fun k => ?_
    rw [Matching.blendSpeed_apply, hρb]
    fin_cases k <;> simp [hA', v0, v2, v0', v2']
  · rw [div_mul_cancel₀ _ hr.ne']
    have hv : M.blendSpeed ρ σ (.inr i) ((bb : ℕ) : ℝ) = A • EuclideanSpace.single 1 1 := by
      refine PiLp.ext fun k => ?_
      rw [Matching.blendSpeed_apply, hρb]
      fin_cases k <;> simp [hA', v0, v2, v0', v2']
    have fn : framing G (.inr i) ((bb : ℕ) : ℝ) =
        (d.width * E) • (EuclideanSpace.single 0 1 : Space) := hn
    have fn' : framing G' (M.strand (.inr i)) ((bb : ℕ) : ℝ) =
        (d.width' * E') • (EuclideanSpace.single 0 1 : Space) := hn'
    rw [Matching.blendFraming, hv, hρb, fn, fn']
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [leftNormal, hB']
    ring

include hA hG in
/-- The pieces of the family are those of closed graphs. -/
lemma Agrees.exists_blendGraph (hρ : Matching.IsReparam ρ)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b : G.Strand × ℝ, a.2 ∈ G.domain a.1 →
      b.2 ∈ G.domain b.1 → M.blendPoint ρ s a.1 a.2 = M.blendPoint ρ s b.1 b.2 → SameParam G a b)
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ e, ∀ t ∈ G.domain e,
      M.blendSpeed ρ s e t 0 ≠ 0 ∨ M.blendSpeed ρ s e t 1 ≠ 0)
    (havd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ e, ∀ t ∈ interior (G.domain e), ∀ c,
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, M.blendPoint ρ s e t ≠ M.blendCoupon s c p) (s : ℝ) :
    ∃ S : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space, S.1.HasPieces G
      (fun i t => bundlePoint (M.blendPoint ρ (progress s) (.inl i) t)
        (M.blendFraming ρ s (.inl i) t))
      (fun i t => bundlePoint (M.blendPoint ρ (progress s) (.inr i) t)
        (M.blendFraming ρ s (.inr i) t))
      (fun c p => M.blendCoupon (progress s) c p) := by
  set σ := progress s
  have hσ := progress_mem s
  choose d hdC hdl hd1 hd2 using M.coupon
  have F := fun c => hA.fits (d c) (hdC c)
  set r : Fin G.numCoupons → ℝ := fun c => (1 - σ) * (d c).width + σ * (d c).width'
  set h : Fin G.numCoupons → ℝ := fun c => (1 - σ) * (d c).height + σ * (d c).height'
  have hpos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - σ) * x + σ * y := fun _ _ => blend_pos hσ
  have hr : ∀ c, 0 < r c := fun c => hpos _ _ (F c).width_pos (F c).width'_pos
  have hh : ∀ c, 0 < h c := fun c => hpos _ _ (F c).height_pos (F c).height'_pos
  have hflat := fun c => Matching.blendCoupon_eqOn (M := M) (hd1 c) (hd2 c) σ
  have hcsm : ∀ c, ContDiff ℝ ∞ (M.blendCoupon σ c) := fun c =>
    (Matching.contDiff_blendCoupon c).comp (contDiff_const.prodMk contDiff_id)
  have hdiff : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ w : ℝ × ℝ,
      (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (M.blendCoupon σ c) p w : Space) =
        (r c * w.1) • EuclideanSpace.single 0 1 + (h c * w.2) • EuclideanSpace.single 1 1 :=
    fun c p hp w => differential_eq_of_eqOn_flatCoupon (hcsm c) (hflat c) hp w
  have hcinj : InjOn (fun p : Fin G.numCoupons × (ℝ × ℝ) => M.blendCoupon σ p.1 p.2)
      {p | p.2 ∈ Icc (0 : ℝ × ℝ) 1} := by
    rintro ⟨c, p⟩ hp ⟨c', p'⟩ hp' e
    dsimp only [Set.mem_ofPred_eq] at hp hp' e
    by_cases hc : c = c'
    · subst hc
      rw [hflat c hp, hflat c hp'] at e
      exact Prod.ext rfl (RibbonExamples.flatCoupon_injective _ (hr c).ne' (hh c).ne' e)
    exfalso
    have hne : d c ≠ d c' := fun hd => hc (congrArg Prod.fst (G.injOn_coupon (x₁ := (c, p))
      (x₂ := (c', p)) hp hp ((hd1 c hp).trans (hd ▸ (hd1 c' hp).symm))))
    have hp2 : p.2 ∈ Icc (0 : ℝ) 1 := ⟨hp.1.2, hp.2.2⟩
    have hp2' : p'.2 ∈ Icc (0 : ℝ) 1 := ⟨hp'.1.2, hp'.2.2⟩
    have e1 := congrArg (fun z : Space => z 1) e
    simp only [Matching.blendCoupon_apply, hd1 c hp, hd1 c' hp', hd2 c hp, hd2 c' hp'] at e1
    simp [flatCoupon] at e1
    rw [← (F c).map_height _ hp2, ← (F c').map_height _ hp2'] at e1
    have band : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, (d c).corner 1 + (d c).height * u ∈ (d c).band ∧
        (d c).corner 1 + (d c).height * u ∈ Icc a b := fun c u hu => by
      have hlt := (F c).lt_left
      have hgt := (F c).lt_right
      have m1 := mul_nonneg (F c).height_pos.le hu.1
      have m2 := mul_le_mul_of_nonneg_left hu.2 (F c).height_pos.le
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    obtain ⟨b1, y1⟩ := band c _ hp2
    obtain ⟨b2, y2⟩ := band c' _ hp2'
    refine blend_ne hσ ?_ e1
    rcases lt_trichotomy ((d c).corner 1 + (d c).height * p.2)
      ((d c').corner 1 + (d c').height * p'.2) with hlt | heq | hlt
    · exact mul_pos_of_neg_of_neg (sub_neg.2 hlt) (sub_neg.2 (hA.strictMonoOn y1 y2 hlt))
    · exact absurd (heq ▸ b1) fun hb =>
        disjoint_left.1 (hA.disjoint (hdC c) (hdC c') hne) hb b2
    · exact mul_pos (sub_pos.2 hlt) (sub_pos.2 (hA.strictMonoOn y2 y1 hlt))
  have hρb : ∀ i (bb : Fin 2), ρ (.inr i) ((bb : ℕ) : ℝ) = ((bb : ℕ) : ℝ) := fun i bb => by
    fin_cases bb <;> simp [hρ.map_zero, hρ.map_one]
  have hend : ∀ {i bb c} {j : (G.label c).Port}, G.endpoint (i, bb) = Sum.inl ⟨c, j⟩ →
      M.blendPoint ρ σ (.inr i) ((bb : ℕ) : ℝ) =
        M.blendCoupon σ c ((G.label c).portPoint j) := fun {i bb c j} hb => by
    simp only [Matching.blendPoint, Matching.blendCoupon, Sum.map_inr, Matching.strand, hρb,
      hA.end_eq M hb, show G.curve (.inr i) ((bb : ℕ) : ℝ) = _ from (G.attached i bb c j hb).2.2.1]
  have harea := fun (e : G.Strand) t (ht : t ∈ G.domain e) =>
    hA.area_blendFraming M hρ s e ht (himm σ hσ e t ht)
  have hsm : ∀ e, ContDiffOn ℝ ∞ (M.blendPoint ρ σ e) (G.domain e) := fun e =>
    (contDiffOn_curve G e).add ((((contDiffOn_curve G' _).comp (hρ.smooth e).contDiffOn
      (hρ.mapsTo e)).sub (contDiffOn_curve G e)).const_smul σ)
  have hsmf : ∀ e, ContDiffOn ℝ ∞ (M.blendFraming ρ s e) (G.domain e) := fun e => by
    have hd : ContDiffOn ℝ ∞ (M.blendSpeed ρ σ e) (G.domain e) :=
      (contDiffOn_speed G e).add ((((contDiff_infty_iff_deriv.1 (hρ.smooth e)).2.contDiffOn.smul
        ((contDiffOn_speed G' _).comp (hρ.smooth e).contDiffOn (hρ.mapsTo e))).sub
          (contDiffOn_speed G e)).const_smul σ)
    exact (((contDiffOn_framing G e).const_smul _).add
      ((contDiff_leftNormal.comp_contDiffOn hd).const_smul _)).add
        (((contDiffOn_framing G' _).comp (hρ.smooth e).contDiffOn (hρ.mapsTo e)).const_smul _)
  let P : RibbonPieces κ Coupon (𝓡 3) Space :=
    { numLoops := G.numLoops, numEdges := G.numEdges, numCoupons := G.numCoupons
      loop := fun i t => bundlePoint (M.blendPoint ρ σ (.inl i) t) (M.blendFraming ρ s (.inl i) t)
      edge := fun i t => bundlePoint (M.blendPoint ρ σ (.inr i) t) (M.blendFraming ρ s (.inr i) t)
      coupon := fun c p => M.blendCoupon σ c p
      loopColour := G.loopColour, edgeColour := G.edgeColour, label := G.label }
  have hall : ∀ q, P.IsAttached q := fun q => by
    obtain ⟨⟨c, j⟩, hx⟩ := G.exists_endpoint_eq_inl hG q
    exact ⟨⟨c, j⟩, hend hx⟩
  have hP : P.IsValid :=
    { isFramedLinkBand :=
        { smooth := fun i => contMDiffOn_univ.1
            (contMDiffOn_bundlePoint (hsm (.inl i)) (hsmf (.inl i)))
          periodic := fun i t => congrArg₂ bundlePoint (hρ.periodic_blendPoint σ i t)
            (Matching.periodic_blendFraming hρ s i t)
          injective := fun i j x y he => by
            obtain ⟨hij, hk⟩ := hinj σ hσ (.inl i, x) (.inl j, y) trivial trivial he
            refine ⟨Sum.inl.inj hij, ?_⟩
            rcases hk with rfl | ⟨_, _, hk⟩
            exacts [⟨0, by simp⟩, hk]
          independent := fun i t => by
            have hv := Matching.velocity_blendPoint (M := M) hρ σ (.inl i) (mem_univ t)
            rw [show G.domain (.inl i) = univ from rfl, mfderivWithin_univ] at hv
            show LinearIndependent ℝ (M := Space) ![(mfderiv 𝓘(ℝ) (𝓡 3)
              (M.blendPoint ρ σ (.inl i)) t (1 : ℝ) : Space), M.blendFraming ρ s (.inl i) t]
            exact hv ▸ linearIndependent_of_area (harea _ t trivial) }
      smooth_edge := fun i => contMDiffOn_bundlePoint (hsm (.inr i)) (hsmf (.inr i))
      independent_edge := fun i t ht => by
        have hv := Matching.velocity_blendPoint (M := M) hρ σ (.inr i) (t := t) ht
        show LinearIndependent ℝ (M := Space) ![(mfderivWithin 𝓘(ℝ) (𝓡 3)
          (M.blendPoint ρ σ (.inr i)) (G.domain (.inr i)) t (1 : ℝ) : Space),
            M.blendFraming ρ s (.inr i) t]
        exact hv ▸ linearIndependent_of_area (harea _ t ht)
      smooth_coupon := fun c => contMDiff_iff_contDiff.2 (hcsm c)
      immersed_coupon := fun c p hp v w hvw => by
        have e := (hdiff c p hp v).symm.trans (Eq.trans hvw (hdiff c p hp w))
        have e0 := congrArg (fun z : Space => z 0) e
        have e1 := congrArg (fun z : Space => z 1) e
        simp [(hr c).ne', (hh c).ne'] at e0 e1
        exact Prod.ext e0 e1
      injOn_edge := by
        rintro ⟨i, x⟩ hx ⟨j, y⟩ hy he
        obtain ⟨hij, hk⟩ := hinj σ hσ (.inr i, x) (.inr j, y) hx hy he
        obtain rfl : i = j := Sum.inr.inj hij
        rcases hk with hxy | ⟨k, hk, -⟩
        · exact Prod.ext rfl hxy
        · exact absurd hk Sum.inr_ne_inl
      injOn_coupon := hcinj
      loop_ne_edge := fun i j x t ht he => Sum.inl_ne_inr
        (hinj σ hσ (.inl i, x) (.inr j, t) trivial ht he).1
      loop_notMem_coupon := fun i x c ⟨p, hp, he⟩ =>
        havd σ hσ (.inl i) x ((interior_univ (X := ℝ)).symm ▸ mem_univ x :) c p hp he.symm
      edge_notMem_coupon := fun i t ht c ⟨p, hp, he⟩ =>
        havd σ hσ (.inr i) t ((interior_Icc (a := (0 : ℝ)) (b := 1)).symm ▸ ht :) c p hp he.symm
      free_notMem := fun q hq => absurd (hall q) hq
      port_used := fun ⟨c, j⟩ => by
        obtain ⟨q, hq⟩ := G.endpoint.surjective (Sum.inl ⟨c, j⟩)
        exact ⟨q, hend hq⟩
      attached := fun i bb c p hpt => by
        obtain ⟨⟨c', q⟩, hx⟩ := G.exists_endpoint_eq_inl hG (i, bb)
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hcinj (x₁ := (c', (G.label c').portPoint q))
          (x₂ := (c, (G.label c).portPoint p)) ((G.label c').portPoint_mem q)
          ((G.label c).portPoint_mem p) ((hend hx).symm.trans hpt))
        dsimp only at e₁
        subst e₁
        obtain rfl := (G.label c').portPoint_injective e₂
        obtain ⟨k1, k2, -⟩ := G.attached i bb c' q hx
        obtain ⟨A, B, hA0, hAB, hv, hf⟩ := hA.exists_blend_end M hρ s (hd1 c') (hd2 c') (hdC c') hx
        have hp := (G.label c').portPoint_mem q
        refine ⟨k1, k2, A, B, hA0, hAB, ?_, ?_⟩
        · refine (Matching.velocity_blendPoint hρ σ (.inr i) (arcEnd_mem_Icc bb)).trans ?_
          show _ = A • (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (M.blendCoupon σ c')
            ((G.label c').portPoint q) (0, 1) : Space)
          rw [hdiff c' _ hp]
          exact hv.trans (by simp [h, σ, smul_smul])
        · show M.blendFraming ρ s (.inr i) _ = B • (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3)
            (M.blendCoupon σ c') ((G.label c').portPoint q) (1, 0) : Space)
          rw [hdiff c' _ hp]
          exact hf.trans (by simp [r, σ, smul_smul]) }
  exact ⟨hP.toClosed hall, Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **Graphs with agreeing pictures are isotopic.** -/
theorem Agrees.isIsotopic {T T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    (hA : Agrees (RibbonPicture.ofGraph T.1) (RibbonPicture.ofGraph T'.1) g a b a' b' R C) :
    T.IsIsotopic T' := by
  obtain ⟨M⟩ := hA.exists_matching T.2 T'.2
  obtain ⟨ρ, hρ, h⟩ := hA.exists_reparam T.2 M
  have hgraph := hA.exists_blendGraph T.2 M hρ (fun s hs => (h s hs).1) (fun s hs => (h s hs).2.1)
    fun s hs => (h s hs).2.2
  obtain ⟨B, hB⟩ := hgraph 1
  have hp : ContDiff ℝ ∞ progress := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hw0 : ContDiff ℝ ∞ weight₀ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hw2 : ContDiff ℝ ∞ weight₂ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have p0 : progress 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have a0 : weight₀ 0 = 1 := by simp [weight₀]
  have b0 : weight₂ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have zero : ∀ e : T.1.Strand, ∀ t, M.blendPoint ρ (progress 0) e t = T.1.curve e t ∧
      M.blendFraming ρ 0 e t = framing T.1 e t := fun e t => by
    simp [Matching.blendPoint, Matching.blendFraming, p0, a0, b0]
  have hzero : ∀ e : T.1.Strand, ∀ t, bundlePoint (M.blendPoint ρ (progress 0) e t)
      (M.blendFraming ρ 0 e t) = T.1.band e t := fun e t => by
    rw [(zero e t).1, (zero e t).2]
    rfl
  have hfam : ∀ e : T.1.Strand, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞
      (fun q : ℝ × ℝ => bundlePoint (M.blendPoint ρ (progress q.1) e q.2)
        (M.blendFraming ρ q.1 e q.2)) (univ ×ˢ T.1.domain e) := fun e => by
    have hm : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ T.1.domain e) (T.1.domain e) :=
      fun _ hq => hq.2
    have hm' : MapsTo (fun q : ℝ × ℝ => ρ e q.2) ((univ : Set ℝ) ×ˢ T.1.domain e)
        (T'.1.domain (M.strand e)) := fun _ hq => hρ.mapsTo e hq.2
    have hr : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ρ e q.2) ((univ : Set ℝ) ×ˢ T.1.domain e) :=
      ((hρ.smooth e).comp contDiff_snd).contDiffOn
    have hσ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => progress q.1)
        ((univ : Set ℝ) ×ˢ T.1.domain e) := (hp.comp contDiff_fst).contDiffOn
    have hwa : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => weight₀ q.1)
        ((univ : Set ℝ) ×ˢ T.1.domain e) := (hw0.comp contDiff_fst).contDiffOn
    have hwb : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => weight₂ q.1)
        ((univ : Set ℝ) ×ˢ T.1.domain e) := (hw2.comp contDiff_fst).contDiffOn
    have c1 := (contDiffOn_curve T.1 e).comp contDiffOn_snd hm
    have s1 := (contDiffOn_speed T.1 e).comp contDiffOn_snd hm
    have hspeed : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => M.blendSpeed ρ (progress q.1) e q.2)
        ((univ : Set ℝ) ×ˢ T.1.domain e) :=
      s1.add (hσ.smul (((((contDiff_infty_iff_deriv.1 (hρ.smooth e)).2.comp
        contDiff_snd).contDiffOn).smul ((contDiffOn_speed T'.1 _).comp hr hm')).sub s1))
    exact contMDiffOn_bundlePoint
      (c1.add (hσ.smul (((contDiffOn_curve T'.1 _).comp hr hm').sub c1)))
      (((hwa.smul ((contDiffOn_framing T.1 e).comp contDiffOn_snd hm)).add
        (((contDiffOn_const.sub hwa).sub hwb).smul
          (contDiff_leftNormal.comp_contDiffOn hspeed))).add
          (hwb.smul ((contDiffOn_framing T'.1 _).comp hr hm')))
  have step1 : T.IsIsotopic B := by
    refine T.isIsotopic_of_pieceFamily
      (l := fun i q => bundlePoint (M.blendPoint ρ (progress q.1) (.inl i) q.2)
        (M.blendFraming ρ q.1 (.inl i) q.2))
      (e := fun i q => bundlePoint (M.blendPoint ρ (progress q.1) (.inr i) q.2)
        (M.blendFraming ρ q.1 (.inr i) q.2))
      (c := fun c q => M.blendCoupon (progress q.1) c q.2)
      (fun i => contMDiffOn_univ.1 (by rw [← univ_prod_univ]; exact hfam (.inl i)))
      (fun i => hfam (.inr i))
      (fun c => contMDiff_iff_contDiff.2 ((Matching.contDiff_blendCoupon (M := M) c).comp
        ((hp.comp contDiff_fst).prodMk contDiff_snd)))
      hgraph ?_ hB
    exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun i t => (hzero (.inl i) t).symm, fun i t _ => (hzero (.inr i) t).symm,
      fun c p _ => show T.1.coupon c p = M.blendCoupon (progress 0) c p by
        simp [Matching.blendCoupon, p0]⟩
  -- the changes of parameter of the second graph are undone
  let φ : Fin T'.1.numLoops → ℝ → CircleReparam := fun i => (⟨ρ (.inl (M.eL.symm i)),
    hρ.smooth _, hρ.deriv_pos _, hρ.add_one _⟩ : CircleReparam).toId
  let k : Fin T'.1.numEdges → ℝ → IntervalReparam := fun i => (⟨ρ (.inr (M.eE.symm i)),
    hρ.smooth _, hρ.deriv_pos _, hρ.map_zero _, hρ.map_one _, hρ.surjective _⟩ :
      IntervalReparam).toId
  have hsl : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (φ i q.1).toFun q.2 := fun i =>
    ((hρ.smooth _).comp contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_snd.sub ((hρ.smooth _).comp contDiff_snd)))
  have hse : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (k i q.1).toFun q.2 := fun i =>
    ((hρ.smooth _).comp contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_snd.sub ((hρ.smooth _).comp contDiff_snd)))
  refine step1.trans _ _ _ (T'.isIsotopic_of_pieceFamily
    (l := fun i q => T'.1.loop i ((φ i q.1).toFun q.2))
    (e := fun i q => T'.1.edge i ((k i q.1).toFun q.2))
    (c := fun c q => T'.1.coupon c q.2)
    (fun i => (T'.1.isFramedLinkBand.smooth i).comp (hsl i).contMDiff)
    (fun i => (T'.1.smooth_edge i).comp (hse i).contMDiff.contMDiffOn
      fun q hq => (k i q.1).mem_Icc hq.2)
    (fun c => (T'.1.smooth_coupon c).comp contDiff_snd.contMDiff) (fun s => ?_) ?_ ?_)
  · refine T'.exists_hasPieces_reparameter (fun i => φ i s) (fun i => k i s)
      (R := fun _ => id) (fun c => ⟨contDiff_id, bijOn_id _,
        fun p _ => by rw [fderiv_id]; exact injective_id, fun _ _ => rfl,
        (T'.1.label c).mem_side_portPoint,
        fun p _ => ⟨1, one_pos, by rw [fderiv_id]; rfl⟩⟩)
      (fun i => (T'.1.isFramedLinkBand.smooth i).comp (φ i s).smooth.contMDiff)
      (fun i t => by simp only [(φ i s).map_add_one]; exact T'.1.isFramedLinkBand.periodic i _)
      (fun i t => rfl) (fun i t => RibbonTangle.independent T'.1 (.inl i) trivial)
      (fun i => (T'.1.smooth_edge i).comp (k i s).smooth.contMDiff.contMDiffOn
        fun t ht => (k i s).mem_Icc ht)
      (fun i t _ => rfl)
      (fun i t ht => RibbonTangle.independent T'.1 (.inr i) ((k i s).mem_Icc ht))
      fun i bb => ⟨1, one_pos, ?_⟩
    have : (k i s).toFun ((bb : ℕ) : ℝ) = ((bb : ℕ) : ℝ) := by
      fin_cases bb <;> simp [(k i s).map_zero, (k i s).map_one]
    rw [one_smul, this]
  · obtain ⟨fL, fE, fC, b1, b2, b3, b4, b5, b6⟩ := hB
    have p1 : progress 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have a1 : weight₀ 1 = 0 := by
      rw [weight₀, Real.smoothTransition.one_of_one_le (by norm_num), sub_self]
    have c1 : weight₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hband : ∀ e t, bundlePoint (M.blendPoint ρ (progress 1) e t)
        (M.blendFraming ρ 1 e t) = T'.1.band (M.strand e) (ρ e t) := fun e t => by
      rw [show M.blendPoint ρ (progress 1) e t = T'.1.curve (M.strand e) (ρ e t) by
        simp [Matching.blendPoint, p1],
        show M.blendFraming ρ 1 e t = framing T'.1 (M.strand e) (ρ e t) by
        simp [Matching.blendFraming, a1, c1]]
      rfl
    refine ⟨M.eL.symm.trans fL, M.eE.symm.trans fE, M.eC.symm.trans fC, fun i => ?_, fun i => ?_,
      fun c => ?_, fun i t => ?_, fun i t ht => ?_, fun c p hp => ?_⟩
    · simpa using (b1 (M.eL.symm i)).trans (M.loopColour (M.eL.symm i)).symm
    · simpa using (b2 (M.eE.symm i)).trans (M.edgeColour (M.eE.symm i)).symm
    · simpa using (b3 (M.eC.symm c)).trans (M.label (M.eC.symm c)).symm
    · refine (b4 (M.eL.symm i) t).trans ((hband (.inl (M.eL.symm i)) t).trans ?_)
      simp [φ, CircleReparam.toId, EmbeddedRibbonGraph.band]
    · refine (b5 (M.eE.symm i) t ht).trans ((hband (.inr (M.eE.symm i)) t).trans ?_)
      simp [k, IntervalReparam.toId, EmbeddedRibbonGraph.band]
    · refine (b6 (M.eC.symm c) p hp).trans ?_
      show M.blendCoupon (progress 1) (M.eC.symm c) p = _
      simp [Matching.blendCoupon, p1]
  · exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun i t => by simp [φ, CircleReparam.toId],
      fun i t _ => by simp [k, IntervalReparam.toId], fun c p _ => rfl⟩

/-- **Two closed graphs in space drawn by one sliced diagram are isotopic.** -/
theorem isIsotopic_of_isDrawing {T T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    {s t : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}
    (h : IsDrawing (RibbonPicture.ofGraph T.1) d)
    (h' : IsDrawing (RibbonPicture.ofGraph T'.1) d) : T.IsIsotopic T' :=
  let ⟨_, _, _, hA⟩ := exists_agrees_of_isDrawing h h'
  hA.isIsotopic

end Canon.Skein.OneWord

end
