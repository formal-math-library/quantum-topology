/-
Rows of trimmed discs give rows of the discs themselves.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Circles
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Fins

/-!
# Rows carried back from trimmed discs

Let some discs of a plumbed family be the discs of radius `c ≤ 1` of other discs, read as unit
discs, with the double points carried along.  A plan of rows for the trimmed family, multiplied by
`c`, is a plan for the discs themselves, with the same filled corners and the same framed circles
of width `c` times as large.

## Main results

* `DiscEmbedding.univBall_smul`: the squeeze into a ball commutes with homotheties.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_scaled`: the plan.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- The squeeze onto a ball about `0` commutes with homotheties. -/
theorem univBall_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {c r : ℝ}
    (hc : 0 < c) (hr : 0 < r) (x : F) :
    OpenPartialHomeomorph.univBall (0 : F) (c * r) x =
      c • OpenPartialHomeomorph.univBall (0 : F) r x := by
  rw [OpenPartialHomeomorph.univBall, dif_pos (mul_pos hc hr), OpenPartialHomeomorph.univBall,
    dif_pos hr]
  simp [OpenPartialHomeomorph.unitBallBall, smul_smul]

/-- The corner with its frame is homogeneous. -/
theorem cornerModel_smul (b : Bool) (c t τ y : ℝ) (w : ℂ) :
    cornerModel b (c * t) ((τ : ℂ) + ((c * y : ℝ) : ℂ) * I, c • w) =
      c • cornerModel b t ((τ : ℂ) + (y : ℂ) * I, w) := by
  simp [cornerModel, Complex.ext_iff, Prod.ext_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

namespace PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι κ : Type*}
  {C : PlumbedDiscs J M ι} {D : PlumbedDiscs J M κ}

/-- **Rows carried back.**  The plan for the discs `D` whose discs of radius `c` are the discs
`e i` of `C`: the filled corners are the same, and so are the circles, the width scaled. -/
theorem CornerPlan.exists_scaled (P : C.CornerPlan) {e : κ → ι} (he : Injective e) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hr : C.radius ≤ D.radius / c)
    (hf : ∀ i p, C.toFun (e i) p = D.toFun i (c • p))
    (hpairs : ∀ w ∈ D.pairs, ((e w.1.1, c⁻¹ • w.1.2), (e w.2.1, c⁻¹ • w.2.2)) ∈ C.pairs ∧
      C.sign ((e w.1.1, c⁻¹ • w.1.2), (e w.2.1, c⁻¹ • w.2.2)) = D.sign w) :
    ∃ Q : D.CornerPlan, Q.scale = c * P.scale ∧ Q.len = c * P.len ∧ ∀ w ∈ D.pairs,
      Q.fin w = P.fin ((e w.1.1, c⁻¹ • w.1.2), (e w.2.1, c⁻¹ • w.2.2)) ∧
      ∀ η, 0 < η →
        Q.circle (c * η) w = P.circle η ((e w.1.1, c⁻¹ • w.1.2), (e w.2.1, c⁻¹ • w.2.2)) := by
  classical
  set f : (κ × ℂ) × (κ × ℂ) → (ι × ℂ) × (ι × ℂ) :=
    fun w => ((e w.1.1, c⁻¹ • w.1.2), (e w.2.1, c⁻¹ • w.2.2))
  have hfinj : Injective f := fun w w' h => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ : (e w.1.1 = e w'.1.1 ∧ c⁻¹ • w.1.2 = c⁻¹ • w'.1.2) ∧
        e w.2.1 = e w'.2.1 ∧ c⁻¹ • w.2.2 = c⁻¹ • w'.2.2 := by simpa [f, Prod.ext_iff] using h
    exact Prod.ext (Prod.ext (he h1) (smul_right_injective ℂ (inv_ne_zero hc.ne') h2))
      (Prod.ext (he h3) (smul_right_injective ℂ (inv_ne_zero hc.ne') h4))
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  have hcn : ∀ x : ℂ, ‖c • x‖ = c * ‖x‖ := fun x => by rw [norm_smul, Real.norm_of_nonneg hc.le]
  have hci : ∀ x : ℂ, ‖c⁻¹ • x‖ = c⁻¹ * ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
  have hsh : ∀ (w : (κ × ℂ) × (κ × ℂ)) (a : ℝ) (z : ℂ),
      c⁻¹ • (c • P.start (f w) + ((c * a : ℝ) : ℂ) + c • z) = P.start (f w) + (a : ℂ) + z :=
    fun w a z => by
      rw [show ((c * a : ℝ) : ℂ) = c • (a : ℂ) by simp, ← smul_add, ← smul_add,
        inv_smul_smul₀ hc.ne']
  let mv : κ → ℂ → ℂ := fun i x => c • P.move (e i) (c⁻¹ • x)
  have hsmall : ∀ z : ℂ, ‖z‖ < 8 * (c * P.scale) → ‖c⁻¹ • z‖ < 8 * P.scale := fun z hz => by
    rw [hci, inv_mul_lt_iff₀ hc]
    linarith
  let Q : D.CornerPlan :=
    { move := mv
      start := fun w => c • P.start (f w)
      len := c * P.len
      scale := c * P.scale
      scale_pos := ⟨mul_pos hc ht,
        by nlinarith [mul_le_mul_of_nonneg_left htr hc.le, (le_div_iff₀ hc).1 hr],
        by nlinarith [mul_lt_mul_of_pos_left htl hc]⟩
      self := fun w hw => he (P.self _ (hpairs w hw).1)
      contDiff := fun i => ((P.contDiff (e i)).comp (contDiff_id.const_smul c⁻¹)).const_smul c
      bijective_fderiv := fun i x => by
        have hd : HasFDerivAt (mv i) (c • (fderiv ℝ (P.move (e i)) (c⁻¹ • x)).comp
            (c⁻¹ • ContinuousLinearMap.id ℝ ℂ)) x :=
          ((((P.contDiff (e i)).differentiable (by simp)) _).hasFDerivAt.comp x
            ((hasFDerivAt_id x).const_smul c⁻¹)).const_smul c
        rw [hd.fderiv]
        simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp,
          ContinuousLinearMap.coe_id']
        exact ((MulAction.bijective₀ hc.ne').comp (P.bijective_fderiv (e i) _)).comp
          (MulAction.bijective₀ (inv_ne_zero hc.ne'))
      injective := fun i => ((smul_right_injective ℂ hc.ne').comp (P.injective (e i))).comp
        (smul_right_injective ℂ (inv_ne_zero hc.ne'))
      norm_lt := fun w hw σ hσ => by
        have h := P.norm_lt _ (hpairs w hw).1 (σ / c)
          ⟨div_nonneg hσ.1 hc.le, (div_le_iff₀ hc).2 (by linarith [hσ.2])⟩
        have h0 := hsh w (σ / c) 0
        rw [smul_zero, add_zero, add_zero, mul_div_cancel₀ _ hc.ne'] at h0
        show ‖c • P.move (e w.1.1) (c⁻¹ • (c • P.start (f w) + (σ : ℂ)))‖ < 1
        rw [h0, hcn]
        exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans_lt h
      move_fst := fun w hw z hz => by
        have h := P.move_fst _ (hpairs w hw).1 _ (hsmall z hz)
        show c • P.move (e w.1.1) (c⁻¹ • (c • P.start (f w) + z)) = w.1.2 + z
        rw [smul_add, inv_smul_smul₀ hc.ne', h, smul_add, smul_inv_smul₀ hc.ne',
          smul_inv_smul₀ hc.ne']
      move_snd := fun w hw z hz => by
        have h := P.move_snd _ (hpairs w hw).1 _ (hsmall z hz)
        have h0 := hsh w P.len (c⁻¹ • z)
        rw [smul_inv_smul₀ hc.ne'] at h0
        show c • P.move (e w.1.1) (c⁻¹ • (c • P.start (f w) + ((c * P.len : ℝ) : ℂ) + z)) =
          w.2.2 + z
        rw [h0, h, smul_add, smul_inv_smul₀ hc.ne', smul_inv_smul₀ hc.ne']
      real := fun w hw => by rw [Complex.smul_im, P.real _ (hpairs w hw).1, smul_zero]
      rows := fun w hw w' hw' hi hne => by
        have h := P.rows _ (hpairs w hw).1 _ (hpairs w' hw').1 (congrArg e hi) (hfinj.ne hne)
        rw [← smul_sub, Complex.smul_re, smul_eq_mul, abs_mul, abs_of_pos hc]
        nlinarith
      surjective := fun i => ((MulAction.bijective₀ hc.ne').surjective.comp
        (P.surjective (e i))).comp (MulAction.bijective₀ (inv_ne_zero hc.ne')).surjective
      fixed := fun i x hx => by
        show c • P.move (e i) (c⁻¹ • x) = x
        rw [P.fixed, smul_inv_smul₀ hc.ne']
        rw [hci]
        exact hx.trans (le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hc).2 hc1)) }
  refine ⟨Q, rfl, rfl, fun w hw => ⟨?_, fun η hη => funext fun p => ?_⟩⟩
  · -- the filled corner
    refine image_congr fun u _ => ?_
    show D.toFun w.1.1 ((w.1.2, 0) + u.1 • Q.cornerPlace u.2) =
      C.toFun (e w.1.1) ((c⁻¹ • w.1.2, 0) + u.1 • P.cornerPlace u.2)
    rw [hf]
    congr 1
    simp [CornerPlan.cornerPlace, Q, mul_assoc, mul_left_comm, hc.ne']
  -- the circle
  show Q.loop w ((p.1.re : ℂ) + OpenPartialHomeomorph.univBall (0 : ℝ) (c * η) p.1.im * I,
      OpenPartialHomeomorph.univBall (0 : ℂ) (c * η) p.2) =
    P.loop (f w) ((p.1.re : ℂ) + OpenPartialHomeomorph.univBall (0 : ℝ) η p.1.im * I,
      OpenPartialHomeomorph.univBall (0 : ℂ) η p.2)
  rw [univBall_smul hc hη, univBall_smul hc hη]
  set y : ℝ := OpenPartialHomeomorph.univBall (0 : ℝ) η p.1.im
  set v : ℂ := OpenPartialHomeomorph.univBall (0 : ℂ) η p.2
  have hre : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * I).re = a := fun a b => by simp
  have him : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * I).im = b := fun a b => by simp
  simp only [CornerPlan.loop, hre, him, smul_eq_mul]
  split_ifs with hs
  · have hst : stripPos (c * P.scale) (c * P.len) (Int.fract p.1.re) =
        c * stripPos P.scale P.len (Int.fract p.1.re) := by simp only [stripPos]; ring
    show D.toFun w.1.1 (c • P.move (e w.1.1) (c⁻¹ • (c • P.start (f w) +
        ((stripPos (c * P.scale) (c * P.len) (Int.fract p.1.re) : ℝ) +
          ((c * y : ℝ) : ℂ) * I))),
        (starRingEnd ℂ) ((starRingEnd ℂ) cornerPhase * (c • v))) = _
    rw [hf, hst, ← add_assoc,
      show ((c * y : ℝ) : ℂ) * I = c • ((y : ℂ) * I) by simp [mul_assoc], hsh, add_assoc,
      Prod.smul_mk]
    congr 1
    simp [f, mul_left_comm]
  · show D.toFun w.1.1 ((w.1.2, 0) + cornerModel (D.sign w) (c * P.scale)
        (((4 * Int.fract p.1.re - 2 : ℝ) : ℂ) + ((c * y : ℝ) : ℂ) * I,
          (starRingEnd ℂ) cornerPhase * (c • v))) = _
    rw [hf, (hpairs w hw).2, mul_smul_comm, cornerModel_smul]
    congr 1
    simp [f, hc.ne']

end PlumbedDiscs

end DiscEmbedding
