import Canon.HigherFusion.Ribbon.Proofs.BeadPictures

/-!
# Squeezing pictures into a standard cell

A picture with the rotation `1` into a standard cell is joined to the picture of its spread tube
with beads by squeezing the tube round the centres of its gaps to half its radius and by moving
its height straight to the height stepped in zones of width a sixteenth, the frames following
along stretched clocks.

## Main definitions

* `HigherFusion.IntoSimplex.squeezed`: a picture squeezed along a simplex of the interval.

## Main results

* `HigherFusion.fibreHomotopic_intoSpread_spreadInto`
-/

open CategoryTheory Simplicial Opposite HigherBord Set MonoidalCategory CartesianMonoidalCategory
open scoped ContDiff Matrix Topology

noncomputable section

namespace HigherFusion

/-- The factor of the third row on the way of squeezing and stepping, where the slope of the step
is `μ`. -/
def stepFactor (σ μ t : ℝ) : ℝ :=
  1 - σ + σ * (slideTime σ t * slideTime σ t + slideBack 1 t * μ)

/-- The matrix on the way of squeezing and stepping, at the share `σ`, from the matrix `A` of the
frame at the slid time. -/
def stepMatrix (σ μ t : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  frameMatrix (Real.exp (slideBack σ t * Real.log 2) • planeRows A)
    (stepFactor σ μ t • A 2 +
      (σ * (1 - slideTime σ t) * (slideTime σ t +
        t * (Real.exp (slideBack σ t * Real.log 2) * Real.exp (slideBack σ t * Real.log 2)))) •
          rowCross (planeRows A))

/-- Without squeezing the matrix is kept. -/
theorem stepMatrix_zero (μ : ℝ) {t : ℝ} (ht : 0 ≤ t) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    stepMatrix 0 μ t A = A := by
  simp [stepMatrix, stepFactor, slideBack_zero ht, frameMatrix_planeRows]

/-- At the end of the time the matrix is kept. -/
theorem stepMatrix_end (σ μ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : stepMatrix σ μ 1 A = A := by
  simp [stepMatrix, stepFactor, slideBack_end, slideTime_end, frameMatrix_planeRows]

/-- The matrices on the way depend continuously on the share, the slope, the time and the
matrix. -/
theorem continuous_stepMatrix : Continuous fun z : ℝ × ℝ × ℝ × Matrix (Fin 3) (Fin 3) ℝ =>
    stepMatrix z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have hrows : Continuous fun z : ℝ × ℝ × ℝ × Matrix (Fin 3) (Fin 3) ℝ => planeRows z.2.2.2 :=
    continuous_clm_apply.2 fun v => continuous_pi fun i => by
      simp only [planeRows_apply, Matrix.mulVec, dotProduct]
      fun_prop
  have hback : Continuous fun z : ℝ × ℝ × ℝ × Matrix (Fin 3) (Fin 3) ℝ =>
      Real.exp (slideBack z.1 z.2.2.1 * Real.log 2) := by
    unfold slideBack
    fun_prop
  have hthird : Continuous fun z : ℝ × ℝ × ℝ × Matrix (Fin 3) (Fin 3) ℝ => z.2.2.2 2 := by
    fun_prop
  have hA : Continuous fun z : ℝ × ℝ × ℝ × Matrix (Fin 3) (Fin 3) ℝ =>
      stepFactor z.1 z.2.1 z.2.2.1 := by
    unfold stepFactor slideTime slideBack
    fun_prop
  have hk : Continuous fun z : ℝ × ℝ × ℝ × Matrix (Fin 3) (Fin 3) ℝ =>
      z.1 * (1 - slideTime z.1 z.2.2.1) * (slideTime z.1 z.2.2.1 +
        z.2.2.1 * (Real.exp (slideBack z.1 z.2.2.1 * Real.log 2) *
          Real.exp (slideBack z.1 z.2.2.1 * Real.log 2))) := by
    unfold slideTime slideBack
    fun_prop
  exact continuous_frameMatrix.comp' ((hback.smul hrows).prodMk
    ((hA.smul hthird).add (hk.smul (continuous_rowCross.comp' hrows))))

/-- After the start the matrix has positive determinant. -/
theorem det_stepMatrix_pos {σ μ t : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hμ : 0 ≤ μ) (ht : 0 < t)
    (ht1 : t ≤ 1) {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : 0 ≤ A.det)
    (hA' : 0 < slideTime σ t → 0 < A.det) (hsur : Function.Surjective (planeRows A)) :
    0 < (stepMatrix σ μ t A).det := by
  have ha := slideTime_nonneg σ t
  have ha1 := sub_nonneg.2 (slideTime_le_one hσ.1 ht1)
  have he := Real.exp_pos (slideBack σ t * Real.log 2)
  have hc := rowCross_dotProduct_self_pos hsur
  have hd : A 2 ⬝ᵥ rowCross (planeRows A) = A.det := by
    rw [← det_frameMatrix, frameMatrix_planeRows]
  have hb : 0 ≤ slideBack 1 t * μ := mul_nonneg (slideBack_nonneg 1 t) hμ
  rw [stepMatrix, det_frameMatrix, rowCross_smul, dotProduct_smul, smul_eq_mul, add_dotProduct,
    smul_dotProduct, smul_dotProduct, hd, smul_eq_mul, smul_eq_mul]
  refine mul_pos (mul_pos he he) ?_
  have hk : 0 ≤ σ * (1 - slideTime σ t) * (slideTime σ t +
      t * (Real.exp (slideBack σ t * Real.log 2) * Real.exp (slideBack σ t * Real.log 2))) :=
    mul_nonneg (mul_nonneg hσ.1 ha1) (add_nonneg ha (mul_nonneg ht.le (mul_pos he he).le))
  have hf : 0 ≤ stepFactor σ μ t :=
    add_nonneg (sub_nonneg.2 hσ.2) (mul_nonneg hσ.1 (add_nonneg (mul_self_nonneg _) hb))
  rcases eq_or_lt_of_le ha with h0 | h0
  · have hσ0 : 0 < σ := lt_of_le_of_ne hσ.1 fun h => by
      rw [← h, slideTime_zero ht.le] at h0
      exact ht.ne' h0.symm
    refine add_pos_of_nonneg_of_pos (mul_nonneg hf hA) (mul_pos ?_ hc)
    rw [← h0, sub_zero, mul_one, zero_add]
    exact mul_pos hσ0 (mul_pos ht (mul_pos he he))
  · refine add_pos_of_pos_of_nonneg (mul_pos ?_ (hA' h0)) (mul_nonneg hk hc.le)
    rcases eq_or_lt_of_le hσ.2 with rfl | h1
    · simpa [stepFactor] using add_pos_of_pos_of_nonneg (mul_pos h0 h0) hb
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h1)
        (mul_nonneg hσ.1 (add_nonneg (mul_self_nonneg _) hb))

variable {J : Cell} {len : Fin 3 → ℕ} {p q : ℕ}

namespace IntoSimplex

variable (a : IntoSimplex len J p) (β : (Δ[1] : SSet.{0}) _⦋p⦌)

/-- The slope of the step at a point. -/
def stepSlope (x : SpacePoint p) : ℝ :=
  deriv (zoneStep (len 2) (1 / 16)) (a.picture.tube.ψ x 2 / 4 + 1 / 2)

/-- The height on the way to its step. -/
def squeezeHeight (x : SpacePoint p) : ℝ :=
  (1 - clock β x.2) * a.picture.tube.ψ x 2 + clock β x.2 *
    (4 * zoneStep (len 2) (1 / 16) (a.picture.tube.ψ x 2 / 4 + 1 / 2) - 2)

/-- The folded picture, squeezed. -/
def squeezeTube : TubeMap (J.restrictParam a.param) pointCell :=
  TubeMap.squeeze (J := J.restrictParam a.param) a.fold.picture.tube
    (fun s => ⟨clock_nonneg β s, clock_le_one β s⟩) (contDiff_clock β)

variable {a β}

/-- Points of the squeezed tube lie in the picture. -/
theorem mem_of_squeezeTube {x : SpacePoint p} (hx : x ∈ (a.squeezeTube β).U) :
    x ∈ a.picture.tube.U :=
  (Set.ext_iff.1 a.fold_U x).1 hx.1

/-- The derivative of the height on the way. -/
theorem sliceDeriv_squeezeHeight {x : SpacePoint p} (hx : x ∈ a.picture.tube.U) (v : Fin 3 → ℝ) :
    sliceDeriv (a.squeezeHeight β) x v = (1 - clock β x.2 + clock β x.2 * a.stepSlope x) *
      (spaceJacobian a.picture.tube.ψ x *ᵥ v) 2 := by
  have hg := hasFDerivAt_pi'.1 (a.picture.tube.differentiableAt_slice hx).hasFDerivAt (2 : Fin 3)
  have hy : HasDerivAt (fun z : ℝ => z / 4 + 1 / 2) (1 / 4) (a.picture.tube.ψ x 2) :=
    ((hasDerivAt_id _).div_const 4).add_const _
  have hs : HasDerivAt (fun z : ℝ => (1 - clock β x.2) * z + clock β x.2 *
      (4 * zoneStep (len 2) (1 / 16) (z / 4 + 1 / 2) - 2))
      (1 - clock β x.2 + clock β x.2 * a.stepSlope x) (a.picture.tube.ψ x 2) := by
    have hstep := (((hasDerivAt_zoneStep (len 2) (1 / 16)
      (a.picture.tube.ψ x 2 / 4 + 1 / 2)).differentiableAt.hasDerivAt.comp
        (a.picture.tube.ψ x 2) hy).const_mul 4).sub_const 2
    convert ((hasDerivAt_id _).const_mul (1 - clock β x.2)).fun_add
      (hstep.const_mul (clock β x.2)) using 1
    all_goals first | rfl | (unfold stepSlope; ring)
  refine (DFunLike.congr_fun ((hs.comp_hasFDerivAt (f := fun y => a.picture.tube.ψ (y, x.2) 2)
    x.1 hg).fderiv :) v).trans ?_
  simp [spaceJacobian, LinearMap.toMatrix'_mulVec]

/-- The plane rows of the squeezed tube are those of the picture, scaled. -/
theorem planeRows_squeezeTube {x : SpacePoint p} (hx : x ∈ (a.squeezeTube β).U) :
    planeRows (spaceJacobian (a.squeezeTube β).ψ x) =
      Real.exp (clock β x.2 * Real.log 2) • planeRows (spaceJacobian a.picture.tube.ψ x) := by
  rw [← a.planeRows_fold (mem_of_squeezeTube hx)]
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  rw [planeRows_apply, smul_apply, Pi.smul_apply, planeRows_apply,
    show spaceJacobian (a.squeezeTube β).ψ x = _ from
      TubeMap.spaceJacobian_squeezeMap (J := J.restrictParam a.param) a.fold.picture.tube
        (continuous_clock β) hx,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  fin_cases i <;> simp <;> rfl

variable (a β)

/-- The gaps and the height on the way on the squeezed tube. -/
theorem isGapHeight_squeeze :
    IsGapHeight len (a.squeezeTube β) a.colour (a.squeezeHeight β) := by
  let f := a.picture.tube
  have hw : (0 : ℝ) < 1 / 16 := by norm_num
  have hu : ∀ s, clock β s ∈ Icc (0 : ℝ) 1 := fun s => ⟨clock_nonneg β s, clock_le_one β s⟩
  have hμ : ∀ x, 0 ≤ a.stepSlope x := fun x => deriv_zoneStep_nonneg hw _
  have hdot : ∀ x ∈ (a.squeezeTube β).U,
      sliceDeriv (a.squeezeHeight β) x
        (rowCross (planeRows (spaceJacobian (a.squeezeTube β).ψ x))) =
      (1 - clock β x.2 + clock β x.2 * a.stepSlope x) *
        (Real.exp (clock β x.2 * Real.log 2) * Real.exp (clock β x.2 * Real.log 2) *
          (spaceJacobian f.ψ x).det) := fun (x : SpacePoint p) hx => by
    rw [sliceDeriv_squeezeHeight (mem_of_squeezeTube hx), planeRows_squeezeTube hx, rowCross_smul,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      show (spaceJacobian f.ψ x).det =
        (spaceJacobian f.ψ x *ᵥ rowCross (planeRows (spaceJacobian f.ψ x))) 2 by
          conv_lhs => rw [← frameMatrix_planeRows (spaceJacobian f.ψ x), det_frameMatrix]
          rfl]
  -- over the intervals the height stays there
  have hrest : ∀ x : SpacePoint p, x ∈ f.U →
      (Cell.standard len).InSlab 2 (f.ψ x, ExtSimplex.map f.param x.2) →
      RestsAt len (a.squeezeHeight β x) := fun x _ hs => by
    obtain ⟨j, hj, h⟩ := inSlab_two_standard.1 hs
    have h' : abs (f.ψ x 2 - (4 * (j : ℝ) - 2)) ≤ 1 := h
    obtain ⟨h₁, h₂⟩ := abs_le.1 h'
    refine ⟨j, hj, ?_⟩
    have hstep : zoneStep (len 2) (1 / 16) (f.ψ x 2 / 4 + 1 / 2) = j := by
      refine zoneStep_eq_natCast hw hj (fun i hi => ?_) fun i hi _ => ?_
      · have := Nat.cast_le (α := ℝ).2 (Nat.succ_le_of_lt hi)
        push_cast at this
        linarith
      · have := Nat.cast_le (α := ℝ).2 hi
        linarith
    rw [show a.squeezeHeight β x - (4 * (j : ℝ) - 2) =
      (1 - clock β x.2) * (f.ψ x 2 - (4 * (j : ℝ) - 2)) by
        rw [squeezeHeight, hstep]; ring, abs_mul, abs_of_nonneg (sub_nonneg.2 (hu _).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hu x.2).1])).trans h'
  refine ⟨fun x hx => (a.toBeadSpread.isBeadTube.isSome_iff x).2 hx.1,
    fun x hx => a.toBeadSpread.isBeadTube.colour_eventually x hx.1, ?_, fun L hL hLc => ?_,
    fun (x : SpacePoint p) hx => ?_, fun (x : SpacePoint p) hx h0 => ?_,
    fun (x : SpacePoint p) hx hs => ?_⟩
  · have hU := (a.squeezeTube β).isOpen.preimage (continuous_spaceRetract _)
    intro v hv
    have hψ : ContDiffWithinAt ℝ ∞ (fun u => f.ψ (spaceRetract u) 2)
        (spaceRetract ⁻¹' (a.squeezeTube β).U) v :=
      (contDiffOn_pi.1 f.smooth (2 : Fin 3) v (mem_of_squeezeTube hv)).mono
        fun u hu => mem_of_squeezeTube hu
    have hcv : ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (p + 1) → ℝ) =>
        clock β (spaceRetract v).2 := (contDiff_clock β).comp contDiff_snd
    have hy := (hψ.div_const 4).add (contDiffWithinAt_const (c := (1 / 2 : ℝ)))
    exact ((contDiffWithinAt_const.sub hcv.contDiffWithinAt).mul hψ).add
      (hcv.contDiffWithinAt.mul ((contDiffWithinAt_const.mul
        ((contDiffAt_zoneStep (n := (⊤ : ℕ∞)) (f := Prod.fst) (g := Prod.snd) contDiffAt_fst
          contDiffAt_snd hw.ne').comp_contDiffWithinAt v
            (f := fun u => ((1 / 16 : ℝ), f.ψ (spaceRetract u) 2 / 4 + 1 / 2))
              ((contDiffWithinAt_const (c := (1 / 16 : ℝ))).prodMk hy))).sub
                contDiffWithinAt_const))
  · obtain ⟨L', hL', hLc', h'⟩ := f.bounded L hL hLc
    let Z : Set ℝ := (fun y : SpacePoint (Cell.standard len).dim => y.1 2) '' L' ∪
      {-2, 4 * (len 2 : ℝ) - 2}
    have hZc : IsCompact Z :=
      (hLc'.image ((continuous_apply (2 : Fin 3)).comp' continuous_fst)).union
        (Set.toFinite _).isCompact
    have hZne : Z.Nonempty := ⟨-2, Or.inr (Or.inl rfl)⟩
    have hZ : Z ⊆ Ioo (-3) (4 * (len 2 : ℝ) - 1) := by
      rintro _ (⟨y, hy, rfl⟩ | rfl | rfl)
      · have h : 4 * (((0 : Fin (len 2 + 1)) : ℕ) : ℝ) - 3 < y.1 2 ∧
            y.1 2 < 4 * (len 2 : ℝ) - 1 := hL' hy 2
        simpa using h
      · constructor <;> linarith [((len 2).cast_nonneg : (0 : ℝ) ≤ len 2)]
      · constructor <;> linarith [((len 2).cast_nonneg : (0 : ℝ) ≤ len 2)]
    refine ⟨sInf Z, sSup Z, (hZ (hZc.sInf_mem hZne)).1, (hZ (hZc.sSup_mem hZne)).2,
      fun x hx hxL => ?_⟩
    have hm : ∀ z ∈ Z, z ∈ Icc (sInf Z) (sSup Z) := fun z hz =>
      ⟨csInf_le hZc.bddBelow hz, le_csSup hZc.bddAbove hz⟩
    have hψ := hm _ (Or.inl ⟨_, h' x (mem_of_squeezeTube hx) hxL, rfl⟩)
    obtain ⟨s₀, s₁⟩ := zoneStep_mem_Icc (len 2) (1 / 16) (f.ψ x 2 / 4 + 1 / 2)
    have hS : 4 * zoneStep (len 2) (1 / 16) (f.ψ x 2 / 4 + 1 / 2) - 2 ∈
        Icc (sInf Z) (sSup Z) := by
      have h₁ := (hm _ (Or.inr (Or.inl rfl))).1
      have h₂ := (hm _ (Or.inr (Or.inr rfl))).2
      exact ⟨by linarith, by linarith⟩
    exact convex_Icc (sInf Z) (sSup Z) hψ hS (sub_nonneg.2 (hu x.2).2) (hu x.2).1
      (sub_add_cancel _ _)
  · exact (mul_nonneg (add_nonneg (sub_nonneg.2 (hu _).2) (mul_nonneg (hu _).1 (hμ x)))
      (mul_nonneg (mul_self_nonneg _) (f.det_nonneg x (mem_of_squeezeTube hx)))).trans_eq
        (hdot x hx).symm
  · have hxU := mem_of_squeezeTube hx
    rcases mul_eq_zero.1 ((hdot x hx).symm.trans h0) with h0 | h0
    · have hu1 : clock β x.2 = 1 :=
        le_antisymm (hu _).2 (by linarith [mul_nonneg (hu x.2).1 (hμ x)])
      have hμ0 : a.stepSlope x = 0 := by simpa [hu1] using h0
      have hout : ∀ j < len 2, 1 / 16 ≤ abs (f.ψ x 2 / 4 + 1 / 2 - ((j : ℝ) + 1 / 2)) :=
        fun j hj => le_of_not_gt fun h => (deriv_zoneStep_pos hw hj h).ne' hμ0
      obtain ⟨n, hn, hval⟩ := exists_zoneStep_eq_natCast hw hout
      refine ⟨⟨n, hn, ?_⟩, ContinuousLinearMap.ext fun v => ?_⟩
      · rw [squeezeHeight, hu1, hval]
        simp
      · exact (sliceDeriv_squeezeHeight hxU v).trans (by rw [hu1, hμ0]; simp)
    · have hd : (spaceJacobian f.ψ x).det = 0 :=
        (mul_eq_zero.1 h0).resolve_left (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
      obtain ⟨hs, hz⟩ := f.singular x hxU hd
      exact ⟨hrest x hxU hs, ContinuousLinearMap.ext fun v =>
        (sliceDeriv_squeezeHeight hxU v).trans (mul_eq_zero_of_right _ (hz v))⟩
  · have hxU := mem_of_squeezeTube hx
    obtain ⟨hK, hz, -⟩ := f.cut x hxU hs
    exact ⟨hrest x hxU hK, fun v hv =>
      (sliceDeriv_squeezeHeight hxU v).trans (mul_eq_zero_of_right _ (hz v hv))⟩

/-- The frames on the way of squeezing. -/
def squeezeFrame : SpacePoint p → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  (a.squeezeTube β).U.indicator fun x t => stepMatrix (clock β x.2) (a.stepSlope x) t
    (a.picture.frame x (Set.projIcc 0 1 zero_le_one (slideTime (clock β x.2) t)))

/-- The frames on the way frame the squeezed picture. -/
theorem isFraming_squeezeFrame :
    IsFraming ((a.isGapHeight_squeeze β).tube : J.restrictParam a.param ⟶ Cell.standard len)
      a.picture.rot (a.squeezeFrame β) := by
  have hu : ∀ s, clock β s ∈ Icc (0 : ℝ) 1 := fun s => ⟨clock_nonneg β s, clock_le_one β s⟩
  have hw : (0 : ℝ) < 1 / 16 := by norm_num
  have hμ : ∀ x, 0 ≤ a.stepSlope x := fun x => deriv_zoneStep_nonneg hw _
  have he : ∀ x ∈ (a.squeezeTube β).U, ∀ t : unitInterval, a.squeezeFrame β x t =
      stepMatrix (clock β x.2) (a.stepSlope x) t
        (a.picture.frame x (Set.projIcc 0 1 zero_le_one (slideTime (clock β x.2) t))) :=
    fun x hx t => congrFun (indicator_of_mem hx _) t
  dsimp only [IsFraming]
  rw [(a.isGapHeight_squeeze β).tube_U]
  refine ⟨fun x hx t => congrFun (indicator_of_notMem hx _) t, ?_, fun x hx => ?_,
    fun x hx t ht => ?_, fun x hx => ?_⟩
  · refine ContinuousOn.congr ?_ fun z hz => he _ hz.1 _
    have hc : Continuous fun z : SpacePoint p × unitInterval => clock β z.1.2 :=
      (continuous_clock β).comp' (continuous_snd.comp' continuous_fst)
    have htime : Continuous fun z : SpacePoint p × unitInterval =>
        slideTime (clock β z.1.2) (z.2 : ℝ) := by
      unfold slideTime
      fun_prop
    have hF : ContinuousOn (fun z : SpacePoint p × unitInterval =>
        a.picture.frame z.1 (Set.projIcc 0 1 zero_le_one (slideTime (clock β z.1.2) (z.2 : ℝ))))
        ((a.squeezeTube β).U ×ˢ univ) :=
      ContinuousOn.comp (g := fun w : SpacePoint p × unitInterval => a.picture.frame w.1 w.2)
        (t := a.picture.tube.U ×ˢ univ) a.picture.continuousOn_frame
        (continuousOn_fst.prodMk ((continuous_projIcc (h := zero_le_one' ℝ)).comp
          htime).continuousOn) fun z hz => ⟨mem_of_squeezeTube hz.1, trivial⟩
    have hd : Continuous (deriv (zoneStep (len 2) (1 / 16))) :=
      (contDiff_iff_contDiffAt.2 fun y => contDiffAt_zoneStep (n := (1 : ℕ∞))
        (f := fun _ : ℝ => (1 / 16 : ℝ)) (g := fun y : ℝ => y) contDiffAt_const contDiffAt_id
          hw.ne').continuous_deriv le_rfl
    have hs : ContinuousOn (fun z : SpacePoint p × unitInterval => a.stepSlope z.1)
        ((a.squeezeTube β).U ×ˢ univ) :=
      hd.comp_continuousOn ((((continuous_apply (2 : Fin 3)).comp_continuousOn
        (continuousOn_of_contDiffOn a.picture.tube.smooth)).comp continuousOn_fst
          fun z hz => mem_of_squeezeTube hz.1).div_const 4 |>.add continuousOn_const)
    exact continuous_stepMatrix.comp_continuousOn
      (f := fun z : SpacePoint p × unitInterval => (clock β z.1.2, a.stepSlope z.1, (z.2 : ℝ),
        a.picture.frame z.1 (Set.projIcc 0 1 zero_le_one (slideTime (clock β z.1.2) (z.2 : ℝ)))))
      (hc.continuousOn.prodMk (hs.prodMk
        ((continuous_subtype_val.comp' continuous_snd).continuousOn.prodMk hF)))
  · have hb : slideBack (clock β x.2) ((0 : unitInterval) : ℝ) = clock β x.2 :=
      slideBack_start (hu x.2).1
    have hz : slideTime (clock β x.2) ((0 : unitInterval) : ℝ) = 0 := slideTime_start (hu x.2).1
    have hone : slideBack 1 ((0 : unitInterval) : ℝ) = 1 := slideBack_start zero_le_one
    refine (he x hx 0).trans (Eq.trans ?_ ((a.isGapHeight_squeeze β).spaceJacobian_map hx).symm)
    rw [planeRows_squeezeTube hx, stepMatrix, stepFactor, hb, hz, hone, Set.projIcc_left,
      show a.picture.frame x ⟨0, left_mem_Icc.2 zero_le_one⟩ = spaceJacobian a.picture.tube.ψ x
        from a.picture.frame_zero x (mem_of_squeezeTube hx)]
    refine congrArg _ (funext fun j => ?_)
    refine Eq.trans ?_ (sliceDeriv_squeezeHeight (mem_of_squeezeTube hx) _).symm
    simp
  · rw [he x hx]
    have hxU := mem_of_squeezeTube hx
    rcases eq_or_lt_of_le (slideTime_nonneg (clock β x.2) (t : ℝ)) with h | h
    · rw [← h, Set.projIcc_left, show a.picture.frame x ⟨0, left_mem_Icc.2 zero_le_one⟩ =
        spaceJacobian a.picture.tube.ψ x from a.picture.frame_zero x hxU]
      exact det_stepMatrix_pos (hu x.2) (hμ x) ht t.2.2 (a.picture.tube.det_nonneg x hxU)
        (fun h' => absurd (lt_of_lt_of_eq h' h.symm) (lt_irrefl _))
        (surjective_planeRows_tube _ hxU)
    · have h' : (0 : unitInterval) <
          Set.projIcc (0 : ℝ) 1 zero_le_one (slideTime (clock β x.2) t) := by
        rw [← Subtype.coe_lt_coe, Set.coe_projIcc]
        exact lt_max_of_lt_right (lt_min one_pos h)
      have hpos := a.picture.det_frame_pos x hxU _ h'
      exact det_stepMatrix_pos (hu x.2) (hμ x) ht t.2.2 hpos.le (fun _ => hpos)
        (surjective_planeRows hpos.ne')
  · refine (he x hx 1).trans ((stepMatrix_end _ _ _).trans ?_)
    rw [show slideTime (clock β x.2) ((1 : unitInterval) : ℝ) = 1 from slideTime_end _,
      Set.projIcc_right]
    exact a.picture.frame_one x (mem_of_squeezeTube hx)

/-- A picture squeezed along a simplex of the interval. -/
def squeezed : IntoSimplex len J p where
  param := a.param
  picture := ⟨((a.isGapHeight_squeeze β).tube, a.picture.rot, a.squeezeFrame β),
    a.isFraming_squeezeFrame β⟩
  rot_eq := a.rot_eq

variable {β}

/-- A squeezed picture has the domain of the squeezed tube. -/
theorem squeezed_U : (a.squeezed β).picture.tube.U = (a.squeezeTube β).U :=
  (a.isGapHeight_squeeze β).tube_U

/-- The squeezed tube is that of any picture equal to the squeezed folded one. -/
theorem squeezeTube_eq {b : PictureSimplex J p} (h : a.fold.squeezed β = b) :
    (a.squeezeTube β).U = b.picture.tube.U ∧ (a.squeezeTube β).ψ = b.picture.tube.ψ := by
  subst h
  exact ⟨rfl, rfl⟩

/-- Squeezed pictures restrict. -/
theorem squeezed_restrict (α : Fin (q + 1) →o Fin (p + 1)) :
    (a.restrict α).squeezed ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) =
      (a.squeezed β).restrict α := by
  let β' := (Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β
  have hc : ∀ y : SpacePoint q, clock β' y.2 = clock β (overParam α y).2 := fun y =>
    clock_map α β y.2
  have hsq : (a.restrict α).fold.squeezed β' = (a.fold.squeezed β).restrict α :=
    (congrArg (fun b : PictureSimplex J q => b.squeezed β') (a.fold_restrict α)).trans
      (a.fold.squeezed_restrict α β)
  obtain ⟨hU, hΨ⟩ := (a.restrict α).squeezeTube_eq hsq
  have hset : ((a.restrict α).squeezeTube β').U = overParam α ⁻¹' (a.squeezeTube β).U :=
    hU.trans
      ((a.fold.squeezed β).restrict_U α)
  have hψ : ∀ y : SpacePoint q, ((a.restrict α).squeezeTube β').ψ y =
      (a.squeezeTube β).ψ (overParam α y) :=
    fun y => (congrFun hΨ y).trans
      ((a.fold.squeezed β).restrict_ψ α y)
  have hcol : ∀ y, (a.restrict α).colour y = a.colour (overParam α y) :=
    congrFun (congrArg BeadSpreadSimplex.colour (a.toBeadSpread_restrict α))
  have hH : ∀ y, (a.restrict α).squeezeHeight β' y = a.squeezeHeight β (overParam α y) :=
    fun y => by
      rw [squeezeHeight, squeezeHeight, hc, a.restrict_ψ α y]
      rfl
  refine IntoSimplex.ext' rfl ((a.restrict α).squeezed_U.trans (hset.trans
      ((congrArg (overParam α ⁻¹' ·) a.squeezed_U).symm.trans
        ((a.squeezed β).restrict_U α).symm)))
    (funext fun x => Eq.trans ?_ ((a.squeezed β).restrict_ψ α x).symm)
    (funext fun x => Eq.trans ?_ ((a.squeezed β).restrict_frame α x).symm)
  · change ((a.restrict α).squeezeTube β').U.indicator (fun y =>
      ![centreOf ((a.restrict α).colour y) 0 + ((a.restrict α).squeezeTube β').ψ y 0,
        centreOf ((a.restrict α).colour y) 1 + ((a.restrict α).squeezeTube β').ψ y 1,
        (a.restrict α).squeezeHeight β' y]) x =
          gapMap (a.squeezeTube β) a.colour (a.squeezeHeight β) _
    rw [hset]
    refine Eq.trans (congrFun (congrArg (Set.indicator (overParam α ⁻¹' _)) (funext fun y => ?_))
      x) (indicator_comp_right (s := (a.squeezeTube β).U) (overParam α) (g := fun y =>
        (![centreOf (a.colour y) 0 + (a.squeezeTube β).ψ y 0,
          centreOf (a.colour y) 1 + (a.squeezeTube β).ψ y 1, a.squeezeHeight β y] :
            Fin 3 → ℝ)))
    simp only [Function.comp_apply]
    rw [hcol, hψ, hH]
    rfl
  · change ((a.restrict α).squeezeTube β').U.indicator (fun y (t : unitInterval) =>
      stepMatrix (clock β' y.2) ((a.restrict α).stepSlope y) t ((a.restrict α).picture.frame y
        (Set.projIcc 0 1 zero_le_one (slideTime (clock β' y.2) t)))) x = a.squeezeFrame β _
    rw [hset]
    refine Eq.trans (congrFun (congrArg (Set.indicator (overParam α ⁻¹' _)) (funext fun y => ?_))
      x) (indicator_comp_right (s := (a.squeezeTube β).U) (overParam α) (g := fun y
        (t : unitInterval) => stepMatrix (clock β y.2) (a.stepSlope y) t (a.picture.frame y
          (Set.projIcc 0 1 zero_le_one (slideTime (clock β y.2) t)))))
    funext t
    simp only [Function.comp_apply, stepSlope]
    rw [hc, a.restrict_ψ α y, a.restrict_frame α y]
    rfl

/-- Without squeezing a picture is kept. -/
theorem squeezed_start : a.squeezed (SSet.stdSimplex.const 1 0 (op ⦋p⦌)) = a := by
  let β₀ : (Δ[1] : SSet.{0}) _⦋p⦌ := SSet.stdSimplex.const 1 0 (op ⦋p⦌)
  have h0 : a.fold.squeezed β₀ = a.fold := a.fold.squeezed_start
  obtain ⟨hU', hψ⟩ := a.squeezeTube_eq h0
  have hU : (a.squeezeTube β₀).U = a.picture.tube.U :=
    hU'.trans a.fold_U
  refine IntoSimplex.ext' rfl (a.squeezed_U.trans hU) (funext fun (x : SpacePoint p) => ?_)
    (funext fun (x : SpacePoint p) => ?_)
  · change (a.squeezeTube β₀).U.indicator (fun y => (![centreOf (a.colour y) 0 +
        (a.squeezeTube β₀).ψ y 0, centreOf (a.colour y) 1 + (a.squeezeTube β₀).ψ y 1,
        a.squeezeHeight β₀ y] : Fin 3 → ℝ)) x = _
    by_cases hx : x ∈ a.picture.tube.U
    · obtain ⟨σ, hσ⟩ := a.exists_inGap hx
      refine (indicator_of_mem ((Set.ext_iff.1 hU x).2 hx) _).trans (funext fun i => ?_)
      rw [congrFun hψ x, a.fold_ψ hx hσ, a.colour_of_inGap hx hσ, squeezeHeight, clock_const_zero]
      fin_cases i <;> simp [centreOf]
    · exact (indicator_of_notMem (fun h => hx ((Set.ext_iff.1 hU x).1 h)) _).trans
        (a.picture.tube.eq_zero x hx).symm
  · funext t
    change a.squeezeFrame β₀ x t = _
    rw [squeezeFrame]
    by_cases hx : x ∈ a.picture.tube.U
    · refine (congrFun (indicator_of_mem ((Set.ext_iff.1 hU x).2 hx) _) t).trans ?_
      rw [clock_const_zero, stepMatrix_zero _ t.2.1, slideTime_zero t.2.1, Set.projIcc_val]
    · exact (congrFun (indicator_of_notMem (fun h => hx ((Set.ext_iff.1 hU x).1 h)) _) t).trans
        (a.picture.frame_eq_zero x hx t).symm

/-- Squeezed fully, a picture is that of its spread tube with beads. -/
theorem squeezed_end :
    a.squeezed (SSet.stdSimplex.const 1 1 (op ⦋p⦌)) = a.toBeadSpread.toInto := by
  let β₁ : (Δ[1] : SSet.{0}) _⦋p⦌ := SSet.stdSimplex.const 1 1 (op ⦋p⦌)
  have h1 : a.fold.squeezed β₁ = a.fold.toFramedSpread.toPicture := a.fold.squeezed_end
  obtain ⟨hU, hψ⟩ := a.squeezeTube_eq h1
  refine IntoSimplex.ext' rfl (a.squeezed_U.trans hU) (funext fun (x : SpacePoint p) => ?_)
    (funext fun (x : SpacePoint p) => ?_)
  · change (a.squeezeTube β₁).U.indicator (fun y => (![centreOf (a.colour y) 0 +
        (a.squeezeTube β₁).ψ y 0, centreOf (a.colour y) 1 + (a.squeezeTube β₁).ψ y 1,
        a.squeezeHeight β₁ y] : Fin 3 → ℝ)) x = a.toBeadSpread.inside.indicator (fun y =>
      (![centreOf (a.colour y) 0 + a.toBeadSpread.isSpreadTube.toTubeMap.ψ y 0,
        centreOf (a.colour y) 1 + a.toBeadSpread.isSpreadTube.toTubeMap.ψ y 1,
        a.toBeadSpread.pictureHeight y] : Fin 3 → ℝ)) x
    by_cases hx : x ∈ a.toBeadSpread.inside
    · have hxU : x ∈ a.picture.tube.U := (Set.ext_iff.1 a.fold_U x).1 hx.1
      refine (indicator_of_mem ((Set.ext_iff.1 hU x).2 hx) _).trans
        (Eq.trans ?_ (indicator_of_mem hx _).symm)
      refine congrArg₂ (fun u : Fin 3 → ℝ => fun h : ℝ =>
        (![centreOf (a.colour x) 0 + u 0, centreOf (a.colour x) 1 + u 1, h] : Fin 3 → ℝ))
          (congrFun hψ x) ?_
      change a.squeezeHeight β₁ x = 4 * zoneStep (len 2) (zoneWidth (Real.log 8)) (a.height x) - 2
      rw [squeezeHeight, clock_const_one, zoneWidth_log_eight,
        show a.height x = _ from indicator_of_mem hxU _]
      ring
    · exact (indicator_of_notMem (fun h => hx ((Set.ext_iff.1 hU x).1 h)) _).trans
        (indicator_of_notMem hx _).symm
  · funext t
    change a.squeezeFrame β₁ x t = a.toBeadSpread.intoFrame x t
    simp only [squeezeFrame, BeadSpreadSimplex.intoFrame]
    by_cases hx : x ∈ a.toBeadSpread.inside
    · have hxU : x ∈ a.picture.tube.U := (Set.ext_iff.1 a.fold_U x).1 hx.1
      refine (congrFun (indicator_of_mem ((Set.ext_iff.1 hU x).2 hx) _) t).trans
        (Eq.trans ?_ (congrFun (indicator_of_mem (s := a.toBeadSpread.inside) hx fun y
          (t : unitInterval) => addThird (a.toBeadSpread.pictureFrame y t)
            (slideBack 1 (t : ℝ) • rowOf (sliceDeriv a.toBeadSpread.pictureHeight y))) t).symm)
      have hp : a.toBeadSpread.pictureFrame x t = squeezeMatrix 1 t
          (a.fold.picture.frame x (Set.projIcc 0 1 zero_le_one (slideTime 1 t))) :=
        (congrFun (indicator_of_mem hx _) t).trans (a.fold.slideFrame_toFramedSpread hx.1 t)
      have hτ : ((Set.projIcc 0 1 zero_le_one (slideTime 1 (t : ℝ)) : unitInterval) : ℝ) =
          slideTime 1 t :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
          ⟨slideTime_nonneg 1 (t : ℝ), slideTime_le_one zero_le_one t.2.2⟩)
      have hr : slideBack 1 (t : ℝ) • rowOf (sliceDeriv a.toBeadSpread.pictureHeight x) =
          (slideBack 1 (t : ℝ) * a.stepSlope x) •
            a.picture.frame x (Set.projIcc 0 1 zero_le_one (slideTime 1 t)) 2 := by
        rcases (slideBack_nonneg 1 (t : ℝ)).eq_or_lt with h | h
        · rw [← h, zero_smul, zero_mul, zero_smul]
        · rw [slideTime_eq_zero h, Set.projIcc_left, show a.picture.frame x
            ⟨0, left_mem_Icc.2 zero_le_one⟩ = spaceJacobian a.picture.tube.ψ x from
              a.picture.frame_zero x hxU, mul_smul,
            a.toBeadSpread.sliceDeriv_pictureHeight hx]
          refine congrArg _ (funext fun j => ?_)
          change 4 * deriv (zoneStep (len 2) (zoneWidth (Real.log 8))) (a.height x) *
            sliceDeriv a.height x (Pi.single j 1) = _
          rw [zoneWidth_log_eight, a.sliceDeriv_height hxU,
            show a.height x = _ from indicator_of_mem hxU _]
          simp [stepSlope]
          ring
      rw [hp, hr, clock_const_one, a.fold_frame hxU]
      simp only [hτ]
      rw [squeezeMatrix, stepMatrix, addThird, planeRows_frameMatrix, frameMatrix_two]
      have hrows : planeRows (Matrix.diagonal ![1, 1, slideTime 1 (t : ℝ)] *
          a.picture.frame x (Set.projIcc 0 1 zero_le_one (slideTime 1 t))) =
            planeRows (a.picture.frame x (Set.projIcc 0 1 zero_le_one (slideTime 1 t))) := by
        refine ContinuousLinearMap.ext fun v => funext fun i => ?_
        rw [planeRows_apply, planeRows_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
        fin_cases i <;> simp
      rw [hrows]
      refine congrArg _ (funext fun j => ?_)
      simp [stepFactor, Matrix.diagonal_mul]
      ring
    · exact (congrFun (indicator_of_notMem (fun h => hx ((Set.ext_iff.1 hU x).1 h)) _) t).trans
        (congrFun (indicator_of_notMem hx _) t).symm

end IntoSimplex

variable (J len)

/-- The homotopy of squeezing pictures into a standard cell. -/
def intoSqueezing : intoSSet J len ⊗ Δ[1] ⟶ intoSSet J len where
  app _ := TypeCat.ofHom fun z => IntoSimplex.squeezed z.1 z.2
  naturality _ _ f := by
    ext z : 3
    exact IntoSimplex.squeezed_restrict z.1 f.unop.toOrderHom

/-- **Through spread tubes with beads, pictures are homotopic to themselves over the
parameters.** -/
theorem fibreHomotopic_intoSpread_spreadInto :
    FibreHomotopic (intoProj J len) (intoProj J len) (intoSpread J len ≫ spreadInto J len)
      (𝟙 (intoSSet J len)) := by
  refine .symm _ _ (.rel _ _ ⟨intoSqueezing J len, rfl, ?_, ?_⟩)
  · ext L a : 4
    exact IntoSimplex.squeezed_start a
  · ext L a : 4
    exact IntoSimplex.squeezed_end a

end HigherFusion

end
