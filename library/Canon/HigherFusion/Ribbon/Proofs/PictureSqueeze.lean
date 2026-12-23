/-
Through framed spread tubes, pictures into the point are homotopic to themselves.
-/
import Canon.HigherFusion.Ribbon.Proofs.PictureSpread
import Canon.Lemmas.HigherFusion.Ribbon.Clock
import Canon.Lemmas.HigherFusion.Ribbon.SqueezedTube

/-!
# Squeezing pictures into the point

A picture into the cell of one point is joined to the picture of its framed spread tube by
squeezing the tube to half its radius and its height to the middle, the frames following along
stretched clocks.

## Main results

* `HigherFusion.fibreHomotopic_pictureSpread_spreadPicture`
-/

open CategoryTheory Simplicial Opposite HigherBord Set MonoidalCategory CartesianMonoidalCategory

open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

/-- The cross product of the rows of a multiple. -/
theorem rowCross_smul (e : ℝ) (P : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) :
    rowCross (e • P) = (e * e) • rowCross P := by
  simp only [rowCross, smul_apply, Pi.smul_apply, smul_eq_mul]
  ext i
  fin_cases i <;> simp [cross_apply] <;> ring

/-- The matrix on the way of squeezing, at the share `σ`, from the matrix `A` of the frame at the
slid time. -/
def squeezeMatrix (σ t : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  frameMatrix (Real.exp (slideBack σ t * Real.log 2) • planeRows A)
    ((1 - σ + σ * slideTime σ t) • A 2 +
      (σ * (1 - slideTime σ t) * (slideTime σ t +
        t * (Real.exp (slideBack σ t * Real.log 2) * Real.exp (slideBack σ t * Real.log 2)))) •
          rowCross (planeRows A))

/-- Without squeezing the matrix is kept. -/
theorem squeezeMatrix_zero {t : ℝ} (ht : 0 ≤ t) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    squeezeMatrix 0 t A = A := by
  simp [squeezeMatrix, slideBack_zero ht, frameMatrix_planeRows]

/-- At the end of the time the matrix is kept. -/
theorem squeezeMatrix_end (σ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : squeezeMatrix σ 1 A = A := by
  simp [squeezeMatrix, slideBack_end, slideTime_end, frameMatrix_planeRows]

/-- The matrices on the way depend continuously on the share, the time and the matrix. -/
theorem continuous_squeezeMatrix : Continuous fun z : ℝ × ℝ × Matrix (Fin 3) (Fin 3) ℝ =>
    squeezeMatrix z.1 z.2.1 z.2.2 := by
  have hrows : Continuous fun z : ℝ × ℝ × Matrix (Fin 3) (Fin 3) ℝ => planeRows z.2.2 :=
    continuous_clm_apply.2 fun v => continuous_pi fun i => by
      simp only [planeRows_apply, Matrix.mulVec, dotProduct]
      fun_prop
  have htime : Continuous fun z : ℝ × ℝ × Matrix (Fin 3) (Fin 3) ℝ => slideTime z.1 z.2.1 := by
    unfold slideTime
    fun_prop
  have hback : Continuous fun z : ℝ × ℝ × Matrix (Fin 3) (Fin 3) ℝ =>
      Real.exp (slideBack z.1 z.2.1 * Real.log 2) := by
    unfold slideBack
    fun_prop
  have hthird : Continuous fun z : ℝ × ℝ × Matrix (Fin 3) (Fin 3) ℝ => z.2.2 2 := by fun_prop
  have hk : Continuous fun z : ℝ × ℝ × Matrix (Fin 3) (Fin 3) ℝ =>
      z.1 * (1 - slideTime z.1 z.2.1) * (slideTime z.1 z.2.1 +
        z.2.1 * (Real.exp (slideBack z.1 z.2.1 * Real.log 2) *
          Real.exp (slideBack z.1 z.2.1 * Real.log 2))) := by fun_prop
  have hk' : Continuous fun z : ℝ × ℝ × Matrix (Fin 3) (Fin 3) ℝ =>
      1 - z.1 + z.1 * slideTime z.1 z.2.1 := by fun_prop
  exact continuous_frameMatrix.comp' ((hback.smul hrows).prodMk
    ((hk'.smul hthird).add (hk.smul (continuous_rowCross.comp' hrows))))

/-- After the start the matrix has positive determinant. -/
theorem det_squeezeMatrix_pos {σ t : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (ht : 0 < t) (ht1 : t ≤ 1)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : 0 ≤ A.det) (hA' : 0 < slideTime σ t → 0 < A.det)
    (hsur : Function.Surjective (planeRows A)) : 0 < (squeezeMatrix σ t A).det := by
  have ha := slideTime_nonneg σ t
  have ha1 := sub_nonneg.2 (slideTime_le_one hσ.1 ht1)
  have he := Real.exp_pos (slideBack σ t * Real.log 2)
  have hc := rowCross_dotProduct_self_pos hsur
  have h : ∀ r, (frameMatrix (Real.exp (slideBack σ t * Real.log 2) • planeRows A) r).det =
      (Real.exp (slideBack σ t * Real.log 2) * Real.exp (slideBack σ t * Real.log 2)) *
        (r ⬝ᵥ rowCross (planeRows A)) := fun r => by
    rw [det_frameMatrix, rowCross_smul, dotProduct_smul, smul_eq_mul]
  have hd : A 2 ⬝ᵥ rowCross (planeRows A) = A.det := by
    rw [← det_frameMatrix, frameMatrix_planeRows]
  rw [squeezeMatrix, h, add_dotProduct, smul_dotProduct, smul_dotProduct, hd, smul_eq_mul,
    smul_eq_mul]
  refine mul_pos (mul_pos he he) ?_
  have hk : 0 ≤ σ * (1 - slideTime σ t) * (slideTime σ t +
      t * (Real.exp (slideBack σ t * Real.log 2) * Real.exp (slideBack σ t * Real.log 2))) :=
    mul_nonneg (mul_nonneg hσ.1 ha1) (add_nonneg ha (mul_nonneg ht.le (mul_pos he he).le))
  rcases eq_or_lt_of_le ha with h0 | h0
  · have hσ0 : 0 < σ := lt_of_le_of_ne hσ.1 fun h => by
      rw [← h, slideTime_zero ht.le] at h0
      exact ht.ne' h0.symm
    refine add_pos_of_nonneg_of_pos ?_ (mul_pos ?_ hc)
    · rw [← h0, mul_zero, add_zero]
      exact mul_nonneg (sub_nonneg.2 hσ.2) hA
    · rw [← h0, sub_zero, mul_one, zero_add]
      exact mul_pos hσ0 (mul_pos ht (mul_pos he he))
  · refine add_pos_of_pos_of_nonneg (mul_pos ?_ (hA' h0)) (mul_nonneg hk hc.le)
    rcases eq_or_lt_of_le hσ.2 with rfl | h1
    · simpa using h0
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h1) (mul_nonneg hσ.1 ha)

variable {J K : Cell} {p q : ℕ}

/-- The frames on the way of squeezing a picture into the cell of one point. -/
def Picture.squeezedFrame (f : Picture K pointCell) (c : ExtSimplex K.dim → ℝ) :
    SpacePoint K.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  (squeezeSet f.tube c).indicator fun x t => squeezeMatrix (c x.2) t
    (f.frame x (Set.projIcc 0 1 zero_le_one (slideTime (c x.2) t)))

/-- On the squeezed set the frames are the matrices on the way. -/
theorem Picture.squeezedFrame_of_mem (f : Picture K pointCell) {c : ExtSimplex K.dim → ℝ}
    {x : SpacePoint K.dim} (hx : x ∈ squeezeSet f.tube c) (t : unitInterval) :
    f.squeezedFrame c x t = squeezeMatrix (c x.2) t
      (f.frame x (Set.projIcc 0 1 zero_le_one (slideTime (c x.2) t))) :=
  congrFun (indicator_of_mem hx _) t

/-- Outside the squeezed set the frames are zero. -/
theorem Picture.squeezedFrame_of_notMem (f : Picture K pointCell) {c : ExtSimplex K.dim → ℝ}
    {x : SpacePoint K.dim} (hx : x ∉ squeezeSet f.tube c) (t : unitInterval) :
    f.squeezedFrame c x t = 0 :=
  congrFun (indicator_of_notMem hx _) t

/-- The frames on the way frame the squeezed tube. -/
theorem Picture.isFraming_squeezedFrame (f : Picture K pointCell) {c : ExtSimplex K.dim → ℝ}
    (hc : ∀ s, c s ∈ Icc (0 : ℝ) 1)
    (hs : ContDiff ℝ ∞ fun v : Fin (K.dim + 1) → ℝ => c (retractToSimplex v)) :
    IsFraming (f.tube.squeeze hc hs : K ⟶ pointCell) f.rot (f.squeezedFrame c) := by
  have hcont : Continuous c := (hs.continuous.comp' continuous_subtype_val).congr
    fun s => congrArg c (retractToSimplex_val s)
  have he := fun x (hx : x ∈ squeezeSet f.tube c) => f.squeezedFrame_of_mem hx
  dsimp only [IsFraming]
  refine ⟨fun x hx => f.squeezedFrame_of_notMem hx, ?_, fun x hx => ?_,
    fun x hx t ht => ?_, fun x hx => ?_⟩
  · refine ContinuousOn.congr ?_ fun z hz => he _ hz.1 _
    have htime : Continuous fun z : SpacePoint K.dim × unitInterval =>
        slideTime (c z.1.2) (z.2 : ℝ) := by
      unfold slideTime
      fun_prop
    have hF : ContinuousOn (fun z : SpacePoint K.dim × unitInterval =>
        f.frame z.1 (Set.projIcc 0 1 zero_le_one (slideTime (c z.1.2) (z.2 : ℝ))))
        (squeezeSet f.tube c ×ˢ univ) :=
      ContinuousOn.comp (g := fun w : SpacePoint K.dim × unitInterval => f.frame w.1 w.2)
        (t := f.tube.U ×ˢ univ) f.continuousOn_frame
        (continuousOn_fst.prodMk ((continuous_projIcc (h := zero_le_one' ℝ)).comp
          htime).continuousOn) fun z hz => ⟨hz.1.1, trivial⟩
    exact continuous_squeezeMatrix.comp_continuousOn
      (f := fun z : SpacePoint K.dim × unitInterval => (c z.1.2, (z.2 : ℝ),
        f.frame z.1 (Set.projIcc 0 1 zero_le_one (slideTime (c z.1.2) (z.2 : ℝ)))))
      ((hcont.comp' (continuous_snd.comp' continuous_fst)).continuousOn.prodMk
        ((continuous_subtype_val.comp' continuous_snd).continuousOn.prodMk hF))
  · refine (he x hx 0).trans (Eq.trans ?_ (f.tube.spaceJacobian_squeezeMap hcont hx).symm)
    have hb : slideBack (c x.2) ((0 : unitInterval) : ℝ) = c x.2 := slideBack_start (hc x.2).1
    have hz : slideTime (c x.2) ((0 : unitInterval) : ℝ) = 0 := slideTime_start (hc x.2).1
    rw [squeezeMatrix, hb, hz, Set.projIcc_left, show f.frame x ⟨0, left_mem_Icc.2 zero_le_one⟩ =
      spaceJacobian f.tube.ψ x from f.frame_zero x hx.1]
    ext i j
    fin_cases i <;> simp [frameMatrix_eq, planeRows_apply, Matrix.diagonal_mul]
  · rw [he x hx]
    rcases eq_or_lt_of_le (slideTime_nonneg (c x.2) (t : ℝ)) with h | h
    · rw [← h, Set.projIcc_left, show f.frame x ⟨0, left_mem_Icc.2 zero_le_one⟩ =
        spaceJacobian f.tube.ψ x from f.frame_zero x hx.1]
      exact det_squeezeMatrix_pos (hc x.2) ht t.2.2 (f.tube.det_nonneg x hx.1)
        (fun h' => absurd (lt_of_lt_of_eq h' h.symm) (lt_irrefl _))
          (surjective_planeRows_tube _ hx.1)
    · have h' : (0 : unitInterval) <
          Set.projIcc (0 : ℝ) 1 zero_le_one (slideTime (c x.2) t) := by
        rw [← Subtype.coe_lt_coe, Set.coe_projIcc]
        exact lt_max_of_lt_right (lt_min one_pos h)
      have hpos := f.det_frame_pos x hx.1 _ h'
      exact det_squeezeMatrix_pos (hc x.2) ht t.2.2 hpos.le (fun _ => hpos)
        (surjective_planeRows hpos.ne')
  · refine (he x hx 1).trans ((squeezeMatrix_end _ _).trans ?_)
    rw [show slideTime (c x.2) ((1 : unitInterval) : ℝ) = 1 from slideTime_end _,
      Set.projIcc_right]
    exact f.frame_one x hx.1

/-- A picture into the cell of one point, squeezed. -/
def Picture.squeeze (f : Picture K pointCell) (c : ExtSimplex K.dim → ℝ)
    (hc : ∀ s, c s ∈ Icc (0 : ℝ) 1)
    (hs : ContDiff ℝ ∞ fun v : Fin (K.dim + 1) → ℝ => c (retractToSimplex v)) :
    Picture K pointCell :=
  ⟨(f.tube.squeeze hc hs, f.rot, f.squeezedFrame c), f.isFraming_squeezedFrame hc hs⟩

/-- Squeezed by nothing a picture is kept. -/
theorem Picture.squeeze_zero (f : Picture K pointCell) {c : ExtSimplex K.dim → ℝ}
    (hc : ∀ s, c s ∈ Icc (0 : ℝ) 1)
    (hs : ContDiff ℝ ∞ fun v : Fin (K.dim + 1) → ℝ => c (retractToSimplex v))
    (h0 : ∀ s, c s = 0) : f.squeeze c hc hs = f := by
  have hU : ∀ {x}, x ∈ f.tube.U → x ∈ squeezeSet f.tube c := fun {x} hx => by
    refine ⟨hx, ?_⟩
    obtain ⟨h1, h2, -, -⟩ := mem_tubeSpace_pointCell.1 (f.tube.mapsTo x hx)
    rw [h0, zero_mul, neg_zero, Real.exp_zero, pi_norm_lt_iff one_pos]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact h1
    · exact h2
  refine Picture.ext (f := f.squeeze c hc hs) (g := f) ?_ rfl (funext fun x => ?_)
  · refine TubeMap.ext (OrderHom.ext _ _ (funext fun i => Subsingleton.elim (α := Fin 1) _ _))
      (Set.ext fun x => ⟨fun h => h.1, hU⟩) (funext fun x => ?_)
    by_cases hx : x ∈ f.tube.U
    · refine (indicator_of_mem (hU hx) _).trans (funext fun i => ?_)
      fin_cases i <;> simp [squeezeMap, h0]
    · exact (indicator_of_notMem (fun h => hx h.1) _).trans (f.tube.eq_zero x hx).symm
  · by_cases hx : x ∈ f.tube.U
    · refine funext fun t => (f.squeezedFrame_of_mem (hU hx) t).trans ?_
      rw [h0, squeezeMatrix_zero t.2.1, slideTime_zero t.2.1, Set.projIcc_val]
    · exact funext fun t => (f.squeezedFrame_of_notMem (fun h => hx h.1) t).trans
        (f.frame_eq_zero x hx t).symm

/-- A picture squeezed along a simplex of the interval. -/
def PictureSimplex.squeezed (a : PictureSimplex J p) (β : (Δ[1] : SSet.{0}) _⦋p⦌) :
    PictureSimplex J p :=
  ⟨a.param, Picture.squeeze (K := J.restrictParam a.param) a.picture (clock β)
    (fun s => ⟨clock_nonneg β s, clock_le_one β s⟩) (contDiff_clock β)⟩

/-- Squeezed pictures restrict. -/
theorem PictureSimplex.squeezed_restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : PictureSimplex J p) (β : (Δ[1] : SSet.{0}) _⦋p⦌) :
    (a.restrict α).squeezed ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) =
      (a.squeezed β).restrict α := by
  have hψ := a.restrict_ψ α
  have hn : ∀ x, normalPart (a.restrict α).picture.tube x =
      normalPart a.picture.tube (overParam α x) :=
    fun x => funext fun i => congrFun (hψ x) i.castSucc
  have hset : squeezeSet (a.restrict α).picture.tube
      (clock ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β)) =
        overParam α ⁻¹' squeezeSet a.picture.tube (clock β) :=
    Set.ext fun x => and_congr (Set.ext_iff.1 (a.restrict_U α) x)
      (iff_of_eq (congrArg₂ (· < ·) (congrArg norm (hn x))
        (congrArg (fun u => Real.exp (-(u * Real.log 2))) (clock_map α β x.2))))
  refine PictureSimplex.ext' rfl (hset.trans ((a.squeezed β).restrict_U α).symm)
    (funext fun x => Eq.trans ?_ ((a.squeezed β).restrict_ψ α x).symm)
    ((a.restrict_rot α).trans ((a.squeezed β).restrict_rot α).symm)
    (funext fun x => Eq.trans ?_ ((a.squeezed β).restrict_frame α x).symm)
  · change (squeezeSet (a.restrict α).picture.tube
      (clock ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β))).indicator _ x =
        (squeezeSet a.picture.tube (clock β)).indicator _ (overParam α x)
    refine (congrArg (fun S => Set.indicator S _ x) hset).trans ?_
    refine Eq.trans (congrFun (congrArg (Set.indicator (overParam α ⁻¹' _)) (funext fun y => ?_))
      x) (indicator_comp_right (s := squeezeSet a.picture.tube (clock β)) (overParam α)
        (g := squeezeMap (clock β) a.picture.tube.ψ))
    simp only [squeezeMap, Function.comp_apply]
    rw [hψ y]
    exact congrArg (fun u => ![Real.exp (u * Real.log 2) * a.picture.tube.ψ (overParam α y) 0,
      Real.exp (u * Real.log 2) * a.picture.tube.ψ (overParam α y) 1,
      (1 - u) * a.picture.tube.ψ (overParam α y) 2 - 2 * u]) (clock_map α β y.2)
  · refine (congrArg (fun S => Set.indicator S (fun y (t : unitInterval) => squeezeMatrix
      (clock ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) y.2) t
        ((a.restrict α).picture.frame y (Set.projIcc 0 1 zero_le_one (slideTime
          (clock ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) y.2) t)))) x) hset).trans ?_
    refine Eq.trans (congrFun (congrArg (Set.indicator (overParam α ⁻¹' _)) (funext fun y => ?_))
      x) (indicator_comp_right (s := squeezeSet a.picture.tube (clock β)) (overParam α)
        (g := fun (y : SpacePoint p) (t : unitInterval) => squeezeMatrix (clock β y.2) t
          (a.picture.frame y (Set.projIcc 0 1 zero_le_one (slideTime (clock β y.2) t)))))
    funext t
    refine (congrArg (fun u => squeezeMatrix u t ((a.restrict α).picture.frame y
      (Set.projIcc 0 1 zero_le_one (slideTime u t)))) (clock_map α β y.2)).trans ?_
    exact congrArg (fun F : unitInterval → Matrix (Fin 3) (Fin 3) ℝ =>
      squeezeMatrix (clock β (overParam α y).2) t
        (F (Set.projIcc 0 1 zero_le_one (slideTime (clock β (overParam α y).2) t))))
      (a.restrict_frame α y)

/-- Without squeezing a picture is kept. -/
theorem PictureSimplex.squeezed_start (a : PictureSimplex J p) :
    a.squeezed (SSet.stdSimplex.const 1 0 (op ⦋p⦌)) = a :=
  congrArg (PictureSimplex.mk a.param) (Picture.squeeze_zero (K := J.restrictParam a.param)
    a.picture _ _ fun s => clock_const_zero s)

/-- The stretched frames of the framed spread tube of a picture are the squeezed ones. -/
theorem PictureSimplex.slideFrame_toFramedSpread (a : PictureSimplex J p) {x : SpacePoint p}
    (hx : x ∈ a.picture.tube.U) (t : unitInterval) :
    a.toFramedSpread.slideFrame 1 (slideTime 1 t) ((1 - slideTime 1 t) * t) x t =
      squeezeMatrix 1 t (a.picture.frame x (Set.projIcc 0 1 zero_le_one (slideTime 1 t))) := by
  have hframe : a.toFramedSpread.frameAt x (slideTime 1 t) =
      pushThird (a.picture.frame x (Set.projIcc 0 1 zero_le_one (slideTime 1 t)))
        (1 - slideTime 1 t) := by
    refine (congrFun (indicator_of_mem (s := a.picture.tube.U) hx a.pushedFrame) _).trans ?_
    simp [PictureSimplex.pushedFrame, Set.coe_projIcc,
      min_eq_right (slideTime_le_one zero_le_one t.2.2), max_eq_right (slideTime_nonneg 1 t)]
  have hrows : a.toFramedSpread.slideRows 1 x t = Real.exp (slideBack 1 t * Real.log 2) •
      planeRows (a.picture.frame x (Set.projIcc 0 1 zero_le_one (slideTime 1 t))) := by
    rw [FramedSpreadSimplex.slideRows, hframe, planeRows_pushThird]
    simp [PictureSimplex.toFramedSpread, PictureSimplex.toSpread, sliceDeriv]
  rw [squeezeMatrix, FramedSpreadSimplex.slideFrame, hrows, hframe, rowCross_smul, pushThird,
    frameMatrix_two]
  congr 1
  module

/-- Squeezed fully, a picture is that of its framed spread tube. -/
theorem PictureSimplex.squeezed_end (a : PictureSimplex J p) :
    a.squeezed (SSet.stdSimplex.const 1 1 (op ⦋p⦌)) = a.toFramedSpread.toPicture := by
  have hset : squeezeSet a.picture.tube (clock (SSet.stdSimplex.const 1 1 (op ⦋p⦌))) =
      a.toFramedSpread.inside := Set.ext fun x =>
    and_congr_right fun _ => iff_of_eq (congrArg (fun u => ‖normalPart a.picture.tube x‖ <
      Real.exp (-(u * Real.log 2))) (clock_const_one (p := p) x.2) |>.trans (by simp [
        PictureSimplex.toFramedSpread, PictureSimplex.toSpread]))
  have hrot : (a.squeezed (SSet.stdSimplex.const 1 1 (op ⦋p⦌))).picture.rot = a.picture.rot := rfl
  have hrot' : a.toFramedSpread.toPicture.picture.rot = a.picture.rot := rfl
  refine PictureSimplex.ext' rfl hset (funext fun x => ?_) (hrot.trans hrot'.symm)
    (funext fun x => ?_)
  · change Set.indicator _ _ x =
      a.toFramedSpread.inside.indicator (rescaledMap a.toFramedSpread.φ a.toFramedSpread.δ) x
    refine (congrArg (fun S => Set.indicator S _ x) hset).trans ?_
    refine congrFun (congrArg (Set.indicator a.toFramedSpread.inside) (funext fun y => ?_)) x
    funext i
    refine (congrArg (fun u => (![Real.exp (u * Real.log 2) * a.picture.tube.ψ y 0,
      Real.exp (u * Real.log 2) * a.picture.tube.ψ y 1,
      (1 - u) * a.picture.tube.ψ y 2 - 2 * u] : Fin 3 → ℝ) i)
        (clock_const_one (p := p) y.2)).trans ?_
    fin_cases i <;> simp [rescaledMap, PictureSimplex.toFramedSpread,
      PictureSimplex.toSpread, normalPart]
  · change _ = a.toFramedSpread.inside.indicator
      (fun y (t : unitInterval) => a.toFramedSpread.slideFrame 1 (slideTime 1 t)
        ((1 - slideTime 1 t) * t) y t) x
    funext t
    let G : SpacePoint p → unitInterval → Matrix (Fin 3) (Fin 3) ℝ := fun y t =>
      a.toFramedSpread.slideFrame 1 (slideTime 1 t) ((1 - slideTime 1 t) * t) y t
    by_cases hx : x ∈ a.toFramedSpread.inside
    · refine (Picture.squeezedFrame_of_mem (K := J.restrictParam a.param) a.picture
        (hset.symm ▸ hx) t).trans (Eq.trans ?_ (congrFun (indicator_of_mem hx G) t).symm)
      exact (congrArg (fun u => squeezeMatrix u t (a.picture.frame x
        (Set.projIcc 0 1 zero_le_one (slideTime u t)))) (clock_const_one (p := p) x.2)).trans
          (a.slideFrame_toFramedSpread hx.1 t).symm
    · exact (Picture.squeezedFrame_of_notMem (K := J.restrictParam a.param) a.picture
        (hset.symm ▸ hx) t).trans (congrFun (indicator_of_notMem hx G) t).symm

variable (J)

/-- The homotopy of squeezing. -/
def squeezingHomotopy : pictureSSet J ⊗ Δ[1] ⟶ pictureSSet J where
  app _ := TypeCat.ofHom fun z => PictureSimplex.squeezed z.1 z.2
  naturality _ _ f := by
    ext z : 3
    exact PictureSimplex.squeezed_restrict f.unop.toOrderHom z.1 z.2

/-- **Through framed spread tubes, pictures are homotopic to themselves over the parameters.** -/
theorem fibreHomotopic_pictureSpread_spreadPicture :
    FibreHomotopic (pictureProj J) (pictureProj J) (pictureSpread J ≫ spreadPicture J)
      (𝟙 (pictureSSet J)) := by
  refine .symm _ _ (.rel _ _ ⟨squeezingHomotopy J, rfl, ?_, ?_⟩)
  · ext L a : 4
    exact PictureSimplex.squeezed_start a
  · ext L a : 4
    exact PictureSimplex.squeezed_end a

end HigherFusion

end
