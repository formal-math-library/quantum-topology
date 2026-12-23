/-
Pictures into the point and framed spread tubes.
-/
import Canon.HigherFusion.Ribbon.Proofs.PictureTangle
import Canon.Lemmas.HigherFusion.Ribbon.SectionFamilies
import Canon.Lemmas.HigherFusion.Ribbon.StretchFrame

/-!
# Pictures into the point as framed spread tubes and back

A picture into the cell of one point is a framed spread tube with the radius one half; a framed
spread tube gives the tube within its radius, of constant height, with its stretched frames.

## Main definitions

* `HigherFusion.pictureSpread J`: pictures as framed spread tubes.
* `HigherFusion.spreadPicture J`: framed spread tubes as pictures.
-/

open CategoryTheory Simplicial Opposite HigherBord Set

open scoped Matrix

noncomputable section

namespace HigherFusion

/-- The plane rows of the derivative of a map into space are the derivative of its normal
coordinates. -/
theorem planeRows_spaceJacobian {K L : Cell} (f : TubeMap K L) {x : SpacePoint K.dim}
    (hx : x ∈ f.U) : planeRows (spaceJacobian f.ψ x) = sliceDeriv (normalPart f) x := by
  have hd : HasFDerivAt (fun y => normalPart f (y, x.2))
      (ContinuousLinearMap.pi fun i : Fin 2 => (ContinuousLinearMap.proj i.castSucc).comp
        (fderiv ℝ (fun y => f.ψ (y, x.2)) x.1)) x.1 :=
    hasFDerivAt_pi.2 fun i =>
      hasFDerivAt_pi'.1 (f.differentiableAt_slice hx).hasFDerivAt i.castSucc
  rw [sliceDeriv, hd.fderiv]
  ext v i
  rw [planeRows_apply, spaceJacobian, LinearMap.toMatrix'_mulVec]
  rfl

/-- The plane rows of the derivative of a tube are onto. -/
theorem surjective_planeRows_tube {K L : Cell} (f : TubeMap K L) {x : SpacePoint K.dim}
    (hx : x ∈ f.U) : Function.Surjective (planeRows (spaceJacobian f.ψ x)) := fun w => by
  obtain ⟨v, h0, h1⟩ := f.submersion x hx ![w 0, w 1, 0]
  refine ⟨v, funext fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1

variable {J : Cell} {p q : ℕ}

/-- A picture as a spread tube, with the radius one half. -/
def PictureSimplex.toSpread (a : PictureSimplex J p) : SpreadSimplex J p :=
  ⟨a.param, a.picture.tube.U, normalPart a.picture.tube, fun _ => -Real.log 2,
    isSpreadTube_of_tubeMap _⟩

/-- A picture as a framed spread tube. -/
def PictureSimplex.toFramedSpread (a : PictureSimplex J p) : FramedSpreadSimplex J p where
  toSpreadSimplex := a.toSpread
  rot := a.picture.rot
  frame := a.picture.tube.U.indicator a.pushedFrame
  isFrame := by
    have he : ∀ x ∈ a.picture.tube.U,
        a.picture.tube.U.indicator a.pushedFrame x = a.pushedFrame x :=
      fun x hx => indicator_of_mem hx _
    refine ⟨fun x hx t => congrFun (indicator_of_notMem hx _) t,
      a.continuousOn_pushedFrame.congr fun z hz => congrFun (he _ hz.1) _,
      fun x hx t => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · exact (congrArg Matrix.det (congrFun (he x hx) t)).symm ▸
        a.det_pushedFrame_pos hx (surjective_planeRows_tube _ hx) t
    · have h : a.pushedFrame x 1 = a.picture.frame x 1 := by simp [PictureSimplex.pushedFrame]
      exact (congrFun (he x hx) 1).trans (h.trans (a.picture.frame_one x hx))
    · exact (congrArg planeRows (congrFun (he x hx) 0)).trans ((planeRows_pushThird _ _).trans
        ((congrArg planeRows (a.picture.frame_zero x hx)).trans (planeRows_spaceJacobian _ hx)))

/-- The set within the radius of a spread tube. -/
def SpreadSimplex.inside (a : SpreadSimplex J p) : Set (SpacePoint p) :=
  {x ∈ a.W | ‖a.φ x‖ < Real.exp (a.δ x)}

/-- The frames of the picture of a framed spread tube. -/
def FramedSpreadSimplex.pictureFrame (a : FramedSpreadSimplex J p) :
    SpacePoint p → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  a.inside.indicator fun x t =>
    a.slideFrame 1 (slideTime 1 t) ((1 - slideTime 1 t) * t) x t

/-- The frames of the picture are framings of the tube within the radius. -/
theorem FramedSpreadSimplex.isFraming_pictureFrame (a : FramedSpreadSimplex J p) :
    IsFraming (a.isSpreadTube.toTubeMap : J.restrictParam a.param ⟶ pointCell) a.rot
      a.pictureFrame := by
  have he : ∀ x ∈ a.inside, ∀ t, a.pictureFrame x t =
      a.slideFrame 1 (slideTime 1 t) ((1 - slideTime 1 t) * t) x t :=
    fun x hx t => congrFun (indicator_of_mem hx _) t
  dsimp only [IsFraming]
  refine ⟨fun x hx t => congrFun (indicator_of_notMem hx _) t, ?_, fun x hx => ?_,
    fun x hx t ht => ?_, fun x hx => ?_⟩
  · have ht : Continuous fun z : SpacePoint p × unitInterval => slideTime 1 (z.2 : ℝ) := by
      unfold slideTime
      fun_prop
    exact (FramedSpreadSimplex.continuousOn_slideFrame (a := a) (S := a.inside) (τ := fun _ => 1)
      (A := fun z => slideTime 1 z.2) (k := fun z => (1 - slideTime 1 z.2) * z.2)
      (fun x hx => hx.1) continuousOn_const ht.continuousOn
      (((continuous_const.sub ht).mul
        (continuous_subtype_val.comp continuous_snd)).continuousOn)).congr
        fun z hz => he _ hz.1 _
  · refine (he x hx 0).trans ((frameMatrix_planeRows _).symm.trans (Eq.trans ?_
      (frameMatrix_planeRows _)))
    have hrows : ∀ v, spaceJacobian a.isSpreadTube.toTubeMap.ψ x *ᵥ v =
        ![Real.exp (-a.δ x) * ((sliceDeriv a.φ x v - sliceDeriv a.δ x v • a.φ x) 0),
          Real.exp (-a.δ x) * ((sliceDeriv a.φ x v - sliceDeriv a.δ x v • a.φ x) 1), 0] :=
      a.isSpreadTube.spaceJacobian_rescaledMap hx.1 hx.2
    refine congrArg₂ frameMatrix ?_ ?_
    · refine (planeRows_frameMatrix _ _).trans (ContinuousLinearMap.ext fun v => ?_)
      refine Eq.trans (slideRows_of_time_eq_zero ?_ hx.1 v) (funext fun i => ?_)
      · simpa using slideTime_start zero_le_one
      · refine Eq.trans ?_ (congrFun (hrows v) i.castSucc).symm
        have hb : slideBack 1 (0 : ℝ) = 1 := slideBack_start zero_le_one
        fin_cases i <;> simp [hb]
    · refine (frameMatrix_two _ _).trans (funext fun j => ?_)
      have h : spaceJacobian a.isSpreadTube.toTubeMap.ψ x 2 j = 0 := by
        simpa using congrFun (hrows (Pi.single j 1)) 2
      refine Eq.trans ?_ h.symm
      simp [slideTime_start zero_le_one]
  · rw [he x hx]
    refine det_slideFrame_pos ⟨zero_le_one, le_rfl⟩ t.2.1 hx.1 (fun _ => hx.2.le)
      (slideTime_nonneg _ _) slideBack_eq_zero
      (mul_nonneg (sub_nonneg.2 (slideTime_le_one zero_le_one t.2.2)) t.2.1) ?_
    rcases eq_or_lt_of_le (slideTime_nonneg 1 (t : ℝ)) with h | h
    · exact Or.inr (by rw [← h, sub_zero, one_mul]; exact ht)
    · exact Or.inl h
  · refine (he x hx 1).trans (Eq.trans ?_ (slideFrame_one (a := a) 1 hx.1))
    simp [slideTime_end]

/-- A framed spread tube as a picture. -/
def FramedSpreadSimplex.toPicture (a : FramedSpreadSimplex J p) : PictureSimplex J p :=
  ⟨a.param, ⟨(a.isSpreadTube.toTubeMap, a.rot, a.pictureFrame), a.isFraming_pictureFrame⟩⟩

/-- Pictures as spread tubes restrict. -/
theorem PictureSimplex.toFramedSpread_restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : PictureSimplex J p) : (a.restrict α).toFramedSpread = a.toFramedSpread.restrict α := by
  have hψ : ∀ x, (a.restrict α).picture.tube.ψ x = a.picture.tube.ψ (overParam α x) :=
    a.restrict_ψ α
  have hU : ∀ x, x ∈ (a.restrict α).picture.tube.U ↔ overParam α x ∈ a.picture.tube.U :=
    fun x => Set.ext_iff.1 (a.restrict_U α) x
  refine FramedSpreadSimplex.ext' (SpreadSimplex.ext' rfl (a.restrict_U α)
    (funext fun x => funext fun i => congrFun (hψ x) i.castSucc) rfl) (a.restrict_rot α)
    (funext fun x => ?_)
  change (a.restrict α).picture.tube.U.indicator (a.restrict α).pushedFrame x =
    a.picture.tube.U.indicator a.pushedFrame (overParam α x)
  by_cases hx : x ∈ (a.restrict α).picture.tube.U
  · refine (indicator_of_mem hx _).trans (Eq.trans ?_ (indicator_of_mem ((hU x).1 hx) _).symm)
    exact funext fun t => congrArg (fun A => pushThird A (1 - (t : ℝ)))
      (congrFun (a.restrict_frame α x) t)
  · exact (indicator_of_notMem hx _).trans
      (indicator_of_notMem (fun h => hx ((hU x).2 h)) _).symm

/-- Spread tubes as pictures restrict. -/
theorem FramedSpreadSimplex.toPicture_restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : FramedSpreadSimplex J p) : (a.restrict α).toPicture = a.toPicture.restrict α := by
  refine PictureSimplex.ext' rfl (a.toPicture.restrict_U α).symm (funext fun x => ?_)
    (a.toPicture.restrict_rot α).symm (funext fun x => ?_)
  · refine Eq.trans ?_ (a.toPicture.restrict_ψ α x).symm
    exact indicator_comp_right (g := rescaledMap a.φ a.δ) (s := a.inside) (overParam α)
  · refine Eq.trans ?_ (a.toPicture.restrict_frame α x).symm
    exact indicator_comp_right (s := a.inside) (overParam α) (g := fun x (t : unitInterval) =>
      a.slideFrame 1 (slideTime 1 t) ((1 - slideTime 1 t) * t) x t)

variable (J)

/-- Pictures as framed spread tubes, over the parameters. -/
def pictureSpread : pictureSSet J ⟶ framedSpreadSSet J where
  app _ := TypeCat.ofHom PictureSimplex.toFramedSpread
  naturality _ _ f := by
    ext a : 3
    exact PictureSimplex.toFramedSpread_restrict f.unop.toOrderHom a

/-- Framed spread tubes as pictures, over the parameters. -/
def spreadPicture : framedSpreadSSet J ⟶ pictureSSet J where
  app _ := TypeCat.ofHom FramedSpreadSimplex.toPicture
  naturality _ _ f := by
    ext a : 3
    exact FramedSpreadSimplex.toPicture_restrict f.unop.toOrderHom a

/-- Pictures as framed spread tubes lie over the same parameters. -/
theorem pictureSpread_proj : pictureSpread J ≫ framedSpreadProj J = pictureProj J :=
  rfl

/-- Framed spread tubes as pictures lie over the same parameters. -/
theorem spreadPicture_proj : spreadPicture J ≫ pictureProj J = framedSpreadProj J :=
  rfl

end HigherFusion

end
