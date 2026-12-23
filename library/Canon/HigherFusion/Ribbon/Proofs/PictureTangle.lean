/-
The framed tangle of a picture into the cell of one point.
-/
import Canon.HigherFusion.Ribbon.Proofs.CentreTangle
import Canon.Lemmas.HigherFusion.Ribbon.PictureSpace
import Canon.Lemmas.HigherFusion.Ribbon.ThirdRow

/-!
# Pictures into the point as framed tangles

A picture into the cell of one point gives the preimage of the point with the rotations and, along
it, the frames of the picture with the third row moved by a multiple of the cross product of the
first two, so that the determinants are positive at time zero too.

## Main definitions

* `HigherFusion.pictureTangle J`: the map to framed tangles, over the parameters.
-/

open CategoryTheory Simplicial Opposite HigherBord Set

open scoped Matrix

noncomputable section

namespace HigherFusion

variable {J : Cell} {p q : ℕ}

/-- The tangle of a picture: the preimage of the point. -/
def PictureSimplex.tangle (a : PictureSimplex J p) : TangleSimplex J p :=
  ⟨a.param, tubePoint a.picture.tube, tubePoint_I _⟩

/-- The points of the tangle of a picture. -/
theorem PictureSimplex.mem_tangle (a : PictureSimplex J p) {x : SpacePoint p} :
    x ∈ a.tangle.points ↔ x ∈ a.picture.tube.U ∧ normalPart a.picture.tube x = 0 :=
  mem_tubePoint (J := J.restrictParam a.param) _

/-- The trivialisation of the tangle of a picture. -/
theorem PictureSimplex.tangle_normal (a : PictureSimplex J p) {x : SpacePoint p}
    (hx : x ∈ a.tangle.points) :
    a.tangle.tangle.normal (0, x) = planeRows (spaceJacobian a.picture.tube.ψ x) :=
  tubePoint_normal (J := J.restrictParam a.param) _ hx

/-- The frames of a picture with the third row moved. -/
def PictureSimplex.pushedFrame (a : PictureSimplex J p) (x : SpacePoint p) (t : unitInterval) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  pushThird (a.picture.frame x t) (1 - (t : ℝ))

/-- The moved frames are continuous on the set of the picture. -/
theorem PictureSimplex.continuousOn_pushedFrame (a : PictureSimplex J p) :
    ContinuousOn (fun z : SpacePoint p × unitInterval => a.pushedFrame z.1 z.2)
      (a.picture.tube.U ×ˢ univ) := by
  have h : ContinuousOn (fun z : SpacePoint p × unitInterval => a.picture.frame z.1 z.2)
      (a.picture.tube.U ×ˢ univ) := a.picture.continuousOn_frame
  have ht : ContinuousOn (fun z : SpacePoint p × unitInterval => 1 - (z.2 : ℝ))
      (a.picture.tube.U ×ˢ univ) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).continuousOn
  exact continuous_pushThird.comp_continuousOn
    (f := fun z : SpacePoint p × unitInterval => (a.picture.frame z.1 z.2, 1 - (z.2 : ℝ)))
    (h.prodMk ht)

/-- The moved frames have positive determinants where the plane rows are onto. -/
theorem PictureSimplex.det_pushedFrame_pos (a : PictureSimplex J p) {x : SpacePoint p}
    (hx : x ∈ a.picture.tube.U)
    (hsur : Function.Surjective (planeRows (spaceJacobian a.picture.tube.ψ x)))
    (t : unitInterval) : 0 < (a.pushedFrame x t).det := by
  rw [PictureSimplex.pushedFrame, det_pushThird]
  rcases eq_or_lt_of_le t.2.1 with h | h
  · obtain rfl : t = 0 := Subtype.ext h.symm
    rw [a.picture.frame_zero x hx]
    simp only [Icc.coe_zero, sub_zero, one_mul]
    exact add_pos_of_nonneg_of_pos (a.picture.tube.det_nonneg x hx)
      (rowCross_dotProduct_self_pos hsur)
  · exact add_pos_of_pos_of_nonneg (a.picture.det_frame_pos x hx t h)
      (mul_nonneg (sub_nonneg.2 t.2.2) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))

/-- The framed tangle of a picture. -/
def PictureSimplex.framedTangle (a : PictureSimplex J p) : FramedTangleSimplex J p where
  toTangleSimplex := a.tangle
  rot := a.picture.rot
  frame := a.tangle.points.indicator a.pushedFrame
  isFrame := by
    have he : ∀ x ∈ a.tangle.points, a.tangle.points.indicator a.pushedFrame x =
        a.pushedFrame x := fun x hx => indicator_of_mem hx _
    refine ⟨fun x hx t => congrFun (indicator_of_notMem hx _) t,
      (a.continuousOn_pushedFrame.mono (prod_mono_left fun x hx => (a.mem_tangle.1 hx).1)).congr
        fun z hz => congrFun (he _ hz.1) _,
      fun x hx t => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;> rw [he x hx]
    · refine a.det_pushedFrame_pos (a.mem_tangle.1 hx).1 ?_ t
      rw [← a.tangle_normal hx]
      exact a.tangle.tangle.surjective_normal _ hx
    · have h : a.pushedFrame x 1 = a.picture.frame x 1 := by simp [PictureSimplex.pushedFrame]
      exact h.trans (a.picture.frame_one x (a.mem_tangle.1 hx).1)
    · exact (planeRows_pushThird _ _).trans
        ((congrArg planeRows (a.picture.frame_zero x (a.mem_tangle.1 hx).1)).trans
          (a.tangle_normal hx).symm)

/-- The tangle of a restriction is the restriction of the tangle. -/
theorem PictureSimplex.tangle_restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : PictureSimplex J p) : (a.restrict α).tangle = a.tangle.restrict α := by
  have hψ : (a.restrict α).picture.tube.ψ = fun x => a.picture.tube.ψ (overParam α x) :=
    funext fun x => a.restrict_ψ α x
  have hmem : ∀ x : SpacePoint q, x ∈ (a.restrict α).tangle.points ↔
      overParam α x ∈ a.tangle.points := fun x => by
    refine (PictureSimplex.mem_tangle _).trans ((and_congr ?_ ?_).trans a.mem_tangle.symm)
    · exact Set.ext_iff.1 (a.restrict_U α) x
    · exact iff_of_eq (congrArg (fun f : Fin 3 → ℝ => (fun i : Fin 2 => f i.castSucc) = 0)
        (congrFun hψ x))
  refine TangleSimplex.ext' rfl (OrientedTangSimplex.ext_normal (PBordSimplex.ext ?_ ?_) ?_)
  · exact (a.restrict α).tangle.tangle_I.trans (a.tangle.restrict α).tangle_I.symm
  · ext y
    obtain ⟨z, y⟩ := y
    obtain rfl : z = 0 := Subsingleton.elim _ _
    exact hmem y
  · rintro ⟨z, y⟩ hy
    obtain rfl : z = 0 := Subsingleton.elim _ _
    have hy' := (hmem y).1 hy
    have h₁ : (a.restrict α).tangle.tangle.normal (0, y) =
        planeRows (spaceJacobian (a.restrict α).picture.tube.ψ y) :=
      (a.restrict α).tangle_normal hy
    have h₂ : (a.tangle.restrict α).tangle.normal (0, y) =
        a.tangle.tangle.normal (0, overParam α y) :=
      OrientedTangSimplex.spatial_normal (x := ((0 : Fin 0 → ℝ), y)) α a.tangle.tangle hy'
    have h₃ : planeRows (spaceJacobian (a.restrict α).picture.tube.ψ y) =
        planeRows (spaceJacobian a.picture.tube.ψ (overParam α y)) := by
      have h : spaceJacobian (a.restrict α).picture.tube.ψ y =
          spaceJacobian (fun x : SpacePoint q => a.picture.tube.ψ (overParam α x)) y :=
        congrArg (fun f : SpacePoint q → Fin 3 → ℝ => spaceJacobian f y) hψ
      exact congrArg planeRows h
    exact h₁.trans (h₃.trans ((a.tangle_normal hy').symm.trans h₂.symm))

/-- The framed tangle of a restriction is the restriction of the framed tangle. -/
theorem PictureSimplex.framedTangle_restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : PictureSimplex J p) : (a.restrict α).framedTangle = a.framedTangle.restrict α := by
  refine FramedTangleSimplex.ext' (a.tangle_restrict α) (a.restrict_rot α) (funext fun x => ?_)
  have hmem : x ∈ (a.restrict α).tangle.points ↔ overParam α x ∈ a.tangle.points :=
    Set.ext_iff.1 (congrArg TangleSimplex.points (a.tangle_restrict α)) x
  change (a.restrict α).tangle.points.indicator (a.restrict α).pushedFrame x =
    a.tangle.points.indicator a.pushedFrame (overParam α x)
  by_cases hx : x ∈ (a.restrict α).tangle.points
  · refine (indicator_of_mem hx _).trans (Eq.trans ?_ (indicator_of_mem (hmem.1 hx) _).symm)
    exact funext fun t => congrArg (fun A => pushThird A (1 - (t : ℝ)))
      (congrFun (a.restrict_frame α x) t)
  · exact (indicator_of_notMem hx _).trans
      (indicator_of_notMem (fun h => hx (hmem.2 h)) _).symm

variable (J)

/-- The framed tangles of pictures, as a map over the parameters. -/
def pictureTangle : pictureSSet J ⟶ framedTangleSSet J where
  app _ := TypeCat.ofHom PictureSimplex.framedTangle
  naturality _ _ f := by
    ext a : 3
    exact PictureSimplex.framedTangle_restrict f.unop.toOrderHom a

/-- The framed tangle lies over the parameters of the picture. -/
theorem pictureTangle_proj : pictureTangle J ≫ framedTangleProj J = pictureProj J :=
  rfl

end HigherFusion

end
