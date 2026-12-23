import Canon.HigherFusion.Ribbon.Picture
import Canon.HigherFusion.Ribbon.Tube.Sanity
import Canon.Lemmas.FurtherTheory.RotationPictures
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Cup
import Canon.Lemmas.HigherFusion.Ribbon.ParameterRestriction
import Canon.Lemmas.HigherFusion.Ribbon.SeparatedIntervals
import Canon.Lemmas.Tangle.Higher.PointIntervals
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# Tests of pictures

Rotations multiply in composites and so do the frames; a picture forgets to its tube; the frame
that a picture ends at is its rotation, so that the straight strand is a picture only for the
rotations that its frames reach and the pictures with rotation `1` are the framed ones.  Turning the
frame of the straight strand steadily is a picture for the half turn; a frame that passes
through a singular matrix frames nothing, and neither does one that jumps.  No picture reflects
the square, the height of a picture rests only over an interval, and elsewhere the slices of a
picture are open embeddings near each point.  The frames vary continuously along the strands, and
no strand of a picture ends inside the box.

Over the simplices of parameters the pictures are a fibred category, so families are the simplices
of spaces of pictures.  Every picture is a turning of the frame followed by exactly one framed
picture, so the pictures are the semidirect product of the framed ones with the rotations.  The
cup is a framed picture.  Cells have open gaps at every parameter, and any two cells with as many
intervals are the ends of a family.
-/

namespace HigherFusion.Picture.Sanity

open scoped Matrix ContDiff

open CategoryTheory HigherBord

open Tube.Sanity

/-- The rotations of a composite multiply, the second picture on the left. -/
theorem comp_rot {J K N : PictureCell} (f : J ⟶ K) (g : K ⟶ N)
    (s : ExtSimplex J.cell.dim) :
    Picture.rot (f ≫ g) s =
      Picture.rot g (ExtSimplex.map (Picture.tube f).param s) * Picture.rot f s :=
  rfl

/-- The frames of a composite multiply, the second picture on the left. -/
theorem comp_frame {J K N : PictureCell} (f : J ⟶ K) (g : K ⟶ N)
    (x : SpacePoint J.cell.dim) (hx : x ∈ (Picture.tube f ≫ Picture.tube g).U)
    (t : unitInterval) :
    Picture.frame (f ≫ g) x t =
      Picture.frame g (TubeMap.toTarget (Picture.tube f) x) t * Picture.frame f x t :=
  Picture.compFrame_of_mem f g hx t

/-- Forgetting the framing keeps the tube. -/
theorem forget_map {J K : PictureCell} (f : J ⟶ K) :
    Picture.forget.map f = Picture.tube f :=
  rfl

/-- The straight strand is a framed picture, with its frame constant at the unit matrix. -/
theorem straightStrand_framed (t : unitInterval) :
    Picture.rot (𝟙 (PictureCell.mk onePoint)) = 1 ∧
      Picture.frame (𝟙 (PictureCell.mk onePoint)) centre t = 1 := by
  refine ⟨rfl, ?_⟩
  change onePoint.tubeSpace.indicator
    (1 : SpacePoint _ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) centre t = _
  rw [Set.indicator_of_mem centre_mem]
  rfl

/-- At time one every point of a framed picture carries the unit frame. -/
theorem frame_one_of_framed {J K : FramedPictureCell} (f : J ⟶ K) (x : SpacePoint J.cell.dim)
    (hx : x ∈ (Picture.tube (FramedPictureCell.incl.map f)).U) :
    Picture.frame (FramedPictureCell.incl.map f) x 1 = 1 := by
  rw [Picture.frame_one _ x hx, show Picture.rot (FramedPictureCell.incl.map f) = 1 from f.2]
  rfl

/-- Where a picture ends at the unit frame it has no rotation, so the rotations are tied to the
frames. -/
theorem rot_eq_one_of_frame_one {J K : PictureCell} (f : J ⟶ K) (x : SpacePoint J.cell.dim)
    (hx : x ∈ (Picture.tube f).U) (h : Picture.frame f x 1 = 1) : Picture.rot f x.2 = 1 :=
  Subtype.ext (Subtype.ext ((f.frame_one x hx).symm.trans h))

/-- The frames of a picture never shrink to zero after time zero. -/
theorem frame_ne_zero {J K : PictureCell} (f : J ⟶ K) (x : SpacePoint J.cell.dim)
    (hx : x ∈ (Picture.tube f).U) (t : unitInterval) (ht : 0 < t) :
    Picture.frame f x t ≠ 0 := fun h => by
  have := f.det_frame_pos x hx t ht
  rw [h] at this
  simp at this

/-- No picture maps the square by a reflection at the centre: strands keep their orientations. -/
theorem spaceJacobian_ne_reflection (f : PictureCell.mk onePoint ⟶ PictureCell.mk onePoint)
    (hx : centre ∈ (Picture.tube f).U) :
    spaceJacobian (Picture.tube f).ψ centre ≠ !![0, 1, 0; 1, 0, 0; 0, 0, 1] := fun h => by
  have := f.tube.det_nonneg centre hx
  rw [h, Matrix.det_fin_three] at this
  simp at this
  linarith

/-- The height of a picture rests only over an interval of the target: away from the intervals the
derivative is invertible. -/
theorem det_spaceJacobian_pos {J K : PictureCell} (f : J ⟶ K) {x : SpacePoint J.cell.dim}
    (hx : x ∈ (Picture.tube f).U) (hK : ¬ K.cell.InSlab 2 ((Picture.tube f).toTarget x)) :
    0 < (spaceJacobian (Picture.tube f).ψ x).det :=
  (f.tube.det_nonneg x hx).lt_of_ne fun h => hK (f.tube.singular x hx h.symm).1

/-- Away from the intervals in the third direction a picture is, on each slice, an open embedding
near every point of its tube, as maps of solidly framed manifolds are: by the inverse function
theorem it agrees with a homeomorphism of open subsets of space. -/
theorem exists_openPartialHomeomorph {J K : PictureCell} (f : J ⟶ K) {x : SpacePoint J.cell.dim}
    (hx : x ∈ (Picture.tube f).U) (hK : ¬ K.cell.InSlab 2 ((Picture.tube f).toTarget x)) :
    ∃ e : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ),
      x.1 ∈ e.source ∧ ∀ y, e y = (Picture.tube f).ψ (y, x.2) := by
  have hd : 0 < (spaceJacobian f.tube.ψ x).det :=
    (f.tube.det_nonneg x hx).lt_of_ne fun h => hK (f.tube.singular x hx h.symm).1
  set g : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => f.tube.ψ (y, x.2)
  have hg : ContDiffAt ℝ ∞ g x.1 := by
    have h := (f.tube.contDiffAt hx).comp x.1
      (contDiffAt_id.prodMk (contDiffAt_const (c := x.2.1)))
    simpa [g, Function.comp_def, spaceRetract, retractToSimplex_val] using h
  have hl : IsUnit (fderiv ℝ g x.1).toLinearMap.det := by
    rw [← LinearMap.det_toMatrix']
    exact (hd.ne').isUnit
  let e' : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (fderiv ℝ g x.1).toContinuousLinearEquivOfDetNeZero hl.ne_zero
  have he : HasFDerivAt g (e' : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) x.1 := by
    simpa [e'] using (hg.differentiableAt (by simp)).hasFDerivAt
  exact ⟨hg.toOpenPartialHomeomorph g he (by simp),
    hg.mem_toOpenPartialHomeomorph_source he (by simp), fun y => rfl⟩

/-- The half turn about the last axis. -/
def halfTurn : Matrix.rotationGroup 3 :=
  ⟨⟨!![-1, 0, 0; 0, -1, 0; 0, 0, 1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩, by
    change (!![-1, 0, 0; 0, -1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = 1
    simp [Matrix.det_fin_three]⟩

/-- The frame of the straight strand turned steadily by a half turn. -/
noncomputable def turningFrame : SpacePoint onePoint.dim → unitInterval →
    Matrix (Fin 3) (Fin 3) ℝ :=
  onePoint.tubeSpace.indicator fun _ t =>
    !![Real.cos (Real.pi * t), -Real.sin (Real.pi * t), 0;
      Real.sin (Real.pi * t), Real.cos (Real.pi * t), 0; 0, 0, 1]

/-- The straight strand with its frame turned steadily is a picture whose rotation is the half
turn: rotations other than `1` occur on strands. -/
theorem exists_picture_halfTurn :
    ∃ f : PictureCell.mk onePoint ⟶ PictureCell.mk onePoint,
      Picture.tube f = 𝟙 onePoint ∧ ∀ s, Picture.rot f s = halfTurn := by
  have hU : (𝟙 onePoint : TubeMap onePoint onePoint).U = onePoint.tubeSpace :=
    TubeMap.id_U onePoint
  have hf : IsFraming (𝟙 onePoint) (ContinuousMap.const _ halfTurn) turningFrame := by
    refine ⟨fun x hx t => ?_, ?_, fun x hx => ?_, fun x hx t _ => ?_, fun x hx => ?_⟩
    · rw [turningFrame, Set.indicator_of_notMem (hU ▸ hx)]
      rfl
    · refine ContinuousOn.congr (f := fun p : SpacePoint onePoint.dim × unitInterval =>
        !![Real.cos (Real.pi * p.2), -Real.sin (Real.pi * p.2), 0;
          Real.sin (Real.pi * p.2), Real.cos (Real.pi * p.2), 0; 0, 0, 1]) ?_ fun p hp => ?_
      · refine (continuous_matrix fun i j => ?_).continuousOn
        fin_cases i <;> fin_cases j <;> simp <;> fun_prop
      · exact congrFun (Set.indicator_of_mem (hU.le hp.1) _) p.2
    · rw [turningFrame, Set.indicator_of_mem (hU.le hx)]
      refine Eq.trans ?_ (TubeMap.spaceJacobian_indicator_fst (TubeMap.id onePoint).isOpen hx).symm
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · rw [turningFrame, Set.indicator_of_mem (hU.le hx), Matrix.det_fin_three]
      simp
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    · rw [turningFrame, Set.indicator_of_mem (hU.le hx)]
      change _ = !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
      simp
  exact ⟨⟨(𝟙 onePoint, ContinuousMap.const _ halfTurn, turningFrame), hf⟩, rfl, fun _ => rfl⟩

/-- A picture reaches its rotation through every value between: if the tube is straight at a point
and the rotation there is the half turn, at some time the first vector of the frame is orthogonal
to the first axis. -/
theorem exists_frame_quarter_turn {J K : PictureCell} (f : J ⟶ K) {x : SpacePoint J.cell.dim}
    (hx : x ∈ (Picture.tube f).U) (h₀ : spaceJacobian (Picture.tube f).ψ x = 1)
    (h₁ : Picture.rot f x.2 = halfTurn) : ∃ t, Picture.frame f x t 0 0 = 0 := by
  have hc : Continuous fun t : unitInterval => f.frame x t 0 0 := by
    have h : Continuous fun t : unitInterval => f.frame x t :=
      f.continuousOn_frame.comp_continuous (f := fun t : unitInterval => (x, t))
        (continuous_const.prodMk continuous_id) fun t => ⟨hx, trivial⟩
    exact (continuous_apply_apply 0 0).comp h
  have h0 : f.frame x 0 0 0 = 1 := by rw [f.frame_zero x hx, h₀]; simp
  have h1 : f.frame x 1 0 0 = -1 := by
    rw [f.frame_one x hx, h₁]
    simp [rotationMatrix, halfTurn]
  exact mem_range_of_exists_le_of_exists_ge hc ⟨1, by rw [h1]; norm_num⟩
    ⟨0, by rw [h0]; norm_num⟩

/-- At each time the frames of a picture vary continuously along every path in its tube: an entry
of either sign at the two ends of the path vanishes on the way. -/
theorem exists_frame_eq_zero_between {J K : PictureCell} (f : J ⟶ K)
    (p : C(unitInterval, SpacePoint J.cell.dim)) (hp : ∀ s, p s ∈ (Picture.tube f).U)
    (t : unitInterval) (i j : Fin 3) (h₀ : Picture.frame f (p 0) t i j < 0)
    (h₁ : 0 < Picture.frame f (p 1) t i j) : ∃ s, Picture.frame f (p s) t i j = 0 := by
  have h : Continuous fun s => f.frame (p s) t :=
    f.continuousOn_frame.comp_continuous (f := fun s : unitInterval => (p s, t))
      (p.continuous.prodMk continuous_const) fun s => ⟨hp s, trivial⟩
  exact mem_range_of_exists_le_of_exists_ge ((continuous_apply_apply i j).comp h)
    ⟨0, h₀.le⟩ ⟨1, h₁.le⟩

/-- Strands do not stop inside the box: the lower half of the straight strand is no picture, as
its tube is not proper. -/
theorem no_picture_ending_midway :
    ¬ ∃ f : PictureCell.mk onePoint ⟶ PictureCell.mk onePoint,
      (Picture.tube f).param = OrderHom.id ∧
      (Picture.tube f).U = {x ∈ onePoint.tubeSpace | x.1 2 < -2} ∧
      ∀ x ∈ (Picture.tube f).U, (Picture.tube f).ψ x = x.1 := by
  rintro ⟨f, ho, hU, hψ⟩
  let γ : ℝ → SpacePoint onePoint.dim := fun s => (![0, 0, s], ExtSimplex.vertex 0)
  have hγ : Continuous γ := by fun_prop
  have hmem : ∀ s, -3 < s → s < -1 → γ s ∈ onePoint.tubeSpace := by
    intro s hs hs'
    refine ⟨fun i => ?_, ?_, ?_⟩
    · change 4 * (((0 : Fin (onePoint.len i + 1)) : ℕ) : ℝ) - 3 < (γ s).1 i ∧
        (γ s).1 i < 4 * (((Fin.last (onePoint.len i) : Fin _) : ℕ) : ℝ) - 1
      rw [Fin.val_zero, Fin.val_last, show onePoint.len = ![1, 1, 0] from rfl]
      fin_cases i <;> norm_num [γ]
      exact ⟨hs, hs'⟩
    · rintro ⟨j, hj⟩
      exact HigherTangle.not_zero_mem_standardIntervals j (ExtSimplex.vertex 0) hj
    · rintro ⟨j, hj⟩
      exact HigherTangle.not_zero_mem_standardIntervals j (ExtSimplex.vertex 0) hj
  let L := γ '' Set.Icc (-5 / 2) (-3 / 2)
  have hLc : IsCompact L := isCompact_Icc.image hγ
  have hLT : L ⊆ onePoint.tubeSpace := by
    rintro _ ⟨s, ⟨h₁, h₂⟩, rfl⟩
    exact hmem s (by linarith) (by linarith)
  have hc := (f.tube.proper L (fun x hx => (hLT hx).1) hLc L hLT hLc).isClosed
  have hmid : γ (-2) ∈ closure (γ '' Set.Ico (-5 / 2) (-2)) := by
    refine image_closure_subset_closure_image hγ ⟨-2, ?_, rfl⟩
    rw [closure_Ico (by norm_num)]
    norm_num
  have hsub : γ '' Set.Ico (-5 / 2) (-2) ⊆
      {x ∈ f.tube.U | x ∈ L ∧ (f.tube.ψ x, ExtSimplex.map f.tube.param x.2) ∈ L} := by
    rintro _ ⟨s, ⟨h₁, h₂⟩, rfl⟩
    have hs : γ s ∈ f.tube.U := hU.symm ▸ ⟨hmem s (by linarith) (by linarith), by simpa [γ]⟩
    have hL : γ s ∈ L := ⟨s, ⟨h₁, by linarith⟩, rfl⟩
    exact ⟨hs, hL, by rw [hψ _ hs, ho, OrderHom.id_coe, ExtSimplex.map_id]; exact hL⟩
  have h := (closure_minimal hsub hc hmid).1
  rw [hU] at h
  simp [γ] at h

/-- The pictures form a fibred category over the simplices of parameters: a family of pictures
restricts, uniquely, along every map of simplices.  So the arrows over a simplex are the simplices
of the spaces of pictures. -/
theorem isFibered_pictureParam : pictureParam.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun J R f => ?_
  refine ⟨PictureCell.mk (J.cell.restrictParam f.toOrderHom), restrictPicture J.cell f.toOrderHom,
    ?_⟩
  have hl : pictureParam.IsHomLift f (restrictPicture J.cell f.toOrderHom) :=
    IsHomLift.map _ (restrictPicture J.cell f.toOrderHom)
  refine { universal_property' := ?_ }
  intro K g f' _
  obtain ⟨χ, ⟨h, hr⟩, hu⟩ := exists_unique_factor_restrictPicture f' g.toOrderHom
    (congrArg SimplexCategory.Hom.toOrderHom
      (IsHomLift.eq_of_isHomLift pictureParam (g ≫ f) f')).symm
  refine ⟨χ, ⟨IsHomLift.of_fac pictureParam g χ rfl rfl ?_, h⟩, fun χ' hχ' => hu χ' ⟨hχ'.2, ?_⟩⟩
  · simp only [eqToHom_refl, Category.id_comp]
    exact SimplexCategory.Hom.ext _ _ hr.symm
  · have h' : pictureParam.IsHomLift g χ' := hχ'.1
    exact (congrArg SimplexCategory.Hom.toOrderHom
      (@IsHomLift.eq_of_isHomLift _ _ _ _ pictureParam _ _ g χ' h')).symm

/-- The pictures are the semidirect product of the framed ones with the rotations: a picture is a
turning of the frame over the identity tube, an automorphism with the same rotations, followed by
exactly one framed picture. -/
theorem exists_unique_framed_factor {J K : FramedPictureCell}
    (f : FramedPictureCell.incl.obj J ⟶ FramedPictureCell.incl.obj K) :
    ∃ r : FramedPictureCell.incl.obj J ≅ FramedPictureCell.incl.obj J,
      r.hom.tube = 𝟙 J.cell ∧ r.hom.rot = f.rot ∧
        ∃! g : J ⟶ K, r.hom ≫ FramedPictureCell.incl.map g = f := by
  obtain ⟨r, hr, hrot⟩ := Ribbon.exists_rotationIso (FramedPictureCell.incl.obj J) f.rot
  exact ⟨r, hr, hrot, Ribbon.existsUnique_framed_factorisation r hr f hrot.symm⟩

/-- Every family of rotations occurs over the identity tube, on an invertible picture: turning
the frame is an automorphism. -/
theorem exists_iso_rot (J : PictureCell) (γ : C(ExtSimplex J.cell.dim, Matrix.rotationGroup 3)) :
    ∃ r : J ≅ J, Picture.forget.map r.hom = 𝟙 J.cell ∧ Picture.rot r.hom = γ :=
  Ribbon.exists_rotationIso J γ

/-- Not every picture is framed: the inclusion of the framed pictures is not full. -/
theorem not_full_incl : ¬ FramedPictureCell.incl.Full := fun h => by
  obtain ⟨f, hf, hr⟩ := exists_iso_rot (PictureCell.mk onePoint) (ContinuousMap.const _ halfTurn)
  obtain ⟨g, hg⟩ := h.map_surjective (X := FramedPictureCell.mk onePoint)
    (Y := FramedPictureCell.mk onePoint) f.hom
  have h1 : Picture.rot f.hom = 1 := hg ▸ g.2
  have h2 : halfTurn = 1 :=
    congrArg (fun c : C(ExtSimplex onePoint.dim, Matrix.rotationGroup 3) => c (ExtSimplex.vertex 0))
      (hr.symm.trans h1)
  have h3 : (-1 : ℝ) = 1 := congrArg (fun g => rotationMatrix g 0 0) h2
  norm_num at h3

/-- The cup is a framed picture: over the lower interval of heights it has two sheets, whose
normal planes have opposite orientations, and over the upper interval it has none. -/
theorem exists_framed_cup : ∃ f : PictureCell.mk cupCell ⟶ PictureCell.mk (square 0),
    Picture.rot f = 1 ∧
    (∃ x ∈ (Picture.tube f).U, ∃ y ∈ (Picture.tube f).U, x.1 2 = -2 ∧ y.1 2 = -2 ∧
      0 < spaceJacobian (Picture.tube f).ψ x 0 0 * spaceJacobian (Picture.tube f).ψ x 1 1 ∧
      spaceJacobian (Picture.tube f).ψ y 0 0 * spaceJacobian (Picture.tube f).ψ y 1 1 < 0) ∧
    ∀ x ∈ (Picture.tube f).U, x.1 2 < 1 := by
  refine ⟨cupPicture.1, cupPicture.2, ?_, fun x hx => ?_⟩
  · have hmem : ∀ a : ℝ, a ^ 2 = 1 / 2 →
        ((![a, 0, -2], ExtSimplex.vertex 0) : SpacePoint cupCell.dim) ∈ cupSet := fun a ha => by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · change (-3 : ℝ) < -2
        norm_num
      · change (-2 : ℝ) < 3
        norm_num
      · change |100 * (a ^ 2 + (-2) / 4)| < 1
        norm_num [ha]
      · change |100 * (0 : ℝ)| < 1
        norm_num
    have hs : (Real.sqrt (1 / 2)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hp : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.2 (by norm_num)
    refine ⟨_, hmem _ hs, _, hmem (-Real.sqrt (1 / 2)) (by rw [neg_sq, hs]), by simp, by simp,
      ?_, ?_⟩
    · change 0 < spaceJacobian (cupSet.indicator cupMap) _ 0 0 * _
      erw [spaceJacobian_cup (hmem _ hs)]
      simp [cupFrame]
    · change spaceJacobian (cupSet.indicator cupMap) _ 0 0 * _ < 0
      erw [spaceJacobian_cup (hmem (-Real.sqrt (1 / 2)) (by rw [neg_sq, hs]))]
      simp [cupFrame]
  · obtain ⟨-, hu, -⟩ := (hx : x ∈ cupSet)
    nlinarith [(abs_lt.1 hu).2, sq_nonneg (x.1 0)]

/-- Strands may rest: at the turning point of the cup the height stands still, so the derivative of
the tube, from which the homotopy of frames starts, is singular. -/
theorem exists_resting_strand :
    ∃ (J K : Cell) (f : Picture J K), ∃ x ∈ f.tube.U, (spaceJacobian f.tube.ψ x).det = 0 := by
  have hx : ((![0, 0, 0], ExtSimplex.vertex 0) : SpacePoint cupCell.dim) ∈ cupSet := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · change (-3 : ℝ) < 0
      norm_num
    · change (0 : ℝ) < 3
      norm_num
    · change |100 * ((0 : ℝ) ^ 2 + 0 / 4)| < 1
      norm_num
    · change |100 * (0 : ℝ)| < 1
      norm_num
  refine ⟨cupCell, square 0, cupPicture.1, _, hx, ?_⟩
  change (spaceJacobian (cupSet.indicator cupMap) _).det = 0
  rw [spaceJacobian_cup hx, Matrix.det_fin_three]
  simp [cupFrame]

/-- Every gap between two intervals of a cell is open at every parameter, and so a cell has room
for strands exactly when it has a gap in both of the first two directions. -/
theorem tubeSpace_nonempty_iff (J : Cell) (s : ExtSimplex J.dim) :
    (∃ y, (y, s) ∈ J.tubeSpace) ↔ 0 < J.len 0 ∧ 0 < J.len 1 := by
  have key : ∀ i, 0 < J.len i → ∃ y, (J.I i).a 0 s < y ∧ y < (J.I i).b (Fin.last _) s ∧
      ∀ j, ¬ ((J.I i).a j s ≤ y ∧ y ≤ (J.I i).b j s) := by
    intro i hi
    have hlt : (0 : Fin (J.len i + 1)) < ⟨1, by omega⟩ := Fin.mk_lt_mk.2 one_pos
    obtain ⟨y, h₁, h₂⟩ := exists_between (J.separated i hlt s)
    refine ⟨y, ((J.I i).lt 0 s).trans h₁,
      h₂.trans ((((J.I i).lt _ s)).trans_le ((J.I i).b_mono _ _ (Fin.le_last _) s)), ?_⟩
    rintro j ⟨ha, hb⟩
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · rw [show j = 0 from Fin.ext h0] at hb
      linarith
    · linarith [(J.I i).a_mono ⟨1, by omega⟩ j (Fin.mk_le_of_le_val h0) s]
  constructor
  · rintro ⟨y, hy, h0, h1⟩
    constructor <;> refine Nat.pos_of_ne_zero fun h => ?_
    · exact h0 ⟨0, (hy 0).1.le, (hy 0).2.le.trans_eq
        (congrArg (fun j => (J.I 0).b j s) (Fin.ext (h : _)))⟩
    · exact h1 ⟨0, (hy 1).1.le, (hy 1).2.le.trans_eq
        (congrArg (fun j => (J.I 1).b j s) (Fin.ext (h : _)))⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨u, hu, hu', hu''⟩ := key 0 h0
    obtain ⟨v, hv, hv', hv''⟩ := key 1 h1
    refine ⟨![u, v, ((J.I 2).a 0 s + (J.I 2).b 0 s) / 2], fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · exact ⟨hu, hu'⟩
      · exact ⟨hv, hv'⟩
      · have := (J.I 2).lt 0 s
        have := (J.I 2).b_mono 0 (Fin.last _) (Fin.zero_le _) s
        exact ⟨by dsimp; linarith, by dsimp; linarith⟩
    · rintro ⟨j, hj⟩
      exact hu'' j hj
    · rintro ⟨j, hj⟩
      exact hv'' j hj

/-- Without the separation there might be no gap: two intervals that meet fill the range between
their outer ends, so no strand runs between them. -/
theorem no_gap_of_overlap {l : ℕ} (I : IntSimplex 1 l) (s : ExtSimplex l)
    (h : I.a (Fin.last _) s ≤ I.b 0 s) (y : ℝ) (hy : I.a 0 s < y) (hy' : y < I.b (Fin.last _) s) :
    ∃ j, I.a j s ≤ y ∧ y ≤ I.b j s := by
  rcases le_total y (I.b 0 s) with h' | h'
  · exact ⟨0, hy.le, h'⟩
  · exact ⟨Fin.last _, h.trans h', hy'.le⟩

/-- Any two cells over the point with as many intervals are the ends of a cell over the segment,
so the space of cells with given numbers of intervals is connected. -/
theorem exists_cell_joining (len : Fin 3 → ℕ) (I₀ I₁ : ∀ i, IntSimplex (len i) 0)
    (h₀ : ∀ i, IsSeparatedFamily (I₀ i)) (h₁ : ∀ i, IsSeparatedFamily (I₁ i)) :
    ∃ J : Cell, J.restrictParam (OrderHom.const (Fin 1) (0 : Fin (J.dim + 1))) = ⟨0, len, I₀, h₀⟩ ∧
      J.restrictParam (OrderHom.const (Fin 1) (Fin.last J.dim)) = ⟨0, len, I₁, h₁⟩ := by
  refine ⟨⟨1, len, fun i => IntSimplex.segment (I₀ i) (I₁ i), fun i j j' hj s =>
    lerp_lt_lerp (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      (h₀ i j j' hj _) (h₁ i j j' hj _)⟩, ?_, ?_⟩
  · exact congrArg (Sigma.mk 0) (congrArg (Sigma.mk len) (Subtype.ext
      (funext fun i => IntSimplex.segment_spatial_zero (I₀ i) (I₁ i))))
  · exact congrArg (Sigma.mk 0) (congrArg (Sigma.mk len) (Subtype.ext
      (funext fun i => IntSimplex.segment_spatial_one (I₀ i) (I₁ i))))

/-- The turn about the last axis by an angle. -/
noncomputable def axisTurn (θ : ℝ) : Matrix.rotationGroup 3 :=
  ⟨⟨!![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    have h := Real.sin_sq_add_cos_sq θ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> linarith⟩, by
    change (!![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) ℝ).det = 1
    simp [Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq θ]⟩

/-- The turns about the last axis depend continuously on the angle. -/
theorem continuous_axisTurn : Continuous axisTurn := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_matrix fun i j => ?_) _) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- Homotopies of pictures are pictures in families: over the segment of parameters one picture
into the cell of one point, on the whole strand, runs from the straight strand with its frame at
rest to the straight strand with its frame half turned. -/
theorem exists_family_halfTurn :
    ∃ f : PictureCell.mk (onePoint.restrictParam (OrderHom.const (Fin 2) 0)) ⟶
        PictureCell.mk onePoint,
      (Picture.tube f).U = (onePoint.restrictParam (OrderHom.const (Fin 2) 0)).tubeSpace ∧
        Picture.rot f (ExtSimplex.vertex 0) = 1 ∧
        Picture.rot f (ExtSimplex.vertex 1) = halfTurn := by
  let γ : C(ExtSimplex 1, Matrix.rotationGroup 3) :=
    ⟨fun s => axisTurn (Real.pi * s.1 1), continuous_axisTurn.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩
  obtain ⟨r, hr, hrot⟩ := exists_iso_rot
    (PictureCell.mk (onePoint.restrictParam (OrderHom.const (Fin 2) 0))) γ
  have hr' : Picture.tube r.hom = 𝟙 _ := hr
  have hrotf : ∀ s, Picture.rot (r.hom ≫ restrictPicture onePoint (OrderHom.const (Fin 2) 0)) s =
      γ s := fun s => (one_mul (Picture.rot r.hom s)).trans (congrArg (· s) hrot)
  refine ⟨r.hom ≫ restrictPicture onePoint (OrderHom.const (Fin 2) 0), ?_, ?_, ?_⟩
  · ext x
    refine ⟨fun h => (TubeMap.id_U _).le
      ((congrArg (fun t : TubeMap _ _ => x ∈ t.U) hr').mp h.1), fun h => ⟨?_, ?_⟩⟩
    · rw [hr']
      exact (TubeMap.id_U _).ge h
    · rw [restrictPicture_U]
      exact (Picture.tube r.hom).mapsTo x (by rw [hr']; exact (TubeMap.id_U _).ge h)
  · refine (hrotf _).trans (Subtype.ext (Subtype.ext ?_))
    have h : (ExtSimplex.vertex (0 : Fin 2)).1 1 = 0 := by
      change (Pi.single 0 1 : Fin 2 → ℝ) 1 = 0
      exact Pi.single_eq_of_ne (by decide) 1
    change (axisTurn (Real.pi * (ExtSimplex.vertex (0 : Fin 2)).1 1)).1.1 = _
    rw [h, mul_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisTurn]
  · refine (hrotf _).trans (Subtype.ext (Subtype.ext ?_))
    have h : (ExtSimplex.vertex (1 : Fin 2)).1 1 = 1 := by
      change (Pi.single 1 1 : Fin 2 → ℝ) 1 = 1
      exact Pi.single_eq_same 1 1
    change (axisTurn (Real.pi * (ExtSimplex.vertex (1 : Fin 2)).1 1)).1.1 = _
    rw [h, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisTurn, halfTurn]

end HigherFusion.Picture.Sanity
