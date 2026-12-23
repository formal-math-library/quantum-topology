import Canon.HigherFusion.Ribbon.Category
import Canon.HigherFusion.Ribbon.Proofs.RotationPictures

/-!
# Paths of frames as pictures

A family over an extended simplex of paths of matrices of positive determinant from the identity
to rotations is a picture from every cell over that simplex to itself, with the identity tube.
Composition of these pictures is pointwise multiplication, and they commute strictly with the
operators of cells.  Every picture is the picture of some path followed by a framed picture.

## Main definitions

* `HigherFusion.FramePath l`: the families of paths.
* `HigherFusion.FramePath.picture`: their pictures.

## Main results

* `HigherFusion.FramePath.toPicture_comp_picture`: the naturality in operators.
* `HigherFusion.FramePath.existsUnique_factorisation`
-/

open scoped Matrix

open CategoryTheory HigherBord

noncomputable section

namespace HigherFusion

/-- A family over an extended simplex of paths of matrices of positive determinant from the
identity to rotations. -/
@[ext]
structure FramePath (l : ℕ) where
  /-- The rotations at the ends. -/
  rot : C(ExtSimplex l, Matrix.rotationGroup 3)
  /-- The matrices. -/
  frame : C(ExtSimplex l × unitInterval, Matrix (Fin 3) (Fin 3) ℝ)
  /-- The paths start at the identity. -/
  frame_zero : ∀ s, frame (s, 0) = 1
  /-- They end at the rotations. -/
  frame_one : ∀ s, frame (s, 1) = rotationMatrix (rot s)
  /-- The determinants are positive. -/
  det_pos : ∀ s t, 0 < (frame (s, t)).det

namespace FramePath

variable {l m : ℕ}

/-- The picture of a family of paths over the parameters of a cell. -/
def picture {J : Cell} (p : FramePath J.dim) : PictureCell.mk J ⟶ PictureCell.mk J :=
  Ribbon.rotationPicture J p.rot p.frame p.frame_zero p.frame_one p.det_pos

/-- The matrices of the picture on the strand region. -/
theorem picture_frame_of_mem {J : Cell} (p : FramePath J.dim) {x : SpacePoint J.dim}
    (hx : x ∈ J.tubeSpace) (t : unitInterval) :
    (picture p).frame x t = p.frame (x.2, t) :=
  congrFun (Set.indicator_of_mem hx fun (y : SpacePoint J.dim) t => p.frame (y.2, t)) t

/-- The product of two families of paths. -/
instance : Mul (FramePath l) where
  mul p q :=
    { rot := p.rot * q.rot
      frame := p.frame * q.frame
      frame_zero := fun s => by
        change p.frame (s, 0) * q.frame (s, 0) = 1
        rw [p.frame_zero, q.frame_zero, one_mul]
      frame_one := fun s => by
        change p.frame (s, 1) * q.frame (s, 1) = _
        rw [p.frame_one, q.frame_one]
        rfl
      det_pos := fun s t => by
        change 0 < (p.frame (s, t) * q.frame (s, t)).det
        rw [Matrix.det_mul]
        exact mul_pos (p.det_pos s t) (q.det_pos s t) }

/-- The constant family at the identity. -/
instance : One (FramePath l) where
  one :=
    { rot := 1
      frame := 1
      frame_zero := fun _ => rfl
      frame_one := fun _ => rfl
      det_pos := fun _ _ => by simp }

/-- Pullback along an operator of simplices. -/
def comap (f : Fin (m + 1) →o Fin (l + 1)) (p : FramePath l) : FramePath m where
  rot := p.rot.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map _⟩
  frame := p.frame.comp ⟨fun y => (ExtSimplex.map f y.1, y.2),
    ((ExtSimplex.continuous_map _).comp' continuous_fst).prodMk continuous_snd⟩
  frame_zero _ := p.frame_zero _
  frame_one _ := p.frame_one _
  det_pos _ _ := p.det_pos _ _

variable {J K : Cell}

/-- The picture of the constant family is the identity. -/
theorem picture_one : picture (J := J) 1 = 𝟙 (PictureCell.mk J) :=
  Picture.ext rfl rfl rfl

/-- Composition is multiplication. -/
theorem picture_comp (p q : FramePath J.dim) :
    picture p ≫ picture q = picture (q * p) := by
  have ht : (picture p ≫ picture q).tube = 𝟙 J := Category.id_comp _
  refine Picture.ext ht (ContinuousMap.ext fun s => ?_) (funext fun x => funext fun t => ?_)
  · change q.rot (ExtSimplex.map OrderHom.id s) * p.rot s = (q * p).rot s
    rw [OrderHom.id_coe, ExtSimplex.map_id]
    rfl
  · by_cases hx : x ∈ J.tubeSpace
    · have hx' : x ∈ (picture p ≫ picture q).tube.U := by
        rw [ht]
        exact (TubeMap.id_U J).symm.le hx
      refine (Picture.compFrame_of_mem _ _ hx' t).trans ?_
      have e : (picture p).tube.toTarget x = x :=
        Prod.ext (TubeMap.id_ψ _ hx) (ExtSimplex.map_id x.2)
      rw [e, picture_frame_of_mem p hx, picture_frame_of_mem q hx, picture_frame_of_mem _ hx]
      rfl
    · refine (Picture.frame_eq_zero _ x ?_ t).trans
        ((picture (q * p)).frame_eq_zero x ?_ t).symm
      · rw [ht]
        exact fun h => hx ((TubeMap.id_U J).le h)
      · exact fun h => hx ((TubeMap.id_U J).le h)

/-- Operators of cells carry the picture of a pulled back family to that of the family. -/
theorem toPicture_comp_picture {J K : BoxCell} (u : J ⟶ K) (p : FramePath K.cell.dim) :
    BoxCell.toPicture.map u ≫ picture p =
      picture (p.comap u.1.1) ≫ BoxCell.toPicture.map u := by
  let e := CellOperator.picture (J := J.cell) (K := K.cell) u
  have ht : (BoxCell.toPicture.map u ≫ picture p).tube = e.tube := Category.comp_id _
  have ht' : (picture (p.comap u.1.1) ≫ BoxCell.toPicture.map u).tube = e.tube :=
    Category.id_comp _
  refine Picture.ext (ht.trans ht'.symm) (ContinuousMap.ext fun s => ?_)
    (funext fun x => funext fun t => ?_)
  · change p.rot (ExtSimplex.map u.1.1 s) * 1 = 1 * p.rot (ExtSimplex.map u.1.1 s)
    rw [one_mul, mul_one]
  · by_cases hx : x ∈ e.tube.U
    · have h₁ : x ∈ (BoxCell.toPicture.map u ≫ picture p).tube.U := ht.symm ▸ hx
      have h₂ : x ∈ (picture (p.comap u.1.1) ≫ BoxCell.toPicture.map u).tube.U := ht'.symm ▸ hx
      refine (Picture.compFrame_of_mem _ _ h₁ t).trans ?_
      refine Eq.trans ?_ (Picture.compFrame_of_mem _ _ h₂ t).symm
      have e₂ : (picture (p.comap u.1.1)).tube.toTarget x = x :=
        Prod.ext (TubeMap.id_ψ _ (e.tube.subset hx)) (ExtSimplex.map_id x.2)
      have e₁ : e.frame x t = 1 := congrFun (Set.indicator_of_mem hx _) t
      change (picture p).frame (e.tube.toTarget x) t * e.frame x t =
        e.frame ((picture (p.comap u.1.1)).tube.toTarget x) t * (picture (p.comap u.1.1)).frame x t
      rw [e₂, e₁, mul_one, one_mul]
      exact (picture_frame_of_mem (J := K.cell) p (e.tube.mapsTo x hx) t).trans
        (picture_frame_of_mem (J := J.cell) (p.comap u.1.1) (e.tube.subset hx) t).symm
    · exact (Picture.frame_eq_zero _ x (ht.symm ▸ hx) t).trans
        (Picture.frame_eq_zero _ x (ht'.symm ▸ hx) t).symm

/-- The pointwise inverse of a family of paths. -/
instance : Inv (FramePath l) where
  inv p :=
    { rot := p.rot⁻¹
      frame := ⟨fun y => (p.frame y)⁻¹, continuous_iff_continuousAt.2 fun y =>
        (continuousAt_matrix_inv (p.frame y) (by
          simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (p.det_pos y.1 y.2).ne')).comp
          p.frame.continuous.continuousAt⟩
      frame_zero := fun s => by
        change (p.frame (s, 0))⁻¹ = 1
        rw [p.frame_zero, inv_one]
      frame_one := fun s => by
        change (p.frame (s, 1))⁻¹ = _
        rw [p.frame_one]
        refine Matrix.inv_eq_left_inv ?_
        change rotationMatrix ((p.rot s)⁻¹ * p.rot s) = 1
        rw [inv_mul_cancel]
        rfl
      det_pos := fun s t => by
        change 0 < ((p.frame (s, t))⁻¹).det
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact inv_pos.2 (p.det_pos s t) }

/-- A family and its inverse. -/
theorem mul_inv_self (p : FramePath l) : p * p⁻¹ = 1 :=
  FramePath.ext (mul_inv_cancel p.rot) (ContinuousMap.ext fun y =>
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (p.det_pos y.1 y.2).ne'))

/-- The inverse and the family. -/
theorem inv_mul_self (p : FramePath l) : p⁻¹ * p = 1 :=
  FramePath.ext (inv_mul_cancel p.rot) (ContinuousMap.ext fun y =>
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (p.det_pos y.1 y.2).ne'))

/-- For a family of paths with the rotations of a picture, the picture is that of the family
followed by exactly one framed picture. -/
theorem existsUnique_factorisation {J K : FramedPictureCell} (p : FramePath J.cell.dim)
    (f : FramedPictureCell.incl.obj J ⟶ FramedPictureCell.incl.obj K) (h : f.rot = p.rot) :
    ∃! g : J ⟶ K, picture p ≫ FramedPictureCell.incl.map g = f := by
  exact Ribbon.existsUnique_framed_factorisation
    ⟨picture p, picture p⁻¹,
      (picture_comp (J := J.cell) p p⁻¹).trans
        ((congrArg picture p.inv_mul_self).trans picture_one),
      (picture_comp (J := J.cell) p⁻¹ p).trans
        ((congrArg picture p.mul_inv_self).trans picture_one)⟩
    rfl f h

/-- The picture of a family of loops is a framed picture. -/
def loopPicture {J : FramedPictureCell} (p : FramePath J.cell.dim) (h : p.rot = 1) : J ⟶ J :=
  ⟨picture p, h⟩

end FramePath

end HigherFusion

end
