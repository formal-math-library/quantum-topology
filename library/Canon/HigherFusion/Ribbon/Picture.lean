import Canon.HigherFusion.Ribbon.Tube
import Canon.Topology.RotationGroup
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UnitInterval

/-!
# Pictures: framed tubes read in a rotated frame

A framing of a tube in the sense of Lurie, for the frame of the ambient `ℝ³` rotated by `γ`, is a
homotopy from the derivative of the tube map to the constant matrix `γ`, through matrices of
positive determinant after time zero.  The rotations are families over the simplex of parameters,
so that a picture is a morphism of cells with a simplex of the simplicial group `SO(3)` under it;
composition multiplies the rotations and, pointwise, the homotopies.  This is the semidirect
product of the framed pictures, those with the rotation `1`, with the rotation group: changing the
rotation changes the ambient frame, as in the action of `O(3)` on higher categories with adjoints.

## Main definitions

* `HigherFusion.PictureCell`: the cells as objects of the category of pictures.
* `HigherFusion.Picture J K`: the pictures from `J` to `K`.
* The category of pictures, an instance of `CategoryTheory.Category` on `PictureCell`.
* `HigherFusion.Picture.forget`: the functor to oriented tubes.
* `HigherFusion.FramedPictureCell`: the subcategory of pictures with the rotation `1`, and
  `HigherFusion.FramedPictureCell.incl` its inclusion.
-/

open scoped Matrix

open CategoryTheory HigherBord

namespace HigherFusion

/-- The matrix of a rotation of `ℝ³`. -/
def rotationMatrix (g : Matrix.rotationGroup 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((g : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)

/-- The conditions on a framing `frame` of a tube for the rotations `rot`: zero outside the set of
the tube, continuous on it, the derivative of the tube map at time zero, of positive determinant
after time zero and the rotation at time one. -/
def IsFraming {J K : Cell} (tube : J ⟶ K) (rot : C(ExtSimplex J.dim, Matrix.rotationGroup 3))
    (frame : SpacePoint J.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∀ x ∉ tube.U, ∀ t, frame x t = 0) ∧
  ContinuousOn (fun p : SpacePoint J.dim × unitInterval => frame p.1 p.2)
    (tube.U ×ˢ Set.univ) ∧
  (∀ x ∈ tube.U, frame x 0 = spaceJacobian tube.ψ x) ∧
  (∀ x ∈ tube.U, ∀ t, 0 < t → 0 < (frame x t).det) ∧
  ∀ x ∈ tube.U, frame x 1 = rotationMatrix (rot x.2)

/-- A picture from the cell `J` to the cell `K`: a tube, a continuous family of rotations of `ℝ³`
over the simplex of parameters, and a framing of the tube for the frame so rotated, subject to
`HigherFusion.IsFraming`.  With the rotation `1` it is a map of solidly framed regions: the
homotopy carries the derivative of the tube to the standard frame. -/
def Picture (J K : Cell) : Type :=
  {d : (J ⟶ K) × C(ExtSimplex J.dim, Matrix.rotationGroup 3) ×
    (SpacePoint J.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) //
      IsFraming d.1 d.2.1 d.2.2}

namespace Picture

variable {J K N : Cell}

/-- The tube of a picture. -/
abbrev tube (f : Picture J K) : J ⟶ K := f.1.1

/-- The rotations of a picture. -/
abbrev rot (f : Picture J K) : C(ExtSimplex J.dim, Matrix.rotationGroup 3) := f.1.2.1

/-- The homotopy of frames of a picture. -/
abbrev frame (f : Picture J K) :
    SpacePoint J.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ := f.1.2.2

/-- The matrices of a picture are zero outside the set of its tube. -/
theorem frame_eq_zero (f : Picture J K) : ∀ x ∉ f.tube.U, ∀ t, f.frame x t = 0 := f.2.1

/-- The matrices of a picture are continuous on the set of its tube. -/
theorem continuousOn_frame (f : Picture J K) :
    ContinuousOn (fun p : SpacePoint J.dim × unitInterval => f.frame p.1 p.2)
      (f.tube.U ×ˢ Set.univ) :=
  f.2.2.1

/-- At time zero the matrices are the derivative of the tube map. -/
theorem frame_zero (f : Picture J K) :
    ∀ x ∈ f.tube.U, f.frame x 0 = spaceJacobian f.tube.ψ x :=
  f.2.2.2.1

/-- After time zero the determinants are positive. -/
theorem det_frame_pos (f : Picture J K) :
    ∀ x ∈ f.tube.U, ∀ t, 0 < t → 0 < (f.frame x t).det :=
  f.2.2.2.2.1

/-- At time one the matrices are the rotations. -/
theorem frame_one (f : Picture J K) :
    ∀ x ∈ f.tube.U, f.frame x 1 = rotationMatrix (f.rot x.2) :=
  f.2.2.2.2.2

/-- Two pictures with the same tube, rotations and homotopy are equal. -/
@[ext]
theorem ext {f g : Picture J K} (ht : f.tube = g.tube) (hr : f.rot = g.rot)
    (hf : f.frame = g.frame) : f = g :=
  Subtype.ext (Prod.ext ht (Prod.ext hr hf))

/-- The matrices of a composite: on the set of the composite tube the product of the matrices of
the second picture at the image point with those of the first. -/
noncomputable def compFrame (f : Picture J K) (g : Picture K N) :
    SpacePoint J.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  (TubeMap.compSet f.tube g.tube).indicator fun x t =>
    g.frame (f.tube.toTarget x) t * f.frame x t

/-- On the set of the composite the matrices are the products. -/
theorem compFrame_of_mem (f : Picture J K) (g : Picture K N) {x : SpacePoint J.dim}
    (hx : x ∈ TubeMap.compSet f.tube g.tube) (t : unitInterval) :
    compFrame f g x t = g.frame (f.tube.toTarget x) t * f.frame x t :=
  congrFun (Set.indicator_of_mem hx _) t

/-- The rotations of a composite: the products. -/
def compRot (f : Picture J K) (g : Picture K N) :
    C(ExtSimplex J.dim, Matrix.rotationGroup 3) :=
  ⟨fun s => g.rot (ExtSimplex.map f.tube.param s) * f.rot s,
    (g.rot.continuous.comp' (ExtSimplex.continuous_map _)).mul f.rot.continuous⟩

/-- The pointwise products of the homotopies frame the composite tube for the products of the
rotations. -/
theorem isFraming_comp (f : Picture J K) (g : Picture K N) :
    IsFraming (f.tube ≫ g.tube) (compRot f g) (compFrame f g) := by
  dsimp only [IsFraming]
  refine ⟨fun _ hx t => congrFun (Set.indicator_of_notMem hx _) t, ?_,
    fun x hx => ?_, fun x hx t ht => ?_, fun x hx => ?_⟩
  · refine ContinuousOn.congr (f := fun p : SpacePoint J.dim × unitInterval =>
      g.frame (f.tube.toTarget p.1) p.2 * f.frame p.1 p.2) ?_
      fun p hp => compFrame_of_mem f g hp.1 p.2
    refine ContinuousOn.mul ?_ (f.continuousOn_frame.mono fun p hp => ⟨hp.1.1, hp.2⟩)
    exact g.continuousOn_frame.comp
      ((f.tube.continuousOn_toTarget.comp continuous_fst.continuousOn fun p hp => hp.1.1).prodMk
        continuous_snd.continuousOn) fun p hp => ⟨hp.1.2, hp.2⟩
  · rw [compFrame_of_mem f g hx, g.frame_zero _ hx.2, f.frame_zero _ hx.1]
    exact (TubeMap.spaceJacobian_compMap f.tube g.tube hx).symm
  · rw [compFrame_of_mem f g hx, Matrix.det_mul]
    exact mul_pos (g.det_frame_pos _ hx.2 t ht) (f.det_frame_pos _ hx.1 t ht)
  · rw [compFrame_of_mem f g hx, g.frame_one _ hx.2, f.frame_one _ hx.1]
    rfl

/-- The composite of two pictures: the composite tube, the product of the rotations and the
pointwise product of the homotopies of frames. -/
noncomputable def comp (f : Picture J K) (g : Picture K N) : Picture J N :=
  ⟨(f.tube ≫ g.tube, compRot f g, compFrame f g), isFraming_comp f g⟩

/-- The constant homotopy `1` frames the identity tube for the rotation `1`. -/
theorem isFraming_id (J : Cell) : IsFraming (𝟙 J) 1 (J.tubeSpace.indicator 1) := by
  dsimp only [IsFraming]
  refine ⟨fun x hx t => ?_, ?_, fun x hx => ?_, fun x hx t _ => ?_, fun x hx => ?_⟩
  · rw [Set.indicator_of_notMem fun h => hx ((TubeMap.id_U J).symm ▸ h)]
    rfl
  · exact (continuousOn_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ))).congr fun p hp =>
      congrFun (Set.indicator_of_mem ((TubeMap.id_U J).le hp.1) _) p.2
  · rw [Set.indicator_of_mem ((TubeMap.id_U J).le hx)]
    exact (TubeMap.spaceJacobian_indicator_fst (TubeMap.id J).isOpen hx).symm
  · rw [Set.indicator_of_mem ((TubeMap.id_U J).le hx)]
    simp
  · rw [Set.indicator_of_mem ((TubeMap.id_U J).le hx)]
    rfl

/-- The identity picture: the identity tube, the rotation `1` and the constant homotopy `1`. -/
noncomputable def id (J : Cell) : Picture J J :=
  ⟨(𝟙 J, 1, J.tubeSpace.indicator 1), isFraming_id J⟩

/-- The identity picture is a left unit of composition. -/
theorem id_comp (f : Picture J K) : (Picture.id J).comp f = f := by
  refine Picture.ext (Category.id_comp f.tube) ?_ (funext fun x => funext fun t => ?_)
  · refine ContinuousMap.ext fun s => ?_
    change f.rot (ExtSimplex.map OrderHom.id s) * 1 = f.rot s
    rw [OrderHom.id_coe, ExtSimplex.map_id, mul_one]
  · by_cases hx : x ∈ f.tube.U
    · have hx' : x ∈ ((Picture.id J).comp f).tube.U := by
        rw [show ((Picture.id J).comp f).tube = f.tube from Category.id_comp f.tube]
        exact hx
      refine (Picture.compFrame_of_mem _ f hx' t).trans ?_
      have hJ := f.tube.subset hx
      have e : (Picture.id J).tube.toTarget x = x :=
        Prod.ext (TubeMap.id_ψ _ hJ) (ExtSimplex.map_id x.2)
      change f.frame ((Picture.id J).tube.toTarget x) t *
        J.tubeSpace.indicator (1 : SpacePoint _ → unitInterval → Matrix _ _ ℝ) x t =
        f.frame x t
      rw [e, Set.indicator_of_mem hJ]
      exact mul_one _
    · refine (((Picture.id J).comp f).frame_eq_zero x ?_ t).trans
        (f.frame_eq_zero x hx t).symm
      rw [show ((Picture.id J).comp f).tube = f.tube from Category.id_comp f.tube]
      exact hx

/-- The identity picture is a right unit of composition. -/
theorem comp_id (f : Picture J K) : f.comp (Picture.id K) = f := by
  refine Picture.ext (Category.comp_id f.tube) ?_ (funext fun x => funext fun t => ?_)
  · exact ContinuousMap.ext fun s => one_mul (f.rot s)
  · by_cases hx : x ∈ f.tube.U
    · have hx' : x ∈ (f.comp (Picture.id K)).tube.U := by
        rw [show (f.comp (Picture.id K)).tube = f.tube from Category.comp_id f.tube]
        exact hx
      refine (Picture.compFrame_of_mem f _ hx' t).trans ?_
      change K.tubeSpace.indicator (1 : SpacePoint _ → unitInterval → Matrix _ _ ℝ)
        (f.tube.toTarget x) t * f.frame x t = f.frame x t
      rw [Set.indicator_of_mem (s := K.tubeSpace) (a := f.tube.toTarget x)
        (f.tube.mapsTo x hx)]
      exact one_mul _
    · refine ((f.comp (Picture.id K)).frame_eq_zero x ?_ t).trans
        (f.frame_eq_zero x hx t).symm
      rw [show (f.comp (Picture.id K)).tube = f.tube from Category.comp_id f.tube]
      exact hx

/-- Composition of pictures is associative. -/
theorem comp_assoc {P : Cell} (f : Picture J K) (g : Picture K N) (h : Picture N P) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  have hT : ((f.comp g).comp h).tube = (f.comp (g.comp h)).tube :=
    Category.assoc f.tube g.tube h.tube
  refine Picture.ext hT ?_ (funext fun x => funext fun t => ?_)
  · refine ContinuousMap.ext fun s => ?_
    change h.rot (ExtSimplex.map (g.tube.param.comp f.tube.param) s) *
        (g.rot (ExtSimplex.map f.tube.param s) * f.rot s) =
      h.rot (ExtSimplex.map g.tube.param (ExtSimplex.map f.tube.param s)) *
        g.rot (ExtSimplex.map f.tube.param s) * f.rot s
    rw [OrderHom.comp_coe, ExtSimplex.map_comp, mul_assoc]
  · by_cases hx : x ∈ ((f.comp g).comp h).tube.U
    · have hx' : x ∈ TubeMap.compSet f.tube (g.comp h).tube := by
        change x ∈ (f.comp (g.comp h)).tube.U
        rw [← hT]
        exact hx
      have e : (f.comp g).tube.toTarget x = g.tube.toTarget (f.tube.toTarget x) :=
        Prod.ext (TubeMap.compMap_of_mem f.tube g.tube hx.1)
          (ExtSimplex.map_comp (f.tube.param : _ → _) (g.tube.param : _ → _) x.2)
      change Picture.compFrame (f.comp g) h x t = Picture.compFrame f (g.comp h) x t
      rw [Picture.compFrame_of_mem (f.comp g) h hx, Picture.compFrame_of_mem f (g.comp h) hx']
      change h.frame ((f.comp g).tube.toTarget x) t * Picture.compFrame f g x t =
        Picture.compFrame g h (f.tube.toTarget x) t * f.frame x t
      rw [e, Picture.compFrame_of_mem f g hx.1, Picture.compFrame_of_mem g h hx'.2,
        Matrix.mul_assoc]
    · refine (((f.comp g).comp h).frame_eq_zero x hx t).trans
        ((f.comp (g.comp h)).frame_eq_zero x ?_ t).symm
      rw [← hT]
      exact hx

end Picture

/-- A cell as an object of the category of pictures. -/
def PictureCell : Type :=
  Cell

/-- The cell of an object of the category `PictureCell`. -/
abbrev PictureCell.cell (J : PictureCell) : Cell := J

/-- A cell as an object of the category `PictureCell`. -/
abbrev PictureCell.mk (J : Cell) : PictureCell := J

/-- The category of cells and pictures.  A cell stands for a solidly framed stratified space, and
the framed pictures, those with the rotation `1`, are the maps of such spaces, with the arrows
reversed.  With their composition, and in families over simplices, the framed pictures form an
`∞`-category equivalent to the full subcategory on these spaces of `HigherFusion.framedBun`
(`HigherFusion.PictureCell.framed_equivalence_framedBun`).  This is a simplicial space made after
the `∞`-category of solidly framed stratified spaces of Ayala and Francis (Definitions 2.3 and
2.33): in degree `n` the constructible bundles over the `n`-simplex, with their isomorphisms, and
with a lift of the tangent functor, from exit paths to vector spaces and their injections, to the
vector spaces with an injection to `ℝ³`.  The map to it from `HigherFusion.solidManifolds` is a
levelwise weak equivalence (`HigherFusion.isWeakEquivalence_solidToBun`).  All pictures come from
the framed ones by turning the frames
(`HigherFusion.isEquivalence_framedToTurned_and_existsUnique`).

It is not proved that `framedBun` is equivalent to the `∞`-category of Ayala and Francis.  It
differs from it in three ways.

* Its bundles and isomorphisms are smooth, to all orders, on the blow-ups of the closures of the
  strata.  Conically smooth maps need only have a first derivative across a stratum, and be smooth
  off it.  We have no proof that this makes no difference, not even for a single wall.
* The blow-ups are part of its definition.  In the source they are a theorem.
* Its lifts of the tangent functor are strict.  Those of the source are coherent up to homotopy.

Convention: made after Def. 2.33, equivalence not proved; opposite (J ⟶ K: tube U ⊆ J to K); manifolds only boxes of separated intervals (less two directions' slabs), in families over simplices; smooth tubes proper on boxes, framing homotopies, degenerate only into third slabs; SO(3) turns frames 

The constructible bundles have manifolds with walls as fibres: manifolds of dimension three with
surfaces as the only other strata, or surfaces alone, as the spaces of all cells are.  These are
conically smooth stratified spaces
(`HigherFusion.WalledFamily.IsManifold.existsUnique_conicallySmoothStructure`).  A stratified space
over the simplex is a constructible bundle if the closures of its strata blow up to manifolds with
corners that are fibre bundles over the strata, with constructible bundles as links, and a map to it
is smooth if it lifts to the blow-ups (`HigherFusion.SmoothSpace.isConstructibleBundle_iff`).  So
these bundles have resolutions, which with their solid framings are the bundles of
`HigherFusion.solidManifolds`.  Over the point the isomorphisms and the families may also be bent
along the walls, smooth up to the wall from either side: this does not change the homotopy type
(`HigherFusion.isWeakEquivalence_toConicallySmooth`).

An arrow `J ⟶ K` is written in the direction of its tube: an open part `U` of the strand region of
`J` and a smooth map of `U` to that of `K` whose fibres are the strands, with a homotopy carrying
the derivative to a rotation of the standard frame, in families over simplices of parameters.  So
the map from `K` to `J` is a closed creation, the projection of `U` to `K`, followed by an open map,
the inclusion of `U` in `J` (Remarks 2.8 and 3.2).  Composition multiplies rotations and homotopies,
as in the semidirect product of the framed pictures with the rotation group.  The rotations serve
for the action on higher categories with adjoints that Lurie describes (Remark 4.4.10).

Over the 1-simplex the homotopies of frames of the pictures are, up to homotopy, the lifts of the
tangent classifier to vector spaces in `ℝ³`
(`HigherFusion.Region.isFibreHomotopyEquivalence_toLifts`).  The framed pictures from `J` to a
standard cell are also the framed tangles with beads in `J`, up to homotopy over the parameters
(`HigherFusion.isFibreHomotopyEquivalence_intoBeadTangle`).

See more: ayala-francis-cobordism-hypothesis p.16
See more: ayala-francis-cobordism-hypothesis p.18
See more: lurie-classification-tft-cobordism-hypothesis p.110 -/
noncomputable instance PictureCell.category : SmallCategory PictureCell where
  Hom J K := Picture J.cell K.cell
  id J := Picture.id J.cell
  comp f g := f.comp g
  id_comp := Picture.id_comp
  comp_id := Picture.comp_id
  assoc := Picture.comp_assoc

/-- The functor that forgets the rotation and the framing of a picture. -/
noncomputable def Picture.forget : PictureCell ⥤ Cell where
  obj J := J.cell
  map f := f.tube

/-- A cell as an object of the category of framed pictures. -/
def FramedPictureCell : Type :=
  Cell

/-- The cell of an object of the category `FramedPictureCell`. -/
abbrev FramedPictureCell.cell (J : FramedPictureCell) : Cell := J

/-- A cell as an object of the category `FramedPictureCell`. -/
abbrev FramedPictureCell.mk (J : Cell) : FramedPictureCell := J

/-- The category of cells and framed pictures, the pictures with the rotation `1`. -/
noncomputable instance FramedPictureCell.category : SmallCategory FramedPictureCell where
  Hom J K := {f : Picture J.cell K.cell // f.rot = 1}
  id J := ⟨Picture.id J.cell, rfl⟩
  comp f g := ⟨f.1.comp g.1, ContinuousMap.ext fun s => by
    change g.1.rot (ExtSimplex.map f.1.tube.param s) * f.1.rot s = 1
    rw [f.2, g.2]
    exact one_mul 1⟩
  id_comp {J K} f := Subtype.ext (Category.id_comp (X := PictureCell.mk J.cell)
    (Y := PictureCell.mk K.cell) f.1)
  comp_id {J K} f := Subtype.ext (Category.comp_id (X := PictureCell.mk J.cell)
    (Y := PictureCell.mk K.cell) f.1)
  assoc {J K N P} f g h := Subtype.ext (Category.assoc (W := PictureCell.mk J.cell)
    (X := PictureCell.mk K.cell) (Y := PictureCell.mk N.cell) (Z := PictureCell.mk P.cell)
    f.1 g.1 h.1)

/-- The inclusion of the framed pictures in all pictures: the fibre over the unit rotation. -/
noncomputable def FramedPictureCell.incl : FramedPictureCell ⥤ PictureCell where
  obj J := PictureCell.mk J.cell
  map f := f.1

end HigherFusion
