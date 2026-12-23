import Canon.HigherFusion.Ribbon.Proofs.LoopAction

/-!
# Restriction of twisted sections to framed pictures is full and faithful

Every picture is a path of frames followed by a framed picture.  So a morphism of twisted sections
is the transport of its restriction along such a path.  When loops of frames lift, a morphism of
the restrictions of twisted sections commutes with the transports along loops; its transports along
paths then depend on the picture alone and form a morphism of the sections.

## Main definitions

* `HigherFusion.PseudoSection.pathApp`: a morphism of restrictions transported along a path.
* `HigherFusion.PseudoSection.chosenVertexHom`: these transported morphisms at the vertices.

## Main results

* `HigherFusion.transportApp_framedHom`: the morphisms commute with transports along loops.
* `HigherFusion.faithful_forget_framedShift`, `HigherFusion.full_forget_framedShift`
-/

universe v u

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

namespace Conjugate

variable {C : Type*} [Category C] {x y z x' y' z' : C}

/-- An invertible morphism cancels on the left. -/
theorem cancel_left [IsGroupoid C] {f : x ⟶ y} {f' : x' ⟶ y'} {a : y ⟶ z} {b : y' ⟶ z'}
    (h : Conjugate f f') (h' : Conjugate (f ≫ a) (f' ≫ b)) : Conjugate a b := by
  obtain ⟨rfl, rfl, hf⟩ := h
  obtain ⟨_, rfl, h'⟩ := h'
  obtain rfl : f = f' := by simpa using hf
  exact of_eq ((cancel_epi f).1 (by simpa using h'))

end Conjugate

/-- The identity carries framed pictures to themselves. -/
theorem framedMap_id (X : FramedPictureCell) : framedMap (𝟙 X) = 𝟙 (framedSet X) := by
  ext d x
  exact ULift.ext _ _ (congrArg Quiver.Hom.op (Category.comp_id _))

namespace PseudoSection

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {X : PictureCell}
  (φ : PseudoSection (pictureSet X) (indexed M)) {e : BoxCell}

/-- The transports at a picture over a point are those of the morphism. -/
theorem transportHom_app_eq (η : FramePath 0) (k : Fin (e.cell.dim + 1))
    (x : (pictureSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Hom.app (φ.transportHom η) (d := op (e.param (OrderHom.const (Fin 1) k))) x =
      φ.transportApp η k x :=
  (φ.transportVertexHom η).readHom_toHom x

/-- The components of a morphism of restrictions are natural in operators. -/
theorem map_precomp_app {P Q : BoxCellᵒᵖ ⥤ Type} (α : Q ⟶ P)
    {χ χ' : PseudoSection P (indexed M)} (f : (precomp α).obj χ ⟶ (precomp α).obj χ')
    {e' : BoxCell} (u : e' ⟶ e) {m : ℕ} (α' : Fin (m + 1) →o Fin (e'.cell.dim + 1))
    (g : Q.obj (op (e.param (u.1.1.comp α')))) :
    Conjugate (((indexed M).map u.op).toFunctor.map
          (Hom.app f (d := op (e.param (u.1.1.comp α'))) g) ≫
        (χ'.liftTo u α' (α.app _ g)).hom)
      ((((precomp α).obj χ).liftTo u α' g).hom ≫ Hom.app f (d := op (e'.param α'))
        (Q.map (restrictMap u (u.1.1.comp α') α' OrderHom.id rfl).op g)) :=
  ((Conjugate.refl _).comp (liftTo_precomp_conjugate α χ' u α' g).symm).trans
    (Conjugate.of_eq (f.naturality
      (restrictMap u (u.1.1.comp α') α' OrderHom.id rfl).op g).symm)

end PseudoSection

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {θ : 𝟭 E ≅ 𝟭 E}
  {X : FramedPictureCell} {e : BoxCell}

/-- The picture of a path before a framed picture over a point. -/
abbrev rotatedFramed (k : Fin (e.cell.dim + 1)) (p : FramePath 0)
    (g : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    (pictureSet (FramedPictureCell.incl.obj X)).obj (op (e.param (OrderHom.const (Fin 1) k))) :=
  (rotateMap p (FramedPictureCell.incl.obj X)).app _ ((framedInclusion X).app _ g)

/-- It is the picture of the pair. -/
theorem rotatedFramed_eq_pairPicture (k : Fin (e.cell.dim + 1)) (p : FramePath 0)
    (g : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    rotatedFramed k p g =
      (pairPicture X).app (op (e.param (OrderHom.const (Fin 1) k))) (p, g) := by
  refine ULift.ext _ _ (congrArg Quiver.Hom.op ?_)
  change FramePath.picture (J := (e.param (OrderHom.const (Fin 1) k)).cell) (p.constFamily 0) ≫
    _ = _
  rw [p.constFamily_zero]
  rfl

/-- A morphism of restrictions to framed pictures commutes with transports along loops. -/
theorem transportApp_framedHom
    (hlift : ∀ (σ : PseudoSection (framedSet X) (cellGroupoids E)) (η : FramePath 0),
      HasLoopLift θ σ η)
    {φ ψ : TwistedSection θ (FramedPictureCell.incl.obj X)}
    (β : (framedShift X).obj φ.obj ⟶ (framedShift X).obj ψ.obj) (η : FramePath 0)
    (hη : η.rot = 1) (k : Fin (e.cell.dim + 1))
    (g : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate (φ.obj.transportApp η k ((framedInclusion X).app _ g) ≫
        PseudoSection.Hom.app β ((framedLoopMap η hη X).app _ g))
      (PseudoSection.Hom.app β g ≫ ψ.obj.transportApp η k ((framedInclusion X).app _ g)) := by
  obtain ⟨F, hF⟩ := hlift ((framedShift X).obj ψ.obj) η hη
  have h : (framedShift X).obj ψ.obj =
      (PseudoSection.precomp (framedMap (𝟙 X))).obj ((framedShift X).obj ψ.obj) := by
    rw [framedMap_id, PseudoSection.precomp_id]
    rfl
  have hψ := hF (𝟙 X) ψ (eqToHom h) k g
  have hφ := hF (𝟙 X) φ (β ≫ eqToHom h) k g
  rw [PseudoSection.transportHom_app_eq] at hψ hφ
  have he : ∀ y, Conjugate (PseudoSection.Hom.app (eqToHom h)
      (d := op (e.param (OrderHom.const (Fin 1) k))) y) (𝟙 _) :=
    fun y => PseudoSection.eqToHom_app_conjugate h y
  have hT := ((Conjugate.comp_id _ (he _)).symm.trans hψ).trans ((he g).id_comp _)
  have hl := ((Conjugate.refl _).comp (Conjugate.comp_id _ (he _))).symm.trans hφ
  exact hl.trans ((Conjugate.comp_id _ (he g)).comp hT.symm)

namespace PseudoSection

/-- Framed pictures restrict as pictures. -/
theorem map_framedInclusion {d d' : BoxCellᵒᵖ} (r : d ⟶ d') (g : (framedSet X).obj d) :
    (pictureSet (FramedPictureCell.incl.obj X)).map r ((framedInclusion X).app d g) =
      (framedInclusion X).app d' ((framedSet X).map r g) :=
  rfl

/-- The picture of a path before a framed picture restricts. -/
theorem map_rotatedFramed {d d' : BoxCellᵒᵖ} (r : d ⟶ d') (p : FramePath 0)
    (g : (framedSet X).obj d) :
    (pictureSet (FramedPictureCell.incl.obj X)).map r
        ((rotateMap p (FramedPictureCell.incl.obj X)).app d ((framedInclusion X).app d g)) =
      (rotateMap p (FramedPictureCell.incl.obj X)).app d'
        ((framedInclusion X).app d' ((framedSet X).map r g)) :=
  ((rotateMap p (FramedPictureCell.incl.obj X)).naturality_apply r _).symm.trans
    (congrArg _ (map_framedInclusion r g))

/-- Pictures of pairs restrict. -/
theorem map_pairPicture {d d' : BoxCellᵒᵖ} (r : d ⟶ d') (H : FramePath d.unop.cell.dim)
    (g : (framedSet X).obj d) :
    (pairPicture X).app d' (H.comap r.unop.1.1, (framedSet X).map r g) =
      (pictureSet (FramedPictureCell.incl.obj X)).map r ((pairPicture X).app d (H, g)) :=
  ULift.ext _ _ (congrArg Quiver.Hom.op ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ FramedPictureCell.incl.map g.down.unop)
      (FramePath.toPicture_comp_picture r.unop H).symm).trans (Category.assoc _ _ _))))

/-- The values form groupoids. -/
instance isGroupoid_indexed_gridDiagram : IsGroupoid ((indexed (gridDiagram E)).obj (op e)) :=
  cellGroupoids.isGroupoid E (op e)

variable {φ ψ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (cellGroupoids E)}
  (β : (framedShift X).obj φ ⟶ (framedShift X).obj ψ)

/-- A morphism of restrictions at a framed picture, transported along a path. -/
def pathApp (k : Fin (e.cell.dim + 1)) (p : FramePath 0)
    (g : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    φ.paramVal (OrderHom.const (Fin 1) k) (rotatedFramed k p g) ⟶
      ψ.paramVal (OrderHom.const (Fin 1) k) (rotatedFramed k p g) :=
  (asIso (φ.transportApp p k ((framedInclusion X).app _ g))).inv ≫ β.app g ≫
    ψ.transportApp p k ((framedInclusion X).app _ g)

/-- Transport before the transported morphism is the morphism before transport. -/
theorem transportApp_comp_pathApp (k : Fin (e.cell.dim + 1)) (p : FramePath 0)
    (g : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    φ.transportApp p k ((framedInclusion X).app _ g) ≫ pathApp β k p g =
      β.app g ≫ ψ.transportApp p k ((framedInclusion X).app _ g) :=
  (asIso (φ.transportApp p k ((framedInclusion X).app _ g))).hom_inv_id_assoc _

/-- A picture over a point is the picture of its pair. -/
theorem rotatedFramed_chosenPair {k : Fin (e.cell.dim + 1)}
    (x : (pictureSet (FramedPictureCell.incl.obj X)).obj
      (op (e.param (OrderHom.const (Fin 1) k)))) :
    rotatedFramed k (chosenPair x).1 (chosenPair x).2 = x :=
  (rotatedFramed_eq_pairPicture k _ _).trans (pairPicture_chosenPair x)

/-- The transported morphism at a picture over a point, along its chosen path. -/
def chosenApp (k : Fin (e.cell.dim + 1))
    (x : (pictureSet (FramedPictureCell.incl.obj X)).obj
      (op (e.param (OrderHom.const (Fin 1) k)))) :
    φ.paramVal (OrderHom.const (Fin 1) k) x ⟶ ψ.paramVal (OrderHom.const (Fin 1) k) x :=
  eqToHom (congrArg _ (rotatedFramed_chosenPair x).symm) ≫
    pathApp β k (chosenPair x).1 (chosenPair x).2 ≫
      eqToHom (congrArg _ (rotatedFramed_chosenPair x))

/-- Transports compose over a point. -/
theorem transportApp_mul (χ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X))
      (cellGroupoids E)) (p q : FramePath 0) (k : Fin (e.cell.dim + 1))
    (x : (pictureSet (FramedPictureCell.incl.obj X)).obj
      (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate (χ.transportApp q k x ≫
        χ.transportApp p k ((rotateMap q (FramedPictureCell.incl.obj X)).app _ x))
      (χ.transportApp (q * p) k x) :=
  (((χ.transportApp_conjugate q k x).comp (χ.transportApp_conjugate p k _)).trans
    (χ.transport_mul (⟨0, OrderHom.const (Fin 1) k, x⟩ : ParamPicture e _) (p.constFamily 0)
      (q.constFamily 0) 0)).trans (χ.transportApp_conjugate (q * p) k x).symm

/-- The transport at equal pictures. -/
theorem transportApp_congr (χ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X))
      (cellGroupoids E)) {p p' : FramePath 0} (hp : p = p') (k : Fin (e.cell.dim + 1))
    {x x' : (pictureSet (FramedPictureCell.incl.obj X)).obj
      (op (e.param (OrderHom.const (Fin 1) k)))} (hx : x = x') :
    Conjugate (χ.transportApp p k x) (χ.transportApp p' k x') := by
  subst hp hx
  exact Conjugate.refl _

/-- Transports at framed pictures along the constant path are trivial. -/
theorem transportApp_one (χ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X))
      (cellGroupoids E)) (k : Fin (e.cell.dim + 1))
    (x : (pictureSet (FramedPictureCell.incl.obj X)).obj
      (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate (χ.transportApp 1 k x) (𝟙 (χ.paramVal (OrderHom.const (Fin 1) k) x)) :=
  ((χ.transportApp_conjugate 1 k x).trans
    (χ.transport_one (⟨0, OrderHom.const (Fin 1) k, x⟩ : ParamPicture e _) 0)).trans
      (Conjugate.id (congrArg χ.read.obj (ParamElement.vertex_self x)))

/-- Transported morphisms from equal data are conjugate. -/
theorem pathApp_congr {k : Fin (e.cell.dim + 1)} {p p' : FramePath 0}
    {g g' : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))} (hp : p = p')
    (hg : g = g') : Conjugate (pathApp β k p g) (pathApp β k p' g') := by
  subst hp hg
  exact Conjugate.refl _

/-- The commutation with transports along loops. -/
def CommutesWithLoops : Prop :=
  ∀ (η : FramePath 0) (hη : η.rot = 1) {e : BoxCell} (k : Fin (e.cell.dim + 1))
    (g : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))),
    Conjugate (φ.transportApp η k ((framedInclusion X).app _ g) ≫
        β.app ((framedLoopMap η hη X).app _ g))
      (β.app g ≫ ψ.transportApp η k ((framedInclusion X).app _ g))

variable {β} (hβ : CommutesWithLoops β)
include hβ

/-- A loop may be absorbed in the framed picture. -/
theorem pathApp_loop (k : Fin (e.cell.dim + 1)) (η p : FramePath 0) (hη : η.rot = 1)
    (g : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate (pathApp β k (η * p) g) (pathApp β k p ((framedLoopMap η hη X).app _ g)) := by
  let g' := (framedLoopMap η hη X).app _ g
  refine Conjugate.cancel_left (φ.transportApp_mul p η k ((framedInclusion X).app _ g)).symm ?_
  refine (Conjugate.of_eq (transportApp_comp_pathApp β k (η * p) g)).trans ?_
  refine ((Conjugate.refl _).comp (ψ.transportApp_mul p η k _).symm).trans
    ((Conjugate.of_eq (Category.assoc _ _ _).symm).trans ?_)
  refine ((hβ η hη k g).symm.comp (Conjugate.refl _)).trans
    ((Conjugate.of_eq (Category.assoc _ _ _)).trans ?_)
  refine ((Conjugate.refl _).comp
    (Conjugate.of_eq (transportApp_comp_pathApp β k p g').symm)).trans
      (Conjugate.of_eq (Category.assoc _ _ _).symm)

/-- **The transported morphism depends on the picture alone.** -/
theorem chosenApp_conjugate_pathApp (k : Fin (e.cell.dim + 1)) (p : FramePath 0)
    (g : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k))))
    {x : (pictureSet (FramedPictureCell.incl.obj X)).obj
      (op (e.param (OrderHom.const (Fin 1) k)))} (hx : rotatedFramed k p g = x) :
    Conjugate (chosenApp β k x) (pathApp β k p g) := by
  obtain ⟨hη, hg⟩ := pairPicture_eq (x := chosenPair x)
    (y := ((p, g) : (picturePairs X).obj (op (e.param (OrderHom.const (Fin 1) k)))))
    ((pairPicture_chosenPair x).trans (hx.symm.trans (rotatedFramed_eq_pairPicture k p g)))
  let p₀ : FramePath 0 := (chosenPair x).1
  let η : FramePath 0 := p₀ * p⁻¹
  have hηg : (framedLoopMap η (hη : η.rot = 1) X).app _ (chosenPair x).2 = g := by
    refine Eq.trans ?_ hg.symm
    exact ULift.ext _ _ (congrArg Quiver.Hom.op (congrArg (· ≫ (chosenPair x).2.down.unop)
      (Subtype.ext (congrArg (FramePath.picture (J := (e.param (OrderHom.const (Fin 1) k)).cell))
        η.constFamily_zero))))
  have hηp : η * p = p₀ := (FramePath.mul_assoc' p₀ _ _).trans
    ((congrArg (p₀ * ·) p.inv_mul_self).trans (FramePath.mul_one' _))
  exact (((Conjugate.sandwich _ _).trans (pathApp_congr β hηp.symm rfl)).trans
    (pathApp_loop hβ k η p hη _)).trans (pathApp_congr β rfl hηg)

/-- **The transported morphism is natural in operators.** -/
theorem chosenApp_map {e' : BoxCell} (u : e' ⟶ e) (k : Fin (e'.cell.dim + 1))
    (x : (pictureSet (FramedPictureCell.incl.obj X)).obj
      (op (e.param (OrderHom.const (Fin 1) (u.1.1 k))))) :
    ((indexed (gridDiagram E)).map u.op).toFunctor.map (chosenApp β (u.1.1 k) x) ≫
        (ψ.liftTo u (OrderHom.const (Fin 1) k) x).hom =
      (φ.liftTo u (OrderHom.const (Fin 1) k) x).hom ≫ chosenApp β k
        ((pictureSet (FramedPictureCell.incl.obj X)).map (restrictMap u
          (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k) OrderHom.id rfl).op x) := by
  obtain ⟨p, g, rfl⟩ : ∃ p g, rotatedFramed (u.1.1 k) p g = x :=
    ⟨_, _, rotatedFramed_chosenPair x⟩
  let r : op (e.param (OrderHom.const (Fin 1) (u.1.1 k))) ⟶
      op (e'.param (OrderHom.const (Fin 1) k)) :=
    (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k)
      OrderHom.id rfl).op
  let U := ((indexed (gridDiagram E)).map u.op).toFunctor
  let g' := (framedSet X).map r g
  have hg : (pictureSet (FramedPictureCell.incl.obj X)).map r ((framedInclusion X).app _ g) =
      (framedInclusion X).app _ g' := map_framedInclusion r g
  have hx : rotatedFramed k p g' =
      (pictureSet (FramedPictureCell.incl.obj X)).map r (rotatedFramed (u.1.1 k) p g) :=
    (map_rotatedFramed r p g).symm
  have hT : ∀ χ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (cellGroupoids E),
      Conjugate (U.map (χ.transportApp p (u.1.1 k) ((framedInclusion X).app _ g)) ≫
          (χ.liftTo u (OrderHom.const (Fin 1) k) (rotatedFramed (u.1.1 k) p g)).hom)
        ((χ.liftTo u (OrderHom.const (Fin 1) k) ((framedInclusion X).app _ g)).hom ≫
          χ.transportApp p k ((framedInclusion X).app _ g')) := fun χ =>
    (comp_liftTo_precomp_conjugate (rotateMap p _) χ u (OrderHom.const (Fin 1) k)
      ((framedInclusion X).app _ g) _).symm.trans
        ((Conjugate.of_eq (χ.transportApp_map p u k ((framedInclusion X).app _ g))).trans
          ((Conjugate.refl _).comp (χ.transportApp_congr rfl k hg)))
  have hN : Conjugate (U.map (β.app g) ≫
        (ψ.liftTo u (OrderHom.const (Fin 1) k) ((framedInclusion X).app _ g)).hom)
      ((φ.liftTo u (OrderHom.const (Fin 1) k) ((framedInclusion X).app _ g)).hom ≫ β.app g') :=
    (map_precomp_app (framedInclusion X) β u (OrderHom.const (Fin 1) k) g).trans
      (Conjugate.comp
        (liftTo_precomp_conjugate (framedInclusion X) φ u (OrderHom.const (Fin 1) k) g)
        (Conjugate.refl _))
  refine Conjugate.eq (Conjugate.cancel_left
    (Conjugate.refl (U.map (φ.transportApp p (u.1.1 k) ((framedInclusion X).app _ g)))) ?_)
  refine ((Conjugate.refl _).comp (((chosenApp_conjugate_pathApp hβ (u.1.1 k) p g rfl).map U).comp
    (Conjugate.refl _))).trans ((Conjugate.of_eq (Category.assoc _ _ _).symm).trans ?_)
  refine ((Conjugate.of_eq ((U.map_comp _ _).symm.trans ((congrArg U.map
    (transportApp_comp_pathApp β (u.1.1 k) p g)).trans (U.map_comp _ _)))).comp
      (Conjugate.refl _)).trans ((Conjugate.of_eq (Category.assoc _ _ _)).trans ?_)
  refine ((Conjugate.refl _).comp (hT ψ)).trans
    ((Conjugate.of_eq (Category.assoc _ _ _).symm).trans ?_)
  refine (hN.comp (Conjugate.refl _)).trans ((Conjugate.of_eq (Category.assoc _ _ _)).trans ?_)
  refine ((Conjugate.refl _).comp
    (Conjugate.of_eq (transportApp_comp_pathApp β k p g').symm)).trans
      ((Conjugate.of_eq (Category.assoc _ _ _).symm).trans ?_)
  exact ((hT φ).symm.comp (chosenApp_conjugate_pathApp hβ k p g' hx).symm).trans
    (Conjugate.of_eq (Category.assoc _ _ _))

/-- At a vertex of an element the transported morphism is the transport of the given one. -/
theorem transport_comp_chosenApp (a : FramedElement e X) (H : FramePath a.dim)
    (i : Fin (a.dim + 1)) :
    Conjugate ((φ.transport a.forgetFrame H i).hom ≫
        chosenApp β (a.param i) ((a.forgetFrame.rotate H).vertex i).element)
      (β.app (a.vertex i).element ≫ (ψ.transport a.forgetFrame H i).hom) := by
  let k : Fin (e.cell.dim + 1) := a.param i
  let p : FramePath 0 := H.comap (OrderHom.const (Fin 1) i)
  let g : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k))) := (a.vertex i).element
  have hT : ∀ χ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (cellGroupoids E),
      Conjugate (χ.transportApp p k ((framedInclusion X).app _ g))
        (χ.transport a.forgetFrame H i).hom := fun χ =>
    (χ.transportApp_conjugate p k _).trans
      (χ.transport_vertex a.forgetFrame H i p.constFamily_zero.symm)
  have hx : rotatedFramed k p g = ((a.forgetFrame.rotate H).vertex i).element :=
    (rotatedFramed_eq_pairPicture k p g).trans
      (map_pairPicture (paramOp a.param (OrderHom.const (Fin 1) k)
        (OrderHom.const (Fin 1) i) rfl).op H a.element)
  exact ((hT φ).symm.comp (chosenApp_conjugate_pathApp hβ k p g hx)).trans
    ((Conjugate.of_eq (transportApp_comp_pathApp β k p g)).trans
      ((Conjugate.refl _).comp (hT ψ)))

/-- **The transported morphism commutes with the isomorphisms between vertices.** -/
theorem chosenApp_edge (a : ParamPicture e (FramedPictureCell.incl.obj X))
    (i j : Fin (a.dim + 1)) :
    (φ.edge a i j).hom ≫ chosenApp β (a.param j) (a.vertex j).element =
      chosenApp β (a.param i) (a.vertex i).element ≫ (ψ.edge a i j).hom := by
  obtain ⟨b, H, rfl⟩ : ∃ (b : FramedElement e X) (H : FramePath b.dim),
      b.forgetFrame.rotate H = a :=
    ⟨⟨a.dim, a.param, (chosenPair a.element).2⟩, (chosenPair a.element).1,
      congrArg (fun q => (⟨a.dim, a.param, q⟩ : ParamPicture e _))
        (pairPicture_chosenPair a.element)⟩
  refine Conjugate.eq (Conjugate.cancel_left
    (Conjugate.refl (φ.transport b.forgetFrame H i).hom) ?_)
  refine (Conjugate.of_eq (Category.assoc _ _ _).symm).trans
    (((Conjugate.of_eq (φ.edge_rotate b.forgetFrame H i j)).comp (Conjugate.refl _)).trans
      ((Conjugate.of_eq (Category.assoc _ _ _)).trans ?_))
  refine ((Conjugate.refl _).comp (transport_comp_chosenApp hβ b H j)).trans
    ((Conjugate.of_eq (Category.assoc _ _ _).symm).trans ?_)
  refine ((Conjugate.of_eq (edge_framedApp β b i j)).comp (Conjugate.refl _)).trans
    ((Conjugate.of_eq (Category.assoc _ _ _)).trans ?_)
  refine ((Conjugate.refl _).comp (Conjugate.of_eq (ψ.edge_rotate b.forgetFrame H i j).symm)).trans
    ((Conjugate.of_eq (Category.assoc _ _ _).symm).trans ?_)
  exact (((transport_comp_chosenApp hβ b H i).symm).comp (Conjugate.refl _)).trans
    (Conjugate.of_eq (Category.assoc _ _ _))

/-- The transported morphism at the vertices. -/
def chosenVertexHom : VertexHom φ ψ where
  app k x := chosenApp β k x
  edge a i j := chosenApp_edge hβ a i j
  map u k x := chosenApp_map hβ u k x

/-- **The transported morphism restricts to the given one.** -/
theorem framedShift_map_chosenVertexHom :
    (framedShift X).map (chosenVertexHom hβ).toHom = β := by
  refine hom_ext_vertices fun {e} k g => ?_
  have hr : rotatedFramed k 1 g = (framedInclusion X).app _ g := by
    rw [rotatedFramed_eq_pairPicture]
    exact congrArg (fun t => t.app _ g) (pairUnit_comp_pairPicture (X := X))
  have h1 : ∀ χ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (cellGroupoids E),
      Conjugate (χ.transportApp 1 k ((framedInclusion X).app _ g))
        (𝟙 (χ.paramVal (OrderHom.const (Fin 1) k) ((framedInclusion X).app _ g))) :=
    fun χ => χ.transportApp_one k _
  refine ((chosenVertexHom hβ).readHom_toHom ((framedInclusion X).app _ g)).trans
    (Conjugate.eq ((chosenApp_conjugate_pathApp hβ k 1 g hr).trans ?_))
  refine ((h1 φ).id_comp _).symm.trans ?_
  exact (Conjugate.of_eq (transportApp_comp_pathApp β k 1 g)).trans
    (Conjugate.comp_id _ (h1 ψ))

end PseudoSection

open PseudoSection

/-- A morphism of sections on pictures is determined by its restriction to framed pictures. -/
theorem framedShift_map_injective
    {φ ψ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (cellGroupoids E)}
    {f f' : φ ⟶ ψ} (h : (framedShift X).map f = (framedShift X).map f') : f = f' := by
  refine hom_ext_vertices fun {e} k x => ?_
  obtain ⟨p, g, rfl⟩ : ∃ p g, rotatedFramed k p g = x := ⟨_, _, rotatedFramed_chosenPair x⟩
  have hc : ∀ u : φ ⟶ ψ, φ.transportApp p k ((framedInclusion X).app _ g) ≫
      u.app (d := op (e.param (OrderHom.const (Fin 1) k))) (rotatedFramed k p g) =
      u.app ((framedInclusion X).app _ g) ≫ ψ.transportApp p k ((framedInclusion X).app _ g) :=
    fun u => by
      rw [← transportHom_app_eq, ← transportHom_app_eq]
      exact congrArg (fun w => Hom.app w (d := op (e.param (OrderHom.const (Fin 1) k)))
        ((framedInclusion X).app _ g)) (transportHom_comm p u)
  refine Conjugate.eq (Conjugate.cancel_left
    (Conjugate.refl (φ.transportApp p k ((framedInclusion X).app _ g))) ?_)
  exact (Conjugate.of_eq (hc f)).trans ((Conjugate.of_eq
    (congrArg (· ≫ ψ.transportApp p k ((framedInclusion X).app _ g))
      (congrArg (fun w => Hom.app w (d := op (e.param (OrderHom.const (Fin 1) k))) g) h))).trans
    (Conjugate.of_eq (hc f').symm))

variable (θ X) in
/-- **Restriction of twisted sections to framed pictures is faithful.** -/
theorem faithful_forget_framedShift :
    (TwistedSection.forget θ (FramedPictureCell.incl.obj X) ⋙ framedShift X).Faithful :=
  ⟨fun {_ _} _ _ h => (TwistedSection.forget θ _).map_injective (framedShift_map_injective h)⟩

/-- **Restriction of twisted sections to framed pictures is full when loops lift.** -/
theorem full_forget_framedShift
    (hlift : ∀ (σ : PseudoSection (framedSet X) (cellGroupoids E)) (η : FramePath 0),
      HasLoopLift θ σ η) :
    (TwistedSection.forget θ (FramedPictureCell.incl.obj X) ⋙ framedShift X).Full :=
  ⟨fun {_ _} β => ⟨⟨(chosenVertexHom (β := β) fun η hη _ k g =>
      transportApp_framedHom hlift β η hη k g).toHom⟩,
    framedShift_map_chosenVertexHom _⟩⟩

end HigherFusion

end
