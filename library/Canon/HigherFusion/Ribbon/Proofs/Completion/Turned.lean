import Canon.HigherFusion.Ribbon.Proofs.Completion.UniqueFactorisation

/-!
# Cells with turned frames

A turned cell is a cell with a family of rotations over its parameters; framed pictures act on
these.  Turning the frames by chosen rotations makes them framed cells again, and the restriction
to framed pictures of a diagram extended to all pictures is the sum over the families of
rotations of the turned diagram.

## Main definitions

* `StatementNotions.RibbonCompletion.Turned`
* `StatementNotions.RibbonCompletion.Turned.proj`, `StatementNotions.RibbonCompletion.Turned.twist`

## Main results

* `StatementNotions.RibbonCompletion.Turned.nonempty_arrowIso_restrict_lan`
-/

open CategoryTheory Limits Simplicial Opposite HigherBord
open HigherFusion

noncomputable section

namespace StatementNotions.RibbonCompletion

/-- A family of rotations pulled back along an operator on parameters. -/
def pullRot {l m : ℕ} (γ : C(ExtSimplex m, Matrix.rotationGroup 3))
    (p : Fin (l + 1) →o Fin (m + 1)) : C(ExtSimplex l, Matrix.rotationGroup 3) :=
  γ.comp ⟨ExtSimplex.map p, ExtSimplex.continuous_map _⟩

/-- Pulling back along the identity changes nothing. -/
theorem pullRot_id {l : ℕ} (γ : C(ExtSimplex l, Matrix.rotationGroup 3)) :
    pullRot γ OrderHom.id = γ :=
  ContinuousMap.ext fun s => by
    change γ (ExtSimplex.map id s) = γ s
    rw [ExtSimplex.map_id]

/-- Pulling back along a composite pulls back twice. -/
theorem pullRot_comp {l m n : ℕ} (γ : C(ExtSimplex n, Matrix.rotationGroup 3))
    (p : Fin (l + 1) →o Fin (m + 1)) (q : Fin (m + 1) →o Fin (n + 1)) :
    pullRot γ (q.comp p) = pullRot (pullRot γ q) p :=
  ContinuousMap.ext fun s => by
    change γ (ExtSimplex.map (q ∘ p) s) = γ (ExtSimplex.map q (ExtSimplex.map p s))
    rw [ExtSimplex.map_comp]

/-- A cell with a family of rotations over its parameters. -/
structure Turned : Type where
  /-- The cell. -/
  base : FramedPictureCell
  /-- The rotations. -/
  rot : C(ExtSimplex base.cell.dim, Matrix.rotationGroup 3)

namespace Turned

/-- Framed pictures that pull the rotations back to the rotations. -/
instance category : SmallCategory Turned where
  Hom X Y := {q : X.base ⟶ Y.base // X.rot = pullRot Y.rot q.1.tube.param}
  id X := ⟨𝟙 X.base, (pullRot_id X.rot).symm⟩
  comp q q' := ⟨q.1 ≫ q'.1,
    q.2.trans ((congrArg (pullRot · q.1.1.tube.param) q'.2).trans (pullRot_comp _ _ _).symm)⟩
  id_comp q := Subtype.ext (Category.id_comp q.1)
  comp_id q := Subtype.ext (Category.comp_id q.1)
  assoc q q' q'' := Subtype.ext (Category.assoc q.1 q'.1 q''.1)

/-- The cell of a turned cell. -/
def proj : Turned ⥤ FramedPictureCell where
  obj X := X.base
  map q := q.1

/-- The chosen automorphism with the rotations of a turned cell. -/
abbrev rotIso (X : Turned) :
    FramedPictureCell.incl.obj X.base ≅ FramedPictureCell.incl.obj X.base :=
  Ribbon.rotationIso (FramedPictureCell.incl.obj X.base) X.rot

/-- A map of turned cells, with the frames turned by the chosen rotations, is framed. -/
theorem existsUnique_twistMap {X Y : Turned} (q : X ⟶ Y) :
    ∃! g : X.base ⟶ Y.base, X.rotIso.hom ≫ FramedPictureCell.incl.map g =
      FramedPictureCell.incl.map q.1 ≫ Y.rotIso.hom := by
  refine Ribbon.existsUnique_framed_factorisation X.rotIso (Ribbon.rotationIso_tube _ _)
    (FramedPictureCell.incl.map q.1 ≫ Y.rotIso.hom)
    ((ContinuousMap.ext fun s => ?_).trans (Ribbon.rotationIso_rot _ X.rot).symm)
  change Y.rotIso.hom.rot (ExtSimplex.map q.1.1.tube.param s) * q.1.1.rot s = X.rot s
  refine (congrArg₂ (· * ·) (DFunLike.congr_fun (Ribbon.rotationIso_rot _ Y.rot) _)
    (DFunLike.congr_fun q.1.2 s)).trans ?_
  exact (mul_one _).trans (DFunLike.congr_fun q.2 s).symm

/-- The map of turned cells, with the frames turned. -/
def twistMap {X Y : Turned} (q : X ⟶ Y) : X.base ⟶ Y.base :=
  (existsUnique_twistMap q).choose

/-- The turned map is characterised by the chosen rotations. -/
theorem rotIso_twistMap {X Y : Turned} (q : X ⟶ Y) :
    X.rotIso.hom ≫ FramedPictureCell.incl.map (twistMap q) =
      FramedPictureCell.incl.map q.1 ≫ Y.rotIso.hom :=
  (existsUnique_twistMap q).choose_spec.1

/-- A framed picture with the property of the turned map is it. -/
theorem twistMap_eq {X Y : Turned} (q : X ⟶ Y) {g : X.base ⟶ Y.base}
    (h : X.rotIso.hom ≫ FramedPictureCell.incl.map g =
      FramedPictureCell.incl.map q.1 ≫ Y.rotIso.hom) : twistMap q = g :=
  ((existsUnique_twistMap q).choose_spec.2 g h).symm

/-- Turning the frames. -/
def twist : Turned ⥤ FramedPictureCell where
  obj X := X.base
  map q := twistMap q
  map_id X := twistMap_eq _ (by
    change _ = FramedPictureCell.incl.map (𝟙 X.base) ≫ _
    rw [FramedPictureCell.incl.map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  map_comp {X Y Z} q q' := twistMap_eq _ (by
    change _ = FramedPictureCell.incl.map (q.1 ≫ q'.1) ≫ _
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, rotIso_twistMap, Category.assoc,
      rotIso_twistMap, Category.assoc])

/-- Every framed picture out of a cell lifts to turned cells once, for each family of rotations
of the target. -/
theorem hasUniqueFactorisations_proj (J : FramedPictureCell) :
    HasUniqueFactorisations proj
      (ι := C(ExtSimplex J.cell.dim, Matrix.rotationGroup 3)) (c := fun σ => ⟨J, σ⟩)
      fun _ => 𝟙 J := fun T f => by
  refine ⟨⟨pullRot T.rot f.1.tube.param, ⟨f, rfl⟩⟩, Category.id_comp f, ?_⟩
  rintro ⟨σ, ⟨(g : J ⟶ T.base), (hg : σ = pullRot T.rot g.1.tube.param)⟩⟩ h
  obtain rfl : g = f := (Category.id_comp g).symm.trans h
  subst hg
  rfl

variable (X : FramedPictureCellᵒᵖ ⥤ SSet.{0})

/-- The turned values inside the extension to all pictures. -/
def toExtension :
    twist.op ⋙ X ⟶ proj.op ⋙ FramedPictureCell.incl.op ⋙ FramedPictureCell.incl.op.lan.obj X where
  app T := (FramedPictureCell.incl.op.lanUnit.app X).app (op T.unop.base) ≫
    (FramedPictureCell.incl.op.lan.obj X).map T.unop.rotIso.hom.op
  naturality T T' q := by
    let L := FramedPictureCell.incl.op.lan.obj X
    change X.map (twistMap q.unop).op ≫ (FramedPictureCell.incl.op.lanUnit.app X).app _ ≫
        L.map T'.unop.rotIso.hom.op =
      ((FramedPictureCell.incl.op.lanUnit.app X).app _ ≫ L.map T.unop.rotIso.hom.op) ≫
        L.map (FramedPictureCell.incl.map q.unop.1).op
    rw [Category.assoc, ← Functor.map_comp, ← op_comp, ← rotIso_twistMap, op_comp,
      Functor.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ L.map _)
      ((FramedPictureCell.incl.op.lanUnit.app X).naturality (twistMap q.unop).op)

/-- The sum of the turned values, to the restricted extension. -/
def sumToExtension : proj.op.lan.obj (twist.op ⋙ X) ⟶
    FramedPictureCell.incl.op ⋙ FramedPictureCell.incl.op.lan.obj X :=
  ((proj.op.lanAdjunction SSet.{0}).homEquiv _ _).symm (toExtension X)

/-- The restricted extension is the sum of the turned values. -/
theorem isIso_sumToExtension : IsIso (sumToExtension X) := by
  have : ∀ J, IsIso ((sumToExtension X).app J) := fun J => by
    have h1 := isColimitLanCofan (hasUniqueFactorisations_proj J.unop) (twist.op ⋙ X)
    have h2 := Ribbon.isColimit_rotationCofan X J.unop
    have hu : (proj.op.lanAdjunction SSet.{0}).homEquiv _ _ (sumToExtension X) = toExtension X :=
      Equiv.apply_symm_apply _ _
    rw [Adjunction.homEquiv_unit, Functor.lanAdjunction_unit] at hu
    have e : (sumToExtension X).app J = (h1.coconePointUniqueUpToIso h2).hom :=
      h1.hom_ext fun ⟨σ⟩ => by
        refine Eq.trans ?_ (IsColimit.comp_coconePointUniqueUpToIso_hom h1 h2 _).symm
        change ((proj.op.lanUnit.app _).app (op (⟨J.unop, σ⟩ : Turned)) ≫
            (proj.op.lan.obj (twist.op ⋙ X)).map (𝟙 J.unop).op) ≫ (sumToExtension X).app J =
          (toExtension X).app (op (⟨J.unop, σ⟩ : Turned))
        refine Eq.trans (congrArg (· ≫ _) ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)))
          (NatTrans.congr_app hu (op (⟨J.unop, σ⟩ : Turned)))
        exact (proj.op.lan.obj (twist.op ⋙ X)).map_id J
    rw [e]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

variable {X} {X' : FramedPictureCellᵒᵖ ⥤ SSet.{0}}

/-- The turned values map to the extension naturally in the diagram. -/
theorem toExtension_naturality (g : X ⟶ X') :
    Functor.whiskerLeft twist.op g ≫ toExtension X' =
      toExtension X ≫ Functor.whiskerLeft proj.op
        (Functor.whiskerLeft FramedPictureCell.incl.op
          (FramedPictureCell.incl.op.lan.map g)) := by
  refine NatTrans.ext (funext fun T => ?_)
  let Lg := FramedPictureCell.incl.op.lan.map g
  change g.app _ ≫ (FramedPictureCell.incl.op.lanUnit.app X').app (op T.unop.base) ≫
      (FramedPictureCell.incl.op.lan.obj X').map T.unop.rotIso.hom.op =
    ((FramedPictureCell.incl.op.lanUnit.app X).app (op T.unop.base) ≫
      (FramedPictureCell.incl.op.lan.obj X).map T.unop.rotIso.hom.op) ≫ Lg.app _
  rw [Category.assoc, Lg.naturality, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _)
    (NatTrans.congr_app (FramedPictureCell.incl.op.lanUnit.naturality g) (op T.unop.base))

/-- **The restriction to framed pictures of an extended map is the sum of the turned maps.** -/
theorem nonempty_arrowIso_restrict_lan (g : X ⟶ X') :
    Nonempty (Arrow.mk (proj.op.lan.map (Functor.whiskerLeft twist.op g)) ≅
      Arrow.mk (Functor.whiskerLeft FramedPictureCell.incl.op
        (FramedPictureCell.incl.op.lan.map g))) := by
  have := isIso_sumToExtension X
  have := isIso_sumToExtension X'
  refine ⟨Arrow.isoMk (asIso (sumToExtension X)) (asIso (sumToExtension X')) ?_⟩
  let adj := proj.op.lanAdjunction SSet.{0}
  refine (adj.homEquiv _ _).injective ?_
  change adj.homEquiv _ _ (sumToExtension X ≫ _) =
    adj.homEquiv _ _ (proj.op.lan.map _ ≫ sumToExtension X')
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left]
  dsimp only [sumToExtension]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (toExtension_naturality g).symm

end Turned

end StatementNotions.RibbonCompletion

end
