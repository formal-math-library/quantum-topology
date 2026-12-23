/-
Left Kan extensions from the framed pictures to all pictures.
-/
import Canon.HigherFusion.Ribbon.Proofs.RotationPictures
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Limits.Final

/-!
# Extending diagrams on framed pictures to all pictures

Presheaves on the framed pictures extend to all pictures by the left Kan extension along the
inclusion.  As every picture out of a cell is, uniquely, a chosen rotation of the cell followed by
a framed picture, the value at a cell of the extension of `X` is the disjoint union over the
rotations of its parameters of copies of the value of `X`.

## Main definitions and results

* `HigherFusion.Ribbon.isColimit_of_unique_factorisation`: pointwise left Kan extensions along a
  functor with unique factorisations are coproducts.
* `HigherFusion.Ribbon.rotationIso`: a chosen automorphism of a cell for every rotation.
* `HigherFusion.Ribbon.isColimit_rotationCofan`: the value of the extension at a cell.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace HigherFusion.Ribbon

section General

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type u₃}
  [Category.{v₃} E] (F : C ⥤ D) {d : D} {ι : Type w} {c : ι → C} (r : ∀ i, d ⟶ F.obj (c i))

/-- The chosen arrows out of an object, as a discrete diagram in the costructured arrows. -/
def chosenArrows : Discrete ι ⥤ CostructuredArrow F.op (op d) :=
  Discrete.functor fun i => CostructuredArrow.mk (Y := op (c i)) (r i).op

variable {F r}

/-- Chosen arrows through which every arrow factors uniquely are final. -/
theorem final_chosenArrows
    (h : ∀ {c' : C} (f : d ⟶ F.obj c'), ∃! p : Σ i, c i ⟶ c', r p.1 ≫ F.map p.2 = f) :
    (chosenArrows F r).Final := by
  constructor
  intro A
  obtain ⟨⟨i, g⟩, hg, hu⟩ := h A.hom.unop
  let φ : A ⟶ (chosenArrows F r).obj ⟨i⟩ := CostructuredArrow.homMk g.op (Quiver.Hom.unop_inj hg)
  have : Nonempty (StructuredArrow A (chosenArrows F r)) := ⟨StructuredArrow.mk φ⟩
  refine zigzag_isConnected fun a b => ?_
  have hval : ∀ x : StructuredArrow A (chosenArrows F r), x = StructuredArrow.mk φ := fun x => by
    obtain ⟨⟨⟨⟩⟩, ⟨j⟩, ψ⟩ := x
    have e := hu ⟨j, ψ.left.unop⟩ (Quiver.Hom.op_inj (CostructuredArrow.w ψ))
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 e
    have : ψ = φ := CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (eq_of_heq he))
    subst this
    rfl
  rw [hval a, hval b]

variable {X : Cᵒᵖ ⥤ E} {Y : Dᵒᵖ ⥤ E} (α : X ⟶ F.op ⋙ Y)

/-- A pointwise left Kan extension along a functor with unique factorisations is, at each object,
a coproduct over the chosen arrows. -/
def isColimit_of_unique_factorisation
    (hY : (Functor.LeftExtension.mk Y α).IsPointwiseLeftKanExtensionAt (op d))
    (h : ∀ {c' : C} (f : d ⟶ F.obj c'), ∃! p : Σ i, c i ⟶ c', r p.1 ≫ F.map p.2 = f) :
    IsColimit (Cofan.mk (Y.obj (op d)) fun i => α.app (op (c i)) ≫ Y.map (r i).op) :=
  haveI := final_chosenArrows h
  let e : (chosenArrows F r) ⋙ (CostructuredArrow.proj F.op (op d) ⋙ X) ≅
      Discrete.functor fun i => X.obj (op (c i)) :=
    Discrete.natIso fun _ => Iso.refl _
  IsColimit.equivOfNatIsoOfIso e _
    (Cofan.mk (Y.obj (op d)) fun i => α.app (op (c i)) ≫ Y.map (r i).op)
    (Cofan.ext (Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _))
    ((Functor.Final.isColimitWhiskerEquiv (chosenArrows F r) _).symm hY)

end General

/-- A chosen automorphism of a cell that keeps the points and has given rotations. -/
def rotationIso (J : PictureCell) (γ : C(HigherBord.ExtSimplex J.cell.dim, Matrix.rotationGroup 3))
    :
    J ≅ J :=
  (exists_rotationIso J γ).choose

/-- The chosen automorphism keeps the points. -/
theorem rotationIso_tube (J : PictureCell)
    (γ : C(HigherBord.ExtSimplex J.cell.dim, Matrix.rotationGroup 3)) :
    (rotationIso J γ).hom.tube = 𝟙 J.cell :=
  (exists_rotationIso J γ).choose_spec.1

/-- The chosen automorphism has the given rotations. -/
theorem rotationIso_rot (J : PictureCell)
    (γ : C(HigherBord.ExtSimplex J.cell.dim, Matrix.rotationGroup 3)) :
    (rotationIso J γ).hom.rot = γ :=
  (exists_rotationIso J γ).choose_spec.2

/-- The rotations of a picture followed by a framed picture are the rotations of the picture. -/
theorem rot_comp_incl {J : PictureCell} {K L : FramedPictureCell}
    (f : J ⟶ FramedPictureCell.incl.obj K) (g : K ⟶ L) :
    (f ≫ FramedPictureCell.incl.map g).rot = f.rot :=
  ContinuousMap.ext fun s => by
    change g.1.rot _ * f.rot s = f.rot s
    rw [g.2]
    exact one_mul _

/-- Every picture out of a cell is the chosen rotation followed by a framed picture, in one
way. -/
theorem existsUnique_rotationIso_factorisation (J : FramedPictureCell) {K : FramedPictureCell}
    (f : FramedPictureCell.incl.obj J ⟶ FramedPictureCell.incl.obj K) :
    ∃! p : Σ _ : C(HigherBord.ExtSimplex J.cell.dim, Matrix.rotationGroup 3), J ⟶ K,
      (rotationIso (FramedPictureCell.incl.obj J) p.1).hom ≫ FramedPictureCell.incl.map p.2 =
        f := by
  obtain ⟨g, hg, hu⟩ := existsUnique_framed_factorisation
    (rotationIso (FramedPictureCell.incl.obj J) f.rot) (rotationIso_tube _ _) f
    (rotationIso_rot _ _).symm
  refine ⟨⟨f.rot, g⟩, hg, fun ⟨γ, g'⟩ h => ?_⟩
  obtain rfl : γ = f.rot :=
    (rotationIso_rot _ γ).symm.trans
      ((rot_comp_incl _ g').symm.trans (congrArg (fun q => Picture.rot q) h))
  exact congrArg (Sigma.mk f.rot) (hu g' h)

variable (X : FramedPictureCellᵒᵖ ⥤ SSet.{0})

/-- The value at a cell of the extension of a presheaf on framed pictures to all pictures is the
disjoint union over the rotations of copies of the value of the presheaf. -/
def isColimit_rotationCofan (J : FramedPictureCell) :
    IsColimit (Cofan.mk ((FramedPictureCell.incl.op.lan.obj X).obj
        (op (FramedPictureCell.incl.obj J)))
      fun γ : C(HigherBord.ExtSimplex J.cell.dim, Matrix.rotationGroup 3) =>
        (FramedPictureCell.incl.op.lanUnit.app X).app (op J) ≫
          (FramedPictureCell.incl.op.lan.obj X).map
            (rotationIso (FramedPictureCell.incl.obj J) γ).hom.op) :=
  isColimit_of_unique_factorisation (F := FramedPictureCell.incl)
    (FramedPictureCell.incl.op.lanUnit.app X)
    (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
      (FramedPictureCell.incl.op.lan.obj X) (FramedPictureCell.incl.op.lanUnit.app X) _)
    (r := fun γ => (rotationIso (FramedPictureCell.incl.obj J) γ).hom)
    fun f => existsUnique_rotationIso_factorisation J f

end HigherFusion.Ribbon

end
