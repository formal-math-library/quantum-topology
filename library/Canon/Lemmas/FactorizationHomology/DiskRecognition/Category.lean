/-
The balanced braided monoidal category of an algebra over the oriented discs.
-/
import Canon.Lemmas.FactorizationHomology.DiskRecognition.Coherence
import Canon.TensorCat.Ribbon

/-!
# The balanced braided category of an algebra

* `DiskFrame.monoidalCategory`, `DiskFrame.braidedCategory`, `DiskFrame.twist` and
  `DiskFrame.isTwist`
-/

open CategoryTheory Simplicial Opposite InfinityCat MonoidalCategory

noncomputable section

namespace FactorizationHomology.DiskRecognition.DiskFrame

open PrTensor PrTensor.PrOp.Fam Bridge CellMap Disk2Op

universe w

variable {k : Type w} [CommRing k] {D : CellMap k (familyPart IsDiskFamily.{w} : SSet.{w + 2})}
  {A : CategoryTheory.Pr.{w, w, w+1} k} (F : DiskFrame D A) {X X' Y Y' Z Z' : A.carrier}

/-- Two morphisms as a morphism of families. -/
def homPair (f : X ⟶ X') (g : Y ⟶ Y') (j : Fin 2) : (![X, Y] : Fin 2 → A.carrier) j ⟶ ![X', Y'] j :=
  match j with
  | 0 => f
  | 1 => g

/-- Three morphisms as a morphism of families. -/
def homTriple (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (j : Fin 3) :
    (![X, Y, Z] : Fin 3 → A.carrier) j ⟶ ![X', Y', Z'] j :=
  match j with
  | 0 => f
  | 1 => g
  | 2 => h

theorem assocIso_naturality (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((F.product.tensor.map ((F.product.tensor.map f).app Y ≫
        (F.product.tensor.obj X').map g)).app Z ≫ (F.product.tensor.obj _).map h) ≫
          (F.assocIso X' Y' Z').hom =
      (F.assocIso X Y Z).hom ≫ (F.product.tensor.map f).app _ ≫ (F.product.tensor.obj X').map
        ((F.product.tensor.map g).app Z ≫ (F.product.tensor.obj Y').map h) :=
  congrFun (cellApp_naturality (Frame.cell _ _ F.assocPath) (x := ![X, Y, Z]) (x' := ![X', Y', Z'])
    (homTriple f g h)) 0

theorem leftUnitIso_naturality (f : X ⟶ X') :
    f ≫ (F.leftUnitIso X').hom = (F.leftUnitIso X).hom ≫ (F.product.tensor.obj F.unit).map f :=
  (congrFun (cellApp_naturality (Frame.cell _ _ F.leftUnitPath) (x := fun _ => X)
    (x' := fun _ => X') fun _ => f) 0).trans (congrArg ((F.leftUnitIso X).hom ≫ ·)
      ((congrArg (· ≫ _) (congrArg (NatTrans.app · X) (F.product.tensor.map_id F.unit))).trans
        (Category.id_comp _)))

theorem rightUnitIso_naturality (f : X ⟶ X') :
    f ≫ (F.rightUnitIso X').hom = (F.rightUnitIso X).hom ≫ (F.product.tensor.map f).app F.unit :=
  (congrFun (cellApp_naturality (Frame.cell _ _ F.rightUnitPath) (x := fun _ => X)
    (x' := fun _ => X') fun _ => f) 0).trans (congrArg ((F.rightUnitIso X).hom ≫ ·)
      ((congrArg (_ ≫ ·) ((F.product.tensor.obj X').map_id F.unit)).trans (Category.comp_id _)))

theorem braidIso_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    ((F.product.tensor.map f).app Y ≫ (F.product.tensor.obj X').map g) ≫ (F.braidIso X' Y').hom =
      (F.braidIso X Y).hom ≫ (F.product.tensor.map g).app X ≫ (F.product.tensor.obj Y').map f :=
  congrFun (cellApp_naturality (Frame.cell _ _ F.braidPath) (x := ![X, Y]) (x' := ![X', Y'])
    (homPair f g)) 0

theorem braidIso_naturality_left (f : X ⟶ X') (Y : A.carrier) :
    (F.product.tensor.map f).app Y ≫ (F.braidIso X' Y).hom =
      (F.braidIso X Y).hom ≫ (F.product.tensor.obj Y).map f := by
  simpa using F.braidIso_naturality f (𝟙 Y)

theorem braidIso_naturality_right (X : A.carrier) {Y Y' : A.carrier} (g : Y ⟶ Y') :
    (F.product.tensor.obj X).map g ≫ (F.braidIso X Y').hom =
      (F.braidIso X Y).hom ≫ (F.product.tensor.map g).app X := by
  simpa using F.braidIso_naturality (𝟙 X) g

theorem inv_naturality_aux {C : Type*} [Category C] {a a' b b' : C} {l : a ≅ b} {l' : a' ≅ b'}
    {f : a ⟶ a'} {g : b ⟶ b'} (h : f ≫ l'.hom = l.hom ≫ g) : g ≫ l'.inv = l.inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

theorem twistIso_naturality (f : X ⟶ X') :
    f ≫ (F.twistIso X').hom = (F.twistIso X).hom ≫ f :=
  congrFun (cellApp_naturality (Frame.cell _ _ F.twistPath) (x := fun _ => X)
    (x' := fun _ => X') fun _ => f) 0

/-- The monoidal category of an algebra over the oriented discs. -/
abbrev monoidalCategory : MonoidalCategory A.carrier where
  tensorObj X Y := (F.product.tensor.obj X).obj Y
  whiskerLeft X _ _ f := (F.product.tensor.obj X).map f
  whiskerRight f Y := (F.product.tensor.map f).app Y
  tensorUnit := F.unit
  associator := F.assocIso
  leftUnitor X := (F.leftUnitIso X).symm
  rightUnitor X := (F.rightUnitIso X).symm
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by simp
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by simp
  whiskerLeft_id X Y := (F.product.tensor.obj X).map_id Y
  id_whiskerRight X Y := congrArg (NatTrans.app · Y) (F.product.tensor.map_id X)
  associator_naturality := F.assocIso_naturality
  leftUnitor_naturality f := inv_naturality_aux (F.leftUnitIso_naturality f)
  rightUnitor_naturality f := inv_naturality_aux (F.rightUnitIso_naturality f)
  pentagon := F.pentagon
  triangle := F.triangle

/-- The braiding of an algebra over the oriented discs. -/
abbrev braidedCategory : letI := F.monoidalCategory; BraidedCategory A.carrier :=
  letI := F.monoidalCategory
  { braiding := F.braidIso
    braiding_naturality_right := F.braidIso_naturality_right
    braiding_naturality_left := F.braidIso_naturality_left
    hexagon_forward := F.hexagon_forward
    hexagon_reverse := F.hexagon_reverse }

/-- The twist of an algebra over the oriented discs. -/
def twist : 𝟭 A.carrier ≅ 𝟭 A.carrier :=
  NatIso.ofComponents F.twistIso fun f => F.twistIso_naturality f

theorem isTwist : letI := F.monoidalCategory; letI := F.braidedCategory
    TensorCat.IsTwist F.twist := fun X Y =>
  (F.twist_mul X Y).trans (Category.assoc _ _ _)

end FactorizationHomology.DiskRecognition.DiskFrame

end
