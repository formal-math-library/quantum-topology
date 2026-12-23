import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.UniversalEdges
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.Operators.WhiskerUnit
import Canon.Lemmas.InfinityCat.UnitalLifts.LocalTuples

/-!
# Tensoring with an object, in the homotopy category of presentable infinity-categories

In the monoidal homotopy category of the operad of presentable infinity-categories, the map from
the unit given by an object `s` of `T`, tensored with a presentable `X`, is the morphism of the
functor `x ↦ P (s, x)`, for `P` a universal map of two variables out of `T × X`.

## Main definitions and results

* `InfinityCat.PrLTensor.symmetricMonoidal`: the symmetric monoidal infinity-category.
* `InfinityCat.PrLTensor.familyClass`, `InfinityCat.PrLTensor.homClass`: families and their
  morphisms in the homotopy category.
* `InfinityCat.PrLTensor.isIso_whiskerRight_iff_isIso_homClass`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat.Operators

noncomputable section

namespace InfinityCat

namespace CatFamily

/-- A morphism of families is given by its map of pointed sets and its operations. -/
theorem homMk_operation {X Y : CatFamily.{u}} (f : X ⟶ Y) :
    homMk X Y (index f) (operation f) = f := by
  obtain ⟨α, F⟩ := f
  exact congrArg (Sigma.mk α) (funext fun j =>
    Subtype.ext ((SimplicialCategory.homEquiv' _ _).apply_symm_apply (F j).1))

/-- Morphisms of families with equal maps of pointed sets and operations with equal values are
equal. -/
theorem hom_ext_of_operation {X Y : CatFamily.{u}} {f g : X ⟶ Y} (hi : index f = index g)
    (h : ∀ (j : Fin Y.card) (c : SimplexCategoryᵒᵖ) (x : (X.inputs (index f) j).obj c),
      (operation f j).app c x = (operation g j).app c
        (fun p => x ⟨p.1, (congrFun hi p.1).trans p.2⟩)) : f = g := by
  rw [← homMk_operation f, ← homMk_operation g]
  revert h
  generalize operation f = F, operation g = G
  revert F G
  generalize index g = β at hi
  subst hi
  intro F G h
  exact congrArg (homMk X Y (index f)) (funext fun j => NatTrans.ext (funext fun c =>
    ConcreteCategory.hom_ext _ _ (h j c)))

/-- The values of the operations of a composite. -/
theorem operation_comp_app {X Y Z : CatFamily.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Fin Z.card)
    (c : SimplexCategoryᵒᵖ) (x : (X.inputs (index (f ≫ g)) k).obj c) :
    (operation (f ≫ g) k).app c x = (operation g k).app c (fun p => (operation f p.1).app c
      ((restrictInputs X (index f) (index g) k p).app c x)) :=
  ConcreteCategory.congr_hom (congr_app (operation_comp f g k) c) x

end CatFamily

namespace PrLTensor

variable (hM : IsSymmetricMonoidal proj.{w, u})

/-- The symmetric monoidal infinity-category of presentable infinity-categories. -/
abbrev symmetricMonoidal : SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨PrLTensor.{w, u}, proj, hM⟩

/-- The class of a family of presentable infinity-categories. -/
abbrev familyClass (X : PresentableFamily.subcategory.{w, u}.Obj) :
    ((truncation 2).obj (symmetricMonoidal hM).total).HomotopyCategory :=
  Truncated.HomotopyCategory.mk (V := (truncation 2).obj (symmetricMonoidal hM).total)
    ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app _ (nerveEquiv.symm X))

/-- The class of a morphism of families. -/
abbrev homClass {X Y : PresentableFamily.subcategory.{w, u}.Obj} (f : X ⟶ Y) :
    familyClass hM X ⟶ familyClass hM Y :=
  edgeClass (symmetricMonoidal hM)
    ((nerve.edgeMk f).map (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj))

theorem homClass_comp {X Y Z : PresentableFamily.subcategory.{w, u}.Obj} (f : X ⟶ Y)
    (g : Y ⟶ Z) : homClass hM (f ≫ g) = homClass hM f ≫ homClass hM g :=
  (Truncated.HomotopyCategory.homMk_comp_homMk
    (((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.map
      (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj)).toTruncated).symm

theorem homClass_id (X : PresentableFamily.subcategory.{w, u}.Obj) :
    homClass hM (𝟙 X) = 𝟙 (familyClass hM X) := by
  refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_id
    (V := (truncation 2).obj (symmetricMonoidal hM).total) _)
  refine congrArg Truncated.HomotopyCategory.homMk ?_
  exact congrArg Edge.toTruncated ((congrArg
    (Edge.map · (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj))
      (nerve.edgeMk_id X)).trans
    (Edge.map_id _ (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj)))

/-- A family lies over the pointed set of its indices. -/
theorem homotopyIndex_obj_familyClass (X : PresentableFamily.subcategory.{w, u}.Obj) :
    (homotopyIndex proj.{w, u}).obj (familyClass hM X) = FinPtd.of X.1 :=
  rfl

/-- A morphism of families lies over its map of pointed sets. -/
theorem homotopyIndex_map_homClass {X Y : PresentableFamily.subcategory.{w, u}.Obj} (f : X ⟶ Y) :
    Arrow.mk ((homotopyIndex proj.{w, u}).map (homClass hM f)) =
      Arrow.mk (show FinPtd.of.{u + 1} X.1 ⟶ FinPtd.of Y.1 from CatFamily.index f.1) := by
  refine (congrArg Arrow.mk (homotopyIndex_map_edgeClass (symmetricMonoidal hM) _)).trans ?_
  apply ComposableArrows.arrowEquiv.symm.injective
  refine (mk₁_arrowBelow _ _).trans ?_
  exact proj_app_edge_ofNerve f

/-- An object given by a one member family. -/
abbrev familyColour (T : PresentableObj.{w, u}) :
    Colour (homotopyIndex (symmetricMonoidal hM).proj) :=
  ⟨familyClass hM (PresentableFamily.single T), homotopyIndex_obj_familyClass hM _⟩

/-- The selection of the class of a morphism to a one member family. -/
theorem selection_homClass {X : PresentableFamily.subcategory.{w, u}.Obj}
    {T : PresentableObj.{w, u}} (f : X ⟶ PresentableFamily.single T) :
    selection (x := familyColour hM T) (homClass hM f) =
      (show FinPtd.of.{u + 1} X.1 ⟶ FinPtd.of 1 from CatFamily.index f.1) := by
  obtain ⟨h₁, h₂, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (homotopyIndex_map_homClass hM f)
  change (homotopyIndex proj.{w, u}).map (homClass hM f) ≫ _ = _
  rw [h]
  exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _))

variable (T X : PresentableObj.{w, u}) (s : T.carrier _⦋0⦌)

/-- The family of two. -/
abbrev pairFamily : PresentableFamily.subcategory.{w, u}.Obj :=
  PresentableFamily.ofFn ![T, X]

/-- The family of none. -/
abbrev emptyFamily : PresentableFamily.subcategory.{w, u}.Obj :=
  PresentableFamily.ofFn (Fin.elim0 : Fin 0 → PresentableObj.{w, u})

/-- The morphism of the object. -/
def objectHom : emptyFamily.{w, u} ⟶ PresentableFamily.single T :=
  familyHom (Fin.elim0 : Fin 0 → PresentableObj.{w, u}) (fun _ : Fin 1 => T)
    (FinPtd.fold.{u} 0) (fun _ => SSet.const s) fun _ i => i.1.elim0

/-- The morphism that forgets the member. -/
def dropHom : PresentableFamily.single X ⟶ emptyFamily.{w, u} :=
  familyHom (fun _ : Fin 1 => X) (Fin.elim0 : Fin 0 → PresentableObj.{w, u})
    (fun _ => none) (fun j => j.elim0) fun j => j.elim0

/-- The operations of the morphism that pairs with the object. -/
def insertOperation : (j : Fin 2) →
    (piSSet (fun _ : {i : Fin 1 // (fun _ : Fin 1 => some (1 : Fin 2)) i = some j} => X.carrier) ⟶
      (![T, X] j).carrier) := fun j => match j with
  | 0 => SSet.const s
  | 1 => piSSetProj (X := fun _ : {i : Fin 1 //
      (fun _ : Fin 1 => some (1 : Fin 2)) i = some (1 : Fin 2)} => X.carrier) ⟨0, rfl⟩

/-- The morphism that pairs with the object. -/
def insertHom : PresentableFamily.single X ⟶ pairFamily T X :=
  familyHom (fun _ : Fin 1 => X) ![T, X] (fun _ => some (1 : Fin 2)) (insertOperation T X s)
    fun j q x => by
      obtain ⟨q, hq⟩ := q
      obtain rfl : (1 : Fin 2) = j := Option.some.inj hq
      obtain rfl : q = 0 := Subsingleton.elim (α := Fin 1) _ _
      change SSet.PreservesSmallColimits.{w} (_ ≫ piSSetProj (X := fun _ : {i : Fin 1 //
        some (1 : Fin 2) = some (1 : Fin 2)} => X.carrier) ⟨0, rfl⟩)
      rw [piSSetInsert_proj_self]
      exact PresentableObj.preservesSmallColimits_id _

variable {T X}

theorem insertHom_comp_memberHom_zero :
    insertHom T X s ≫ PresentableFamily.memberHom (pairFamily T X) 0 =
      dropHom X ≫ objectHom T s := by
  refine Subtype.ext (CatFamily.hom_ext_of_operation (funext fun i => ?_) fun j c x => ?_)
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine (CatFamily.operation_comp_app _ _ _ c x).trans ?_
    refine Eq.trans ?_ (CatFamily.operation_comp_app _ _ _ c _).symm
    refine (ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk _ _ _) c) _).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app
      (CatFamily.operation_homMk _ _ _) c) _).symm
    change (CatFamily.operation (CatFamily.homMk
      (PresentableFamily.toCatFamily (PresentableFamily.single X))
      (PresentableFamily.toCatFamily (pairFamily T X)) (fun _ => some (1 : Fin 2))
      (insertOperation T X s)) (0 : Fin 2)).app c
      ((CatFamily.restrictInputs (PresentableFamily.toCatFamily (PresentableFamily.single X))
        (fun _ => some (1 : Fin 2)) (PresentableFamily.keepIndex (0 : Fin 2)) (0 : Fin 1)
        ⟨(0 : Fin 2), rfl⟩).app c x) = _
    exact ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk _ _ _) c) _

theorem insertHom_comp_memberHom_one :
    insertHom T X s ≫ PresentableFamily.memberHom (pairFamily T X) 1 =
      𝟙 (PresentableFamily.single X) := by
  refine Subtype.ext (CatFamily.hom_ext_of_operation (funext fun i => ?_) fun j c x => ?_)
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · refine (CatFamily.operation_comp_app _ _ j c x).trans ?_
    refine (ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk _ _ j) c) _).trans ?_
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change (CatFamily.operation (CatFamily.homMk
      (PresentableFamily.toCatFamily (PresentableFamily.single X))
      (PresentableFamily.toCatFamily (pairFamily T X)) (fun _ => some (1 : Fin 2))
      (insertOperation T X s)) (1 : Fin 2)).app c
      ((CatFamily.restrictInputs (PresentableFamily.toCatFamily (PresentableFamily.single X))
        (fun _ => some (1 : Fin 2)) (PresentableFamily.keepIndex (1 : Fin 2)) (0 : Fin 1)
        ⟨(1 : Fin 2), rfl⟩).app c x) = _
    refine (ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk _ _ _) c) _).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app (CatFamily.operation_id
      (PresentableFamily.toCatFamily (PresentableFamily.single X)) (0 : Fin 1)) c) _).symm
    rfl

/-- Tensoring the map of an object with `X` is invertible exactly when the composite of pairing
with the object and a universal map of two variables is. -/
theorem isIso_whiskerRight_iff_isIso_homClass
    (e : 𝟙_ (Colours (isOperatorCategory_homotopyIndex (symmetricMonoidal hM))) ⟶ familyColour hM T)
    (he : unitOp (isOperatorCategory_homotopyIndex (symmetricMonoidal hM))
      (familyClass hM emptyFamily.{w, u}) ≫ e.1 = homClass hM (objectHom T s))
    {W : PresentableObj.{w, u}} (b : pairFamily T X ⟶ PresentableFamily.single W)
    (hidx : CatFamily.index b.1 = fun _ => some (0 : Fin 1))
    (hb : IsCoCartesianEdge proj.{w, u}
      ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ b))) :
    IsIso (e ▷ familyColour hM X) ↔ IsIso (homClass hM (insertHom T X s ≫ b)) := by
  let hP := isOperatorCategory_homotopyIndex (symmetricMonoidal hM)
  let cX := familyColour hM X
  let m₀ : familyClass hM (pairFamily T X) ⟶ (familyColour hM T).1 :=
    homClass hM (PresentableFamily.memberHom (pairFamily T X) 0)
  let m₁ : familyClass hM (pairFamily T X) ⟶ cX.1 :=
    homClass hM (PresentableFamily.memberHom (pairFamily T X) 1)
  have hm : ∀ {Y : PresentableFamily.subcategory.{w, u}.Obj} {Z : PresentableObj.{w, u}}
      (f : Y ⟶ PresentableFamily.single Z), PresentableFamily.IsUniversalHom f →
        Operators.IsUniversalArrow (homotopyIndex proj.{w, u}) (homClass hM f) := fun f hf =>
    isUniversalArrow_edgeClass (symmetricMonoidal hM) (isCoCartesianEdge_of_isUniversalHom f hf)
  have s₀ : selection (x := familyColour hM T) m₀ =
      (show FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 from
        CatFamily.index (PresentableFamily.memberHom (pairFamily T X) 0).1) :=
    selection_homClass hM _
  have s₁ : selection (x := cX) m₁ =
      (show FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 from
        CatFamily.index (PresentableFamily.memberHom (pairFamily T X) 1).1) :=
    selection_homClass hM _
  have H : Disjoint (selection (x := familyColour hM T) m₀) (selection (x := cX) m₁) := by
    rw [s₀, s₁]
    intro k
    fin_cases k
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hsel : selection (x := familyColour hM W) (homClass hM b) =
      union (selection (x := familyColour hM T) m₀) (selection (x := cX) m₁) := by
    rw [s₀, s₁]
    refine ((selection_homClass hM b).trans hidx).trans ?_
    funext k
    fin_cases k <;> rfl
  have c₀ : homClass hM (insertHom T X s) ≫ m₀ =
      homClass hM (dropHom X) ≫ homClass hM (objectHom T s) :=
    (homClass_comp hM (insertHom T X s) (PresentableFamily.memberHom (pairFamily T X) 0)).symm.trans
      ((congrArg (fun f => homClass hM f) (insertHom_comp_memberHom_zero (X := X) s)).trans
        (homClass_comp hM (dropHom X) (objectHom T s)))
  have c₁ : homClass hM (insertHom T X s) ≫ m₁ = 𝟙 cX.1 :=
    (homClass_comp hM (insertHom T X s) (PresentableFamily.memberHom (pairFamily T X) 1)).symm.trans
      ((congrArg (fun f => homClass hM f) (insertHom_comp_memberHom_one (X := X) s)).trans
        (homClass_id hM _))
  have d₀ := comp_unitOp hP (homClass hM (dropHom X))
  have h₀ : homClass hM (insertHom T X s) ≫ m₀ = unitOp hP cX.1 ≫ e.1 :=
    c₀.trans ((congrArg (homClass hM (dropHom X) ≫ ·) he).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.1) d₀)))
  refine (isIso_whiskerRight_iff (hP := hP) (y := familyColour hM W) e H
    (hm _ (PresentableFamily.isUniversalHom_memberHom _ 0))
    (hm _ (PresentableFamily.isUniversalHom_memberHom _ 1))
    (isUniversalArrow_edgeClass (symmetricMonoidal hM)
      (e := (nerve.edgeMk b).map (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj)) hb) hsel h₀ c₁).trans ?_
  exact iff_of_eq (congrArg IsIso (homClass_comp hM _ _).symm)

end PrLTensor

end InfinityCat
