import Canon.CategoryTheory.Bicategory.Monoidal.GrayMonoid
import Canon.Models.GradedLineF2Bicat

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.GrayMonoidSanity

universe w v u w₁ v₁ u₁

/-- The single object of the word model. -/
structure WordPt : Type where
  /-- The point. -/
  pt : Unit

/-- 1-cells of the word model, words in `Bool`. -/
structure WordArr (a b : WordPt) : Type where
  /-- The word. -/
  w : List Bool

/-- One 2-cell between any two 1-cells of the word model. -/
instance (a b : WordPt) : Category.{0} (WordArr a b) where
  Hom _ _ := PUnit.{1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- The word model. -/
instance : Bicategory.{0, 0} WordPt where
  Hom := WordArr
  id _ := ⟨[]⟩
  comp f g := ⟨f.w ++ g.w⟩
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  leftUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  rightUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- The point of the word model. -/
def wpt : WordPt := ⟨()⟩

/-- A word as a 1-cell. -/
def word (l : List Bool) : wpt ⟶ wpt := ⟨l⟩

/-- The tensor of the word model, concatenation of the two words. -/
def wordTensor : WordPt × WordPt ⥤ᵖ WordPt where
  obj _ := wpt
  map f := ⟨f.1.w ++ f.2.w⟩
  map₂ _ := PUnit.unit
  mapId _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  mapComp _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- Strong transformations into the word model. -/
def wordTrans {X : Type} [Bicategory.{0, 0} X] (F G : X ⥤ᵖ WordPt) : F ⟶ G where
  app _ := ⟨[]⟩
  naturality _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- Equivalences of pseudofunctors into the word model. -/
def wordEquiv {X : Type} [Bicategory.{0, 0} X] (F G : X ⥤ᵖ WordPt) : Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := wordTrans F G) (g := wordTrans G F)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩) fun _ => rfl)

/-- Tensor and associator of the word model. -/
def wordS : TensorAssociator WordPt := ⟨wordTensor, wordEquiv _ _⟩

/-- Test (order): in the word model the nudged tensor of `f = [true]` and `g = [false]` is
`(A ⊗ g) ≫ (f ⊗ D) = [false, true]`: first the map on the right. -/
theorem nudgeHom_word : wordS.nudgeHom (word [true]) (word [false]) = word [false, true] := rfl

/-- Non-instance: the nudged tensor is not the tensor `f ⊗ g = [true, false]` of the pair when
interchange is not strict. -/
theorem nudgeHom_word_ne_tensorHom :
    wordS.nudgeHom (word [true]) (word [false]) ≠ wordS.tensorHom (word [true]) (word [false]) :=
  show (⟨[false, true]⟩ : WordArr wpt wpt) ≠ ⟨[true, false]⟩ by
    intro h
    cases h

section Functoriality

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (S : TensorAssociator B)
  {A A' C D : B}

/-- Characterisation: the nudged tensor of identity 2-morphisms is the identity. -/
theorem nudgeMap₂_id (f : A ⟶ A') (g : C ⟶ D) :
    S.nudgeMap₂ (𝟙 f) (𝟙 g) = 𝟙 (S.nudgeHom f g) := by
  show ((Prod.sectR A B).toPseudofunctor.comp S.tensor).map₂ (𝟙 g) ▷ _ ≫
      _ ◁ ((Prod.sectL B D).toPseudofunctor.comp S.tensor).map₂ (𝟙 f) =
    𝟙 (((Prod.sectR A B).toPseudofunctor.comp S.tensor).map g ≫
      ((Prod.sectL B D).toPseudofunctor.comp S.tensor).map f)
  simp only [PrelaxFunctor.map₂_id]
  erw [id_whiskerRight, whiskerLeft_id, Category.comp_id]

/-- Characterisation: the nudged tensor of 2-morphisms preserves vertical composition (the
interchange law of the nudged tensor). -/
theorem nudgeMap₂_comp {f f' f'' : A ⟶ A'} {g g' g'' : C ⟶ D} (α : f ⟶ f') (α' : f' ⟶ f'')
    (β : g ⟶ g') (β' : g' ⟶ g'') :
    S.nudgeMap₂ (α ≫ α') (β ≫ β') = S.nudgeMap₂ α β ≫ S.nudgeMap₂ α' β' := by
  show ((Prod.sectR A B).toPseudofunctor.comp S.tensor).map₂ (β ≫ β') ▷ _ ≫
      _ ◁ ((Prod.sectL B D).toPseudofunctor.comp S.tensor).map₂ (α ≫ α') =
    (((Prod.sectR A B).toPseudofunctor.comp S.tensor).map₂ β ▷ _ ≫
      _ ◁ ((Prod.sectL B D).toPseudofunctor.comp S.tensor).map₂ α) ≫
    (((Prod.sectR A B).toPseudofunctor.comp S.tensor).map₂ β' ▷ _ ≫
      _ ◁ ((Prod.sectL B D).toPseudofunctor.comp S.tensor).map₂ α')
  simp only [PrelaxFunctor.map₂_comp, Category.assoc]
  erw [comp_whiskerRight, whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]

end Functoriality

/-- Objects of the thin model on a type `A`. -/
@[ext] structure ThinPt (A : Type) : Type where
  /-- The element of `A`. -/
  val : A

/-- 1-cells of the thin model, equalities of objects. -/
structure ThinArr {A : Type} (a b : ThinPt A) : Type where
  /-- The equality of source and target. -/
  eq : a = b

/-- One 2-cell between any two 1-cells. -/
instance {A : Type} (a b : ThinPt A) : Category.{0} (ThinArr a b) where
  Hom _ _ := PUnit.{1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- The invertible 2-cell between any two 1-cells of the thin model. -/
def tIso {A : Type} {a b : ThinPt A} (f g : ThinArr a b) : f ≅ g :=
  ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- The thin bicategory. -/
instance {A : Type} : Bicategory.{0, 0} (ThinPt A) where
  Hom := ThinArr
  id _ := ⟨rfl⟩
  comp f g := ⟨f.eq.trans g.eq⟩
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := tIso _ _
  leftUnitor _ := tIso _ _
  rightUnitor _ := tIso _ _

/-- The pseudofunctor of thin models induced by a map of objects. -/
def tMap {A A' : Type} (φ : A → A') : ThinPt A ⥤ᵖ ThinPt A' where
  obj a := ⟨φ a.val⟩
  map f := ⟨by rw [f.eq]⟩
  map₂ _ := PUnit.unit
  mapId _ := tIso _ _
  mapComp _ _ := tIso _ _

/-- The pseudofunctor `ThinPt A × ThinPt A ⥤ᵖ ThinPt A'` induced by a binary map. -/
def tProdMap {A A' : Type} (φ : A → A → A') : ThinPt A × ThinPt A ⥤ᵖ ThinPt A' where
  obj x := ⟨φ x.1.val x.2.val⟩
  map f := ⟨by rw [f.1.eq, f.2.eq]⟩
  map₂ _ := PUnit.unit
  mapId _ := tIso _ _
  mapComp _ _ := tIso _ _

/-- Strong transformations into the thin model. -/
def tTrans {X : Type*} [Bicategory X] {A : Type} {F G : X ⥤ᵖ ThinPt A}
    (hc : ∀ a, F.obj a = G.obj a) : F ⟶ G where
  app a := ⟨hc a⟩
  naturality _ := tIso _ _

/-- Equivalences of pseudofunctors into the thin model. -/
def tEquiv {X : Type*} [Bicategory X] {A : Type} (F G : X ⥤ᵖ ThinPt A)
    (hc : ∀ a, F.obj a = G.obj a) : Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := tTrans hc) (g := tTrans fun a => (hc a).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => tIso _ _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => tIso _ _) fun _ => rfl)

variable (A : Type) [AddMonoid A]

/-- The monoidal bicategory of the thin model (tensor `+`, unit `0`). -/
def tM : MonoidalBicategory (ThinPt A) where
  toTensorAssociator := ⟨tProdMap (· + ·), tEquiv _ _ fun _ => ThinPt.ext (add_assoc _ _ _)⟩
  pentagonator := ⟨fun _ _ _ _ => tIso _ _, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := ⟨⟨0⟩, tEquiv _ _ fun _ => ThinPt.ext (zero_add _),
    tEquiv _ _ fun _ => ThinPt.ext (add_zero _)⟩
  twoUnitors := ⟨fun _ _ => tIso _ _, fun _ _ => rfl, fun _ _ => tIso _ _,
    fun _ _ => rfl, fun _ _ => tIso _ _, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

variable {A}

/-- The hom-categories of the thin model are zero categories (one 2-cell, the zero of the
group `PUnit`). -/
instance {A : Type} (a b : ThinPt A) : Preadditive (a ⟶ b) where
  homGroup _ _ := inferInstanceAs (AddCommGroup PUnit)
  add_comp _ _ _ _ _ _ := rfl
  comp_add _ _ _ _ _ _ := rfl

/-- The hom-categories of the thin model are `k`-linear (over the zero space `PUnit`). -/
instance {A : Type} (k : Type w) [Field k] (a b : ThinPt A) : Linear k (a ⟶ b) where
  homModule _ _ := inferInstanceAs (Module k PUnit)
  smul_comp _ _ _ _ _ _ := rfl
  comp_smul _ _ _ _ _ _ := rfl

/-- The thin model on `ℕ` has distinct objects (it is not the point). -/
theorem tM_zero_ne_one : (⟨0⟩ : ThinPt ℕ) ≠ ⟨1⟩ :=
  fun h => Nat.zero_ne_one (congrArg ThinPt.val h)

/-- The tensor of the thin model on `ℕ` is addition, `1 ⊗ 1 = 2`. -/
theorem tM_tensorObj_one_one : (tM ℕ).tensorObj ⟨1⟩ ⟨1⟩ = ⟨2⟩ := rfl

section GradedLine

open scoped Canon.Models.GradedLineF2Bicat

open Canon.Models.GradedLineF2Bicat (K LinePt v lM)

/-- Identification: the tensor `lM` adds degrees, `A ⊗ B` has degree `deg A + deg B`. -/
theorem lM_tensorObj (A B : LinePt) : lM.tensorObj A B = ⟨A.deg + B.deg⟩ := rfl

/-- Identification: on 2-cells the tensor of `lM` is the product of scalars of `𝔽₂`. -/
theorem lM_tensor_map₂ {a b : LinePt} {f g : a ⟶ b} (x y : f ⟶ g) :
    v (lM.tensor.map₂ (f := ((f, f) : (a, a) ⟶ (b, b))) (g := (g, g)) (x ×ₘ y)) = v x * v y :=
  rfl

/-- First theorem at the term: in `lM` the nudged tensor of two 2-cells is the product of their
scalars, `v (α ⊗ β) = v α * v β`. -/
theorem lM_nudgeMap₂ {A A' C D : LinePt} {f f' : A ⟶ A'} {g g' : C ⟶ D} (α : f ⟶ f')
    (β : g ⟶ g') : v (lM.nudgeMap₂ α β) = v α * v β := by
  change ((1 : K) * v β) * (v α * 1) = v α * v β
  ring

/-- Separation from the thin model: the identity 2-cell of `lM` is not
zero, while every 2-cell of the thin model is zero. -/
theorem lM_separation (a : LinePt) (b : ThinPt ℕ) :
    (𝟙 (𝟙 a) : 𝟙 a ⟶ 𝟙 a) ≠ 0 ∧ ∀ x : 𝟙 b ⟶ 𝟙 b, x = 0 :=
  ⟨(by decide : (1 : K) ≠ 0), fun _ => rfl⟩

end GradedLine

end CategoryTheory.Bicategory.GrayMonoidSanity
