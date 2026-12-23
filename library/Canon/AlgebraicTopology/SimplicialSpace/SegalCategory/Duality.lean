import Canon.AlgebraicTopology.SimplicialSpace.Segal
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.IsomorphismClasses


universe u

open CategoryTheory Opposite Simplicial SimplexCategory

namespace CategoryTheory.SimplicialObject

def iterated (B : Cat.{u, u + 1}) : ℕ → Cat.{u, u + 1} := fun n => match n with
  | 0 => B
  | n + 1 => Cat.of (SimplicialObject (iterated B n))

def iteratedMap {B B' : Cat.{u, u + 1}} (F : B ⥤ B') : (n : ℕ) → iterated B n ⥤ iterated B' n :=
  fun n => match n with
  | 0 => F
  | n + 1 => (whiskering _ _).obj (iteratedMap F n)

end CategoryTheory.SimplicialObject

namespace CategoryTheory.NFoldSimplicialObject

def insertCoordinateEquivalence (n : ℕ) :
    SimplexCategoryᵒᵖ × (Fin n → SimplexCategoryᵒᵖ) ≌ (Fin (n + 1) → SimplexCategoryᵒᵖ) :=
  Equivalence.changeFunctor (G := insertCoordinate 0)
    { functor := Functor.pi' (Fin.cons (Prod.fst _ _) fun j => Prod.snd _ _ ⋙ Pi.eval _ j)
      inverse := (Pi.eval _ 0).prod' (Functor.pi' fun j => Pi.eval _ j.succ)
      unitIso := Iso.refl _
      counitIso := NatIso.ofComponents (fun y => Pi.isoMk fun i =>
        eqToIso (by induction i using Fin.cases <;> rfl)) (by
        intro y y' f
        funext i
        induction i using Fin.cases <;> rfl)
      functor_unitIso_comp := by
        intro x
        funext i
        induction i using Fin.cases <;> rfl }
    (eqToIso (by unfold insertCoordinate; rw [Fin.insertNth_zero']))

end CategoryTheory.NFoldSimplicialObject

namespace CategoryTheory.SimplicialObject

def iteratedEquivalence (B : Cat.{u, u + 1}) (n : ℕ) :
    iterated B n ≌ NFoldSimplicialObject n B :=
  match n with
  | 0 =>
    { functor := Functor.const _
      inverse := (evaluation _ _).obj finZeroElim
      unitIso := Iso.refl _
      counitIso := NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ =>
        X.mapIso (Pi.isoMk finZeroElim)) (fun _ =>
          (Category.id_comp _).trans ((congrArg X.map (funext fun i => i.elim0)).trans
            (X.map_comp _ _)))) (fun x => by ext; exact (x.naturality _).symm)
      functor_unitIso_comp := fun _ => by ext; exact Category.id_comp _ }
  | n + 1 => (iteratedEquivalence B n).congrRight.trans
      (Functor.currying.trans (NFoldSimplicialObject.insertCoordinateEquivalence n).congrLeft)

end CategoryTheory.SimplicialObject

namespace CategoryTheory.SegalCategory

abbrev Precat (n : ℕ) : Cat.{u, u + 1} := SimplicialObject.iterated (Cat.of SSet.{u}) n

def inclusion (n : ℕ) : SimplicialObject.iterated (Cat.of (Type u)) n ⥤ Precat.{u} n :=
  SimplicialObject.iteratedMap (SimplicialObject.const (Type u)) n

def truncation (n : ℕ) : Precat.{u} n ⥤ SimplicialObject.iterated (Cat.of (Type u)) n :=
  SimplicialObject.iteratedMap SSet.π₀Functor n

def objects : (n : ℕ) → Precat.{u} n ⥤ Type u := fun n => match n with
  | 0 => (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)
  | n + 1 => (evaluation SimplexCategoryᵒᵖ (Precat.{u} n)).obj (op ⦋0⦌) ⋙ objects n

def iterHom : (k : ℕ) → {m : ℕ} → Precat.{u} (m + k) ⥤ Precat.{u} m :=
  fun k {m} => match k, m with
  | 0, _ => 𝟭 _
  | k + 1, m => (evaluation SimplexCategoryᵒᵖ (Precat.{u} (m + k))).obj (op ⦋1⦌) ⋙ iterHom k

def KMorphism (k : ℕ) {m : ℕ} (X : Precat.{u} (m + k)) : Type u :=
  (objects m).obj ((iterHom k).obj X)

def π₀ : (n : ℕ) → Precat.{u} n ⥤ Type u := fun n => match n with
  | 0 => SSet.π₀Functor
  | n + 1 => (SimplicialObject.whiskering _ _).obj (π₀ n) ⋙ SSet.hoFunctor ⋙ isomorphismClasses

def toπ₀ : (n : ℕ) → (X : Precat.{u} n) → (objects n).obj X → (π₀ n).obj X :=
  fun n X v => match n, X, v with
  | 0, X, v => SSet.π₀.mk (X := X) v
  | n + 1, X, v => _root_.Quotient.mk (isIsomorphicSetoid _) ((SSet.hoFunctor.obj.equiv
      (((SimplicialObject.whiskering _ _).obj (π₀ n)).obj X)).symm
        (toπ₀ n (((evaluation SimplexCategoryᵒᵖ (Precat.{u} n)).obj (op ⦋0⦌)).obj X) v))

def homotopyBisimplicial (m : ℕ) : Precat.{u} (m + 2) ⥤ SimplicialObject SSet.{u} :=
  (SimplicialObject.whiskering _ _).obj ((SimplicialObject.whiskering _ _).obj (π₀ m))

variable (T : SimplicialObject SSet.{u})

def Obj : Type u := (T _⦋0⦌) _⦋0⦌

def src (x : (T _⦋1⦌) _⦋0⦌) : Obj T := (T.δ 1).app (op ⦋0⦌) x
@[inherit_doc src]
def tgt (x : (T _⦋1⦌) _⦋0⦌) : Obj T := (T.δ 0).app (op ⦋0⦌) x

abbrev homProp (a b : Obj T) : ObjectProperty (SSet.hoFunctor.obj (T _⦋1⦌)) := fun x =>
  src T (SSet.hoFunctor.obj.equiv _ x) = a ∧ tgt T (SSet.hoFunctor.obj.equiv _ x) = b

abbrev triProp (a b c : Obj T) : ObjectProperty (SSet.hoFunctor.obj (T _⦋2⦌)) := fun σ =>
  homProp T a b ((SSet.hoFunctor.map (T.δ 2)).toFunctor.obj σ) ∧
    homProp T b c ((SSet.hoFunctor.map (T.δ 0)).toFunctor.obj σ) ∧
    homProp T a c ((SSet.hoFunctor.map (T.δ 1)).toFunctor.obj σ)

def edge₀₁ (a b c : Obj T) :
    (triProp T a b c).FullSubcategory ⥤ (homProp T a b).FullSubcategory :=
  (homProp T a b).lift ((triProp T a b c).ι ⋙ (SSet.hoFunctor.map (T.δ 2)).toFunctor)
    fun σ => σ.property.1
@[inherit_doc edge₀₁]
def edge₁₂ (a b c : Obj T) :
    (triProp T a b c).FullSubcategory ⥤ (homProp T b c).FullSubcategory :=
  (homProp T b c).lift ((triProp T a b c).ι ⋙ (SSet.hoFunctor.map (T.δ 0)).toFunctor)
    fun σ => σ.property.2.1
@[inherit_doc edge₀₁]
def edge₀₂ (a b c : Obj T) :
    (triProp T a b c).FullSubcategory ⥤ (homProp T a c).FullSubcategory :=
  (homProp T a c).lift ((triProp T a b c).ι ⋙ (SSet.hoFunctor.map (T.δ 1)).toFunctor)
    fun σ => σ.property.2.2

structure HomotopyBicategory where
  [bicat : Bicategory.{u, u} (Obj T)]
  homEquiv (a b : Obj T) : (a ⟶ b) ≌ (homProp T a b).FullSubcategory
  idIso (a : Obj T) (x : (homProp T a a).FullSubcategory)
    (hx : SSet.hoFunctor.obj.equiv _ x.obj = (T.σ 0).app (op ⦋0⦌) a) :
    (homEquiv a a).inverse.obj x ≅ 𝟙 a
  compIso (a b c : Obj T) :
    (edge₀₁ T a b c ⋙ (homEquiv a b).inverse).prod' (edge₁₂ T a b c ⋙ (homEquiv b c).inverse) ⋙
      Functor.uncurry.obj (Bicategory.precomposing _ _ _) ≅ edge₀₂ T a b c ⋙ (homEquiv a c).inverse
  associator_compIso (a b c d : Obj T) (τ : (T _⦋3⦌) _⦋0⦌)
    (h₀ : triProp T b c d ((SSet.hoFunctor.obj.equiv _).symm ((T.δ 0).app (op ⦋0⦌) τ)))
    (h₁ : triProp T a c d ((SSet.hoFunctor.obj.equiv _).symm ((T.δ 1).app (op ⦋0⦌) τ)))
    (h₂ : triProp T a b d ((SSet.hoFunctor.obj.equiv _).symm ((T.δ 2).app (op ⦋0⦌) τ)))
    (h₃ : triProp T a b c ((SSet.hoFunctor.obj.equiv _).symm ((T.δ 3).app (op ⦋0⦌) τ))) :
    Bicategory.whiskerRight ((compIso a b c).hom.app ⟨_, h₃⟩)
        ((homEquiv c d).inverse.obj ((edge₁₂ T b c d).obj ⟨_, h₀⟩)) ≫
      Bicategory.whiskerRight ((homEquiv a c).inverse.map (eqToHom
        (X := (edge₀₂ T a b c).obj ⟨_, h₃⟩)
        (Y := (edge₀₁ T a c d).obj ⟨_, h₁⟩)
        (ObjectProperty.FullSubcategory.ext (congrArg (SSet.hoFunctor.obj.equiv _).symm
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (T.δ_comp_δ (n := 1) (i := 1) (j := 2) (by decide)) (op ⦋0⦌)) τ :))))) _ ≫
      Bicategory.whiskerLeft _ ((homEquiv c d).inverse.map (eqToHom
        (X := (edge₁₂ T b c d).obj ⟨_, h₀⟩)
        (Y := (edge₁₂ T a c d).obj ⟨_, h₁⟩)
        (ObjectProperty.FullSubcategory.ext (congrArg (SSet.hoFunctor.obj.equiv _).symm
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (T.δ_comp_δ (n := 1) (i := 0) (j := 0) (by decide)) (op ⦋0⦌)) τ :).symm)))) ≫
      (compIso a c d).hom.app ⟨_, h₁⟩ ≫
      (homEquiv a d).inverse.map (eqToHom (X := (edge₀₂ T a c d).obj ⟨_, h₁⟩)
        (Y := (edge₀₂ T a b d).obj ⟨_, h₂⟩)
        (ObjectProperty.FullSubcategory.ext (congrArg (SSet.hoFunctor.obj.equiv _).symm
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (T.δ_comp_δ (n := 1) (i := 1) (j := 1) (by decide)) (op ⦋0⦌)) τ :).symm))) =
    (Bicategory.associator _ _ _).hom ≫
      Bicategory.whiskerLeft _ (Bicategory.whiskerRight ((homEquiv b c).inverse.map (eqToHom
          (X := (edge₁₂ T a b c).obj ⟨_, h₃⟩)
          (Y := (edge₀₁ T b c d).obj ⟨_, h₀⟩)
          (ObjectProperty.FullSubcategory.ext (congrArg (SSet.hoFunctor.obj.equiv _).symm
            (ConcreteCategory.congr_hom (NatTrans.congr_app
              (T.δ_comp_δ (n := 1) (i := 0) (j := 2) (by decide)) (op ⦋0⦌)) τ :))))) _ ≫
        (compIso b c d).hom.app ⟨_, h₀⟩) ≫
      Bicategory.whiskerRight ((homEquiv a b).inverse.map (eqToHom
        (X := (edge₀₁ T a b c).obj ⟨_, h₃⟩)
        (Y := (edge₀₁ T a b d).obj ⟨_, h₂⟩)
        (ObjectProperty.FullSubcategory.ext (congrArg (SSet.hoFunctor.obj.equiv _).symm
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (T.δ_comp_δ (n := 1) (i := 2) (j := 2) (by decide)) (op ⦋0⦌)) τ :))))) _ ≫
      Bicategory.whiskerLeft _ ((homEquiv b d).inverse.map (eqToHom
        (X := (edge₀₂ T b c d).obj ⟨_, h₀⟩)
        (Y := (edge₁₂ T a b d).obj ⟨_, h₂⟩)
        (ObjectProperty.FullSubcategory.ext (congrArg (SSet.hoFunctor.obj.equiv _).symm
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (T.δ_comp_δ (n := 1) (i := 0) (j := 1) (by decide)) (op ⦋0⦌)) τ :).symm)))) ≫
      (compIso a b d).hom.app ⟨_, h₂⟩
  leftUnitor_compIso (a b : Obj T) (x : (T _⦋1⦌) _⦋0⦌)
    (h : triProp T a a b ((SSet.hoFunctor.obj.equiv _).symm ((T.σ 0).app (op ⦋0⦌) x)))
    (hx : src T x = a) :
    (compIso a a b).hom.app ⟨_, h⟩ =
      Bicategory.whiskerRight (idIso a ((edge₀₁ T a a b).obj ⟨_, h⟩)
        (hx ▸ (ConcreteCategory.congr_hom (NatTrans.congr_app
          (T.δ_comp_σ_of_gt (n := 0) (i := 1) (j := 0) (by decide)) (op ⦋0⦌)) x :))).hom _ ≫
      (Bicategory.leftUnitor _).hom ≫
      (homEquiv a b).inverse.map (eqToHom
        (ObjectProperty.FullSubcategory.ext (congrArg (SSet.hoFunctor.obj.equiv _).symm
          ((ConcreteCategory.congr_hom (NatTrans.congr_app
            (T.δ_comp_σ_self (n := 1) (i := 0)) (op ⦋0⦌)) x :).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (T.δ_comp_σ_succ (n := 1) (i := 0)) (op ⦋0⦌)) x :).symm))))
  rightUnitor_compIso (a b : Obj T) (x : (T _⦋1⦌) _⦋0⦌)
    (h : triProp T a b b ((SSet.hoFunctor.obj.equiv _).symm ((T.σ 1).app (op ⦋0⦌) x)))
    (hx : tgt T x = b) :
    (compIso a b b).hom.app ⟨_, h⟩ =
      Bicategory.whiskerLeft _ (idIso b ((edge₁₂ T a b b).obj ⟨_, h⟩)
        (hx ▸ (ConcreteCategory.congr_hom (NatTrans.congr_app
          (T.δ_comp_σ_of_le (n := 0) (i := 0) (j := 0) (by decide)) (op ⦋0⦌)) x :))).hom ≫
      (Bicategory.rightUnitor _).hom ≫
      (homEquiv a b).inverse.map (eqToHom
        (ObjectProperty.FullSubcategory.ext (congrArg (SSet.hoFunctor.obj.equiv _).symm
          ((ConcreteCategory.congr_hom (NatTrans.congr_app
            (T.δ_comp_σ_succ (n := 1) (i := 1)) (op ⦋0⦌)) x :).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (T.δ_comp_σ_self (n := 1) (i := 1)) (op ⦋0⦌)) x :).symm))))

def HomotopyBicategory.oneCell {T : SimplicialObject SSet.{u}} (H : HomotopyBicategory T)
    (x : (T _⦋1⦌) _⦋0⦌) :
    letI := H.bicat; src T x ⟶ tgt T x :=
  letI := H.bicat
  (H.homEquiv _ _).inverse.obj ⟨(SSet.hoFunctor.obj.equiv _).symm x,
    congrArg (src T) (Equiv.apply_symm_apply _ x), congrArg (tgt T) (Equiv.apply_symm_apply _ x)⟩

abbrev KthLevelBicategory (k : ℕ) {m : ℕ} (X : Precat.{u} (m + 2 + k)) :=
  HomotopyBicategory ((iterHom k ⋙ homotopyBisimplicial m).obj X)

def OneMorphism {m : ℕ} (Z : Precat.{u} (m + 1)) : Type u :=
  (objects m).obj (((evaluation SimplexCategoryᵒᵖ (Precat.{u} m)).obj (op ⦋1⦌)).obj Z)

def KthLevelBicategory.cell {k m : ℕ} {X : Precat.{u} (m + 2 + k)} (H : KthLevelBicategory k X)
    (f : OneMorphism ((iterHom k).obj X)) :=
  HomotopyBicategory.oneCell H (toπ₀ m (((evaluation SimplexCategoryᵒᵖ (Precat.{u} m)).obj
    (op ⦋0⦌)).obj (((evaluation SimplexCategoryᵒᵖ (Precat.{u} (m + 1))).obj (op ⦋1⦌)).obj
      ((iterHom k).obj X))) f)

def IsLeftDualizable {k m : ℕ} {X : Precat.{u} (m + 2 + k)} (H : KthLevelBicategory k X)
    (f : OneMorphism ((iterHom k).obj X)) : Prop :=
  letI := H.bicat; Bicategory.IsLeftAdjoint (KthLevelBicategory.cell H f)

def IsRightDualizable {k m : ℕ} {X : Precat.{u} (m + 2 + k)} (H : KthLevelBicategory k X)
    (g : OneMorphism ((iterHom k).obj X)) : Prop :=
  letI := H.bicat; Bicategory.IsRightAdjoint (KthLevelBicategory.cell H g)

end CategoryTheory.SegalCategory
