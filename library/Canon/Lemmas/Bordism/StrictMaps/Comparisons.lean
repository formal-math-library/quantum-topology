/-
The tensor and unit comparisons of a strict symmetric monoidal homomorphism.
-/
import Canon.Lemmas.Bordism.StrictMaps.Values
import Canon.Lemmas.BordismPresentation.Universal.Strict

/-!
# The comparisons of a strict homomorphism

The tensor comparison `χ` and the unit comparison `ι` of a strict symmetric monoidal homomorphism
are identities; between values known by equalities only they are those equalities.

## Main definitions

* `BordismB.StrictMaps.tensorComparison`, `BordismB.StrictMaps.unitComparison`.
-/

open CategoryTheory Bicategory

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

namespace BordismB.StrictMaps

open BordismPresentation.Universal

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}} {F : StrictPseudofunctor M N}
  (K : MonoidalCells N M F.obj F.map F.map₂)

section Values

variable {x x' x'' y y' y'' : M.carrier} {X : ObjVal F x} {X' : ObjVal F x'} {X'' : ObjVal F x''}
  {Y : ObjVal F y} {Y' : ObjVal F y'} {Y'' : ObjVal F y''}
  {l : ObjVal F (M.monoidal.tensorObj x y)} {l' : ObjVal F (M.monoidal.tensorObj x' y')}
  {l'' : ObjVal F (M.monoidal.tensorObj x'' y'')}

include K

/-- The value at a tensor product is the tensor product of the values. -/
theorem val_tensorObj (X : ObjVal F x) (Y : ObjVal F y)
    (l : ObjVal F (M.monoidal.tensorObj x y)) : N.monoidal.tensorObj X.1 Y.1 = l.1 :=
  (K.obj_tensorObj X.2 Y.2).symm.trans l.2

/-- The value at the unit object is the unit object. -/
theorem val_tensorUnit (l : ObjVal F M.monoidal.tensorUnit.unit) :
    N.monoidal.tensorUnit.unit = l.1 :=
  K.map_tensorUnit.symm.trans l.2

/-- The value at a tensor product of 1-cells is the tensor product of the values. -/
theorem val_tensorHom {f : x ⟶ x'} {g : y ⟶ y'} (u : HomVal F X X' f) (v : HomVal F Y Y' g)
    (c : HomVal F l l' (M.monoidal.tensorHom f g)) :
    HEq (N.monoidal.tensorHom u.1 v.1) c.1 :=
  (K.goesTo_tensorHom ⟨X.2, X'.2, u.2⟩ ⟨Y.2, Y'.2, v.2⟩).2.2.symm.trans c.2

/-- The value at a tensor product of 2-cells is the tensor product of the values. -/
theorem val_tensorMap₂ {f g : x ⟶ x'} {f' g' : y ⟶ y'} (u : HomVal F X X' f) (v : HomVal F X X' g)
    (u' : HomVal F Y Y' f') (v' : HomVal F Y Y' g')
    (c : HomVal F l l' (M.monoidal.tensorHom f f')) (d : HomVal F l l' (M.monoidal.tensorHom g g'))
    (η : f ⟶ g) (θ : f' ⟶ g') :
    HEq (N.monoidal.tensor.map₂ (twoVal u v η ×ₘ twoVal u' v' θ : (u.1 ×ₘ u'.1) ⟶ (v.1 ×ₘ v'.1)))
      (twoVal c d (M.monoidal.tensor.map₂ (η ×ₘ θ : (f ×ₘ f') ⟶ (g ×ₘ g')))) := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨X', rfl⟩ := X'
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨Y', rfl⟩ := Y'
  obtain ⟨u, ⟨⟩⟩ := u
  obtain ⟨v, ⟨⟩⟩ := v
  obtain ⟨u', ⟨⟩⟩ := u'
  obtain ⟨v', ⟨⟩⟩ := v'
  exact (K.map_tensorMap₂ η θ).symm.trans (cast_heq _ _).symm

/-- The comparisons of the tensor products with identities have equal values. -/
theorem val_tensorIdIso (i : HomVal F X X (𝟙 x)) (j : HomVal F Y Y (𝟙 y))
    (c : HomVal F l l (M.monoidal.tensorHom (𝟙 x) (𝟙 y)))
    (d : HomVal F l l (𝟙 (M.monoidal.tensorObj x y))) :
    HEq (N.monoidal.tensor.map₂
          (eqToHom (homVal_id i) ×ₘ eqToHom (homVal_id j) : (i.1 ×ₘ j.1) ⟶ (𝟙 X.1 ×ₘ 𝟙 Y.1)) ≫
        (N.monoidal.tensorIdIso X.1 Y.1).hom)
      (twoVal c d (M.monoidal.tensorIdIso x y).hom ≫ eqToHom (homVal_id d)) := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  obtain rfl : l = ⟨_, K.map_tensorObj x y⟩ := Subsingleton.elim _ _
  obtain rfl : i = ⟨𝟙 _, heq_of_eq (F.map_id x)⟩ := Subsingleton.elim _ _
  obtain rfl : j = ⟨𝟙 _, heq_of_eq (F.map_id y)⟩ := Subsingleton.elim _ _
  obtain rfl : c = ⟨N.monoidal.tensorHom (𝟙 _) (𝟙 _), (K.goesTo_tensorHom
    ⟨rfl, rfl, heq_of_eq (F.map_id x)⟩ ⟨rfl, rfl, heq_of_eq (F.map_id y)⟩).2.2⟩ :=
    Subsingleton.elim _ _
  obtain rfl : d = ⟨𝟙 _, (BicategoryCells.goesTo_id K.toBicategoryCells
    (K.map_tensorObj x y)).2.2⟩ := Subsingleton.elim _ _
  refine heq_of_eq (((congrArg (· ≫ _) (N.monoidal.tensor.map₂_id (𝟙 _ ×ₘ 𝟙 _))).trans
    (Category.id_comp _)).trans ?_)
  refine Eq.trans (Eq.symm (twoVal_eq ?_)) (Category.comp_id _).symm
  exact K.map_tensorIdIso x y

/-- The comparisons of the tensor products with composites have equal values. -/
theorem val_tensorator {f : x ⟶ x'} {g : x' ⟶ x''} {f' : y ⟶ y'} {g' : y' ⟶ y''}
    (u : HomVal F X X' f) (v : HomVal F X' X'' g) (u' : HomVal F Y Y' f') (v' : HomVal F Y' Y'' g')
    (a : HomVal F X X'' (f ≫ g)) (a' : HomVal F Y Y'' (f' ≫ g'))
    (b : HomVal F l l' (M.monoidal.tensorHom f f'))
    (b' : HomVal F l' l'' (M.monoidal.tensorHom g g'))
    (c : HomVal F l l'' (M.monoidal.tensorHom (f ≫ g) (f' ≫ g')))
    (d : HomVal F l l'' (M.monoidal.tensorHom f f' ≫ M.monoidal.tensorHom g g')) :
    HEq (N.monoidal.tensor.map₂ (eqToHom (homVal_comp u v a) ×ₘ eqToHom (homVal_comp u' v' a') :
          (a.1 ×ₘ a'.1) ⟶ ((u.1 ≫ v.1) ×ₘ (u'.1 ≫ v'.1))) ≫
        (tensorator N.monoidal.tensor u.1 v.1 u'.1 v'.1).inv)
      (twoVal c d (tensorator M.monoidal.tensor f g f' g').inv ≫ eqToHom (homVal_comp b b' d)) := by
  have κ := K.toBicategoryCells
  obtain ⟨X, rfl⟩ := X
  obtain ⟨X', rfl⟩ := X'
  obtain ⟨X'', rfl⟩ := X''
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨Y', rfl⟩ := Y'
  obtain ⟨Y'', rfl⟩ := Y''
  obtain rfl : l = ⟨_, K.map_tensorObj x y⟩ := Subsingleton.elim _ _
  obtain rfl : l' = ⟨_, K.map_tensorObj x' y'⟩ := Subsingleton.elim _ _
  obtain rfl : l'' = ⟨_, K.map_tensorObj x'' y''⟩ := Subsingleton.elim _ _
  obtain ⟨u, ⟨⟩⟩ := u
  obtain ⟨v, ⟨⟩⟩ := v
  obtain ⟨u', ⟨⟩⟩ := u'
  obtain ⟨v', ⟨⟩⟩ := v'
  obtain rfl : a = ⟨F.map f ≫ F.map g, heq_of_eq (F.map_comp f g)⟩ := Subsingleton.elim _ _
  obtain rfl : a' = ⟨F.map f' ≫ F.map g', heq_of_eq (F.map_comp f' g')⟩ := Subsingleton.elim _ _
  have h₁ := K.goesTo_tensorHom (.refl f) (.refl f')
  have h₂ := K.goesTo_tensorHom (.refl g) (.refl g')
  obtain rfl : b = ⟨N.monoidal.tensorHom (F.map f) (F.map f'), h₁.2.2⟩ := Subsingleton.elim _ _
  obtain rfl : b' = ⟨N.monoidal.tensorHom (F.map g) (F.map g'), h₂.2.2⟩ := Subsingleton.elim _ _
  obtain rfl : c = ⟨N.monoidal.tensorHom (F.map f ≫ F.map g) (F.map f' ≫ F.map g'),
    (K.goesTo_tensorHom (.comp κ (.refl f) (.refl g)) (.comp κ (.refl f') (.refl g'))).2.2⟩ :=
    Subsingleton.elim _ _
  obtain rfl : d = ⟨N.monoidal.tensorHom (F.map f) (F.map f') ≫
    N.monoidal.tensorHom (F.map g) (F.map g'), (h₁.comp κ h₂).2.2⟩ := Subsingleton.elim _ _
  refine heq_of_eq (((congrArg (· ≫ _) (N.monoidal.tensor.map₂_id (_ ×ₘ _))).trans
    (Category.id_comp _)).trans ?_)
  refine Eq.trans (Eq.symm (twoVal_eq ?_)) (Category.comp_id _).symm
  exact K.map_tensorMapComp f g f' g'

end Values

/-- The tensor comparison `χ`: identities as components. -/
def tensorComparison (V : ∀ x, ObjVal F x) :
    Bicategory.Equivalence (((pseudofunctor F V).prod (pseudofunctor F V)).comp N.monoidal.tensor)
      (M.monoidal.tensor.comp (pseudofunctor F V)) :=
  comparisonOfEq (fun X => val_tensorObj K (V X.1) (V X.2) _)
    (fun f => val_tensorHom K (homVal _ _ f.1) (homVal _ _ f.2) _)
    (fun η => val_tensorMap₂ K (homVal _ _ _) (homVal _ _ _) (homVal _ _ _) (homVal _ _ _) _ _
      η.1 η.2)
    (fun _ => val_tensorIdIso K (homVal _ _ _) (homVal _ _ _) _ _)
    (fun f g => val_tensorator K (homVal _ _ f.1) (homVal _ _ g.1) (homVal _ _ f.2)
      (homVal _ _ g.2) (homVal _ _ _) (homVal _ _ _) (homVal _ _ _) (homVal _ _ _) _ _)

/-- The unit comparison `ι`: an identity. -/
def unitComparison (V : ∀ x, ObjVal F x) :
    Bicategory.Equivalence N.monoidal.tensorUnit.unit
      ((pseudofunctor F V).obj M.monoidal.tensorUnit.unit) :=
  equivalenceOfEq (val_tensorUnit K _)

end BordismB.StrictMaps
