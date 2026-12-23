/-
The values of the structure cells of a symmetric monoidal bicategory under a strict homomorphism.
-/
import Canon.Lemmas.Bordism.StrictMaps.Values

/-!
# Values of the structure cells

A strict symmetric monoidal homomorphism takes tensor products, unitors, associators and braidings
to themselves (`BordismB.MonoidalCells`).  The same holds at values known by equalities only, for
the composites of structure 2-cells that occur in the axioms of a homomorphism.

## Main results

* `BordismB.StrictMaps.twoValIso_μFig`: the middle 2-unitor, closed up to an automorphism.
* `BordismB.StrictMaps.twoValIso_fullTwistIso`: the full twist.
-/

open CategoryTheory Bicategory

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

namespace BordismB.StrictMaps

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}} {F : StrictPseudofunctor M N}
  (K : MonoidalCells N M F.obj F.map F.map₂)

section Operations

variable {x y z x' y' : M.carrier} (X : ObjVal F x) (Y : ObjVal F y) (Z : ObjVal F z)

/-- The tensor product of two values. -/
def tensorVal : ObjVal F (M.monoidal.tensorObj x y) :=
  ⟨N.monoidal.tensorObj X.1 Y.1, K.obj_tensorObj X.2 Y.2⟩

/-- The unit object, as the value of the unit object. -/
def unitVal : ObjVal F M.monoidal.tensorUnit.unit :=
  ⟨N.monoidal.tensorUnit.unit, K.map_tensorUnit⟩

/-- The tensor product of two values of 1-cells. -/
def tensorHomVal {X Y} {X' : ObjVal F x'} {Y' : ObjVal F y'} {f : x ⟶ x'} {g : y ⟶ y'}
    (u : HomVal F X X' f) (v : HomVal F Y Y' g) :
    HomVal F (tensorVal K X Y) (tensorVal K X' Y') (M.monoidal.tensorHom f g) :=
  ⟨N.monoidal.tensorHom u.1 v.1,
    (K.goesTo_tensorHom ⟨X.2, X'.2, u.2⟩ ⟨Y.2, Y'.2, v.2⟩).2.2⟩

/-- The associator, as the value of the associator. -/
def assocVal : HomVal F (tensorVal K (tensorVal K X Y) Z) (tensorVal K X (tensorVal K Y Z))
    (M.monoidal.assocApp x y z) :=
  ⟨N.monoidal.assocApp X.1 Y.1 Z.1, (K.goesTo_associator X.2 Y.2 Z.2).1.2.2⟩

/-- The inverse associator, as the value of the inverse associator. -/
def assocInvVal : HomVal F (tensorVal K X (tensorVal K Y Z)) (tensorVal K (tensorVal K X Y) Z)
    (M.monoidal.assocInvApp x y z) :=
  ⟨N.monoidal.assocInvApp X.1 Y.1 Z.1, (K.goesTo_associator X.2 Y.2 Z.2).2.2.2⟩

/-- The left unitor, as the value of the left unitor. -/
def lVal : HomVal F (tensorVal K (unitVal K) X) X (M.monoidal.tensorUnit.lApp x) :=
  ⟨N.monoidal.tensorUnit.lApp X.1, (K.goesTo_leftUnitor X.2).1.2.2⟩

/-- The right unitor, as the value of the right unitor. -/
def rVal : HomVal F (tensorVal K X (unitVal K)) X (M.monoidal.tensorUnit.rApp x) :=
  ⟨N.monoidal.tensorUnit.rApp X.1, (K.goesTo_rightUnitor X.2).1.2.2⟩

/-- The inverse right unitor, as the value of the inverse right unitor. -/
def rInvVal : HomVal F X (tensorVal K X (unitVal K)) (M.monoidal.tensorUnit.rInvApp x) :=
  ⟨N.monoidal.tensorUnit.rInvApp X.1, (K.goesTo_rightUnitor X.2).2.2.2⟩

/-- The braiding, as the value of the braiding. -/
def bVal : HomVal F (tensorVal K X Y) (tensorVal K Y X) (M.sylleptic.braiding.bApp x y) :=
  ⟨N.sylleptic.braiding.bApp X.1 Y.1, (K.goesTo_braiding X.2 Y.2).1.2.2⟩

/-- The inverse braiding, as the value of the inverse braiding. -/
def bInvVal : HomVal F (tensorVal K Y X) (tensorVal K X Y) (M.sylleptic.braiding.bInvApp x y) :=
  ⟨N.sylleptic.braiding.bInvApp X.1 Y.1, (K.goesTo_braiding X.2 Y.2).2.2.2⟩

end Operations

include K

section Naturality

variable {x y z x' y' z' : M.carrier} {X : ObjVal F x} {Y : ObjVal F y} {Z : ObjVal F z}
  {X' : ObjVal F x'} {Y' : ObjVal F y'} {Z' : ObjVal F z'} {f : x ⟶ x'} {g : y ⟶ y'} {h : z ⟶ z'}
  (u : HomVal F X X' f) (v : HomVal F Y Y' g) (w : HomVal F Z Z' h)

/-- The value of a naturality square of the associator. -/
theorem val_assocNat :
    HEq (F.map₂ (M.monoidal.assocNat f g h).hom) (N.monoidal.assocNat u.1 v.1 w.1).hom := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨Z, rfl⟩ := Z
  obtain ⟨X', rfl⟩ := X'
  obtain ⟨Y', rfl⟩ := Y'
  obtain ⟨Z', rfl⟩ := Z'
  obtain ⟨u, ⟨⟩⟩ := u
  obtain ⟨v, ⟨⟩⟩ := v
  obtain ⟨w, ⟨⟩⟩ := w
  exact K.map_assocNat f g h

/-- The value of a naturality square of the left unitor. -/
theorem val_lNat :
    HEq (F.map₂ (M.monoidal.tensorUnit.lNat f).hom) (N.monoidal.tensorUnit.lNat u.1).hom := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨X', rfl⟩ := X'
  obtain ⟨u, ⟨⟩⟩ := u
  exact K.map_leftUnitorNat f

/-- The value of a naturality square of the right unitor. -/
theorem val_rNat :
    HEq (F.map₂ (M.monoidal.tensorUnit.rNat f).hom) (N.monoidal.tensorUnit.rNat u.1).hom := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨X', rfl⟩ := X'
  obtain ⟨u, ⟨⟩⟩ := u
  exact K.map_rightUnitorNat f

/-- The value of a naturality square of the braiding. -/
theorem val_bNat :
    HEq (F.map₂ (M.sylleptic.braiding.bNat f g).hom) (N.sylleptic.braiding.bNat u.1 v.1).hom := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨X', rfl⟩ := X'
  obtain ⟨Y', rfl⟩ := Y'
  obtain ⟨u, ⟨⟩⟩ := u
  obtain ⟨v, ⟨⟩⟩ := v
  exact K.map_braidingNat f g

end Naturality

variable {x y z t : M.carrier} (X : ObjVal F x) (Y : ObjVal F y) (Z : ObjVal F z) (T : ObjVal F t)

/-- The value of the pentagonator. -/
theorem val_pentagonator : HEq (F.map₂ (M.monoidal.pentagonator.app x y z t).hom)
    (N.monoidal.pentagonator.app X.1 Y.1 Z.1 T.1).hom := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨Z, rfl⟩ := Z
  obtain ⟨T, rfl⟩ := T
  exact K.map_pentagonator x y z t

section Tensor

variable {x' x'' y' y'' : M.carrier} {X Y} {X' : ObjVal F x'} {X'' : ObjVal F x''}
  {Y' : ObjVal F y'} {Y'' : ObjVal F y''}

/-- The value of a tensor product of 2-cells. -/
theorem twoValIso_tensorHomIso {f f' : x ⟶ x'} {g g' : y ⟶ y'} (u : HomVal F X X' f)
    (u' : HomVal F X X' f') (v : HomVal F Y Y' g) (v' : HomVal F Y Y' g') (η : f ≅ f')
    (θ : g ≅ g') :
    twoValIso (tensorHomVal K u v) (tensorHomVal K u' v') (M.monoidal.tensorHomIso η θ) =
      N.monoidal.tensorHomIso (twoValIso u u' η) (twoValIso v v' θ) := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨X', rfl⟩ := X'
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨Y', rfl⟩ := Y'
  obtain ⟨u, ⟨⟩⟩ := u
  obtain ⟨v, ⟨⟩⟩ := v
  obtain ⟨u', ⟨⟩⟩ := u'
  obtain ⟨v', ⟨⟩⟩ := v'
  exact twoValIso_eq (K.map_tensorMap₂ η.hom θ.hom)

/-- The value of the comparison of the tensor products with composites. -/
theorem twoValIso_tensorator {f : x ⟶ x'} {g : x' ⟶ x''} {f' : y ⟶ y'} {g' : y' ⟶ y''}
    (u : HomVal F X X' f) (v : HomVal F X' X'' g) (u' : HomVal F Y Y' f')
    (v' : HomVal F Y' Y'' g') :
    twoValIso ((tensorHomVal K u u').comp (tensorHomVal K v v'))
        (tensorHomVal K (u.comp v) (u'.comp v')) (tensorator M.monoidal.tensor f g f' g') =
      tensorator N.monoidal.tensor u.1 v.1 u'.1 v'.1 := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨X', rfl⟩ := X'
  obtain ⟨X'', rfl⟩ := X''
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨Y', rfl⟩ := Y'
  obtain ⟨Y'', rfl⟩ := Y''
  obtain ⟨u, ⟨⟩⟩ := u
  obtain ⟨v, ⟨⟩⟩ := v
  obtain ⟨u', ⟨⟩⟩ := u'
  obtain ⟨v', ⟨⟩⟩ := v'
  exact Iso.ext_inv (twoVal_eq (K.map_tensorMapComp f g f' g'))

/-- The value of the comparison of the tensor products with identities. -/
theorem twoValIso_tensorIdIso (X : ObjVal F x) (Y : ObjVal F y) :
    twoValIso (tensorHomVal K (idVal X) (idVal Y)) (idVal (tensorVal K X Y))
        (M.monoidal.tensorIdIso x y) =
      N.monoidal.tensorIdIso X.1 Y.1 := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  exact twoValIso_eq (K.map_tensorIdIso x y)

end Tensor

/-- The value of the counit of the right unitor. -/
theorem twoValIso_rCounitIso :
    twoValIso ((rInvVal K X).comp (rVal K X)) (idVal X) (M.monoidal.tensorUnit.rCounitIso x) =
      N.monoidal.tensorUnit.rCounitIso X.1 := by
  obtain ⟨X, rfl⟩ := X
  exact twoValIso_eq (K.map_rightUnitor x).2.2.2

/-- The value of the unit of the right unitor. -/
theorem twoValIso_rUnitIso :
    twoValIso ((rVal K X).comp (rInvVal K X)) (idVal _) (M.monoidal.tensorUnit.rUnitIso x) =
      N.monoidal.tensorUnit.rUnitIso X.1 := by
  obtain ⟨X, rfl⟩ := X
  exact Iso.ext_inv (twoVal_eq (K.map_rightUnitor x).2.2.1)

/-- The value of the middle 2-unitor. -/
theorem twoValIso_middleApp :
    twoValIso ((assocVal K X (unitVal K) Y).comp (tensorHomVal K (idVal X) (lVal K Y)))
        (tensorHomVal K (rVal K X) (idVal Y)) (M.monoidal.twoUnitors.middleApp x y) =
      N.monoidal.twoUnitors.middleApp X.1 Y.1 := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  exact Iso.ext_inv (twoVal_eq (K.map_twoUnitors x y).2.1)

/-- The value of the middle 2-unitor, closed up to an automorphism. -/
theorem twoValIso_μFig :
    twoValIso ((tensorHomVal K (rInvVal K X) (idVal Y)).comp
          ((assocVal K X (unitVal K) Y).comp (tensorHomVal K (idVal X) (lVal K Y))))
        (idVal (tensorVal K X Y)) (M.monoidal.twoUnitors.μFig x y) =
      N.monoidal.twoUnitors.μFig X.1 Y.1 := by
  let r := tensorHomVal K (rVal K X) (idVal Y)
  let r' := tensorHomVal K (rInvVal K X) (idVal Y)
  let i := tensorHomVal K ((rInvVal K X).comp (rVal K X)) ((idVal Y).comp (idVal Y))
  refine (twoValIso_trans _ (r'.comp r) _ _ _).trans (congrArg₂ _ ?_ ?_)
  · exact (twoValIso_whiskerLeftIso r' _ r _).trans
      (congrArg _ (twoValIso_middleApp K X Y))
  refine (twoValIso_trans _ i _ _ _).trans (congrArg₂ _ (twoValIso_tensorator K _ _ _ _) ?_)
  refine (twoValIso_trans _ (tensorHomVal K (idVal X) (idVal Y)) _ _ _).trans
    (congrArg₂ _ ?_ (twoValIso_tensorIdIso K X Y))
  exact (twoValIso_tensorHomIso K _ _ _ _ _ _).trans
    (congrArg₂ _ (twoValIso_rCounitIso K X) (twoValIso_leftUnitor _))

/-- The value of the unit of the associator. -/
theorem twoValIso_assocUnitIso :
    twoValIso (idVal _) ((assocVal K X Y Z).comp (assocInvVal K X Y Z))
        (M.monoidal.assocUnitIso x y z) =
      N.monoidal.assocUnitIso X.1 Y.1 Z.1 := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨Z, rfl⟩ := Z
  exact twoValIso_eq (K.map_associator x y z).2.2.1

/-- The value of the hexagonator `R`. -/
theorem val_hexR : HEq (F.map₂ (M.sylleptic.hexagonators.hexR x y z).hom)
    (N.sylleptic.hexagonators.hexR X.1 Y.1 Z.1).hom := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨Z, rfl⟩ := Z
  exact (K.map_hexagonators x y z).1

/-- The value of the hexagonator `S`. -/
theorem val_hexS : HEq (F.map₂ (M.sylleptic.hexagonators.hexS x y z).hom)
    (N.sylleptic.hexagonators.hexS X.1 Y.1 Z.1).hom := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, rfl⟩ := Y
  obtain ⟨Z, rfl⟩ := Z
  exact (K.map_hexagonators x y z).2

/-- The value of the full twist. -/
theorem twoValIso_fullTwistIso :
    twoValIso ((bVal K X Y).comp (bVal K Y X)) (idVal _)
        (M.sylleptic.syllepsis.fullTwistIso x y) =
      N.sylleptic.syllepsis.fullTwistIso X.1 Y.1 := by
  refine (twoValIso_trans _ ((bInvVal K Y X).comp (bVal K Y X)) _ _ _).trans (congrArg₂ _ ?_ ?_)
  · refine (twoValIso_whiskerRightIso _ _ _ _).trans (congrArg (whiskerRightIso · _) ?_)
    obtain ⟨X, rfl⟩ := X
    obtain ⟨Y, rfl⟩ := Y
    exact twoValIso_eq (K.map_syllepsis x y)
  · obtain ⟨X, rfl⟩ := X
    obtain ⟨Y, rfl⟩ := Y
    exact twoValIso_eq (K.map_braiding y x).2.2.2

end BordismB.StrictMaps
