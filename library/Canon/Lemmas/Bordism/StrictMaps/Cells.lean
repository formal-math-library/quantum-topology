/-
The cells of a strict symmetric monoidal homomorphism.
-/
import Canon.Lemmas.Bordism.StrictMaps.Comparisons
import Canon.Lemmas.Bordism.StrictMaps.StructureCells

/-!
# The cells of a strict symmetric monoidal homomorphism

The cells `ω`, `γ`, `δ` and `u` of a strict symmetric monoidal homomorphism are those of the
identity homomorphism of the target at the values.  The classes `KnownObj` and `KnownHom` find the
values of composites and tensor products from those of their parts.

## Main definitions

* `BordismB.StrictMaps.omegaCell`, `BordismB.StrictMaps.gammaCell`,
  `BordismB.StrictMaps.deltaCell`, `BordismB.StrictMaps.braidCell`.
-/

open CategoryTheory Bicategory

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

namespace BordismB.StrictMaps

open BordismPresentation.Universal BicategoryCells

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}} {F : StrictPseudofunctor M N}
  (K : MonoidalCells N M F.obj F.map F.map₂)

/-- An object of `M` with a known value. -/
class KnownObj (K : MonoidalCells N M F.obj F.map F.map₂) (x : M.carrier) where
  /-- The value. -/
  val : ObjVal F x

/-- The known value of an object. -/
abbrev objOf (x : M.carrier) [KnownObj K x] : ObjVal F x :=
  KnownObj.val K

/-- A 1-cell of `M` with a known value. -/
class KnownHom (K : MonoidalCells N M F.obj F.map F.map₂) {x y : M.carrier} [KnownObj K x]
    [KnownObj K y] (f : x ⟶ y) where
  /-- The value. -/
  val : HomVal F (objOf K x) (objOf K y) f

/-- The known value of a 1-cell. -/
abbrev homOf {x y : M.carrier} [KnownObj K x] [KnownObj K y] (f : x ⟶ y) [KnownHom K f] :
    HomVal F (objOf K x) (objOf K y) f :=
  KnownHom.val

section Instances

variable (x y z : M.carrier) [KnownObj K x] [KnownObj K y] [KnownObj K z]

instance : KnownObj K (M.monoidal.tensorObj x y) :=
  ⟨tensorVal K (objOf K x) (objOf K y)⟩

instance : KnownObj K M.monoidal.tensorUnit.unit :=
  ⟨unitVal K⟩

instance : KnownHom K (𝟙 x) :=
  ⟨idVal (objOf K x)⟩

instance : KnownHom K (M.monoidal.assocApp x y z) :=
  ⟨assocVal K (objOf K x) (objOf K y) (objOf K z)⟩

instance : KnownHom K (M.monoidal.assocInvApp x y z) :=
  ⟨assocInvVal K (objOf K x) (objOf K y) (objOf K z)⟩

instance : KnownHom K (M.monoidal.tensorUnit.lApp x) :=
  ⟨lVal K (objOf K x)⟩

instance : KnownHom K (M.monoidal.tensorUnit.rApp x) :=
  ⟨rVal K (objOf K x)⟩

instance : KnownHom K (M.monoidal.tensorUnit.rInvApp x) :=
  ⟨rInvVal K (objOf K x)⟩

instance : KnownHom K (M.sylleptic.braiding.bApp x y) :=
  ⟨bVal K (objOf K x) (objOf K y)⟩

variable {x y z} {x' y' : M.carrier} [KnownObj K x'] [KnownObj K y']

instance (f : x ⟶ y) (g : y ⟶ z) [KnownHom K f] [KnownHom K g] : KnownHom K (f ≫ g) :=
  ⟨(homOf K f).comp (homOf K g)⟩

instance (f : x ⟶ x') (g : y ⟶ y') [KnownHom K f] [KnownHom K g] :
    KnownHom K (M.monoidal.tensorHom f g) :=
  ⟨tensorHomVal K (homOf K f) (homOf K g)⟩

end Instances

section Values

variable {x y z : M.carrier}

/-- The associativity cell `ω` at values: that of the identity homomorphism. -/
def omegaVal (X : ObjVal F x) (Y : ObjVal F y) (Z : ObjVal F z)
    (xy : ObjVal F (M.monoidal.tensorObj x y)) (yz : ObjVal F (M.monoidal.tensorObj y z))
    (l : ObjVal F (M.monoidal.tensorObj (M.monoidal.tensorObj x y) z))
    (l' : ObjVal F (M.monoidal.tensorObj x (M.monoidal.tensorObj y z)))
    (a : HomVal F l l' (M.monoidal.assocApp x y z)) :
    N.monoidal.tensorHom (eqToHom (val_tensorObj K X Y xy)) (𝟙 Z.1) ≫
        eqToHom (val_tensorObj K xy Z l) ≫ a.1 ≅
      N.monoidal.assocApp X.1 Y.1 Z.1 ≫
        N.monoidal.tensorHom (𝟙 X.1) (eqToHom (val_tensorObj K Y Z yz)) ≫
          eqToHom (val_tensorObj K X yz l') := by
  letI : KnownObj K x := ⟨X⟩
  letI : KnownObj K y := ⟨Y⟩
  letI : KnownObj K z := ⟨Z⟩
  obtain rfl : xy = objOf K _ := Subsingleton.elim _ _
  obtain rfl : yz = objOf K _ := Subsingleton.elim _ _
  obtain rfl : l = objOf K _ := Subsingleton.elim _ _
  obtain rfl : l' = objOf K _ := Subsingleton.elim _ _
  obtain rfl : a = homOf K _ := Subsingleton.elim _ _
  exact SymBicatId.omega X.1 Y.1 Z.1

/-- The left unit cell `γ` at values: that of the identity homomorphism. -/
def gammaVal (I : ObjVal F M.monoidal.tensorUnit.unit) (X : ObjVal F x)
    (l : ObjVal F (M.monoidal.tensorObj M.monoidal.tensorUnit.unit x))
    (a : HomVal F l X (M.monoidal.tensorUnit.lApp x)) :
    N.monoidal.tensorUnit.lApp X.1 ≅
      N.monoidal.tensorHom (equivalenceOfEq (val_tensorUnit K I)).hom (𝟙 X.1) ≫
        eqToHom (val_tensorObj K I X l) ≫ a.1 := by
  letI : KnownObj K x := ⟨X⟩
  obtain rfl : I = objOf K _ := Subsingleton.elim _ _
  obtain rfl : l = objOf K _ := Subsingleton.elim _ _
  obtain rfl : a = homOf K _ := Subsingleton.elim _ _
  exact SymBicatId.gamma X.1

/-- The right unit cell `δ` at values: that of the identity homomorphism. -/
def deltaVal (I : ObjVal F M.monoidal.tensorUnit.unit) (X : ObjVal F x)
    (l : ObjVal F (M.monoidal.tensorObj x M.monoidal.tensorUnit.unit))
    (a : HomVal F l X (M.monoidal.tensorUnit.rApp x)) :
    N.monoidal.tensorHom (𝟙 X.1) (equivalenceOfEq (val_tensorUnit K I)).hom ≫
        eqToHom (val_tensorObj K X I l) ≫ a.1 ≅
      N.monoidal.tensorUnit.rApp X.1 := by
  letI : KnownObj K x := ⟨X⟩
  obtain rfl : I = objOf K _ := Subsingleton.elim _ _
  obtain rfl : l = objOf K _ := Subsingleton.elim _ _
  obtain rfl : a = homOf K _ := Subsingleton.elim _ _
  exact SymBicatId.delta X.1

/-- The braiding cell `u` at values: the unitor square of the braiding. -/
def braidVal (X : ObjVal F x) (Y : ObjVal F y) (xy : ObjVal F (M.monoidal.tensorObj x y))
    (yx : ObjVal F (M.monoidal.tensorObj y x))
    (b : HomVal F xy yx (M.sylleptic.braiding.bApp x y)) :
    N.sylleptic.braiding.bApp X.1 Y.1 ≫ eqToHom (val_tensorObj K Y X yx) ≅
      eqToHom (val_tensorObj K X Y xy) ≫ b.1 := by
  letI : KnownObj K x := ⟨X⟩
  letI : KnownObj K y := ⟨Y⟩
  obtain rfl : xy = objOf K _ := Subsingleton.elim _ _
  obtain rfl : yx = objOf K _ := Subsingleton.elim _ _
  obtain rfl : b = homOf K _ := Subsingleton.elim _ _
  exact idNat (N.sylleptic.braiding.bApp X.1 Y.1)

end Values

variable (V : ∀ x, ObjVal F x)

/-- The associativity cell `ω` of a strict homomorphism. -/
def omegaCell (x y z : M.carrier) :
    TensorComparison.AssocCell (tensorComparison K V).hom x y z :=
  omegaVal K (V x) (V y) (V z) (V _) (V _) (V _) (V _) (homVal _ _ _)

/-- The left unit cell `γ` of a strict homomorphism. -/
def gammaCell (x : M.carrier) :
    TensorComparison.LeftUnitCell (U := M.monoidal.tensorUnit) (U' := N.monoidal.tensorUnit)
      (tensorComparison K V).hom (unitComparison K V).hom x :=
  gammaVal K (V _) (V x) (V _) (homVal _ _ _)

/-- The right unit cell `δ` of a strict homomorphism. -/
def deltaCell (x : M.carrier) :
    TensorComparison.RightUnitCell (U := M.monoidal.tensorUnit) (U' := N.monoidal.tensorUnit)
      (tensorComparison K V).hom (unitComparison K V).hom x :=
  deltaVal K (V _) (V x) (V _) (homVal _ _ _)

/-- The braiding cell `u` of a strict homomorphism. -/
def braidCell (x y : M.carrier) :
    TensorComparison.BraidingCell (tensorComparison K V).hom
      M.sylleptic.toBraidedMonoidalBicategory N.sylleptic.toBraidedMonoidalBicategory x y :=
  braidVal K (V x) (V y) (V _) (V _) (homVal _ _ _)

section Rewriting

variable {K V} {x y z x' y' : M.carrier}

omit K in
theorem pseudofunctor_obj (x : M.carrier) : (pseudofunctor F V).obj x = (V x).1 :=
  rfl

omit K in
theorem pseudofunctor_map (f : x ⟶ y) :
    (pseudofunctor F V).map f = (homVal (V x) (V y) f).1 :=
  rfl

omit K in
theorem pseudofunctor_map₂ {f g : x ⟶ y} (η : f ⟶ g) :
    (pseudofunctor F V).map₂ η = twoVal (homVal (V x) (V y) f) (homVal (V x) (V y) g) η :=
  rfl

omit K in
theorem pseudofunctor_map₂Iso {f g : x ⟶ y} (η : f ≅ g) :
    (pseudofunctor F V).map₂Iso η = twoValIso (homVal (V x) (V y) f) (homVal (V x) (V y) g) η :=
  rfl

omit K in
theorem pseudofunctor_mapId (x : M.carrier) :
    (pseudofunctor F V).mapId x = eqToIso (homVal_id (homVal (V x) (V x) (𝟙 x))) :=
  rfl

omit K in
theorem pseudofunctor_mapComp (f : x ⟶ y) (g : y ⟶ z) :
    (pseudofunctor F V).mapComp f g = eqToIso (homVal_comp (homVal (V x) (V y) f)
      (homVal (V y) (V z) g) (homVal (V x) (V z) (f ≫ g))) :=
  rfl

omit K in
theorem comp_pseudofunctor_obj (x y : M.carrier) :
    (M.monoidal.tensor.comp (pseudofunctor F V)).obj (x, y) = (V (M.monoidal.tensorObj x y)).1 :=
  rfl

omit K in
theorem prod_pseudofunctor_obj (x y : M.carrier) :
    (((pseudofunctor F V).prod (pseudofunctor F V)).comp N.monoidal.tensor).obj (x, y) =
      N.monoidal.tensorObj (V x).1 (V y).1 :=
  rfl

theorem tensorComparison_app (x y : M.carrier) : (tensorComparison K V).hom.app (x, y) =
    eqToHom (val_tensorObj K (V x) (V y) (V (M.monoidal.tensorObj x y))) :=
  rfl

theorem tensorComparisonNat_tensorComparison (f : x ⟶ x') (g : y ⟶ y') :
    tensorComparisonNat (tensorComparison K V).hom f g =
      squareOfEq (val_tensorObj K (V x) (V y) (V (M.monoidal.tensorObj x y)))
        (val_tensorObj K (V x') (V y') (V (M.monoidal.tensorObj x' y')))
        (val_tensorHom K (homVal (V x) (V x') f) (homVal (V y) (V y') g)
          (homVal (V (M.monoidal.tensorObj x y)) (V (M.monoidal.tensorObj x' y'))
            (M.monoidal.tensorHom f g))) :=
  rfl

theorem unitComparison_hom : (unitComparison K V).hom =
    (equivalenceOfEq (val_tensorUnit K (V M.monoidal.tensorUnit.unit))).hom :=
  rfl

end Rewriting

end BordismB.StrictMaps
