/-
The symmetric monoidal homomorphism given by a strict map of the cells.
-/
import Canon.Lemmas.Bordism.StrictMaps.CellNaturality
import Canon.Lemmas.Bordism.StrictMaps.Axioms
import Canon.Lemmas.BordismPresentation.Universal.Strict

/-!
# The homomorphism given by a strict map of the cells

Three maps that preserve all operations and structure cells of a symmetric monoidal bicategory
(`BordismB.MonoidalCells`) are the maps of a symmetric monoidal homomorphism that is strict.

## Main results

* `BordismB.StrictMaps.exists_isStrict`.
-/

open CategoryTheory Bicategory

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

namespace BordismB

open BordismPresentation.Universal

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}

namespace StrictMaps

variable {F : StrictPseudofunctor M N} (K : MonoidalCells N M F.obj F.map F.map₂)
  (V : ∀ x, ObjVal F x)

/-- The symmetric monoidal homomorphism given by a strict map of the cells. -/
def homomorphism : SymmetricMonoidalHomomorphism M N where
  toPseudofunctor := pseudofunctor F V
  χ := tensorComparison K V
  ι := unitComparison K V
  ω := omegaCell K V
  ω_naturality := omega_naturality K V
  γ := gammaCell K V
  γ_naturality := gamma_naturality K V
  δ := deltaCell K V
  δ_naturality := delta_naturality K V
  u := braidCell K V
  u_naturality := u_naturality K V
  hta1 := hta1 K V
  hta2 := hta2 K V
  bha1 := bha1 K V
  bha2 := bha2 K V
  sha1 := sha1 K V

section TransportSquares

variable {x y z : M.carrier}

/-- The associativity cell at values is a transport square. -/
theorem isTransportSquare_omegaVal (X : ObjVal F x) (Y : ObjVal F y) (Z : ObjVal F z)
    (xy : ObjVal F (M.monoidal.tensorObj x y)) (yz : ObjVal F (M.monoidal.tensorObj y z))
    (l : ObjVal F (M.monoidal.tensorObj (M.monoidal.tensorObj x y) z))
    (l' : ObjVal F (M.monoidal.tensorObj x (M.monoidal.tensorObj y z)))
    (a : HomVal F l l' (M.monoidal.assocApp x y z)) :
    IsTransportSquare
      ((congrArg (N.monoidal.tensorObj · Z.1) (val_tensorObj K X Y xy)).trans
        (val_tensorObj K xy Z l))
      ((congrArg (N.monoidal.tensorObj X.1 ·) (val_tensorObj K Y Z yz)).trans
        (val_tensorObj K X yz l'))
      (whiskerRightIso (N.monoidal.tensorHomIso
          (Iso.refl (eqToHom (val_tensorObj K X Y xy))) (Iso.refl (𝟙 Z.1)) ≪≫
          N.monoidal.tensorEqToHomLeft (val_tensorObj K X Y xy) Z.1)
          (eqToHom (val_tensorObj K xy Z l)) ≪≫
        whiskerLeftIso _ (Iso.refl (eqToHom (val_tensorObj K xy Z l))) ≪≫
          (eqToHomTransIso _ _).symm)
      (whiskerRightIso (N.monoidal.tensorHomIso (Iso.refl (𝟙 X.1))
          (Iso.refl (eqToHom (val_tensorObj K Y Z yz))) ≪≫
          N.monoidal.tensorEqToHomRight X.1 (val_tensorObj K Y Z yz))
          (eqToHom (val_tensorObj K X yz l')) ≪≫
        whiskerLeftIso _ (Iso.refl (eqToHom (val_tensorObj K X yz l'))) ≪≫
          (eqToHomTransIso _ _).symm)
      ((omegaVal K X Y Z xy yz l l' a).symm ≪≫ (α_ _ _ _).symm) := by
  obtain rfl : xy = tensorVal K X Y := Subsingleton.elim _ _
  obtain rfl : yz = tensorVal K Y Z := Subsingleton.elim _ _
  obtain rfl : l = tensorVal K (tensorVal K X Y) Z := Subsingleton.elim _ _
  obtain rfl : l' = tensorVal K X (tensorVal K Y Z) := Subsingleton.elim _ _
  obtain rfl : a = assocVal K X Y Z := Subsingleton.elim _ _
  exact (SymBicatId.law_symId_isStrict (Sm := N.symmetric)).ω_eq X.1 Y.1 Z.1

/-- The left unit cell at values is a transport square. -/
theorem isTransportSquare_gammaVal (I : ObjVal F M.monoidal.tensorUnit.unit) (X : ObjVal F x)
    (l : ObjVal F (M.monoidal.tensorObj M.monoidal.tensorUnit.unit x))
    (a : HomVal F l X (M.monoidal.tensorUnit.lApp x)) :
    IsTransportSquare
      ((congrArg (N.monoidal.tensorObj · X.1) (val_tensorUnit K I)).trans
        (val_tensorObj K I X l)) rfl
      (whiskerRightIso (N.monoidal.tensorHomIso
          (eqToIso (equivalenceOfEq_hom (val_tensorUnit K I))) (Iso.refl (𝟙 X.1)) ≪≫
          N.monoidal.tensorEqToHomLeft (val_tensorUnit K I) X.1)
          (eqToHom (val_tensorObj K I X l)) ≪≫
        whiskerLeftIso _ (Iso.refl (eqToHom (val_tensorObj K I X l))) ≪≫
          (eqToHomTransIso _ _).symm)
      (eqToIso (eqToHom_refl _ _).symm)
      (ρ_ _ ≪≫ gammaVal K I X l a ≪≫ (α_ _ _ _).symm) := by
  obtain rfl : I = unitVal K := Subsingleton.elim _ _
  obtain rfl : l = tensorVal K (unitVal K) X := Subsingleton.elim _ _
  obtain rfl : a = lVal K X := Subsingleton.elim _ _
  exact (SymBicatId.law_symId_isStrict (Sm := N.symmetric)).γ_eq X.1

/-- The right unit cell at values is a transport square. -/
theorem isTransportSquare_deltaVal (I : ObjVal F M.monoidal.tensorUnit.unit) (X : ObjVal F x)
    (l : ObjVal F (M.monoidal.tensorObj x M.monoidal.tensorUnit.unit))
    (a : HomVal F l X (M.monoidal.tensorUnit.rApp x)) :
    IsTransportSquare
      ((congrArg (N.monoidal.tensorObj X.1 ·) (val_tensorUnit K I)).trans
        (val_tensorObj K X I l)) rfl
      (whiskerRightIso (N.monoidal.tensorHomIso (Iso.refl (𝟙 X.1))
          (eqToIso (equivalenceOfEq_hom (val_tensorUnit K I))) ≪≫
          N.monoidal.tensorEqToHomRight X.1 (val_tensorUnit K I))
          (eqToHom (val_tensorObj K X I l)) ≪≫
        whiskerLeftIso _ (Iso.refl (eqToHom (val_tensorObj K X I l))) ≪≫
          (eqToHomTransIso _ _).symm)
      (eqToIso (eqToHom_refl _ _).symm)
      (ρ_ _ ≪≫ (deltaVal K I X l a).symm ≪≫ (α_ _ _ _).symm) := by
  obtain rfl : I = unitVal K := Subsingleton.elim _ _
  obtain rfl : l = tensorVal K X (unitVal K) := Subsingleton.elim _ _
  obtain rfl : a = rVal K X := Subsingleton.elim _ _
  exact (SymBicatId.law_symId_isStrict (Sm := N.symmetric)).δ_eq X.1

/-- The braiding cell at values is a transport square. -/
theorem isTransportSquare_braidVal (X : ObjVal F x) (Y : ObjVal F y)
    (xy : ObjVal F (M.monoidal.tensorObj x y)) (yx : ObjVal F (M.monoidal.tensorObj y x))
    (b : HomVal F xy yx (M.sylleptic.braiding.bApp x y)) :
    IsTransportSquare (val_tensorObj K X Y xy) (val_tensorObj K Y X yx)
      (Iso.refl (eqToHom _)) (Iso.refl (eqToHom _)) (braidVal K X Y xy yx b) := by
  obtain rfl : xy = tensorVal K X Y := Subsingleton.elim _ _
  obtain rfl : yx = tensorVal K Y X := Subsingleton.elim _ _
  obtain rfl : b = bVal K X Y := Subsingleton.elim _ _
  exact (SymBicatId.law_symId_isStrict (Sm := N.symmetric)).u_eq X.1 Y.1

end TransportSquares

/-- The homomorphism given by a strict map of the cells is strict. -/
theorem isStrict_homomorphism : (homomorphism K V).IsStrict where
  mapId_eq _ := ⟨_, rfl⟩
  mapComp_eq _ _ := ⟨_, rfl⟩
  tensor_obj _ _ := val_tensorObj K _ _ _
  χ_app _ _ := rfl
  χ_naturality _ _ := isTransportSquare_squareOfEq _ _ _
  unit_obj := val_tensorUnit K _
  ι_hom := equivalenceOfEq_hom _
  u_eq _ _ := isTransportSquare_braidVal K _ _ _ _ _
  ω_eq _ _ _ := isTransportSquare_omegaVal K _ _ _ _ _ _ _ _
  γ_eq _ := isTransportSquare_gammaVal K _ _ _ _
  δ_eq _ := isTransportSquare_deltaVal K _ _ _ _

/-- **Three maps that form a strict symmetric monoidal homomorphism are the maps of one.** -/
theorem exists_isStrict {obj : M.carrier → N.carrier}
    {hom : ∀ {a b : M.carrier}, (a ⟶ b) → (obj a ⟶ obj b)}
    {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (hom f ⟶ hom g)}
    (K : MonoidalCells N M obj hom hom₂) :
    ∃ H : SymmetricMonoidalHomomorphism M N, H.IsStrict ∧
      H.toPrelaxFunctorStruct = ⟨⟨obj, hom⟩, hom₂⟩ := by
  obtain ⟨F, e⟩ := K.exists_strictPseudofunctor
  have key : ∀ P : PrelaxFunctorStruct M N, F.toPrelaxFunctorStruct = P →
      MonoidalCells N M P.obj P.map P.map₂ →
      ∃ H : SymmetricMonoidalHomomorphism M N, H.IsStrict ∧ H.toPrelaxFunctorStruct = P := by
    rintro _ rfl K
    exact ⟨_, isStrict_homomorphism K fun x => ⟨F.obj x, rfl⟩, rfl⟩
  exact key _ e K

end StrictMaps

end BordismB
