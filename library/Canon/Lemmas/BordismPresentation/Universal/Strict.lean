/-
The homomorphism given by a model is strict.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.StrictHomomorphism
import Canon.Lemmas.BordismPresentation.Universal.Homomorphism

/-!
# Strictness of the homomorphism given by a model

The homomorphism out of a free bicategory given by a model takes identities, composites, tensor
products and the unit object to themselves, and at lifts its comparison cells are those of the
identity homomorphism at the values, so it is strict.

* `BordismPresentation.Universal.Coordinates.isStrict_homomorphism`: it is strict.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal

/-- The unitor square at 1-cells equal along equalities is a transport square. -/
theorem isTransportSquare_squareOfEq {M : Type u₁} [Bicategory.{w, v} M] {X X' Y Y' : M}
    (h : X = X') (h' : Y = Y') {x : X ⟶ Y} {y : X' ⟶ Y'} (e : HEq x y) :
    IsTransportSquare h h' (Iso.refl (eqToHom h)) (Iso.refl (eqToHom h'))
      (squareOfEq h h' e) := by
  subst h h'
  cases e
  exact SymBicatId.isTransportSquare_idNat _

/-- The equivalence given by an equality is that equality. -/
theorem equivalenceOfEq_hom {B : Type u₁} [Bicategory.{w, v} B] {X Y : B} (h : X = Y) :
    (equivalenceOfEq h).hom = eqToHom h := by
  subst h
  rfl

namespace Coordinates

variable {P : SymmetricMonoidalPresentation.{u}} {F : SymMonBicat.{u, u, u}}
  (c : Coordinates P F) {N : SymMonBicat.{w, v, u₁}} (φ : P.Model N)

/-- The associativity cell at lifts is a transport square. -/
theorem isTransportSquare_omegaLift {x y z : F.carrier} (lx : c.ObjLift x) (ly : c.ObjLift y)
    (lz : c.ObjLift z) (lxy : c.ObjLift (F.monoidal.tensorObj x y))
    (lyz : c.ObjLift (F.monoidal.tensorObj y z))
    (l : c.ObjLift (F.monoidal.tensorObj (F.monoidal.tensorObj x y) z))
    (l' : c.ObjLift (F.monoidal.tensorObj x (F.monoidal.tensorObj y z)))
    (la : c.HomLift l l' (F.monoidal.assocApp x y z)) :
    IsTransportSquare
      ((congrArg (N.monoidal.tensorObj · (φ.word lz.1)) (word_tensorLift lx ly lxy)).trans
        (word_tensorLift (φ := φ) lxy lz l))
      ((congrArg (N.monoidal.tensorObj (φ.word lx.1) ·) (word_tensorLift ly lz lyz)).trans
        (word_tensorLift (φ := φ) lx lyz l'))
      (whiskerRightIso (N.monoidal.tensorHomIso
          (Iso.refl (eqToHom (word_tensorLift (φ := φ) lx ly lxy))) (Iso.refl (𝟙 (φ.word lz.1))) ≪≫
          N.monoidal.tensorEqToHomLeft (word_tensorLift lx ly lxy) (φ.word lz.1))
          (eqToHom (word_tensorLift (φ := φ) lxy lz l)) ≪≫
        whiskerLeftIso _ (Iso.refl (eqToHom (word_tensorLift (φ := φ) lxy lz l))) ≪≫
          (eqToHomTransIso _ _).symm)
      (whiskerRightIso (N.monoidal.tensorHomIso (Iso.refl (𝟙 (φ.word lx.1)))
          (Iso.refl (eqToHom (word_tensorLift (φ := φ) ly lz lyz))) ≪≫
          N.monoidal.tensorEqToHomRight (φ.word lx.1) (word_tensorLift ly lz lyz))
          (eqToHom (word_tensorLift (φ := φ) lx lyz l')) ≪≫
        whiskerLeftIso _ (Iso.refl (eqToHom (word_tensorLift (φ := φ) lx lyz l'))) ≪≫
          (eqToHomTransIso _ _).symm)
      ((omegaLift (φ := φ) lx ly lz lxy lyz l l' la).symm ≪≫ (α_ _ _ _).symm) := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨d, rfl⟩ := lz
  obtain rfl : lxy = ⟨a.tensor b, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lyz = ⟨b.tensor d, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l = ⟨(a.tensor b).tensor d, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l' = ⟨a.tensor (b.tensor d), rfl⟩ := Subsingleton.elim _ _
  obtain rfl : la = ⟨symSentence (.assoc a b d), HEq.rfl⟩ := Subsingleton.elim _ _
  exact (SymBicatId.law_symId_isStrict (Sm := N.symmetric)).ω_eq (φ.word a) (φ.word b) (φ.word d)

/-- The left unit cell at lifts is a transport square. -/
theorem isTransportSquare_gammaLift {x : F.carrier}
    (lu : c.ObjLift F.monoidal.tensorUnit.unit) (lx : c.ObjLift x)
    (l : c.ObjLift (F.monoidal.tensorObj F.monoidal.tensorUnit.unit x))
    (ll : c.HomLift l lx (F.monoidal.tensorUnit.lApp x)) :
    IsTransportSquare
      ((congrArg (N.monoidal.tensorObj · (φ.word lx.1)) (word_unitLift (φ := φ) lu)).trans
        (word_tensorLift (φ := φ) lu lx l)) rfl
      (whiskerRightIso (N.monoidal.tensorHomIso
          (eqToIso (equivalenceOfEq_hom (word_unitLift (φ := φ) lu)))
          (Iso.refl (𝟙 (φ.word lx.1))) ≪≫
          N.monoidal.tensorEqToHomLeft (word_unitLift (φ := φ) lu) (φ.word lx.1))
          (eqToHom (word_tensorLift (φ := φ) lu lx l)) ≪≫
        whiskerLeftIso _ (Iso.refl (eqToHom (word_tensorLift (φ := φ) lu lx l))) ≪≫
          (eqToHomTransIso _ _).symm)
      (eqToIso (eqToHom_refl _ _).symm)
      (ρ_ _ ≪≫ gammaLift (φ := φ) lu lx l ll ≪≫ (α_ _ _ _).symm) := by
  obtain ⟨a, rfl⟩ := lx
  obtain rfl : lu = ⟨.unit, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l = ⟨FreeMonoidalCategory.tensor .unit a, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : ll = ⟨symSentence (.leftUnitor a), HEq.rfl⟩ := Subsingleton.elim _ _
  exact (SymBicatId.law_symId_isStrict (Sm := N.symmetric)).γ_eq (φ.word a)

/-- The right unit cell at lifts is a transport square. -/
theorem isTransportSquare_deltaLift {x : F.carrier}
    (lu : c.ObjLift F.monoidal.tensorUnit.unit) (lx : c.ObjLift x)
    (l : c.ObjLift (F.monoidal.tensorObj x F.monoidal.tensorUnit.unit))
    (lr : c.HomLift l lx (F.monoidal.tensorUnit.rApp x)) :
    IsTransportSquare
      ((congrArg (N.monoidal.tensorObj (φ.word lx.1) ·) (word_unitLift (φ := φ) lu)).trans
        (word_tensorLift (φ := φ) lx lu l)) rfl
      (whiskerRightIso (N.monoidal.tensorHomIso (Iso.refl (𝟙 (φ.word lx.1)))
          (eqToIso (equivalenceOfEq_hom (word_unitLift (φ := φ) lu))) ≪≫
          N.monoidal.tensorEqToHomRight (φ.word lx.1) (word_unitLift (φ := φ) lu))
          (eqToHom (word_tensorLift (φ := φ) lx lu l)) ≪≫
        whiskerLeftIso _ (Iso.refl (eqToHom (word_tensorLift (φ := φ) lx lu l))) ≪≫
          (eqToHomTransIso _ _).symm)
      (eqToIso (eqToHom_refl _ _).symm)
      (ρ_ _ ≪≫ (deltaLift (φ := φ) lu lx l lr).symm ≪≫ (α_ _ _ _).symm) := by
  obtain ⟨a, rfl⟩ := lx
  obtain rfl : lu = ⟨.unit, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l = ⟨a.tensor .unit, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lr = ⟨invSentence (.rightUnitor a), HEq.rfl⟩ := Subsingleton.elim _ _
  exact (SymBicatId.law_symId_isStrict (Sm := N.symmetric)).δ_eq (φ.word a)

/-- The braiding cell at lifts is a transport square. -/
theorem isTransportSquare_braidLift {x y : F.carrier} (lx : c.ObjLift x) (ly : c.ObjLift y)
    (lxy : c.ObjLift (F.monoidal.tensorObj x y)) (lyx : c.ObjLift (F.monoidal.tensorObj y x))
    (lb : c.HomLift lxy lyx (F.sylleptic.braiding.bApp x y)) :
    IsTransportSquare (word_tensorLift (φ := φ) lx ly lxy) (word_tensorLift (φ := φ) ly lx lyx)
      (Iso.refl (eqToHom _)) (Iso.refl (eqToHom _))
      (braidLift (φ := φ) lx ly lxy lyx lb) := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain rfl : lxy = ⟨a.tensor b, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lyx = ⟨b.tensor a, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lb = ⟨symSentence (.braid a b), HEq.rfl⟩ := Subsingleton.elim _ _
  exact (SymBicatId.law_symId_isStrict (Sm := N.symmetric)).u_eq (φ.word a) (φ.word b)

/-- **The homomorphism given by a model is strict.** -/
theorem isStrict_homomorphism : (c.homomorphism φ).IsStrict where
  mapId_eq _ := ⟨_, rfl⟩
  mapComp_eq _ _ := ⟨_, rfl⟩
  tensor_obj _ _ := word_tensorLift _ _ _
  χ_app _ _ := rfl
  χ_naturality _ _ := isTransportSquare_squareOfEq _ _ _
  unit_obj := word_unitLift _
  ι_hom := equivalenceOfEq_hom _
  u_eq _ _ := c.isTransportSquare_braidLift φ _ _ _ _ _
  ω_eq _ _ _ := c.isTransportSquare_omegaLift φ _ _ _ _ _ _ _ _
  γ_eq _ := c.isTransportSquare_gammaLift φ _ _ _ _
  δ_eq _ := c.isTransportSquare_deltaLift φ _ _ _ _

end Coordinates

end BordismPresentation.Universal
