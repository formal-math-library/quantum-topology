/-
Opposite algebras as homomorphism data between the symmetric monoidal Morita bicategories.
-/
import Canon.Bridge.Proofs.Bord2.Morita.SymMon.Cells
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Homomorphism

/-!
# The homomorphism data of `A ↦ Aᵐᵒᵖ`

The pseudofunctor `Canon.Bridge.opMorita k` with the comparisons of tensor products and units and
the cells `ω`, `γ`, `δ`, `u` is homomorphism data from `Canon.Alg2 k` to the Morita bicategory with
the symmetric monoidal structure: each law compares two maps of bimodules that act in the same
way on named generators.

## Main definitions

* `Canon.Bridge.opMoritaData k`: the data.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace Canon.Bridge

open _root_.Morita.Alg2 (Names NameMap NameIso ext_names ext_marked tensor companion assocData
  unitData assocEquivalence leftEquivalence rightEquivalence braidingData rightInvApp rightInvNat)

set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 2000000

variable {k : Type u} [CommRing k]

theorem opTensorSquare_natural {A A' B B' : Alg2 k} {f f₁ : A ⟶ A'} {g g₁ : B ⟶ B'} (η : f ⟶ f₁)
    (θ : g ⟶ g₁) :
    (tensor k).map₂ (opBimMap η ×ₘ opBimMap θ : (opBim f ×ₘ opBim g) ⟶ (opBim f₁ ×ₘ opBim g₁)) ▷
          companion (opTensorEquiv A' B') ≫ (opTensorSquare f₁ g₁).hom =
      (opTensorSquare f g).hom ≫
        companion (opTensorEquiv A B) ◁ opBimMap (Alg2.tensorMap η θ) := by
  let := Names.all (opBim f); let := Names.all (opBim f₁)
  let := Names.all (opBim g); let := Names.all (opBim g₁)
  let := nameMapAll η; let := nameMapAll θ
  exact ext_names _ _ fun _ => rfl

theorem opTensorSquare_id (A B : Alg2 k) :
    (opTensorSquare (𝟙 A) (𝟙 B)).hom ≫
        companion (opTensorEquiv A B) ◁ (opBimMap (Alg2.tensorIdIso (A := A) (A' := B)).hom ≫
          (opBimId (Alg2.tensorAlg A B)).hom) =
      ((tensor k).map₂ ((opBimId A).hom ×ₘ (opBimId B).hom :
            (opBim (𝟙 A) ×ₘ opBim (𝟙 B)) ⟶ (𝟙 (opAlg A) ×ₘ 𝟙 (opAlg B))) ≫
          ((assocData (assocEquivalence k)).tensorIdIso (opAlg A) (opAlg B)).hom) ▷ _ ≫
        (λ_ _).hom ≫ (ρ_ _).inv :=
  ext_marked _ _

theorem opTensorSquare_comp {A A' A'' B B' B'' : Alg2 k} (f : A ⟶ A') (f' : A' ⟶ A'')
    (g : B ⟶ B') (g' : B' ⟶ B'') :
    ((tensorator (tensor k) (opBim f) (opBim f') (opBim g) (opBim g')).hom ≫
          (tensor k).map₂ ((opBimComp f f').inv ×ₘ (opBimComp g g').inv :
            ((opBim f ≫ opBim f') ×ₘ (opBim g ≫ opBim g')) ⟶
              (opBim (f ≫ f') ×ₘ opBim (g ≫ g')))) ▷ _ ≫
        (opTensorSquare (f ≫ f') (g ≫ g')).hom =
      (BicatSquare.comp (opTensorSquare f g) (opTensorSquare f' g')).hom ≫
        companion (opTensorEquiv A B) ◁
          ((opBimComp (Alg2.tensorBimodule f g) (Alg2.tensorBimodule f' g')).inv ≫
            opBimMap (Alg2.interchange f f' g g').inv) := by
  let := Names.all (opBim f); let := Names.all (opBim f')
  let := Names.all (opBim g); let := Names.all (opBim g')
  exact ext_names _ _ fun _ => rfl

/-- The opposite of a square, with the comparisons of composites on its sides. -/
def opSquare {A A' B B' : Alg2 k} {u : A ⟶ B} {v : A' ⟶ B'} {f : A ⟶ A'} {g : B ⟶ B'}
    (s : f ≫ v ≅ u ≫ g) : opBim f ≫ opBim v ≅ opBim u ≫ opBim g :=
  (opBimComp f v).symm ≪≫ (opMorita k).map₂Iso s ≪≫ opBimComp u g

instance nameMapOpSquare {A A' B B' : Alg2 k} {u : A ⟶ B} {v : A' ⟶ B'} {f : A ⟶ A'} {g : B ⟶ B'}
    [Names (opBim u)] [Names (opBim v)] [Names (opBim f)] [Names (opBim g)] (s : f ≫ v ≅ u ≫ g)
    [NameMap (opBimMap s.hom)] : NameMap (opSquare s).hom :=
  inferInstanceAs (NameMap ((opBimComp f v).inv ≫ opBimMap s.hom ≫ (opBimComp u g).hom))

/-- The square of the comparison of units at the identity. -/
abbrev opUnitSquare (k : Type u) [CommRing k] :
    𝟙 _ ≫ companion (opUnitEquiv k) ≅ companion (opUnitEquiv k) ≫ opBim (𝟙 (Alg2.unitAlg k)) :=
  λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (opBimId (Alg2.unitAlg k)).symm

theorem opAssocCell_natural {A A' B B' C C' : Alg2 k} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    BicatSquare.IsCompatible
      (BicatSquare.paste ((assocData (assocEquivalence k)).assocNat (opBim f) (opBim g) (opBim h))
        (BicatSquare.paste
          ((assocData (assocEquivalence k)).tensorNat (BicatSquare.id (opBim f)) (opTensorSquare g h))
          (opTensorSquare f (Alg2.tensorBimodule g h))))
      (BicatSquare.paste
        ((assocData (assocEquivalence k)).tensorNat (opTensorSquare f g) (BicatSquare.id (opBim h)))
        (BicatSquare.paste (opTensorSquare (Alg2.tensorBimodule f g) h)
          (opSquare (Alg2.associatorSquare f g h))))
      (opAssocCell A B C) (opAssocCell A' B' C') := by
  let := Names.all (opBim f); let := Names.all (opBim g); let := Names.all (opBim h)
  simp only [BicatSquare.IsCompatible, BicatSquare.paste, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  exact ext_names _ _ fun _ => rfl

theorem opLeftCell_natural {A A' : Alg2 k} (f : A ⟶ A') :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        ((assocData (assocEquivalence k)).tensorNat (opUnitSquare k) (BicatSquare.id (opBim f)))
        (BicatSquare.paste (opTensorSquare (𝟙 (Alg2.unitAlg k)) f)
          (opSquare (Alg2.leftUnitorSquare f))))
      ((unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).lNat (opBim f))
      (opLeftCell A) (opLeftCell A') := by
  let := Names.all (opBim f)
  simp only [BicatSquare.IsCompatible, BicatSquare.paste, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  exact ext_names _ _ fun _ => rfl

theorem opRightCell_natural {A A' : Alg2 k} (f : A ⟶ A') :
    BicatSquare.IsCompatible (opSquare (Alg2.rightUnitorSquare f))
      (BicatSquare.paste (rightInvNat (opBim f))
        (BicatSquare.paste
          ((assocData (assocEquivalence k)).tensorNat (BicatSquare.id (opBim f)) (opUnitSquare k))
          (opTensorSquare f (𝟙 (Alg2.unitAlg k)))))
      (opRightCell A) (opRightCell A') := by
  let := Names.all (opBim f)
  simp only [BicatSquare.IsCompatible, BicatSquare.paste, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  exact ext_names _ _ fun _ => rfl

theorem opBraidCell_natural {A A' B B' : Alg2 k} (f : A ⟶ A') (g : B ⟶ B') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (opTensorSquare f g) (opSquare (Alg2.braidingSquare f g)))
      (BicatSquare.paste ((braidingData k).bNat (opBim f) (opBim g)) (opTensorSquare g f))
      (opBraidCell A B) (opBraidCell A' B') := by
  let := Names.all (opBim f); let := Names.all (opBim g)
  simp only [BicatSquare.IsCompatible, BicatSquare.paste, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  exact ext_names _ _ fun _ => rfl

/-- The homomorphism data of `A ↦ Aᵐᵒᵖ`. -/
def opMoritaData (k : Type u) [CommRing k] :
    @SymmetricMonoidalHomomorphismData (Alg2 k) _ _ (_root_.Morita.Alg2.{u} k) _ (moritaData k) :=
  letI := moritaData k
  { toPseudofunctor := opMorita k
    tensorComparison := fun a b => opTensorComparison a b
    tensorComparisonNat := fun f g => opTensorSquare f g
    unitComparison := opUnitComparison k
    associativityCell := fun a b c => opAssocCell a b c
    leftUnitCell := fun a => opLeftCell a
    rightUnitCell := fun a => opRightCell a
    braidingCell := fun a b => opBraidCell a b
    tensorComparisonNat_natural := fun η θ => opTensorSquare_natural η θ
    tensorComparisonNat_id := fun a b => Iso.ext (opTensorSquare_id a b)
    tensorComparisonNat_comp := fun f f' g g' => Iso.ext (opTensorSquare_comp f f' g g')
    associativityCell_natural := fun f g h => opAssocCell_natural f g h
    leftUnitCell_natural := fun f => opLeftCell_natural f
    rightUnitCell_natural := fun f => opRightCell_natural f
    braidingCell_natural := fun f g => opBraidCell_natural f g }

end Canon.Bridge
