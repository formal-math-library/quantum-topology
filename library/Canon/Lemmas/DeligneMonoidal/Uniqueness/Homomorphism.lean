/-
The comparison of two Deligne products as a symmetric monoidal homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.DeligneMonoidal.Uniqueness.Comparison

/-!
# The comparison homomorphism of two Deligne products

For two Deligne symmetric monoidal structures `V` and `V'`, the comparisons `x ⊠ y ↦ x ⊠ y` and
`1 ↦ 1` make the identity of the bicategory of finite semisimple linear categories a symmetric
monoidal homomorphism.  Its cells are determined by their values at pure tensors, and its axioms are
checked there.

## Main definitions

* `Uniqueness.compareHom V V'`: the homomorphism.
-/

universe w v u

open CategoryTheory Bicategory TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.FinSemisimpleLinCat.Uniqueness

open DeligneBox DeligneSymMonBicat

variable {k : Type w} [Field k] {C D E A : FinSemisimpleLinCat.{w, v, u} k}

section Extend

variable {S : TensorAssociator (FinSemisimpleLinCat.{w, v, u} k)} (B : DeligneBox S)

/-- Two 1-cells out of a threefold product with the same values at pure tensors are isomorphic. -/
theorem exists_canonical₃ {F G : S.tensorObj (S.tensorObj C D) E ⟶ A}
    {w : C → D → E → A}
    {ζ : ∀ {x x' : C} {y y' : D} {z z' : E}, (x ⟶ x') → (y ⟶ y') → (z ⟶ z') →
      (w x y z ⟶ w x' y' z')}
    [hF : ∀ x y z, Carries F (B.pure (B.pure x y) z) (w x y z)]
    [hG : ∀ x y z, Carries G (B.pure (B.pure x y) z) (w x y z)]
    [nF : ∀ {x x' : C} {y y' : D} {z z' : E} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z'),
      Natural F (B.pureHom (B.pureHom f g) h) (hF x y z) (hF x' y' z') (ζ f g h)]
    [nG : ∀ {x x' : C} {y y' : D} {z z' : E} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z'),
      Natural G (B.pureHom (B.pureHom f g) h) (hG x y z) (hG x' y' z') (ζ f g h)] :
    ∃ e : F ≅ G, ∀ x y z, Canonical (B.pure (B.pure x y) z) e.hom (hF x y z) (hG x y z) := by
  obtain ⟨e, he⟩ := exists_iso_of_pure₃ B
    (fun x y z => (hF x y z).iso ≪≫ (hG x y z).iso.symm)
    fun f g h => natural_conj (nF f g h) (nG f g h)
  exact ⟨e, fun x y z => canonical_of_app (he x y z)⟩

end Extend

section Comparison

variable (V V' : DeligneSymMonBicat.{w, v, u} k)

/-- The source `(-) ⊗ (-)` of the comparison. -/
abbrev chiSource :
    FinSemisimpleLinCat.{w, v, u} k × FinSemisimpleLinCat.{w, v, u} k ⥤ᵖ
      FinSemisimpleLinCat.{w, v, u} k :=
  ((Pseudofunctor.id (FinSemisimpleLinCat.{w, v, u} k)).prod
    (Pseudofunctor.id (FinSemisimpleLinCat.{w, v, u} k))).comp V'.monoidal.tensor

/-- The target `(- ⊗ -)` of the comparison. -/
abbrev chiTarget :
    FinSemisimpleLinCat.{w, v, u} k × FinSemisimpleLinCat.{w, v, u} k ⥤ᵖ
      FinSemisimpleLinCat.{w, v, u} k :=
  V.monoidal.tensor.comp (Pseudofunctor.id (FinSemisimpleLinCat.{w, v, u} k))

/-- The comparison of the products. -/
noncomputable def chiHom : chiSource V' ⟶ chiTarget V where
  app p := compare V' V p.1 p.2
  naturality f := compareNat V' V f.1 f.2
  naturality_naturality η := compareNat_natural V' V η.1 η.2
  naturality_id p := by
    change (compareNat V' V (𝟙 p.1) (𝟙 p.2)).hom ≫
        compare V' V p.1 p.2 ◁ ((V.monoidal.tensorIdIso p.1 p.2).hom ≫ 𝟙 _) =
      (V'.monoidal.tensor.map₂ (𝟙 (𝟙 p.1) ×ₘ 𝟙 (𝟙 p.2)) ≫ (V'.monoidal.tensorIdIso p.1 p.2).hom) ▷
        compare V' V p.1 p.2 ≫ (λ_ _).hom ≫ (ρ_ _).inv
    refine cell_ext (generates_pure V'.box) ?_ ?_ <;> infer_instance
  naturality_comp {a b c} f g := by
    change (compareNat V' V (f.1 ≫ g.1) (f.2 ≫ g.2)).hom ≫
        compare V' V a.1 a.2 ◁ ((tensorator V.monoidal.tensor f.1 g.1 f.2 g.2).inv ≫ 𝟙 _) =
      (V'.monoidal.tensor.map₂ (𝟙 (f.1 ≫ g.1) ×ₘ 𝟙 (f.2 ≫ g.2)) ≫
          (tensorator V'.monoidal.tensor f.1 g.1 f.2 g.2).inv) ▷ compare V' V c.1 c.2 ≫
        (α_ _ _ _).hom ≫ V'.monoidal.tensorHom f.1 f.2 ◁ (compareNat V' V g.1 g.2).hom ≫
          (α_ _ _ _).inv ≫ (compareNat V' V f.1 f.2).hom ▷ V.monoidal.tensorHom g.1 g.2 ≫
            (α_ _ _ _).hom
    refine cell_ext (generates_pure V'.box) ?_ ?_ <;> infer_instance

end Comparison

section Cells

variable (V V' : DeligneSymMonBicat.{w, v, u} k)

/-- Two 1-cells out of `1 ⊗ C` with the same values at the pure tensors `1 ⊠ x` are isomorphic. -/
theorem exists_canonical_left {F G : V.monoidal.tensorObj V.monoidal.tensorUnit.unit C ⟶ A}
    {z : C → A} {ζ : ∀ {x x' : C}, (x ⟶ x') → (z x ⟶ z x')}
    [hF : ∀ x, Carries F (V.box.pure V.unitObj x) (z x)]
    [hG : ∀ x, Carries G (V.box.pure V.unitObj x) (z x)]
    [nF : ∀ {x x' : C} (f : x ⟶ x'),
      Natural F (V.box.pureHom (𝟙 V.unitObj) f) (hF x) (hF x') (ζ f)]
    [nG : ∀ {x x' : C} (f : x ⟶ x'),
      Natural G (V.box.pureHom (𝟙 V.unitObj) f) (hG x) (hG x') (ζ f)] :
    ∃ e : F ≅ G, ∀ x, Canonical (V.box.pure V.unitObj x) e.hom (hF x) (hG x) := by
  obtain ⟨e, he⟩ := exists_iso_of_unit_pure V
    (fun x => (hF x).iso ≪≫ (hG x).iso.symm) fun f => natural_conj (nF f) (nG f)
  exact ⟨e, fun x => canonical_of_app (he x)⟩

/-- Two 1-cells out of `C ⊗ 1` with the same values at the pure tensors `x ⊠ 1` are isomorphic. -/
theorem exists_canonical_right {F G : V.monoidal.tensorObj C V.monoidal.tensorUnit.unit ⟶ A}
    {z : C → A} {ζ : ∀ {x x' : C}, (x ⟶ x') → (z x ⟶ z x')}
    [hF : ∀ x, Carries F (V.box.pure x V.unitObj) (z x)]
    [hG : ∀ x, Carries G (V.box.pure x V.unitObj) (z x)]
    [nF : ∀ {x x' : C} (f : x ⟶ x'),
      Natural F (V.box.pureHom f (𝟙 V.unitObj)) (hF x) (hF x') (ζ f)]
    [nG : ∀ {x x' : C} (f : x ⟶ x'),
      Natural G (V.box.pureHom f (𝟙 V.unitObj)) (hG x) (hG x') (ζ f)] :
    ∃ e : F ≅ G, ∀ x, Canonical (V.box.pure x V.unitObj) e.hom (hF x) (hG x) := by
  obtain ⟨e, he⟩ := exists_iso_of_pure_unit V
    (fun x => (hF x).iso ≪≫ (hG x).iso.symm) fun f => natural_conj (nF f) (nG f)
  exact ⟨e, fun x => canonical_of_app (he x)⟩

/-- The comparison back and forth is the identity. -/
theorem exists_compareInv (C D : FinSemisimpleLinCat.{w, v, u} k) :
    ∃ e : 𝟙 (V.monoidal.tensorObj C D) ≅ compare V V' C D ≫ compare V' V C D,
      ∀ x y, IsCanonical (V.box.pure x y) e.hom :=
  exists_canonical V.box

/-- The comparison of the products is an equivalence. -/
theorem isEquivalence_compare (C D : FinSemisimpleLinCat.{w, v, u} k) :
    IsEquivalence (compare V V' C D) :=
  ⟨compare V' V C D, ⟨(exists_compareInv V V' C D).choose⟩,
    ⟨(exists_compareInv V' V C D).choose.symm⟩⟩

/-- The comparison of the units back and forth is the identity. -/
theorem exists_compareUnitInv : ∃ e : 𝟙 V.monoidal.tensorUnit.unit ≅
    compareUnit V V' ≫ compareUnit V' V, IsCanonical V.unitObj e.hom := by
  let F := compareUnit V V' ≫ compareUnit V' V
  let hF : Carries F V.unitObj V.unitObj := carriesComp _ _ _ V'.unitObj _
  obtain ⟨e, he⟩ := (generates_unitObj V).exists_iso
    (F := 𝟭 V.monoidal.tensorUnit.unit.carrier) (F' := F.functor)
    (fun _ => hF.iso.symm) fun _ _ φ => by
      obtain ⟨a, rfl⟩ := V.exists_eq_smul φ
      rw [Functor.map_smul, Functor.map_smul, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul]
      exact congrArg (a • ·) ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact ⟨Hom.isoMk e, canonical_of_app (Iso.ext ((he PUnit.unit).trans
    (Category.id_comp hF.iso.inv).symm))⟩

/-- The comparison is associative. -/
theorem exists_compareAssoc (C D E : FinSemisimpleLinCat.{w, v, u} k) :
    ∃ e : V'.monoidal.tensorHom (compare V' V C D) (𝟙 E) ≫
          compare V' V (V.monoidal.tensorObj C D) E ≫ V.monoidal.assocApp C D E ≅
        V'.monoidal.assocApp C D E ≫ V'.monoidal.tensorHom (𝟙 C) (compare V' V D E) ≫
          compare V' V C (V.monoidal.tensorObj D E),
      ∀ x y z, IsCanonical (V'.box.pure (V'.box.pure x y) z) e.hom :=
  exists_canonical₃ V'.box

/-- The comparison respects the left unitors. -/
theorem exists_compareLeft (C : FinSemisimpleLinCat.{w, v, u} k) :
    ∃ e : V'.monoidal.tensorUnit.lApp C ≅ V'.monoidal.tensorHom (compareUnit V' V) (𝟙 C) ≫
        compare V' V V.monoidal.tensorUnit.unit C ≫ V.monoidal.tensorUnit.lApp C,
      ∀ x, IsCanonical (V'.box.pure V'.unitObj x) e.hom :=
  exists_canonical_left V'

/-- The comparison respects the right unitors. -/
theorem exists_compareRight (C : FinSemisimpleLinCat.{w, v, u} k) :
    ∃ e : V'.monoidal.tensorHom (𝟙 C) (compareUnit V' V) ≫
        compare V' V C V.monoidal.tensorUnit.unit ≫ V.monoidal.tensorUnit.rApp C ≅
        V'.monoidal.tensorUnit.rApp C,
      ∀ x, IsCanonical (V'.box.pure x V'.unitObj) e.hom :=
  exists_canonical_right V'

/-- The comparison respects the braidings. -/
theorem exists_compareBraid (C D : FinSemisimpleLinCat.{w, v, u} k) :
    ∃ e : V'.symmetric.braiding.bApp C D ≫ compare V' V D C ≅
        compare V' V C D ≫ V.symmetric.braiding.bApp C D,
      ∀ x y, IsCanonical (V'.box.pure x y) e.hom :=
  exists_canonical V'.box

/-- The associativity cell of the comparison. -/
noncomputable def assocCell (C D E : FinSemisimpleLinCat.{w, v, u} k) :
    V'.monoidal.tensorHom (compare V' V C D) (𝟙 E) ≫
          compare V' V (V.monoidal.tensorObj C D) E ≫ V.monoidal.assocApp C D E ≅
        V'.monoidal.assocApp C D E ≫ V'.monoidal.tensorHom (𝟙 C) (compare V' V D E) ≫
          compare V' V C (V.monoidal.tensorObj D E) :=
  (exists_compareAssoc V V' C D E).choose

instance canonical_assocCell (x : C) (y : D) (z : E) :
    IsCanonical (V'.box.pure (V'.box.pure x y) z) (assocCell V V' C D E).hom :=
  (exists_compareAssoc V V' C D E).choose_spec x y z

/-- The left unit cell of the comparison. -/
noncomputable def leftCell (C : FinSemisimpleLinCat.{w, v, u} k) :
    V'.monoidal.tensorUnit.lApp C ≅ V'.monoidal.tensorHom (compareUnit V' V) (𝟙 C) ≫
        compare V' V V.monoidal.tensorUnit.unit C ≫ V.monoidal.tensorUnit.lApp C :=
  (exists_compareLeft V V' C).choose

instance canonical_leftCell (x : C) :
    IsCanonical (V'.box.pure V'.unitObj x) (leftCell V V' C).hom :=
  (exists_compareLeft V V' C).choose_spec x

/-- The right unit cell of the comparison. -/
noncomputable def rightCell (C : FinSemisimpleLinCat.{w, v, u} k) :
    V'.monoidal.tensorHom (𝟙 C) (compareUnit V' V) ≫
        compare V' V C V.monoidal.tensorUnit.unit ≫ V.monoidal.tensorUnit.rApp C ≅
      V'.monoidal.tensorUnit.rApp C :=
  (exists_compareRight V V' C).choose

instance canonical_rightCell (x : C) :
    IsCanonical (V'.box.pure x V'.unitObj) (rightCell V V' C).hom :=
  (exists_compareRight V V' C).choose_spec x

/-- The braiding cell of the comparison. -/
noncomputable def braidCell (C D : FinSemisimpleLinCat.{w, v, u} k) :
    V'.symmetric.braiding.bApp C D ≫ compare V' V D C ≅
        compare V' V C D ≫ V.symmetric.braiding.bApp C D :=
  (exists_compareBraid V V' C D).choose

instance canonical_braidCell (x : C) (y : D) :
    IsCanonical (V'.box.pure x y) (braidCell V V' C D).hom :=
  (exists_compareBraid V V' C D).choose_spec x y

end Cells

section Laws

set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 400000

variable (V V' : DeligneSymMonBicat.{w, v, u} k)

/-- The associativity cells of the comparison form a modification. -/
theorem assocCell_natural : AssocCellNatural (S := V.monoidal.toTensorAssociator)
    (S' := V'.monoidal.toTensorAssociator) (chiHom V V') (assocCell V V') :=
  fun {A B C A' B' C'} f g h => by
    delta chiHom chiSource chiTarget tensorComparisonNat Pseudofunctor.mapSquare pasteNat
      TensorAssociator.tensorNat idNat Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
      Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
      Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
    dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
    refine cell_ext (generates_pure₃ V'.box) ?_ ?_ <;> infer_instance

/-- The left unit cells of the comparison form a modification. -/
theorem leftCell_natural : LeftUnitCellNatural (S := V.monoidal.toTensorAssociator)
    (S' := V'.monoidal.toTensorAssociator) (U := V.monoidal.tensorUnit)
    (U' := V'.monoidal.tensorUnit) (chiHom V V') (compareUnit V' V) (leftCell V V') :=
  fun {A A'} f => by
    delta chiHom chiSource chiTarget tensorComparisonNat Pseudofunctor.mapSquare pasteNat
      TensorAssociator.tensorNat idNat Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
      Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
      Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
    dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
    refine cell_ext (generates_pure_of V'.box (generates_unitObj V')
      generatesSummands_id) ?_ ?_ <;> infer_instance

/-- The right unit cells of the comparison form a modification. -/
theorem rightCell_natural : RightUnitCellNatural (S := V.monoidal.toTensorAssociator)
    (S' := V'.monoidal.toTensorAssociator) (U := V.monoidal.tensorUnit)
    (U' := V'.monoidal.tensorUnit) (chiHom V V') (compareUnit V' V) (rightCell V V') :=
  fun {A A'} f => by
    delta chiHom chiSource chiTarget tensorComparisonNat Pseudofunctor.mapSquare pasteNat
      TensorAssociator.tensorNat idNat Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
      Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
      Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
    dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
    refine cell_ext (generates_pure_of V'.box generatesSummands_id
      (generates_unitObj V')) ?_ ?_ <;> infer_instance

/-- The axiom (HTA1) of the comparison. -/
theorem compare_hta1 : HTA1 (S := V.monoidal.toTensorAssociator)
    (S' := V'.monoidal.toTensorAssociator) (chiHom V V') (assocCell V V')
    V.monoidal.pentagonator V'.monoidal.pentagonator :=
  fun A B C D => by
    delta hta1Left hta1Right hta1Source hta1Target ωFig TensorAssociator.tensorIso33 χApp χNat
      chiHom chiSource chiTarget tensorComparisonNat Pseudofunctor.mapComp₃
      TensorAssociator.tensorNat idNat Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
      Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
      Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
    dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
    refine cell_ext (generates_pure_of V'.box (generates_pure₃ V'.box)
      generatesSummands_id) ?_ ?_ <;> infer_instance

/-- The axiom (HTA2) of the comparison. -/
theorem compare_hta2 : HTA2 (S := V.monoidal.toTensorAssociator)
    (S' := V'.monoidal.toTensorAssociator) (U := V.monoidal.tensorUnit)
    (U' := V'.monoidal.tensorUnit) (chiHom V V') (compareUnit V' V) (assocCell V V')
    (leftCell V V') (rightCell V V') V.monoidal.twoUnitors V'.monoidal.twoUnitors :=
  fun A B => by
    delta hta2Left hta2Right hta2Source ωFig γFig δFig TensorAssociator.tensorIso13 χApp χNat
      TwoUnitors.μFig chiHom chiSource chiTarget tensorComparisonNat Pseudofunctor.mapComp₃
      Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id Prefunctor.id Pseudofunctor.comp
      Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso Functor.mapIso
      PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
    dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
    refine cell_ext (generates_pure V'.box) ?_ ?_ <;> infer_instance

/-- The braiding cells of the comparison form a modification. -/
theorem braidCell_natural : BraidingCellNatural (S := V.monoidal.toTensorAssociator)
    (S' := V'.monoidal.toTensorAssociator) (Br := V.symmetric.toBraidedMonoidalBicategory)
    (Br' := V'.symmetric.toBraidedMonoidalBicategory) (chiHom V V') (braidCell V V') :=
  fun {A B A' B'} f g => by
    delta chiHom chiSource chiTarget tensorComparisonNat Pseudofunctor.mapSquare pasteNat
      Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id Prefunctor.id Pseudofunctor.comp
      Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso Functor.mapIso
      PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
    dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
    refine cell_ext (generates_pure V'.box) ?_ ?_ <;> infer_instance

/-- The axiom (BHA1) of the comparison. -/
theorem compare_bha1 (A B C : FinSemisimpleLinCat.{w, v, u} k) :
    (bha1a (Br := V.symmetric.toBraidedMonoidalBicategory)
        (Br' := V'.symmetric.toBraidedMonoidalBicategory) (chiHom V V') (assocCell V V')
        (braidCell V V') A B C).hom =
      (bha1b (Br := V.symmetric.toBraidedMonoidalBicategory)
        (Br' := V'.symmetric.toBraidedMonoidalBicategory) (chiHom V V') (assocCell V V')
        (braidCell V V') A B C).hom := by
    delta bha1a bha1b chiHom chiSource chiTarget tensorComparisonNat Pseudofunctor.mapComp₃
      TensorAssociator.tensorNat Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
      Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
      Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
    dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
    refine cell_ext (generates_pure₃ V'.box) ?_ ?_ <;> infer_instance

/-- The axiom (BHA2) of the comparison. -/
theorem compare_bha2 (A B C : FinSemisimpleLinCat.{w, v, u} k) :
    (bha2a (Br := V.symmetric.toBraidedMonoidalBicategory)
        (Br' := V'.symmetric.toBraidedMonoidalBicategory) (chiHom V V') (assocCell V V')
        (braidCell V V') A B C).hom =
      (bha2b (Br := V.symmetric.toBraidedMonoidalBicategory)
        (Br' := V'.symmetric.toBraidedMonoidalBicategory) (chiHom V V') (assocCell V V')
        (braidCell V V') A B C).hom := by
    delta bha2a bha2b ωStar chiHom chiSource chiTarget tensorComparisonNat Pseudofunctor.mapComp₃
      TensorAssociator.tensorNat Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
      Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
      Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
    dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
    refine cell_ext (generates_pure_of V'.box generatesSummands_id
      (generates_pure V'.box)) ?_ ?_ <;> infer_instance

/-- The axiom (SHA1) of the comparison. -/
theorem compare_sha1 : SyllepsisCompatible (S := V.monoidal.toTensorAssociator)
    (S' := V'.monoidal.toTensorAssociator) (Sy := V.symmetric.toSyllepticMonoidalBicategory)
    (Sy' := V'.symmetric.toSyllepticMonoidalBicategory) (χ := chiHom V V') (braidCell V V') :=
  fun A B => by
    delta chiHom chiSource chiTarget Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
      Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
      Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
    dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
    refine cell_ext (generates_pure V'.box) ?_ ?_ <;> infer_instance

end Laws

section Homomorphism

variable (V V' : DeligneSymMonBicat.{w, v, u} k)

/-- The comparison of the products as an adjoint equivalence. -/
noncomputable def chi : Bicategory.Equivalence (chiSource V') (chiTarget V) :=
  have h := Pseudofunctor.StrongTrans.isEquivalence_of_app (chiHom V V')
    fun p => isEquivalence_compare V' V p.1 p.2
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := chiHom V V') h.choose_spec.1.some
    h.choose_spec.2.some

/-- The comparison of the units as an adjoint equivalence. -/
noncomputable def iota :
    Bicategory.Equivalence V'.monoidal.tensorUnit.unit V.monoidal.tensorUnit.unit :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := compareUnit V' V)
    (exists_compareUnitInv V' V).choose (exists_compareUnitInv V V').choose.symm

/-- The comparison of two Deligne symmetric monoidal structures, a symmetric monoidal homomorphism
over the identity. -/
noncomputable def compareHom :
    SymmetricMonoidalHomomorphism V.toSymMonBicat V'.toSymMonBicat where
  toPseudofunctor := Pseudofunctor.id (FinSemisimpleLinCat.{w, v, u} k)
  χ := chi V V'
  ι := iota V V'
  ω := assocCell V V'
  ω_naturality := assocCell_natural V V'
  γ := leftCell V V'
  γ_naturality := leftCell_natural V V'
  δ := rightCell V V'
  δ_naturality := rightCell_natural V V'
  hta1 := compare_hta1 V V'
  hta2 := compare_hta2 V V'
  u := braidCell V V'
  u_naturality := braidCell_natural V V'
  bha1 := compare_bha1 V V'
  bha2 := compare_bha2 V V'
  sha1 := compare_sha1 V V'

end Homomorphism

end CategoryTheory.FinSemisimpleLinCat.Uniqueness
