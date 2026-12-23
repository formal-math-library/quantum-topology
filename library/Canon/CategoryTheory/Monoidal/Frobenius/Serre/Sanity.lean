import Canon.CategoryTheory.Monoidal.Frobenius.Serre
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.ZMod.Defs

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}
  (Sm : SymmetricMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
    M.tensorUnit M.twoUnitors)

namespace E1Object

/-- `(f ≫ g) ⊗ 1 ≅ (f ⊗ 1) ≫ (g ⊗ 1)`, through the tensorator. -/
def tensorCompId {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (Y : B) :
    M.tensorHom (f ≫ g) (𝟙 Y) ≅ M.tensorHom f (𝟙 Y) ≫ M.tensorHom g (𝟙 Y) :=
  M.tensorHomIso (Iso.refl _) (λ_ (𝟙 Y)).symm ≪≫ (tensorator M.tensor f g (𝟙 Y) (𝟙 Y)).symm

/-- The reassociation `(p ≫ q ≫ r ≫ u ≫ v) ≫ w ≅ (p ≫ q ≫ r ≫ u) ≫ v ≫ w`. -/
def reassoc {a b c d e f g : B} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (u : d ⟶ e) (v : e ⟶ f)
    (w : f ⟶ g) : (p ≫ q ≫ r ≫ u ≫ v) ≫ w ≅ (p ≫ q ≫ r ≫ u) ≫ v ≫ w :=
  whiskerRightIso (whiskerLeftIso p (whiskerLeftIso q (α_ r u v).symm ≪≫
    (α_ q (r ≫ u) v).symm) ≪≫ (α_ p (q ≫ r ≫ u) v).symm) w ≪≫ α_ _ v w

section Object

variable {X Z : B} (A : M.E1Object X)

/-- Characterisation (`ε(z) = Hom(1, z)`): 2-cells `k ≫ η ⟶ g` are 2-cells `k ⟶ g ≫ ε`. -/
theorem counit_homEquiv [IsLeftAdjoint A.unit] (k : Z ⟶ M.tensorUnit.unit) (g : Z ⟶ X) :
    Nonempty ((k ≫ A.unit ⟶ g) ≃ (k ⟶ g ≫ A.counit)) :=
  ⟨(Adjunction.ofIsLeftAdjoint A.unit).homEquiv₂⟩

/-- Characterisation (`Hom(x·y, z) = Hom(x ⊠ y, Δ z)`): 2-cells `k ≫ ∇ ⟶ g` are 2-cells
`k ⟶ g ≫ Δ`. -/
theorem comul_homEquiv [IsLeftAdjoint A.mul] (k : Z ⟶ M.tensorObj X X) (g : Z ⟶ X) :
    Nonempty ((k ≫ A.mul ⟶ g) ≃ (k ⟶ g ≫ A.comul)) :=
  ⟨(Adjunction.ofIsLeftAdjoint A.mul).homEquiv₂⟩

/-- Characterisation (`B(x, y) = Hom(1, x·y)`): 2-cells `k ≫ η ⟶ ∇` are 2-cells `k ⟶ B`. -/
theorem pairing_homEquiv [IsLeftAdjoint A.unit] (k : M.tensorObj X X ⟶ M.tensorUnit.unit) :
    Nonempty ((k ≫ A.unit ⟶ A.mul) ≃ (k ⟶ A.pairing)) :=
  ⟨(Adjunction.ofIsLeftAdjoint A.unit).homEquiv₂⟩

/-- Characterisation: `B(1, y) ≅ ε(y)`, i.e. `(η ⊗ X) ≫ B ≅ l ≫ ε`. -/
theorem pairing_unit_left [IsLeftAdjoint A.unit] :
    Nonempty (M.tensorHom A.unit (𝟙 X) ≫ A.pairing ≅ M.tensorUnit.lApp X ≫ A.counit) :=
  ⟨(α_ (M.tensorHom A.unit (𝟙 X)) A.mul A.counit).symm ≪≫ whiskerRightIso A.unitLeft A.counit⟩

end Object

section Pair

variable {P : M.DualPair} (A : M.E1Object P.right) [IsLeftAdjoint A.unit]

/-- Characterisation (`f(x) = ε(x·-)`): `f ≅ λ ≫ (ε ⊗ Φ∨) ≫ l`. -/
theorem pairingTranspose_iso_leftMulMap :
    Nonempty (A.pairingTranspose ≅
      A.leftMulMap ≫ M.tensorHom A.counit (𝟙 P.left) ≫ M.tensorUnit.lApp P.left) := by
  unfold pairingTranspose leftMulMap dualizeRight pairing
  exact ⟨whiskerRightIso (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (tensorCompId A.mul A.counit P.left)))) _ ≪≫ reassoc _ _ _ _ _ _⟩

/-- Characterisation (`f∨(y) = ε(-·y)`): `f∨ ≅ ρ ≫ (ε ⊗ Φ∨) ≫ l`. -/
theorem pairingTransposeFlip_iso_rightMulMap :
    Nonempty (A.pairingTransposeFlip Sm ≅
      A.rightMulMap Sm ≫ M.tensorHom A.counit (𝟙 P.left) ≫ M.tensorUnit.lApp P.left) := by
  unfold pairingTransposeFlip rightMulMap dualizeRight pairing
  exact ⟨whiskerRightIso (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (M.tensorHomIso (α_ _ A.mul A.counit).symm (Iso.refl _) ≪≫
      tensorCompId (Sm.braiding.bApp P.right P.right ≫ A.mul) A.counit P.left)))) _ ≪≫
    reassoc _ _ _ _ _ _⟩

/-- Characterisation: for a symmetric pairing, `B(x, y) ≅ B(y, x)`, the two transposes agree. -/
theorem pairingTransposeFlip_iso_of_symm
    (e : Sm.braiding.bApp P.right P.right ≫ A.pairing ≅ A.pairing) :
    Nonempty (A.pairingTransposeFlip Sm ≅ A.pairingTranspose) := by
  unfold pairingTransposeFlip pairingTranspose dualizeRight
  exact ⟨whiskerRightIso (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (M.tensorHomIso e (Iso.refl _))))) _⟩

/-- Characterisation: `f = f∨ ∘ S^b` up to an invertible 2-cell (`B(x, z) = B(z, S^b x)`). -/
theorem serreAutomorphism_comp_pairingTransposeFlip (h : A.IsAdjointFrobenius Sm) :
    Nonempty (A.serreAutomorphism Sm h ≫ A.pairingTransposeFlip Sm ≅ A.pairingTranspose) := by
  unfold serreAutomorphism
  exact ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ (Classical.choose_spec h.2).2.some ≪≫ ρ_ _⟩

/-- Characterisation: a symmetric Frobenius pairing has trivial Serre automorphism. -/
theorem serreAutomorphism_iso_id_of_symm (h : A.IsAdjointFrobenius Sm)
    (e : Sm.braiding.bApp P.right P.right ≫ A.pairing ≅ A.pairing) :
    Nonempty (A.serreAutomorphism Sm h ≅ 𝟙 P.right) := by
  obtain ⟨e'⟩ := pairingTransposeFlip_iso_of_symm Sm A e
  unfold serreAutomorphism
  exact ⟨whiskerRightIso e'.symm _ ≪≫ (Classical.choose_spec h.2).1.some.symm⟩

/-- Characterisation: the transported counit and unit compose to `ε ∘ η`. -/
theorem transportUnit_comp_transportCounit (h : A.IsAdjointFrobenius Sm) :
    Nonempty (A.transportUnit ≫ A.transportCounit Sm h ≅ A.unit ≫ A.counit) := by
  unfold transportUnit transportCounit transportInv
  exact ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
    whiskerRightIso (Classical.choose_spec h.1).1.some.symm _ ≪≫ λ_ _)⟩

/-- Characterisation: `ε̄ ∘ f ≅ ε`, the transported counit pulls back to `ε`. -/
theorem pairingTranspose_comp_transportCounit (h : A.IsAdjointFrobenius Sm) :
    Nonempty (A.pairingTranspose ≫ A.transportCounit Sm h ≅ A.counit) := by
  unfold transportCounit transportInv
  exact ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso (Classical.choose_spec h.1).1.some.symm _ ≪≫ λ_ _⟩

/-- Characterisation: `f` is multiplicative for the transported product, `(f ⊗ f) ≫ ∇̄ ≅ ∇ ≫ f`. -/
theorem tensorHom_comp_transportMul (h : A.IsAdjointFrobenius Sm) :
    Nonempty (M.tensorHom A.pairingTranspose A.pairingTranspose ≫ A.transportMul Sm h ≅
      A.mul ≫ A.pairingTranspose) := by
  unfold transportMul transportInv
  exact ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso (tensorator M.tensor _ _ _ _ ≪≫
    M.tensorHomIso (Classical.choose_spec h.1).1.some.symm
      (Classical.choose_spec h.1).1.some.symm ≪≫ M.tensorIdIso _ _) _ ≪≫ λ_ _⟩

end Pair

end E1Object

section LocallyDiscreteModel

open MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- An invertible 2-cell of `LocallyDiscrete C` from an equation of morphisms of `C`. -/
def ldIso {a b : LocallyDiscrete C} {f g : a ⟶ b} (h : f.as = g.as) : f ≅ g :=
  eqToIso (Discrete.ext h)

/-- The tensor homomorphism `(X, Y) ↦ X ⊗ Y`, `(f, g) ↦ f ⊗ g` of `LocallyDiscrete C`. -/
def ldTensor : LocallyDiscrete C × LocallyDiscrete C ⥤ᵖ LocallyDiscrete C where
  obj X := ⟨X.1.as ⊗ X.2.as⟩
  map f := (f.1.as ⊗ₘ f.2.as).toLoc
  map₂ η := eqToHom (by rw [LocallyDiscrete.eq_of_hom η.1, LocallyDiscrete.eq_of_hom η.2])
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId X := ldIso C (id_tensorHom_id X.1.as X.2.as)
  mapComp f g := ldIso C (tensorHom_comp_tensorHom f.1.as f.2.as g.1.as g.2.as).symm
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

variable {C}

/-- A strong transformation into `LocallyDiscrete C` from natural components. -/
def ldTrans {B : Type*} [Bicategory B] {F G : B ⥤ᵖ LocallyDiscrete C}
    (app : ∀ a, (F.obj a).as ⟶ (G.obj a).as)
    (nat : ∀ {a b : B} (f : a ⟶ b), (F.map f).as ≫ app b = app a ≫ (G.map f).as) : F ⟶ G where
  app a := (app a).toLoc
  naturality f := ldIso C (nat f)
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- An equivalence of homomorphisms into `LocallyDiscrete C` from natural isomorphisms. -/
def ldEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ LocallyDiscrete C)
    (e : ∀ a, (F.obj a).as ≅ (G.obj a).as)
    (nat : ∀ {a b : B} (f : a ⟶ b), (F.map f).as ≫ (e b).hom = (e a).hom ≫ (G.map f).as) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := ldTrans (fun a => (e a).hom) nat)
    (g := ldTrans (fun a => (e a).inv) fun {a b} f => by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← nat f, Category.assoc, Iso.hom_inv_id,
        Category.comp_id])
    (Pseudofunctor.StrongTrans.isoMk (fun a => ldIso C (e a).hom_inv_id.symm)
      fun _ => Subsingleton.elim _ _)
    (Pseudofunctor.StrongTrans.isoMk (fun a => ldIso C (e a).inv_hom_id)
      fun _ => Subsingleton.elim _ _)

variable (C)

/-- Tensor and associator `α` of `LocallyDiscrete C`. -/
def ldS : TensorAssociator (LocallyDiscrete C) :=
  ⟨ldTensor C, ldEquiv _ _ (fun X => α_ X.1.1.as X.1.2.as X.2.as) fun f =>
    associator_naturality f.1.1.as f.1.2.as f.2.as⟩

/-- Unit `𝟙_ C` and unitors `λ`, `ρ` of `LocallyDiscrete C`. -/
def ldU : TensorUnit (ldS C) :=
  ⟨⟨𝟙_ C⟩, ldEquiv _ _ (fun X => λ_ X.as) fun f => by
      change (𝟙 (𝟙_ C) ⊗ₘ f.as) ≫ _ = _ ≫ f.as; simp,
    ldEquiv _ _ (fun X => ρ_ X.as) fun f => by
      change (f.as ⊗ₘ 𝟙 (𝟙_ C)) ≫ _ = _ ≫ f.as; simp⟩

/-- The monoidal bicategory `LocallyDiscrete C` of a monoidal category `C`; for
`C = Type` it is the monoidal 2-category of discrete categories under `×`. -/
def ldM : MonoidalBicategory (LocallyDiscrete C) where
  toTensorAssociator := ldS C
  pentagonator := ⟨fun A B C D => ldIso _ (by
    change ((α_ A.as B.as C.as).hom ⊗ₘ 𝟙 D.as) ≫ (α_ A.as (B.as ⊗ C.as) D.as).hom ≫
      (𝟙 A.as ⊗ₘ (α_ B.as C.as D.as).hom) =
      (α_ (A.as ⊗ B.as) C.as D.as).hom ≫ (α_ A.as B.as (C.as ⊗ D.as)).hom
    simp), fun _ _ _ _ => Subsingleton.elim _ _⟩
  associahedron _ _ _ _ _ := Subsingleton.elim _ _
  tensorUnit := ldU C
  twoUnitors := TwoUnitors.ofInverse (fun A B => ldIso _ (by
      change (α_ (𝟙_ C) A.as B.as).hom ≫ (λ_ (A.as ⊗ B.as)).hom = (λ_ A.as).hom ⊗ₘ 𝟙 B.as
      simp)) (fun _ _ => Subsingleton.elim _ _)
    (fun A B => ldIso _ (by
      change (α_ A.as (𝟙_ C) B.as).hom ≫ (𝟙 A.as ⊗ₘ (λ_ B.as).hom) = (ρ_ A.as).hom ⊗ₘ 𝟙 B.as
      simp)) (fun _ _ => Subsingleton.elim _ _)
    (fun A B => ldIso _ (by
      change (α_ A.as B.as (𝟙_ C)).hom ≫ (𝟙 A.as ⊗ₘ (ρ_ B.as).hom) = (ρ_ (A.as ⊗ B.as)).hom
      simp)) (fun _ _ => Subsingleton.elim _ _)
  unitPrism₂ _ _ _ := Subsingleton.elim _ _
  unitPrism₃ _ _ _ := Subsingleton.elim _ _

/-- The unit `0 : 1 → ℤ` of the additive monoid `ℤ`. -/
def intZero : 𝟙_ (Type) ⟶ ℤ := TypeCat.ofHom fun _ => 0

/-- The addition `ℤ × ℤ → ℤ`. -/
def intAdd : (ℤ ⊗ ℤ : Type) ⟶ ℤ := TypeCat.ofHom fun p : ℤ × ℤ => p.1 + p.2

/-- Inhabitant: the additive monoid `ℤ` as an E1 object of the monoidal 2-category of discrete
categories (`LocallyDiscrete Type` under `×`): `η = 0`, `∇ = +`; the 2-cells are identities
since the 1-cells agree on the nose (associativity and unitality of `+`). -/
def intE1Object : E1Object (ldM (Type)) (LocallyDiscrete.mk ℤ) where
  unit := intZero.toLoc
  mul := intAdd.toLoc
  assoc := ldIso _ (by
    change (intAdd ⊗ₘ 𝟙 ℤ) ≫ intAdd = (α_ ℤ ℤ ℤ).hom ≫ (𝟙 ℤ ⊗ₘ intAdd) ≫ intAdd
    ext ⟨⟨a, b⟩, c⟩
    exact add_assoc a b c)
  unitLeft := ldIso _ (by
    change (intZero ⊗ₘ 𝟙 ℤ) ≫ intAdd = (λ_ ℤ).hom
    ext ⟨_, a⟩
    exact zero_add a)
  unitRight := ldIso _ (by
    change (𝟙 ℤ ⊗ₘ intZero) ≫ intAdd = (ρ_ ℤ).hom
    ext ⟨a, _⟩
    exact add_zero a)
  pentagon := Subsingleton.elim _ _
  triangle := Subsingleton.elim _ _

/-- The multiplication of `intE1Object` is the addition `intAdd`. -/
theorem intE1Object_mul_as : intE1Object.mul.as = intAdd := rfl

/-- `∇(1, 2) = 3`, so the multiplication is neither constant nor a projection. -/
theorem intAdd_one_two : intAdd ((1 : ℤ), (2 : ℤ)) = (3 : ℤ) := rfl

/-- The carrier `ℤ` of `intE1Object` is infinite (the model is not a point). -/
theorem intE1Object_carrier_infinite : Infinite (LocallyDiscrete.mk ℤ : LocallyDiscrete Type).as :=
  Int.infinite

/-- The unit `0 : 1 → ℤ/2` of the additive group `ℤ/2`. -/
def zmodTwoZero : 𝟙_ (Type) ⟶ ZMod 2 := TypeCat.ofHom fun _ => 0

/-- The addition `ℤ/2 × ℤ/2 → ℤ/2`. -/
def zmodTwoAdd : (ZMod 2 ⊗ ZMod 2 : Type) ⟶ ZMod 2 :=
  TypeCat.ofHom fun p : ZMod 2 × ZMod 2 => p.1 + p.2

/-- Inhabitant: the finite additive group `ℤ/2` as an E1 object of `ldM Type` (`η = 0`, `∇ = +`);
a second, finite model showing the construction is not specific to `ℤ`. -/
def zmodTwoE1Object : E1Object (ldM (Type)) (LocallyDiscrete.mk (ZMod 2)) where
  unit := zmodTwoZero.toLoc
  mul := zmodTwoAdd.toLoc
  assoc := ldIso _ (by
    change (zmodTwoAdd ⊗ₘ 𝟙 (ZMod 2)) ≫ zmodTwoAdd =
      (α_ (ZMod 2) (ZMod 2) (ZMod 2)).hom ≫ (𝟙 (ZMod 2) ⊗ₘ zmodTwoAdd) ≫ zmodTwoAdd
    ext ⟨⟨a, b⟩, c⟩
    exact add_assoc a b c)
  unitLeft := ldIso _ (by
    change (zmodTwoZero ⊗ₘ 𝟙 (ZMod 2)) ≫ zmodTwoAdd = (λ_ (ZMod 2)).hom
    ext ⟨_, a⟩
    exact zero_add a)
  unitRight := ldIso _ (by
    change (𝟙 (ZMod 2) ⊗ₘ zmodTwoZero) ≫ zmodTwoAdd = (ρ_ (ZMod 2)).hom
    ext ⟨a, _⟩
    exact add_zero a)
  pentagon := Subsingleton.elim _ _
  triangle := Subsingleton.elim _ _

/-- In `ℤ/2`, `∇(1, 1) = 0 ≠ 1`: the multiplication is not a projection. -/
theorem zmodTwoAdd_one_one : zmodTwoAdd ((1 : ZMod 2), (1 : ZMod 2)) = (0 : ZMod 2) := by decide

end LocallyDiscreteModel

section SymmetricModel

open MonoidalCategory BraidedCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The braiding `b_{X,Y} = β_{X,Y}` of `LocallyDiscrete C`. -/
def ldβ : Braiding (ldS C) :=
  ldEquiv _ _ (fun X => β_ X.1.as X.2.as) fun f => braiding_naturality f.1.as f.2.as

/-- The symmetric monoidal structure of `ldM C` for a symmetric monoidal category `C`
(braiding `β`, hexagonators from the hexagon identities, syllepsis from `β_{B,A} = β_{A,B}⁻¹`);
every 2-cell axiom holds since `LocallyDiscrete C` has at most one 2-cell between two 1-cells. -/
def ldSm : SymmetricMonoidalBicategory (ldM C).toTensorAssociator (ldM C).pentagonator
    (ldM C).associahedron (ldM C).tensorUnit (ldM C).twoUnitors where
  braiding := ldβ C
  hexagonators :=
    { hexR := fun A B D => ldIso _ (by
        change (α_ A.as B.as D.as).hom ≫ (β_ A.as (B.as ⊗ D.as)).hom ≫ (α_ B.as D.as A.as).hom =
          ((β_ A.as B.as).hom ⊗ₘ 𝟙 D.as) ≫ (α_ B.as A.as D.as).hom ≫
            (𝟙 B.as ⊗ₘ (β_ A.as D.as).hom)
        simp)
      hexR_naturality := fun _ _ _ => Subsingleton.elim _ _
      hexS := fun A B D => ldIso _ (by
        change (α_ A.as B.as D.as).inv ≫ (β_ (A.as ⊗ B.as) D.as).hom ≫ (α_ D.as A.as B.as).inv =
          (𝟙 A.as ⊗ₘ (β_ B.as D.as).hom) ≫ (α_ A.as D.as B.as).inv ≫
            ((β_ A.as D.as).hom ⊗ₘ 𝟙 B.as)
        simp)
      hexS_naturality := fun _ _ _ => Subsingleton.elim _ _ }
  shuffleOneThree _ _ _ _ := Subsingleton.elim _ _
  shuffleThreeOne _ _ _ _ := Subsingleton.elim _ _
  shuffleTwoTwo _ _ _ _ := Subsingleton.elim _ _
  breenPolytope _ _ _ := Subsingleton.elim _ _
  syllepsis :=
    { app := fun A B => ldIso _ (SymmetricCategory.braiding_swap_eq_inv_braiding B.as A.as)
      naturality := fun _ _ => Subsingleton.elim _ _ }
  compatR _ _ _ := Subsingleton.elim _ _
  compatS _ _ _ := Subsingleton.elim _ _
  symmetric _ _ := Subsingleton.elim _ _

end SymmetricModel

section ModelComponents

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor of objects of `ldM C` is that of `C`. -/
@[simp] lemma ldM_tensorObj_as (X Y : LocallyDiscrete C) :
    ((ldM C).tensorObj X Y).as = X.as ⊗ Y.as := rfl

/-- The unit object of `ldM C` is that of `C`. -/
@[simp] lemma ldM_unit_as : (ldM C).tensorUnit.unit.as = 𝟙_ C := rfl

/-- The tensor of 1-cells of `ldM C` is that of `C`. -/
@[simp] lemma ldM_tensorHom_as {X X' Y Y' : LocallyDiscrete C} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((ldM C).tensorHom f g).as = f.as ⊗ₘ g.as := rfl

/-- The associator of `ldM C` is that of `C`. -/
@[simp] lemma ldM_assocApp_as (X Y Z : LocallyDiscrete C) :
    ((ldM C).assocApp X Y Z).as = (α_ X.as Y.as Z.as).hom := rfl

/-- The inverse associator of `ldM C` is that of `C`. -/
@[simp] lemma ldM_assocInvApp_as (X Y Z : LocallyDiscrete C) :
    ((ldM C).assocInvApp X Y Z).as = (α_ X.as Y.as Z.as).inv := rfl

/-- The left unitor of `ldM C` is that of `C`. -/
@[simp] lemma ldM_lApp_as (X : LocallyDiscrete C) :
    ((ldM C).tensorUnit.lApp X).as = (λ_ X.as).hom := rfl

/-- The right unitor of `ldM C` is that of `C`. -/
@[simp] lemma ldM_rApp_as (X : LocallyDiscrete C) :
    ((ldM C).tensorUnit.rApp X).as = (ρ_ X.as).hom := rfl

/-- The inverse left unitor `l•` of `ldM C` is that of `C`. -/
@[simp] lemma ldM_lInv_as (X : LocallyDiscrete C) :
    (@id (X ⟶ (ldM C).tensorObj (ldM C).tensorUnit.unit X)
      ((ldM C).tensorUnit.leftUnitor.inv.app X)).as = (λ_ X.as).inv := rfl

/-- The inverse right unitor `r•` of `ldM C` is that of `C`. -/
@[simp] lemma ldM_rInv_as (X : LocallyDiscrete C) :
    (@id (X ⟶ (ldM C).tensorObj X (ldM C).tensorUnit.unit)
      ((ldM C).tensorUnit.rightUnitor.inv.app X)).as = (ρ_ X.as).inv := rfl

/-- The braiding of `ldSm C` is that of `C`. -/
@[simp] lemma ldSm_bApp_as [SymmetricCategory C] (X Y : LocallyDiscrete C) :
    ((ldSm C).braiding.bApp X Y).as = (β_ X.as Y.as).hom := rfl

/-- Helper (the transpose identity behind `dualizeRight`): if `c : 1 → X ⊗ Y` and
`e : Y ⊗ X → 1` satisfy the zig-zag on `X`, contracting the `Y`-output of `dualizeRight c g`
with `X` through `e` gives back `g`. -/
theorem transpose_contract {X Y Z W : C} (c : 𝟙_ C ⟶ X ⊗ Y) (e : Y ⊗ X ⟶ 𝟙_ C)
    (hc : c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e = (λ_ X).hom ≫ (ρ_ X).inv) (g : Z ⊗ X ⟶ W) :
    (((ρ_ Z).inv ≫ (𝟙 Z ⊗ₘ c) ≫ (α_ Z X Y).inv ≫ (g ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X) ≫ (α_ W Y X).hom ≫
      (𝟙 W ⊗ₘ e) ≫ (ρ_ W).hom = g := by
  simp only [tensorHom_id, id_tensorHom, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [MonoidalCategory.associator_naturality_left_assoc,
    ← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.rightUnitor_naturality]
  have hK : (ρ_ Z).inv ▷ X ≫ (Z ◁ c) ▷ X ≫ (α_ Z X Y).inv ▷ X ≫ (α_ (Z ⊗ X) Y X).hom ≫
      (Z ⊗ X) ◁ e ≫ (ρ_ (Z ⊗ X)).hom =
      Z ◁ ((λ_ X).inv ≫ (c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e) ≫ (ρ_ X).hom) := by monoidal
  rw [hc] at hK
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id] at hK
  simp only [reassoc_of% hK]

/-- `transpose_contract` for `W = 1`, with the final unitor `l_Y` absorbed. -/
theorem transpose_contract_unit {X Y Z : C} (c : 𝟙_ C ⟶ X ⊗ Y) (e : Y ⊗ X ⟶ 𝟙_ C)
    (hc : c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e = (λ_ X).hom ≫ (ρ_ X).inv) (g : Z ⊗ X ⟶ 𝟙_ C) :
    (((ρ_ Z).inv ≫ (𝟙 Z ⊗ₘ c) ≫ (α_ Z X Y).inv ≫ (g ⊗ₘ 𝟙 Y) ≫ (λ_ Y).hom) ⊗ₘ 𝟙 X) ≫ e = g := by
  have h := transpose_contract c e hc g
  have hl : ((λ_ Y).hom ⊗ₘ 𝟙 X) ≫ e =
      (α_ (𝟙_ C) Y X).hom ≫ (𝟙 (𝟙_ C) ⊗ₘ e) ≫ (ρ_ (𝟙_ C)).hom := by
    simp only [tensorHom_id]; monoidal
  conv_rhs => rw [← h]
  rw [← hl]
  simp only [tensorHom_id, MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- The right cusp of a dual pair of `ldM C` as the zig-zag of `(coev, ev)` in `C`. -/
theorem ld_cuspRight (P : (ldM C).DualPair) :
    P.coev.as ▷ P.right.as ≫ (α_ P.right.as P.left.as P.right.as).hom ≫ P.right.as ◁ P.ev.as =
      (λ_ P.right.as).hom ≫ (ρ_ P.right.as).inv := by
  have h := congrArg Discrete.as (LocallyDiscrete.eq_of_hom P.cuspRight.hom)
  simp only [rightCuspPath, LocallyDiscrete.comp_as, LocallyDiscrete.id_as, ldM_tensorHom_as,
    ldM_assocApp_as, ldM_rApp_as, ldM_lInv_as, tensorHom_id, id_tensorHom] at h
  have h' := (λ_ P.right.as).hom ≫= h =≫ (ρ_ P.right.as).inv
  simpa using h'

omit [MonoidalCategory C] in
/-- In `LocallyDiscrete C`, a left adjoint composed with its right adjoint is `1`. -/
theorem ld_rightAdjoint_as {a b : LocallyDiscrete C} (f : a ⟶ b) [IsLeftAdjoint f] :
    f.as ≫ (rightAdjoint f).as = 𝟙 a.as :=
  (congrArg Discrete.as
    (LocallyDiscrete.eq_of_hom (Bicategory.Adjunction.ofIsLeftAdjoint f).unit)).symm

omit [MonoidalCategory C] in
/-- A 1-cell of `LocallyDiscrete C` whose underlying morphism is invertible is an
equivalence. -/
theorem ld_mem_equivalenceClass {a b : LocallyDiscrete C} (f : a ⟶ b) [IsIso f.as] :
    (equivalenceClass (LocallyDiscrete C)).mem f :=
  ⟨(inv f.as).toLoc, ⟨ldIso _ (by simp)⟩, ⟨ldIso _ (by simp)⟩⟩

end ModelComponents

section ModelCharacterisations

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Characterisation (`⟨ε∨|y⟩ = ε(y)`), in `ldM C` for every monoidal category `C` and every
dual pair: `(ε∨ ⊗ Φ) ≫ ev ≅ l ≫ ε`. -/
theorem dualCounit_tensorHom_ev {P : (ldM C).DualPair} (A : (ldM C).E1Object P.right)
    [IsLeftAdjoint A.unit] :
    Nonempty ((ldM C).tensorHom A.dualCounit (𝟙 P.right) ≫ P.ev ≅
      (ldM C).tensorUnit.lApp P.right ≫ A.counit) :=
  ⟨ldIso _ (by
    simp only [E1Object.dualCounit, LocallyDiscrete.comp_as, LocallyDiscrete.id_as,
      ldM_tensorHom_as, ldM_lApp_as]
    have key : P.coev.as ≫ (A.counit.as ⊗ₘ 𝟙 P.left.as) ≫ (λ_ P.left.as).hom =
        (ρ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ P.coev.as) ≫ (α_ (𝟙_ C) P.right.as P.left.as).inv ≫
        (((λ_ P.right.as).hom ≫ A.counit.as) ⊗ₘ 𝟙 P.left.as) ≫ (λ_ P.left.as).hom := by
      simp only [tensorHom_id]; monoidal
    exact (congrArg (fun t => (t ⊗ₘ 𝟙 P.right.as) ≫ P.ev.as) key).trans
      (transpose_contract_unit _ _ (ld_cuspRight P) _))⟩

variable [SymmetricCategory C]

end ModelCharacterisations

section UnitModel

open MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The self-dual pair `(1, 1)` of `ldM C`, with `ev = λ_1` and `coev = λ_1⁻¹`. -/
def ldUnitPair : (ldM C).DualPair where
  left := ⟨𝟙_ C⟩
  right := ⟨𝟙_ C⟩
  ev := (λ_ (𝟙_ C)).hom.toLoc
  coev := (λ_ (𝟙_ C)).inv.toLoc
  cuspLeft := ldIso _ (by
    change (ρ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
      ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C)
    simp only [tensorHom_id, id_tensorHom]; monoidal)
  cuspRight := ldIso _ (by
    change (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
      (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C)
    simp only [tensorHom_id, id_tensorHom]; monoidal)

/-- The trivial E1 object on the unit of `ldM C`: `η = 1`, `∇ = λ_1`. -/
def ldUnitE1 : (ldM C).E1Object (ldUnitPair C).right where
  unit := 𝟙 _
  mul := (λ_ (𝟙_ C)).hom.toLoc
  assoc := ldIso _ (by
    change ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom =
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).hom) ≫ (λ_ (𝟙_ C)).hom
    simp only [tensorHom_id, id_tensorHom]; monoidal)
  unitLeft := ldIso _ (by
    change (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom
    simp)
  unitRight := ldIso _ (by
    change (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom
    simp [CategoryTheory.MonoidalCategory.unitors_equal])
  pentagon := Subsingleton.elim _ _
  triangle := Subsingleton.elim _ _

/-- The unit `1` of the trivial E1 object is a left adjoint (of itself). -/
instance : IsLeftAdjoint (ldUnitE1 C).unit := IsLeftAdjoint.mk (Bicategory.Adjunction.id _)

/-- Characterisation (degenerate case): the trivial E1 object on the unit, with the self-dual
pair `(1, 1)`, satisfies the adjoint Frobenius condition in the symmetric model `ldM C`, and its
Serre automorphism is trivial, `S^b ≅ 1`. -/
theorem ldUnitE1_isAdjointFrobenius [SymmetricCategory C] :
    ∃ h : (ldUnitE1 C).IsAdjointFrobenius (ldSm C),
      Nonempty ((ldUnitE1 C).serreAutomorphism (ldSm C) h ≅ 𝟙 _) := by
  have hε : (ldUnitE1 C).counit.as = 𝟙 (𝟙_ C) := by
    have h := ld_rightAdjoint_as (ldUnitE1 C).unit
    have hu : (ldUnitE1 C).unit.as = 𝟙 (𝟙_ C) := rfl
    rw [hu] at h
    exact (Category.id_comp _).symm.trans h
  have h1 : IsIso (ldUnitE1 C).pairingTranspose.as := by
    simp only [E1Object.pairingTranspose, E1Object.pairing, dualizeRight, LocallyDiscrete.comp_as,
      ldM_tensorHom_as, ldM_lApp_as, ldM_assocInvApp_as, ldM_rInv_as, hε, Category.assoc]
    change IsIso ((ρ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
      (((λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom)
    infer_instance
  have h2 : IsIso ((ldUnitE1 C).pairingTransposeFlip (ldSm C)).as := by
    simp only [E1Object.pairingTransposeFlip, E1Object.pairing, dualizeRight,
      LocallyDiscrete.comp_as, ldM_tensorHom_as, ldM_lApp_as, ldM_assocInvApp_as, ldM_rInv_as,
      ldSm_bApp_as, hε, Category.assoc]
    change IsIso ((ρ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
      (((β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom)
    infer_instance
  refine ⟨⟨ld_mem_equivalenceClass _, ld_mem_equivalenceClass _⟩, ?_⟩
  refine E1Object.serreAutomorphism_iso_id_of_symm (ldSm C) (ldUnitE1 C) _ (ldIso _ ?_)
  simp only [E1Object.pairing, LocallyDiscrete.comp_as, ldSm_bApp_as, hε]
  change (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = (λ_ (𝟙_ C)).hom ≫ 𝟙 _
  simp [CategoryTheory.MonoidalCategory.unitors_equal,
    CategoryTheory.MonoidalCategory.unitors_inv_equal]

end UnitModel

namespace E1Object.PermModel

open scoped CategoryTheory.Prod

/-- `Perm Bool` is commutative. -/
theorem permBool_mul_comm (a b : Equiv.Perm Bool) : a * b = b * a := by
  revert a b; decide

/-- `Perm Bool` has two elements, `1` and the swap. -/
theorem permBool_cases (x : Equiv.Perm Bool) : x = 1 ∨ x = Equiv.swap false true := by
  revert x; decide

/-- The objects of the 2-group: the integers. -/
structure PermTwoGroup where
  /-- The integer. -/
  n : ℤ

/-- One 1-cell between any two objects; 2-cells `Perm Bool` under multiplication;
identity structure cells. -/
instance permBicategory : Bicategory.{0, 0} PermTwoGroup where
  Hom _ _ := SingleObj (Equiv.Perm Bool)
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact permBool_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The tensor `(m, n) ↦ m + n` on objects, `(η, θ) ↦ ηθ` on 2-cells. -/
def permTensor : PermTwoGroup × PermTwoGroup ⥤ᵖ PermTwoGroup where
  obj p := ⟨p.1.n + p.2.n⟩
  map _ := SingleObj.star _
  map₂ η := (show Equiv.Perm Bool from η.1) * (show Equiv.Perm Bool from η.2)
  map₂_id _ := rfl
  map₂_comp η θ := congrArg
    (fun x => (show Equiv.Perm Bool from θ.1) * x * (show Equiv.Perm Bool from η.2))
    (permBool_mul_comm η.1 θ.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The strong transformation with identity components and cells. -/
def permTrans {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ PermTwoGroup)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app _ := SingleObj.star _
  naturality _ := Iso.refl _
  naturality_naturality η := h₂ η
  naturality_id a := (hI a).symm
  naturality_comp f g := (hC f g).symm

/-- The adjoint equivalence built from `permTrans`. -/
def permEquiv {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ PermTwoGroup)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := permTrans F G h₂ hI hC)
    (g := permTrans G F (fun η => (h₂ η).symm) (fun a => (hI a).symm) fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)

/-- Tensor and associator of the 2-group. -/
def permS : TensorAssociator PermTwoGroup :=
  ⟨permTensor, permEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- Unit `0` and unitors of the 2-group. -/
def permU : TensorUnit permS :=
  ⟨⟨0⟩, permEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
    permEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- The monoidal bicategory structure of the 2-group, identity structure cells. -/
def permMB : MonoidalBicategory PermTwoGroup where
  toTensorAssociator := permS
  pentagonator := ⟨fun _ _ _ _ => Iso.refl _, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := permU
  twoUnitors := ⟨fun _ _ => Iso.refl _, fun _ _ => rfl, fun _ _ => Iso.refl _, fun _ _ => rfl,
    fun _ _ => Iso.refl _, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The swap as an invertible 2-cell between any two parallel 1-cells. -/
def swapIso {a b : PermTwoGroup} (f g : a ⟶ b) : f ≅ g :=
  { hom := (Equiv.swap false true : Equiv.Perm Bool)
    inv := (Equiv.swap false true : Equiv.Perm Bool)
    hom_inv_id := Equiv.swap_mul_self false true
    inv_hom_id := Equiv.swap_mul_self false true }

/-- The trivial E1 structure on `0` (all 2-cells `1`); both laws hold. -/
def permE1Object : permMB.E1Object (⟨0⟩ : PermTwoGroup) :=
  { unit := SingleObj.star _
    mul := SingleObj.star _
    assoc := Iso.refl _
    unitLeft := Iso.refl _
    unitRight := Iso.refl _
    pentagon := Equiv.ext fun x => by revert x; decide +kernel
    triangle := Equiv.ext fun x => by revert x; decide +kernel }

/-- The identity as an invertible 2-cell between any two parallel 1-cells. -/
def oneIso {a b : PermTwoGroup} (f g : a ⟶ b) : f ≅ g :=
  { hom := (1 : Equiv.Perm Bool)
    inv := (1 : Equiv.Perm Bool)
    hom_inv_id := mul_one (1 : Equiv.Perm Bool)
    inv_hom_id := mul_one (1 : Equiv.Perm Bool) }

/-- Every invertible 2-cell of the 2-group is `oneIso` or `swapIso`. -/
theorem iso_cases {a b : PermTwoGroup} {f g : a ⟶ b} (e : f ≅ g) :
    e = oneIso f g ∨ e = swapIso f g := by
  rcases permBool_cases e.hom with h | h
  · exact Or.inl (Iso.ext h)
  · exact Or.inr (Iso.ext h)

/-- In the 2-group, the pentagon forces the associativity 2-cell to be `1`. -/
theorem assoc_hom_eq_one (A : permMB.E1Object (⟨0⟩ : PermTwoGroup)) :
    A.assoc.hom = (1 : Equiv.Perm Bool) := by
  obtain ⟨u, m, e, l, r, hp, -⟩ := A
  obtain ⟨⟩ := u
  obtain ⟨⟩ := m
  rcases iso_cases e with rfl | rfl
  · rfl
  · exact absurd (Equiv.congr_fun hp false) (by decide +kernel)

/-- In the 2-group, the pentagon and the triangle force `λ = ρ`. -/
theorem unitLeft_hom_eq (A : permMB.E1Object (⟨0⟩ : PermTwoGroup)) :
    A.unitLeft.hom = (A.unitRight.hom : Equiv.Perm Bool) := by
  obtain ⟨u, m, e, l, r, hp, ht⟩ := A
  obtain ⟨⟩ := u
  obtain ⟨⟩ := m
  have hb := Equiv.congr_fun hp false
  have hc := Equiv.congr_fun ht false
  rcases iso_cases e with rfl | rfl <;> rcases iso_cases l with rfl | rfl <;>
    rcases iso_cases r with rfl | rfl
  all_goals first
    | rfl
    | (exfalso; revert hb; decide +kernel)
    | (exfalso; revert hc; decide +kernel)

/-- Characterisation (coherence): there is an object `X` with a multiplication, unit data and an
associativity 2-cell `φ ≠ θ m`, an E1 structure on `X`, and every E1 structure on `X` has
associativity 2-cell `θ` of its multiplication: the pentagon cuts `φ` out. -/
theorem exists_assoc_forced :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (M : MonoidalBicategory B) (X : B)
      (θ : ∀ m : M.tensorObj X X ⟶ X,
        M.tensorHom m (𝟙 X) ≫ m ⟶ M.assocApp X X X ≫ M.tensorHom (𝟙 X) m ≫ m)
      (u : M.tensorUnit.unit ⟶ X) (m : M.tensorObj X X ⟶ X)
      (φ : M.tensorHom m (𝟙 X) ≫ m ≅ M.assocApp X X X ≫ M.tensorHom (𝟙 X) m ≫ m)
      (_ : M.tensorHom u (𝟙 X) ≫ m ≅ M.tensorUnit.lApp X)
      (_ : M.tensorHom (𝟙 X) u ≫ m ≅ M.tensorUnit.rApp X),
      φ.hom ≠ θ m ∧ Nonempty (M.E1Object X) ∧ ∀ A : M.E1Object X, A.assoc.hom = θ A.mul :=
  ⟨PermTwoGroup, permBicategory, permMB, ⟨0⟩, fun _ => (1 : Equiv.Perm Bool), SingleObj.star _,
    SingleObj.star _, swapIso _ _, Iso.refl _, Iso.refl _,
    fun h => by have h' := Equiv.congr_fun h false; revert h'; decide +kernel, ⟨permE1Object⟩,
    assoc_hom_eq_one⟩

/-- Characterisation (coherence): there is an E1 structure `A₀` and a left unit 2-cell `ψ` for its
unit and multiplication with `ψ ≠ θ(ρ)`, while every E1 structure on `X` has `λ = θ(ρ)`: the
triangle ties `λ` to `ρ` and cuts `ψ` out. -/
theorem exists_unitLeft_forced :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (M : MonoidalBicategory B) (X : B)
      (θ : ∀ (u : M.tensorUnit.unit ⟶ X) (m : M.tensorObj X X ⟶ X),
        (M.tensorHom (𝟙 X) u ≫ m ⟶ M.tensorUnit.rApp X) →
          (M.tensorHom u (𝟙 X) ≫ m ⟶ M.tensorUnit.lApp X))
      (A₀ : M.E1Object X) (ψ : M.tensorHom A₀.unit (𝟙 X) ≫ A₀.mul ≅ M.tensorUnit.lApp X),
      ψ.hom ≠ θ A₀.unit A₀.mul A₀.unitRight.hom ∧
        ∀ A : M.E1Object X, A.unitLeft.hom = θ A.unit A.mul A.unitRight.hom :=
  ⟨PermTwoGroup, permBicategory, permMB, ⟨0⟩, fun _ _ x => (x : Equiv.Perm Bool), permE1Object,
    swapIso _ _, fun h => by have h' := Equiv.congr_fun h false; revert h'; decide +kernel,
    unitLeft_hom_eq⟩

/-- Characterisation (coherence): there is an object `X` with unit data `(u, m, φ, l, r)` that
satisfies the triangle, with `φ ≠ θ m`, an E1 structure on `X`, and every E1 structure on `X` has
associativity 2-cell `θ` of its multiplication: the pentagon cuts `φ` out even where the triangle
holds. -/
theorem exists_assoc_forced_of_triangle :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (M : MonoidalBicategory B) (X : B)
      (θ : ∀ m : M.tensorObj X X ⟶ X,
        M.tensorHom m (𝟙 X) ≫ m ⟶ M.assocApp X X X ≫ M.tensorHom (𝟙 X) m ≫ m)
      (u : M.tensorUnit.unit ⟶ X) (m : M.tensorObj X X ⟶ X)
      (φ : M.tensorHom m (𝟙 X) ≫ m ≅ M.assocApp X X X ≫ M.tensorHom (𝟙 X) m ≫ m)
      (l : M.tensorHom u (𝟙 X) ≫ m ≅ M.tensorUnit.lApp X)
      (r : M.tensorHom (𝟙 X) u ≫ m ≅ M.tensorUnit.rApp X),
      (M.tensorHom (M.tensorHom (𝟙 X) u) (𝟙 X) ◁ φ.hom ⊗≫
          (M.assocNat (𝟙 X) u (𝟙 X)).hom ▷ (M.tensorHom (𝟙 X) m ≫ m) ⊗≫
          M.assocApp X M.tensorUnit.unit X ◁ (tensorator M.tensor (𝟙 X) (𝟙 X)
            (M.tensorHom u (𝟙 X)) m ≪≫ M.tensorHomIso (λ_ (𝟙 X)) l).hom ▷ m ⊗≫
          (M.twoUnitors.middleApp X X).hom ▷ m =
        𝟙 _ ⊗≫ (tensorator M.tensor (M.tensorHom (𝟙 X) u) m (𝟙 X) (𝟙 X) ≪≫
          M.tensorHomIso r (λ_ (𝟙 X))).hom ▷ m ⊗≫ 𝟙 _) ∧
      φ.hom ≠ θ m ∧ Nonempty (M.E1Object X) ∧ ∀ A : M.E1Object X, A.assoc.hom = θ A.mul :=
  ⟨PermTwoGroup, permBicategory, permMB, ⟨0⟩, fun _ => (1 : Equiv.Perm Bool), SingleObj.star _,
    SingleObj.star _, swapIso _ _, swapIso _ _, oneIso _ _,
    Equiv.ext fun x => by revert x; decide +kernel,
    fun h => by have h' := Equiv.congr_fun h false; revert h'; decide +kernel, ⟨permE1Object⟩,
    assoc_hom_eq_one⟩

end E1Object.PermModel

end CategoryTheory.Bicategory.MonoidalBicategory
