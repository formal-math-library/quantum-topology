/-
The equivalences between categories of 1-cells that a dual pair of a monoidal bicategory gives.
-/
import Canon.Lemmas.Bicategory.DualityFull
import Canon.Lemmas.HigherFusion.FusionTwo.DualityZero
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Transposition along a dual pair

For a dual pair `(L, R)` in a monoidal bicategory, 1-cells `A ⊗ R ⟶ C` are the same as 1-cells
`A ⟶ C ⊗ L`, and 1-cells `L ⊗ A ⟶ C` the same as 1-cells `A ⟶ R ⊗ C`: creating a pair with the
coevaluation is an equivalence of categories, and evaluating a pair is a pseudoinverse
(Pstrągowski, Lemma 2.5). Both equivalences need both cusp isomorphisms.

* `Checks.MonoidalBicategory.Transposition`: a unit and a counit for two pseudofunctors, with
  `Checks.MonoidalBicategory.Transposition.homEquivalence`, the equivalence that they give.
* `Checks.MonoidalBicategory.leftTransposition`, `Checks.MonoidalBicategory.rightTransposition`:
  those of a dual pair, for tensoring on the left and on the right.
* `Checks.MonoidalBicategory.exists_equivalence_tensor_right`,
  `Checks.MonoidalBicategory.exists_equivalence_tensor_left`: the two equivalences.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace Checks.MonoidalBicategory

section Transposition

variable {B : Type u} [Bicategory.{w, v} B]

/-- A unit and a counit for endo-pseudofunctors `F` and `G` of a bicategory, natural in 1-cells and
2-cells, with triangles filled by invertible 2-cells. -/
structure Transposition (F G : B ⥤ᵖ B) where
  /-- The unit. -/
  unit (a : B) : a ⟶ G.obj (F.obj a)
  /-- The counit. -/
  counit (a : B) : F.obj (G.obj a) ⟶ a
  /-- The naturality squares of the unit. -/
  unitSq {a b : B} (f : a ⟶ b) : f ≫ unit b ≅ unit a ≫ G.map (F.map f)
  /-- The naturality squares of the counit. -/
  counitSq {a b : B} (f : a ⟶ b) : F.map (G.map f) ≫ counit b ≅ counit a ≫ f
  /-- The squares of the unit commute with 2-cells. -/
  unitSq_legs {a b : B} {f g : a ⟶ b} (θ : f ⟶ g) :
    θ ▷ unit b ≫ (unitSq g).hom = (unitSq f).hom ≫ unit a ◁ G.map₂ (F.map₂ θ)
  /-- The squares of the counit commute with 2-cells. -/
  counitSq_legs {a b : B} {f g : a ⟶ b} (θ : f ⟶ g) :
    F.map₂ (G.map₂ θ) ▷ counit b ≫ (counitSq g).hom = (counitSq f).hom ≫ counit a ◁ θ
  /-- The triangle at the values of `F`. -/
  leftTriangle (a : B) : F.map (unit a) ≫ counit (F.obj a) ≅ 𝟙 (F.obj a)
  /-- The triangle at the values of `G`. -/
  rightTriangle (a : B) : unit (G.obj a) ≫ G.map (counit a) ≅ 𝟙 (G.obj a)

namespace Transposition

variable {F G : B ⥤ᵖ B} (T : Transposition F G) (a c : B)

/-- The functor `f ↦ η ≫ G f` from the 1-cells `F a ⟶ c` to the 1-cells `a ⟶ G c`. -/
@[simps]
def functor : (F.obj a ⟶ c) ⥤ (a ⟶ G.obj c) where
  obj f := T.unit a ≫ G.map f
  map θ := T.unit a ◁ G.map₂ θ

/-- The functor `g ↦ F g ≫ ε` from the 1-cells `a ⟶ G c` to the 1-cells `F a ⟶ c`. -/
@[simps]
def inverse : (a ⟶ G.obj c) ⥤ (F.obj a ⟶ c) where
  obj g := F.map g ≫ T.counit c
  map θ := F.map₂ θ ▷ T.counit c

variable {a c}

/-- The 1-cell obtained by transposing `f : F a ⟶ c` there and back is isomorphic to `f`. -/
def inverseFunctorApp (f : F.obj a ⟶ c) : F.map (T.unit a ≫ G.map f) ≫ T.counit c ≅ f :=
  whiskerRightIso (F.mapComp (T.unit a) (G.map f)) (T.counit c) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (F.map (T.unit a)) (T.counitSq f) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (T.leftTriangle a) f ≪≫ λ_ f

/-- The isomorphisms `inverseFunctorApp` are natural. -/
theorem inverseFunctorApp_naturality {f g : F.obj a ⟶ c} (θ : f ⟶ g) :
    F.map₂ (T.unit a ◁ G.map₂ θ) ▷ T.counit c ≫ (T.inverseFunctorApp g).hom =
      (T.inverseFunctorApp f).hom ≫ θ := by
  have h := T.counitSq_legs θ
  simp only [inverseFunctorApp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, F.map₂_whisker_left, comp_whiskerRight, Category.assoc,
    inv_hom_whiskerRight_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (F.mapComp (T.unit a) (G.map f)).hom ▷ T.counit c ⊗≫
          F.map (T.unit a) ◁ (F.map₂ (G.map₂ θ) ▷ T.counit c ≫ (T.counitSq g).hom) ⊗≫
          (T.leftTriangle a).hom ▷ g ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (F.mapComp (T.unit a) (G.map f)).hom ▷ T.counit c ⊗≫
          F.map (T.unit a) ◁ (T.counitSq f).hom ⊗≫
          ((F.map (T.unit a) ≫ T.counit (F.obj a)) ◁ θ ≫ (T.leftTriangle a).hom ▷ g) ⊗≫
            𝟙 _ := by
      rw [h]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- The 1-cell obtained by transposing `g : a ⟶ G c` back and there is isomorphic to `g`. -/
def functorInverseApp (g : a ⟶ G.obj c) : g ≅ T.unit a ≫ G.map (F.map g ≫ T.counit c) :=
  (ρ_ g).symm ≪≫ whiskerLeftIso g (T.rightTriangle c).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (T.unitSq g) (G.map (T.counit c)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (T.unit a) (G.mapComp (F.map g) (T.counit c)).symm

/-- The isomorphisms `functorInverseApp` are natural. -/
theorem functorInverseApp_naturality {f g : a ⟶ G.obj c} (θ : f ⟶ g) :
    θ ≫ (T.functorInverseApp g).hom =
      (T.functorInverseApp f).hom ≫ T.unit a ◁ G.map₂ (F.map₂ θ ▷ T.counit c) := by
  have h := T.unitSq_legs θ
  simp only [functorInverseApp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, G.map₂_whisker_right, whiskerLeft_comp, Category.assoc,
    whiskerLeft_inv_hom_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (θ ▷ 𝟙 (G.obj c) ≫ g ◁ (T.rightTriangle c).inv) ⊗≫
          (T.unitSq g).hom ▷ G.map (T.counit c) ⊗≫
          T.unit a ◁ (G.mapComp (F.map g) (T.counit c)).inv ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (T.rightTriangle c).inv ⊗≫
          (θ ▷ T.unit (G.obj c) ≫ (T.unitSq g).hom) ▷ G.map (T.counit c) ⊗≫
          T.unit a ◁ (G.mapComp (F.map g) (T.counit c)).inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [h]
      bicategory

variable (a c)

/-- **Transposition.** The functor `f ↦ η ≫ G f` is an equivalence from the category of 1-cells
`F a ⟶ c` to that of 1-cells `a ⟶ G c`, with pseudoinverse `g ↦ F g ≫ ε`. -/
def homEquivalence : (F.obj a ⟶ c) ≌ (a ⟶ G.obj c) :=
  CategoryTheory.Equivalence.mk (T.functor a c) (T.inverse a c)
    (NatIso.ofComponents (F := T.functor a c ⋙ T.inverse a c) (G := 𝟭 _)
      (fun f => T.inverseFunctorApp f) fun θ => T.inverseFunctorApp_naturality θ).symm
    (NatIso.ofComponents (F := 𝟭 _) (G := T.inverse a c ⋙ T.functor a c)
      (fun g => T.functorInverseApp g) fun θ => T.functorInverseApp_naturality θ).symm

end Transposition

end Transposition

section DualPair

variable {B : Type u} [Bicategory.{w, v} B] {M : Bicategory.MonoidalBicategory B} (P : M.DualPair)

variable (M) in
/-- Tensoring with `X` on the left. -/
def tensorOnLeft (X : B) : B ⥤ᵖ B :=
  (Prod.sectR X B).toPseudofunctor.comp M.tensor

variable (M) in
/-- Tensoring with `X` on the right. -/
def tensorOnRight (X : B) : B ⥤ᵖ B :=
  (Prod.sectL B X).toPseudofunctor.comp M.tensor

/-- The unit and the counit of the two objects of a dual pair, tensored with on the left. -/
def leftTransposition :
    Transposition (tensorOnLeft M P.left) (tensorOnLeft M P.right) where
  unit := P.coevPath
  counit := P.evPath
  unitSq := P.coevPathSq
  counitSq := P.evPathSq
  unitSq_legs := P.coevPathSq_legs
  counitSq_legs := P.evPathSq_legs
  leftTriangle := P.triangleLeft
  rightTriangle A := HigherFusion.triangleRightApp M P A

end DualPair

section RightTransposition

open Bicategory.MonoidalBicategory Bicategory.TensorAssociator

variable {B : Type u} [Bicategory.{w, v} B] {M : Bicategory.MonoidalBicategory B} (P : M.DualPair)

/-- The 1-cell `A → (A ⊗ R) ⊗ L` which creates a pair `R ⊗ L` behind `A`. -/
def coevPathRight (A : B) : A ⟶ M.tensorObj (M.tensorObj A P.right) P.left :=
  M.rightUnitInv A ≫ M.tensorHom (𝟙 A) P.coev ≫ M.assocInvApp A P.right P.left

/-- The 1-cell `(A ⊗ L) ⊗ R → A` which evaluates the pair `L ⊗ R` behind `A`. -/
def evPathRight (A : B) : M.tensorObj (M.tensorObj A P.left) P.right ⟶ A :=
  M.assocApp A P.left P.right ≫ M.tensorHom (𝟙 A) P.ev ≫ M.tensorUnit.rApp A

/-- The naturality square of `coevPathRight` at a 1-cell. -/
def coevPathRightSq {A A' : B} (g : A ⟶ A') :
    g ≫ coevPathRight P A' ≅
      coevPathRight P A ≫ M.tensorHom (M.tensorHom g (𝟙 P.right)) (𝟙 P.left) :=
  FullyDualPair.sqPaste3 (M.unitorCells A A' g).2.2.2.2.2
    (M.tensorNat (FullyDualPair.sqId g).symm (FullyDualPair.sqId P.coev ≪≫
      whiskerLeftIso P.coev (M.tensorIdIso P.right P.left).symm))
    (M.assocInvNat g (𝟙 P.right) (𝟙 P.left))

/-- The naturality square of `evPathRight` at a 1-cell. -/
def evPathRightSq {A A' : B} (h : A ⟶ A') :
    M.tensorHom (M.tensorHom h (𝟙 P.left)) (𝟙 P.right) ≫ evPathRight P A' ≅
      evPathRight P A ≫ h :=
  FullyDualPair.sqPaste3 (M.assocNat h (𝟙 P.left) (𝟙 P.right))
    (M.tensorNat (FullyDualPair.sqId h).symm
      (whiskerRightIso (M.tensorIdIso P.left P.right) P.ev ≪≫ FullyDualPair.sqId P.ev))
    (M.tensorUnit.rNat h)

/-- The naturality squares of `coevPathRight` commute with 2-cells. -/
theorem coevPathRightSq_legs {A A' : B} {g g' : A ⟶ A'} (θ : g ⟶ g') :
    θ ▷ coevPathRight P A' ≫ (coevPathRightSq P g').hom =
      (coevPathRightSq P g).hom ≫
        coevPathRight P A ◁ M.tensor.map₂ (M.tensor.map₂ (θ ×ₘ 𝟙 (𝟙 P.right)) ×ₘ 𝟙 (𝟙 P.left)) := by
  refine sqPaste3_legs (μ₁ := M.tensor.map₂ (θ ×ₘ 𝟙 (𝟙 M.tensorUnit.unit)))
    (μ₂ := M.tensor.map₂ (θ ×ₘ M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ 𝟙 (𝟙 P.left)))) ?_ ?_ ?_
  · exact M.tensorUnit.rightUnitor.inv.naturality_naturality θ
  · refine M.tensorNat_legs (ν := 𝟙 (𝟙 M.tensorUnit.unit)) (sqId_symm_legs θ) ?_
    rw [M.tensor_map₂_id_id]
    simp
  · exact M.associator.inv.naturality_naturality
      (f := (g ×ₘ 𝟙 P.right) ×ₘ 𝟙 P.left) (g := (g' ×ₘ 𝟙 P.right) ×ₘ 𝟙 P.left)
      ((θ ×ₘ 𝟙 (𝟙 P.right)) ×ₘ 𝟙 (𝟙 P.left))

/-- The naturality squares of `evPathRight` commute with 2-cells. -/
theorem evPathRightSq_legs {A A' : B} {h h' : A ⟶ A'} (φ : h ⟶ h') :
    M.tensor.map₂ (M.tensor.map₂ (φ ×ₘ 𝟙 (𝟙 P.left)) ×ₘ 𝟙 (𝟙 P.right)) ▷ evPathRight P A' ≫
        (evPathRightSq P h').hom =
      (evPathRightSq P h).hom ≫ evPathRight P A ◁ φ := by
  refine sqPaste3_legs (μ₁ := M.tensor.map₂ (φ ×ₘ M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ 𝟙 (𝟙 P.right))))
    (μ₂ := M.tensor.map₂ (φ ×ₘ 𝟙 (𝟙 M.tensorUnit.unit))) ?_ ?_ ?_
  · exact M.associator.hom.naturality_naturality
      (f := (h ×ₘ 𝟙 P.left) ×ₘ 𝟙 P.right) (g := (h' ×ₘ 𝟙 P.left) ×ₘ 𝟙 P.right)
      ((φ ×ₘ 𝟙 (𝟙 P.left)) ×ₘ 𝟙 (𝟙 P.right))
  · refine M.tensorNat_legs (ν' := 𝟙 (𝟙 M.tensorUnit.unit)) (sqId_symm_legs φ) ?_
    rw [M.tensor_map₂_id_id]
    simp
  · exact M.tensorUnit.rightUnitor.hom.naturality_naturality φ

open HigherFusion in
/-- The first triangle behind an object: creating a pair `R ⊗ L` behind `A` and evaluating the pair
`L ⊗ R` behind `A ⊗ R` is isomorphic to the identity of `A ⊗ R`, by the right cusp isomorphism. -/
def behindTriangle (A : B) :
    M.tensorHom (coevPathRight P A) (𝟙 P.right) ≫ evPathRight P (M.tensorObj A P.right) ≅
      𝟙 (M.tensorObj A P.right) :=
  whiskerRightIso
      ((M.compRightId (M.rInv A)
          (M.tensorHom (𝟙 A) P.coev ≫ M.assocInvApp A P.right P.left) P.right).symm ≪≫
        whiskerLeftIso _
          (M.compRightId (M.tensorHom (𝟙 A) P.coev) (M.assocInvApp A P.right P.left)
            P.right).symm)
      (M.assocApp (M.tensorObj A P.right) P.left P.right ≫
        M.tensorHom (𝟙 (M.tensorObj A P.right)) P.ev ≫
        M.tensorUnit.rApp (M.tensorObj A P.right)) ≪⊗≫
    whiskerLeftIso
      (M.tensorHom (M.rInv A) (𝟙 P.right) ≫
        M.tensorHom (M.tensorHom (𝟙 A) P.coev) (𝟙 P.right))
      (whiskerRightIso (pentagonInvLeft M A P.right P.left P.right).symm
        (M.tensorHom (𝟙 (M.tensorObj A P.right)) P.ev ≫
          M.tensorUnit.rApp (M.tensorObj A P.right))) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.rInv A) (𝟙 P.right))
      (whiskerRightIso (M.assocNat (𝟙 A) P.coev (𝟙 P.right))
        (M.tensorHom (𝟙 A) (M.assocApp P.right P.left P.right) ≫
          M.assocInvApp A P.right (M.tensorObj P.left P.right) ≫
          M.tensorHom (𝟙 (M.tensorObj A P.right)) P.ev ≫
          M.tensorUnit.rApp (M.tensorObj A P.right))) ≪⊗≫
    whiskerRightIso (unitInvMiddle M A P.right).symm
      (M.tensorHom (𝟙 A) (M.tensorHom P.coev (𝟙 P.right)) ≫
        M.tensorHom (𝟙 A) (M.assocApp P.right P.left P.right) ≫
        M.assocInvApp A P.right (M.tensorObj P.left P.right) ≫
        M.tensorHom (𝟙 (M.tensorObj A P.right)) P.ev ≫
        M.tensorUnit.rApp (M.tensorObj A P.right)) ≪⊗≫
    whiskerLeftIso
      (M.tensorHom (𝟙 A) (M.lInv P.right) ≫
        M.tensorHom (𝟙 A) (M.tensorHom P.coev (𝟙 P.right)) ≫
        M.tensorHom (𝟙 A) (M.assocApp P.right P.left P.right))
      (whiskerRightIso
        (whiskerLeftIso (M.assocInvApp A P.right (M.tensorObj P.left P.right))
            (M.tensorHomIso (M.tensorIdIso A P.right).symm (Iso.refl P.ev)) ≪≫
          (M.assocInvNat (𝟙 A) (𝟙 P.right) P.ev).symm)
        (M.tensorUnit.rApp (M.tensorObj A P.right))) ≪⊗≫
    whiskerLeftIso
      (M.tensorHom (𝟙 A) (M.lInv P.right) ≫
        M.tensorHom (𝟙 A) (M.tensorHom P.coev (𝟙 P.right)) ≫
        M.tensorHom (𝟙 A) (M.assocApp P.right P.left P.right) ≫
        M.tensorHom (𝟙 A) (M.tensorHom (𝟙 P.right) P.ev))
      (whiskerLeftIso (M.assocInvApp A P.right M.tensorUnit.unit)
          (M.twoUnitors.rightApp A P.right).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (M.assocInvHomId A P.right M.tensorUnit.unit) _ ≪≫ λ_ _) ≪⊗≫
    (M.idTensorPath A (M.lInv P.right) (M.tensorHom P.coev (𝟙 P.right))
      (M.assocApp P.right P.left P.right) (M.tensorHom (𝟙 P.right) P.ev)
      (M.tensorUnit.rApp P.right)).symm ≪≫
    M.tensorHomIso (Iso.refl (𝟙 A)) P.cuspRight ≪≫ M.tensorIdIso A P.right

open HigherFusion in
/-- The second triangle behind an object: creating a pair `R ⊗ L` behind `A ⊗ L` and evaluating the
pair `L ⊗ R` behind `A` is isomorphic to the identity of `A ⊗ L`, by the left cusp isomorphism. -/
def behindTriangle' (A : B) :
    coevPathRight P (M.tensorObj A P.left) ≫ M.tensorHom (evPathRight P A) (𝟙 P.left) ≅
      𝟙 (M.tensorObj A P.left) :=
  whiskerLeftIso
      (M.rInv (M.tensorObj A P.left) ≫ M.tensorHom (𝟙 (M.tensorObj A P.left)) P.coev ≫
        M.assocInvApp (M.tensorObj A P.left) P.right P.left)
      ((M.compRightId (M.assocApp A P.left P.right)
          (M.tensorHom (𝟙 A) P.ev ≫ M.tensorUnit.rApp A) P.left).symm ≪≫
        whiskerLeftIso _
          (M.compRightId (M.tensorHom (𝟙 A) P.ev) (M.tensorUnit.rApp A) P.left).symm) ≪⊗≫
    whiskerLeftIso
      (M.rInv (M.tensorObj A P.left) ≫ M.tensorHom (𝟙 (M.tensorObj A P.left)) P.coev ≫
        M.assocInvApp (M.tensorObj A P.left) P.right P.left ≫
        M.tensorHom (M.assocApp A P.left P.right) (𝟙 P.left))
      (whiskerRightIso (M.assocHomInvId A (M.tensorObj P.left P.right) P.left).symm
        (M.tensorHom (M.tensorHom (𝟙 A) P.ev) (𝟙 P.left) ≫
          M.tensorHom (M.tensorUnit.rApp A) (𝟙 P.left))) ≪⊗≫
    whiskerLeftIso
      (M.rInv (M.tensorObj A P.left) ≫ M.tensorHom (𝟙 (M.tensorObj A P.left)) P.coev)
      (whiskerRightIso (assocPentagon M A P.left P.right P.left).symm
        (M.assocInvApp A (M.tensorObj P.left P.right) P.left ≫
          M.tensorHom (M.tensorHom (𝟙 A) P.ev) (𝟙 P.left) ≫
          M.tensorHom (M.tensorUnit.rApp A) (𝟙 P.left))) ≪⊗≫
    whiskerLeftIso (M.rInv (M.tensorObj A P.left))
      (whiskerRightIso
        (whiskerRightIso (M.tensorHomIso (M.tensorIdIso A P.left).symm (Iso.refl P.coev))
            (M.assocApp A P.left (M.tensorObj P.right P.left)) ≪≫
          M.assocNat (𝟙 A) (𝟙 P.left) P.coev)
        (M.tensorHom (𝟙 A) (M.assocInvApp P.left P.right P.left) ≫
          M.assocInvApp A (M.tensorObj P.left P.right) P.left ≫
          M.tensorHom (M.tensorHom (𝟙 A) P.ev) (𝟙 P.left) ≫
          M.tensorHom (M.tensorUnit.rApp A) (𝟙 P.left))) ≪⊗≫
    whiskerRightIso (rightUnitInvTensor M A P.left).symm
      (M.tensorHom (𝟙 A) (M.tensorHom (𝟙 P.left) P.coev) ≫
        M.tensorHom (𝟙 A) (M.assocInvApp P.left P.right P.left) ≫
        M.assocInvApp A (M.tensorObj P.left P.right) P.left ≫
        M.tensorHom (M.tensorHom (𝟙 A) P.ev) (𝟙 P.left) ≫
        M.tensorHom (M.tensorUnit.rApp A) (𝟙 P.left)) ≪⊗≫
    whiskerLeftIso
      (M.tensorHom (𝟙 A) (M.rInv P.left) ≫
        M.tensorHom (𝟙 A) (M.tensorHom (𝟙 P.left) P.coev) ≫
        M.tensorHom (𝟙 A) (M.assocInvApp P.left P.right P.left))
      (whiskerRightIso (M.assocInvNat (𝟙 A) P.ev (𝟙 P.left)).symm
        (M.tensorHom (M.tensorUnit.rApp A) (𝟙 P.left))) ≪⊗≫
    whiskerLeftIso
      (M.tensorHom (𝟙 A) (M.rInv P.left) ≫
        M.tensorHom (𝟙 A) (M.tensorHom (𝟙 P.left) P.coev) ≫
        M.tensorHom (𝟙 A) (M.assocInvApp P.left P.right P.left) ≫
        M.tensorHom (𝟙 A) (M.tensorHom P.ev (𝟙 P.left)))
      (whiskerLeftIso (M.assocInvApp A M.tensorUnit.unit P.left)
          (M.twoUnitors.middleApp A P.left).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (M.assocInvHomId A M.tensorUnit.unit P.left) _ ≪≫ λ_ _) ≪⊗≫
    (M.idTensorPath A (M.rInv P.left) (M.tensorHom (𝟙 P.left) P.coev)
      (M.assocInvApp P.left P.right P.left) (M.tensorHom P.ev (𝟙 P.left))
      (M.tensorUnit.lApp P.left)).symm ≪≫
    M.tensorHomIso (Iso.refl (𝟙 A)) P.cuspLeft ≪≫ M.tensorIdIso A P.left

/-- The unit and the counit of the two objects of a dual pair, tensored with on the right. -/
def rightTransposition :
    Transposition (tensorOnRight M P.right) (tensorOnRight M P.left) where
  unit := coevPathRight P
  counit := evPathRight P
  unitSq := coevPathRightSq P
  counitSq := evPathRightSq P
  unitSq_legs := coevPathRightSq_legs P
  counitSq_legs := evPathRightSq_legs P
  leftTriangle := behindTriangle P
  rightTriangle := behindTriangle' P

/-- **Lemma 2.5, first half.** For a dual pair `(L, R)`, creating a pair `R ⊗ L` behind `A` and then
applying `f ⊗ L` is an equivalence from the category of 1-cells `f : A ⊗ R ⟶ C` to that of 1-cells
`A ⟶ C ⊗ L`; a pseudoinverse applies `g ⊗ R` and evaluates the pair `L ⊗ R` behind `C`. -/
theorem exists_equivalence_tensor_right (A C : B) :
    ∃ e : (M.tensorObj A P.right ⟶ C) ≌ (A ⟶ M.tensorObj C P.left),
      (∀ f, e.functor.obj f = (M.rightUnitInv A ≫ M.tensorHom (𝟙 A) P.coev ≫
        M.assocInvApp A P.right P.left) ≫ M.tensorHom f (𝟙 P.left)) ∧
      ∀ g, e.inverse.obj g = M.tensorHom g (𝟙 P.right) ≫
        M.assocApp C P.left P.right ≫ M.tensorHom (𝟙 C) P.ev ≫ M.tensorUnit.rApp C :=
  ⟨(rightTransposition P).homEquivalence A C, fun _ => rfl, fun _ => rfl⟩

/-- **Lemma 2.5, second half.** For a dual pair `(L, R)`, creating a pair `R ⊗ L` in front of `A`
and then applying `R ⊗ f` is an equivalence from the category of 1-cells `f : L ⊗ A ⟶ C` to that
of 1-cells `A ⟶ R ⊗ C`; a pseudoinverse applies `L ⊗ g` and evaluates the pair `L ⊗ R` in front
of `C`. -/
theorem exists_equivalence_tensor_left (A C : B) :
    ∃ e : (M.tensorObj P.left A ⟶ C) ≌ (A ⟶ M.tensorObj P.right C),
      (∀ f, e.functor.obj f = (M.leftUnitInv A ≫ M.tensorHom P.coev (𝟙 A) ≫
        M.assocApp P.right P.left A) ≫ M.tensorHom (𝟙 P.right) f) ∧
      ∀ g, e.inverse.obj g = M.tensorHom (𝟙 P.left) g ≫
        M.assocInvApp P.left P.right C ≫ M.tensorHom P.ev (𝟙 C) ≫ M.tensorUnit.lApp C :=
  ⟨(leftTransposition P).homEquivalence A C, fun _ => rfl, fun _ => rfl⟩

end RightTransposition

end Checks.MonoidalBicategory

end
