/-
The triangle equation of a pseudomonoid as a relation between pasted squares.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid
import Canon.Lemmas.Bicategory.PentagonSquares

/-!
# The equations of a pseudomonoid as relations between squares

A multiplication `m : A ⊗ A → A` has the ends `mulEnd m Y Z = (Y ⊗ Z) ≫ m`.  An associator is
read as a square `assocSquare` on the associativity equivalence, transported along three 1-cells
by `assocSquareAt`; the unitors are read as squares `leftUnitSquare`, `rightUnitSquare` on the
unit equivalences, and squares are tensored through `m` by `mulSquare`.  The right leg of each of
these squares is the identity of `A`.  The triangle equation says that the pasting of the square
of the associator with that of `1 ⊗ l` commutes with the square of `r ⊗ 1` and the middle
2-unitor (`triangleLaw_iff_legsComm`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.PseudomonoidSquares

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B} {U : TensorUnit S} {A : B}
  (m : S.tensorObj A A ⟶ A)

/-- The end `(Y ⊗ Z) ≫ m` of two 1-cells into `A`. -/
abbrev mulEnd {P Q : B} (Y : P ⟶ A) (Z : Q ⟶ A) : S.tensorObj P Q ⟶ A :=
  S.tensorHom Y Z ≫ m

/-- The end `(1 ⊗ 1) ≫ m` is `m`. -/
def mulUnitEnd : mulEnd m (𝟙 A) (𝟙 A) ≅ m :=
  whiskerRightIso (S.tensorIdIso A A) m ≪≫ λ_ m

/-- An associator as a square on the associativity equivalence. -/
def assocSquare (α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m) :
    S.assocApp A A A ≫ (S.tensorHom (𝟙 A) m ≫ m) ≅ (S.tensorHom m (𝟙 A) ≫ m) ≫ 𝟙 A :=
  α.symm ≪≫ (ρ_ _).symm

/-- The end `(m ⊗ 1) ≫ m` preceded by three 1-cells is a nested end. -/
def mulSplitLeft {P Q R : B} (X : P ⟶ A) (Y : Q ⟶ A) (Z : R ⟶ A) :
    S.tensorHom (S.tensorHom X Y) Z ≫ (S.tensorHom m (𝟙 A) ≫ m) ≅
      mulEnd m (mulEnd m X Y) Z :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (Iso.refl _) (ρ_ Z)) _

/-- The end `(1 ⊗ m) ≫ m` preceded by three 1-cells is a nested end. -/
def mulSplitRight {P Q R : B} (X : P ⟶ A) (Y : Q ⟶ A) (Z : R ⟶ A) :
    S.tensorHom X (S.tensorHom Y Z) ≫ (S.tensorHom (𝟙 A) m ≫ m) ≅
      mulEnd m X (mulEnd m Y Z) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (ρ_ X) (Iso.refl _)) _

/-- The square of an associator transported along three 1-cells. -/
def assocSquareAt (α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m)
    {P Q R : B} (X : P ⟶ A) (Y : Q ⟶ A) (Z : R ⟶ A) :
    S.assocApp P Q R ≫ mulEnd m X (mulEnd m Y Z) ≅ mulEnd m (mulEnd m X Y) Z ≫ 𝟙 A :=
  conjSquare (pasteNat (S.assocNat X Y Z).symm (assocSquare m α)) (mulSplitLeft m X Y Z)
    (mulSplitRight m X Y Z)

/-- A left unitor as a square on the left unit equivalence. -/
def leftUnitSquare {u : U.unit ⟶ A} (l : S.tensorHom u (𝟙 A) ≫ m ≅ U.lApp A) :
    U.lApp A ≫ 𝟙 A ≅ mulEnd m u (𝟙 A) ≫ 𝟙 A :=
  whiskerRightIso l.symm (𝟙 A)

/-- A right unitor as a square on the right unit equivalence. -/
def rightUnitSquare {u : U.unit ⟶ A} (r : S.tensorHom (𝟙 A) u ≫ m ≅ U.rApp A) :
    U.rApp A ≫ 𝟙 A ≅ mulEnd m (𝟙 A) u ≫ 𝟙 A :=
  whiskerRightIso r.symm (𝟙 A)

/-- The square of two identities of `A` through `m`. -/
def mulNat : S.tensorHom (𝟙 A) (𝟙 A) ≫ m ≅ m ≫ 𝟙 A :=
  mulUnitEnd m ≪≫ (ρ_ m).symm

/-- The tensor of two squares on the identity of `A`, through `m`. -/
def mulSquare {P P' Q Q' : B} {p : P ⟶ P'} {q : Q ⟶ Q'} {X : P ⟶ A} {X' : P' ⟶ A} {Y : Q ⟶ A}
    {Y' : Q' ⟶ A} (σ : p ≫ X' ≅ X ≫ 𝟙 A) (τ : q ≫ Y' ≅ Y ≫ 𝟙 A) :
    S.tensorHom p q ≫ mulEnd m X' Y' ≅ mulEnd m X Y ≫ 𝟙 A :=
  pasteNat (S.tensorNat σ τ) (mulNat m)

/-- The square of `1 ⊗ l`, from `m`. -/
def triangleLast {u : U.unit ⟶ A} (l : S.tensorHom u (𝟙 A) ≫ m ≅ U.lApp A) :
    S.tensorHom (𝟙 A) (U.lApp A) ≫ m ≅ mulEnd m (𝟙 A) (mulEnd m u (𝟙 A)) ≫ 𝟙 A :=
  conjSquare (mulSquare m (Iso.refl (𝟙 A ≫ 𝟙 A)) (leftUnitSquare m l)) (Iso.refl _)
    (mulUnitEnd m)

/-- The square of `r ⊗ 1`, from `m`. -/
def triangleRight {u : U.unit ⟶ A} (r : S.tensorHom (𝟙 A) u ≫ m ≅ U.rApp A) :
    S.tensorHom (U.rApp A) (𝟙 A) ≫ m ≅ mulEnd m (mulEnd m (𝟙 A) u) (𝟙 A) ≫ 𝟙 A :=
  conjSquare (mulSquare m (rightUnitSquare m r) (Iso.refl (𝟙 A ≫ 𝟙 A))) (Iso.refl _)
    (mulUnitEnd m)

/-- The image of a 2-cell through two unit ends, on the comparisons of composition and units. -/
theorem core_map₂_unit_ends {D : Type*} [Bicategory D] {E : Type*} [Bicategory E] (T : D ⥤ᵖ E)
    {a b : D} {f g : a ⟶ b} (φ : f ⟶ g) (θ : f ≫ 𝟙 b ⟶ g ≫ 𝟙 b)
    (h : θ = (ρ_ f).hom ≫ φ ≫ (ρ_ g).inv) :
    (T.mapComp f (𝟙 b)).inv ≫ T.map₂ θ ≫ (T.mapComp g (𝟙 b)).hom =
      T.map f ◁ (T.mapId b).hom ≫ (ρ_ (T.map f)).hom ≫ T.map₂ φ ≫ (ρ_ (T.map g)).inv ≫
        T.map g ◁ (T.mapId b).inv := by
  subst h
  have hρ : ∀ {a b : D} (p : a ⟶ b), T.map₂ (ρ_ p).inv ≫ (T.mapComp p (𝟙 b)).hom =
      (ρ_ (T.map p)).inv ≫ T.map p ◁ (T.mapId b).inv := by
    intro a b p
    rw [Pseudofunctor.mapComp_id_right_hom, ← T.map₂_comp_assoc, Iso.inv_hom_id, T.map₂_id,
      Category.id_comp]
  simp [Pseudofunctor.map₂_right_unitor, hρ]

/-- The square of `1 ⊗ l` is `1 ⊗ l` whiskered by `m`. -/
theorem triangleLast_inv {u : U.unit ⟶ A} (l : S.tensorHom u (𝟙 A) ≫ m ≅ U.lApp A) :
    (triangleLast m l).inv =
      (ρ_ _).hom ≫ (S.tensorHomIso (Iso.refl (𝟙 A)) l).hom ▷ m := by
  simp only [triangleLast, mulSquare, mulNat, mulUnitEnd, leftUnitSquare, conjSquare, pasteNat,
    TensorAssociator.tensorNat, TensorAssociator.tensorHomIso, tensorator,
    TensorAssociator.tensorIdIso, TensorAssociator.tensorHom, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_inv, Iso.symm_hom, whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_inv, Iso.refl_inv, id_whiskerRight, Category.id_comp, Category.assoc]
  erw [core_map₂_unit_ends S.tensor (f := (𝟙 A ×ₘ mulEnd m u (𝟙 A) : (A, _) ⟶ _))
    (g := (𝟙 A ×ₘ U.lApp A : (A, _) ⟶ _)) (Iso.prod (Iso.refl (𝟙 A)) l).hom]
  rotate_left
  · refine Prod.ext ?_ ?_ <;> simp
  simp only [PrelaxFunctor.map₂Iso_hom]
  simp

/-- The square of `r ⊗ 1` is `r ⊗ 1` whiskered by `m`. -/
theorem triangleRight_inv {u : U.unit ⟶ A} (r : S.tensorHom (𝟙 A) u ≫ m ≅ U.rApp A) :
    (triangleRight m r).inv =
      (ρ_ _).hom ≫ (S.tensorHomIso r (Iso.refl (𝟙 A))).hom ▷ m := by
  simp only [triangleRight, mulSquare, mulNat, mulUnitEnd, rightUnitSquare, conjSquare, pasteNat,
    TensorAssociator.tensorNat, TensorAssociator.tensorHomIso, tensorator,
    TensorAssociator.tensorIdIso, TensorAssociator.tensorHom, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_inv, Iso.symm_hom, whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_inv, Iso.refl_inv, id_whiskerRight, Category.id_comp, Category.assoc]
  erw [core_map₂_unit_ends S.tensor (f := (mulEnd m (𝟙 A) u ×ₘ 𝟙 A : (_, A) ⟶ _))
    (g := (U.rApp A ×ₘ 𝟙 A : (_, A) ⟶ _)) (Iso.prod r (Iso.refl (𝟙 A))).hom]
  rotate_left
  · refine Prod.ext ?_ ?_ <;> simp
  simp only [PrelaxFunctor.map₂Iso_hom]
  simp

/-- The pasting of the triangle, over plain cells. -/
theorem core_triangle {D : Type*} [Bicategory D] {P₀ P₁ Q₀ Q₁ R G : D} {a : P₀ ⟶ P₁}
    {X₀ : P₀ ⟶ Q₀} {X₁ : P₁ ⟶ Q₁} {aM : Q₀ ⟶ Q₁} {y₀ : Q₀ ⟶ R} {y₁ : Q₁ ⟶ R}
    {mm : R ⟶ G} {E₀ : P₀ ⟶ R} {E₁ : P₁ ⟶ R} {L : P₁ ⟶ R} {Rr : P₀ ⟶ R}
    (N : X₀ ≫ aM ≅ a ≫ X₁) (α : y₀ ≫ mm ≅ aM ≫ y₁ ≫ mm) (sL : X₀ ≫ y₀ ≅ E₀)
    (sR : X₁ ≫ y₁ ≅ E₁) (l : E₁ ≅ L) (r : E₀ ≅ Rr) (ν : a ≫ L ≅ Rr)
    (last : L ≫ mm ≅ (E₁ ≫ mm) ≫ 𝟙 G) (right : Rr ≫ mm ≅ (E₀ ≫ mm) ≫ 𝟙 G)
    (hlast : last.inv = (ρ_ _).hom ≫ l.hom ▷ mm) (hright : right.inv = (ρ_ _).hom ≫ r.hom ▷ mm) :
    LegsComm
        (sqVPaste (conjSquare (pasteNat N.symm (α.symm ≪≫ (ρ_ _).symm))
          ((α_ X₀ y₀ mm).symm ≪≫ whiskerRightIso sL mm)
          ((α_ X₁ y₁ mm).symm ≪≫ whiskerRightIso sR mm)) last)
        right ν.hom (λ_ (𝟙 G)).hom ↔
      X₀ ◁ α.hom ⊗≫ N.hom ▷ (y₁ ≫ mm) ⊗≫ a ◁ (sR.hom ≫ l.hom) ▷ mm ⊗≫ ν.hom ▷ mm =
        𝟙 (X₀ ≫ y₀ ≫ mm) ⊗≫ (sL.hom ≫ r.hom) ▷ mm := by
  rw [legsComm_iff_inv, hright]
  let p : (E₀ ≫ mm) ≫ 𝟙 G ≫ 𝟙 G ≅ X₀ ≫ y₀ ≫ mm :=
    whiskerLeftIso _ (λ_ (𝟙 G)) ≪≫ ρ_ _ ≪≫ whiskerRightIso sL.symm mm ≪≫ α_ _ _ _
  have h₁ : (sqVPaste (conjSquare (pasteNat N.symm (α.symm ≪≫ (ρ_ _).symm))
          ((α_ X₀ y₀ mm).symm ≪≫ whiskerRightIso sL mm)
          ((α_ X₁ y₁ mm).symm ≪≫ whiskerRightIso sR mm)) last).inv ≫ ν.hom ▷ mm =
      p.hom ≫ (X₀ ◁ α.hom ⊗≫ N.hom ▷ (y₁ ≫ mm) ⊗≫ a ◁ (sR.hom ≫ l.hom) ▷ mm ⊗≫
        ν.hom ▷ mm) := by
    simp only [p, sqVPaste, conjSquare, pasteNat, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
      Iso.symm_hom, whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_inv,
      whiskerLeftIso_hom, hlast]
    bicategory
  have h₂ : (E₀ ≫ mm) ◁ (λ_ (𝟙 G)).hom ≫ (ρ_ _).hom ≫ r.hom ▷ mm =
      p.hom ≫ (𝟙 (X₀ ≫ y₀ ≫ mm) ⊗≫ (sL.hom ≫ r.hom) ▷ mm) := by
    simp only [p, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    calc
      _ = 𝟙 _ ⊗≫ (sL.inv ≫ sL.hom) ▷ mm ⊗≫ r.hom ▷ mm := by
        rw [Iso.inv_hom_id]; bicategory
      _ = _ := by bicategory
  rw [h₁, h₂, cancel_epi]

/-- The triangle equation as a relation between squares. -/
theorem triangleLaw_iff_legsComm {u : U.unit ⟶ A} (ν : TwoUnitors U)
    (α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m)
    (l : S.tensorHom u (𝟙 A) ≫ m ≅ U.lApp A) (r : S.tensorHom (𝟙 A) u ≫ m ≅ U.rApp A) :
    Pseudomonoid.TriangleLaw ν m u α l r ↔
      LegsComm (sqVPaste (assocSquareAt m α (𝟙 A) u (𝟙 A)) (triangleLast m l))
        (triangleRight m r) (ν.middleApp A A).hom (λ_ (𝟙 A)).hom := by
  refine (iff_of_eq ?_).trans (core_triangle
    (S.assocNat (𝟙 A) u (𝟙 A)) α
    (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (Iso.refl _) (ρ_ (𝟙 A)))
    (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (ρ_ (𝟙 A)) (Iso.refl _))
    (S.tensorHomIso (Iso.refl (𝟙 A)) l) (S.tensorHomIso r (Iso.refl (𝟙 A)))
    (ν.middleApp A A) _ _ (triangleLast_inv m l) (triangleRight_inv m r)).symm
  simp only [Pseudomonoid.TriangleLaw, TensorAssociator.tensorCompLeft,
    TensorAssociator.tensorCompRight, Iso.trans_hom, Iso.symm_hom, Iso.trans_symm, Iso.symm_symm_eq,
    TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.prod_inv, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, unitors_equal]

end CategoryTheory.Bicategory.PseudomonoidSquares
