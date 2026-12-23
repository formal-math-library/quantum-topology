/-
A cup and a cap at the two ends undo one another.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Frame
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.TensorAdjunction

/-!
# A cup and a cap on one output

The counit of the copants is that of the adjunctions: `Δ ≫ (e ⊗ 1)` and `Δ ≫ (1 ⊗ e)` are the
inverse unitors, being adjoint to `(u ⊗ 1) ≫ m` and `(1 ⊗ u) ≫ m`.  So a cell `X` between 1-cells
into `A ⊗ A` is known from `X ⊗ 1` followed by `a ≫ (1 ⊗ (m ≫ e))`: tensored once more with an
identity and preceded by `u ≫ Δ` on the right it gives back `X` followed by an equivalence.

## Main definitions

* `BordismPresentation.MappingClass.counitLeftIso`, `counitRightIso`: the counit laws of `Δ`.
* `BordismPresentation.MappingClass.capSecond`: `a ≫ (1 ⊗ (m ≫ e))`.

## Main results

* `BordismPresentation.MappingClass.eq_of_capSecond`: cells are known after it.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- `u ⊣ e`, by `ν` and `μ`. -/
def unitAdjunction (hB : D.BiadjointLaw) : Bicategory.Adjunction D.unit D.counit where
  unit := D.nu
  counit := D.mu
  left_triangle := hB.2.1.1
  right_triangle := hB.2.1.2

/-- The left unitor at `A` as an adjoint equivalence. -/
def leftUnitorApp : Bicategory.Equivalence (N.monoidal.tensorObj N.monoidal.tensorUnit.unit D.obj)
    D.obj :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := N.monoidal.tensorUnit.lApp D.obj)
    (g := N.monoidal.tensorUnit.leftUnitor.inv.app D.obj)
    { hom := N.monoidal.tensorUnit.leftUnitor.unit.hom.as.app D.obj
      inv := N.monoidal.tensorUnit.leftUnitor.unit.inv.as.app D.obj
      hom_inv_id := congrArg (fun t => t.as.app D.obj)
        N.monoidal.tensorUnit.leftUnitor.unit.hom_inv_id
      inv_hom_id := congrArg (fun t => t.as.app D.obj)
        N.monoidal.tensorUnit.leftUnitor.unit.inv_hom_id }
    { hom := N.monoidal.tensorUnit.leftUnitor.counit.hom.as.app D.obj
      inv := N.monoidal.tensorUnit.leftUnitor.counit.inv.as.app D.obj
      hom_inv_id := congrArg (fun t => t.as.app D.obj)
        N.monoidal.tensorUnit.leftUnitor.counit.hom_inv_id
      inv_hom_id := congrArg (fun t => t.as.app D.obj)
        N.monoidal.tensorUnit.leftUnitor.counit.inv_hom_id }

/-- The right unitor at `A` as an adjoint equivalence. -/
def rightUnitorApp : Bicategory.Equivalence (N.monoidal.tensorObj D.obj N.monoidal.tensorUnit.unit)
    D.obj :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := N.monoidal.tensorUnit.rApp D.obj)
    (g := N.monoidal.tensorUnit.rightUnitor.inv.app D.obj)
    { hom := N.monoidal.tensorUnit.rightUnitor.unit.hom.as.app D.obj
      inv := N.monoidal.tensorUnit.rightUnitor.unit.inv.as.app D.obj
      hom_inv_id := congrArg (fun t => t.as.app D.obj)
        N.monoidal.tensorUnit.rightUnitor.unit.hom_inv_id
      inv_hom_id := congrArg (fun t => t.as.app D.obj)
        N.monoidal.tensorUnit.rightUnitor.unit.inv_hom_id }
    { hom := N.monoidal.tensorUnit.rightUnitor.counit.hom.as.app D.obj
      inv := N.monoidal.tensorUnit.rightUnitor.counit.inv.as.app D.obj
      hom_inv_id := congrArg (fun t => t.as.app D.obj)
        N.monoidal.tensorUnit.rightUnitor.counit.hom_inv_id
      inv_hom_id := congrArg (fun t => t.as.app D.obj)
        N.monoidal.tensorUnit.rightUnitor.counit.inv_hom_id }

/-- An adjoint equivalence is an adjunction. -/
def equivalenceAdjunction {B : Type*} [Bicategory B] {a b : B} (e : Bicategory.Equivalence a b) :
    Bicategory.Adjunction e.hom e.inv where
  unit := e.unit.hom
  counit := e.counit.hom
  left_triangle := e.left_triangle_hom
  right_triangle := e.right_triangle_hom

/-- **The left counit law of `Δ`**, adjoint to the left unit law of `m`. -/
def counitLeftIso (hB : D.BiadjointLaw) :
    D.comul ≫ N.monoidal.tensorHom D.counit (𝟙 D.obj) ≅
      N.monoidal.tensorUnit.leftUnitor.inv.app D.obj :=
  Bicategory.conjugateIsoEquiv
    ((rightTensorAdjunction N.monoidal.toTensorAssociator (unitAdjunction D hB) D.obj).comp
      (mulAdjunction D hB)) (equivalenceAdjunction (leftUnitorApp D)) D.leftUnit.symm

/-- **The right counit law of `Δ`**, adjoint to the right unit law of `m`. -/
def counitRightIso (hB : D.BiadjointLaw) :
    D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) D.counit ≅
      N.monoidal.tensorUnit.rightUnitor.inv.app D.obj :=
  Bicategory.conjugateIsoEquiv
    ((leftTensorAdjunction N.monoidal.toTensorAssociator D.obj (unitAdjunction D hB)).comp
      (mulAdjunction D hB)) (equivalenceAdjunction (rightUnitorApp D)) D.rightUnit.symm

/-- The last two of three factors multiplied and capped. -/
abbrev capSecond : N.monoidal.tensorObj (N.monoidal.tensorObj D.obj D.obj) D.obj ⟶
    N.monoidal.tensorObj D.obj N.monoidal.tensorUnit.unit :=
  N.monoidal.assocApp D.obj D.obj D.obj ≫
    N.monoidal.tensorHom (𝟙 D.obj) (D.mul ≫ D.counit)

section Squares

variable {B : Type*} [Bicategory B] {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : B} {P₀ : a₀ ⟶ b₀} {P₁ : a₁ ⟶ b₁}
  {P₂ : a₂ ⟶ b₂} {P₃ : a₃ ⟶ b₃} {R : a₀ ⟶ a₁} {R' : b₀ ⟶ b₁} {T : a₁ ⟶ a₂} {T' : b₁ ⟶ b₂}
  {A : a₂ ⟶ a₃} {A' : b₂ ⟶ b₃}

/-- Three squares in a row. -/
def rowSquare (n₁ : P₀ ≫ R' ≅ R ≫ P₁) (n₂ : P₁ ≫ T' ≅ T ≫ P₂) (n₃ : P₂ ≫ A' ≅ A ≫ P₃) :
    P₀ ≫ (R' ≫ T') ≫ A' ≅ ((R ≫ T) ≫ A) ≫ P₃ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso n₁ T' ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso R n₂ ≪≫ (α_ _ _ _).symm) A' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (R ≫ T) n₃ ≪≫
      (α_ _ _ _).symm

/-- Cells which pass three squares pass them in a row. -/
theorem rowSquare_natural (n₁ : P₀ ≫ R' ≅ R ≫ P₁) (n₂ : P₁ ≫ T' ≅ T ≫ P₂)
    (n₃ : P₂ ≫ A' ≅ A ≫ P₃) {z₀ : P₀ ⟶ P₀} {z₁ : P₁ ⟶ P₁} {z₂ : P₂ ⟶ P₂} {z₃ : P₃ ⟶ P₃}
    (h₁ : z₀ ▷ R' ≫ n₁.hom = n₁.hom ≫ R ◁ z₁) (h₂ : z₁ ▷ T' ≫ n₂.hom = n₂.hom ≫ T ◁ z₂)
    (h₃ : z₂ ▷ A' ≫ n₃.hom = n₃.hom ≫ A ◁ z₃) :
    z₀ ▷ ((R' ≫ T') ≫ A') ≫ (rowSquare n₁ n₂ n₃).hom =
      (rowSquare n₁ n₂ n₃).hom ≫ ((R ≫ T) ≫ A) ◁ z₃ := by
  simp only [rowSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc _ = 𝟙 (P₀ ≫ (R' ≫ T') ≫ A') ⊗≫ (z₀ ▷ R' ≫ n₁.hom) ▷ T' ▷ A' ⊗≫ R ◁ n₂.hom ▷ A' ⊗≫
        (R ≫ T) ◁ n₃.hom ⊗≫ 𝟙 (((R ≫ T) ≫ A) ≫ P₃) := by bicategory
    _ = 𝟙 (P₀ ≫ (R' ≫ T') ≫ A') ⊗≫ n₁.hom ▷ T' ▷ A' ⊗≫
        R ◁ (z₁ ▷ T' ≫ n₂.hom) ▷ A' ⊗≫ (R ≫ T) ◁ n₃.hom ⊗≫ 𝟙 (((R ≫ T) ≫ A) ≫ P₃) := by
        rw [h₁]; bicategory
    _ = 𝟙 (P₀ ≫ (R' ≫ T') ≫ A') ⊗≫ n₁.hom ▷ T' ▷ A' ⊗≫ R ◁ n₂.hom ▷ A' ⊗≫
        (R ≫ T) ◁ (z₂ ▷ A' ≫ n₃.hom) ⊗≫ 𝟙 (((R ≫ T) ≫ A) ≫ P₃) := by
        rw [h₂]; bicategory
    _ = _ := by rw [h₃]; bicategory

end Squares

section Snake

/-- `u ≫ Δ` on the right, bracketed to the left. -/
abbrev cupSecond : N.monoidal.tensorObj D.obj D.obj ⟶
    N.monoidal.tensorObj (N.monoidal.tensorObj (N.monoidal.tensorObj D.obj D.obj) D.obj) D.obj :=
  (N.monoidal.tensorUnit.rightUnitor.inv.app (N.monoidal.tensorObj D.obj D.obj) ≫
    N.monoidal.tensorHom (𝟙 (N.monoidal.tensorObj D.obj D.obj)) (D.unit ≫ D.comul)) ≫
      N.monoidal.assocInvApp (N.monoidal.tensorObj D.obj D.obj) D.obj D.obj

/-- A cup and a cap make an equivalence. -/
def cupCapIso (h : D.RigidityLaw) (hB : D.BiadjointLaw) :
    cupSecond D ≫ N.monoidal.tensorHom (capSecond D) (𝟙 D.obj) ≅
      (N.monoidal.tensorUnit.rightUnitor.inv.app (N.monoidal.tensorObj D.obj D.obj) ≫
          N.monoidal.assocApp D.obj D.obj N.monoidal.tensorUnit.unit) ≫
        N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorUnit.rApp D.obj ≫
          N.monoidal.tensorUnit.leftUnitor.inv.app D.obj) ≫
          N.monoidal.assocInvApp D.obj N.monoidal.tensorUnit.unit D.obj :=
  let S := N.monoidal.toTensorAssociator
  let me := D.mul ≫ D.counit
  let t := D.unit ≫ D.comul
  -- the cap passes the associator
  let i₁ : S.tensorHom (S.tensorHom (𝟙 D.obj) me) (𝟙 D.obj) ≅
      S.assocApp _ _ _ ≫ S.tensorHom (𝟙 D.obj) (S.tensorHom me (𝟙 D.obj)) ≫
        S.assocInvApp _ _ _ :=
    (ρ_ _).symm ≪≫ whiskerLeftIso _ (S.assocUnitIso _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (S.assocNat (𝟙 D.obj) me (𝟙 D.obj)) _ ≪≫ α_ _ _ _
  -- the pentagon
  let k : S.tensorHom (𝟙 D.obj) (S.assocApp D.obj D.obj D.obj) ≫
      S.tensorHom (𝟙 D.obj) (S.assocInvApp D.obj D.obj D.obj) ≅ 𝟙 _ :=
    (S.tensorCompLeft D.obj _ _).symm ≪≫
      S.tensorHomIso (Iso.refl _) (S.assocUnitIso _ _ _).symm ≪≫ S.tensorIdIso _ _
  let i₂ : S.assocInvApp (S.tensorObj D.obj D.obj) D.obj D.obj ≫
      S.tensorHom (S.assocApp D.obj D.obj D.obj) (𝟙 D.obj) ≫ S.assocApp D.obj _ D.obj ≅
        S.assocApp D.obj D.obj _ ≫ S.tensorHom (𝟙 D.obj) (S.assocInvApp D.obj D.obj D.obj) :=
    whiskerLeftIso _ ((ρ_ _).symm ≪≫ whiskerLeftIso _ k.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (α_ _ _ _ ≪≫ N.monoidal.pentagonator.app D.obj D.obj D.obj D.obj) _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫
      whiskerRightIso (S.assocCounitIso _ _ _) _ ≪≫ λ_ _) _
  -- the cup passes the associator
  let i₃ : S.tensorHom (𝟙 (S.tensorObj D.obj D.obj)) t ≫ S.assocApp D.obj D.obj _ ≅
      S.assocApp D.obj D.obj _ ≫ S.tensorHom (𝟙 D.obj) (S.tensorHom (𝟙 D.obj) t) :=
    whiskerRightIso (S.tensorHomIso (S.tensorIdIso D.obj D.obj).symm (Iso.refl t)) _ ≪≫
      S.assocNat (𝟙 D.obj) (𝟙 D.obj) t
  -- the snake on one factor
  let i₄ : S.tensorHom (𝟙 D.obj) t ≫ S.assocInvApp D.obj D.obj D.obj ≫
      S.tensorHom me (𝟙 D.obj) ≅
        N.monoidal.tensorUnit.rApp D.obj ≫ N.monoidal.tensorUnit.leftUnitor.inv.app D.obj :=
    (λ_ _).symm ≪≫ whiskerRightIso (rightUnitorApp D).unit _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _
        (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
            (S.tensorCompRight D.mul D.counit D.obj) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (leftFrameIso D h) _ ≪≫ counitLeftIso D hB)
  whiskerLeftIso _ (S.tensorCompRight _ _ D.obj ≪≫ whiskerLeftIso _ i₁) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _
      ((whiskerLeftIso _ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso i₂ _ ≪≫
        α_ _ _ _) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso i₃ _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (whiskerLeftIso _ (S.tensorCompLeft D.obj _ _).symm ≪≫
        (S.tensorCompLeft D.obj _ _).symm ≪≫ S.tensorHomIso (Iso.refl _) i₄) _)

variable {D}

/-- **A cell into `A ⊗ A` is known from its tensor with an identity followed by the cap.** -/
theorem eq_of_capSecond (h : D.RigidityLaw) (hB : D.BiadjointLaw)
    {P : N.monoidal.tensorObj D.obj D.obj ⟶ N.monoidal.tensorObj D.obj D.obj} {X Y : P ⟶ P}
    (e : tensorMap₂ N.monoidal.tensor X (𝟙 (𝟙 D.obj)) ▷ capSecond D =
      tensorMap₂ N.monoidal.tensor Y (𝟙 (𝟙 D.obj)) ▷ capSecond D) : X = Y := by
  let F : (P ⟶ P) → (N.monoidal.tensorHom (N.monoidal.tensorHom P (𝟙 D.obj)) (𝟙 D.obj) ⟶
      N.monoidal.tensorHom (N.monoidal.tensorHom P (𝟙 D.obj)) (𝟙 D.obj)) := fun Z =>
    tensorMap₂ N.monoidal.tensor (tensorMap₂ N.monoidal.tensor Z (𝟙 (𝟙 D.obj))) (𝟙 (𝟙 D.obj))
  have h₁ : F X ▷ N.monoidal.tensorHom (capSecond D) (𝟙 D.obj) =
      F Y ▷ N.monoidal.tensorHom (capSecond D) (𝟙 D.obj) := by
    have e' := congrArg (fun t => tensorMap₂ N.monoidal.tensor t (𝟙 (𝟙 D.obj))) e
    simp only [tensorMap₂_whiskerRight_left] at e'
    rw [cancel_epi, cancel_mono] at e'
    exact e'
  -- the cup slides through `P`
  let n₁ := N.monoidal.tensorUnit.rightUnitor.inv.naturality P
  let n₂ : N.monoidal.tensorHom P (𝟙 N.monoidal.tensorUnit.unit) ≫
      N.monoidal.tensorHom (𝟙 (N.monoidal.tensorObj D.obj D.obj)) (D.unit ≫ D.comul) ≅
      N.monoidal.tensorHom (𝟙 (N.monoidal.tensorObj D.obj D.obj)) (D.unit ≫ D.comul) ≫
        N.monoidal.tensorHom P (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj)) :=
    tensorator N.monoidal.tensor P (𝟙 (N.monoidal.tensorObj D.obj D.obj)) (𝟙 _) (D.unit ≫
      D.comul) ≪≫
      N.monoidal.tensorHomIso (ρ_ P ≪≫ (λ_ P).symm)
        (λ_ _ ≪≫ (ρ_ _).symm ≪≫
          whiskerLeftIso _ (N.monoidal.tensorIdIso D.obj D.obj).symm) ≪≫
      (tensorator N.monoidal.tensor (𝟙 (N.monoidal.tensorObj D.obj D.obj)) P (D.unit ≫
        D.comul) _).symm
  let n₃ := N.monoidal.assocInvNat P (𝟙 D.obj) (𝟙 D.obj)
  have hn₁ : ∀ Z : P ⟶ P, Z ▷ _ ≫ n₁.hom =
      n₁.hom ≫ _ ◁ tensorMap₂ N.monoidal.tensor Z (𝟙 (𝟙 N.monoidal.tensorUnit.unit)) := fun Z =>
    N.monoidal.tensorUnit.rightUnitor.inv.naturality_naturality Z
  have hn₂ : ∀ Z : P ⟶ P,
      tensorMap₂ N.monoidal.tensor Z (𝟙 (𝟙 N.monoidal.tensorUnit.unit)) ▷ _ ≫ n₂.hom =
        n₂.hom ≫ _ ◁ tensorMap₂ N.monoidal.tensor Z
          (𝟙 (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj))) := fun Z => by
    have hr := tensorMap₂_whiskerRight N.monoidal.tensor Z
      (𝟙 (𝟙 N.monoidal.tensorUnit.unit)) (𝟙 (N.monoidal.tensorObj D.obj D.obj))
      (D.unit ≫ D.comul)
    have hl := tensorMap₂_whiskerLeft N.monoidal.tensor (𝟙 (N.monoidal.tensorObj D.obj D.obj))
      (D.unit ≫ D.comul) Z
      (𝟙 (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj)))
    rw [id_whiskerRight] at hr
    rw [whiskerLeft_id] at hl
    rw [Iso.eq_inv_comp] at hr hl
    simp only [n₂, Iso.trans_hom, Iso.symm_hom, TensorAssociator.tensorHomIso,
      PrelaxFunctor.map₂Iso_hom, Category.assoc]
    change _ ≫ _ ≫ tensorMap₂ N.monoidal.tensor _ _ ≫ _ =
      _ ≫ tensorMap₂ N.monoidal.tensor _ _ ≫ _
    have hl' : (tensorator N.monoidal.tensor (𝟙 _) P (D.unit ≫ D.comul)
          (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj))).inv ≫
        N.monoidal.tensorHom (𝟙 _) (D.unit ≫ D.comul) ◁
          tensorMap₂ N.monoidal.tensor Z (𝟙 (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj))) =
        tensorMap₂ N.monoidal.tensor (𝟙 _ ◁ Z) (𝟙 _) ≫ (tensorator N.monoidal.tensor (𝟙 _) P
          (D.unit ≫ D.comul) (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj))).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hl']
    erw [← reassoc_of% hr]
    rw [← Category.assoc (tensorMap₂ _ _ _), ← tensorMap₂_comp, Category.id_comp,
      ← Category.assoc (tensorMap₂ _ (ρ_ P ≪≫ (λ_ P).symm).hom _), ← tensorMap₂_comp,
      Category.comp_id]
    congr 3
    simp
  have hn₃ : ∀ Z : P ⟶ P,
      tensorMap₂ N.monoidal.tensor Z (𝟙 (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj))) ▷ _ ≫
        n₃.hom = n₃.hom ≫ _ ◁ F Z := fun Z => by
    have h₃ := N.monoidal.associator.inv.naturality_naturality
      (a := ((N.monoidal.tensorObj D.obj D.obj, D.obj), D.obj))
      (b := ((N.monoidal.tensorObj D.obj D.obj, D.obj), D.obj)) (f := (P ×ₘ 𝟙 D.obj) ×ₘ 𝟙 D.obj)
      (g := (P ×ₘ 𝟙 D.obj) ×ₘ 𝟙 D.obj) ((Z ×ₘ 𝟙 _) ×ₘ 𝟙 _)
    exact (congrArg (fun t => tensorMap₂ N.monoidal.tensor Z t ▷ _ ≫ n₃.hom)
      (tensorMap₂_id N.monoidal.tensor (𝟙 D.obj) (𝟙 D.obj)).symm).trans h₃
  let ι : P ≫ cupSecond D ≅
      cupSecond D ≫ N.monoidal.tensorHom (N.monoidal.tensorHom P (𝟙 D.obj)) (𝟙 D.obj) :=
    rowSquare n₁ n₂ n₃
  have hι : ∀ Z : P ⟶ P, Z ▷ cupSecond D ≫ ι.hom = ι.hom ≫ cupSecond D ◁ F Z := fun Z =>
    rowSquare_natural n₁ n₂ n₃ (hn₁ Z) (hn₂ Z) (hn₃ Z)
  refine whiskerRight_injective (cupSecond D ≫ N.monoidal.tensorHom (capSecond D) (𝟙 D.obj))
    ((N.monoidal.assocApp D.obj N.monoidal.tensorUnit.unit D.obj ≫
        N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorUnit.lApp D.obj ≫
          N.monoidal.tensorUnit.rightUnitor.inv.app D.obj) ≫
          N.monoidal.assocInvApp D.obj D.obj N.monoidal.tensorUnit.unit) ≫
            N.monoidal.tensorUnit.rApp (N.monoidal.tensorObj D.obj D.obj)) ?_ ?_
  · let j : N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorUnit.rApp D.obj ≫
          N.monoidal.tensorUnit.leftUnitor.inv.app D.obj) ≫
        N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorUnit.lApp D.obj ≫
          N.monoidal.tensorUnit.rightUnitor.inv.app D.obj) ≅ 𝟙 _ :=
      (N.monoidal.tensorCompLeft D.obj _ _).symm ≪≫
        N.monoidal.tensorHomIso (Iso.refl _) (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (leftUnitorApp D).counit _ ≪≫ λ_ _) ≪≫ (rightUnitorApp D).unit.symm) ≪≫
        N.monoidal.tensorIdIso _ _
    refine Iso.symm ?_ ≪≫ whiskerRightIso (cupCapIso D h hB).symm _
    exact α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _
        ((α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫
          whiskerRightIso (N.monoidal.assocCounitIso _ _ _) _ ≪≫ λ_ _) _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫
          whiskerRightIso j _ ≪≫ λ_ _) _) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (N.monoidal.assocUnitIso _ _ _).symm _ ≪≫ λ_ _) ≪≫
      { hom := N.monoidal.tensorUnit.rightUnitor.counit.hom.as.app
          (N.monoidal.tensorObj D.obj D.obj)
        inv := N.monoidal.tensorUnit.rightUnitor.counit.inv.as.app
          (N.monoidal.tensorObj D.obj D.obj)
        hom_inv_id := congrArg (fun t => t.as.app (N.monoidal.tensorObj D.obj D.obj))
          N.monoidal.tensorUnit.rightUnitor.counit.hom_inv_id
        inv_hom_id := congrArg (fun t => t.as.app (N.monoidal.tensorObj D.obj D.obj))
          N.monoidal.tensorUnit.rightUnitor.counit.inv_hom_id }
  · have hZ : ∀ Z : P ⟶ P,
        Z ▷ (cupSecond D ≫ N.monoidal.tensorHom (capSecond D) (𝟙 D.obj)) =
          (α_ _ _ _).inv ≫ ι.hom ▷ _ ≫ (α_ _ _ _).hom ≫
            cupSecond D ◁ (F Z ▷ N.monoidal.tensorHom (capSecond D) (𝟙 D.obj)) ≫
              (α_ _ _ _).inv ≫ ι.inv ▷ _ ≫ (α_ _ _ _).hom := fun Z => by
      rw [whiskerRight_comp,
        show Z ▷ cupSecond D = ι.hom ≫ cupSecond D ◁ F Z ≫ ι.inv by
          rw [← reassoc_of% hι Z, Iso.hom_inv_id, Category.comp_id]]
      simp
    rw [hZ X, hZ Y, h₁]

end Snake

end BordismPresentation.MappingClass
