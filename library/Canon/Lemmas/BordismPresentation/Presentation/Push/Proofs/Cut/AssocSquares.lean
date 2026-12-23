/-
Joins associate.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.JoinNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinMates
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.UnitKelly

/-!
# Joins associate

Joins and splittings are mates of the left unit of the pants, which commutes with their
associativity by Kelly's lemma.  So a splitting and a join of three colours are the join and the
splitting, through the associativity.

## Main results

* `Push.TailMove.join_hom_mate`, `Push.TailMove.join_inv_mate`: joins and splittings as mates.
* `Push.hasAssocSquares`.
-/

universe w v u₁

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom tensorHom₂ tensorIso tensorId)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B]

/-- The forward cell of a map given by the head, read after the identity of the pairs. -/
theorem mate_hom_eq {Y₁ Y₂ I : B} {D : Y₂ ⟶ Y₁} {P : Y₂ ⟶ Y₁} (x : D ⟶ P) (t : Y₁ ⟶ I) :
    𝟙 Y₂ ◁ (x ▷ t) ≫ (α_ (𝟙 Y₂) P t).inv ≫ (ρ_ P ≪≫ (λ_ P).symm).inv ▷ t ≫
        (α_ P (𝟙 Y₁) t).hom =
      ((α_ (𝟙 Y₂) D t).symm ≪≫ whiskerRightIso (ρ_ D ≪≫ (λ_ D).symm).symm t ≪≫
          α_ D (𝟙 Y₁) t).hom ≫ x ▷ (𝟙 Y₁ ≫ t) := by
  dsimp [whiskerRightIso]
  bicategory

/-- The backward cell of a map given by the head, read after the identity of the pairs. -/
theorem mate_inv_eq {Y₀ Y₁ Y₂ I : B} {C : Y₁ ⟶ Y₀} {D : Y₂ ⟶ Y₁} {P : Y₂ ⟶ Y₁} (x : P ⟶ D)
    {t : Y₀ ⟶ I} {s : Y₁ ⟶ I} {s' : Y₂ ⟶ I} (j : s ≅ C ≫ t) (k : s' ≅ D ≫ s) :
    P ◁ j.hom ≫ (α_ _ _ _).inv ≫ (x ▷ C) ▷ t ≫ (α_ _ _ _).hom ≫ D ◁ j.inv ≫ k.inv =
      x ▷ s ≫ k.inv := by
  calc
    _ = 𝟙 _ ⊗≫ (P ◁ j.hom ≫ x ▷ (C ≫ t)) ⊗≫ D ◁ j.inv ⊗≫ k.inv := by bicategory
    _ = 𝟙 _ ⊗≫ x ▷ s ⊗≫ D ◁ (j.hom ≫ j.inv) ⊗≫ k.inv := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A comparison moved to the other side of an equation of cells. -/
theorem whiskered_cancel {Z Y K : B} {O : Z ⟶ Y} {f g : Y ⟶ K} {h : Z ⟶ K} (φ : f ≅ g)
    {x : O ≫ g ≅ h} {y : O ≫ f ≅ h} (e : y = whiskerLeftIso O φ ≪≫ x) :
    x = whiskerLeftIso O φ.symm ≪≫ y := by
  subst e
  ext
  simp

variable {Z Y₁ Y₂ Y₃ I : B} {P : Y₂ ⟶ Y₁} {P' : Y₃ ⟶ Y₂} {Q : Y₃ ⟶ Y₂} {C₁ : Y₂ ⟶ Y₁}
  {C₂ : Y₃ ⟶ Y₂} {U₁ : Y₁ ⟶ Y₂} {U₂ : Y₂ ⟶ Y₃} {cN : BicatSquare C₂ C₁ Q P}
  {uN : BicatSquare U₂ U₁ P Q} {A : BicatSquare P' P Q P} {l₁ : U₁ ≫ P ≅ 𝟙 Y₁}
  {l₂ : U₂ ≫ P' ≅ 𝟙 Y₂}
  (hK : BicatSquare.IsCompatible (BicatSquare.paste uN A) (BicatSquare.id P) l₂ l₁)
include hK

/-- The left unit of associated pants, forward. -/
theorem assoc_unit_hom :
    U₂ ◁ A.hom ⊗≫ l₂.hom ▷ P =
      𝟙 (U₂ ≫ Q ≫ P) ⊗≫ uN.inv ▷ P ⊗≫ P ◁ l₁.hom ⊗≫ 𝟙 (𝟙 Y₂ ≫ P) := by
  simp only [BicatSquare.IsCompatible, BicatSquare.paste, BicatSquare.id, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hK
  symm
  calc
    _ = 𝟙 _ ⊗≫ uN.inv ▷ P ⊗≫ (P ◁ l₁.hom ≫ (ρ_ P).hom ≫ (λ_ P).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (uN.inv ≫ uN.hom) ▷ P ⊗≫ U₂ ◁ A.hom ⊗≫ l₂.hom ▷ P ⊗≫ 𝟙 _ := by
      rw [hK]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A mate forward of associated pants. -/
theorem merge_assoc {μ₁ : C₁ ≫ U₁ ⟶ 𝟙 Y₂} {μ₂ : C₂ ≫ U₂ ⟶ 𝟙 Y₃}
    (hμ : Q ◁ μ₁ ≫ (BicatSquare.id Q).hom = (BicatSquare.paste cN uN).hom ≫ μ₂ ▷ Q) :
    𝟙 (Q ≫ C₁) ⊗≫ cN.hom ⊗≫ mateForward l₂ μ₂ ▷ P =
      𝟙 (Q ≫ C₁) ⊗≫ Q ◁ mateForward l₁ μ₁ ⊗≫ A.hom := by
  have hl := assoc_unit_hom hK
  have hl' : P ◁ l₁.inv ⊗≫ uN.hom ▷ P ⊗≫ U₂ ◁ A.hom =
      𝟙 (P ≫ 𝟙 Y₁) ⊗≫ l₂.inv ▷ P ⊗≫ 𝟙 (U₂ ≫ P' ≫ P) := by
    calc
      _ = 𝟙 _ ⊗≫ P ◁ l₁.inv ⊗≫ uN.hom ▷ P ⊗≫
            (U₂ ◁ A.hom ⊗≫ l₂.hom ▷ P) ⊗≫ l₂.inv ▷ P ⊗≫ 𝟙 _ := by
        calc
          _ = 𝟙 _ ⊗≫ P ◁ l₁.inv ⊗≫ uN.hom ▷ P ⊗≫ U₂ ◁ A.hom ⊗≫
                (l₂.hom ≫ l₂.inv) ▷ P ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
          _ = _ := by bicategory
      _ = 𝟙 _ ⊗≫ P ◁ l₁.inv ⊗≫ (uN.hom ≫ uN.inv) ▷ P ⊗≫ P ◁ l₁.hom ⊗≫
            l₂.inv ▷ P ⊗≫ 𝟙 _ := by
        rw [hl]; bicategory
      _ = 𝟙 _ ⊗≫ P ◁ (l₁.inv ≫ l₁.hom) ⊗≫ l₂.inv ▷ P ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  simp only [BicatSquare.paste, BicatSquare.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hμ
  have hμ' : Q ◁ μ₁ = (α_ _ _ _).inv ≫ cN.hom ▷ U₁ ≫ (α_ _ _ _).hom ≫ C₂ ◁ uN.hom ≫
      (α_ _ _ _).inv ≫ μ₂ ▷ Q ≫ (λ_ Q).hom ≫ (ρ_ Q).inv := by
    rw [← cancel_mono ((ρ_ Q).hom ≫ (λ_ Q).inv), hμ]
    simp
  dsimp only [mateForward]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (Q ≫ C₁) ◁ l₁.inv ⊗≫ (Q ◁ μ₁) ▷ P ⊗≫ A.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((Q ≫ C₁) ◁ l₁.inv ≫ cN.hom ▷ (U₁ ≫ P)) ⊗≫ C₂ ◁ uN.hom ▷ P ⊗≫
          (μ₂ ▷ (Q ≫ P) ≫ 𝟙 Y₃ ◁ A.hom) ⊗≫ 𝟙 _ := by
      rw [hμ']; bicategory
    _ = 𝟙 _ ⊗≫ cN.hom ⊗≫ C₂ ◁ (P ◁ l₁.inv ⊗≫ uN.hom ▷ P ⊗≫ U₂ ◁ A.hom) ⊗≫
          μ₂ ▷ (P' ≫ P) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (θ := l₁.inv), ← whisker_exchange (θ := A.hom)]; bicategory
    _ = _ := by rw [hl']; bicategory

/-- A mate backward of associated pants. -/
theorem split_assoc {μ₁ : 𝟙 Y₂ ⟶ C₁ ≫ U₁} {μ₂ : 𝟙 Y₃ ⟶ C₂ ≫ U₂}
    (hμ : Q ◁ μ₁ ≫ (BicatSquare.paste cN uN).hom = (BicatSquare.id Q).hom ≫ μ₂ ▷ Q) :
    𝟙 (P' ≫ P) ⊗≫ mateBackward l₂ μ₂ ▷ P ⊗≫ cN.inv =
      𝟙 (P' ≫ P) ⊗≫ A.inv ⊗≫ Q ◁ mateBackward l₁ μ₁ ⊗≫ 𝟙 (Q ≫ C₁) := by
  have hl := assoc_unit_hom hK
  have hl' : U₂ ◁ A.inv ⊗≫ uN.inv ▷ P ⊗≫ P ◁ l₁.hom =
      𝟙 (U₂ ≫ P' ≫ P) ⊗≫ l₂.hom ▷ P ⊗≫ 𝟙 (P ≫ 𝟙 Y₁) := by
    calc
      _ = 𝟙 _ ⊗≫ U₂ ◁ A.inv ⊗≫ (𝟙 (U₂ ≫ Q ≫ P) ⊗≫ uN.inv ▷ P ⊗≫ P ◁ l₁.hom ⊗≫
            𝟙 (𝟙 Y₂ ≫ P)) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ U₂ ◁ (A.inv ≫ A.hom) ⊗≫ l₂.hom ▷ P ⊗≫ 𝟙 _ := by
        rw [← hl]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  simp only [BicatSquare.paste, BicatSquare.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hμ
  have hμ' : Q ◁ μ₁ = (ρ_ Q).hom ≫ (λ_ Q).inv ≫ μ₂ ▷ Q ≫ (α_ _ _ _).hom ≫ C₂ ◁ uN.inv ≫
      (α_ _ _ _).inv ≫ cN.inv ▷ U₁ ≫ (α_ _ _ _).hom := by
    simp only [Category.assoc] at hμ
    rw [← cancel_mono ((α_ _ _ _).inv ≫ cN.hom ▷ U₁ ≫ (α_ _ _ _).hom ≫ C₂ ◁ uN.hom ≫
      (α_ _ _ _).inv), hμ]
    simp
  dsimp only [mateBackward]
  symm
  calc
    _ = 𝟙 _ ⊗≫ A.inv ⊗≫ (Q ◁ μ₁) ▷ P ⊗≫ (Q ≫ C₁) ◁ l₁.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 Y₃ ◁ A.inv ≫ μ₂ ▷ (Q ≫ P)) ⊗≫ C₂ ◁ uN.inv ▷ P ⊗≫
          (cN.inv ▷ (U₁ ≫ P) ≫ (Q ≫ C₁) ◁ l₁.hom) ⊗≫ 𝟙 _ := by
      rw [hμ']; bicategory
    _ = 𝟙 _ ⊗≫ μ₂ ▷ (P' ≫ P) ⊗≫ C₂ ◁ (U₂ ◁ A.inv ⊗≫ uN.inv ▷ P ⊗≫ P ◁ l₁.hom) ⊗≫
          cN.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (θ := A.inv), ← whisker_exchange (θ := l₁.hom)]; bicategory
    _ = _ := by rw [hl']; bicategory

/-- The cups carried along associated pants agree. -/
theorem assoc_cups_eq {O : Z ⟶ Y₁} :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (O ≫ U₁) uN.symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso O l₁ ≪≫ ρ_ O) U₁) P ≪≫
          (α_ _ _ _ ≪≫ whiskerLeftIso O l₁ ≪≫ ρ_ O) =
      whiskerLeftIso ((O ≫ U₁) ≫ U₂) A ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (O ≫ U₁) l₂ ≪≫ ρ_ _) P ≪≫
          (α_ _ _ _ ≪≫ whiskerLeftIso O l₁ ≪≫ ρ_ O) := by
  have hl := assoc_unit_hom hK
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (O ≫ U₁) ◁ (U₂ ◁ A.hom ⊗≫ l₂.hom ▷ P) ⊗≫ O ◁ l₁.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (O ≫ U₁) ◁ uN.inv ▷ P ⊗≫ O ◁ (U₁ ≫ P) ◁ l₁.hom ⊗≫ O ◁ l₁.hom ▷ 𝟙 Y₁ ⊗≫
          𝟙 _ := by
      rw [hl]; bicategory
    _ = 𝟙 _ ⊗≫ (O ≫ U₁) ◁ uN.inv ▷ P ⊗≫ O ◁ ((U₁ ≫ P) ◁ l₁.hom ≫ l₁.hom ▷ 𝟙 Y₁) ⊗≫
          𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

variable {s₁ : Y₁ ⟶ I} {s₂ : Y₂ ⟶ I} {s₃ : Y₃ ⟶ I} (k₂ : s₂ ≅ C₁ ≫ s₁) (k₃ : s₃ ≅ C₂ ≫ s₂)

/-- A split behind a colour and a join are a join and a split, through the associativity. -/
theorem assoc_mate_eq {μ₁ : C₁ ≫ U₁ ⟶ 𝟙 Y₂} {μ₂ : C₂ ≫ U₂ ⟶ 𝟙 Y₃}
    (hμ : Q ◁ μ₁ ≫ (BicatSquare.id Q).hom = (BicatSquare.paste cN uN).hom ≫ μ₂ ▷ Q)
    (σ : P ⟶ C₁) :
    (Q ◁ k₂.hom ≫ passBackward cN (σ ▷ s₁ ≫ k₂.inv) ≫ k₃.inv) ≫
        (k₃.hom ≫ mateForward l₂ μ₂ ▷ s₂) =
      Q ◁ (k₂.hom ≫ mateForward l₁ μ₁ ▷ s₁) ≫ (α_ _ _ _).inv ≫ A.hom ▷ s₁ ≫
        (α_ _ _ _).hom ≫ P' ◁ (σ ▷ s₁ ≫ k₂.inv) := by
  have h := merge_assoc hK hμ
  simp only [passBackward]
  generalize mateForward l₂ μ₂ = ρ₂, mateForward l₁ μ₁ = ρ₁ at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ Q ◁ k₂.hom ⊗≫ cN.hom ▷ s₁ ⊗≫ C₂ ◁ (σ ▷ s₁ ⊗≫ k₂.inv) ⊗≫
          (k₃.inv ≫ k₃.hom) ⊗≫ ρ₂ ▷ s₂ := by bicategory
    _ = 𝟙 _ ⊗≫ Q ◁ k₂.hom ⊗≫ cN.hom ▷ s₁ ⊗≫
          (C₂ ◁ (σ ▷ s₁ ⊗≫ k₂.inv) ≫ ρ₂ ▷ s₂) := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ Q ◁ k₂.hom ⊗≫ (𝟙 (Q ≫ C₁) ⊗≫ cN.hom ⊗≫ ρ₂ ▷ P) ▷ s₁ ⊗≫
          P' ◁ (σ ▷ s₁ ⊗≫ k₂.inv) := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

/-- A split and a join behind a colour are a join and a split, through the associativity. -/
theorem assoc_mate_symm_eq {μ₁ : 𝟙 Y₂ ⟶ C₁ ≫ U₁} {μ₂ : 𝟙 Y₃ ⟶ C₂ ≫ U₂}
    (hμ : Q ◁ μ₁ ≫ (BicatSquare.paste cN uN).hom = (BicatSquare.id Q).hom ≫ μ₂ ▷ Q)
    (ρ : C₁ ⟶ P) :
    (mateBackward l₂ μ₂ ▷ s₂ ≫ k₃.inv) ≫
        (k₃.hom ≫ passForward cN (k₂.hom ≫ ρ ▷ s₁) ≫ Q ◁ k₂.inv) =
      P' ◁ (k₂.hom ≫ ρ ▷ s₁) ≫ (α_ _ _ _).inv ≫ A.inv ▷ s₁ ≫ (α_ _ _ _).hom ≫
        Q ◁ (mateBackward l₁ μ₁ ▷ s₁ ≫ k₂.inv) := by
  have h := split_assoc hK hμ
  simp only [passForward]
  generalize mateBackward l₂ μ₂ = σ₂, mateBackward l₁ μ₁ = σ₁ at h ⊢
  calc
    _ = σ₂ ▷ s₂ ⊗≫ (k₃.inv ≫ k₃.hom) ⊗≫ C₂ ◁ (k₂.hom ≫ ρ ▷ s₁) ⊗≫ cN.inv ▷ s₁ ⊗≫
          Q ◁ k₂.inv := by bicategory
    _ = (σ₂ ▷ s₂ ≫ C₂ ◁ (k₂.hom ≫ ρ ▷ s₁)) ⊗≫ cN.inv ▷ s₁ ⊗≫ Q ◁ k₂.inv := by
      rw [Iso.inv_hom_id]; bicategory
    _ = P' ◁ (k₂.hom ≫ ρ ▷ s₁) ⊗≫ (𝟙 (P' ≫ P) ⊗≫ σ₂ ▷ P ⊗≫ cN.inv) ▷ s₁ ⊗≫
          Q ◁ k₂.inv := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}

/-- The cap is left adjoint to the cup. -/
def counitAdjunction (hB : D.BiadjointLaw) : Bicategory.Adjunction D.counit D.unit where
  unit := D.muDagger
  counit := D.nuDagger
  left_triangle := hB.2.2.2.1
  right_triangle := hB.2.2.2.2

variable (hB : D.BiadjointLaw) (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
include hB hu

/-- The cell forward of a join is the mate of the left unit. -/
theorem TailMove.join_hom_mate :
    (TailMove.join D q []).hom = (tailBehind D (q := q + 1) []).hom ≫
      Forest.mergeHead D.leftUnit D.mu (Forest.slots D.obj q) ▷
        tail D ([] : List (Fin (q + 1) × Fin (q + 1))) := by
  refine Eq.trans ?_ (mate_hom_eq _ _)
  exact congrArg
    (fun x => pairsRun D ([] : List (Fin (q + 2) × Fin (q + 2))) ◁ x ≫ (α_ _ _ _).inv ≫ _ ≫
      (α_ _ _ _).hom)
    (Forest.joinMerge_eq hu (MappingClass.unitAdjunction D hB) q)

/-- The cell backward of a join is the mate of the left unit. -/
theorem TailMove.join_inv_mate :
    (TailMove.join D q []).inv =
      Forest.splitHead D.leftUnit D.muDagger (Forest.slots D.obj q) ▷
          tail D ([] : List (Fin (q + 1) × Fin (q + 1))) ≫
        (tailBehind D (q := q + 1) []).inv := by
  refine (TailMove.join_inv D).trans ?_
  refine (congrArg (fun x => Forest.pantsHead D.mul (Forest.slots D.obj q) ◁
    (tailBehind D []).hom ≫ (α_ _ _ _).inv ≫ x ▷ tail D [] ≫ (α_ _ _ _).hom ≫
      Forest.capHead D.counit (Forest.slots D.obj (q + 1)) ◁ (tailBehind D []).inv ≫
        (tailBehind D (q := q + 1) []).inv)
    (Forest.joinSplit_eq hu (counitAdjunction D hB) q)).trans ?_
  exact mate_inv_eq _ (tailBehind D (q := q) []) (tailBehind D (q := q + 1) [])

variable
  (hP : ∀ q, Forest.HeadPentagon D.assoc (Forest.slots D.obj q))
  (hT : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
  (hn : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsNatural D.assoc D.leftUnit)
  (hx : ∀ q, BicatSquare.IsCompatible
    (BicatSquare.paste
      (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj))
        (Forest.pantsAssoc D.assoc (Forest.slots D.obj q)))
      (Forest.passSelf D.mul D.assoc D.braid (q + 1) 0))
    (BicatSquare.paste (Forest.Carries.shift (Forest.passSelf D.mul D.assoc D.braid (q + 1) 0))
      (Forest.pantsAssoc D.assoc (Forest.slots D.obj q)))
    (Forest.pantsCarries D.mul (Forest.act D.mul (q + 1) 0))
    (Forest.passSelf D.mul D.assoc D.braid (q + 1) 0))

set_option maxHeartbeats 1000000 in
/-- The square of the associativity behind a colour, from the side of the inner join. -/
def assocSquare (q : ℕ) :
    MoveSquare (TailMove.join D q []).behind (TailMove.join D (q + 1) [])
      (TailMove.join D q []) (TailMove.join D q []) where
  source := rfl
  right := rfl
  down := rfl
  target := rfl
  iso := Forest.pantsAssoc D.assoc (Forest.slots D.obj q)
  colours c := by
    cases c using Fin.cases with
    | zero => rfl
    | succ c =>
      cases c using Fin.cases with
      | zero => rfl
      | succ c => cases c using Fin.cases <;> rfl
  respects c := by
    induction c using Fin.cases with
    | zero => exact Forest.respects_of_isCompatible (hP q)
    | succ c =>
      induction c using Fin.cases with
      | zero =>
        exact Forest.respects_of_isCompatible
          (Forest.isCompatible_passSelf D.braid D.assoc (q := q + 2) (q' := q + 1) (c := 0)
            (c' := 0) (Forest.pantsAssoc D.assoc (Forest.slots D.obj q)) (hP q))
      | succ c =>
        induction c using Fin.cases with
        | zero => exact Forest.respects_of_isCompatible (hx q)
        | succ c =>
          have h := (hn q).pass c.succ.succ 0 (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
          simp only [Forest.passDistinct, Fin.succ_pos, ↓reduceDIte] at h
          exact Forest.respects_of_isCompatible h
  cups := assoc_cups_eq (Forest.pantsAssoc_leftUnit (hP q) (hT q) (hT (q + 1)))

/-- The square of the associativity, from the side of the outer join. -/
def assocSquareSymm (q : ℕ) :
    MoveSquare (TailMove.join D (q + 1) []) (TailMove.join D q []).behind
      (TailMove.join D q []) (TailMove.join D q []) where
  source := rfl
  right := rfl
  down := rfl
  target := rfl
  iso := (Forest.pantsAssoc D.assoc (Forest.slots D.obj q)).symm
  colours c := ((assocSquare D hP hT hn hx q).colours c).symm
  respects c := by
    have h := Forest.Respects.symm ((assocSquare D hP hT hn hx q).respects c)
    induction c using Fin.cases with
    | zero => exact h
    | succ c =>
      induction c using Fin.cases with
      | zero => exact h
      | succ c =>
        induction c using Fin.cases with
        | zero => exact h
        | succ c => exact h
  cups := by
    exact whiskered_cancel (Forest.pantsAssoc D.assoc (Forest.slots D.obj q))
      (assocSquare D hP hT hn hx q).cups

include hP hT hn hx

/-- **Joins associate.** -/
theorem hasAssocSquares : HasAssocSquares D := by
  intro q
  have eB := fun (q : ℕ) => (TailMove.join_hom_mate D hB hu (q := q))
  have eI := fun (q : ℕ) => (TailMove.join_inv_mate D hB hu (q := q))
  have hV : (TailMove.join D q []).homAt rfl rfl = _ :=
    (TailMove.homAt_rfl _).trans (eB q)
  have hV' : (TailMove.join D q []).invAt rfl rfl = _ :=
    (TailMove.invAt_rfl _).trans (eI q)
  have hK := Forest.pantsAssoc_leftUnit (hP q) (hT q) (hT (q + 1))
  refine ⟨⟨assocSquareSymm D hP hT hn hx q, ?_⟩, ⟨assocSquare D hP hT hn hx q, ?_⟩⟩
  · have hb := (TailMove.homAt_behind (TailMove.join D q []) rfl rfl).trans
      (congrArg (fun x => (tailBehind D (q := q + 2) []).hom ≫
        passForward (Forest.capHeadNat D.counit (TailMove.join D q []).map.hom) x ≫
          tensorHom (𝟙 D.obj) (TailMove.join D q []).map.hom ◁
            (tailBehind D (q := q + 1) []).inv) hV)
    simp only [MoveSquare.IsMate]
    refine (congrArg₂ (· ≫ ·) (eI (q + 1)) hb).trans ?_
    refine (assoc_mate_symm_eq hK (tailBehind D (q := q + 1) []) (tailBehind D (q := q + 2) [])
      (Forest.capSplit_natural D.muDagger (Forest.pantsHead D.mul (Forest.slots D.obj q)))
      (Forest.mergeHead D.leftUnit D.mu (Forest.slots D.obj q))).trans ?_
    exact (congrArg₂ (fun x y => Forest.pantsHead D.mul (Forest.slots D.obj (q + 1)) ◁ x ≫
      (α_ _ _ _).inv ≫ (Forest.pantsAssoc D.assoc (Forest.slots D.obj q)).inv ▷ _ ≫
        (α_ _ _ _).hom ≫
          tensorHom (𝟙 D.obj) (Forest.pantsHead D.mul (Forest.slots D.obj q)) ◁ y) hV hV').symm
  · have hb := ((TailMove.invAt_rfl _).symm.trans
      (TailMove.invAt_behind (TailMove.join D q []) rfl rfl)).trans
      (congrArg (fun x => tensorHom (𝟙 D.obj) (TailMove.join D q []).map.hom ◁
        (tailBehind D (q := q + 1) []).hom ≫
          passBackward (Forest.capHeadNat D.counit (TailMove.join D q []).map.hom) x ≫
            (tailBehind D (q := q + 2) []).inv) hV')
    simp only [MoveSquare.IsMate]
    refine (congrArg₂ (· ≫ ·) hb
      ((TailMove.homAt_rfl (TailMove.join D (q + 1) [])).trans (eB (q + 1)))).trans ?_
    refine (assoc_mate_eq hK (tailBehind D (q := q + 1) []) (tailBehind D (q := q + 2) [])
      (Forest.capMu_natural D.mu (Forest.pantsHead D.mul (Forest.slots D.obj q)))
      (Forest.splitHead D.leftUnit D.muDagger (Forest.slots D.obj q))).trans ?_
    exact (congrArg₂ (fun x y => tensorHom (𝟙 D.obj)
      (Forest.pantsHead D.mul (Forest.slots D.obj q)) ◁ x ≫
      (α_ _ _ _).inv ≫ (Forest.pantsAssoc D.assoc (Forest.slots D.obj q)).hom ▷ _ ≫
        (α_ _ _ _).hom ≫ Forest.pantsHead D.mul (Forest.slots D.obj (q + 1)) ◁ y) hV hV').symm

end BordismPresentation.Push
