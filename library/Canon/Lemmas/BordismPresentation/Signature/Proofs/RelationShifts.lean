/-
The relations of the anomaly-free modular presentation keep the shifts.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.AnomalyLoop
import Canon.Lemmas.BordismPresentation.Signature.Shift.Loops
import Canon.Lemmas.BordismPresentation.Signature.Shift.Relations

/-!
# The relations keep the shifts

Let `κ` be a full model of the braided presentation, compared with a model `ψ` so that the
shifts by the loops of the anomaly are exact.  Then the two sides of each relation of the
anomaly-free modular presentation have the same shifts: one side is invertible, or it is `μ†`
followed by `μ`, or its value is a shift of the identity.

* `BordismPresentation.Signature.paragraphShifts_eq_of_rel`: the result.
-/

universe w v u₁ w' v' u₁' u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

open Planar RibbonGen₁ RibbonGen₂

/-- A shift at the ends of two 1-cells passes a 2-cell from the identity into their composite. -/
theorem comp_hcomp_shift {C : Type u₁} [Bicategory.{w, v} C] {X O : C} {e : X ⟶ O} {f : O ⟶ X}
    (μ : 𝟙 X ⟶ e ≫ f) (x y : 𝟙 X ⟶ 𝟙 X) :
    μ ≫ ((inLoop x e ≫ outLoop e (𝟙 _)) ▷ f ≫ e ◁ (inLoop (𝟙 _) f ≫ outLoop f y)) =
      (inLoop x (𝟙 X) ≫ outLoop (𝟙 X) y) ≫ μ := by
  rw [outLoop_id, inLoop_id, Category.comp_id, Category.id_comp, ← inLoop_comp₁, ← outLoop_comp₂,
    ← inLoop_natural_assoc, ← outLoop_natural, Category.assoc]

/-- The generators with invertible values: those which have a formal inverse. -/
def hasFormalInverse : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b}, RibbonGen₂ f g → Bool
  | _, _, _, _, .alpha | _, _, _, _, .alphaInv | _, _, _, _, .lam | _, _, _, _, .lamInv
  | _, _, _, _, .rho | _, _, _, _, .rhoInv | _, _, _, _, .beta | _, _, _, _, .betaInv
  | _, _, _, _, .theta | _, _, _, _, .thetaInv => true
  | _, _, _, _, _ => false

/-- In every relation of the ribbon presentation one side uses generators with inverses only. -/
theorem relations_usesOnly :
    relations.{u}.all (fun x : ParallelPair.{u} =>
      usesOnly (P := braidedPresentation.{u}) (fun e => hasFormalInverse e) x.2.2.2.2.2 ||
        usesOnly (P := braidedPresentation.{u}) (fun e => hasFormalInverse e) x.2.2.2.2.1) =
      true := rfl

variable {B : SymMonBicat.{w', v', u₁'}} {E : SymMonBicat.{w, v, u₁}}
  {ψ : braidedPresentation.{u}.Model B} {κ : braidedPresentation.{u}.Model E}

/-- A paragraph of symbols and generators with inverses has an invertible value. -/
theorem isIso_paragraph_of_usesOnly {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p : Paragraph RibbonGen₂.{u} f g)
    (hp : usesOnly (P := braidedPresentation.{u}) (fun e => hasFormalInverse e) p = true) :
    IsIso (ψ.paragraph p) := by
  refine isIso_paragraph ψ (fun e he => ?_) p hp
  cases e with
  | alpha => exact inferInstanceAs (IsIso ψ.braidedData.assoc.hom)
  | alphaInv => exact inferInstanceAs (IsIso ψ.braidedData.assoc.inv)
  | lam => exact inferInstanceAs (IsIso ψ.braidedData.leftUnit.hom)
  | lamInv => exact inferInstanceAs (IsIso ψ.braidedData.leftUnit.inv)
  | rho => exact inferInstanceAs (IsIso ψ.braidedData.rightUnit.hom)
  | rhoInv => exact inferInstanceAs (IsIso ψ.braidedData.rightUnit.inv)
  | beta => exact inferInstanceAs (IsIso ψ.braidedData.braid.hom)
  | betaInv => exact inferInstanceAs (IsIso ψ.braidedData.braid.inv)
  | theta => exact inferInstanceAs (IsIso ψ.braidedData.twist.hom)
  | thetaInv => exact inferInstanceAs (IsIso ψ.braidedData.twist.inv)
  | _ => exact Bool.noConfusion he

/-- The value of the anomaly paragraph is the shift by the anomaly on the cylinder. -/
theorem paragraph_anomaly_eq :
    κ.paragraph RibbonGen₂.anomaly =
      outLoop (κ.sentence RibbonGen₁.u) (κ.paragraph anomalyCylinder) ▷
          κ.sentence RibbonGen₁.e := by
  have hv : HEq (κ.paragraph RibbonGen₂.anomaly.{u})
      (dataValue κ.braidedData RibbonGen₂.anomaly.{u}) :=
    evalParagraph_heq_dataValue κ.braidedData κ.hom κ.hom₂
      (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) _
  rw [(paragraph_anomalyCylinder κ).1, (eq_of_heq hv).trans (dataValue_anomaly _)]
  change κ.braidedData.anomaly =
    outLoop κ.braidedData.unit _ ▷ κ.braidedData.counit
  simp only [ModularObjectData.anomaly, outLoop]
  bicategory

variable {π : ModelComparison κ ψ} {Over : CellRel ψ} {Tame : CellPred ψ}
  (hX : IsShiftExact π (anomalyLoops κ) Over Tame) (hφ : IsParagraphFull κ)
  (hμ : Tame (ψ.paragraph muLoop))

include hX hφ

/-- `μ†` followed by `μ` spans its class. -/
theorem isSpanned_muLoop :
    IsShiftExact.IsSpanned π (anomalyLoops κ) Over (κ.paragraph muLoop) := by
  refine hX.isSpanned_comp (isLoopFamily_anomalyLoops κ) hφ (p := .ofGen muDagger)
    (q := .ofGen mu) (hX.isSpanned_word _) (hX.isSpanned_word _) ?_
  rintro _ ⟨_, ⟨a, rfl, y, hy, rfl⟩, _, ⟨x, hx, b, rfl, rfl⟩, rfl⟩
  exact ⟨_, ⟨x, hx, y, hy, rfl⟩, congrArg π.map (comp_hcomp_shift _ x y)⟩

include hμ

/-- The two sides of every relation have the same shifts. -/
theorem paragraphShifts_eq_of_rel {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p q : Paragraph RibbonGen₂.{u} f g)
    (h : anomalyFreeModularPresentation.{u}.rel p q) :
    paragraphShifts κ (anomalyLoops κ) p = paragraphShifts κ (anomalyLoops κ) q := by
  have hL := isLoopFamily_anomalyLoops κ
  rcases (anomalyFree_rel_iff p q).1 h with (hr | hM) | hA
  · have he := κ.rel_eq p q (Or.inl hr)
    rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 relations_usesOnly _ hr) with hu | hu
    · exact hX.paragraphShifts_eq_of_isIso hL hφ he (isIso_paragraph_of_usesOnly _ hu)
    · exact (hX.paragraphShifts_eq_of_isIso hL hφ he.symm (isIso_paragraph_of_usesOnly _ hu)).symm
  · have he := κ.rel_eq p q (Or.inr hM)
    rcases hM with hM | hM <;> cases hM <;>
      exact (hX.paragraphShifts_eq hL hφ he.symm hμ (isSpanned_muLoop hX hφ)).symm
  · cases hA
    obtain ⟨h₁, h₂⟩ := anomalyCylinder_mem κ
    obtain ⟨e, -⟩ := bubble_twistInv_comp_bubble_twist (isModular_braidedData κ)
    rw [← (paragraph_anomalyCylinder κ).1, ← (paragraph_anomalyCylinder κ).2] at e
    refine hX.paragraphShifts_eq_idCell hL hφ paragraph_anomaly_eq
      ⟨_, id_mem_sentenceShifts hL _, _, outLoop_mem hL _ _ h₁, hcomp_id_right _⟩
      ⟨_, id_mem_sentenceShifts hL _, _, outLoop_mem hL _ _ h₂, hcomp_id_right _⟩ ?_
    refine (comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ _)
      ((outLoop_comp _ _ _).symm.trans ((congrArg (outLoop _ ·) e).trans (outLoop_id _)))).trans
        (id_whiskerRight _ _))

end BordismPresentation.Signature
