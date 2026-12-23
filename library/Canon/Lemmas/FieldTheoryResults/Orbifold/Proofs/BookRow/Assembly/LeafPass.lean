/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.RegionsClose

/-!
# A leaf of a book through the closed gaps

The value of a leaf depends on the colours of the slots of its region alone.  When the turned
flips carry it to an operator of the region and the segments carry that to a morphism on the pipes
of the window, then in every row that morphism is the operator of the leaf behind the closed gaps,
whatever the place of the region and the colours of the other slots are.

## Main results

* `FieldTheoryResults.Orbifold.leafPass`: the leaf through the closed gaps.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum

universe w v u u'

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  [IsIdempotentComplete C]

/-- **A leaf passes the closed gaps** to a morphism that depends on the colours of its window
alone. -/
theorem leafPass {Col : Type u'} (obj : Col → C) {g : ℕ}
    (v : ∀ c : Fin g → Col, listObj sweepObj (regionWord D.T fun k => obj (c k)) ⟶
      listObj sweepObj (regionWord D.T fun k => obj (c k)))
    (Y : ∀ c : Fin g → Col, regionStrands D (slotsObj fun k => pipeStrands D ((obj (c k))ᘁ : C)) ⟶
      regionStrands D (slotsObj fun k => pipeStrands D ((obj (c k))ᘁ : C)))
    (hY : ∀ c : Fin g → Col,
      ((restWord D fun k => obj (c k)).inv ≫ v c ≫ (restWord D fun k => obj (c k)).hom) ≫
          turnedFlip D _ = turnedFlip D _ ≫ Y c)
    (f : ∀ c : Fin (g + 2) → Col, slotsObj (fun j => pipeObject D ((obj (c j))ᘁ : C)) ⟶
      slotsObj fun j => pipeObject D ((obj (c j))ᘁ : C))
    (hf : ∀ c : Fin (g + 2) → Col,
      regionSegmentsOp D (fun j => ((obj (c j))ᘁ : C)) (Y fun k => c ⟨k + 1, by omega⟩) ≫
          segmentsMap D (fun j => ((obj (c j))ᘁ : C)) =
        segmentsMap D (fun j => ((obj (c j))ᘁ : C)) ≫ (f c).1)
    {n b m : ℕ} (h : m + (g + 2) + b = n) (col : Fin n → Col)
    {pre post : List (SweepLetter C)}
    (hW : sweepWord D.T (fun s => obj (col s)) = pre ++ (regionWord D.T
      (fun k : Fin g => obj (col ⟨b + 1 + k, by omega⟩)) ++ post))
    (hp : pre.length = 5 * (b + 1) + 1) :
    ((castIso sweepObj hW).hom ≫ blockOp sweepObj pre
          (v fun k : Fin g => col ⟨b + 1 + k, by omega⟩) post ≫
        (castIso sweepObj hW.symm).hom) ≫ (D.Tᘁ : C) ◁ gapsClose D (fun s => obj (col s)) =
      (D.Tᘁ : C) ◁ gapsClose D (fun s => obj (col s)) ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
        (windowOp b (g + 2) m h (fun s => pipeObject D ((obj (col s))ᘁ : C))
          (f fun j : Fin (g + 2) => col ⟨j + b, by omega⟩)).1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)) := by
  let c : Fin g → Col := fun k => col ⟨(k + 1) + b, by omega⟩
  have ec : (fun k : Fin g => col ⟨b + 1 + k, by omega⟩) = c :=
    funext fun k => congrArg col (Fin.ext (show _ = _ by simp; omega))
  have move : ∀ {c₀ : Fin g → Col} (_ : c₀ = c)
      (h₀ : sweepWord D.T (fun s => obj (col s)) =
        pre ++ (regionWord D.T (fun k => obj (c₀ k)) ++ post))
      (h₁ : sweepWord D.T (fun s => obj (col s)) =
        pre ++ (regionWord D.T (fun k => obj (c k)) ++ post)),
      (castIso sweepObj h₀).hom ≫ blockOp sweepObj pre (v c₀) post ≫
          (castIso sweepObj h₀.symm).hom =
        (castIso sweepObj h₁).hom ≫ blockOp sweepObj pre (regionOp D _
            ((restWord D fun k => obj (c k)).inv ≫ v c ≫ (restWord D fun k => obj (c k)).hom))
            post ≫ (castIso sweepObj h₁.symm).hom := by
    rintro c₀ rfl h₀ h₁
    simp [regionOp]
  rw [move ec hW (hW.trans (congrArg
    (fun d : Fin g → Col => pre ++ (regionWord D.T (fun k => obj (d k)) ++ post)) ec))]
  exact blockOp_gapsClose (fun s => obj (col s)) h _ (by omega) (hY c)
    (hf fun j : Fin (g + 2) => col ⟨j + b, by omega⟩)

end FieldTheoryResults.Orbifold

end
