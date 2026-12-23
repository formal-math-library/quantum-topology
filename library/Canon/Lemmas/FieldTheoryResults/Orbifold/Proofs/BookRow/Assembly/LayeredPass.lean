/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.RegionWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.LeafPass

/-!
# The operator of two layers through the closed gaps

Two loops round a coupon at rest between the weights of the layers, behind the contractions of
the gaps of a region, pass the closed gaps to the averaged operator on the pipes of the window.

## Main results

* `FieldTheoryResults.Orbifold.leafPass_layered`: the operator of two layers through the closed gaps.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum

universe w v u u'

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] linePairing
attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  [IsIdempotentComplete C] [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- **The operator of two layers passes the closed gaps** to its averaged operator on the pipes of
the window. -/
theorem leafPass_layered {Col : Type u'} (obj : Col → C) {g : ℕ}
    (E : ∀ c : Fin g → Col, restBlock D (fun k => ((obj (c k))ᘁ : C)) ⟶
      restBlock D fun k => ((obj (c k))ᘁ : C))
    {n b m : ℕ} (h : m + (g + 2) + b = n) (col : Fin n → Col)
    {pre post : List (SweepLetter C)}
    (hW : sweepWord D.T (fun s => obj (col s)) = pre ++ (regionWord D.T
      (fun k : Fin g => obj (col ⟨b + 1 + k, by omega⟩)) ++ post))
    (hp : pre.length = 5 * (b + 1) + 1) :
    ((castIso sweepObj hW).hom ≫ blockOp sweepObj pre
          ((restWord D _).hom ≫ layeredOp D _ (E fun k : Fin g => col ⟨b + 1 + k, by omega⟩) ≫
            (restWord D _).inv) post ≫
        (castIso sweepObj hW.symm).hom) ≫ (D.Tᘁ : C) ◁ gapsClose D (fun s => obj (col s)) =
      (D.Tᘁ : C) ◁ gapsClose D (fun s => obj (col s)) ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
        (windowOp b (g + 2) m h (fun s => pipeObject D ((obj (col s))ᘁ : C))
          (layeredWindowOp D (fun j : Fin (g + 2) => ((obj (col ⟨j + b, by omega⟩))ᘁ : C))
            (E fun k => col ⟨(k + 1) + b, by omega⟩))).1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)) :=
  leafPass D obj (fun c => (restWord D _).hom ≫ layeredOp D _ (E c) ≫ (restWord D _).inv)
    (fun c => layeredRegionOp D _ (E c))
    (fun c => by simp [layeredOp_turnedFlip])
    (fun c => layeredWindowOp D _ (E fun k => c ⟨k + 1, by omega⟩))
    (fun c => layeredRegionOp_segmentsMap D (fun j => ((obj (c j))ᘁ : C)) _) h col hW hp

end FieldTheoryResults.Orbifold

end
