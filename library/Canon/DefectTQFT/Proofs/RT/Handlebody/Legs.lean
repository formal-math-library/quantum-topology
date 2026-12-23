/-
The legs of the coend on the feet of the loops of the standard filling.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Canon.DefectTQFT.Proofs.RT.Handlebody.Model
import Canon.Lemmas.RibbonGraph.Eval.TensorList

/-!
# The legs of the coend on the feet of the loops

The feet of the loops of colours `X 0, …, X (n - 1)` on the coupon are the pairs `X j* ⊗ X j`, so
the legs of the coend carry their object to the power `F ^ n`.

## Main definitions

* `DefectTQFT.HandlebodyModel.pairRow`: the row of the pairs of feet.
* `DefectTQFT.HandlebodyModel.pairLegs`: the legs.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The feet of loops of the colours `X`, left foot first and directed downwards. -/
def pairRow {n : ℕ} (X : Fin n → C) : List (C × Bool) :=
  (List.ofFn fun j => [(X j, false), (X j, true)]).flatten

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
theorem pairRow_succ {n : ℕ} (X : Fin (n + 1) → C) :
    pairRow X = pairRow (fun j : Fin n => X j.castSucc) ++
      [(X (Fin.last n), false), (X (Fin.last n), true)] := by
  rw [pairRow, List.ofFn_succ_last, List.flatten_append]
  simp [pairRow]

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- The feet of the standard filling are the pairs of feet. -/
theorem footRow_eq_pairRow (g : ℕ) (X : Fin (g + 1) → C) : footRow g X = pairRow X :=
  rfl

/-- The legs of the coend on the pairs of feet. -/
def pairLegs (F : BraidedCategory.CoendAlgebra C) :
    (n : ℕ) → (X : Fin n → C) →
      (rowObj (pairRow X) ⟶ Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) n)
  | 0, _ => 𝟙 (𝟙_ C)
  | n + 1, X =>
    eqToHom (congrArg rowObj (pairRow_succ X)) ≫
      eqToHom (congrArg RibbonGraphB.tensorList List.map_append) ≫
        (tensorListAppend _
            ([(X (Fin.last n), false), (X (Fin.last n), true)].map endColour)).inv ≫
          (pairLegs F n (fun j => X j.castSucc) ⊗ₘ F.ι (X (Fin.last n)))

end DefectTQFT.HandlebodyModel

end
