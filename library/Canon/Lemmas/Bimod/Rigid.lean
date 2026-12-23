/-
Bimodules over a special Frobenius algebra of a fusion category have duals.
-/
import Canon.Lemmas.Bimod.FreeDual
import Canon.Lemmas.Bimod.FreeRetract
import Canon.Lemmas.Bimod.Frobenius
import Canon.Lemmas.Bimod.Idempotents
import Canon.Lemmas.PrTensor.GeneratorDuals
import Canon.Lemmas.TensorCat.ExactPairingRetract

/-!
# Rigidity of the category of bimodules

Let `A` be a special Frobenius algebra of a fusion category `C`: an algebra with a form
`ε : A ⟶ 𝟙` and a central copairing `b : 𝟙 ⟶ A ⊗ A`, inverse to each other on both sides,
such that the product of the two factors of `b` is the unit (`TensorCat.IsSpecialFrobenius`).
The monoidal category `BimodCatB A` of `A`-`A`-bimodules, with the tensor product over `A`, is
rigid.

With the form and the copairing, the free bimodule `A ⊗ (X ⊗ A)` on an object `X` has the right
dual `A ⊗ (Xᘁ ⊗ A)` and the left dual `A ⊗ (ᘁX ⊗ A)`
(`TensorCat.BimodCatB.nonempty_exactPairing_free`).  The algebra `A` is separable
(`TensorCat.IsSpecialFrobenius.isSeparableAlgebra`), so a bimodule `M` is a retract of the free
bimodule on its underlying object (`TensorCat.Bimod.exists_retract_free`), and idempotents of
bimodules split, so `M` has both duals (`CategoryTheory.HasRightDual.nonempty_of_retract`).

* `TensorCat.BimodCatB.nonempty_rigidCategory`: the bimodules over a special Frobenius algebra
  of a fusion category have left and right duals.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

include k in
/-- The bimodules over a special Frobenius algebra of a fusion category have left and right
duals: a bimodule is a retract of the free bimodule on its underlying object, and the free
bimodule on `X` is dual to the free bimodules on the duals of `X`. -/
theorem BimodCatB.nonempty_rigidCategory (A : Mon C) (hfrob : IsSpecialFrobenius A.X) :
    Nonempty (RigidCategory (BimodCatB A)) := by
  have hsep : IsSeparableAlgebra A.X := hfrob.isSeparableAlgebra
  obtain ⟨ε, b, h1, h2, h3, -⟩ := hfrob
  let _ := IsMultitensor.rigidCategory k C
  have hic : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  have : IsIdempotentComplete (BimodCatB A) := Bimod.isIdempotentComplete (A := A) (B := A)
  have hR : ∀ M : BimodCatB A, Nonempty (HasRightDual M) := by
    intro M
    obtain ⟨i, r, hir⟩ := Bimod.exists_retract_free hsep hsep M
    obtain ⟨ex⟩ := BimodCatB.nonempty_exactPairing_free A ε b h1 h2 h3 M.X (M.X)ᘁ
    let _ : @HasRightDual (BimodCatB A) _ _ (Bimod.free A A M.X) := ⟨Bimod.free A A (M.X)ᘁ⟩
    exact HasRightDual.nonempty_of_retract (C := BimodCatB A) (Z := Bimod.free A A M.X) i r hir
  have hL : ∀ M : BimodCatB A, Nonempty (HasLeftDual M) := by
    intro M
    obtain ⟨i, r, hir⟩ := Bimod.exists_retract_free hsep hsep M
    obtain ⟨ex⟩ := BimodCatB.nonempty_exactPairing_free A ε b h1 h2 h3 (ᘁ(M.X)) M.X
    let _ : @HasLeftDual (BimodCatB A) _ _ (Bimod.free A A M.X) := ⟨Bimod.free A A (ᘁ(M.X))⟩
    exact HasLeftDual.nonempty_of_retract (C := BimodCatB A) (Z := Bimod.free A A M.X) i r hir
  exact ⟨{ rightDual := fun M => (hR M).some, leftDual := fun M => (hL M).some }⟩

end TensorCat
