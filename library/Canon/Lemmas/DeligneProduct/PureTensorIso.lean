/-
Isomorphisms between pure tensors of a Deligne product.
-/
import Canon.TensorCat.Deligne
import Canon.Lemmas.TensorCat.HomTensor

/-!
# Isomorphic pure tensors in a Deligne product

Let `T : C × D ⥤ E` exhibit `E` as the Deligne product of two linear categories over a field.
The morphisms from `T (X, Y)` to `T (X', Y')` are the tensor product of the morphisms from `X`
to `X'` and from `Y` to `Y'`.  So if there are no non-zero morphisms from `X` to `X'`, or none
from `Y` to `Y'`, the objects `T (X, Y)` and `T (X', Y')` can be isomorphic only if they are
zero, and then `X` or `Y` has a zero identity
(`TensorCat.IsDeligneProduct.id_eq_zero_of_iso`).
-/

universe w v u₁ u₂ u₃

namespace TensorCat

open CategoryTheory TensorProduct

variable {k : Type w} [Field k]

/-- A tensor product with a factor that has only one element has only one element. -/
theorem subsingleton_tensorProduct_of_subsingleton {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (h : Subsingleton V ∨ Subsingleton W) :
    Subsingleton (V ⊗[k] W) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul x y =>
    rcases h with h | h
    · rw [Subsingleton.elim x 0, zero_tmul]
    · rw [Subsingleton.elim y 0, tmul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]

/-- In a Deligne product, if there are no non-zero morphisms from `X` to `X'`, or none from `Y`
to `Y'`, then an isomorphism from `X ⊠ Y` to `X' ⊠ Y'` forces the identity of `X` or that of
`Y` to be zero: the isomorphism is zero, so `X ⊠ Y` is a zero object, and its endomorphisms are
the tensor product of those of `X` and of `Y`. -/
theorem IsDeligneProduct.id_eq_zero_of_iso {T : C × D ⥤ E} (hT : IsDeligneProduct k T)
    {X X' : C} {Y Y' : D} (h : Subsingleton (X ⟶ X') ∨ Subsingleton (Y ⟶ Y'))
    (ψ : T.obj (X, Y) ≅ T.obj (X', Y')) : 𝟙 X = 0 ∨ 𝟙 Y = 0 := by
  obtain ⟨e₁, -⟩ := hT.exists_homEquiv X X' Y Y'
  obtain ⟨e₂, he₂⟩ := hT.exists_homEquiv X X Y Y
  have hsub : Subsingleton ((X ⟶ X') ⊗[k] (Y ⟶ Y')) :=
    subsingleton_tensorProduct_of_subsingleton h
  have hψ : ψ.hom = 0 := by
    rw [← e₁.apply_symm_apply ψ.hom, Subsingleton.elim (e₁.symm ψ.hom) 0, map_zero]
  have hid : 𝟙 (T.obj (X, Y)) = 0 := by
    rw [← ψ.hom_inv_id, hψ, Limits.zero_comp]
  have hmap : e₂ (𝟙 X ⊗ₜ[k] 𝟙 Y) = 0 := by
    rw [he₂, ← hid]
    exact T.map_id (X, Y)
  have hz : 𝟙 X ⊗ₜ[k] 𝟙 Y = 0 := by
    rw [← e₂.symm_apply_apply (𝟙 X ⊗ₜ[k] 𝟙 Y), hmap, map_zero]
  by_contra hcon
  rw [not_or] at hcon
  exact tmul_ne_zero_of_ne_zero hcon.1 hcon.2 hz

end TensorCat
