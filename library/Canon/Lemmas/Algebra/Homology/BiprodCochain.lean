import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Cochains out of and into a biproduct of complexes

## Main definitions and results

* `CochainComplex.HomComplex.Cochain.biprodDesc`, `CochainComplex.HomComplex.Cochain.biprodLift`.
* `CochainComplex.HomComplex.Cochain.ext_biprod_from`,
  `CochainComplex.HomComplex.Cochain.ext_biprod_to`.
-/

universe v u

open CategoryTheory Limits

noncomputable section

namespace CochainComplex.HomComplex.Cochain

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
  {K L M : CochainComplex A ℤ} {n : ℤ}

/-- The cochain out of a biproduct with given restrictions. -/
def biprodDesc (α : Cochain K M n) (β : Cochain L M n) : Cochain (K ⊞ L) M n :=
  (Cochain.ofHom (biprod.fst : K ⊞ L ⟶ K)).comp α (zero_add n) +
    (Cochain.ofHom (biprod.snd : K ⊞ L ⟶ L)).comp β (zero_add n)

/-- The cochain into a biproduct with given components. -/
def biprodLift (α : Cochain M K n) (β : Cochain M L n) : Cochain M (K ⊞ L) n :=
  α.comp (Cochain.ofHom (biprod.inl : K ⟶ K ⊞ L)) (add_zero n) +
    β.comp (Cochain.ofHom (biprod.inr : L ⟶ K ⊞ L)) (add_zero n)

@[simp]
theorem inl_comp_biprodDesc (α : Cochain K M n) (β : Cochain L M n) :
    (Cochain.ofHom (biprod.inl : K ⟶ K ⊞ L)).comp (biprodDesc α β) (zero_add n) = α := by
  ext p q h
  simp [biprodDesc, ← HomologicalComplex.comp_f_assoc]

@[simp]
theorem inr_comp_biprodDesc (α : Cochain K M n) (β : Cochain L M n) :
    (Cochain.ofHom (biprod.inr : L ⟶ K ⊞ L)).comp (biprodDesc α β) (zero_add n) = β := by
  ext p q h
  simp [biprodDesc, ← HomologicalComplex.comp_f_assoc]

@[simp]
theorem biprodLift_comp_fst (α : Cochain M K n) (β : Cochain M L n) :
    (biprodLift α β).comp (Cochain.ofHom (biprod.fst : K ⊞ L ⟶ K)) (add_zero n) = α := by
  ext p q h
  simp [biprodLift, ← HomologicalComplex.comp_f]

@[simp]
theorem biprodLift_comp_snd (α : Cochain M K n) (β : Cochain M L n) :
    (biprodLift α β).comp (Cochain.ofHom (biprod.snd : K ⊞ L ⟶ L)) (add_zero n) = β := by
  ext p q h
  simp [biprodLift, ← HomologicalComplex.comp_f]

/-- Cochains out of a biproduct are determined by their restrictions. -/
theorem ext_biprod_from {γ γ' : Cochain (K ⊞ L) M n}
    (h₁ : (Cochain.ofHom (biprod.inl : K ⟶ K ⊞ L)).comp γ (zero_add n) =
      (Cochain.ofHom (biprod.inl : K ⟶ K ⊞ L)).comp γ' (zero_add n))
    (h₂ : (Cochain.ofHom (biprod.inr : L ⟶ K ⊞ L)).comp γ (zero_add n) =
      (Cochain.ofHom (biprod.inr : L ⟶ K ⊞ L)).comp γ' (zero_add n)) : γ = γ' := by
  have key : ∀ x : Cochain (K ⊞ L) M n, x = biprodDesc
      ((Cochain.ofHom (biprod.inl : K ⟶ K ⊞ L)).comp x (zero_add n))
      ((Cochain.ofHom (biprod.inr : L ⟶ K ⊞ L)).comp x (zero_add n)) := fun x => by
    refine Cochain.ext _ _ fun p q h => ?_
    simp only [biprodDesc, Cochain.add_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
      ← Category.assoc, ← Preadditive.add_comp]
    rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, ← HomologicalComplex.add_f_apply,
      biprod.total, HomologicalComplex.id_f, Category.id_comp]
  rw [key γ, key γ', h₁, h₂]

/-- Cochains into a biproduct are determined by their components. -/
theorem ext_biprod_to {γ γ' : Cochain M (K ⊞ L) n}
    (h₁ : γ.comp (Cochain.ofHom (biprod.fst : K ⊞ L ⟶ K)) (add_zero n) =
      γ'.comp (Cochain.ofHom (biprod.fst : K ⊞ L ⟶ K)) (add_zero n))
    (h₂ : γ.comp (Cochain.ofHom (biprod.snd : K ⊞ L ⟶ L)) (add_zero n) =
      γ'.comp (Cochain.ofHom (biprod.snd : K ⊞ L ⟶ L)) (add_zero n)) : γ = γ' := by
  have key : ∀ x : Cochain M (K ⊞ L) n, x = biprodLift
      (x.comp (Cochain.ofHom (biprod.fst : K ⊞ L ⟶ K)) (add_zero n))
      (x.comp (Cochain.ofHom (biprod.snd : K ⊞ L ⟶ L)) (add_zero n)) := fun x => by
    refine Cochain.ext _ _ fun p q h => ?_
    simp only [biprodLift, Cochain.add_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
      Category.assoc, ← Preadditive.comp_add]
    rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, ← HomologicalComplex.add_f_apply,
      biprod.total, HomologicalComplex.id_f, Category.comp_id]
  rw [key γ, key γ', h₁, h₂]

end CochainComplex.HomComplex.Cochain
