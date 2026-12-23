/-
Retracts of finite direct sums of the members of a family of objects.
-/
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma

/-!
# Retracts of finite direct sums of the members of a family

In a preadditive category an object `P` is a retract of a finite direct sum of members of a
family `X` exactly when the identity of `P` is a finite sum of composites
`P ⟶ X i ⟶ P`.  This form needs neither biproducts nor the splitting of idempotents, and it is
the form in which a decomposition of the identity of a 1-morphism of a 2-category into
composites through other 1-morphisms is used.

* `CategoryTheory.IsSumRetract X P`: the identity of `P` is a finite sum of composites through
  members of the family `X`.
* `CategoryTheory.IsSumRetract.of_sum`: transitivity, for a finite family of intermediate
  objects; with it the property passes from one family to another
  (`CategoryTheory.IsSumRetract.mono`).
-/

namespace CategoryTheory

variable {D : Type*} [Category D] [Preadditive D] {ι : Type*}

/-- `IsSumRetract X P`: the object `P` is a retract of a finite direct sum of members of the
family `X`, in the form that the identity of `P` is the sum, over a finite type `τ`, of
composites `P ⟶ X (σ t) ⟶ P`. -/
def IsSumRetract (X : ι → D) (P : D) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (σ : τ → ι) (u : ∀ t, P ⟶ X (σ t)) (v : ∀ t, X (σ t) ⟶ P),
    ∑ t, u t ≫ v t = 𝟙 P

namespace IsSumRetract

variable {X : ι → D} {P : D}

/-- Every member of the family is a retract of a sum of members. -/
theorem of_mem (X : ι → D) (i : ι) : IsSumRetract X (X i) :=
  ⟨PUnit, inferInstance, fun _ => i, fun _ => 𝟙 _, fun _ => 𝟙 _, by simp⟩

/-- Transitivity: if the identity of `P` is a finite sum of composites through objects `Q j`,
each of which is a retract of a finite sum of members of the family, then so is `P`. -/
theorem of_sum {κ : Type} [Fintype κ] (Q : κ → D) (a : ∀ j, P ⟶ Q j) (b : ∀ j, Q j ⟶ P)
    (hab : ∑ j, a j ≫ b j = 𝟙 P) (hQ : ∀ j, IsSumRetract X (Q j)) : IsSumRetract X P := by
  choose τ hτ σ u v huv using hQ
  refine ⟨Σ j, τ j, inferInstance, fun p => σ p.1 p.2, fun p => a p.1 ≫ u p.1 p.2,
    fun p => v p.1 p.2 ≫ b p.1, ?_⟩
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, ← hab]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ∑ t, (a j ≫ u j t) ≫ v j t ≫ b j = a j ≫ (∑ t, u j t ≫ v j t) ≫ b j := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = a j ≫ b j := by rw [huv j, Category.id_comp]

/-- If every member of the family `X` is a retract of a finite sum of members of the family
`Y`, then so is every retract of a finite sum of members of `X`. -/
theorem mono {ι' : Type*} {Y : ι' → D} (h : ∀ i, IsSumRetract Y (X i))
    (hP : IsSumRetract X P) : IsSumRetract Y P := by
  obtain ⟨τ, _, σ, u, v, huv⟩ := hP
  exact of_sum (fun t => X (σ t)) u v huv fun t => h (σ t)

end IsSumRetract

end CategoryTheory
