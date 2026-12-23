/-
The pairing of a module trace is perfect.
-/
import Canon.TensorCat.ModuleTrace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The pairing of a module trace

A module trace pairs the morphisms `m ⟶ n` with the morphisms `n ⟶ m`. The definition asks that a
morphism `m ⟶ n` which pairs to zero with everything is zero; as the trace is cyclic, the same holds
for the morphisms `n ⟶ m`, and over a field the two spaces are dual to each other when they are
finite-dimensional.

## Main statements

* `Checks.ModuleTracePairing.eq_zero_of_tr_comp`: non-degeneracy in the second argument.
* `Checks.ModuleTracePairing.bijective_pairing`: the pairing is perfect.
-/

open CategoryTheory TensorCat

universe w v₁ u₁ v₂ u₂

namespace Checks.ModuleTracePairing

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [MonoidalCategory.MonoidalLeftAction C M]

/-- The pairing is non-degenerate in its second argument. -/
theorem eq_zero_of_tr_comp {k : Type w} [Semiring k] [Linear k M] (Θ : ModuleTrace k C M) {m n : M}
    (g : n ⟶ m) (h : ∀ f : m ⟶ n, Θ.tr m (f ≫ g) = 0) : g = 0 :=
  Θ.nondegenerate g fun f => (Θ.tr_comm g f).trans (h f)

/-- Over a field every linear form on a finite-dimensional space of morphisms `n ⟶ m` is the pairing
with exactly one morphism `m ⟶ n`. -/
theorem bijective_pairing {k : Type w} [Field k] [Linear k M] (Θ : ModuleTrace k C M) (m n : M)
    [FiniteDimensional k (m ⟶ n)] [FiniteDimensional k (n ⟶ m)] :
    Function.Bijective fun f : m ⟶ n => Θ.tr m ∘ₗ Linear.leftComp k m f := by
  let B : (m ⟶ n) →ₗ[k] (n ⟶ m) →ₗ[k] k := (Linear.comp m n m).compr₂ (Θ.tr m)
  have hB : Function.Injective B := (injective_iff_map_eq_zero _).2 fun f hf =>
    Θ.nondegenerate f fun g => LinearMap.congr_fun hf g
  have hB' : Function.Injective B.flip := (injective_iff_map_eq_zero _).2 fun g hg =>
    eq_zero_of_tr_comp Θ g fun f => LinearMap.congr_fun hg f
  have h : Module.finrank k (m ⟶ n) = Module.finrank k ((n ⟶ m) →ₗ[k] k) := le_antisymm
    (LinearMap.finrank_le_finrank_of_injective hB) <| Subspace.dual_finrank_eq.trans_le <|
      (LinearMap.finrank_le_finrank_of_injective hB').trans Subspace.dual_finrank_eq.le
  exact ⟨hB, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hB⟩

end Checks.ModuleTracePairing
