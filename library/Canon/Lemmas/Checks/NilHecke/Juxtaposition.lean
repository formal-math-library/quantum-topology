import Canon.Lemmas.NilHecke.StrandRep
import Canon.RingTheory.NilHecke.PDG.Categorification

/-!
# The juxtaposition of p-DG nilHecke algebras is an inclusion

Over a field the morphism that puts diagrams side by side is injective, and it is determined by the
three algebras: there is only one.

## Main results

* `Checks.Juxtaposition.injective`: a juxtaposition is an inclusion of algebras.
* `Checks.Juxtaposition.unique`: two juxtapositions of the same algebras agree.
-/

noncomputable section

open scoped TensorProduct
open NilHecke

namespace Checks.Juxtaposition

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {n m : ℕ}
  {A B C : PDG.Alg k p 2} {φA : StrandAlgebra k n ≃ₐ[k] A.carrier}
  {φB : StrandAlgebra k m ≃ₐ[k] B.carrier} {φC : StrandAlgebra k (n + m) ≃ₐ[k] C.carrier}

/-- Two homomorphisms from a strand algebra that agree on dots and crossings are equal. -/
theorem hom_ext {R : Type*} [Semiring R] [Algebra k R] {f g : StrandAlgebra k n →ₐ[k] R}
    (hd : ∀ i, f (dot k i) = g (dot k i)) (hc : ∀ j, f (crossing k j) = g (crossing k j)) :
    f = g := by
  refine AlgHom.ext_of_adjoin_eq_top (adjoin_range_dot_union_range_crossing k n) ?_
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  exacts [hd i, hc j]

/-- A homomorphism with the values of a juxtaposition on the generators is the juxtaposition. -/
theorem apply_map {ι : PDG.AlgHom (PDG.Alg.tensor A B) C} (h : IsJuxtaposition φA φB φC ι)
    {κ : StrandAlgebra k n ⊗[k] StrandAlgebra k m →ₐ[k] StrandAlgebra k (n + m)}
    (h₁ : ∀ i : Fin n, κ (dot k i ⊗ₜ 1) = dot k (Fin.castAdd m i))
    (h₂ : ∀ j : Fin (n - 1), κ (crossing k j ⊗ₜ 1) = crossing k ⟨j, by omega⟩)
    (h₃ : ∀ i : Fin m, κ (1 ⊗ₜ dot k i) = dot k (Fin.natAdd n i))
    (h₄ : ∀ j : Fin (m - 1), κ (1 ⊗ₜ crossing k j) = crossing k ⟨n + j, by omega⟩)
    (z : StrandAlgebra k n ⊗[k] StrandAlgebra k m) :
    ι.toNonUnitalAlgHom (Algebra.TensorProduct.congr φA φB z) = φC (κ z) := by
  have key : (ι.toUnital h.map_one).comp (Algebra.TensorProduct.congr φA φB).toAlgHom =
      φC.toAlgHom.comp κ := by
    refine Algebra.TensorProduct.ext (hom_ext (fun i => ?_) fun j => ?_)
      (hom_ext (fun i => ?_) fun j => ?_)
    · have e := h.dot_left i
      rw [← map_one φB] at e
      exact e.trans (congrArg φC (h₁ i)).symm
    · have e := h.crossing_left j ⟨j, by omega⟩ rfl
      rw [← map_one φB] at e
      exact e.trans (congrArg φC (h₂ j)).symm
    · have e := h.dot_right i
      rw [← map_one φA] at e
      exact e.trans (congrArg φC (h₃ i)).symm
    · have e := h.crossing_right j ⟨n + j, by omega⟩ rfl
      rw [← map_one φA] at e
      exact e.trans (congrArg φC (h₄ j)).symm
  exact DFunLike.congr_fun key z

/-- A juxtaposition is an inclusion. -/
theorem injective {ι : PDG.AlgHom (PDG.Alg.tensor A B) C} (h : IsJuxtaposition φA φB φC ι) :
    Function.Injective ι.toNonUnitalAlgHom := by
  obtain ⟨κ, hκ, h₁, h₂, h₃, h₄⟩ := exists_juxtaposition k n m
  have hc : Function.Injective
      (ι.toNonUnitalAlgHom ∘ Algebra.TensorProduct.congr φA φB) := by
    intro x y hxy
    exact hκ (φC.injective ((apply_map h h₁ h₂ h₃ h₄ x).symm.trans
      (hxy.trans (apply_map h h₁ h₂ h₃ h₄ y))))
  exact (Function.Injective.of_comp_iff' _ (Algebra.TensorProduct.congr φA φB).bijective).1 hc

/-- There is only one juxtaposition of given algebras. -/
theorem unique {ι ι' : PDG.AlgHom (PDG.Alg.tensor A B) C} (h : IsJuxtaposition φA φB φC ι)
    (h' : IsJuxtaposition φA φB φC ι') : ι.toNonUnitalAlgHom = ι'.toNonUnitalAlgHom := by
  obtain ⟨κ, -, h₁, h₂, h₃, h₄⟩ := exists_juxtaposition k n m
  refine DFunLike.ext _ _ fun z => ?_
  obtain ⟨z, rfl⟩ := (Algebra.TensorProduct.congr φA φB).surjective z
  exact (apply_map h h₁ h₂ h₃ h₄ z).trans (apply_map h' h₁ h₂ h₃ h₄ z).symm

end Checks.Juxtaposition
