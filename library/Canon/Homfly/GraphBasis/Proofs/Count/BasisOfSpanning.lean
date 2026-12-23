/-
A basis from families of multilinear maps whose values span.
-/
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Prod
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# A basis from spanning and a count

Multilinear maps on finitely many families of finite-dimensional spaces, one for every colouring,
whose values span a space of at least the total dimension send any bases of the spaces to a basis,
and that space is the direct sum over the colourings of the tensor products of the spaces.

## Main results

* `SkeinStructure.GraphBasis.exists_basis_of_multilinear_span`: the basis.
* `SkeinStructure.GraphBasis.nonempty_equiv_of_finrank_eq`: the direct sum of tensor products.
-/

open Module
open scoped DirectSum TensorProduct

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {W : Type w} [AddCommGroup W] [Module k W]
  {Col : Type u} [Finite Col] {κ : Type*} [Finite κ] {P : Col → κ → Type v}
  [∀ c i, AddCommGroup (P c i)] [∀ c i, Module k (P c i)] [∀ c i, FiniteDimensional k (P c i)]

omit [∀ c i, FiniteDimensional k (P c i)] in
/-- A spanning family of multilinear maps into a space of at least the total dimension gives
bases from bases. -/
theorem exists_basis_of_multilinear_span (Φ : ∀ c, MultilinearMap k (P c) W)
    (hspan : Submodule.span k (⋃ c, Set.range (Φ c)) = ⊤)
    (hcount : Nat.card (Σ c, ∀ i, Fin (finrank k (P c i))) ≤ finrank k W)
    (B : ∀ c i, Basis (Fin (finrank k (P c i))) k (P c i)) :
    ∃ b : Basis (Σ c, ∀ i, Fin (finrank k (P c i))) k W,
      ∀ j, b j = Φ j.1 fun i => B j.1 i (j.2 i) := by
  have := Fintype.ofFinite κ
  let e : (Σ c, ∀ i, Fin (finrank k (P c i))) → W := fun j => Φ j.1 fun i => B j.1 i (j.2 i)
  have := Fintype.ofFinite (Σ c, ∀ i, Fin (finrank k (P c i)))
  have htop : ⊤ ≤ Submodule.span k (Set.range e) := by
    rw [← hspan, Submodule.span_le]
    refine Set.iUnion_subset fun c => ?_
    rintro _ ⟨x, rfl⟩
    classical
    rw [show x = fun i => ∑ j, (B c i).repr (x i) j • B c i j from
      funext fun i => ((B c i).sum_repr (x i)).symm, MultilinearMap.map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [MultilinearMap.map_smul_univ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨c, j⟩, rfl⟩)
  rw [Nat.card_eq_fintype_card] at hcount
  exact ⟨Basis.mk (linearIndependent_of_top_le_span_of_card_le_finrank htop hcount) htop,
    fun j => Basis.mk_apply _ _ j⟩

omit [Finite Col] in
/-- A space of the total dimension is the direct sum of the tensor products. -/
theorem nonempty_equiv_of_finrank_eq
    (b : Basis (Σ c, ∀ i, Fin (finrank k (P c i))) k W) :
    Nonempty (W ≃ₗ[k] ⨁ c, ⨂[k] i, P c i) := by
  classical
  exact ⟨b.equiv (DFinsupp.basis fun c =>
    Basis.piTensorProduct fun i => Module.finBasis k (P c i)) (Equiv.refl _)⟩

end SkeinStructure.GraphBasis

end
