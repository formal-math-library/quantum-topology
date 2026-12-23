/-
The coproducts of a knowledgeable Frobenius algebra.
-/
import Canon.Frobenius.OpenClosed.KnowledgeableAlgebra
import Canon.Lemmas.Frobenius.DualBasisCardy

/-!
# The coproducts of a knowledgeable Frobenius algebra

A knowledgeable Frobenius algebra is given by its products and forms, with the Cardy condition
written in dual bases. Here the coproducts are recovered: each of the two algebras has exactly one
coproduct with which it is a Frobenius algebra whose counit is its form, and the Cardy condition is
the equality of `ι ∘ ι*` with the composite of the coproduct, the flip and the product.

## Main statements

* `Checks.KnowledgeableCoproducts.existsUnique_coalgebra_open`,
  `Checks.KnowledgeableCoproducts.existsUnique_coalgebra_closed`: the coproducts.
* `Checks.KnowledgeableCoproducts.isSymmetric_open`: the open algebra is a symmetric Frobenius
  algebra.
* `Checks.KnowledgeableCoproducts.cardy_iff`: the sum over dual bases is the composite of the
  coproduct, the flip and the product.
* `Checks.KnowledgeableCoproducts.toOpen_toClosed`: the Cardy condition with the coproduct.
-/

open Module

universe u v

namespace Checks.KnowledgeableCoproducts

variable {k : Type u} [Field k]

section Algebra

variable {A : Type v} [Ring A] [Algebra k A] [FiniteDimensional k A] {ε : A →ₗ[k] k}

/-- A form without a left kernel is the counit of exactly one Frobenius algebra. -/
theorem existsUnique_coalgebra (hε : ∀ a : A, (∀ b : A, ε (b * a) = 0) → a = 0) :
    ∃! c : Coalgebra k A, c.counit = ε ∧ @FrobeniusAlgebra k A _ _ _ c := by
  obtain ⟨c, hc, hF⟩ := FrobeniusAlgebra.exists_coalgebra_of_form ε hε
  exact ⟨c, ⟨hc, hF⟩, fun c' h' =>
    FrobeniusAlgebra.coalgebra_eq_of_counit_eq c' c h'.2 hF (h'.1.trans hc.symm)⟩

/-- A nondegenerate form that is symmetric has a pair of dual bases. -/
theorem exists_dualBases (hε : Frobenius.IsNondegenerateTrace ε) :
    ∃ (n : ℕ) (e e' : Basis (Fin n) k A), ∀ i j, ε (e i * e' j) = if i = j then 1 else 0 := by
  choose e' he' using fun j => hε.bijective.surjective ((finBasis k A).coord j)
  have h : ∀ i j, ε (finBasis k A i * e' j) = if i = j then 1 else 0 := fun i j => by
    have h₁ := LinearMap.congr_fun (he' j) (finBasis k A i)
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply] at h₁
    rw [← h₁, ← sub_eq_zero, ← hε.map_commutator (finBasis k A i) (e' j), map_sub]
    rfl
  have hli : LinearIndependent k e' := Fintype.linearIndependent_iff.2 fun g hg i => by
    have h₁ := congrArg (fun x => ε (finBasis k A i * x)) hg
    simpa [Finset.mul_sum, h] using h₁
  exact ⟨_, finBasis k A, basisOfLinearIndependentOfCardEqFinrank' e' hli (Fintype.card_fin _),
    by simpa using h⟩

/-- For a map `z`, the sum over every pair of dual bases is the composite of the coproduct, the
flip and the product. -/
theorem cardy_iff (hε : Frobenius.IsNondegenerateTrace ε) (c : Coalgebra k A) (hc : c.counit = ε)
    (hF : @FrobeniusAlgebra k A _ _ _ c) (z : A → A) :
    (∀ (n : ℕ) (e e' : Basis (Fin n) k A), (∀ i j, ε (e i * e' j) = if i = j then 1 else 0) →
      ∀ a, z a = ∑ j, e j * a * e' j) ↔
      ∀ a, z a = LinearMap.mul' k A (TensorProduct.comm k A A (c.comul a)) := by
  have hcomm : ∀ a b : A, ε (a * b) = ε (b * a) := fun a b =>
    sub_eq_zero.1 <| (map_sub ε _ _).symm.trans (hε.map_commutator a b)
  have hsum : ∀ (n : ℕ) (e e' : Basis (Fin n) k A),
      (∀ i j, ε (e i * e' j) = if i = j then 1 else 0) → ∀ a,
        LinearMap.mul' k A (TensorProduct.comm k A A (c.comul a)) = ∑ j, e j * a * e' j := by
    subst hc
    exact fun n e e' h a => FrobeniusAlgebra.mul'_comm_comul_eq_sum hcomm e e'
      (fun i j => (hcomm _ _).trans <| (h j i).trans (by simp only [eq_comm])) a
  refine ⟨fun h a => ?_, fun h n e e' he a => (h a).trans (hsum n e e' he a)⟩
  obtain ⟨n, e, e', he⟩ := exists_dualBases hε
  exact (h n e e' he a).trans (hsum n e e' he a).symm

end Algebra

open OpenClosed

variable (K : KnowledgeableAlgebra.{u, v} k)

/-- The open algebra has exactly one coproduct with which it is a Frobenius algebra whose counit is
its form. -/
theorem existsUnique_coalgebra_open : ∃! c : Coalgebra k K.openAlgebra,
    c.counit = K.openCounit ∧ @FrobeniusAlgebra k K.openAlgebra _ _ _ c :=
  existsUnique_coalgebra fun a ha => K.isNondegenerateTrace.bijective.injective <|
    LinearMap.ext fun b => by
      have h := K.isNondegenerateTrace.map_commutator a b
      rw [map_sub, ha, sub_zero] at h
      simpa using h

/-- The closed algebra has exactly one coproduct with which it is a Frobenius algebra whose counit
is its form. -/
theorem existsUnique_coalgebra_closed : ∃! c : Coalgebra k K.closedAlgebra,
    c.counit = K.closedAlgebra.form ∧ @FrobeniusAlgebra k K.closedAlgebra _ _ _ c := by
  have := K.closedAlgebra.isFrobeniusForm.finite
  refine existsUnique_coalgebra fun a ha => ?_
  have h := K.closedAlgebra.isFrobeniusForm.eq_bot_of_le_ker (Ideal.span {a}) fun x hx => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    exact ha b
  exact Ideal.span_singleton_eq_bot.1 h

/-- With its coproduct, the open algebra is a symmetric Frobenius algebra. -/
theorem isSymmetric_open (c : Coalgebra k K.openAlgebra) (hc : c.counit = K.openCounit)
    (hF : @FrobeniusAlgebra k K.openAlgebra _ _ _ c) :
    FrobeniusAlgebra.IsSymmetric k K.openAlgebra where
  counit_mul_comm a b := by
    rw [hc, ← sub_eq_zero, ← map_sub]
    exact K.isNondegenerateTrace.map_commutator a b

/-- The Cardy condition: from the open algebra to the closed one and back is the composite of the
coproduct, the flip and the product. -/
theorem toOpen_toClosed (c : Coalgebra k K.openAlgebra) (hc : c.counit = K.openCounit)
    (hF : @FrobeniusAlgebra k K.openAlgebra _ _ _ c) (a : K.openAlgebra) :
    K.toOpen (K.toClosed a) =
      LinearMap.mul' k K.openAlgebra (TensorProduct.comm k _ _ (c.comul a)) :=
  (cardy_iff K.isNondegenerateTrace c hc hF fun a => K.toOpen (K.toClosed a)).1 K.cardy a

end Checks.KnowledgeableCoproducts
