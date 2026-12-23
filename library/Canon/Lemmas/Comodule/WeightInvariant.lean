import Canon.ClassicalLanglands.Representation.Character
import Canon.Lemmas.Comodule.TrivialInvariant
import Canon.Lemmas.Comodule.WeightBasis

/-!
# Multiplicative invariants of representations with a basis of weight vectors

An invariant of representations of `Spec k[X]` with values in a commutative group that is
multiplicative in short exact sequences takes on a representation with a basis of weight vectors the
product of its values at the characters.

## Main results

* `FDComod.eq_prod_of_weightBasis`.
-/

noncomputable section

open CategoryTheory TensorProduct

universe u v

namespace FDComod

variable {k : Type u} [Field k] {X : Type v} [AddCommGroup X] {G : Type*} [CommGroup G]
  (D : FDComod k (AddMonoidAlgebra k X) → G)
  (hD : ∀ S : ShortComplex (FDComod k (AddMonoidAlgebra k X)), S.ShortExact →
    D S.X₂ = D S.X₁ * D S.X₃)

include hD

/-- Multiplicative invariants of isomorphic representations agree. -/
theorem eq_of_iso {M N : FDComod k (AddMonoidAlgebra k X)} (e : M ≅ N) : D M = D N := by
  have he := (isIso_iff_bijective_toLinearMap e.hom).1 inferInstance
  have : Subsingleton (cokernel e.hom) := subsingleton_of_forall_eq 0 fun x ↦ by
    obtain ⟨y, rfl⟩ := cokernelπ_surjective e.hom x
    obtain ⟨z, rfl⟩ := he.2 y
    exact LinearMap.congr_fun (congrArg Hom.toLinearMap (comp_cokernelπ e.hom)) z
  have h := hD _ (shortExact_cokernelπ e.hom he.1)
  rw [eq_one_of_subsingleton D hD (cokernel e.hom), mul_one] at h
  exact h.symm

/-- There is a representation with given weights, and its invariant is a product. -/
theorem exists_weightBasis_eq_prod {κ : Type*} [Fintype κ] (w : κ → X) :
    ∃ (N : FDComod k (AddMonoidAlgebra k X)) (b : Module.Basis κ k N),
      (∀ i, N.coact (b i) = b i ⊗ₜ[k] AddMonoidAlgebra.single (w i) 1) ∧
        D N = ∏ i, D (character k (w i)) := by
  refine Fintype.induction_empty_option (P := fun κ _ ↦ ∀ w : κ → X,
    ∃ (N : FDComod k (AddMonoidAlgebra k X)) (b : Module.Basis κ k N),
      (∀ i, N.coact (b i) = b i ⊗ₜ[k] AddMonoidAlgebra.single (w i) 1) ∧
        D N = ∏ i, D (character k (w i))) (fun α β _ e ih w ↦ ?_) (fun w ↦ ?_)
    (fun α _ ih w ↦ ?_) κ w
  · obtain ⟨N, b, hb, h⟩ := ih (w ∘ e)
    let _ := Fintype.ofEquiv β e.symm
    refine ⟨N, b.reindex e, fun i ↦ ?_, h.trans ?_⟩
    · rw [b.reindex_apply, hb, Function.comp_apply, e.apply_symm_apply]
    · exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
  · have : Subsingleton (zero k (AddMonoidAlgebra k X)) := inferInstanceAs (Subsingleton PUnit)
    exact ⟨zero k _, .empty _, PEmpty.rec, eq_one_of_subsingleton D hD _⟩
  · obtain ⟨N, b, hb, h⟩ := ih (w ∘ some)
    let M := character k (w none)
    let c : Module.Basis Unit k M := .singleton Unit k
    have hc (i : Unit) : M.coact (c i) = c i ⊗ₜ[k] AddMonoidAlgebra.single (w none) 1 := rfl
    let B : Module.Basis (α ⊕ Unit) k (prod N M) := b.prod c
    have hB : ∀ i, (prod N M).coact (B i) =
        B i ⊗ₜ[k] AddMonoidAlgebra.single (w ((Equiv.optionEquivSumPUnit α).symm i)) 1 := fun i ↦ by
      refine (coact_prod_of_weightBasis hb c hc i).trans ?_
      cases i <;> rfl
    refine ⟨prod N M, B.reindex (Equiv.optionEquivSumPUnit α).symm, fun i ↦ ?_, ?_⟩
    · rw [B.reindex_apply, hB, Equiv.apply_symm_apply]
    · rw [Fintype.prod_option, mul_comm]
      exact (hD _ (shortExact_prod N _)).trans (congrArg (· * _) h)

/-- **Invariants of representations with a basis of weight vectors.** -/
theorem eq_prod_of_weightBasis {κ : Type*} [Fintype κ] {M : FDComod k (AddMonoidAlgebra k X)}
    (b : Module.Basis κ k M) {w : κ → X}
    (hb : ∀ i, M.coact (b i) = b i ⊗ₜ[k] AddMonoidAlgebra.single (w i) 1) :
    D M = ∏ i, D (character k (w i)) := by
  obtain ⟨N, b', hb', h⟩ := exists_weightBasis_eq_prod D hD w
  obtain ⟨e⟩ := nonempty_iso_of_weightBasis hb b' hb' (Equiv.refl κ) fun _ ↦ rfl
  exact (eq_of_iso D hD e).trans h

end FDComod

end
