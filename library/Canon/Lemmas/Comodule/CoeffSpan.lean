/-
The space of matrix coefficients of a finite-dimensional comodule.
-/
import Canon.Lemmas.Comodule.ActComm

/-!
# Matrix coefficients of a comodule

Let `A` be a coalgebra over a field `k` and `N` a finite-dimensional right comodule. A linear
functional `ξ` on `N` gives the coefficient map `FDComod.coeffMap N ξ : N → A`,
`v ↦ (ξ ⊗ id) (coact v)`; in a basis of `N` with `coact (b j) = ∑ i, b i ⊗ c i j` the coordinate
functionals give the maps `b j ↦ c i j`.

* `FDComod.coeffSpan N`: the span in `A` of the values of all coefficient maps, the space of
  matrix coefficients of `N`; `FDComod.coeffSpan_eq_span_of_basis` computes it in a basis.
* `FDComod.apply_act`: `ξ (act φ N v) = φ (coeffMap N ξ v)`, so the action of a functional on
  `N` only depends on its values on `coeffSpan N`.
* `FDComod.regAct φ`: the action of a functional on the coalgebra itself, `a ↦ ∑ a₁ * φ a₂`;
  the coefficient maps intertwine the two actions (`FDComod.coeffMap_act`).
-/

open scoped TensorProduct

open CategoryTheory

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The coefficient map of a linear functional `ξ` on a comodule `N`: the coaction followed by
`ξ` on the first factor, `v ↦ ∑ ξ v₀ • v₁`. -/
def coeffMap (N : FDComod k A) (ξ : N →ₗ[k] k) : N →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap ∘ₗ ξ.rTensor A ∘ₗ N.coact

theorem coeffMap_apply (N : FDComod k A) (ξ : N →ₗ[k] k) (v : N) :
    coeffMap N ξ v = TensorProduct.lid k A (ξ.rTensor A (N.coact v)) := rfl

/-- The space of matrix coefficients of a comodule `N`: the span of the elements
`(ξ ⊗ id) (coact v)` of the coalgebra, for `v` in `N` and `ξ` a linear functional on `N`. -/
def coeffSpan (N : FDComod k A) : Submodule k A :=
  ⨆ ξ : N →ₗ[k] k, LinearMap.range (coeffMap N ξ)

theorem coeffMap_mem_coeffSpan (N : FDComod k A) (ξ : N →ₗ[k] k) (v : N) :
    coeffMap N ξ v ∈ coeffSpan N :=
  Submodule.mem_iSup_of_mem ξ ⟨v, rfl⟩

section Pairing

omit [Coalgebra k A] in
/-- Pairing the two factors of `V ⊗ A` with functionals in either order gives the same
scalar. -/
theorem apply_rid_lTensor {V : Type*} [AddCommGroup V] [Module k V] (ξ : V →ₗ[k] k)
    (φ : A →ₗ[k] k) (t : V ⊗[k] A) :
    ξ (TensorProduct.rid k V (φ.lTensor V t)) = φ (TensorProduct.lid k A (ξ.rTensor A t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v a =>
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.rid_tmul,
      TensorProduct.lid_tmul, map_smul, smul_eq_mul, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A functional `ξ` on `N` applied to the action of a functional `φ` on `A` is `φ` applied
to the coefficient of `ξ`. -/
theorem apply_act (N : FDComod k A) (ξ : N →ₗ[k] k) (φ : A →ₗ[k] k) (v : N) :
    ξ (act φ N v) = φ (coeffMap N ξ v) :=
  apply_rid_lTensor ξ φ (N.coact v)

/-- The counit of a coefficient is the value of the functional. -/
theorem counit_coeffMap (N : FDComod k A) (ξ : N →ₗ[k] k) (v : N) :
    Coalgebra.counit (R := k) (coeffMap N ξ v) = ξ v := by
  rw [← apply_act, act_counit, LinearMap.id_apply]

end Pairing

section Basis

/-- The matrix coefficients of a comodule in a basis: if `coact (b j) = ∑ i, b i ⊗ c i j`, the
elements `c i j` span the space of matrix coefficients. -/
theorem coeffSpan_eq_span_of_basis (N : FDComod k A) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k N) (c : ι → ι → A)
    (hc : ∀ j, N.coact (b j) = ∑ i, b i ⊗ₜ[k] c i j) :
    coeffSpan N = Submodule.span k (Set.range fun p : ι × ι => c p.1 p.2) := by
  classical
  have hb : ∀ (ξ : N →ₗ[k] k) (j : ι), coeffMap N ξ (b j) = ∑ i, ξ (b i) • c i j := by
    intro ξ j
    rw [coeffMap_apply, hc, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  apply le_antisymm
  · refine iSup_le fun ξ => ?_
    rw [LinearMap.range_eq_map, Submodule.map_le_iff_le_comap, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hb]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have h1 : coeffMap N (b.coord i) (b j) = c i j := by
      rw [hb, Finset.sum_eq_single i]
      · rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
      · intro i' _ hi'
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hi'.symm,
          zero_smul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    change c i j ∈ coeffSpan N
    rw [← h1]
    exact coeffMap_mem_coeffSpan N _ _

end Basis

section Regular

/-- The action of a linear functional `φ` on the coalgebra itself: the comultiplication
followed by `φ` on the second factor, `a ↦ ∑ φ a₂ • a₁`. -/
def regAct (φ : A →ₗ[k] k) : A →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A ∘ₗ Coalgebra.comul

theorem regAct_apply (φ : A →ₗ[k] k) (a : A) :
    regAct φ a = TensorProduct.rid k A (φ.lTensor A (Coalgebra.comul a)) := rfl

omit [Coalgebra k A] in
theorem lid_rTensor_rid_lTensor {V : Type*} [AddCommGroup V] [Module k V] (ξ : V →ₗ[k] k)
    (φ : A →ₗ[k] k) (s : (V ⊗[k] A) ⊗[k] A) :
    TensorProduct.lid k A (ξ.rTensor A (TensorProduct.rid k (V ⊗[k] A) (φ.lTensor (V ⊗[k] A) s))) =
      TensorProduct.rid k A (φ.lTensor A (TensorProduct.lid k (A ⊗[k] A)
        (ξ.rTensor (A ⊗[k] A) (TensorProduct.assoc k V A A s)))) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul t b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v a =>
      simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.rid_tmul,
        TensorProduct.lid_tmul, TensorProduct.assoc_tmul, map_smul]
      exact smul_comm _ _ _
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem comul_lid_rTensor {V : Type*} [AddCommGroup V] [Module k V] (ξ : V →ₗ[k] k)
    (t : V ⊗[k] A) :
    Coalgebra.comul (R := k) (TensorProduct.lid k A (ξ.rTensor A t)) =
      TensorProduct.lid k (A ⊗[k] A)
        (ξ.rTensor (A ⊗[k] A) ((Coalgebra.comul (R := k) (A := A)).lTensor V t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v a =>
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The coefficient maps intertwine the action of a linear functional on the comodule with
its action on the coalgebra. -/
theorem coeffMap_act (N : FDComod k A) (ξ : N →ₗ[k] k) (φ : A →ₗ[k] k) (v : N) :
    coeffMap N ξ (act φ N v) = regAct φ (coeffMap N ξ v) := by
  rw [coeffMap_apply, act_apply, ← rid_lTensor_rTensor N.coact φ (N.coact v),
    lid_rTensor_rid_lTensor, coassoc_apply, regAct_apply, coeffMap_apply, comul_lid_rTensor]

end Regular

end FDComod
