/-
The data of type `A`, `D`, `E` are those whose Dynkin diagram has its components on the list.
-/
import Canon.Lemmas.Checks.DynkinComponents
import Canon.Lemmas.RootSystem.ADEList

/-!
# Type `A`, `D`, `E` component by component

A Cartan datum is simply laced of finite type exactly when all its symmetrizers are `1` and every
connected component of its Dynkin diagram is one of `A_n` (`n ≥ 1`), `D_n` (`n ≥ 4`), `E₆`, `E₇`,
`E₈`.

## Main results

* `Checks.SimplyLacedComponents.rootNorm_eq_sum`: the form is the orthogonal sum of the forms of
  the components.
* `Checks.SimplyLacedComponents.isADE_iff`: the list, component by component.
-/

open QuantumGroup Checks.DynkinComponents

namespace Checks.SimplyLacedComponents

/-- An integral matrix is, after a numbering of its rows and columns, the Cartan matrix of `A_n`
with `n ≥ 1`, of `D_n` with `n ≥ 4`, of `E₆`, of `E₇` or of `E₈`. -/
def IsListed {J : Type*} (M : Matrix J J ℤ) : Prop :=
  (∃ n, 1 ≤ n ∧ ∃ e : Fin n ≃ J, M.submatrix e e = CartanMatrix.A n) ∨
    (∃ n, 4 ≤ n ∧ ∃ e : Fin n ≃ J, M.submatrix e e = CartanMatrix.D n) ∨
    (∃ e : Fin 6 ≃ J, M.submatrix e e = CartanMatrix.E₆) ∨
    (∃ e : Fin 7 ≃ J, M.submatrix e e = CartanMatrix.E₇) ∨
    ∃ e : Fin 8 ≃ J, M.submatrix e e = CartanMatrix.E₈

variable {I : Type*} [Fintype I] (C : CartanDatum I)
  [∀ c : C.Component, Fintype {i // C.component i = c}]

/-- The square length of an element of the root lattice is the sum of those of its parts in the
connected components. -/
theorem rootNorm_eq_sum [Fintype C.Component] (β : I → ℤ) :
    C.rootNorm β = ∑ c, (block C c).rootNorm fun i => β i := by
  unfold CartanDatum.rootNorm CartanDatum.form
  rw [← (Equiv.sigmaFiberEquiv C.component).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_
  obtain rfl := hi
  have h : C.toWeight β i = (block C (C.component i)).toWeight (fun j => β j) ⟨i, rfl⟩ := by
    rw [CartanDatum.toWeight_apply, CartanDatum.toWeight_apply]
    refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun j hj => ?_)
      fun j => rfl).symm
    rw [CartanDatum.cartan_eq_zero_of_component_ne fun h => hj ⟨⟨j, h.symm⟩, rfl⟩, mul_zero]
  simp [Equiv.sigmaFiberEquiv, h, CartanDatum.comap]

/-- **A datum is of type `A`, `D`, `E` exactly when its symmetrizers are `1` and every component
of its Dynkin diagram is on the list.** -/
theorem isADE_iff : C.IsADE ↔ (∀ i, C.d i = 1) ∧ ∀ c : C.Component,
    IsListed (C.cartan.submatrix (Subtype.val : {i // C.component i = c} → I) Subtype.val) := by
  classical
  have key (c : C.Component) (hd : ∀ i, C.d i = 1) :
      (block C c).IsADE ↔ IsListed (C.cartan.submatrix
        (Subtype.val : {i // C.component i = c} → I) Subtype.val) :=
    (CartanDatum.isADE_iff_of_isIndecomposable (isIndecomposable_block c)).trans
      (and_iff_right fun i => hd i)
  refine ⟨fun h => ⟨h.1.1, fun c => (key c h.1.1).1 ⟨⟨fun i => h.1.1 i, fun i j hij =>
    h.1.2 (Subtype.val_injective.ne hij)⟩, h.2.comap _ _⟩⟩, fun ⟨hd, h⟩ => ?_⟩
  have hADE (c : C.Component) : (block C c).IsADE := (key c hd).2 (h c)
  refine ⟨⟨hd, fun i j hij => ?_⟩, fun β hβ => ?_⟩
  · by_cases hc : C.component i = C.component j
    · exact (hADE (C.component j)).1.2 (i := ⟨i, hc⟩) (j := ⟨j, rfl⟩) fun h => hij congr(($h).1)
    · exact .inl (CartanDatum.cartan_eq_zero_of_component_ne hc)
  · have : Fintype C.Component := Fintype.ofFinite _
    rw [rootNorm_eq_sum]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
    refine Finset.sum_pos' (fun c _ => ?_) ⟨C.component i, Finset.mem_univ _,
      (hADE _).2 _ fun h => hi (congrFun h ⟨i, rfl⟩)⟩
    by_cases h0 : (fun i : {i // C.component i = c} => β i) = 0
    · rw [h0]
      simp [CartanDatum.rootNorm, CartanDatum.form]
    · exact ((hADE c).2 _ h0).le

end Checks.SimplyLacedComponents
