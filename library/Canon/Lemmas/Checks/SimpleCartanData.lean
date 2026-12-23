/-
Simple Cartan data are the data of the simple Lie algebras.
-/
import Canon.Lemmas.Checks.NormalizedDatum
import Canon.Lemmas.FurtherNotions.FusionRing.Data
import Canon.Lemmas.QuantumInvariant.IndexQuotient

/-!
# Simple Cartan data

Let `g` be a simple complex Lie algebra with simple roots `α_i`, and `( , )` the invariant inner
product with `(α, α) = 2` for every short root `α`.  Habiro and Lê attach to `g` the Cartan matrix,
the numbers `(α_i, α_i) / 2`, the order of the group of weights modulo the root lattice and the sum
`2 ρ` of the positive roots.  The library has these notions for Cartan data.

## Main results

* `isSimple_iff`: the simple Cartan data are the data that simple Lie algebras give in this way.
* `relIndex_eq_index`: the index is the order of the group of weights modulo the root lattice.
* `sum_twoRho_smul`: the coefficients of the sum of the positive roots.
-/

noncomputable section

open LieModule Module LieAlgebra LieAlgebra.IsKilling QuantumGroup QuantumGroup.CartanDatum
open scoped ComplexOrder

namespace Checks.SimpleLieRoots

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsSimple ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {I : Type*} [Fintype I]
  {e : I ≃ b.support} {B : (rootSystem H).InvariantForm} {C : CartanDatum I}
  (hC : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ))

include hC

open scoped Classical in
/-- The coefficients of `2 ρ`, the sum of the positive roots, on the simple roots. -/
theorem sum_twoRho_smul :
    ∑ i, C.twoRho i • (rootSystem H).root (e i : H.root) =
      ∑ α : H.root with b.IsPos α, (rootSystem H).root α := by
  obtain ⟨w, hw⟩ := exists_weightHom H e
  have hfin := isFiniteType hC
  rw [← sum_positiveRoots_eq hw hC hfin fun l => l, ← map_sum, ← weightHom_toWeight hw hC]
  refine congrArg w ?_
  have h1 : ⇑C.twoRho = ∑ β ∈ hfin.finite_positiveRoots.toFinset, β :=
    finsum_mem_eq_finite_toFinset_sum _ hfin.finite_positiveRoots
  rw [h1]
  exact map_sum (AddMonoidHom.mk' C.toWeight C.toWeight_add) _ _

/-- The **index** is the order of the group of weights modulo the root lattice. -/
theorem relIndex_eq_index [DecidableEq I] {X : AddSubgroup (Dual ℂ H)}
    (hX : ∀ l, l ∈ X ↔ ∀ α : H.root, ∃ n : ℤ, l ((rootSystem H).coroot α) = n) :
    ((AddSubgroup.closure (Set.range (rootSystem H).root)).relIndex X : ℤ) = C.index := by
  obtain ⟨w, hw⟩ := exists_weightHom H e
  have hfin := isFiniteType hC
  have hinj := weightHom_injective hw
  have h1 : X = (⊤ : AddSubgroup (I → ℤ)).map w := by
    ext l
    rw [hX, ← AddMonoidHom.range_eq_map]
    refine ⟨fun hl => ?_, ?_⟩
    · choose y hy using fun i => hl (e i)
      exact ⟨y, dual_ext_simpleCoroots e fun i => by rw [hw, hy]⟩
    · rintro ⟨y, rfl⟩ α
      obtain ⟨β, hβ, -⟩ := exists_toWeight_eq_root hw hC α
      exact ⟨_, weightHom_coroot hw hC (mem_roots_of_weightHom_eq hw hC hβ) hβ y⟩
  have h2 : AddSubgroup.closure (Set.range (rootSystem H).root) =
      (AddSubgroup.closure (Set.range C.simpleRoot)).map w := by
    rw [AddMonoidHom.map_closure, ← Set.range_comp]
    refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) (AddSubgroup.closure_mono ?_)
    · rintro _ ⟨α, rfl⟩
      obtain ⟨β, hβ, -⟩ := exists_toWeight_eq_root hw hC α
      rw [← hβ, weightHom_toWeight hw hC]
      exact sum_mem fun i _ => zsmul_mem (weightHom_simpleRoot hw hC i ▸
        AddSubgroup.subset_closure (Set.mem_range_self i)) _
    · rintro _ ⟨i, rfl⟩
      exact ⟨e i, (weightHom_simpleRoot hw hC i).symm⟩
  rw [h1, h2, AddSubgroup.relIndex_map_map_of_injective _ _ hinj, AddSubgroup.relIndex_top_right,
    C.index_closure_range_simpleRoot hfin]

omit hC in
/-- An indecomposable datum is normalised exactly when some symmetrizer is `1`. -/
theorem isNormalized_iff_exists_d (hI : C.IsIndecomposable) :
    C.IsNormalized ↔ ∃ i, C.d i = 1 := by
  have := hI.1
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ S hS hS' => ⟨i, ?_, hi⟩⟩
  · obtain ⟨i, -, hi⟩ := h Finset.univ Finset.univ_nonempty fun i _ j hj =>
      (hj (Finset.mem_univ j)).elim
    exact ⟨i, hi⟩
  · rw [hI.2 S hS fun i hi j hj => le_antisymm (C.cartan_nonpos i j fun h => hj (h ▸ hi))
      (not_lt.1 (hS' i hi j hj))]
    exact Finset.mem_univ i

omit hC in
/-- The **simple** Cartan data are those of the simple complex Lie algebras: the Cartan matrix and
the numbers `(α_i, α_i) / 2` for some numbering of the simple roots and the invariant inner product
that gives every short root the square length `2`. -/
theorem isSimple_iff {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} :
    C.IsSimple ↔ ∃ (g : Type) (_ : LieRing g) (_ : LieAlgebra ℂ g) (_ : FiniteDimensional ℂ g)
      (_ : IsSimple ℂ g) (H : LieSubalgebra ℂ g) (_ : H.IsCartanSubalgebra)
      (b : (rootSystem H).Base) (e : I ≃ b.support) (B : (rootSystem H).InvariantForm),
      (∀ α, (∀ γ, B.form ((rootSystem H).root α) ((rootSystem H).root α) ≤
        B.form ((rootSystem H).root γ) ((rootSystem H).root γ)) →
          B.form ((rootSystem H).root α) ((rootSystem H).root α) = 2) ∧
      (∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ)) ∧
      ∀ i, B.form ((rootSystem H).root (e i : H.root)) ((rootSystem H).root (e i : H.root)) =
        2 * (C.d i : ℂ) := by
  constructor
  · rintro ⟨hfin, hind, hd⟩
    obtain ⟨g, _, _, _, _, A, hA, -⟩ := FurtherNotions.FusionRing.exists_lieAlgebra hfin hind
    have := A.gen.isCartanSubalgebra
    have hC : ∀ i j, (rootSystem A.cartan).pairing (A.gen.baseSupportEquiv j : A.cartan.root)
        (A.gen.baseSupportEquiv i : A.cartan.root) = (C.cartan i j : ℂ) := fun i j => by
      have h1 := congrFun (congrFun A.gen.cartanMatrix_base_eq (A.gen.baseSupportEquiv j))
        (A.gen.baseSupportEquiv i)
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, hA] at h1
      rw [← h1]
      exact (A.gen.base.algebraMap_cartanMatrixIn_apply ℤ _ _).symm
    obtain ⟨B, hB⟩ := exists_form hC
    exact ⟨g, _, _, inferInstance, inferInstance, A.cartan, this, A.gen.base,
      A.gen.baseSupportEquiv, B,
      (isNormalized_iff hC hB).1 ((isNormalized_iff_exists_d hind).2 hd),
      hC, hB⟩
  · rintro ⟨g, _, _, _, _, H, _, b, e, B, h2, hC, hB⟩
    have hind := isIndecomposable hC
    exact ⟨isFiniteType hC, hind,
      (isNormalized_iff_exists_d hind).1 ((isNormalized_iff hC hB).2 h2)⟩

end Checks.SimpleLieRoots
