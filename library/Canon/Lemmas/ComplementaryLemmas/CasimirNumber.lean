import Canon.Algebra.Lie.Metrized.Casimir
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The Casimir number of a representation and the scalar of its Casimir element

`LieModule.casimirNumber` is the trace of the Casimir element, as in the appendix on Lie algebras of
the book of Chmutov, Duzhin and Mostovoy.  The name is also in use for the scalar by which the
Casimir element acts on an irreducible module.  The scalar is the trace divided by the dimension of
the module.
-/

open Module LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.CasimirNumber

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {B : LinearMap.BilinForm K L} (hB : B.Nondegenerate)
  (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- The Casimir element is the sum of the products of a basis and its dual basis. -/
theorem casimirElement_eq_sum : casimirElement B hB M = ∑ i, toEnd K L M (finBasis K L i) *
    toEnd K L M (B.dualBasis hB (finBasis K L) i) := by
  rw [casimirElement, LinearMap.BilinForm.casimirTensor, map_sum]
  rfl

/-- The Casimir element of an invariant symmetric form commutes with the Lie algebra. -/
theorem commute_casimirElement (hs : B.IsSymm) (hi : B.lieInvariant L) (x : L) :
    Commute (toEnd K L M x) (casimirElement B hB M) := by
  set e := finBasis K L
  set e' := B.dualBasis hB e
  have h1 : ∀ y, y = ∑ j, B (e' j) y • e j := fun y => by
    refine e.ext_elem fun i => ?_
    have h : e.repr y i = B y (e' i) := by
      rw [← LinearMap.BilinForm.dualBasis_repr_apply hB,
        LinearMap.BilinForm.dualBasis_dualBasis hB hs]
    simp [h, Finsupp.single_apply, hs.eq]
  have h2 : ∀ y, y = ∑ j, B y (e j) • e' j := fun y => by
    refine e'.ext_elem fun i => ?_
    simp [e', Finsupp.single_apply]
  have h3 : ∑ i, toEnd K L M ⁅x, e i⁆ * toEnd K L M (e' i) =
      ∑ i, ∑ j, B (e' j) ⁅x, e i⁆ • (toEnd K L M (e j) * toEnd K L M (e' i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [h1 ⁅x, e i⁆]
    simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
  have h4 : ∑ i, toEnd K L M (e i) * toEnd K L M ⁅x, e' i⁆ =
      ∑ i, ∑ j, B ⁅x, e' j⁆ (e i) • (toEnd K L M (e j) * toEnd K L M (e' i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [h2 ⁅x, e' i⁆]
    simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
  have h5 : ∀ i j, B (e' j) ⁅x, e i⁆ + B ⁅x, e' j⁆ (e i) = 0 := fun i j => by
    rw [hi x, add_neg_cancel]
  rw [commute_iff_lie_eq, casimirElement_eq_sum, lie_sum]
  calc ∑ i, ⁅toEnd K L M x, toEnd K L M (e i) * toEnd K L M (e' i)⁆ =
      ∑ i, toEnd K L M ⁅x, e i⁆ * toEnd K L M (e' i) +
        ∑ i, toEnd K L M (e i) * toEnd K L M ⁅x, e' i⁆ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [LieHom.map_lie, Ring.lie_def]
        noncomm_ring
    _ = 0 := by
        rw [h3, h4, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← add_smul, h5, zero_smul]

variable [Module.Finite K M]

/-- If the Casimir element acts as the scalar `c`, the Casimir number is `c` times the dimension. -/
theorem casimirNumber_eq_finrank_mul {c : K} (h : casimirElement B hB M = c • 1) :
    casimirNumber B hB M = finrank K M * c := by
  rw [casimirNumber, h, map_smul, LinearMap.trace_one, smul_eq_mul, mul_comm]

/-- On an irreducible module over an algebraically closed field the Casimir element of an invariant
symmetric form acts as a scalar. -/
theorem exists_casimirElement_eq_smul [IsAlgClosed K] [LieModule.IsIrreducible K L M]
    (hs : B.IsSymm) (hi : B.lieInvariant L) : ∃ c : K, casimirElement B hB M = c • 1 := by
  have hM : Nontrivial M := (LieSubmodule.nontrivial_iff K L M).1 inferInstance
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (casimirElement B hB M)
  let N : LieSubmodule K L M :=
    { Module.End.eigenspace (casimirElement B hB M) c with
      lie_mem := fun {x m} hm => by
        have h1 : casimirElement B hB M m = c • m := Module.End.mem_eigenspace_iff.1 hm
        have h2 := LinearMap.congr_fun (commute_casimirElement hB M hs hi x).eq m
        simp only [Module.End.mul_apply, h1, map_smul, toEnd_apply_apply] at h2
        exact Module.End.mem_eigenspace_iff.2 h2.symm }
  have hN : N = ⊤ :=
    (eq_bot_or_eq_top N).resolve_left fun h => hc ((LieSubmodule.toSubmodule_eq_bot N).2 h)
  refine ⟨c, LinearMap.ext fun m => ?_⟩
  have h3 : m ∈ N := hN ▸ LieSubmodule.mem_top m
  exact Module.End.mem_eigenspace_iff.1 h3

/-- **The scalar of the Casimir element.**  On an irreducible module over an algebraically closed
field of characteristic zero, the Casimir element of an invariant symmetric form acts as the Casimir
number divided by the dimension. -/
theorem casimirElement_eq_smul [IsAlgClosed K] [CharZero K] [LieModule.IsIrreducible K L M]
    (hs : B.IsSymm) (hi : B.lieInvariant L) :
    casimirElement B hB M = (casimirNumber B hB M / finrank K M) • 1 := by
  have hM : Nontrivial M := (LieSubmodule.nontrivial_iff K L M).1 inferInstance
  obtain ⟨c, hc⟩ := exists_casimirElement_eq_smul hB M hs hi
  have h0 : (finrank K M : K) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [casimirNumber_eq_finrank_mul hB M hc, mul_div_cancel_left₀ _ h0, hc]

/-- For the trace form of `M` itself the Casimir number of `M` is the dimension of the Lie
algebra. -/
theorem casimirNumber_traceForm (hB : (traceForm K L M).Nondegenerate) :
    casimirNumber (traceForm K L M) hB M = finrank K L := by
  have h : ∀ i, LinearMap.trace K M (toEnd K L M (finBasis K L i) *
      toEnd K L M ((traceForm K L M).dualBasis hB (finBasis K L) i)) = 1 := fun i => by
    rw [Module.End.mul_eq_comp, ← traceForm_apply_apply, LinearMap.BilinForm.apply_dualBasis_right
      hB ⟨traceForm_comm K L M⟩, if_pos rfl]
  rw [casimirNumber, casimirElement_eq_sum, map_sum, Finset.sum_congr rfl fun i _ => h i]
  simp

end ComplementaryLemmas.CasimirNumber
