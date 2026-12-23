/-
Orders of modules in the two parts of the library.
-/
import Canon.RingTheory.ModuleOrder
import Canon.Other.Proofs.KnotPolynomial.ElementaryIdeal
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Operations

/-!
# Orders of modules in the two parts of the library

`Module.IsOrderB` takes the greatest common divisor of the maximal minors of presentation
matrices, `Canon.IsModuleOrder` the smallest principal ideal over the determinants of square
matrices of relations among finitely many generators. Over a Noetherian ring they agree.

## Main results

* `Canon.fittingIdeal_le_span_singleton_iff`
* `Canon.isModuleOrder_iff_isOrderB`
-/

noncomputable section

namespace Canon

variable {R : Type*} [CommRing R] [IsNoetherianRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- An element divides the determinants of all square matrices of relations exactly when it
divides the maximal minors of all presentation matrices. -/
theorem fittingIdeal_le_span_singleton_iff (e : R) :
    fittingIdeal R M ≤ Ideal.span {e} ↔ Module.DvdMinors R M e := by
  constructor
  · rintro h s r P ⟨p, hp, hker⟩ c
    refine Ideal.mem_span_singleton.1 (h (Ideal.subset_span
      ⟨s, fun j => p (Pi.single j 1), (P.submatrix id c).transpose, ?_, fun k => ?_,
        Matrix.det_transpose _⟩))
    · refine Submodule.eq_top_iff'.2 fun m => ?_
      obtain ⟨v, rfl⟩ := hp m
      rw [show v = ∑ j, v j • Pi.single j (1 : R) from by
        ext k; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      exact Submodule.sum_mem _ fun j _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · have hk : (fun j => P j (c k)) ∈ LinearMap.ker p := hker ▸ ⟨Pi.single (c k) 1, by
        ext j; simp⟩
      have hsum : (fun j => P j (c k)) = ∑ j, P j (c k) • Pi.single j (1 : R) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [LinearMap.mem_ker, hsum, map_sum] at hk
      simpa [map_smul] using hk
  · intro h
    refine Ideal.span_le.2 ?_
    rintro d ⟨n, x, A, hx, hA, rfl⟩
    let p : (Fin n → R) →ₗ[R] M := Fintype.linearCombination R x
    have hp : Function.Surjective p := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hx]
    obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1
      (IsNoetherian.noetherian (LinearMap.ker p))
    let cols : Fin (n + m) → Fin n → R := Fin.append (fun k => A k) g
    let P : Matrix (Fin n) (Fin (n + m)) R := Matrix.of fun i k => cols k i
    have hP : LinearMap.ker p = LinearMap.range P.mulVecLin := by
      rw [Matrix.range_mulVecLin]
      refine le_antisymm ?_ (Submodule.span_le.2 ?_)
      · rw [← hg]
        refine Submodule.span_mono ?_
        rintro _ ⟨j, rfl⟩
        exact ⟨Fin.natAdd n j, funext fun i => by simp [P, cols]⟩
      · rintro _ ⟨k, rfl⟩
        change P.col k ∈ LinearMap.ker p
        refine Fin.addCases (fun j => ?_) (fun j => ?_) k
        · rw [show P.col (Fin.castAdd m j) = A j from funext fun i => by
            simp [P, cols, Matrix.col]]
          simpa [p, Fintype.linearCombination_apply] using hA j
        · rw [show P.col (Fin.natAdd n j) = g j from funext fun i => by
            simp [P, cols, Matrix.col]]
          exact hg ▸ Submodule.subset_span ⟨j, rfl⟩
    refine Ideal.mem_span_singleton.2 ?_
    have hd := h n (n + m) P ⟨p, hp, hP⟩ ⟨Fin.castAdd m, Fin.castAdd_injective n m⟩
    rw [Function.Embedding.coeFn_mk, show P.submatrix id (Fin.castAdd m) = A.transpose from
      Matrix.ext fun i k => by simp [P, cols], Matrix.det_transpose] at hd
    exact hd

/-- Over a Noetherian ring the two notions of an order of a module agree. -/
theorem isModuleOrder_iff_isOrderB (d : R) :
    IsModuleOrder R M d ↔ Module.IsOrderB R M d := by
  simp only [IsModuleOrder, Module.IsOrderB, fittingIdeal_le_span_singleton_iff,
    Ideal.span_singleton_le_span_singleton]

end Canon

end
