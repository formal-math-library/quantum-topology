/-
Cross terms as values of the second functional at fixed arrays.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Flow
import Canon.Lemmas.FieldTheory.BV.Tensor

/-!
# Cross terms read on the second functional

Near a compact set a properly supported first functional of degree zero may be cut off, and by
Fubini's theorem the second functional may then be applied last.  So a cross term, as a function
of a second functional with support in the compact set, is a finite sum of its values at fixed
smooth arrays.

## Main results

* `BVTheory.exists_tensor_eq_apply`: tensor products.
* `BVTheory.exists_crossContract_eq_apply`: cross terms.
-/

open scoped Manifold ContDiff Topology
open Set Filter Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k l : ℕ} {P : Kernel E 2} {d : ℤ}

/-- With a first factor of degree zero and compact support a tensor product applies the second
factor to one fixed array. -/
theorem exists_tensor_eq_apply {F : Functional E k} (hF : F ∈ observableTerms E k univ 0)
    {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    ∃ V : Kernel E l, IsSmoothKernel V ∧
      ∀ (G : Functional E l) (e : ℤ), G ∈ observableTerms E l univ e → tensor F G s = G V := by
  have hFc := hF.2.1.isCompact_distSupport
  have hs' : IsSmoothKernel (reindex (flipPerm k l) (castKernel (Nat.add_comm k l) s)) :=
    (hs.castKernel _).reindex _
  refine ⟨_, isSmoothKernel_apply_tensorSlice hF.1 hFc hs', fun G e hG => ?_⟩
  have h := tensor_comm hF.2.2.2 hG.2.2.2 hF.1 hFc hG.1 hG.2.1.isCompact_distSupport hs
  rw [zero_mul, zpow_zero, one_mul, tensor_apply] at h
  exact h.symm

/-- **A cross term is a finite sum of values of the second functional at fixed arrays**, for
second functionals with supports in one compact set. -/
theorem exists_crossContract_eq_apply (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {F : Functional E (1 + k)} (hF : IsDistribution F) (hFp : HasProperSupport F)
    (hFs : IsSymmetric F) (hFd : IsOfDegree F 0) {D : Set M} (hD : IsCompact D)
    {w : Kernel E (k + l)} (hw : IsSmoothKernel w) :
    ∃ V : Equiv.Perm (Fin (1 + k + (1 + l))) → Kernel E (1 + l), (∀ π, IsSmoothKernel (V π)) ∧
      ∀ (H : Functional E (1 + l)) (e : ℤ), H ∈ observableTerms E (1 + l) univ e →
        distSupport H ⊆ (univ.pi fun _ => D) →
          crossContract P F H w = (1 / 2 : ℝ) * ∑ π ∈ crossShuffles k l, H (V π) := by
  obtain ⟨χ, hχ, hχc, hχs, hχF⟩ := exists_cutoff_crossContract hP hPp hF hFp hD
  obtain ⟨hF', hsub⟩ := hF.cutoff_spec hχ hχc
  have hmem : mulFunctional χ F ∈ observableTerms E (1 + k) univ 0 :=
    ⟨hF', ⟨⋃ a, (fun x : Fin (1 + k) → M => x a) '' tsupport χ, subset_univ _,
      isCompact_iUnion fun a => hχc.image (continuous_apply a),
      fun x hx a _ => mem_iUnion.2 ⟨a, x, (hsub hx).2, rfl⟩⟩,
      hFs.mulFunctional hχ hχs, hFd.mulFunctional hχ⟩
  choose V hV hVe using fun π =>
    exists_tensor_eq_apply (l := 1 + l) hmem (isSmoothKernel_crossArray hP (k := k) (l := l) π hw)
  refine ⟨V, hV, fun H e hH hHD => ?_⟩
  rw [← hχF l H hH.1 hHD w hw, crossContract_apply]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => hVe π H e hH)

end BVTheory
