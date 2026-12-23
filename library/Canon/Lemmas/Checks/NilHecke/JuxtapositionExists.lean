import Canon.Lemmas.Checks.NilHecke.Juxtaposition
import Canon.Lemmas.NilHecke.SmallPlus.BlockHom

/-!
# Existence of the juxtaposition of p-DG nilHecke algebras

Diagrams side by side give a morphism of p-DG algebras for every parameter `a` of the differential:
the differential of a diagram is local.

## Main results

* `Checks.Juxtaposition.exists_isJuxtaposition`: the inclusion that puts diagrams side by side.
-/

noncomputable section

open scoped TensorProduct
open NilHecke

namespace Checks.Juxtaposition

universe u

variable {k : Type u} [Field k] {p : ℕ} {n m N o : ℕ} {a : k} {A B C : PDG.Alg k p 2}
  {φA : StrandAlgebra k n ≃ₐ[k] A.carrier} {φB : StrandAlgebra k m ≃ₐ[k] B.carrier}

/-- A block of strands commutes with the differentials. -/
theorem d_strandShift {φC : StrandAlgebra k N ≃ₐ[k] C.carrier} (hA : IsNilHeckePDG a A φA)
    (hC : IsNilHeckePDG a C φC) (h : o + n ≤ N) (x : A.carrier) :
    C.d (φC (strandShift k n N o h (φA.symm x))) =
      φC (strandShift k n N o h (φA.symm (A.d x))) := by
  obtain ⟨y, rfl⟩ := φA.surjective x
  have key := Algebra.map_derivation_eq_of_adjoin_eq_top
    (adjoin_range_dot_union_range_crossing k n)
    (DA := φA.symm.toLinearMap ∘ₗ A.d ∘ₗ φA.toLinearMap)
    (fun u v => by simp [A.isPDGAlgebra.leibniz (φA u) (φA v)]) C.isPDGAlgebra.leibniz
    (φC.toAlgHom.comp (strandShift k n N o h)) (by
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · simp [strandShift_dot, hA.d_dot, hC.d_dot]
      · simp [strandShift_crossing, strandShift_dot, hA.d_crossing, hC.d_crossing,
          leftStrand_blockCrossing, rightStrand_blockCrossing]) y
  simpa using key

/-- A block of strands keeps the degrees. -/
theorem strandShift_symm_mem {φC : StrandAlgebra k N ≃ₐ[k] C.carrier} (hA : IsNilHeckePDG a A φA)
    (hC : IsNilHeckePDG a C φC) (h : o + n ≤ N) {d : ℤ} {x : A.carrier} (hx : x ∈ A.grading d) :
    φC (strandShift k n N o h (φA.symm x)) ∈ C.grading d := by
  rw [hA.grading_eq] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [hC.grading_eq, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply]
  exact Submodule.mem_map_of_mem (strandShift_mem k h hy)

variable [Fact p.Prime] [CharP k p] {φC : StrandAlgebra k (n + m) ≃ₐ[k] C.carrier}

/-- **Diagrams side by side.**  For every parameter `a` the p-DG nilHecke algebras on `n`, `m` and
`n + m` strands have a juxtaposition. -/
theorem exists_isJuxtaposition (hA : IsNilHeckePDG a A φA) (hB : IsNilHeckePDG a B φB)
    (hC : IsNilHeckePDG a C φC) :
    ∃ ι : PDG.AlgHom (PDG.Alg.tensor A B) C, IsJuxtaposition φA φB φC ι := by
  let f := strandShift k n (n + m) 0 (by omega)
  let g := strandShift k m (n + m) n le_rfl
  let F : A.carrier ⊗[k] B.carrier →ₐ[k] C.carrier :=
    Algebra.TensorProduct.lift (φC.toAlgHom.comp (f.comp φA.symm.toAlgHom))
      (φC.toAlgHom.comp (g.comp φB.symm.toAlgHom))
      fun _ _ => (commute_strandShift_of_disjoint k _ _ (Or.inl (by omega)) _ _).map φC
  have hF (x y) : F (x ⊗ₜ y) = φC (f (φA.symm x)) * φC (g (φB.symm y)) :=
    Algebra.TensorProduct.lift_tmul _ _ _ x y
  have hd (t : A.carrier ⊗[k] B.carrier) :
      F (TensorProduct.map A.d LinearMap.id t + TensorProduct.map LinearMap.id B.d t) =
        C.d (F t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [hF, C.isPDGAlgebra.leibniz, d_strandShift hA hC, d_strandShift hB hC]
      simp [hF, f, g]
    | add s t hs ht =>
      simp only [map_add] at hs ht ⊢
      rw [← hs, ← ht]
      abel
  refine ⟨⟨F.toNonUnitalAlgHom, fun i t ht => ?_, hd⟩, ⟨a, hA, hB, hC⟩, fun i => ?_,
    fun j j' h => ?_, fun i => ?_, fun j j' h => ?_, map_one F⟩
  · refine Submodule.tensorGrading_induction (p := fun t => F t ∈ C.grading i) (by simp)
      (fun a b hab v hv w hw => ?_) (fun s t hs ht => by simpa using add_mem hs ht)
      (fun c t ht => by simpa using Submodule.smul_mem _ c ht) ht
    rw [hF, ← hab]
    exact C.isPDGAlgebra.graded.mul_mem (strandShift_symm_mem hA hC _ hv)
      (strandShift_symm_mem hB hC _ hw)
  · refine (hF _ _).trans ?_
    rw [AlgEquiv.symm_apply_apply, map_one, map_one, map_one, mul_one, strandShift_dot]
    exact congrArg _ (congrArg _ (Fin.ext (by simp [blockStrand])))
  · refine (hF _ _).trans ?_
    rw [AlgEquiv.symm_apply_apply, map_one, map_one, map_one, mul_one, strandShift_crossing]
    exact congrArg _ (congrArg _ (Fin.ext (by simp [blockCrossing, h])))
  · refine (hF _ _).trans ?_
    rw [AlgEquiv.symm_apply_apply, map_one, map_one, map_one, one_mul, strandShift_dot]
    exact congrArg _ (congrArg _ (Fin.ext (by simp [blockStrand])))
  · refine (hF _ _).trans ?_
    rw [AlgEquiv.symm_apply_apply, map_one, map_one, map_one, one_mul, strandShift_crossing]
    exact congrArg _ (congrArg _ (Fin.ext (by simp [blockCrossing, h])))

end Checks.Juxtaposition
