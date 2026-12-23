import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.Cells
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Complexes over a field are sums of shifted lines

A semifree complex over a field receives a quasi-isomorphism from a free complex with zero
differential, with one generator in degree `n` for each vector of a basis of the homology there.

## Main results

* `DerivedGeometry.exists_free_quasiIso`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- Every complex over a field has a free complex without differential as a quasi-isomorphic
model, with no generators in degrees where its homology vanishes. -/
theorem exists_free_quasiIso (M : DGModule (groundAlgebra k).obj) :
    ∃ (ι : Type u) (deg : ι → ℤ)
      (r : (SemifreeModule.free (groundAlgebra k).obj deg).toDGModule ⟶ M),
      DGModule.quasiIsomorphisms (groundAlgebra k).obj r ∧
        ∀ i, ¬ M.HomologyVanishes (deg i) := by
  classical
  let A : DGAlgCat.{u} k := (groundAlgebra k).obj
  let : Module k M.carrier := M.module
  have hscal : ∀ (c : k), c ∈ A.deg 0 := fun c => by simp [A, groundDeg]
  have hd : ∀ (c : k) (x : M.carrier), M.d (c • x) = c • M.d x := fun c x => by
    have h := M.d_smul x (hscal c)
    rw [Int.negOnePow_zero, Units.val_one, one_smul] at h
    refine h.trans ?_
    rw [show A.d c = 0 from rfl]
    exact (congrArg (· + _) (zero_smul k (x : M.carrier))).trans (zero_add _)
  have hdeg : ∀ (n : ℤ) (c : k) {x : M.carrier}, x ∈ M.deg n → c • x ∈ M.deg n := fun n c x hx => by
    simpa using M.smul_mem (hscal c) hx
  let Z : ℤ → Submodule k M.carrier := fun n =>
    { toAddSubmonoid := (M.cycles n).toAddSubmonoid
      smul_mem' := fun c x hx =>
        ⟨hdeg n c hx.1, (hd c x).trans ((congrArg (c • ·) hx.2).trans (smul_zero c))⟩ }
  let B : ∀ n, Submodule k (Z n) := fun n =>
    { toAddSubmonoid := ((M.boundaries n).comap (Z n).subtype.toAddMonoidHom).toAddSubmonoid
      smul_mem' := fun c x hx => by
        obtain ⟨y, hy, hyx⟩ := hx
        exact ⟨c • y, hdeg _ c hy, (hd c y).trans (congrArg (c • ·) hyx)⟩ }
  let b : ∀ n, Module.Basis (Module.Basis.ofVectorSpaceIndex k (Z n ⧸ B n)) k (Z n ⧸ B n) :=
    fun n => Module.Basis.ofVectorSpace k (Z n ⧸ B n)
  let I : ℤ → Type u := fun n => ↥(Module.Basis.ofVectorSpaceIndex k (Z n ⧸ B n))
  choose rep hrep using fun p : Σ n : ℤ, I n => Submodule.mkQ_surjective (B p.1) (b p.1 p.2)
  let F : SemifreeModule A := SemifreeModule.free A (fun p : Σ n : ℤ, I n => p.1)
  let r : F.toDGModule ⟶ M := F.lift (fun p => (rep p).1) (fun p => (rep p).2.1) fun p => by
    refine (rep p).2.2.trans ?_
    exact (map_zero _).symm
  have hFd : ∀ x : F.toDGModule.carrier, F.toDGModule.d x = 0 := fun x => by
    change SemifreeModule.extendD A (fun _ => 0) x = 0
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single i c =>
      rw [SemifreeModule.extendD_single, smul_zero, add_zero]
      exact Finsupp.single_zero i
  -- the value of the map on a combination concentrated in one degree
  have hval : ∀ (n : ℤ) (z : I n →₀ k),
      Submodule.mkQ (B n) (∑ j ∈ z.support, z j • rep ⟨n, j⟩) = (b n).repr.symm z := fun n z => by
    rw [map_sum, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun j _ =>
      (map_smul _ _ _).trans (congrArg (z j • ·) (hrep ⟨n, j⟩))
  have hr : ∀ (n : ℤ) (z : I n →₀ k),
      r.toLinearMap (Finsupp.mapDomain (Sigma.mk n) z) =
        ((∑ j ∈ z.support, z j • rep ⟨n, j⟩ : Z n) : M.carrier) := fun n z => by
    refine (Finsupp.linearCombination_mapDomain _ _ _).trans ?_
    refine (Finsupp.linearCombination_apply _ _).trans (Eq.trans ?_
      (map_sum (Z n).subtype (fun j : I n => z j • rep ⟨n, j⟩) z.support).symm)
    rfl
  have hsupp : ∀ (n : ℤ) (x : (Σ n : ℤ, I n) →₀ k), x ∈ F.degSubgroup n →
      ∃ z : I n →₀ k, x = Finsupp.mapDomain (Sigma.mk n) z := fun n x hx => by
    refine ⟨x.comapDomain (Sigma.mk n) sigma_mk_injective.injOn,
      (Finsupp.mapDomain_comapDomain _ sigma_mk_injective x ?_).symm⟩
    rintro ⟨m, j⟩ hm
    refine Set.mem_range.2 ?_
    by_contra hne
    refine (Finsupp.mem_support_iff.1 hm) (eq_zero_of_mem_groundDeg k ?_ (hx ⟨m, j⟩))
    refine fun h => hne ?_
    obtain rfl : n = m := sub_eq_zero.1 h
    exact ⟨j, rfl⟩
  refine ⟨Σ n : ℤ, I n, fun p => p.1, r, fun n => ⟨fun y hy => ?_, fun x hx hb => ?_⟩,
    fun p hp => ?_⟩
  · let z := (b n).repr (Submodule.mkQ (B n) ⟨y, hy⟩)
    refine ⟨Finsupp.mapDomain (Sigma.mk n) z, ⟨fun q => ?_, hFd _⟩, ?_⟩
    · by_cases hq : q ∈ Set.range (Sigma.mk n : I n → Σ n : ℤ, I n)
      · obtain ⟨j, rfl⟩ := hq
        simp [groundDeg]
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hq]
        exact zero_mem _
    · have h := (hval n z).trans ((b n).repr.symm_apply_apply _)
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h
      exact Set.mem_of_eq_of_mem (congrArg (· - y) (hr n z)) h
  · obtain ⟨z, rfl⟩ := hsupp n x hx.1
    replace hb : ((∑ j ∈ z.support, z j • rep ⟨n, j⟩ : Z n) : M.carrier) ∈ M.boundaries n :=
      Set.mem_of_eq_of_mem (hr n z).symm hb
    have h0 : Submodule.mkQ (B n) (∑ j ∈ z.support, z j • rep ⟨n, j⟩) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hb
    rw [hval, LinearEquiv.map_eq_zero_iff] at h0
    rw [h0, Finsupp.mapDomain_zero]
    exact zero_mem _
  · refine (b p.1).ne_zero p.2 ?_
    rw [← hrep]
    exact (Submodule.Quotient.mk_eq_zero _).2 (hp (rep p).2)

end DerivedGeometry
