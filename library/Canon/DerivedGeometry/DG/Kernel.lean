import Canon.DerivedGeometry.DG.HomComplex
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Kernels of maps of dg modules

## Main definitions

* `DerivedGeometry.DGModule.kernel f`: the kernel of a cycle of degree zero in the complex of maps,
  as a dg module;
* `DerivedGeometry.DGModule.kernelIncl f`: its inclusion.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : DGModule A}
  (f : homCycles M N 0)

lemma map_d_eq (x : M.carrier) : f.1 (M.d x) = N.d (f.1 x) := by
  have h := DFunLike.congr_fun (show homD M N 0 f.1 = 0 from f.2.2) x
  rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul, AddMonoidHom.zero_apply,
    sub_eq_zero] at h
  exact h.symm

lemma map_smul_eq (a : A.carrier) (x : M.carrier) : f.1 (a • x) = a • f.1 x := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add a b ha hb => simp [add_smul, ha, hb]
  | @homogeneous e a => simpa using f.2.1.2 a.2 x

/-- The submodule of elements that a map of degree zero sends to zero. -/
def kernelSubmodule : Submodule A.carrier M.carrier where
  carrier := {x | f.1 x = 0}
  add_mem' {x y} (hx : f.1 x = 0) (hy : f.1 y = 0) := by simp [hx, hy]
  zero_mem' := map_zero f.1
  smul_mem' a x (hx : f.1 x = 0) := by simp [map_smul_eq f, hx]

lemma component_mem_kernel [DirectSum.Decomposition M.deg] {x : M.carrier}
    (hx : f.1 x = 0) (n : ℤ) : f.1 (decompose M.deg x n : M.carrier) = 0 := by
  let _ := N.isInternal.chooseDecomposition
  have key : ∀ y : M.carrier,
      (decompose N.deg (f.1 y) n : N.carrier) = f.1 (decompose M.deg y n) := by
    intro y
    induction y using DirectSum.Decomposition.inductionOn M.deg with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | @homogeneous m y =>
      have hm : f.1 y ∈ N.deg m := by simpa using f.2.1.1 y.2
      rcases eq_or_ne m n with rfl | hmn
      · rw [decompose_of_mem_same N.deg hm, decompose_of_mem_same M.deg y.2]
      · rw [decompose_of_mem_ne N.deg hm hmn, decompose_of_mem_ne M.deg y.2 hmn, map_zero]
  rw [← key, hx]
  simp

/-- The kernel of a map of dg modules, with the grading and differential of the source. -/
noncomputable def kernel : DGModule A where
  carrier := kernelSubmodule f
  deg n := (M.deg n).comap (kernelSubmodule f).subtype.toAddMonoidHom
  isInternal := by
    classical
    let _ := M.isInternal.chooseDecomposition
    let ι : ∀ n, ((M.deg n).comap (kernelSubmodule f).subtype.toAddMonoidHom) →+ M.deg n :=
      fun n => AddMonoidHom.mk' (fun x => ⟨x.1.1, x.2⟩) fun _ _ => rfl
    refine ⟨fun z w hzw => ?_, fun x => ?_⟩
    · have key : ∀ z, DirectSum.coeAddMonoidHom M.deg (DirectSum.map ι z) =
          (DirectSum.coeAddMonoidHom _ z : kernelSubmodule f).1 := fun z => by
        induction z using DirectSum.induction_on with
        | zero => simp
        | of n x =>
          rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
          rfl
        | add z w hz hw => simp only [map_add, hz, hw]; rfl
      refine (DirectSum.map_injective ι).2 (fun n x y h => ?_)
        (M.isInternal.injective ((key z).trans ((congrArg Subtype.val hzw).trans (key w).symm)))
      exact Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
    · obtain ⟨x, hx⟩ := x
      refine ⟨∑ n ∈ (decompose M.deg x).support, DirectSum.of _ n
        ⟨⟨decompose M.deg x n, component_mem_kernel f hx n⟩, (decompose M.deg x n).2⟩,
        Subtype.ext ?_⟩
      rw [map_sum, AddSubmonoidClass.coe_finsetSum]
      simp only [DirectSum.coeAddMonoidHom_of]
      exact DirectSum.sum_support_decompose M.deg x
  smul_mem ha hx := M.smul_mem ha hx
  d := AddMonoidHom.mk' (fun x => ⟨M.d x.1, by
      change f.1 (M.d x.1) = 0
      rw [map_d_eq, show f.1 x.1 = 0 from x.2, map_zero]⟩)
    fun x y => Subtype.ext (map_add M.d x.1 y.1)
  d_mem hx := M.d_mem hx
  d_d x := Subtype.ext (M.d_d x.1)
  d_smul x ha := Subtype.ext (M.d_smul x.1 ha)

/-- The inclusion of the kernel. -/
noncomputable def kernelIncl : homCycles (kernel f) M 0 :=
  ⟨(kernelSubmodule f).subtype.toAddMonoidHom,
    ⟨fun hx => by rw [add_zero]; exact hx,
      fun _ x => by simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]; rfl⟩, by
    change homD (kernel f) M 0 (kernelSubmodule f).subtype.toAddMonoidHom = 0
    refine AddMonoidHom.ext fun x => ?_
    change M.d x.1 - ((0 : ℤ).negOnePow : ℤ) • M.d x.1 = 0
    rw [Int.negOnePow_zero, Units.val_one, one_smul, sub_self]⟩

end DerivedGeometry.DGModule
