import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.ModuleCategory
import Canon.DerivedGeometry.DG.ModuleTensor

/-!
# Maps out of a differential graded algebra

For an element `m` of degree `n` of a differential graded module over `A`, right multiplication by
`m` is a map of degree `n` from `A` to the module, with value `m` at `1`.

## Main definitions

* `ComplementaryLemmas.KoszulDuality.rightMul M n m`: right multiplication by `m`.
-/

universe u v

open CategoryTheory

namespace ComplementaryLemmas.KoszulDuality

open DerivedGeometry DerivedGeometry.DGModule Twist

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (M : DGModule A)

/-- Right multiplication by an element `m` of degree `n`, with the Koszul sign. -/
noncomputable def rightMul (n : ℤ) (m : M.carrier) : A.carrier →+ M.carrier :=
  AddMonoidHom.mk' (fun a => twistPow A n a • m) fun a b => by rw [map_add, add_smul]

theorem rightMul_apply (n : ℤ) (m : M.carrier) (a : A.carrier) :
    rightMul M n m a = twistPow A n a • m :=
  rfl

theorem rightMul_one (n : ℤ) (m : M.carrier) : rightMul M n m 1 = m := by
  rw [rightMul_apply, twistPow_apply n (SetLike.one_mem_graded A.deg), mul_zero,
    Int.negOnePow_zero, Units.val_one, one_smul, one_smul]

theorem rightMul_mem {n : ℤ} {m : M.carrier} (hm : m ∈ M.deg n) :
    rightMul M n m ∈ gradedHom (DGModule.self A) M n := by
  refine ⟨fun {e a} ha => M.smul_mem (twistPow_mem n ha) hm, fun {e a} ha x => ?_⟩
  show twistPow A n (a * (show A.carrier from x)) • m = _ • (a • (twistPow A n x • m))
  rw [twistPow_mul, mul_smul, twistPow_apply n ha, smul_assoc]

end ComplementaryLemmas.KoszulDuality
