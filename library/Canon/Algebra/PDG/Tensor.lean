/-
Tensor products of p-DG algebras and of p-DG modules.
-/
import Canon.Algebra.PDG.Module
import Canon.Lemmas.PDG.TensorDerivation
import Canon.Lemmas.PDG.TensorFiltration
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor products of p-DG algebras and modules

The tensor product of two p-DG algebras has the total grading and the differential
`∂ ⊗ 1 + 1 ⊗ ∂`; the external tensor product of p-DG modules over them is a p-DG module over it.

## Main definitions

* `PDG.Alg.tensor A B`: the p-DG algebra `A ⊗ B`.
* `PDG.Mod.box M N`: the p-DG module `M ⊠ N` over `A ⊗ B`.
-/

noncomputable section

open scoped TensorProduct

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}

/-- The tensor product of two p-DG algebras: the algebra `A ⊗ B` with the total grading and the
differential `∂ (a ⊗ b) = ∂ a ⊗ b + a ⊗ ∂ b`.

See more: khovanov-qi-approach-categorification-some p.20 -/
def Alg.tensor (A B : Alg k p δ) : Alg k p δ where
  carrier := A.carrier ⊗[k] B.carrier
  grading := Submodule.tensorGrading A.grading B.grading
  d := TensorProduct.map A.d LinearMap.id + TensorProduct.map LinearMap.id B.d
  isPDGAlgebra :=
    { graded :=
        haveI := A.isPDGAlgebra.graded
        haveI := B.isPDGAlgebra.graded
        { one_mem := by
            have h := Submodule.tmul_mem_tensorGrading (P := A.grading) (Q := B.grading)
              (SetLike.one_mem_graded A.grading) (SetLike.one_mem_graded B.grading)
            rwa [add_zero] at h
          mul_mem := fun {i j} x y hx hy => by
            refine Submodule.tensorGrading_induction
              (p := fun x => x * y ∈ Submodule.tensorGrading A.grading B.grading (i + j))
              (by simp) (fun a b hab v hv w hw => ?_)
              (fun s t hs ht => by simpa [add_mul] using add_mem hs ht)
              (fun c t ht => by simpa using Submodule.smul_mem _ c ht) hx
            refine Submodule.tensorGrading_induction
              (p := fun y => v ⊗ₜ[k] w * y ∈ Submodule.tensorGrading A.grading B.grading (i + j))
              (by simp) (fun a' b' hab' v' hv' w' hw' => ?_)
              (fun s t hs ht => by simpa [mul_add] using add_mem hs ht)
              (fun c t ht => by simpa using Submodule.smul_mem _ c ht) hy
            rw [Algebra.TensorProduct.tmul_mul_tmul, ← hab, ← hab', add_add_add_comm]
            exact Submodule.tmul_mem_tensorGrading (SetLike.mul_mem_graded hv hv')
              (SetLike.mul_mem_graded hw hw') }
      isInternal := PComplex.isInternal_tensorGrading A.grading A.isPDGAlgebra.isInternal
        B.isPDGAlgebra.isInternal
      leibniz := PComplex.tensorDerivation_mul (D := TensorProduct.map A.d LinearMap.id +
        TensorProduct.map LinearMap.id B.d) A.isPDGAlgebra.leibniz B.isPDGAlgebra.leibniz rfl
      map_mem := fun _ _ ht => PComplex.tensorDifferential_mem A.grading
        A.isPDGAlgebra.map_mem B.isPDGAlgebra.map_mem ht
      pow_eq_zero := PComplex.tensorDerivation_pow Fact.out (CharP.cast_eq_zero k p)
        A.isPDGAlgebra.pow_eq_zero B.isPDGAlgebra.pow_eq_zero }

variable {A B : Alg k p δ}

/-- The action of `A ⊗ B` on `M ⊗ N`, factor by factor. -/
def Mod.boxAction (M : Mod A) (N : Mod B) :
    A.carrier ⊗[k] B.carrier →ₐ[k] Module.End k (M.carrier ⊗[k] N.carrier) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul k k M.carrier) (Algebra.lsmul k k N.carrier))

omit [Fact p.Prime] [CharP k p] in
/-- The action on pure tensors. -/
theorem Mod.boxAction_tmul (M : Mod A) (N : Mod B) (a : A.carrier) (b : B.carrier)
    (m : M.carrier) (n : N.carrier) :
    Mod.boxAction M N (a ⊗ₜ[k] b) (m ⊗ₜ[k] n) = (a • m) ⊗ₜ[k] (b • n) :=
  rfl

/-- The external tensor product `M ⊠ N` of p-DG modules over `A` and `B`: the module `M ⊗ N` over
`A ⊗ B` with the total grading and the differential `∂ (m ⊗ n) = ∂ m ⊗ n + m ⊗ ∂ n`.

See more: khovanov-qi-approach-categorification-some p.52 -/
def Mod.box (M : Mod A) (N : Mod B) : Mod (Alg.tensor A B) :=
  letI : _root_.Module (Alg.tensor A B).carrier (M.carrier ⊗[k] N.carrier) :=
    _root_.Module.compHom _ (Mod.boxAction M N).toRingHom
  haveI : IsScalarTower k (Alg.tensor A B).carrier (M.carrier ⊗[k] N.carrier) :=
    ⟨fun r (x : A.carrier ⊗[k] B.carrier) t => by
      show Mod.boxAction M N (r • x) t = r • Mod.boxAction M N x t
      rw [map_smul]; rfl⟩
  { carrier := M.carrier ⊗[k] N.carrier
    grading := Submodule.tensorGrading M.grading N.grading
    d := TensorProduct.map M.d LinearMap.id + TensorProduct.map LinearMap.id N.d
    isInternal := PComplex.isInternal_tensorGrading M.grading M.isInternal N.isInternal
    smul_mem := fun i j (x : A.carrier ⊗[k] B.carrier) t hx ht => by
      show Mod.boxAction M N x t ∈ _
      refine Submodule.tensorGrading_induction
        (p := fun x => Mod.boxAction M N x t ∈ Submodule.tensorGrading M.grading N.grading (i + j))
        (by rw [map_zero]; exact zero_mem _) (fun a b hab v hv w hw => ?_)
        (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
        (fun c t ht => by rw [map_smul]; exact Submodule.smul_mem _ c ht) hx
      refine Submodule.tensorGrading_induction
        (p := fun t => Mod.boxAction M N (v ⊗ₜ[k] w) t ∈
          Submodule.tensorGrading M.grading N.grading (i + j))
        (by rw [map_zero]; exact zero_mem _) (fun a' b' hab' m hm n hn => ?_)
        (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
        (fun c t ht => by rw [map_smul]; exact Submodule.smul_mem _ c ht) ht
      rw [Mod.boxAction_tmul, ← hab, ← hab', add_add_add_comm]
      exact Submodule.tmul_mem_tensorGrading (M.smul_mem hv hm) (N.smul_mem hw hn)
    map_mem := fun _ _ ht => PComplex.tensorDifferential_mem M.grading
      M.map_mem N.map_mem ht
    leibniz := fun (x : A.carrier ⊗[k] B.carrier) t => by
      show TensorProduct.map M.d LinearMap.id (Mod.boxAction M N x t) +
          TensorProduct.map LinearMap.id N.d (Mod.boxAction M N x t) =
        Mod.boxAction M N (TensorProduct.map A.d LinearMap.id x +
          TensorProduct.map LinearMap.id B.d x) t +
        Mod.boxAction M N x (TensorProduct.map M.d LinearMap.id t +
          TensorProduct.map LinearMap.id N.d t)
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply] at hx hy ⊢
        rw [add_add_add_comm, hx, hy]; abel
      | tmul a b =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht =>
          simp only [map_add] at hs ht ⊢
          rw [add_add_add_comm, hs, ht]; abel
        | tmul m n =>
          show _ = Mod.boxAction M N (A.d a ⊗ₜ[k] b + a ⊗ₜ[k] B.d b) (m ⊗ₜ[k] n) +
            Mod.boxAction M N (a ⊗ₜ[k] b) (M.d m ⊗ₜ[k] n + m ⊗ₜ[k] N.d n)
          simp only [map_add, LinearMap.add_apply, Mod.boxAction_tmul, TensorProduct.map_tmul,
            LinearMap.id_apply, M.leibniz, N.leibniz, TensorProduct.add_tmul,
            TensorProduct.tmul_add]
          abel
    pow_eq_zero := PComplex.tensorDerivation_pow Fact.out (CharP.cast_eq_zero k p)
      M.pow_eq_zero N.pow_eq_zero }

end PDG
