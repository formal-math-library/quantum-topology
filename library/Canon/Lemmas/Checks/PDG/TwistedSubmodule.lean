/-
The twisted restriction of a p-DG module as the multiples of an element.
-/
import Canon.Algebra.PDG.Restrict
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Twisting is passing to the multiples of an element

Let `z` be an element of `A` that commutes with the image of `φ : B → A` and has `∂ z = z c`. If `z`
acts injectively on a p-DG module `M` over `A`, then the restriction of `M` twisted by `c` is, up to
the degree of `z`, the part `z M` of the restriction of `M`, with the action, the grading and the
differential that it has there.
-/

open CategoryTheory

namespace Checks.TwistedSubmodule

universe u

/-- An injective map of graded modules that keeps degrees reflects them. -/
theorem mem_of_map_mem {R ι M N : Type*} [DecidableEq ι] [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : ι → Submodule R M} {Q : ι → Submodule R N}
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) {f : M →ₗ[R] N}
    (hf : Function.Injective f) (hPQ : ∀ i, ∀ x ∈ P i, f x ∈ Q i) {i : ι} {x : M}
    (hx : f x ∈ Q i) : x ∈ P i := by
  classical
  let := hP.chooseDecomposition
  let := hQ.chooseDecomposition
  have h : ∀ y j, (DirectSum.decompose Q (f y) j : N) = f (DirectSum.decompose P y j) := by
    intro y j
    induction y using DirectSum.Decomposition.inductionOn P with
    | zero => simp
    | @homogeneous l y =>
      rw [DirectSum.decompose_of_mem Q (hPQ l y y.2), DirectSum.decompose_coe,
        DirectSum.coe_of_apply, DirectSum.coe_of_apply]
      split_ifs <;> simp
    | add y z hy hz => simp [hy, hz]
  rw [← DirectSum.sum_support_decompose P x]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j = i
  · exact hj ▸ (DirectSum.decompose P x j).2
  · rw [show (DirectSum.decompose P x j : M) = 0 from hf (by
      rw [← h, DirectSum.decompose_of_mem_ne Q hx (Ne.symm hj), map_zero])]
    exact zero_mem _

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : PDG.Alg k p δ}
  {φ : PDG.AlgHom B A} {c : A.carrier}

/-- **Twisting is passing to the multiples of an element.** Let `z` have degree `t`, commute with
the image of `φ`, act injectively on `M` and satisfy `∂ z = z c`. Then multiplication by `z` maps
the twisted restriction of `M`, shifted by `t`, isomorphically to the part `z M` of the restriction
of `M`, with the action of `B`, the degrees and the differential of that module. -/
theorem exists_mul_hom (hc : PDG.IsTwist φ c) (h0 : PDG.IsTwist φ 0) (M : PDG.Mod A) {z : A.carrier}
    {t : ℤ} (hz : z ∈ A.grading t) (hφ : ∀ b, Commute z (φ.toNonUnitalAlgHom b))
    (hd : A.d z = z * c) (hinj : ∀ m : M.carrier, z • m = 0 → m = 0) :
    ∃ f : (M.twistedRestrict φ c hc).shift t ⟶ M.twistedRestrict φ 0 h0,
      (∀ m : M.carrier, (show M.carrier from f.toLinearMap m) = z • m) ∧
        Function.Injective f.toLinearMap ∧ ∀ i m,
          f.toLinearMap m ∈ (M.twistedRestrict φ 0 h0).grading i ↔
            m ∈ ((M.twistedRestrict φ c hc).shift t).grading i := by
  let g : M.carrier →ₗ[k] M.carrier := DistribSMul.toLinearMap k M.carrier z
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 hinj
  have hgm : ∀ i, ∀ m ∈ M.grading (i - t), g m ∈ M.grading i := fun i m hm => by
    have := M.smul_mem hz hm
    rwa [add_sub_cancel] at this
  refine ⟨{
    toLinearMap :=
      { toFun := fun m : M.carrier => (z • m : M.carrier)
        map_add' := fun (m n : M.carrier) => smul_add z m n
        map_smul' := fun b (m : M.carrier) => by
          show z • φ.toNonUnitalAlgHom b • m = φ.toNonUnitalAlgHom b • z • m
          rw [smul_smul, smul_smul, (hφ b).eq] }
    map_mem := hgm
    map_d := fun (m : M.carrier) => by
      show z • M.twistD c m = M.twistD 0 (z • m)
      rw [PDG.Mod.twistD_apply, PDG.Mod.twistD_apply, zero_smul, add_zero, M.leibniz, hd, smul_add,
        smul_smul, add_comm] }, fun _ => rfl, hg, fun i m => ⟨fun hm => ?_, hgm i m⟩⟩
  exact mem_of_map_mem ((M.twistedRestrict φ c hc).shift t).isInternal M.isInternal hg hgm hm

end Checks.TwistedSubmodule
