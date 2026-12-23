import Canon.RingTheory.Coalgebra.Smooth
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Symmetric tensors on finitely generated projective modules

The symmetric tensors on a free module of finite rank are free of finite rank: their coordinates are
the functions on the words in a basis that do not depend on the order of the letters. So the
symmetric tensors on a finitely generated projective module are finitely generated and projective.

## Main results

* `ComplementaryLemmas.SmoothCoalgebra.finite_projective_symmetricTensors`
-/

universe u v

open TensorProduct PiTensorProduct

noncomputable section

namespace ComplementaryLemmas.SmoothCoalgebra

variable {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}

theorem mem_symmetricTensors_iff {x : ⨂[R]^n M} : x ∈ TensorPower.symmetricTensors R n M ↔
    ∀ σ : Equiv.Perm (Fin n), reindex R (fun _ => M) σ x = x := by
  simp [TensorPower.symmetricTensors, Submodule.mem_iInf, LinearMap.mem_eqLocus]

section Free

variable {ι : Type*} (b : Module.Basis ι R M)

/-- Permuting the factors of a tensor permutes the letters of the words that index its
coordinates. -/
theorem repr_reindex (x : ⨂[R]^n M) (σ : Equiv.Perm (Fin n)) (w : Fin n → ι) :
    (Basis.piTensorProduct fun _ : Fin n => b).repr (reindex R (fun _ => M) σ x) w =
      (Basis.piTensorProduct fun _ : Fin n => b).repr x (w ∘ σ) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    have h := congrArg (fun y => (Basis.piTensorProduct fun _ : Fin n => b).repr y w)
      (reindex_tprod (R := R) (s := fun _ : Fin n => M) σ f)
    rw [map_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
    refine congrArg (r • ·) (h.trans ?_)
    rw [Basis.piTensorProduct_repr_tprod_apply, Basis.piTensorProduct_repr_tprod_apply]
    exact Fintype.prod_equiv σ.symm _ _ fun i => by simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

variable (n ι) in
/-- Two words have the same letters. -/
def wordSetoid : Setoid (Fin n → ι) where
  r w w' := ∃ σ : Equiv.Perm (Fin n), w ∘ σ = w'
  iseqv := ⟨fun w => ⟨1, rfl⟩, fun ⟨σ, h⟩ => ⟨σ⁻¹, by simp [← h, Function.comp_assoc]⟩,
    fun ⟨σ, h⟩ ⟨τ, h'⟩ => ⟨σ * τ, by rw [← h', ← h]; rfl⟩⟩

include b in
/-- The symmetric tensors on a free module are the functions on the words up to the order of the
letters. -/
theorem nonempty_linearEquiv [Finite ι] :
    Nonempty (TensorPower.symmetricTensors R n M ≃ₗ[R] (Quotient (wordSetoid n ι) → R)) := by
  let B := Basis.piTensorProduct fun _ : Fin n => b
  let f : TensorPower.symmetricTensors R n M →ₗ[R] (Fin n → ι) → R :=
    B.equivFun.toLinearMap ∘ₗ Submodule.subtype _
  let g := LinearMap.funLeft R R (Quotient.mk (wordSetoid n ι))
  have hf : Function.Injective f := B.equivFun.injective.comp Subtype.val_injective
  have hg : Function.Injective g := LinearMap.funLeft_injective_of_surjective _ _ _
    Quotient.mk_surjective
  have h : LinearMap.range f = LinearMap.range g := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨Quotient.lift (f x) ?_, rfl⟩
      rintro w _ ⟨σ, rfl⟩
      exact (congrArg (fun y => B.repr y w) (mem_symmetricTensors_iff.1 x.2 σ)).symm.trans
        (repr_reindex b x.1 σ w)
    · rintro _ ⟨c, rfl⟩
      refine ⟨⟨B.equivFun.symm (g c), mem_symmetricTensors_iff.2 fun σ => ?_⟩,
        B.equivFun.apply_symm_apply _⟩
      refine B.equivFun.injective (funext fun w => (repr_reindex b _ σ w).trans ?_)
      change B.equivFun (B.equivFun.symm (g c)) (w ∘ σ) = B.equivFun (B.equivFun.symm (g c)) w
      rw [B.equivFun.apply_symm_apply]
      exact congrArg c (Quotient.sound (s := wordSetoid n ι) (a := w) ⟨σ, rfl⟩).symm
  exact ⟨(LinearEquiv.ofInjective f hf).trans ((LinearEquiv.ofEq _ _ h).trans
    (LinearEquiv.ofInjective g hg).symm)⟩

end Free

/-- A linear map takes symmetric tensors to symmetric tensors. -/
theorem map_mem_symmetricTensors {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    {x : ⨂[R]^n M} (hx : x ∈ TensorPower.symmetricTensors R n M) :
    PiTensorProduct.map (fun _ : Fin n => f) x ∈ TensorPower.symmetricTensors R n N :=
  mem_symmetricTensors_iff.2 fun σ => (map_reindex (fun _ : Fin n => f) σ x).symm.trans
    (congrArg _ (mem_symmetricTensors_iff.1 hx σ))

variable (R M n) in
/-- The symmetric tensors on a finitely generated projective module are finitely generated and
projective. -/
theorem finite_projective_symmetricTensors [Module.Finite R M] [Module.Projective R M] :
    Module.Finite R (TensorPower.symmetricTensors R n M) ∧
      Module.Projective R (TensorPower.symmetricTensors R n M) := by
  obtain ⟨m, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  obtain ⟨e⟩ := nonempty_linearEquiv (n := n) (Pi.basisFun R (Fin m))
  have := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have := Module.Projective.of_equiv e.symm
  let F : TensorPower.symmetricTensors R n (Fin m → R) →ₗ[R] TensorPower.symmetricTensors R n M :=
    (PiTensorProduct.map fun _ => f).restrict fun _ => map_mem_symmetricTensors f
  let G : TensorPower.symmetricTensors R n M →ₗ[R] TensorPower.symmetricTensors R n (Fin m → R) :=
    (PiTensorProduct.map fun _ => g).restrict fun _ => map_mem_symmetricTensors g
  have h : F ∘ₗ G = LinearMap.id := LinearMap.ext fun x => Subtype.ext <| by
    have h := LinearMap.congr_fun
      (PiTensorProduct.map_comp (fun _ : Fin n => f) fun _ : Fin n => g) (x : ⨂[R]^n M)
    rw [hfg, PiTensorProduct.map_id] at h
    exact h.symm
  exact ⟨.of_surjective F fun x => ⟨G x, LinearMap.congr_fun h x⟩, .of_split G F h⟩

end ComplementaryLemmas.SmoothCoalgebra
