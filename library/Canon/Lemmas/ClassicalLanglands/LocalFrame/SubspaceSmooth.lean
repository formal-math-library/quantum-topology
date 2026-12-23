/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Adapted
import Mathlib.RingTheory.Smooth.Basic

/-!
# Coordinate subspaces are smooth

In a smooth algebra the functions that cut out a coordinate subspace have independent
differentials, so their classes split off the differentials and the subspace is smooth.

## Main results

* `DerivedGeometry.CoordinateSystem.smooth_quotient_subspaceIdeal`
-/

noncomputable section

universe u

open KaehlerDifferential
open scoped TensorProduct

namespace DerivedGeometry.CoordinateSystem

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] [Algebra.Smooth k B]
  {ι κ : Type*} (c : CoordinateSystem k B (ι ⊕ κ))

/-- The functions on a coordinate subspace of a smooth algebra are formally smooth. -/
theorem formallySmooth_quotient_subspaceIdeal :
    Algebra.FormallySmooth k (B ⧸ c.subspaceIdeal) := by
  classical
  refine (Algebra.FormallySmooth.iff_split_injection (R := k) (P := B)
    (A := B ⧸ c.subspaceIdeal) Ideal.Quotient.mk_surjective).2 ?_
  let K := RingHom.ker (algebraMap B (B ⧸ c.subspaceIdeal))
  have hK : K = c.subspaceIdeal := Ideal.mk_ker
  have hmem (j : κ) : c.coord (.inr j) ∈ K := hK.ge (Ideal.subset_span ⟨j, rfl⟩)
  let f : Ω[B⁄k] →ₗ[B] K.Cotangent :=
    c.basis.constr B (Sum.elim 0 fun j => K.toCotangent ⟨_, hmem j⟩)
  have hf : ∀ b ∈ c.subspaceIdeal, b • f = 0 := fun b hb => LinearMap.ext fun w => by
    obtain ⟨⟨y, hy⟩, hw⟩ := K.toCotangent_surjective (f w)
    rw [LinearMap.smul_apply, LinearMap.zero_apply, ← hw, ← map_smul, Ideal.toCotangent_eq_zero]
    exact pow_two K ▸ Ideal.mul_mem_mul (hK.ge hb) hy
  let σ : (B ⧸ c.subspaceIdeal) ⊗[B] Ω[B⁄k] →ₗ[B] K.Cotangent :=
    TensorProduct.lift (Submodule.liftQ _ (LinearMap.toSpanSingleton B _ f) fun b hb =>
      LinearMap.mem_ker.2 (hf b hb))
  have hσ (w : Ω[B⁄k]) : σ (1 ⊗ₜ w) = f w := one_smul B (f w)
  refine ⟨σ, LinearMap.ext fun z => ?_⟩
  obtain ⟨⟨y, hy⟩, rfl⟩ := K.toCotangent_surjective z
  rw [LinearMap.comp_apply, kerCotangentToTensor_toCotangent, hσ, LinearMap.id_apply]
  suffices h : ∀ y ∈ c.subspaceIdeal, ∀ hy : y ∈ K,
      f (D k B y) = K.toCotangent ⟨y, hy⟩ from
    h y (hK.le hy) hy
  intro y hy'
  induction hy' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    intro h
    rw [← c.basis_apply, Module.Basis.constr_basis]
    rfl
  | zero => intro h; rw [map_zero, map_zero]; exact (map_zero K.toCotangent).symm
  | add a b ha hb iha ihb =>
    intro h
    rw [map_add, map_add, iha (hK.ge ha), ihb (hK.ge hb), ← map_add]
    rfl
  | smul a x hx ih =>
    intro h
    have hzero : x • f (D k B a) = 0 := LinearMap.congr_fun (hf x hx) _
    have e : f (D k B (a • x)) = a • K.toCotangent ⟨x, hK.ge hx⟩ := by
      rw [smul_eq_mul, Derivation.leibniz, map_add, map_smul, map_smul, hzero, add_zero,
        ih (hK.ge hx)]
    rw [e, ← map_smul]
    rfl

/-- The functions on a coordinate subspace of a smooth algebra are smooth. -/
theorem smooth_quotient_subspaceIdeal [Finite κ] :
    Algebra.Smooth k (B ⧸ c.subspaceIdeal) where
  formallySmooth := c.formallySmooth_quotient_subspaceIdeal
  finitePresentation :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))

end DerivedGeometry.CoordinateSystem
