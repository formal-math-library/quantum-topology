/-
The semisimple part of an endomorphism that is a union of generalised eigenspaces.
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.DirectSum.Module

/-!
# Semisimple parts

An endomorphism `f` of a vector space whose generalised eigenspaces span the space has a
semisimple part `S`, the scalar `μ` on the generalised `μ`-eigenspace.  It commutes with every
map that intertwines, and the semisimple part of a derivation is a derivation.

## Main results

* `Module.End.semisimplePart`, `Module.End.semisimplePart_apply`.
* `Module.End.semisimplePart_intertwine`, `Module.End.semisimplePart_leibniz`.
* `Module.End.isNilpotent_sub_semisimplePart_of_finite`.
-/

noncomputable section

namespace Module.End

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The generalised eigenspaces form an internal direct sum when they span. -/
theorem isInternal_maxGenEigenspace (f : End k V) (hf : ⨆ μ, f.maxGenEigenspace μ = ⊤)
    [DecidableEq k] : DirectSum.IsInternal f.maxGenEigenspace :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.independent_maxGenEigenspace hf

open Classical in
/-- The semisimple part of an endomorphism with spanning generalised eigenspaces: the scalar `μ`
on the generalised eigenspace of `μ`. -/
def semisimplePart (f : End k V) (hf : ⨆ μ, f.maxGenEigenspace μ = ⊤) : End k V :=
  DirectSum.toModule k k V (fun μ ↦ μ • (f.maxGenEigenspace μ).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap f.maxGenEigenspace)
      (isInternal_maxGenEigenspace f hf)).symm.toLinearMap

/-- The semisimple part is the scalar `μ` on the generalised `μ`-eigenspace. -/
theorem semisimplePart_apply (f : End k V) (hf : ⨆ μ, f.maxGenEigenspace μ = ⊤) {μ : k} {v : V}
    (hv : v ∈ f.maxGenEigenspace μ) : semisimplePart f hf v = μ • v := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap f.maxGenEigenspace)
    (isInternal_maxGenEigenspace f hf)
  have h : e.symm v = DirectSum.lof k k (fun μ ↦ f.maxGenEigenspace μ) μ ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of f.maxGenEigenspace μ ⟨v, hv⟩).symm
  simp only [semisimplePart, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h, DirectSum.toModule_lof]
  simp

/-- Two linear maps that agree on every generalised eigenspace agree. -/
theorem ext_maxGenEigenspace {f : End k V} (hf : ⨆ μ, f.maxGenEigenspace μ = ⊤)
    {a b : V →ₗ[k] W} (h : ∀ μ, ∀ v ∈ f.maxGenEigenspace μ, a v = b v) : a = b := by
  refine LinearMap.ext fun v ↦ ?_
  have hv : v ∈ ⨆ μ, f.maxGenEigenspace μ := hf ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem μ x hx => exact h μ x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- An intertwining map sends generalised eigenvectors to generalised eigenvectors. -/
theorem intertwine_mem_maxGenEigenspace {f : End k V} {g : End k W} {L : V →ₗ[k] W}
    (h : ∀ v, L (f v) = g (L v)) {μ : k} {v : V} (hv : v ∈ f.maxGenEigenspace μ) :
    L v ∈ g.maxGenEigenspace μ := by
  rw [mem_maxGenEigenspace] at hv ⊢
  obtain ⟨n, hn⟩ := hv
  refine ⟨n, ?_⟩
  have : ∀ n v, L (((f - μ • (1 : End k V)) ^ n) v) = ((g - μ • (1 : End k W)) ^ n) (L v) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro v
      rw [pow_succ', pow_succ', mul_apply, mul_apply, ← ih]
      simp [h]
  rw [← this, hn, map_zero]

/-- Intertwining maps intertwine the semisimple parts. -/
theorem semisimplePart_intertwine {f : End k V} {g : End k W}
    (hf : ⨆ μ, f.maxGenEigenspace μ = ⊤) (hg : ⨆ μ, g.maxGenEigenspace μ = ⊤) (L : V →ₗ[k] W)
    (h : ∀ v, L (f v) = g (L v)) (v : V) :
    L (semisimplePart f hf v) = semisimplePart g hg (L v) := by
  refine LinearMap.congr_fun (ext_maxGenEigenspace hf (a := L ∘ₗ semisimplePart f hf)
    (b := semisimplePart g hg ∘ₗ L) fun μ x hx ↦ ?_) v
  simp only [LinearMap.comp_apply]
  rw [semisimplePart_apply f hf hx, map_smul,
    semisimplePart_apply g hg (intertwine_mem_maxGenEigenspace h hx)]

/-- On a finite-dimensional space the difference with the semisimple part is nilpotent. -/
theorem isNilpotent_sub_semisimplePart_of_finite [FiniteDimensional k V] (f : End k V)
    (hf : ⨆ μ, f.maxGenEigenspace μ = ⊤) : IsNilpotent (f - semisimplePart f hf) := by
  refine ⟨Module.finrank k V, ext_maxGenEigenspace hf fun μ v hv ↦ ?_⟩
  have key : ∀ n, ∀ x ∈ f.maxGenEigenspace μ,
      ((f - semisimplePart f hf) ^ n) x = ((f - μ • (1 : End k V)) ^ n) x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      have h1 : (f - semisimplePart f hf) x = (f - μ • (1 : End k V)) x := by
        simp [semisimplePart_apply f hf hx]
      rw [pow_succ, pow_succ, mul_apply, mul_apply, h1]
      exact ih _ (intertwine_mem_maxGenEigenspace (L := f - μ • (1 : End k V))
        (fun y ↦ by simp) hx)
  rw [key _ v hv, LinearMap.zero_apply]
  rw [maxGenEigenspace_eq_genEigenspace_finrank, mem_genEigenspace_nat, LinearMap.mem_ker] at hv
  exact hv

end Module.End

namespace Derivation

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] (D : Derivation k A A)

/-- Products of generalised eigenvectors of a derivation are generalised eigenvectors for the sum
of the eigenvalues. -/
theorem mul_mem_maxGenEigenspace {a b : k} {x y : A}
    (hx : x ∈ Module.End.maxGenEigenspace (D : A →ₗ[k] A) a)
    (hy : y ∈ Module.End.maxGenEigenspace (D : A →ₗ[k] A) b) :
    x * y ∈ Module.End.maxGenEigenspace (D : A →ₗ[k] A) (a + b) := by
  rw [Module.End.mem_maxGenEigenspace] at hx hy ⊢
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  refine ⟨m + n, ?_⟩
  set fa := (D : A →ₗ[k] A) - a • (1 : Module.End k A) with hfa
  set fb := (D : A →ₗ[k] A) - b • (1 : Module.End k A) with hfb
  set fc := (D : A →ₗ[k] A) - (a + b) • (1 : Module.End k A) with hfc
  have hrule : ∀ u v, fc (u * v) = fa u * v + u * fb v := fun u v ↦ by
    simp only [hfa, hfb, hfc, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      Derivation.coeFn_coe, D.leibniz, smul_eq_mul]
    simp only [Algebra.smul_def, map_add]
    ring
  have key : ∀ N m n u v, m + n ≤ N + 1 → (fa ^ m) u = 0 → (fb ^ n) v = 0 →
      (fc ^ N) (u * v) = 0 := by
    intro N
    induction N with
    | zero =>
      intro m n u v hN hu hv
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp_all
      · obtain rfl : n = 0 := by omega
        simp_all
    | succ N ih =>
      intro m n u v hN hu hv
      rw [pow_succ, Module.End.mul_apply, hrule, map_add]
      rcases m with _ | m
      · simp_all
      rcases n with _ | n
      · simp_all
      rw [pow_succ, Module.End.mul_apply] at hu hv
      rw [ih m (n + 1) _ _ (by omega) hu (by rw [pow_succ, Module.End.mul_apply]; exact hv),
        ih (m + 1) n _ _ (by omega) (by rw [pow_succ, Module.End.mul_apply]; exact hu) hv,
        add_zero]
  exact key (m + n) m n x y (by omega) hm hn

/-- The semisimple part of a derivation satisfies the Leibniz rule. -/
theorem semisimplePart_leibniz (hD : ⨆ μ, Module.End.maxGenEigenspace (D : A →ₗ[k] A) μ = ⊤)
    (x y : A) :
    Module.End.semisimplePart (D : A →ₗ[k] A) hD (x * y) =
      x * Module.End.semisimplePart (D : A →ₗ[k] A) hD y +
        y * Module.End.semisimplePart (D : A →ₗ[k] A) hD x := by
  set S := Module.End.semisimplePart (D : A →ₗ[k] A) hD
  suffices h : (S ∘ₗ LinearMap.mulRight k y) =
      LinearMap.mulRight k (S y) + LinearMap.mulLeft k y ∘ₗ S by
    have := LinearMap.congr_fun h x
    simpa using this
  refine Module.End.ext_maxGenEigenspace hD fun a u hu ↦ ?_
  suffices h : (S ∘ₗ LinearMap.mulLeft k u) =
      LinearMap.mulLeft k u ∘ₗ S + LinearMap.mulRight k (S u) by
    have := LinearMap.congr_fun h y
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
      LinearMap.mulRight_apply] at this ⊢
    exact this
  refine Module.End.ext_maxGenEigenspace hD fun b v hv ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
    LinearMap.mulRight_apply, S]
  rw [Module.End.semisimplePart_apply _ hD (mul_mem_maxGenEigenspace D hu hv),
    Module.End.semisimplePart_apply _ hD hu, Module.End.semisimplePart_apply _ hD hv]
  simp only [Algebra.smul_def, map_add]
  ring

end Derivation
