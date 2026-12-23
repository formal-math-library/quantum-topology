/-
Contracting the de Rham complex of commuting operators by one invertible operator.
-/
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# Contraction of the de Rham complex of commuting operators

A linear family `∇` of commuting operators on `M`, indexed by a module `V`, gives the complex of
alternating forms on `V` with values in `M` and differential
`(dω)(v₀, …, vₚ) = ∑ (-1) ^ i ∇ (vᵢ) (ω (v₀, …, v̂ᵢ, …, vₚ))`.  By Cartan's formula
`ι v ∘ d + d ∘ ι v = ∇ v`, so the complex is exact as soon as one `∇ v` is bijective.

## Main results

* `DeRhamContraction.differential_apply_vecCons`: Cartan's formula.
* `DeRhamContraction.exists_eq_differential`: a closed form of positive degree is exact.
* `DeRhamContraction.eq_zero_of_differential_eq_zero`: a closed form of degree zero vanishes.
-/

open AlternatingMap Fin

namespace DeRhamContraction

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]
  (nabla : V →ₗ[R] Module.End R M) {n : ℕ}

/-- The forms `v ↦ ∇ v ∘ ω`, linearly in `v`. -/
def act (ω : V [⋀^Fin n]→ₗ[R] M) : V →ₗ[R] V [⋀^Fin n]→ₗ[R] M where
  toFun v := (nabla v).compAlternatingMap ω
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp

@[simp]
theorem act_apply (ω : V [⋀^Fin n]→ₗ[R] M) (v : V) (w : Fin n → V) :
    act nabla ω v w = nabla v (ω w) := rfl

/-- The differential of a form. -/
abbrev differential (ω : V [⋀^Fin n]→ₗ[R] M) : V [⋀^Fin (n + 1)]→ₗ[R] M :=
  alternatizeUncurryFin (act nabla ω)

theorem differential_apply (ω : V [⋀^Fin n]→ₗ[R] M) (v : Fin (n + 1) → V) :
    differential nabla ω v = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • nabla (v i) (ω (removeNth i v)) :=
  alternatizeUncurryFin_apply _ _

/-- **Cartan's formula**, evaluated on a tuple. -/
theorem differential_apply_vecCons (ω : V [⋀^Fin (n + 1)]→ₗ[R] M) (v : V)
    (w : Fin (n + 1) → V) :
    differential nabla ω (Matrix.vecCons v w)
      = nabla v (ω w) - differential nabla (ω.curryLeft v) w := by
  rw [differential_apply, differential_apply, Fin.sum_univ_succ, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · simp
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : removeNth i.succ (Matrix.vecCons v w) = Matrix.vecCons v (removeNth i w) := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [removeNth_apply]
    · simp [removeNth_apply]
  simp only [Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Matrix.cons_val_succ, h]
  rfl

variable {nabla}

/-- A closed form of degree zero vanishes if some `∇ v` is injective. -/
theorem eq_zero_of_differential_eq_zero {v : V} (hv : Function.Injective (nabla v))
    {ω : V [⋀^Fin 0]→ₗ[R] M} (hω : differential nabla ω = 0) : ω = 0 := by
  ext w
  refine hv ?_
  have h := congrArg (fun η : V [⋀^Fin 1]→ₗ[R] M => η fun _ => v) hω
  rw [Subsingleton.elim w (removeNth 0 fun _ => v)]
  simpa [differential_apply] using h

/-- A closed form of positive degree is exact if the operators commute and some `∇ v` is
bijective. -/
theorem exists_eq_differential (hcomm : ∀ v w, Commute (nabla v) (nabla w)) {v : V}
    (hv : Function.Bijective (nabla v)) {ω : V [⋀^Fin (n + 1)]→ₗ[R] M}
    (hω : differential nabla ω = 0) :
    ∃ η : V [⋀^Fin n]→ₗ[R] M, differential nabla η = ω := by
  let e := LinearEquiv.ofBijective (nabla v) hv
  refine ⟨(e.symm : M →ₗ[R] M).compAlternatingMap (ω.curryLeft v), AlternatingMap.ext fun w => ?_⟩
  apply hv.1
  have hs : ∀ u m, nabla v (nabla u (e.symm m)) = nabla u m := fun u m => by
    conv_rhs => rw [← e.apply_symm_apply m]
    exact LinearMap.congr_fun (hcomm v u).eq _
  have h := differential_apply_vecCons nabla ω v w
  rw [hω, AlternatingMap.zero_apply, eq_comm, sub_eq_zero] at h
  rw [h, differential_apply, differential_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  exact congrArg _ (hs _ _)

end DeRhamContraction
