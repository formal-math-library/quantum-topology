/-
Tests of subspaces with a pre-inner product.
-/
import Canon.FiniteGauge.HermitianSpace
import Canon.FurtherTheory.PreInnerProductSubspace

/-!
# Tests of subspaces with a pre-inner product

In a complex inner product space every subspace is one, and a subspace whose form is definite is a
Hermitian space. An indefinite form of the plane is a pre-inner product on one axis, but not on the
plane. The product of the values at a point is a form on functions, which is definite on a line of
functions that do not vanish there.
-/

namespace FurtherTheory.PreInnerProductSubspaceSanity

open scoped ComplexConjugate

variable {V : Type}

/-- In a complex inner product space every subspace has the inner product of the space, in exactly
one way. -/
theorem existsUnique_of_innerProductSpace [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (W : Submodule ℂ V) :
    ∃! L : PreInnerProductSubspace V, L.toSubmodule = W ∧
      ∀ ρ σ : L.toSubmodule, L.core.inner ρ σ = inner ℂ (ρ : V) σ :=
  ⟨{ toSubmodule := W
     core :=
      { inner := fun ρ σ => inner ℂ (ρ : V) σ
        conj_inner_symm := fun _ _ => inner_conj_symm _ _
        re_inner_nonneg := fun _ => inner_self_nonneg
        add_left := fun _ _ _ => inner_add_left _ _ _
        smul_left := fun _ _ _ => inner_smul_left _ _ _ }
     inner_eq := fun _ _ => rfl }, ⟨rfl, fun _ _ => rfl⟩,
    fun _ h => SetLike.coe_injective (congrArg ((↑) : Submodule ℂ V → Set V) h.1)⟩

variable [AddCommGroup V] [Module ℂ V]

/-- For any form on `V` a subspace is one exactly if the form is conjugate symmetric, positive
semidefinite, additive and conjugate homogeneous on it. -/
theorem exists_toSubmodule_eq_iff [Inner ℂ V] (W : Submodule ℂ V) :
    (∃ L : PreInnerProductSubspace V, L.toSubmodule = W) ↔
      (∀ u ∈ W, ∀ v ∈ W, conj (inner ℂ v u) = inner ℂ u v) ∧
      (∀ u ∈ W, 0 ≤ (inner ℂ u u).re) ∧
      (∀ u ∈ W, ∀ v ∈ W, ∀ w ∈ W, inner ℂ (u + v) w = inner ℂ u w + inner ℂ v w) ∧
      ∀ u ∈ W, ∀ v ∈ W, ∀ c : ℂ, inner ℂ (c • u) v = conj c * inner ℂ u v := by
  constructor
  · rintro ⟨L, rfl⟩
    refine ⟨fun u hu v hv => ?_, fun u hu => ?_, fun u hu v hv w hw => ?_, fun u hu v hv c => ?_⟩
    · exact (congrArg conj (L.inner_eq ⟨v, hv⟩ ⟨u, hu⟩)).symm.trans
        ((L.core.conj_inner_symm ⟨u, hu⟩ ⟨v, hv⟩).trans (L.inner_eq ⟨u, hu⟩ ⟨v, hv⟩))
    · have := L.core.re_inner_nonneg ⟨u, hu⟩
      rwa [L.inner_eq] at this
    · have := L.core.add_left ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
      rwa [L.inner_eq, L.inner_eq, L.inner_eq] at this
    · have := L.core.smul_left ⟨u, hu⟩ ⟨v, hv⟩ c
      rwa [L.inner_eq, L.inner_eq] at this
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨{ toSubmodule := W
             core :=
              { inner := fun u v => inner ℂ (u : V) v
                conj_inner_symm := fun u v => h₁ u u.2 v v.2
                re_inner_nonneg := fun u => h₂ u u.2
                add_left := fun u v w => h₃ u u.2 v v.2 w w.2
                smul_left := fun u v c => h₄ u u.2 v v.2 c }
             inner_eq := fun _ _ => rfl }, rfl⟩

/-- A subspace whose form is definite is a Hermitian space with the same inner product. -/
theorem exists_hermitianSpace [Inner ℂ V] (L : PreInnerProductSubspace V)
    (h : ∀ σ : L, inner ℂ σ σ = 0 → σ = 0) :
    ∃ (W : FiniteGauge.HermitianSpace.{0}) (e : L ≃ₗ[ℂ] W),
      ∀ ρ σ : L, inner ℂ (e ρ) (e σ) = inner ℂ ρ σ :=
  let c : InnerProductSpace.Core ℂ L.toSubmodule := { L.core with definite := h }
  ⟨@FiniteGauge.HermitianSpace.mk L.toSubmodule c.toNormedAddCommGroup
    (InnerProductSpace.ofCore c.toCore), LinearEquiv.refl ℂ _, fun _ _ => rfl⟩

/-- The inner product is that of the space, and the Cauchy–Schwarz inequality holds. -/
theorem norm_inner_mul_norm_inner_le [Inner ℂ V] (L : PreInnerProductSubspace V) (ρ σ : L) :
    inner ℂ ρ σ = inner ℂ (ρ : V) σ ∧
      ‖inner ℂ ρ σ‖ * ‖inner ℂ σ ρ‖ ≤ (inner ℂ ρ ρ).re * (inner ℂ σ σ).re :=
  ⟨L.inner_eq ρ σ, letI := L.core; InnerProductSpace.Core.inner_mul_inner_self_le (F := L.toSubmodule) ρ σ⟩

/-- A pre-inner product need not be definite: with the form `conj (x₀) y₀`, which vanishes on the
second axis, the whole plane is one. -/
theorem exists_toSubmodule_eq_top_of_degenerate [Inner ℂ (Fin 2 → ℂ)]
    (h : ∀ x y : Fin 2 → ℂ, inner ℂ x y = conj (x 0) * y 0) :
    ∃ L : PreInnerProductSubspace (Fin 2 → ℂ), L.toSubmodule = ⊤ := by
  refine (exists_toSubmodule_eq_iff _).2 ⟨fun u _ v _ => ?_, fun u _ => ?_, fun u _ v _ w _ => ?_,
    fun u _ v _ c => ?_⟩
  · rw [h, h, map_mul, Complex.conj_conj, mul_comm]
  · rw [h, ← Complex.normSq_eq_conj_mul_self]
    exact Complex.normSq_nonneg _
  · simp [h, add_mul]
  · simp [h, mul_assoc]

section Plane

/-- The indefinite form `conj (x₀) y₀ - conj (x₁) y₁` of the plane. -/
local instance indefiniteForm : Inner ℂ (Fin 2 → ℂ) :=
  ⟨fun x y => conj (x 0) * y 0 - conj (x 1) * y 1⟩

/-- An indefinite form of the plane is a pre-inner product on the first axis, but neither on the
second axis nor on the plane. -/
theorem indefinite_plane :
    (∃ L : PreInnerProductSubspace (Fin 2 → ℂ), L.toSubmodule = ℂ ∙ ![1, 0]) ∧
      ∀ L : PreInnerProductSubspace (Fin 2 → ℂ), ![0, 1] ∉ L.toSubmodule := by
  refine ⟨(exists_toSubmodule_eq_iff _).2 ⟨?_, ?_, ?_, ?_⟩, fun L h => ?_⟩
  · simp only [Submodule.mem_span_singleton]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    simp [inner, mul_comm]
  · simp only [Submodule.mem_span_singleton]
    rintro _ ⟨a, rfl⟩
    simp only [inner]
    simpa [← Complex.normSq_eq_conj_mul_self] using Complex.normSq_nonneg a
  · simp only [Submodule.mem_span_singleton]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    simp [inner, add_mul]
  · simp only [Submodule.mem_span_singleton]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ c
    simp [inner, mul_assoc]
  · have := L.core.re_inner_nonneg ⟨_, h⟩
    rw [L.inner_eq] at this
    simp only [inner] at this
    norm_num at this

end Plane

/-- The form of a linear functional `e` is a pre-inner product on every subspace. It is definite
exactly on the subspaces that meet the kernel of `e` in zero alone, so a pre-inner product need not
be definite. -/
theorem definite_ofFunctional_iff (W : Submodule ℂ V) (e : V →ₗ[ℂ] ℂ) :
    letI := PreInnerProductSubspace.formOf e
    (PreInnerProductSubspace.ofFunctional W e).toSubmodule = W ∧
      ((∀ v ∈ W, inner ℂ v v = 0 → v = 0) ↔ ∀ v ∈ W, e v = 0 → v = 0) := by
  refine ⟨rfl, forall₂_congr fun v _ => imp_congr_left ?_⟩
  show conj (e v) * e v = 0 ↔ e v = 0
  simp

end FurtherTheory.PreInnerProductSubspaceSanity
