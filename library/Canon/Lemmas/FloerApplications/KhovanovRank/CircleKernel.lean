/-
Lemmas only: the preimage of the relations of deformed circles as a regular sequence.
-/
import Canon.Lemmas.Dowlin.RegularPairs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The kernel to the circles as a regular sequence

Let `φ : K[X_s : s ∈ σ] → K[X_a : a ∈ τ]` be a surjection sending variables to linear forms,
`i m` distinct variables of `τ` and `g m = X_(i m) ^ 2 + t m * X_(i m)`, where `t m` does not
involve any of the variables `i n`.  A basis `ell` of the linear forms killed by `φ`, followed by
lifts `Q` of the `g m`, spans the preimage of the ideal of the `g m`
(`FarFloer.KhovanovRank.comap_span_range_eq_span_append`) and is a regular sequence
(`FarFloer.KhovanovRank.mem_span_of_append_mul_mem`): each `g m` is monic in a variable that the
others do not involve.

## Main results

* `FarFloer.KhovanovRank.mem_span_of_monic_variable_mul_mem`: a quadratic monic in a new variable.
* `FarFloer.KhovanovRank.comap_span_range_eq_span_append`,
  `FarFloer.KhovanovRank.mem_span_of_append_mul_mem`.
-/

open MvPolynomial Dowlin

namespace FarFloer.KhovanovRank

variable {K : Type*} [Field K] {σ τ : Type*}

/-- `X v ^ 2 + u * X v` is regular modulo polynomials free of `v`, if `u` is free of `v`. -/
theorem mem_span_of_monic_variable_mul_mem {v : τ} {u : MvPolynomial τ K}
    {S : Set (MvPolynomial τ K)} (hu : u ∈ supported K {a | a ≠ v})
    (hS : S ⊆ supported K {a | a ≠ v}) {f : MvPolynomial τ K}
    (h : (X v ^ 2 + u * X v) * f ∈ Ideal.span S) : f ∈ Ideal.span S := by
  classical
  let ψ : MvPolynomial τ K ≃ₐ[K] Polynomial (MvPolynomial {a // a ≠ v} K) :=
    (renameEquiv K (Equiv.optionSubtypeNe v).symm).trans (optionEquivLeft K _)
  have hX : ψ (X v) = Polynomial.X := by
    simp [ψ, optionEquivLeft_X_none]
  have hC : ∀ p ∈ supported K {a | a ≠ v}, ψ p ∈ Set.range Polynomial.C := by
    rw [supported_eq_range_rename]
    rintro _ ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    induction q using MvPolynomial.induction_on with
    | C r => simp [ψ, optionEquivLeft_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p a hp =>
      simp only [map_mul, hp]
      simp [ψ, Equiv.optionSubtypeNe_symm_of_ne a.2, optionEquivLeft_X_some]
  obtain ⟨w, hw⟩ := hC u hu
  let I : Ideal (MvPolynomial {a // a ≠ v} K) := Ideal.span (Polynomial.C ⁻¹' (ψ '' S))
  have hI : (Ideal.span S).map ψ = RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk I)) := by
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker, Ideal.map_span, Ideal.map_span,
      Set.image_preimage_eq_of_subset (Set.image_subset_iff.2 fun p hp => hC p (hS hp))]
  have hf := Ideal.mem_map_of_mem ψ h
  rw [hI, RingHom.mem_ker, map_mul, map_mul, map_add, map_pow, map_mul, hX, ← hw,
    Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C] at hf
  have hm : ∀ z : MvPolynomial {a // a ≠ v} K ⧸ I,
      (Polynomial.X ^ 2 + Polynomial.C z * Polynomial.X).Monic := fun z =>
    Polynomial.monic_X_pow_add (Polynomial.degree_C_mul_X_le _ |>.trans_lt (by norm_num))
  have hker : ψ f ∈ (Ideal.span S).map ψ := by
    rw [hI, RingHom.mem_ker]
    exact (hm _).mul_right_eq_zero_iff.1 hf
  obtain ⟨x, hx, hxf⟩ := (Ideal.mem_map_of_equiv ψ _).1 hker
  rwa [← ψ.injective hxf]

variable [Finite σ] [Finite τ] (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
  (hφ : ∀ s, (φ (X s)).IsHomogeneous 1) (hsurj : Function.Surjective φ)
  {k l : ℕ} {ell : Fin k → MvPolynomial σ K}
  (hell : Submodule.span K (Set.range ell) = linearKernel φ)

omit [Finite σ] in
include hφ hsurj hell in
/-- The preimage of the ideal of some images is spanned by a basis of the linear forms killed
and the elements. -/
theorem comap_span_image_eq_span_union (S : Set (MvPolynomial σ K)) :
    (Ideal.span (φ '' S)).comap φ = Ideal.span (Set.range ell ∪ S) := by
  have := Fintype.ofFinite τ
  have hker : RingHom.ker φ = Ideal.span (Set.range ell) := by
    refine le_antisymm (fun f hf => ?_) (Ideal.span_le.2 ?_)
    · have h := mem_span_linearKernel φ hφ hsurj hf
      rwa [← hell, Ideal.span, Submodule.span_span_of_tower] at h
    · rintro _ ⟨j, rfl⟩
      exact (hell.le (Submodule.subset_span ⟨j, rfl⟩)).2
  rw [← Ideal.map_span, Ideal.comap_map_of_surjective' φ hsurj, hker, sup_comm, Ideal.span_union]

variable {i : Fin l → τ} {t : Fin l → MvPolynomial τ K} {Q : Fin l → MvPolynomial σ K}
  (hQ : ∀ m, φ (Q m) = X (i m) ^ 2 + t m * X (i m))

omit [Finite σ] in
include hφ hsurj hell hQ in
/-- **The preimage of the relations of the circles**: spanned by the linear forms killed and lifts
of the relations. -/
theorem comap_span_range_eq_span_append :
    (Ideal.span (Set.range fun m => X (i m) ^ 2 + t m * X (i m))).comap φ =
      Ideal.span (Set.range (Fin.append ell Q)) := by
  have h : (Set.range fun m => X (i m) ^ 2 + t m * X (i m)) = φ '' Set.range Q := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun m => (hQ m).symm)
  rw [h, comap_span_image_eq_span_union φ hφ hsurj hell]
  congr 1
  ext x
  constructor
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨Fin.castAdd l n, Fin.append_left ..⟩
    · exact ⟨Fin.natAdd k n, Fin.append_right ..⟩
  · rintro ⟨n, rfl⟩
    induction n using Fin.addCases <;> simp

include hφ hsurj hell hQ in
/-- **The preimage of the relations of the circles is spanned by a regular sequence**: independent
linear forms, then quadratics each monic in a variable free of the earlier ones. -/
theorem mem_span_of_append_mul_mem (hli : LinearIndependent K ell) (hi : Function.Injective i)
    (ht : ∀ m, t m ∈ supported K (Set.range i)ᶜ) {e : Fin (k + l)} {f : MvPolynomial σ K}
    (h : Fin.append ell Q e * f ∈ Ideal.span (Fin.append ell Q '' {j | j < e})) :
    f ∈ Ideal.span (Fin.append ell Q '' {j | j < e}) := by
  have := Fintype.ofFinite σ
  induction e using Fin.addCases with
  | left j =>
    have hset : Fin.append ell Q '' {m | m < Fin.castAdd l j} = ell '' {m | m < j} := by
      ext x
      constructor
      · rintro ⟨m, hm, rfl⟩
        induction m using Fin.addCases with
        | left n => exact ⟨n, hm, (Fin.append_left ..).symm⟩
        | right n => exact absurd (Fin.val_fin_lt.2 hm) (by simp; omega)
      · rintro ⟨n, hn, rfl⟩
        exact ⟨Fin.castAdd l n, hn, Fin.append_left ..⟩
    rw [hset, Fin.append_left] at h
    rw [hset]
    have hmem : ∀ n, ell n ∈ homogeneousSubmodule σ K 1 := fun n =>
      (hell.le (Submodule.subset_span ⟨n, rfl⟩)).1
    have e' : Ideal.span (ell '' {m | m < j}) =
        Ideal.span (Submodule.span K (ell '' {m | m < j}) : Set (MvPolynomial σ K)) :=
      (Submodule.span_span_of_tower K (MvPolynomial σ K) _).symm
    rw [e'] at h ⊢
    exact mem_span_of_linear_mul_mem (Submodule.span_le.2 (by rintro _ ⟨n, -, rfl⟩; exact hmem n))
      (hmem j) (hli.notMem_span_image (lt_irrefl j)) h
  | right m =>
    have hset : Fin.append ell Q '' {n | n < Fin.natAdd k m} =
        Set.range ell ∪ Q '' {n | n < m} := by
      ext x
      constructor
      · rintro ⟨n, hn, rfl⟩
        induction n using Fin.addCases with
        | left n => exact Or.inl ⟨n, (Fin.append_left ..).symm⟩
        | right n => exact Or.inr ⟨n, (Fin.natAdd_lt_natAdd_iff k).1 hn, (Fin.append_right ..).symm⟩
      · rintro (⟨n, rfl⟩ | ⟨n, hn, rfl⟩)
        · exact ⟨Fin.castAdd l n, Fin.val_fin_lt.1 (by simp; omega), Fin.append_left ..⟩
        · exact ⟨Fin.natAdd k n, (Fin.natAdd_lt_natAdd_iff k).2 hn, Fin.append_right ..⟩
    rw [hset, Fin.append_right, ← comap_span_image_eq_span_union φ hφ hsurj hell,
      Ideal.mem_comap, map_mul, hQ] at h
    rw [hset, ← comap_span_image_eq_span_union φ hφ hsurj hell, Ideal.mem_comap]
    have hfree : ∀ n, t n ∈ supported K {a | a ≠ i m} := fun n =>
      supported_mono (by intro a ha hv; exact ha ⟨m, hv.symm⟩) (ht n)
    refine mem_span_of_monic_variable_mul_mem (hfree m) ?_ h
    rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    have hX : X (i n) ∈ supported K {a | a ≠ i m} :=
      X_mem_supported.2 fun hv => (ne_of_lt hn) (hi hv)
    rw [SetLike.mem_coe, hQ]
    exact add_mem (pow_mem hX 2) (mul_mem (hfree n) hX)

end FarFloer.KhovanovRank
