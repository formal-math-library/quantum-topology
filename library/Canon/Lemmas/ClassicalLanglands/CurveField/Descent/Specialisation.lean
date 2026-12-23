/-
Solutions of finite polynomial systems specialise to an algebraically closed field of definition.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Nullstellensatz

/-!
# Specialisation of finite systems of equations

Let `k` be an extension of an algebraically closed field `k₀`.  Finitely many elements of `k`
generate a `k₀`-algebra that maps to `k₀`, with any finitely many prescribed nonzero elements
kept nonzero.  So a solution in `k` of finitely many equations over `k₀` gives one in `k₀` that
keeps given inequations and keeps given auxiliary systems in further unknowns without solution.

## Main results

* `CurveField.Descent.exists_algHom_ne_zero`: the map to `k₀`.
* `CurveField.Descent.exists_specialisation`: the specialised solution.
-/

open MvPolynomial

namespace CurveField.Descent

variable (k₀ : Type*) [Field k₀] [IsAlgClosed k₀] {k : Type*} [Field k] [Algebra k₀ k]

/-- A finitely generated subalgebra of an extension of an algebraically closed field has a point
at which finitely many given nonzero elements do not vanish. -/
theorem exists_algHom_ne_zero (S T : Finset k) (hT : ∀ a ∈ T, a ≠ 0) :
    ∃ (A : Subalgebra k₀ k) (φ : A →ₐ[k₀] k₀),
      (∀ a ∈ S, a ∈ A) ∧ ∀ a : A, (a : k) ∈ T → φ a ≠ 0 := by
  classical
  set A := Algebra.adjoin k₀ (↑(S ∪ T ∪ T.image (·⁻¹)) : Set k) with hA
  have hfin : Algebra.FiniteType k₀ A :=
    A.fg_iff_finiteType.1 (Subalgebra.fg_adjoin_finset _)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k₀ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k₀ (A ⧸ m)
  let e : k₀ ≃ₐ[k₀] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k₀ (A ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨A, e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k₀ m),
    fun a ha => Algebra.subset_adjoin (by simp [ha]), fun a ha h0 => ?_⟩
  have hinv : (a : k)⁻¹ ∈ A := Algebra.subset_adjoin (by
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
    exact Or.inr ⟨_, ha, rfl⟩)
  have hmul : a * ⟨(a : k)⁻¹, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ (hT _ ha))
  have h1 := congrArg (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k₀ m)) hmul
  rw [map_mul, h0, zero_mul, map_one] at h1
  exact zero_ne_one h1

variable {k₀}

omit [IsAlgClosed k₀] in
/-- Evaluation commutes with a map of algebras out of a subalgebra. -/
theorem aeval_comp_algHom {σ : Type*} {A : Subalgebra k₀ k} (φ : A →ₐ[k₀] k₀) (x : σ → A)
    (p : MvPolynomial σ k₀) :
    aeval (fun s => φ (x s)) p = φ (aeval x p) ∧
      ((aeval x p : A) : k) = aeval (fun s => (x s : k)) p := by
  refine ⟨?_, ?_⟩
  · rw [← AlgHom.comp_apply, comp_aeval]
  · rw [← Subalgebra.val_apply, ← AlgHom.comp_apply, comp_aeval]
    rfl

variable [IsAlgClosed k]

/-- **Specialisation.**  A solution in `k` of the equations `eqns` that satisfies the inequations
`ineqns`, and at which none of finitely many auxiliary systems in the unknowns `τ` has a solution
in `k`, gives a solution in `k₀` with the same properties over `k₀`. -/
theorem exists_specialisation {σ τ ι : Type*} [Finite σ] [Finite τ] [Finite ι]
    (eqns : Set (MvPolynomial σ k₀)) (ineqns : Finset (MvPolynomial σ k₀))
    (aux : ι → Finset (MvPolynomial (σ ⊕ τ) k₀)) (x : σ → k)
    (heq : ∀ p ∈ eqns, aeval x p = 0) (hne : ∀ p ∈ ineqns, aeval x p ≠ 0)
    (haux : ∀ i, ¬∃ y : τ → k, ∀ p ∈ aux i, aeval (Sum.elim x y) p = 0) :
    ∃ x₀ : σ → k₀, (∀ p ∈ eqns, aeval x₀ p = 0) ∧ (∀ p ∈ ineqns, aeval x₀ p ≠ 0) ∧
      ∀ i, ¬∃ y : τ → k₀, ∀ p ∈ aux i, aeval (Sum.elim x₀ y) p = 0 := by
  classical
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ι
  let G : MvPolynomial (σ ⊕ τ) k₀ →ₐ[k₀] MvPolynomial τ k :=
    aeval (Sum.elim (fun s => C (x s)) X)
  have hG : ∀ (y : τ → k) p, eval y (G p) = aeval (Sum.elim x y) p := fun y p => by
    have hcomp : ((aeval y : MvPolynomial τ k →ₐ[k] k).restrictScalars k₀).comp G =
        aeval (Sum.elim x y) := by
      ext (s | t) <;> simp [G]
    rw [← hcomp]
    rfl
  have hcert : ∀ i, ∃ c : MvPolynomial (σ ⊕ τ) k₀ → MvPolynomial τ k,
      ∑ p ∈ aux i, c p * G p = 1 := fun i => by
    have htop : Ideal.span ((aux i).image G : Set (MvPolynomial τ k)) = ⊤ := by
      by_contra hne'
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne'
      obtain ⟨y, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hM
      refine haux i ⟨y, fun p hp => ?_⟩
      have := (mem_vanishingIdeal_singleton_iff y (G p)).1
        (hle (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem G hp))))
      rwa [← hG]
    have h1 : (1 : MvPolynomial τ k) ∈ Submodule.span (MvPolynomial τ k)
        (G '' (aux i : Set (MvPolynomial (σ ⊕ τ) k₀))) := by
      rw [← Finset.coe_image]
      exact (Ideal.eq_top_iff_one _).1 htop
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun (MvPolynomial τ k)).1 h1
    refine ⟨fun p => if hp : p ∈ aux i then c ⟨p, hp⟩ else 0, ?_⟩
    rw [← Finset.sum_coe_sort, ← hc]
    exact Finset.sum_congr rfl fun p _ => by simp
  choose c hc using hcert
  let S : Finset k := Finset.univ.image x ∪
    Finset.univ.biUnion fun i => (aux i).biUnion fun p => (c i p).support.image ((c i p).coeff ·)
  obtain ⟨A, φ, hSA, hφ⟩ := exists_algHom_ne_zero k₀ S (ineqns.image fun p => aeval x p)
    (by simpa using hne)
  have hxA : ∀ s, x s ∈ A := fun s => hSA _ (by simp [S])
  let xA : σ → A := fun s => ⟨x s, hxA s⟩
  have hx : (fun s => ((xA s : A) : k)) = x := rfl
  refine ⟨fun s => φ (xA s), fun p hp => ?_, fun p hp => ?_, fun i => ?_⟩
  · obtain ⟨h1, h2⟩ := aeval_comp_algHom φ xA p
    rw [h1, show aeval xA p = 0 from Subtype.ext (by rw [h2, hx, heq p hp]; rfl), map_zero]
  · obtain ⟨h1, h2⟩ := aeval_comp_algHom φ xA p
    rw [h1]
    exact hφ _ (Finset.mem_image.2 ⟨p, hp, by rw [h2, hx]⟩)
  rintro ⟨y, hy⟩
  -- the certificate has coefficients in `A`
  have hcA : ∀ p ∈ aux i, c i p ∈ (map (A.val : A →ₐ[k₀] k).toRingHom :
      MvPolynomial τ A →+* MvPolynomial τ k).range := fun p hp => by
    change c i p ∈ Set.range (map (A.val : A →ₐ[k₀] k).toRingHom)
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 ha
    exact ⟨⟨_, hSA _ (by
      simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image]
      exact Or.inr ⟨i, p, hp, n, hn, rfl⟩)⟩, rfl⟩
  choose! cA hcA using hcA
  let GA : MvPolynomial (σ ⊕ τ) k₀ →ₐ[k₀] MvPolynomial τ A :=
    aeval (Sum.elim (fun s => C (xA s)) X)
  have hGA : ∀ p, map (A.val : A →ₐ[k₀] k).toRingHom (GA p) = G p := fun p => by
    have hcomp : (mapAlgHom A.val).comp GA = G := by
      ext (s | t) <;> simp [G, GA, xA]
    rw [← hcomp]
    rfl
  have hinj : Function.Injective (map (A.val : A →ₐ[k₀] k).toRingHom :
      MvPolynomial τ A → MvPolynomial τ k) := map_injective _ Subtype.val_injective
  have h1 : ∑ p ∈ aux i, cA p * GA p = 1 := hinj (by
    rw [map_sum, map_one, ← hc i]
    exact Finset.sum_congr rfl fun p hp => by rw [map_mul, hcA p hp, hGA])
  let ev : MvPolynomial τ A →ₐ[k₀] k₀ := (aeval y).comp (mapAlgHom φ)
  have hev : ∀ p, ev (GA p) = aeval (Sum.elim (fun s => φ (xA s)) y) p := fun p => by
    have hcomp : ev.comp GA = aeval (Sum.elim (fun s => φ (xA s)) y) := by
      ext (s | t) <;> simp [GA, ev]
    rw [← hcomp]
    rfl
  have h2 := congrArg ev h1
  rw [map_sum, map_one, Finset.sum_eq_zero fun p hp => by rw [map_mul, hev, hy p hp, mul_zero]] at h2
  exact zero_ne_one h2

end CurveField.Descent
