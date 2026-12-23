import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Recognising the bundle of a family of divisors

A bundle with a map to the structure bundle whose image is everything on the two boundary fibres
has a cokernel finite over the base. If moreover a finite family is a basis of the cokernel modulo
every maximal ideal and the map is injective there, the map is injective and its images are the
ideals of a unique table: this is the inverse of the chart of effective divisors.
-/

open Polynomial
open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]

/-- A map from a bundle to the structure bundle. -/
structure Cosection (N : C.Bundle R) where
  /-- The map on the first chart. -/
  map₀ : N.M₀ →ₗ[R ⊗[k] C.A₀] R ⊗[k] C.A₀
  /-- The map on the second chart. -/
  map₁ : N.M₁ →ₗ[R ⊗[k] C.A₁] R ⊗[k] C.A₁
  /-- The map on the overlap. -/
  map : N.M →ₗ[R ⊗[k] C.A] R ⊗[k] C.A
  map_ι₀ : ∀ p, map (N.ι₀ p) = C.res₀ R (map₀ p)
  map_ι₁ : ∀ p, map (N.ι₁ p) = C.res₁ R (map₁ p)

namespace Cosection

variable {N : C.Bundle R} (ψ : Cosection N)

/-- The condition that the map is onto on the fibres at the zeros and poles of the coordinate. -/
structure AvoidsBoundary : Prop where
  sup₀ : LinearMap.range ψ.map₀ ⊔ Ideal.span {(1 : R) ⊗ₜ[k] C.t} = ⊤
  sup₁ : LinearMap.range ψ.map₁ ⊔ Ideal.span {(1 : R) ⊗ₜ[k] C.s} = ⊤

variable {ψ}

/-- Away from the boundary the image on the first chart is the inverse image of the image. -/
theorem AvoidsBoundary.range₀ (h : ψ.AvoidsBoundary) (x : R ⊗[k] C.A₀) :
    x ∈ LinearMap.range ψ.map₀ ↔ C.res₀ R x ∈ LinearMap.range ψ.map := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨N.ι₀ p, by rw [ψ.map_ι₀, hp]⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨n, p, hp⟩ := N.exists_pow₀ m
  have hmem : ((1 : R) ⊗ₜ[k] C.t) ^ n * x ∈ LinearMap.range ψ.map₀ :=
    ⟨p, C.res₀_injective R (by
      rw [← ψ.map_ι₀, hp, map_smul, hm, map_mul, map_pow, C.res₀_tmul_t, smul_eq_mul])⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    (h.sup₀.symm ▸ Submodule.mem_top : (1 : R ⊗[k] C.A₀) ∈ _ ⊔ _)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  obtain ⟨e, he⟩ : ∃ e, (1 : R ⊗[k] C.A₀) - (c * (1 ⊗ₜ[k] C.t)) ^ n = a * e :=
    (dvd_trans (dvd_of_eq (eq_sub_of_add_eq hab)) (one_sub_dvd_one_sub_pow _ n))
  have hx : x = a * (e * x) + c ^ n * ((1 ⊗ₜ[k] C.t) ^ n * x) := by
    rw [← mul_assoc, ← mul_assoc, ← he, ← mul_pow]
    ring
  rw [hx]
  exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hmem)

/-- Away from the boundary the image on the second chart is the inverse image of the image. -/
theorem AvoidsBoundary.range₁ (h : ψ.AvoidsBoundary) (x : R ⊗[k] C.A₁) :
    x ∈ LinearMap.range ψ.map₁ ↔ C.res₁ R x ∈ LinearMap.range ψ.map := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨N.ι₁ p, by rw [ψ.map_ι₁, hp]⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨n, p, hp⟩ := N.exists_pow₁ m
  have hmem : ((1 : R) ⊗ₜ[k] C.s) ^ n * x ∈ LinearMap.range ψ.map₁ :=
    ⟨p, C.res₁_injective R (by
      rw [← ψ.map_ι₁, hp, map_smul, hm, map_mul, map_pow, C.res₁_tmul_s, smul_eq_mul])⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    (h.sup₁.symm ▸ Submodule.mem_top : (1 : R ⊗[k] C.A₁) ∈ _ ⊔ _)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  obtain ⟨e, he⟩ : ∃ e, (1 : R ⊗[k] C.A₁) - (c * (1 ⊗ₜ[k] C.s)) ^ n = a * e :=
    (dvd_trans (dvd_of_eq (eq_sub_of_add_eq hab)) (one_sub_dvd_one_sub_pow _ n))
  have hx : x = a * (e * x) + c ^ n * ((1 ⊗ₜ[k] C.s) ^ n * x) := by
    rw [← mul_assoc, ← mul_assoc, ← he, ← mul_pow]
    ring
  rw [hx]
  exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hmem)

/-- Away from the boundary the cokernel on the overlap is finite over the base. -/
theorem AvoidsBoundary.finite_quotient (h : ψ.AvoidsBoundary) :
    Module.Finite R ((R ⊗[k] C.A) ⧸ LinearMap.range ψ.map) := by
  let I : Ideal (R ⊗[k] C.A) := LinearMap.range ψ.map
  let mk₀ : R ⊗[k] C.A₀ →ₐ[R] (R ⊗[k] C.A) ⧸ I := (Ideal.Quotient.mkₐ R I).comp (C.res₀ R)
  let mk₁ : R ⊗[k] C.A₁ →ₐ[R] (R ⊗[k] C.A) ⧸ I := (Ideal.Quotient.mkₐ R I).comp (C.res₁ R)
  set τ := mk₀ (1 ⊗ₜ C.t) with hτ
  set σ := mk₁ (1 ⊗ₜ C.s) with hσ
  have hτσ : τ * σ = 1 := by
    change Ideal.Quotient.mk I (C.res₀ R _) * Ideal.Quotient.mk I (C.res₁ R _) = 1
    rw [← map_mul, C.res₀_tmul_t, C.res₁_tmul_s, Units.mul_inv, map_one]
  -- `τ` is a polynomial in `σ`
  obtain ⟨G, hG⟩ : ∃ G : R[X], τ = aeval σ G := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
      (h.sup₁.symm ▸ Submodule.mem_top : (1 : R ⊗[k] C.A₁) ∈ _ ⊔ _)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    have hc : mk₁ c = τ := by
      have h1 : mk₁ a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ((h.range₁ a).1 ha)
      have h2 := congrArg mk₁ hab
      rw [map_add, map_mul, h1, zero_add, map_one] at h2
      rw [← mul_one (mk₁ c), ← hτσ, mul_comm τ, ← mul_assoc, h2, one_mul]
    let := (aeval (R := R) ((1 : R) ⊗ₜ[k] C.s)).toRingHom.toAlgebra
    obtain ⟨n, ⟨basis⟩⟩ := exists_basis_aeval_tensor C.finite₁ C.transcendental₁ R
    have : Module.Finite R[X] (R ⊗[k] C.A₁) := Module.Finite.of_basis basis
    obtain ⟨P, hP, hPc⟩ := Algebra.IsIntegral.isIntegral (R := R[X]) c
    let f : R[X] →+* (R ⊗[k] C.A) ⧸ I := (aeval σ).toRingHom
    have hf : f = mk₁.toRingHom.comp (algebraMap R[X] (R ⊗[k] C.A₁)) := by
      refine RingHom.ext fun p ↦ ?_
      change aeval σ p = mk₁ (aeval ((1 : R) ⊗ₜ[k] C.s) p)
      rw [← aeval_algHom_apply]
    have heval : P.eval₂ f τ = 0 := by
      have := congrArg mk₁.toRingHom hPc
      rwa [hom_eval₂, map_zero, ← hf, show mk₁.toRingHom c = τ from hc] at this
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one, one_mul,
      add_comm] at heval
    generalize P.natDegree = d at heval
    cases d with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at heval
      rw [map_zero, ← mul_one τ, heval, mul_zero]
    | succ d =>
      refine ⟨-∑ i ∈ Finset.range (d + 1), P.coeff i * X ^ (d - i), ?_⟩
      have hkey : ∀ i ∈ Finset.range (d + 1),
          f (P.coeff i) * τ ^ i * σ ^ d = aeval σ (P.coeff i * X ^ (d - i)) := fun i hi ↦ by
        have hi' := Finset.mem_range.1 hi
        rw [map_mul, map_pow, aeval_X,
          show σ ^ d = σ ^ i * σ ^ (d - i) by rw [← pow_add]; congr 1; omega, mul_assoc,
          ← mul_assoc (τ ^ i), ← mul_pow, hτσ, one_pow, one_mul]
        rfl
      have h2 := congrArg (fun z ↦ z * σ ^ d) heval
      simp only [add_mul, zero_mul, Finset.sum_mul] at h2
      rw [Finset.sum_congr rfl hkey, ← map_sum, pow_succ', mul_assoc, ← mul_pow, hτσ, one_pow,
        mul_one] at h2
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left h2
  -- the generators
  let := (aeval (R := R) ((1 : R) ⊗ₜ[k] C.t)).toRingHom.toAlgebra
  obtain ⟨n, ⟨basis⟩⟩ := exists_basis_aeval_tensor C.finite₀ C.transcendental₀ R
  let g : Fin n × Fin (G.natDegree + 1) → (R ⊗[k] C.A) ⧸ I :=
    fun p ↦ τ ^ (p.2 : ℕ) * mk₀ (basis p.1)
  have hpow : ∀ (i : Fin n) (j : ℕ), τ ^ j * mk₀ (basis i) ∈ Submodule.span R (Set.range g) := by
    intro i j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < G.natDegree + 1
      · exact Submodule.subset_span ⟨(i, ⟨j, hj⟩), rfl⟩
      rw [show τ ^ j = τ ^ (j - 1) * τ by rw [← pow_succ]; congr 1; omega]
      conv in τ ^ (j - 1) * τ => arg 2; rw [hG, aeval_eq_sum_range]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [mul_smul_comm, smul_mul_assoc,
        show τ ^ (j - 1) * σ ^ l = τ ^ (j - 1 - l) by
          rw [show j - 1 = j - 1 - l + l by omega, pow_add, mul_assoc, ← mul_pow, hτσ, one_pow,
            mul_one, Nat.add_sub_cancel]]
      exact Submodule.smul_mem _ _ (ih _ (by omega))
  have hall : ∀ x, mk₀ x ∈ Submodule.span R (Set.range g) := fun x ↦ by
    rw [← basis.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul,
      show mk₀ (algebraMap R[X] (R ⊗[k] C.A₀) (basis.repr x i)) = aeval τ (basis.repr x i) from
        (aeval_algHom_apply mk₀ _ _).symm,
      aeval_eq_sum_range, Finset.sum_mul]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (hpow i l)
  refine Module.finite_def.2 ⟨(Set.finite_range g).toFinset, eq_top_iff.2 fun q _ ↦ ?_⟩
  rw [Set.Finite.coe_toFinset]
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨m, x, hx⟩ := C.exists_pow_res₀ R y
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    (h.sup₀.symm ▸ Submodule.mem_top : (1 : R ⊗[k] C.A₀) ∈ _ ⊔ _)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  have hcτ : mk₀ c * τ = 1 := by
    have h1 : mk₀ a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ((h.range₀ a).1 ha)
    have h2 := congrArg mk₀ hab
    rw [map_add, map_mul, h1, zero_add, map_one] at h2
    exact h2
  have hy : Ideal.Quotient.mk I y = mk₀ (c ^ m * x) := by
    have hx' : mk₀ x = τ ^ m * Ideal.Quotient.mk I y := by
      change Ideal.Quotient.mk I (C.res₀ R x) = _
      rw [show C.res₀ R x = _ from hx, map_mul, map_pow, hτ, ← C.res₀_tmul_t]
      rfl
    rw [map_mul, map_pow, hx', ← mul_assoc, ← mul_pow, hcτ, one_pow, one_mul]
  exact hy ▸ hall _

/-- If a family is a basis of the cokernel and the map injective modulo every maximal ideal, the
map is injective and its images are the ideals of a table on that family. -/
theorem AvoidsBoundary.exists_table {ι : Type u} [Fintype ι] [DecidableEq ι]
    (h : ψ.AvoidsBoundary) (b : ι → C.A)
    (hsurj : ∀ p : Ideal R, p.IsMaximal → ∀ x, ∃ (c : ι → R) (m : N.M),
      x - (∑ j, c j ⊗ₜ[k] b j + ψ.map m) ∈ p • (⊤ : Submodule R (R ⊗[k] C.A)))
    (hinj : ∀ p : Ideal R, p.IsMaximal → ∀ (c : ι → R) (m : N.M),
      ∑ j, c j ⊗ₜ[k] b j + ψ.map m ∈ p • (⊤ : Submodule R (R ⊗[k] C.A)) →
        (∀ j, c j ∈ p) ∧ m ∈ p • (⊤ : Submodule R N.M)) :
    Function.Injective ψ.map ∧ Function.Injective ψ.map₀ ∧ Function.Injective ψ.map₁ ∧
      ∃! φ : CoordTable (k := k) b R, φ.ideal = LinearMap.range ψ.map := by
  let I : Ideal (R ⊗[k] C.A) := LinearMap.range ψ.map
  have := h.finite_quotient
  have := N.projective_overlap
  have hcomb : ∀ c, combination b I c = Ideal.Quotient.mk I (∑ j, c j ⊗ₜ b j) :=
    combination_apply b I
  have hs : Function.Surjective (combination b I) := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have : Module.Finite R (((R ⊗[k] C.A) ⧸ I) ⧸ LinearMap.range (combination b I)) :=
      Module.Finite.quotient R _
    have hnt : Nontrivial (((R ⊗[k] C.A) ⧸ I) ⧸ LinearMap.range (combination b I)) :=
      Submodule.Quotient.nontrivial_iff.2 hne
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal
      (Module.annihilator R (((R ⊗[k] C.A) ⧸ I) ⧸ LinearMap.range (combination b I)))
      (by rw [Ne, Module.annihilator_eq_top_iff, ← not_nontrivial_iff_subsingleton,
        not_not]; exact hnt)
    have hpN : (⊤ : Submodule R (((R ⊗[k] C.A) ⧸ I) ⧸ LinearMap.range (combination b I))) ≤
        p • ⊤ := by
      rintro q -
      obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨c, m, hcm⟩ := hsurj p hp x
      have h1 := Submodule.smul_top_le_comap_smul_top p
        ((Submodule.mkQ (LinearMap.range (combination b I))).comp
          (Ideal.Quotient.mkₐ R I).toLinearMap) hcm
      rw [Submodule.mem_comap, LinearMap.comp_apply] at h1
      have h2 : Ideal.Quotient.mk I (ψ.map m) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ⟨m, rfl⟩
      have h3 : (LinearMap.range (combination b I)).mkQ
          (Ideal.Quotient.mk I (∑ j, c j ⊗ₜ b j + ψ.map m)) = 0 := by
        rw [map_add, h2, add_zero, ← hcomb, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨c, rfl⟩
      simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk] at h1
      rw [map_sub (Ideal.Quotient.mk I), map_sub, h3, sub_zero] at h1
      exact h1
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul p _
      Module.Finite.fg_top hpN
    exact hp.ne_top ((Ideal.eq_top_iff_one p).2 (by
      simpa using sub_mem (hle (Module.mem_annihilator.2 fun q ↦ hr0 q trivial)) hr))
  let Φ : ((ι → R) × N.M) →ₗ[R] R ⊗[k] C.A :=
    (∑ j, (LinearMap.proj j).smulRight ((1 : R) ⊗ₜ[k] b j)).coprod (ψ.map.restrictScalars R)
  have hΦ : ∀ c m, Φ (c, m) = ∑ j, c j ⊗ₜ[k] b j + ψ.map m := fun c m ↦ by
    simp [Φ, TensorProduct.smul_tmul']
  have hΦinj : Function.Injective Φ := by
    refine injective_of_forall_maximal Φ fun p hp ⟨c, m⟩ hx ↦ ?_
    rw [hΦ] at hx
    obtain ⟨hc, hm⟩ := hinj p hp c m hx
    have h₁ : c ∈ p • (⊤ : Submodule R (ι → R)) := by
      rw [pi_eq_sum_univ c]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem_smul (hc j) trivial
    have h₂ : m ∈ p • (⊤ : Submodule R N.M) := hm
    have := add_mem
      (show LinearMap.inl R (ι → R) N.M c ∈ p • (⊤ : Submodule R _) from
        Submodule.smul_top_le_comap_smul_top p _ h₁)
      (show LinearMap.inr R (ι → R) N.M m ∈ p • (⊤ : Submodule R _) from
        Submodule.smul_top_le_comap_smul_top p _ h₂)
    simpa using this
  have hψ : Function.Injective ψ.map := fun m m' hm ↦
    congrArg Prod.snd (hΦinj (a₁ := (0, m)) (a₂ := (0, m')) (by simp [hΦ, hm]))
  have hbij : Function.Bijective (combination b I) := by
    refine ⟨fun c d hcd ↦ ?_, hs⟩
    rw [hcomb, hcomb, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hcd
    obtain ⟨m, hm⟩ := hcd
    have := hΦinj (a₁ := (c, 0)) (a₂ := (d, m)) (by simp [hΦ, hm])
    exact congrArg Prod.fst this
  refine ⟨hψ, fun p q hpq ↦ N.injective₀ (hψ (by rw [ψ.map_ι₀, ψ.map_ι₀, hpq])),
    fun p q hpq ↦ N.injective₁ (hψ (by rw [ψ.map_ι₁, ψ.map_ι₁, hpq])),
    (FreeQuotient.tableEquiv b).symm ⟨I, hbij⟩, congrArg Subtype.val
      ((FreeQuotient.tableEquiv b).apply_symm_apply _), fun φ hφ ↦ ?_⟩
  exact (FreeQuotient.tableEquiv b).eq_symm_apply.2 (Subtype.ext hφ)

end Cosection

end ClassicalLanglands.Picard.TwoChartCurve
