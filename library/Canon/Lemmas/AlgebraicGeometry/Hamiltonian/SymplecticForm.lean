/-
The symplectic forms of symplectic varieties.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Variety
import Canon.Lemmas.RingTheory.Poisson.SymplecticForm
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Symplectic forms on the smooth locus

A holomorphic symplectic variety is described by its Poisson bracket, which is nondegenerate at the
smooth closed points.  Such brackets are those of the symplectic forms on the smooth locus.

## Main results

* `PoissonAlgebra.existsUnique_form_iff`: brackets nondegenerate on an affine open set.
* `PoissonAlgebra.isHolomorphicSymplecticVariety_iff`: holomorphic symplectic varieties.
* `PoissonAlgebra.isGenericallySymplecticNormalVariety_iff`: normal varieties with a symplectic form
  on a dense open set.
-/

open KaehlerDifferential
open Localization (Away)

noncomputable section

namespace PoissonAlgebra

section Points

/-- A closed point of an affine complex variety is the kernel of a character. -/
theorem exists_ker_eq {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (m : Ideal A) [m.IsMaximal] : ∃ χ : A →ₐ[ℂ] ℂ, RingHom.ker χ = m := by
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
  let e : ℂ ≃ₐ[ℂ] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ m))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ m))
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m), Ideal.ext fun a => ?_⟩
  rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
  exact map_eq_zero_iff e.symm e.symm.injective

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B] (χ : B →ₐ[k] k)

/-- The part of first order of a function at a point. -/
def linearPart : Derivation k B (B ⧸ RingHom.ker χ ^ 2) :=
  Derivation.mk' ((Ideal.Quotient.mkₐ k (RingHom.ker χ ^ 2)).toLinearMap ∘ₗ
    (LinearMap.id - Algebra.linearMap k B ∘ₗ χ.toLinearMap)) fun a b => by
    have h (c : B) : c - algebraMap k B (χ c) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
    have h1 := neg_mem (Ideal.mul_mem_mul (h a) (h b))
    rw [← pow_two] at h1
    refine Ideal.Quotient.eq.2 (by convert h1 using 1; simp; ring)

theorem linearPart_apply (b : B) : linearPart χ b =
    Ideal.Quotient.mk (RingHom.ker χ ^ 2) (b - algebraMap k B (χ b)) := rfl

/-- A function that vanishes at a point with its differential is of second order there. -/
theorem mem_sq_of_D_mem {b : B} (hb : χ b = 0)
    (h : D k B b ∈ RingHom.ker χ • (⊤ : Submodule B Ω[B⁄k])) : b ∈ RingHom.ker χ ^ 2 := by
  have hle : RingHom.ker χ • (⊤ : Submodule B Ω[B⁄k]) ≤
      LinearMap.ker (linearPart χ).liftKaehlerDifferential := by
    refine Submodule.smul_le.2 fun r hr x _ => ?_
    rw [LinearMap.mem_ker, map_smul]
    have hx : x ∈ Submodule.span B (Set.range (D k B)) := (span_range_derivation k B).ge trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [Derivation.liftKaehlerDifferential_comp_D, linearPart_apply]
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      rw [pow_two]
      exact Ideal.mul_mem_mul hr (by simp [RingHom.mem_ker])
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, smul_add, hx trivial, hy trivial, add_zero]
    | smul c x _ hx => rw [map_smul, smul_comm, hx trivial, smul_zero]
  have h1 := hle h
  rw [LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D, linearPart_apply, hb,
    map_zero, sub_zero] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.1 h1

/-- The differential of a function of second order vanishes at the point. -/
theorem D_mem_of_mem_sq {I : Ideal B} {b : B} (h : b ∈ I ^ 2) :
    D k B b ∈ I • (⊤ : Submodule B Ω[B⁄k]) := by
  rw [pow_two] at h
  induction h using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    rw [Derivation.leibniz]
    exact add_mem (Submodule.smul_mem_smul ha trivial) (Submodule.smul_mem_smul hb trivial)
  | add a _ b _ ha hb => rw [map_add]; exact add_mem ha hb

/-- At a point each differential is that of a function vanishing there, up to differentials that
vanish at the point. -/
theorem exists_sub_D_mem {A : Type*} [CommRing A] [Algebra k A] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B] (x : Ω[B⁄k]) :
    ∃ a : A, χ (algebraMap A B a) = 0 ∧ x - D k B (algebraMap A B a) ∈
      RingHom.ker χ • (⊤ : Submodule B Ω[B⁄k]) := by
  have hx : x ∈ Submodule.span B (Set.range fun a : A => D k B (algebraMap A B a)) :=
    (span_D_algebraMap k A B).ge trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    refine ⟨b - algebraMap k A (χ (algebraMap A B b)), ?_, ?_⟩
    · rw [map_sub, ← IsScalarTower.algebraMap_apply, map_sub, AlgHom.commutes, sub_eq_zero]
      rfl
    · simp [← IsScalarTower.algebraMap_apply]
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨a + b, by rw [map_add, map_add, ha, hb, add_zero], ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hxa hyb
  | smul r x _ hx =>
    obtain ⟨a, ha, hxa⟩ := hx
    have hs : algebraMap A B (χ r • a) = χ r • algebraMap A B a :=
      map_smul (IsScalarTower.toAlgHom k A B) (χ r) a
    refine ⟨χ r • a, by rw [hs, map_smul, ha, smul_zero], ?_⟩
    have hr : (r - algebraMap k B (χ r)) • x ∈ RingHom.ker χ • (⊤ : Submodule B Ω[B⁄k]) :=
      Submodule.smul_mem_smul (by simp [RingHom.mem_ker]) trivial
    have := add_mem hr (Submodule.smul_mem _ (algebraMap k B (χ r)) hxa)
    rwa [sub_smul, smul_sub, sub_add_sub_cancel, algebraMap_smul, ← Derivation.map_smul,
      ← hs] at this

end Points

variable {A : Type} [CommRing A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A)

/-- **Brackets that come from a symplectic form over an affine open set.** Let `D(s)` be a smooth
basic open subset of an affine variety.  The bracket is nondegenerate at the closed points of `D(s)`
exactly when exactly one symplectic form on `D(s)`, an alternating, closed and perfect form `ω` on
the vector fields, satisfies `ω(X, Y) = Y a` for each function `a` and its field `X = {a, ·}`. -/
theorem existsUnique_form_iff [Algebra.FiniteType ℂ A] (s : A)
    [Algebra.Smooth ℂ (Away s)] :
    (∃! ω : Derivation ℂ (Away s) (Away s) →ₗ[Away s]
          Derivation ℂ (Away s) (Away s) →ₗ[Away s] Away s,
        (∀ X, ω X X = 0) ∧
        (∀ X Y Z, X (ω Y Z) + Y (ω Z X) + Z (ω X Y) = ω ⁅X, Y⁆ Z + ω ⁅Y, Z⁆ X + ω ⁅Z, X⁆ Y) ∧
        Function.Bijective ω ∧
        ∀ a X, (∀ b, X (algebraMap A _ b) = algebraMap A _ (P.bracket a b)) →
          ∀ Y, ω X Y = Y (algebraMap A _ a)) ↔
      ∀ (m : Ideal A) [m.IsMaximal], s ∉ m → P.IsNondegenerateAt m := by
  have : Algebra.FormallyEtale A (Localization.Away s) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers s)
  constructor
  · rintro ⟨ω, ⟨-, -, -, hω⟩, -⟩ m _ hs a ha hab
    obtain ⟨χ, rfl⟩ := exists_ker_eq m
    have hu (y : Submonoid.powers s) : IsUnit (χ y) := by
      obtain ⟨_, n, rfl⟩ := y
      rw [map_pow]
      exact (IsUnit.mk0 _ hs).pow n
    let χ' : Localization.Away s →ₐ[ℂ] ℂ := IsLocalization.liftAlgHom (M := .powers s) hu
    have hχ' (b : A) : χ' (algebraMap A _ b) = χ b := IsLocalization.lift_eq _ b
    have hX : (P.cotangentPairing (Localization.Away s) (D ℂ _ (algebraMap A _ a))) ∈
        RingHom.ker χ' • (⊤ : Submodule (Localization.Away s)
          (Module.Dual (Localization.Away s) Ω[Localization.Away s⁄ℂ])) := by
      refine mem_smul_top_of_forall_mem fun x => ?_
      refine (Submodule.span_le.2 ?_ : Submodule.span _ (Set.range fun b : A => D ℂ _
        (algebraMap A (Localization.Away s) b)) ≤ Submodule.comap _ (RingHom.ker χ'))
          ((span_D_algebraMap ℂ A _).ge trivial)
      rintro _ ⟨b, rfl⟩
      change P.cotangentPairing _ _ _ ∈ RingHom.ker χ'
      rw [cotangentPairing_D, RingHom.mem_ker, hχ']
      exact hab b
    have h1 (Y : Derivation ℂ (Localization.Away s) (Localization.Away s)) :
        Y (algebraMap A _ a) ∈ RingHom.ker χ' := by
      rw [← hω a (linearMapEquivDerivation ℂ _ (P.cotangentPairing _ (D ℂ _ (algebraMap A _ a))))
        (P.cotangentPairing_D _ a)]
      exact apply_mem_of_mem_smul_top (ω.flip Y ∘ₗ (linearMapEquivDerivation ℂ _).toLinearMap) hX
    have h2 := mem_sq_of_D_mem χ' ((hχ' a).trans ha)
      (mem_smul_top_of_forall_dual fun φ => h1 (linearMapEquivDerivation ℂ _ φ))
    have h3 : RingHom.ker χ' = (RingHom.ker χ).map (algebraMap A (Localization.Away s)) := by
      rw [← IsLocalization.map_under (.powers s) _ (RingHom.ker χ')]
      congr 1
      exact Ideal.ext fun b => by
        rw [Ideal.under_def, Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, hχ']
    rw [h3, ← Ideal.map_pow,
      IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers s)] at h2
    obtain ⟨t, ht, hta⟩ := h2
    have hprim : (RingHom.ker χ ^ 2).IsPrimary := Ideal.isPrimary_of_isMaximal_radical (by
      rwa [Ideal.radical_pow _ two_ne_zero, Ideal.IsPrime.radical inferInstance])
    refine ((Ideal.isPrimary_iff.1 hprim).2 (mul_comm t a ▸ hta)).resolve_right fun h4 => ?_
    rw [Ideal.radical_pow _ two_ne_zero, Ideal.IsPrime.radical inferInstance] at h4
    exact (hu ⟨t, ht⟩).ne_zero h4
  · refine fun h => P.existsUnique_form
      (bijective_of_forall_isMaximal (P.cotangentPairing_self _) fun n _ x hx => ?_)
    obtain ⟨χ, rfl⟩ := exists_ker_eq n
    obtain ⟨a, ha, hxa⟩ := exists_sub_D_mem (A := A) χ x
    let χ' : A →ₐ[ℂ] ℂ := χ.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away s))
    have hm : (RingHom.ker χ').IsMaximal :=
      RingHom.ker_isMaximal_of_surjective χ' fun c => ⟨algebraMap ℂ A c, χ'.commutes c⟩
    have ha2 := h (RingHom.ker χ')
      (fun hs => ((IsLocalization.Away.algebraMap_isUnit s).map χ).ne_zero hs) a ha fun b => ?_
    · rw [← sub_add_cancel x (D ℂ _ (algebraMap A _ a))]
      refine add_mem hxa (D_mem_of_mem_sq ?_)
      have h1 := Ideal.mem_map_of_mem (algebraMap A (Localization.Away s)) ha2
      rw [Ideal.map_pow] at h1
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun b hb => hb) 2 h1
    · have h1 := P.cotangentPairing_D (Localization.Away s) a b
      rw [← sub_sub_self x (D ℂ _ (algebraMap A _ a)), map_sub, LinearMap.sub_apply] at h1
      change algebraMap A (Localization.Away s) (P.bracket a b) ∈ RingHom.ker χ
      rw [← h1]
      exact sub_mem (hx _) (apply_mem_of_mem_smul_top
        ((P.cotangentPairing (Localization.Away s)).flip (D ℂ _ (algebraMap A _ b))) hxa)

/-- **Holomorphic symplectic varieties are the varieties with a symplectic form.** A Poisson algebra
is that of a holomorphic symplectic variety exactly when it is a reduced algebra of finite type and
its bracket comes from a symplectic form `ω` on the smooth locus: over each smooth basic open set
`D(s)` there is exactly one alternating, closed and perfect form `ω` on the vector fields with
`ω(X, Y) = Y a` for each function `a` and its field `X = {a, ·}`. -/
theorem isHolomorphicSymplecticVariety_iff :
    P.IsHolomorphicSymplecticVariety ↔ Algebra.FiniteType ℂ A ∧ IsReduced A ∧
      ∀ s : A, Algebra.Smooth ℂ (Away s) →
        ∃! ω : Derivation ℂ (Away s) (Away s) →ₗ[Away s]
            Derivation ℂ (Away s) (Away s) →ₗ[Away s] Away s,
          (∀ X, ω X X = 0) ∧
          (∀ X Y Z, X (ω Y Z) + Y (ω Z X) + Z (ω X Y) = ω ⁅X, Y⁆ Z + ω ⁅Y, Z⁆ X + ω ⁅Z, X⁆ Y) ∧
          Function.Bijective ω ∧
          ∀ a X, (∀ b, X (algebraMap A _ b) = algebraMap A _ (P.bracket a b)) →
            ∀ Y, ω X Y = Y (algebraMap A _ a) := by
  constructor
  · intro h
    have := h.finiteType
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
    have : Algebra.FinitePresentation ℂ A :=
      Algebra.FinitePresentation.of_finiteType.1 inferInstance
    refine ⟨h.finiteType, h.isReduced, fun s hB => ?_⟩
    exact (P.existsUnique_form_iff s).2 fun m hm hs => h.nondegenerate m
      (Algebra.isRegularLocalRing_of_mem_smoothLocus ℂ ⟨m, hm.isPrime⟩
        (Algebra.basicOpen_subset_smoothLocus_iff_smooth.2 hB hs))
  · rintro ⟨_, _, h⟩
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
    have : Algebra.FinitePresentation ℂ A :=
      Algebra.FinitePresentation.of_finiteType.1 inferInstance
    refine ⟨inferInstance, inferInstance, fun m hm hreg => ?_⟩
    have hp := Algebra.mem_smoothLocus_of_isRegularLocalRing ℂ ⟨m, hm.isPrime⟩
    obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hs, hle⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp Algebra.isOpen_smoothLocus
    have := Algebra.basicOpen_subset_smoothLocus_iff_smooth.1 hle
    exact (P.existsUnique_form_iff s).1 (h s this) m hs

/-- **Normal varieties with a symplectic form on a dense open set.** A Poisson algebra is that of a
generically symplectic normal variety exactly when it is a reduced algebra of finite type, its local
rings at closed points are integrally closed domains, and its bracket comes from a symplectic form
`ω` on a dense smooth open subset `U`: over each basic open set `D(s)` in `U` there is exactly one
alternating, closed and perfect form `ω` on the vector fields with `ω(X, Y) = Y a` for each function
`a` and its field `X = {a, ·}`. -/
theorem isGenericallySymplecticNormalVariety_iff :
    P.IsGenericallySymplecticNormalVariety ↔ Algebra.FiniteType ℂ A ∧ IsReduced A ∧
      (∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m) ∧
        IsIntegrallyClosed (Localization.AtPrime m)) ∧
      ∃ U : Set (PrimeSpectrum A), IsOpen U ∧ Dense U ∧
        ∀ s : A, (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum A)) ⊆ U →
          Algebra.Smooth ℂ (Away s) ∧ ∃! ω : Derivation ℂ (Away s) (Away s) →ₗ[Away s]
              Derivation ℂ (Away s) (Away s) →ₗ[Away s] Away s,
            (∀ X, ω X X = 0) ∧
            (∀ X Y Z, X (ω Y Z) + Y (ω Z X) + Z (ω X Y) = ω ⁅X, Y⁆ Z + ω ⁅Y, Z⁆ X + ω ⁅Z, X⁆ Y) ∧
            Function.Bijective ω ∧
            ∀ a X, (∀ b, X (algebraMap A _ b) = algebraMap A _ (P.bracket a b)) →
              ∀ Y, ω X Y = Y (algebraMap A _ a) := by
  constructor
  · intro h
    have := h.finiteType
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
    have : Algebra.FinitePresentation ℂ A :=
      Algebra.FinitePresentation.of_finiteType.1 inferInstance
    obtain ⟨U, hU, hd, h1⟩ := h.exists_dense_open
    refine ⟨h.finiteType, h.isReduced, fun m _ => ⟨h.isDomain m, h.isIntegrallyClosed m⟩, U, hU, hd,
      fun s hs => ?_⟩
    have hB : Algebra.Smooth ℂ (Localization.Away s) := by
      refine Algebra.basicOpen_subset_smoothLocus_iff_smooth.1 (Set.sdiff_eq_empty.1
        (Set.not_nonempty_iff_eq_empty.1 fun h2 => ?_))
      have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
      obtain ⟨p, ⟨hp, hps⟩, hpc⟩ := nonempty_inter_closedPoints h2
        (PrimeSpectrum.isOpen_basicOpen.isLocallyClosed.inter
          (Algebra.isOpen_smoothLocus (R := ℂ)).isClosed_compl.isLocallyClosed)
      have := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).1 hpc
      have := (h1 p.asIdeal (hs hp)).1
      exact hps (Algebra.mem_smoothLocus_of_isRegularLocalRing ℂ p)
    exact ⟨hB, (P.existsUnique_form_iff s).2 fun m hm hsm => (h1 m (hs hsm)).2⟩
  · rintro ⟨_, _, hn, U, hU, hd, h⟩
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
    have : Algebra.FinitePresentation ℂ A :=
      Algebra.FinitePresentation.of_finiteType.1 inferInstance
    refine ⟨inferInstance, inferInstance, fun m _ => (hn m).1, fun m _ => (hn m).2, U, hU, hd,
      fun m hm hmU => ?_⟩
    obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hs, hle⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hmU hU
    obtain ⟨hB, hω⟩ := h s hle
    exact ⟨Algebra.isRegularLocalRing_of_mem_smoothLocus ℂ ⟨m, hm.isPrime⟩
      (Algebra.basicOpen_subset_smoothLocus_iff_smooth.2 hB hs),
      (P.existsUnique_form_iff s).1 hω m hs⟩

end PoissonAlgebra
