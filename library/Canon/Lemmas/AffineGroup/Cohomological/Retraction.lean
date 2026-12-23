/-
Linear retractions of a finitely generated algebra onto its base after inverting one element.
-/
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A finitely generated extension of domains splits generically

If `B ⊆ A` are domains and `A` is a finitely generated `B`-algebra, then for some nonzero `g`
there is a `B`-linear map `A → B[1/g]` with `1 ↦ 1`.  The proof takes a closed point of the
generic fibre, which is finite over the fraction field by Zariski's lemma, and clears the
finitely many denominators.

## Main results

* `Algebra.exists_linearMap_away_map_one`: the retraction.
-/

noncomputable section

open TensorProduct

namespace Algebra

universe u v

variable (B : Type u) [CommRing B] [IsDomain B] (A : Type v) [CommRing A] [IsDomain A]
  [Algebra B A] [Algebra.FiniteType B A]

/-- A finitely generated extension of domains has a linear retraction after inverting one
nonzero element of the base. -/
theorem exists_linearMap_away_map_one (hinj : Function.Injective (algebraMap B A)) :
    ∃ g : B, g ≠ 0 ∧ ∃ ε : A →ₗ[B] Localization.Away g, ε 1 = 1 := by
  classical
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type u) (_ : Field K) (_ : Algebra B K), IsFractionRing B K :=
    ⟨FractionRing B, inferInstance, inferInstance, inferInstance⟩
  let F := FractionRing A
  have hBF : Function.Injective (algebraMap B F) := by
    rw [IsScalarTower.algebraMap_eq B A F]
    exact (IsFractionRing.injective A F).comp hinj
  let jK : K →ₐ[B] F := IsFractionRing.liftAlgHom (g := Algebra.ofId B F) hBF
  have : Nontrivial (K ⊗[B] A) :=
    (Algebra.TensorProduct.lift jK (IsScalarTower.toAlgHom B A F)
      fun _ _ ↦ Commute.all _ _).toRingHom.domain_nontrivial
  obtain ⟨q, hq⟩ := Ideal.exists_maximal (K ⊗[B] A)
  let L := (K ⊗[B] A) ⧸ q
  let : Field L := Ideal.Quotient.field q
  have : Algebra.FiniteType K L :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K q) (Ideal.Quotient.mkₐ_surjective _ _)
  have : Module.Finite K L := finite_of_finite_type_of_isJacobsonRing K L
  let ψ : A →ₐ[B] L :=
    ((Ideal.Quotient.mkₐ K q).restrictScalars B).comp Algebra.TensorProduct.includeRight
  -- a functional with value one at one
  obtain ⟨lam, hlam⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton K L 1)
    (LinearMap.ker_eq_bot.mpr fun a b h ↦ by
      simpa [LinearMap.toSpanSingleton_apply, ← Algebra.algebraMap_eq_smul_one] using h)
  have hlam1 : lam 1 = 1 := by
    have := LinearMap.congr_fun hlam 1
    simpa using this
  -- denominators of the generators
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType B A).out
  have halg : ∀ a : A, ∃ y : B, y ≠ 0 ∧ IsIntegral B (y • ψ a) := fun a ↦
    ((IsFractionRing.isAlgebraic_iff B K L).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := K) (ψ a))).exists_integral_multiple
  choose y hy0 hy using halg
  let s₀ : B := ∏ a ∈ s, y a
  have hs₀ : s₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ hy0 a
  have hint : ∀ a ∈ s, IsIntegral B (s₀ • ψ a) := fun a ha ↦ by
    rw [show s₀ = (∏ b ∈ s.erase a, y b) * y a from (Finset.prod_erase_mul s _ ha).symm, mul_smul,
      Algebra.smul_def]
    exact isIntegral_algebraMap.mul (hy a)
  let S := Algebra.adjoin B ((fun a ↦ s₀ • ψ a) '' (s : Set A))
  have hSfg : (Subalgebra.toSubmodule S).FG :=
    fg_adjoin_of_finite (s.finite_toSet.image _) (by rintro _ ⟨a, ha, rfl⟩; exact hint a ha)
  have hmem : ∀ a : A, ∃ n : ℕ, s₀ ^ n • ψ a ∈ S := by
    intro a
    have ha : a ∈ Algebra.adjoin B (s : Set A) := by rw [hs]; exact Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      exact ⟨1, by rw [pow_one]; exact Algebra.subset_adjoin ⟨x, hx, rfl⟩⟩
    | algebraMap r => exact ⟨0, by simp⟩
    | add x z _ _ hx hz =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hz
      refine ⟨n + m, ?_⟩
      rw [map_add, smul_add]
      refine add_mem ?_ ?_
      · rw [pow_add, mul_comm, mul_smul]; exact S.smul_mem hn _
      · rw [pow_add, mul_smul]; exact S.smul_mem hm _
    | mul x z _ _ hx hz =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hz
      refine ⟨n + m, ?_⟩
      rw [map_mul, pow_add, ← smul_mul_smul_comm]
      exact S.mul_mem hn hm
  obtain ⟨G, hG⟩ := hSfg
  obtain ⟨⟨t, ht⟩, htG⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors B) (G.image lam)
  have hlamS : ∀ w ∈ S, ∃ b : B, algebraMap B K t * lam w = algebraMap B K b := by
    intro w hw
    rw [← Subalgebra.mem_toSubmodule, ← hG] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb⟩ := htG _ (Finset.mem_image_of_mem lam hx)
      exact ⟨b, by rw [hb, Algebra.smul_def]⟩
    | zero => exact ⟨0, by simp⟩
    | add x z _ _ hx hz =>
      obtain ⟨b, hb⟩ := hx
      obtain ⟨b', hb'⟩ := hz
      exact ⟨b + b', by rw [map_add, mul_add, hb, hb', map_add]⟩
    | smul r x _ hx =>
      obtain ⟨b, hb⟩ := hx
      exact ⟨r * b, by
        rw [← algebraMap_smul K r x, map_smul, smul_eq_mul, ← mul_left_comm, hb, map_mul]⟩
  have ht0 : t ≠ 0 := nonZeroDivisors.ne_zero ht
  set g := s₀ * t with hg
  refine ⟨g, mul_ne_zero hs₀ ht0, ?_⟩
  let ι : Localization.Away g →ₐ[B] K := IsLocalization.Away.liftAlgHom g
    (f := Algebra.ofId B K) (IsUnit.mk0 _
      ((map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr (mul_ne_zero hs₀ ht0)))
  have hιalg : ∀ b : B, ι (algebraMap B (Localization.Away g) b) = algebraMap B K b := ι.commutes
  have hιinj : Function.Injective ι := by
    refine (injective_iff_map_eq_zero ι).mpr fun z hz ↦ ?_
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj g z
    have h := congrArg ι hb
    rw [map_mul, hz, zero_mul, hιalg, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective B K)]
      at h
    rw [h, map_zero] at hb
    exact ((IsLocalization.Away.algebraMap_isUnit g).pow n).mul_left_eq_zero.mp hb
  let Λ : A →ₗ[B] K := (lam.restrictScalars B) ∘ₗ ψ.toLinearMap
  have hrange : ∀ a, Λ a ∈ LinearMap.range ι.toLinearMap := by
    intro a
    obtain ⟨n, hn⟩ := hmem a
    obtain ⟨b, hb⟩ := hlamS _ hn
    rw [← algebraMap_smul K (s₀ ^ n) (ψ a), map_smul, smul_eq_mul, ← mul_assoc] at hb
    refine ⟨IsLocalization.mk' (Localization.Away g) (b * (s₀ * t ^ n))
      (⟨g ^ (n + 1), n + 1, rfl⟩ : Submonoid.powers g), ?_⟩
    have hu : algebraMap B K (g ^ (n + 1)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr
        (pow_ne_zero _ (mul_ne_zero hs₀ ht0))
    refine mul_right_cancel₀ hu ?_
    rw [AlgHom.toLinearMap_apply]
    conv_lhs => rw [← hιalg, ← map_mul, IsLocalization.mk'_spec, hιalg, map_mul, ← hb]
    simp only [g, map_mul, map_pow, Λ, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
      AlgHom.toLinearMap_apply]
    ring
  let e := LinearEquiv.ofInjective ι.toLinearMap hιinj
  refine ⟨e.symm.toLinearMap ∘ₗ Λ.codRestrict _ hrange, ?_⟩
  apply e.injective
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
  ext
  refine Eq.trans ?_ (map_one ι).symm
  simp [Λ, hlam1]

end Algebra
