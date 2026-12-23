import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Incidence
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Band
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.StableTwist
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Admissible lattices form a closed condition on twist coordinates

Let `f` be a band divisor over `R` that stays one after every change of the base, and let
`e : κ → S` span `S` modulo `f ^ (2 m)`.  For `N ⊆ R^(κ × n)` with finite projective quotient an
ideal of `R` decides after which changes of the base `N` is the twist coordinates of an admissible
lattice in the band `m`.

## Main definitions

* `BeilinsonDrinfeldGrassmannian.IsAdmissibleTwist`: twist coordinates of an admissible lattice.

## Main results

* `BeilinsonDrinfeldGrassmannian.exists_ideal_mem_span_pow`
* `BeilinsonDrinfeldGrassmannian.exists_ideal_isAdmissible`
* `BeilinsonDrinfeldGrassmannian.exists_ideal_isAdmissibleTwist`
-/

noncomputable section

universe u

namespace BeilinsonDrinfeldGrassmannian

open HopfAlgebra TensorProduct RightComodule
open Grassmannian (extendSubmodule vectorMap)

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {f : S}

/-- **Divisibility by a power of a band divisor is a closed condition.** -/
theorem exists_ideal_mem_span_pow (hf : IsBandDivisor R f) (a : ℕ) (s : S) :
    ∃ I : Ideal R, ∀ (R' S' : Type u) [CommRing R'] [CommRing S'] [Algebra R R'] [Algebra R' S']
      [Algebra R S'] [Algebra S S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
      [Algebra.IsPushout R R' S S'],
      algebraMap S S' s ∈ Ideal.span {algebraMap S S' f ^ a} ↔
        I ≤ RingHom.ker (algebraMap R R') := by
  have := hf.projective_quotient a
  have := hf.finite_quotient a
  obtain ⟨N, q, hq⟩ := Module.Finite.exists_fin' R (S ⧸ Ideal.span {f ^ a})
  choose e he using fun c : Fin N =>
    Submodule.mkQ_surjective (Ideal.span {f ^ a}) (q (Pi.single c 1))
  have hspan : ∀ x : S, ∃ (b : Fin N → R) (t : S), x = ∑ c, b c • e c + f ^ a * t := fun x => by
    obtain ⟨b, hb⟩ := hq (Submodule.mkQ _ x)
    have hb' : Submodule.mkQ (Ideal.span {f ^ a}) (∑ c, b c • e c) = Submodule.mkQ _ x := by
      rw [← hb]
      conv_rhs => rw [pi_eq_sum_univ' b, map_sum]
      show (Submodule.mkQ (Ideal.span {f ^ a})).restrictScalars R (∑ c, b c • e c) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul, map_smul, LinearMap.restrictScalars_apply, he]
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.eq _).1 hb'.symm)
    exact ⟨b, t, by rw [mul_comm, ht, add_sub_cancel]⟩
  obtain ⟨σ, hσ⟩ := exists_isTwistSection hspan
  refine ⟨Ideal.span (Set.range (σ s)), fun R' S' _ _ _ _ _ _ _ _ _ => ?_⟩
  have hσ' := hσ.baseChange (R' := R') (S' := S')
  rw [← map_pow, Ideal.span_le, Set.range_subset_iff]
  have hval : ∀ c, baseChangeTwistSection R' S' σ (algebraMap S S' s) c = algebraMap R R' (σ s c) :=
    congrFun (baseChangeTwistSection_algebraMap σ s)
  constructor
  · intro h c
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h
    rw [SetLike.mem_coe, RingHom.mem_ker, ← hval, ← ht, mul_comm, hσ'.map_mul, Pi.zero_apply]
  · intro h
    obtain ⟨t, ht⟩ := hσ'.exists_eq (algebraMap S S' s)
    refine Ideal.mem_span_singleton'.2 ⟨t, ?_⟩
    conv_rhs => rw [ht]
    simp only [hval, fun c => RingHom.mem_ker.1 (h c), zero_smul, Finset.sum_const_zero, zero_add,
      mul_comm]

/-- The map of localisations induced by a change of scalars. -/
theorem exists_awayMap {k : Type*} [Field k] [Algebra k S] (K : Type u) [CommRing K] [Algebra k K]
    [Algebra S K] [IsScalarTower k S K] [IsLocalization.Away f K] (S' K' : Type u) [CommRing S']
    [CommRing K'] [Algebra k S'] [Algebra k K'] [Algebra S' K'] [IsScalarTower k S' K']
    [Algebra S S'] [IsScalarTower k S S'] [IsLocalization.Away (algebraMap S S' f) K'] :
    ∃ ψ : K →ₐ[k] K', ∀ s, ψ (algebraMap S K s) = algebraMap S' K' (algebraMap S S' s) := by
  let g : S →+* K' := (algebraMap S' K').comp (algebraMap S S')
  have hg : IsUnit (g f) := IsLocalization.Away.algebraMap_isUnit (algebraMap S S' f)
  refine ⟨{ IsLocalization.Away.lift f hg with
    commutes' := fun c => ?_ }, fun s => IsLocalization.Away.lift_eq f hg s⟩
  show IsLocalization.Away.lift f hg (algebraMap k K c) = _
  rw [IsScalarTower.algebraMap_apply k S K, IsLocalization.Away.lift_eq, RingHom.comp_apply,
    ← IsScalarTower.algebraMap_apply k S S', ← IsScalarTower.algebraMap_apply k S' K']

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H}
  {μ : H →ₗ[k] k}

omit [Algebra R S] in
/-- The image lattice of `divPow L` is `divPow` of the generated submodule. -/
theorem mapLattice_map_divPow [Algebra k S] (K : Type u) [CommRing K] [Algebra k K] [Algebra S K]
    [IsLocalization.Away f K] (S' K' : Type u) [CommRing S'] [CommRing K'] [Algebra k K']
    [Algebra S' K'] [Algebra S S'] [IsLocalization.Away (algebraMap S S' f) K'] (ψ : K →ₐ[k] K')
    (hψ : ∀ s, ψ (algebraMap S K s) = algebraMap S' K' (algebraMap S S' s)) (m : ℕ)
    (L : Submodule S (Fin n → S)) :
    mapLattice S' ψ (L.map (divPow K f n m)) =
      (extendSubmodule S' L).map (divPow K' (algebraMap S S' f) n m) := by
  rw [mapLattice, extendSubmodule, Submodule.map_span, Submodule.map_coe, ← Set.image_comp,
    ← Set.image_comp]
  congr 1
  refine Set.image_congr fun l _ => funext fun i => ?_
  refine (isUnit_algebraMap_pow (K := K') (algebraMap S S' f) m).mul_left_cancel ?_
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, pow_mul_divPow,
    Grassmannian.vectorMap_apply, ← map_pow, ← hψ, ← hψ, ← map_mul, pow_mul_divPow]

/-- **Admissibility of a lattice is a closed condition on the base.** -/
theorem exists_ideal_isAdmissible [Algebra k S] (hμ : IsNormalizedIntegral μ)
    (hc : FDComod.IsComatrix (k := k) c) (hf : IsBandDivisor R f) (m : ℕ)
    {L : Submodule S (Fin n → S)} (hL : ∀ x : Fin n → S, f ^ (2 * m) • x ∈ L)
    [Module.Projective R ((Fin n → S) ⧸ L)] [Module.Finite R ((Fin n → S) ⧸ L)] :
    ∃ I : Ideal R, ∀ (R' S' K' : Type u) [CommRing R'] [CommRing S'] [CommRing K'] [Algebra R R']
      [Algebra R' S'] [Algebra R S'] [Algebra S S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
      [Algebra.IsPushout R R' S S'] [Algebra k S'] [IsScalarTower k S S'] [Algebra k K']
      [Algebra S' K'] [IsScalarTower k S' K'] [IsLocalization.Away (algebraMap S S' f) K'],
      FaithfulSMul S' K' →
        (IsAdmissible k c ((extendSubmodule S' L).map (divPow K' (algebraMap S S' f) n m)) ↔
          I ≤ RingHom.ker (algebraMap R R')) := by
  let K := Localization.Away f
  have : FaithfulSMul S K := (faithfulSMul_iff_algebraMap_injective S K).2
    (IsLocalization.injective K (M := Submonoid.powers f) fun x hx => by
      obtain ⟨a, rfl⟩ := hx
      exact mem_nonZeroDivisors_iff_right.2 fun y hy =>
        hf.regular_pow a y (by rw [mul_comm]; exact hy))
  obtain ⟨r, v, φ, hv, hφ, hres⟩ := (hf.isFrameLattice_iff (K := K) hL).2 ⟨‹_›, ‹_›⟩
  choose a s hs using fun w : Submonoid.closure (Set.range (frameCoords k c v φ)) =>
    IsLocalization.Away.surj f (legContract μ (w : K ⊗[k] H))
  choose I hI using fun w => exists_ideal_mem_span_pow hf (a w) (s w)
  refine ⟨⨆ w, I w, fun R' S' K' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK' => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_awayMap (k := k) (f := f) K S' K'
  rw [← mapLattice_map_divPow K S' K' ψ hψ, iSup_le_iff,
    isAdmissible_mapLattice_iff hv hφ hres hμ hc (fun x => ⟨_, (hψ x).symm⟩)]
  refine ⟨fun h w => (hI w R' S').1 ?_, fun h w hw => ?_⟩
  · obtain ⟨t, ht⟩ := h w w.2
    refine Ideal.mem_span_singleton'.2 ⟨t, FaithfulSMul.algebraMap_injective S' K' ?_⟩
    rw [map_mul, ht, ← hψ, ← hs w, map_mul, map_pow ψ, hψ, map_pow]
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 ((hI ⟨w, hw⟩ R' S').2 (h ⟨w, hw⟩))
    refine ⟨t, (isUnit_algebraMap_pow (K := K') (algebraMap S S' f) (a ⟨w, hw⟩)).mul_left_cancel ?_⟩
    rw [← map_mul, mul_comm _ t, ht, ← hψ, ← hs, map_mul, map_pow ψ, hψ, map_pow]
    exact mul_comm _ _

variable (k) in
/-- `N` is the twist coordinates of an admissible lattice in the band `m`. -/
def IsAdmissibleTwist {κ : Type u} [Fintype κ] (c : Fin n → Fin n → H) (K : Type u) [CommRing K]
    [Algebra k K] [Algebra k S] [Algebra S K] [IsScalarTower k S K] (f : S)
    [IsLocalization.Away f K] (m : ℕ) (e : κ → S) (N : Submodule R (κ × Fin n → R)) : Prop :=
  ∃ L : Submodule S (Fin n → S), (∀ x : Fin n → S, f ^ (2 * m) • x ∈ L) ∧
    twistSubmodule R e L = N ∧ IsFrameLattice (L.map (divPow K f n m)) ∧
      IsAdmissible k c (L.map (divPow K f n m))

omit [HopfAlgebra k H] in
/-- Twist coordinates of lattices have finite projective quotient. -/
theorem finite_projective_quotient_twistSubmodule {κ : Type u} [Fintype κ] {e : κ → S}
    {σ : S →ₗ[R] κ → R} (hf : IsBandDivisor R f) (m : ℕ) (hσ : IsTwistSection e (f ^ (2 * m)) σ)
    (K : Type u) [CommRing K] [Algebra S K] [FaithfulSMul S K] [IsLocalization.Away f K]
    {L : Submodule S (Fin n → S)} (hL : ∀ x : Fin n → S, f ^ (2 * m) • x ∈ L)
    (hfr : IsFrameLattice (L.map (divPow K f n m))) :
    Module.Finite R ((κ × Fin n → R) ⧸ twistSubmodule R e L) ∧
      Module.Projective R ((κ × Fin n → R) ⧸ twistSubmodule R e L) := by
  obtain ⟨_, _⟩ := (hf.isFrameLattice_iff hL).1 hfr
  obtain ⟨eq⟩ := hσ.nonempty_quotient_equiv hL
  exact ⟨.equiv eq.symm, .of_equiv eq.symm⟩

/-- An ideal decides when a submodule becomes twist coordinates. -/
theorem exists_ideal_eq_twistSubmodule {κ : Type u} [Fintype κ] {e : κ → S} {g : S}
    {σ : S →ₗ[R] κ → R} (hσ : IsTwistSection e g σ) (N : Submodule R (κ × Fin n → R))
    [Module.Projective R ((κ × Fin n → R) ⧸ N)] :
    ∃ I : Ideal R, ∀ (R' S' : Type u) [CommRing R'] [CommRing S'] [Algebra R R'] [Algebra R' S']
      [Algebra R S'] [Algebra S S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
      [Algebra.IsPushout R R' S S'],
      (∃ L : Submodule S' (Fin n → S'), (∀ x : Fin n → S', algebraMap S S' g • x ∈ L) ∧
          twistSubmodule R' (fun j => algebraMap S S' (e j)) L = extendSubmodule R' N) ↔
        I ≤ RingHom.ker (algebraMap R R') := by
  classical
  obtain ⟨I, hI⟩ := Grassmannian.exists_ideal_mem_extendSubmodule.{u, u} N
    ((Set.range fun v => v - sectionPi n σ (twistMap R n e v)) ∪
      {w | ∃ j, ∃ v ∈ N, w = sectionPi n σ (e j • twistMap R n e v)})
  refine ⟨I, fun R' S' _ _ _ _ _ _ _ _ _ => ?_⟩
  rw [← hI R', (hσ.baseChange (R' := R') (S' := S')).exists_eq_twistSubmodule_iff]
  have hτ : ∀ v : κ × Fin n → R, twistMap R' n (fun j => algebraMap S S' (e j)) (vectorMap R' v) =
      fun i => algebraMap S S' (twistMap R n e v i) := fun v => funext (twistMap_vectorMap v)
  constructor
  · rintro ⟨h₁, h₂⟩ _ (⟨v, rfl⟩ | ⟨j, v, hv, rfl⟩)
    · have h := h₁ (vectorMap R' v)
      rwa [hτ, sectionPi_baseChange, ← map_sub] at h
    · have h := h₂ j _ (Grassmannian.vectorMap_mem_extendSubmodule hv)
      rw [hτ] at h
      rw [← sectionPi_baseChange (S' := S')]
      convert h using 2
      funext i
      simp
  · intro h
    refine ⟨fun v => ?_, fun j v hv => ?_⟩
    · rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
      refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
      have hp : (Pi.single p 1 : κ × Fin n → R') = vectorMap R' (Pi.single p (1 : R)) :=
        funext fun q => by simp [Pi.single_apply, apply_ite (algebraMap R R')]
      rw [hp, hτ, sectionPi_baseChange, ← map_sub]
      exact h _ (Or.inl ⟨_, rfl⟩)
    · induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨v, hvN, rfl⟩ := hv
        have h' := h _ (Or.inr ⟨j, v, hvN, rfl⟩)
        rw [← sectionPi_baseChange (S' := S')] at h'
        rw [hτ]
        convert h' using 2
        funext i
        simp
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, smul_add, map_add]; exact add_mem hx hy
      | smul r x _ hx =>
        rw [LinearMap.map_smul (twistMap R' n fun c => algebraMap S S' (e c)), smul_comm,
          LinearMap.map_smul]
        exact Submodule.smul_mem _ _ hx

/-- **Admissible lattices in a band are a closed condition on twist coordinates.** -/
theorem exists_ideal_isAdmissibleTwist [Algebra k R] [Algebra k S] [IsScalarTower k R S]
    (hμ : IsNormalizedIntegral μ) (hc : FDComod.IsComatrix (k := k) c)
    (hband : ∀ (R' S' : Type u) [CommRing R'] [CommRing S'] [Algebra R R'] [Algebra R' S']
      [Algebra R S'] [Algebra S S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
      [Algebra.IsPushout R R' S S'], IsBandDivisor R' (algebraMap S S' f))
    (m : ℕ) {κ : Type u} [Fintype κ] {e : κ → S}
    (he : ∀ x, ∃ (b : κ → R) (t : S), x = ∑ j, b j • e j + f ^ (2 * m) * t)
    (N : Submodule R (κ × Fin n → R)) [Module.Projective R ((κ × Fin n → R) ⧸ N)] :
    ∃ 𝔞 : Ideal R, ∀ (R' S' K' : Type u) [CommRing R'] [CommRing S'] [CommRing K'] [Algebra R R']
      [Algebra R' S'] [Algebra R S'] [Algebra S S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
      [Algebra.IsPushout R R' S S'] [Algebra k S'] [IsScalarTower k S S'] [Algebra k K']
      [Algebra S' K'] [IsScalarTower k S' K'] [IsLocalization.Away (algebraMap S S' f) K'],
      IsAdmissibleTwist k c K' (algebraMap S S' f) m (fun j => algebraMap S S' (e j))
          (extendSubmodule R' N) ↔ 𝔞 ≤ RingHom.ker (algebraMap R R') := by
  have hf : IsBandDivisor R f := by simpa using hband R S
  have := hf.projective_quotient (2 * m)
  obtain ⟨σ, hσ⟩ := exists_isTwistSection he
  obtain ⟨I, hI⟩ := exists_ideal_eq_twistSubmodule hσ N
  -- the universal base on which `N` is twist coordinates
  let R₁ := R ⧸ I
  let S₁ := R₁ ⊗[R] S
  let _ : Algebra S S₁ := Algebra.TensorProduct.rightAlgebra
  let f₁ : S₁ := algebraMap S S₁ f
  have hσ₁ := hσ.baseChange (R' := R₁) (S' := S₁)
  obtain ⟨L₁, hL₁, hN₁⟩ := (hI R₁ S₁).2 (Ideal.mk_ker (I := I)).ge
  have hL₁' : ∀ x, f₁ ^ (2 * m) • x ∈ L₁ := fun x => map_pow (algebraMap S S₁) f _ ▸ hL₁ x
  have hf₁ : IsBandDivisor R₁ f₁ := hband R₁ S₁
  have := Grassmannian.projective_quotient_extendSubmodule N R₁
  obtain ⟨eq₁⟩ := hσ₁.nonempty_quotient_equiv hL₁
  rw [hN₁] at eq₁
  have : Module.Projective R₁ ((Fin n → S₁) ⧸ L₁) := .of_equiv eq₁
  have : Module.Finite R₁ ((Fin n → S₁) ⧸ L₁) := .equiv eq₁
  have : IsScalarTower k S S₁ := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k R S₁, IsScalarTower.algebraMap_apply k R S,
      ← IsScalarTower.algebraMap_apply R S S₁]
  obtain ⟨J, hJ⟩ := exists_ideal_isAdmissible hμ hc hf₁ m hL₁'
  refine ⟨J.comap (Ideal.Quotient.mk I), fun R' S' K' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
  have hf' := hband R' S'
  have hK' : FaithfulSMul S' K' := (faithfulSMul_iff_algebraMap_injective S' K').2
    (IsLocalization.injective K' (M := Submonoid.powers (algebraMap S S' f)) fun x hx => by
      obtain ⟨a, rfl⟩ := hx
      exact mem_nonZeroDivisors_iff_right.2 fun y hy =>
        hf'.regular_pow a y (by rw [mul_comm]; exact hy))
  have hσ' := hσ.baseChange (R' := R') (S' := S')
  -- points over the universal base
  have key : ∀ h : I ≤ RingHom.ker (algebraMap R R'),
      IsAdmissibleTwist k c K' (algebraMap S S' f) m (fun j => algebraMap S S' (e j))
          (extendSubmodule R' N) ↔
        J ≤ RingHom.ker (Ideal.Quotient.lift I (algebraMap R R') fun a ha => h ha) := by
    intro h
    let : Algebra R₁ R' := (Ideal.Quotient.lift I (algebraMap R R') fun a ha => h ha).toAlgebra
    have : IsScalarTower R R₁ R' := IsScalarTower.of_algebraMap_eq fun a =>
      (Ideal.Quotient.lift_mk I (algebraMap R R') _).symm
    let : Algebra R₁ S' := ((algebraMap R' S').comp (algebraMap R₁ R')).toAlgebra
    have : IsScalarTower R₁ R' S' := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower R R₁ S' := IsScalarTower.of_algebraMap_eq fun a => by
      show _ = algebraMap R' S' (algebraMap R₁ R' (algebraMap R R₁ a))
      rw [← IsScalarTower.algebraMap_apply R R₁ R', ← IsScalarTower.algebraMap_apply R R' S']
    let π : S₁ →ₐ[R] S' := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R R₁ S')
      (IsScalarTower.toAlgHom R S S')
    let : Algebra S₁ S' := π.toRingHom.toAlgebra
    have : IsScalarTower S S₁ S' := IsScalarTower.of_algebraMap_eq fun x => by
      show _ = π ((1 : R₁) ⊗ₜ[R] x)
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
      rfl
    have : IsScalarTower R₁ S₁ S' := IsScalarTower.of_algebraMap_eq fun x => by
      show _ = π (x ⊗ₜ[R] (1 : S))
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
      rfl
    have : Algebra.IsPushout R₁ R' S₁ S' :=
      (Algebra.IsPushout.comp_iff (R := R) (S := R₁) (R' := S) (S' := S₁)).1
        ‹Algebra.IsPushout R R' S S'›
    have : IsScalarTower k S₁ S' := IsScalarTower.of_algebraMap_eq fun x => Eq.trans
      (IsScalarTower.algebraMap_apply k S S' x)
      ((IsScalarTower.algebraMap_apply S S₁ S' _).trans
        (congrArg (algebraMap S₁ S') (IsScalarTower.algebraMap_apply k S S₁ x).symm))
    have hmapf : algebraMap S₁ S' f₁ = algebraMap S S' f :=
      (IsScalarTower.algebraMap_apply S S₁ S' f).symm
    have hext : twistSubmodule R' (fun j => algebraMap S S' (e j)) (extendSubmodule S' L₁) =
        extendSubmodule R' N := by
      rw [← Grassmannian.extendSubmodule_extendSubmodule (A := R) (B := R₁) R' N, ← hN₁,
        ← hσ₁.extendSubmodule_twistSubmodule (R' := R') (S' := S') hL₁]
      simp only [← IsScalarTower.algebraMap_apply S S₁ S']
    have hL' : ∀ x, algebraMap S S' f ^ (2 * m) • x ∈ extendSubmodule S' L₁ := fun x => by
      rw [← hmapf, ← map_pow]
      exact smul_mem_extendSubmodule hL₁' x
    have hfr : IsFrameLattice ((extendSubmodule S' L₁).map
        (divPow K' (algebraMap S S' f) n m)) := by
      rw [hf'.isFrameLattice_iff hL']
      have := Grassmannian.projective_quotient_extendSubmodule N R'
      have hg' : ∀ x, algebraMap S S' (f ^ (2 * m)) • x ∈ extendSubmodule S' L₁ := fun x =>
        (map_pow (algebraMap S S') f _).symm ▸ hL' x
      obtain ⟨eq'⟩ := hσ'.nonempty_quotient_equiv hg'
      rw [hext] at eq'
      exact ⟨.of_equiv eq', .equiv eq'⟩
    have hJ' : ∀ (g : S') [IsLocalization.Away g K'], algebraMap S₁ S' f₁ = g →
        (IsAdmissible k c ((extendSubmodule S' L₁).map (divPow K' g n m)) ↔
          J ≤ RingHom.ker (algebraMap R₁ R')) := fun g _ hg => by
      subst hg
      exact hJ R' S' K' hK'
    refine Iff.trans ⟨?_, fun h => ?_⟩ (hJ' _ hmapf)
    · rintro ⟨L, hL, hLN, -, hadm⟩
      rwa [(hσ'.twistSubmodule_inj (fun x => (map_pow (algebraMap S S') f _).symm ▸ hL x)
        (fun x => (map_pow (algebraMap S S') f _).symm ▸ hL' x)).1 (hLN.trans hext.symm)] at hadm
    · exact ⟨_, hL', hext, hfr, h⟩
  constructor
  · intro h a ha
    obtain ⟨L, hL, hLN, hrest⟩ := h
    have hker := (hI R' S').1 ⟨L, fun x => (map_pow (algebraMap S S') f _).symm ▸ hL x, hLN⟩
    exact (Ideal.Quotient.lift_mk I (algebraMap R R') _).symm.trans
      ((key hker).1 ⟨L, hL, hLN, hrest⟩ ha)
  · intro h
    have hker : I ≤ RingHom.ker (algebraMap R R') := fun a ha => h (by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
      exact J.zero_mem)
    refine (key hker).2 fun y hy => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [RingHom.mem_ker]
    exact (Ideal.Quotient.lift_mk I (algebraMap R R') fun a ha => hker ha).trans (h hy)


end BeilinsonDrinfeldGrassmannian
