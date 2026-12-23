/-
Holonomic modules near a generic point of their support.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GenericConnection
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.KashiwaraDimension
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.KashiwaraEquivalence
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.ModuleBaseChange
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SameOrder
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SliceLocalization
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SupportTorsion
import Canon.Lemmas.ClassicalLanglands.LocalFrame.FrameLocalization
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Slice
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.RingTheory.KaehlerTrdeg

/-!
# A holonomic module is a connection near a generic point of its support

For a module of characteristic dimension at most `n` over the differential operators of a smooth
algebra with `n` coordinates and a minimal prime `p` of its support over the functions, there is a
basic open neighbourhood of `p` with coordinates adapted to `p` on which the module is killed by
powers of the coordinates vanishing on `p`, the kernel of these is holonomic and free of finite
rank over the functions of the closed subset, and is simple if the module is.

## Main results

* `DerivedGeometry.CoordinateSystem.ringKrullDim_eq`
* `DerivedGeometry.CoordinateSystem.exists_adapted_support`
-/

noncomputable section

universe u

/-- Localising away from `x * y` is localising away from `y` after localising away from `x`. -/
theorem IsLocalization.Away.away_algebraMap_of_mul {A B C : Type*} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : A)
    [IsLocalization.Away x B] [IsLocalization.Away (x * y) C] :
    IsLocalization.Away (algebraMap A B y) C := by
  refine IsLocalization.Away.mk _ ?_ (fun z => ?_) (fun a b hab => ?_)
  · rw [← IsScalarTower.algebraMap_apply]
    exact IsLocalization.Away.isUnit_of_dvd (S := C) (x * y) (dvd_mul_left y x)
  · obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (x * y) z
    obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := B) x).exists_left_inv
    refine ⟨m, algebraMap A B a * u ^ m, ?_⟩
    have hu' : algebraMap B C u * algebraMap A C x = 1 := by
      rw [IsScalarTower.algebraMap_apply A B C, ← map_mul, hu, map_one]
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← ha,
      map_mul, mul_pow]
    calc z * algebraMap A C y ^ m
        = z * algebraMap A C y ^ m * (algebraMap B C u * algebraMap A C x) ^ m := by
          rw [hu', one_pow, mul_one]
      _ = _ := by ring
  · obtain ⟨⟨a', _, i, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers x) a
    obtain ⟨⟨b', _, j, rfl⟩, hb⟩ := IsLocalization.surj (Submonoid.powers x) b
    have he : algebraMap A C (a' * x ^ j) = algebraMap A C (b' * x ^ i) := by
      simp only [IsScalarTower.algebraMap_apply A B C, map_mul, ← ha, ← hb, hab]
      ring
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (x * y) he
    refine ⟨m, ((IsLocalization.Away.algebraMap_isUnit (S := B) x).pow (m + i + j)).mul_left_cancel
      ?_⟩
    have hm' := congrArg (algebraMap A B) hm
    simp only [map_mul, map_pow, mul_pow] at hm' ha hb ⊢
    rw [← ha, ← hb] at hm'
    linear_combination hm'

namespace DerivedGeometry.CoordinateSystem

open MvPolynomial

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- An affine domain with `n` coordinates has dimension `n`. -/
theorem ringKrullDim_eq [IsDomain A] [Algebra.FiniteType k A] {n : ℕ}
    (c : CoordinateSystem k A (Fin n)) : ringKrullDim A = n := by
  let K := FractionRing A
  have : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A K
  have : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  have hA : Algebra.trdeg k A = n := by
    rw [← Algebra.trdeg_eq_of_kaehlerBasis k (c.localization (nonZeroDivisors A) K).basis,
      ← trdeg_add_eq k A (A := K), trdeg_eq_zero (R := A), add_zero]
  exact Algebra.FiniteType.ringKrullDim_eq_of_trdeg_eq k hA

/-- Localised coordinates cut out the extension of the ideal of a coordinate subspace. -/
theorem subspaceIdeal_localization {k B C ι κ : Type*} [CommRing k] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] [Algebra B C] [IsScalarTower k B C] (T : Submonoid B)
    [IsLocalization T C] (c : CoordinateSystem k B (ι ⊕ κ)) :
    (c.localization T C).subspaceIdeal = c.subspaceIdeal.map (algebraMap B C) := by
  rw [subspaceIdeal, subspaceIdeal, Ideal.map_span, ← Set.range_comp]
  rfl

variable {r d : ℕ} (c' : CoordinateSystem k A (Fin r ⊕ Fin d))
  (M : Type u) [AddCommGroup M] [Module (differentialOperators k A) M]

/-- Functions of a coordinate subspace acting on the kernel of its equations. -/
abbrev kernelModule : Module (A ⧸ c'.subspaceIdeal) (c'.slice.kernel M) :=
  Module.compHom _ c'.quotient.differentialFrame.coeff

variable {c' M}

theorem hasCharDimLE_kernel [Algebra.FiniteType k A] {n : ℕ} (c : CoordinateSystem k A (Fin n))
    (hn : r + d = n) (hM : c.differentialFrame.HasCharDimLE M n) (htor : c'.slice.IsTorsion M) :
    c'.quotient.differentialFrame.HasCharDimLE (c'.slice.kernel M) r := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  let : Module ℚ M := Module.compHom M (c.differentialFrame.coeff.comp (algebraMap ℚ A))
  refine (DifferentialFrame.Slice.hasCharDimLE_iff htor r).1 ?_
  subst hn
  exact DifferentialFrame.HasCharDimLE.of_orderLT_eq (Φ := c.differentialFrame)
    (Ψ := (c'.reindex finSumFinEquiv).differentialFrame) (M := M) rfl
    (c.orderLT_differentialFrame_eq (c'.reindex finSumFinEquiv)) hM

/-- The kernel is free of finite rank over the functions of the subspace after inverting one of
them. -/
theorem exists_finite_free_kernel [Algebra.FiniteType k A] [c'.subspaceIdeal.IsPrime]
    (hker : c'.quotient.differentialFrame.HasCharDimLE (c'.slice.kernel M) r) :
    letI := kernelModule c' M
    ∃ a : A ⧸ c'.subspaceIdeal, a ≠ 0 ∧
      Module.Finite (Localization.Away a) (LocalizedModule.Away a (c'.slice.kernel M)) ∧
      Module.Free (Localization.Away a) (LocalizedModule.Away a (c'.slice.kernel M)) := by
  let := kernelModule c' M
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Algebra.FiniteType k (A ⧸ c'.subspaceIdeal) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  obtain ⟨G, hG, hd⟩ := hker.exists_isGood
  rw [G.dimLE_iff] at hd
  have hdim := c'.quotient.ringKrullDim_eq
  refine hG.exists_finite_free_localizedModule (fun _ _ => rfl) (hdim ▸ hd) ?_
  rw [hdim]
  exact WithBot.coe_inj.not.2 (ENat.natCast_ne_top r)

variable {n : ℕ} [Algebra.Smooth k A] (c : CoordinateSystem k A (Fin n))
  (hM : c.differentialFrame.HasCharDimLE M n) (p : Ideal A) [p.IsPrime]
  (hp : ∃ m : M, ∀ s ∉ p, c.differentialFrame.coeff s • m ≠ 0)
  (hmin : ∀ q : Ideal A, q.IsPrime → q ≤ p →
    (∃ m : M, ∀ s ∉ q, c.differentialFrame.coeff s • m ≠ 0) → q = p)

include hM hp hmin in
/-- **A holonomic module near a generic point of its support.** -/
theorem exists_adapted_support :
    ∃ (g : A) (r d : ℕ) (h : Fin r ⊕ Fin d → A), g ∉ p ∧ r + d = n ∧ (∀ j, h (.inr j) ∈ p) ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
        [IsLocalization.Away g B], ∃ c' : CoordinateSystem k B (Fin r ⊕ Fin d),
          (∀ i, c'.coord i = algebraMap A B (h i)) ∧
          c'.subspaceIdeal = p.map (algebraMap A B) ∧
          ∀ (ψ : differentialOperators k A →+* differentialOperators k B) (M' : Type u)
            [AddCommGroup M'] [Module (differentialOperators k B) M'] (ℓ : M →+ M'),
            DifferentialFrame.IsModuleLocalization (Submonoid.powers g) c.differentialFrame
              (c.localization (Submonoid.powers g) B).differentialFrame ψ ℓ →
            letI := kernelModule c' M'
            Nontrivial M' ∧ c'.slice.IsTorsion M' ∧
              c'.quotient.differentialFrame.HasCharDimLE (c'.slice.kernel M') r ∧
              Module.Finite (B ⧸ c'.subspaceIdeal) (c'.slice.kernel M') ∧
              Module.Free (B ⧸ c'.subspaceIdeal) (c'.slice.kernel M') ∧
              (IsSimpleModule (differentialOperators k A) M →
                IsSimpleModule (differentialOperators k (B ⧸ c'.subspaceIdeal))
                  (c'.slice.kernel M')) := by
  classical
  obtain ⟨g₀, r, d, h, hg₀, hn, hhp, H⟩ := c.exists_adapted p
  obtain ⟨T, hT⟩ := hM.1.fg_top
  obtain ⟨g₁, hg₁, hkill⟩ :=
    DifferentialFrame.exists_notMem_forall_pow_smul_eq_zero hmin T (fun j => h (.inr j)) hhp
  have hg' : g₀ * g₁ ∉ p := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hg₀ hg₁
  -- adapted coordinates and the kernel on `D(g₀g₁)`
  let B₀ := Localization.Away g₀
  let B₁ := Localization.Away (g₀ * g₁)
  let : Algebra B₀ B₁ := (IsLocalization.Away.lift (S := B₀) g₀ (g := algebraMap A B₁)
    (IsLocalization.Away.isUnit_of_dvd (g₀ * g₁) (dvd_mul_right g₀ g₁))).toAlgebra
  have : IsScalarTower A B₀ B₁ := .of_algebraMap_eq fun a =>
    (IsLocalization.Away.lift_eq (S := B₀) g₀ (g := algebraMap A B₁) _ a).symm
  have : IsScalarTower k B₀ B₁ := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k A B₁, IsScalarTower.algebraMap_apply A B₀ B₁,
      ← IsScalarTower.algebraMap_apply k A B₀]
  have : IsLocalization.Away (algebraMap A B₀ g₁) B₁ :=
    IsLocalization.Away.away_algebraMap_of_mul g₀ g₁
  obtain ⟨c₀, hc₀, hJ₀⟩ := H B₀
  let c₁ := c₀.localization (Submonoid.powers (algebraMap A B₀ g₁)) B₁
  have hc₁ : ∀ i, c₁.coord i = algebraMap A B₁ (h i) := fun i => by
    show algebraMap B₀ B₁ (c₀.coord i) = _
    rw [hc₀, ← IsScalarTower.algebraMap_apply]
  have hJ₁ : c₁.subspaceIdeal = p.map (algebraMap A B₁) := by
    rw [subspaceIdeal_localization, hJ₀, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have : c₁.subspaceIdeal.IsPrime := hJ₁ ▸ IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers (g₀ * g₁)) B₁ p ‹_› ((Ideal.disjoint_powers_iff_notMem_of_isPrime _).2 hg')
  have : Algebra.FiniteType k B₁ := Algebra.FiniteType.trans (S := A) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (g₀ * g₁)) B₁)
  obtain ⟨M₁, _, _, ℓ₁, hℓ₁⟩ :=
    (c.isFrameLocalization_localizationHom (Submonoid.powers (g₀ * g₁)) B₁
      ).exists_isModuleLocalization M
  have htor₁ : c₁.slice.IsTorsion M₁ := c₁.slice.isTorsion_of_span_eq_top
    (hℓ₁.span_image_eq_top hT) fun _ ⟨t, ht, e⟩ j => by
      obtain ⟨N, hN⟩ := hkill t ht j
      refine ⟨N, hℓ₁.coeff_smul_injective (Submonoid.mem_powers (g₀ * g₁)) ?_⟩
      show (c.localization (Submonoid.powers (g₀ * g₁)) B₁).differentialFrame.coeff _ •
        (c.localization (Submonoid.powers (g₀ * g₁)) B₁).differentialFrame.coeff
          (c₁.coord (.inr j) ^ N) • _ =
        (c.localization (Submonoid.powers (g₀ * g₁)) B₁).differentialFrame.coeff _ • (0 : M₁)
      rw [hc₁, ← map_pow (algebraMap A B₁), ← e, hℓ₁.coeff_smul, hℓ₁.coeff_smul, smul_zero,
        ← mul_smul, ← map_mul, mul_assoc, map_mul, mul_smul, hN, smul_zero, map_zero]
  obtain ⟨a, ha, hfin, hfree⟩ := exists_finite_free_kernel (c' := c₁) (M := M₁)
    (hasCharDimLE_kernel (c.localization (Submonoid.powers (g₀ * g₁)) B₁) hn
      (hℓ₁.hasCharDimLE hM) htor₁)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨l, a₀, hl⟩ := IsLocalization.Away.surj (g₀ * g₁) b
  have hunit : ∀ i : ℕ, IsUnit (algebraMap A B₁ (g₀ * g₁) ^ i) := fun i =>
    IsLocalization.Away.algebraMap_pow_isUnit _ i
  have ha₀ : a₀ ∉ p := fun hm => ha <| Ideal.Quotient.eq_zero_iff_mem.2 <| by
    rw [hJ₁, ← Ideal.mul_unit_mem_iff_mem _ (hunit l), hl]
    exact Ideal.mem_map_of_mem _ hm
  have hg : g₀ * g₁ * a₀ ∉ p := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hg' ha₀
  refine ⟨g₀ * g₁ * a₀, r, d, h, hg, hn, hhp, fun B _ _ _ _ _ => ?_⟩
  let : Algebra B₁ B := (IsLocalization.Away.lift (S := B₁) (g₀ * g₁) (g := algebraMap A B)
    (IsLocalization.Away.isUnit_of_dvd (g₀ * g₁ * a₀) (dvd_mul_right _ a₀))).toAlgebra
  have : IsScalarTower A B₁ B := .of_algebraMap_eq fun a =>
    (IsLocalization.Away.lift_eq (S := B₁) (g₀ * g₁) (g := algebraMap A B) _ a).symm
  have : IsScalarTower k B₁ B := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k A B, IsScalarTower.algebraMap_apply A B₁ B,
      ← IsScalarTower.algebraMap_apply k A B₁]
  have : IsLocalization.Away (algebraMap A B₁ a₀) B :=
    IsLocalization.Away.away_algebraMap_of_mul (g₀ * g₁) a₀
  have : IsLocalization.Away b B := IsLocalization.Away.of_associated
    (show Associated (algebraMap A B₁ a₀) b from hl ▸ associated_mul_unit_left b _ (hunit l))
  let c' := c₁.localization (Submonoid.powers b) B
  have hJ : c'.subspaceIdeal = c₁.subspaceIdeal.map (algebraMap B₁ B) :=
    subspaceIdeal_localization _ c₁
  refine ⟨c', fun i => ?_, ?_, fun ψ M' _ _ ℓ hℓ => ?_⟩
  · show algebraMap B₁ B (c₁.coord i) = _
    rw [hc₁, ← IsScalarTower.algebraMap_apply]
  · rw [hJ, hJ₁, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let := kernelModule c' M'
  let : Algebra ℚ B := ((algebraMap k B).comp (algebraMap ℚ k)).toAlgebra
  let : Module ℚ M' := Module.compHom M'
    ((c.localization (Submonoid.powers (g₀ * g₁ * a₀)) B).differentialFrame.coeff.comp
      (algebraMap ℚ B))
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (g₀ * g₁ * a₀)) B)
  have hχ : DifferentialFrame.IsFrameLocalization (Submonoid.powers b)
      (c.localization (Submonoid.powers (g₀ * g₁)) B₁).differentialFrame
      (c.localization (Submonoid.powers (g₀ * g₁ * a₀)) B).differentialFrame
      ((c.localization (Submonoid.powers (g₀ * g₁)) B₁).localizationHom (Submonoid.powers b) B) :=
    by
    rw [← c.localization_localization (C := B) (Submonoid.powers (g₀ * g₁)) (Submonoid.powers b)
      (Submonoid.powers (g₀ * g₁ * a₀))]
    exact isFrameLocalization_localizationHom _ _ _
  obtain ⟨ℓ₂, hℓ₂, -⟩ := hℓ₁.exists_factor hℓ hχ fun s ⟨i, hi⟩ => by
    refine ⟨b ^ i, ⟨i, rfl⟩, ?_⟩
    subst hi
    rw [map_pow, map_mul, ← hl]
    refine pow_dvd_pow_of_dvd ?_ i
    rw [mul_left_comm]
    have hu := (hunit 1).mul (hunit l)
    rw [pow_one] at hu
    exact hu.mul_right_dvd.2 dvd_rfl
  have hcoord : ∀ j, c'.slice.coord j = algebraMap B₁ B (c₁.slice.coord j) := fun _ => rfl
  have htor : c'.slice.IsTorsion M' :=
    c₁.slice.isTorsion_of_isModuleLocalization c'.slice hcoord hℓ₂ rfl rfl htor₁
  let : Algebra (B₁ ⧸ c₁.subspaceIdeal) (B ⧸ c'.subspaceIdeal) :=
    (Ideal.quotientMap c'.subspaceIdeal (algebraMap B₁ B)
      (Ideal.map_le_iff_le_comap.1 hJ.ge)).toAlgebra
  have : IsLocalization (Submonoid.powers (Ideal.Quotient.mk c₁.subspaceIdeal b))
      (B ⧸ c'.subspaceIdeal) := by
    rw [← Submonoid.map_powers]
    exact IsLocalization.of_surjective (Submonoid.powers b) B (Ideal.Quotient.mk _)
      Ideal.Quotient.mk_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective rfl
      (by rw [Ideal.mk_ker, Ideal.mk_ker, hJ])
  let := kernelModule c₁ M₁
  let : Module (B₁ ⧸ c₁.subspaceIdeal) (c'.slice.kernel M') :=
    Module.compHom _ (algebraMap (B₁ ⧸ c₁.subspaceIdeal) (B ⧸ c'.subspaceIdeal))
  have : IsScalarTower (B₁ ⧸ c₁.subspaceIdeal) (B ⧸ c'.subspaceIdeal) (c'.slice.kernel M') :=
    ⟨fun x y z => by
      show (algebraMap _ _ x * y) • z = _
      rw [mul_smul]
      rfl⟩
  have hloc := c₁.slice.isLocalizedModule_kernelMap c'.slice hcoord hℓ₂ rfl rfl
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [show (Submonoid.powers b).map c₁.slice.proj =
    Submonoid.powers (Ideal.Quotient.mk c₁.subspaceIdeal b) from Submonoid.map_powers _ _] at hloc
  obtain ⟨hfin', hfree'⟩ := IsLocalizedModule.finite_free_of_localizedModule
    (A' := B ⧸ c'.subspaceIdeal) (N := c₁.slice.kernel M₁) (N' := c'.slice.kernel M')
    (Submonoid.powers (Ideal.Quotient.mk c₁.subspaceIdeal b))
    ({ c₁.slice.kernelMap c'.slice hcoord hℓ₂ rfl rfl with
      map_smul' := c₁.slice.kernelMap_smul c'.slice hcoord hℓ₂ rfl rfl (fun _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) } : c₁.slice.kernel M₁ →ₗ[B₁ ⧸ c₁.subspaceIdeal]
          c'.slice.kernel M')
  have hnt : Nontrivial M' := by
    obtain ⟨m, hm⟩ := hp
    exact hℓ.nontrivial (m := m) fun s ⟨i, hi⟩ => hm s fun hs =>
      hg (Ideal.IsPrime.mem_of_pow_mem ‹_› i (by subst hi; exact hs))
  refine ⟨hnt, htor, hasCharDimLE_kernel _ hn (hℓ.hasCharDimLE hM) htor, hfin', hfree',
    fun hs => ?_⟩
  exact (DifferentialFrame.Slice.isSimpleModule_iff htor).1 hℓ.isSimpleModule

end DerivedGeometry.CoordinateSystem
