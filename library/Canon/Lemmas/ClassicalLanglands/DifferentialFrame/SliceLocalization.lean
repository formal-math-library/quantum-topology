/-
Kernels of slices along localisations.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Kashiwara
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.LocalizationProperties
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Module

/-!
# Localisation commutes with Kashiwara's kernel

For slices of frames over `R` and over a localisation of `R` with the same functions cutting them
out, a module killed by powers of these functions stays so in the localisation, and the kernel of
the localised module is the localisation of the kernel over the functions of the slice.

## Main results

* `DifferentialFrame.Slice.isTorsion_of_isModuleLocalization`
* `DifferentialFrame.Slice.isLocalizedModule_kernelMap`
* `IsLocalizedModule.finite_free_of_localizedModule`
-/

noncomputable section

universe u v u' v' w

/-- A localised module is finite free over any localisation of the ring when the standard one
is. -/
theorem IsLocalizedModule.finite_free_of_localizedModule {A A' : Type*} [CommRing A] [CommRing A']
    [Algebra A A'] (S : Submonoid A) [IsLocalization S A'] {N N' : Type*} [AddCommGroup N]
    [Module A N] [AddCommGroup N'] [Module A N'] [Module A' N'] [IsScalarTower A A' N']
    (f : N →ₗ[A] N') [IsLocalizedModule S f]
    [Module.Finite (Localization S) (LocalizedModule S N)]
    [Module.Free (Localization S) (LocalizedModule S N)] :
    Module.Finite A' N' ∧ Module.Free A' N' := by
  let e := Localization.algEquiv S A'
  let _ : Module (Localization S) N' := Module.compHom N' e.toRingEquiv.toRingHom
  have : IsScalarTower A (Localization S) N' := ⟨fun a x y => by
    show e (a • x) • y = a • e x • y
    rw [map_smul, smul_assoc]⟩
  let i : LocalizedModule S N ≃ₗ[Localization S] N' :=
    (IsLocalizedModule.iso S f).extendScalarsOfIsLocalization S (Localization S)
  let b := ((Module.Free.chooseBasis (Localization S) (LocalizedModule S N)).map i).mapCoeffs
    e.toRingEquiv fun _ _ => rfl
  exact ⟨Module.Finite.of_basis b, Module.Free.of_basis b⟩

namespace DifferentialFrame.Slice

variable {R R' : Type u} {D D' : Type v} [CommRing R] [CommRing R'] [Ring D] [Ring D']
  [Algebra R R'] {R₀ R₀' : Type u'} {D₀ D₀' : Type v'} [CommRing R₀] [CommRing R₀'] [Ring D₀]
  [Ring D₀'] {r s n : ℕ} {Φ : DifferentialFrame R D (r + s)} {Φ₀ : DifferentialFrame R₀ D₀ r}
  {Φ' : DifferentialFrame R' D' (r + s)} {Φ₀' : DifferentialFrame R₀' D₀' r}
  (S₁ : Φ.Slice Φ₀) (S₂ : Φ'.Slice Φ₀') (hcoord : ∀ j, S₂.coord j = algebraMap R R' (S₁.coord j))
  {T : Submonoid R} {Θ : DifferentialFrame R D n} {Θ' : DifferentialFrame R' D' n} {χ : D →+* D'}
  {M M' : Type w} [AddCommGroup M] [Module D M] [AddCommGroup M'] [Module D' M'] {ℓ : M →+ M'}
  (h : IsModuleLocalization T Θ Θ' χ ℓ) (hΘ : Θ.coeff = Φ.coeff) (hΘ' : Θ'.coeff = Φ'.coeff)

include hcoord h hΘ hΘ'

/-- Torsion along the slice passes to localisations. -/
theorem isTorsion_of_isModuleLocalization (hM : S₁.IsTorsion M) : S₂.IsTorsion M' := by
  intro y j
  obtain ⟨t, ht, m, e⟩ := h.surj y
  obtain ⟨p, hp⟩ := hM m j
  refine ⟨p, h.coeff_smul_injective ht ?_⟩
  simp only [smul_zero]
  rw [← hΘ', hcoord, ← map_pow, ← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul, e,
    h.coeff_smul, hΘ, hp, map_zero]

/-- The map of kernels of a localisation. -/
def kernelMap : S₁.kernel M →+ S₂.kernel M' :=
  AddMonoidHom.codRestrict (ℓ.comp (S₁.kernel M).subtype) _ fun u j => by
    show Φ'.coeff (S₂.coord j) • ℓ (u : M) = 0
    rw [hcoord, ← hΘ', h.coeff_smul, hΘ, u.2 j, map_zero]

@[simp]
theorem coe_kernelMap (u : S₁.kernel M) :
    (S₁.kernelMap S₂ hcoord h hΘ hΘ' u : M') = ℓ u :=
  rfl

variable [Algebra R₀ R₀']
  (hproj : ∀ a, S₂.proj (algebraMap R R' a) = algebraMap R₀ R₀' (S₁.proj a))
  [Module R₀ (S₁.kernel M)] (hsmul : ∀ a (u : S₁.kernel M), a • u = Φ₀.coeff a • u)
  [Module R₀' (S₂.kernel M')] (hsmul' : ∀ a (u : S₂.kernel M'), a • u = Φ₀'.coeff a • u)
  [Module R₀ (S₂.kernel M')] [IsScalarTower R₀ R₀' (S₂.kernel M')]

include hproj hsmul hsmul'

theorem kernelMap_smul (a : R₀) (u : S₁.kernel M) :
    S₁.kernelMap S₂ hcoord h hΘ hΘ' (a • u) = a • S₁.kernelMap S₂ hcoord h hΘ hΘ' u := by
  obtain ⟨a, rfl⟩ := S₁.proj_surjective a
  rw [← algebraMap_smul R₀' (S₁.proj a) (S₁.kernelMap S₂ hcoord h hΘ hΘ' u), ← hproj, hsmul,
    hsmul']
  refine Subtype.ext ?_
  rw [coe_kernelMap, coe_coeff_smul, coe_coeff_smul, coe_kernelMap, ← hΘ, ← h.coeff_smul, hΘ']

/-- **The kernel of the localisation is the localisation of the kernel.** -/
theorem isLocalizedModule_kernelMap :
    IsLocalizedModule (T.map S₁.proj) ({ S₁.kernelMap S₂ hcoord h hΘ hΘ' with
      map_smul' := S₁.kernelMap_smul S₂ hcoord h hΘ hΘ' hproj hsmul hsmul' } :
        S₁.kernel M →ₗ[R₀] S₂.kernel M') := by
  have hloc := h.isLocalization
  have hsm : ∀ (a : R) (y : S₂.kernel M'),
      ((S₁.proj a • y : S₂.kernel M') : M') = Φ'.coeff (algebraMap R R' a) • (y : M') :=
    fun a y => by
    rw [← algebraMap_smul R₀', ← hproj, hsmul', coe_coeff_smul]
  have hsm₁ : ∀ (a : R) (u : S₁.kernel M),
      ((S₁.proj a • u : S₁.kernel M) : M) = Φ.coeff a • (u : M) := fun a u => by
    rw [hsmul, coe_coeff_smul]
  have hcan : ∀ t ∈ T, Function.Injective fun y : M' => Φ'.coeff (algebraMap R R' t) • y :=
    fun t ht => hΘ' ▸ h.coeff_smul_injective ht
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, t, ht, rfl⟩
    obtain ⟨v, hv⟩ := (IsLocalization.map_units R' (⟨t, ht⟩ : T)).exists_left_inv
    rw [Module.End.isUnit_iff]
    refine ⟨fun y z hyz => Subtype.ext (hcan t ht ?_), fun y => ?_⟩
    · have := congrArg Subtype.val hyz
      simpa [Module.algebraMap_end_apply, hsm] using this
    · refine ⟨⟨Φ'.coeff v • (y : M'), S₂.coeff_smul_mem_kernel v y.2⟩, Subtype.ext ?_⟩
      simp only [Module.algebraMap_end_apply]
      rw [hsm, ← mul_smul, ← map_mul, mul_comm, hv, map_one, one_smul]
  · intro y
    obtain ⟨t, ht, m, e⟩ := h.surj y
    rw [hΘ'] at e
    have hkill : ∀ j, ∃ t' ∈ T, Φ.coeff t' • Φ.coeff (S₁.coord j) • m = 0 := fun j => by
      rw [← hΘ]
      refine h.exists_of_eq_zero _ ?_
      rw [← h.coeff_smul, ← hcoord, hΘ', ← e, ← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul,
        y.2 j, smul_zero]
    choose t' ht' hkill using hkill
    have hm : Φ.coeff (∏ j, t' j) • m ∈ S₁.kernel M := fun j => by
      classical
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_smul, ← map_mul, ← mul_assoc,
        mul_comm (S₁.coord j) (t' j), mul_comm, map_mul, mul_smul, map_mul, mul_smul, hkill j,
        smul_zero]
    refine ⟨⟨⟨_, hm⟩, ⟨_, (∏ j, t' j) * t, mul_mem (prod_mem fun j _ => ht' j) ht, rfl⟩⟩,
      Subtype.ext ?_⟩
    show ((S₁.proj _ • y : S₂.kernel M') : M') = ℓ (Φ.coeff _ • m)
    rw [hsm, map_mul (algebraMap R R'), map_mul, mul_smul, e, ← hΘ', h.coeff_smul, hΘ]
  · intro u v huv
    have h0 : ℓ ((u : M) - v) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val huv
    obtain ⟨t, ht, e⟩ := h.exists_of_eq_zero _ h0
    refine ⟨⟨_, t, ht, rfl⟩, Subtype.ext ?_⟩
    simp only [Submonoid.smul_def]
    rw [hsm₁, hsm₁, ← sub_eq_zero, ← smul_sub, ← hΘ, e]

end DifferentialFrame.Slice
