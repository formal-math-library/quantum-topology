import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.CoherentAbelian
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.Intersections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherenceCriterion
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TotalisationNatural
import Mathlib.Algebra.Homology.CommSq

/-!
# Quasi-coherent modules

The sections of a module localise along an inclusion of opens at a function `g` if, up to powers of
`g`, sections of the smaller open extend and sections that vanish there are zero.  A module is
quasi-coherent if this holds for all functions that cut out smaller opens.  Quasi-coherent modules
are closed under kernels, cokernels and extensions, and coherent modules are quasi-coherent.

## Main definitions

* `FurtherTheory.Localizes`
* `FurtherTheory.isQuasiCoherent`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram ZeroObject

noncomputable section

namespace FurtherTheory

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {U V : P}

/-- The sections on `V` are those on `U` up to powers of `g`. -/
structure Localizes (M : X.Modules) (h : U ≤ V) (g : X.ring U) : Prop where
  exists_totRes_eq (y : Tot M V) : ∃ (n : ℕ) (z : Tot M U), totRes M h z = X.res h g ^ n • y
  exists_smul_eq_zero (z : Tot M U) (hz : totRes M h z = 0) : ∃ n : ℕ, g ^ n • z = 0

section Exact

variable {S : ShortComplex X.Modules}

theorem totMap_comp_eq_zero (U : P) (x : Tot S.X₁ U) : totMap U S.g (totMap U S.f x) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (S.map (totFunctor U)).zero) x

theorem exists_totMap_eq (hS : S.Exact) (U : P) (y : Tot S.X₂ U) (hy : totMap U S.g y = 0) :
    ∃ x : Tot S.X₁ U, totMap U S.f x = y :=
  (ShortComplex.moduleCat_exact_iff _).1 (hS.map (totFunctor U)) y hy

theorem totMap_injective {M N : X.Modules} (φ : M ⟶ N) [Mono φ] (U : P) :
    Function.Injective (totMap U φ) :=
  (ModuleCat.mono_iff_injective ((totFunctor U).map φ)).1 inferInstance

theorem totMap_surjective {M N : X.Modules} (φ : M ⟶ N) [Epi φ] (U : P) :
    Function.Surjective (totMap U φ) :=
  (ModuleCat.epi_iff_surjective ((totFunctor U).map φ)).1 inferInstance

end Exact

/-- Composites on the sections of an open. -/
theorem totMap_comp_apply {L M N : X.Modules} (U : P) (φ : L ⟶ M) (ψ : M ⟶ N) (y : Tot L U) :
    totMap U (φ ≫ ψ) y = totMap U ψ (totMap U φ y) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((totFunctor U).map_comp φ ψ)) y

namespace Localizes

variable {S : ShortComplex X.Modules} {h : U ≤ V} {g : X.ring U}

/-- Restriction of a multiple by a power. -/
theorem totRes_pow_smul (M : X.Modules) (h : U ≤ V) (g : X.ring U) (n : ℕ) (z : Tot M U) :
    totRes M h (g ^ n • z) = X.res h g ^ n • totRes M h z :=
  (LinearMap.map_smulₛₗ _ _ _).trans (congrArg (· • totRes M h z) (map_pow (X.res h) g n))

/-- Kernels localise. -/
theorem kernel (hS : S.Exact) [Mono S.f] (h₂ : Localizes S.X₂ h g) (h₃ : Localizes S.X₃ h g) :
    Localizes S.X₁ h g where
  exists_totRes_eq y := by
    obtain ⟨n, z, hz⟩ := h₂.exists_totRes_eq (totMap V S.f y)
    obtain ⟨m, hm⟩ := h₃.exists_smul_eq_zero (totMap U S.g z) (by
      rw [← totRes_totMap, hz, map_smul, totMap_comp_eq_zero, smul_zero])
    obtain ⟨x, hx⟩ := exists_totMap_eq hS U (g ^ m • z) (by rw [map_smul, hm])
    refine ⟨m + n, x, totMap_injective S.f V ?_⟩
    rw [totRes_totMap, hx, totRes_pow_smul, hz, map_smul, smul_smul, pow_add]
  exists_smul_eq_zero z hz := by
    obtain ⟨n, hn⟩ := h₂.exists_smul_eq_zero (totMap U S.f z)
      (by rw [← totRes_totMap, hz, map_zero])
    exact ⟨n, totMap_injective S.f U (by rw [map_smul, hn, map_zero])⟩

/-- Cokernels localise. -/
theorem cokernel (hS : S.Exact) [Epi S.g] (h₁ : Localizes S.X₁ h g) (h₂ : Localizes S.X₂ h g) :
    Localizes S.X₃ h g where
  exists_totRes_eq y := by
    obtain ⟨y, rfl⟩ := totMap_surjective S.g V y
    obtain ⟨n, z, hz⟩ := h₂.exists_totRes_eq y
    exact ⟨n, totMap U S.g z, by rw [← totRes_totMap, hz, map_smul]⟩
  exists_smul_eq_zero z hz := by
    obtain ⟨z, rfl⟩ := totMap_surjective S.g U z
    obtain ⟨x, hx⟩ := exists_totMap_eq hS V (totRes S.X₂ h z) (by rw [totRes_totMap, hz])
    obtain ⟨n, w, hw⟩ := h₁.exists_totRes_eq x
    obtain ⟨m, hm⟩ := h₂.exists_smul_eq_zero (g ^ n • z - totMap U S.f w) (by
      rw [map_sub, totRes_pow_smul, ← totRes_totMap, hw, map_smul, hx, sub_self])
    refine ⟨m + n, ?_⟩
    have h0 := congrArg (totMap U S.g) hm
    rwa [map_smul, map_sub, totMap_comp_eq_zero, sub_zero, map_smul, map_zero, smul_smul,
      ← pow_add] at h0

/-- Extensions localise. -/
theorem extension (hS : S.ShortExact) (h₁ : Localizes S.X₁ h g) (h₃ : Localizes S.X₃ h g) :
    Localizes S.X₂ h g where
  exists_totRes_eq y := by
    have := hS.epi_g
    obtain ⟨n, z, hz⟩ := h₃.exists_totRes_eq (totMap V S.g y)
    obtain ⟨z, rfl⟩ := totMap_surjective S.g U z
    obtain ⟨x, hx⟩ := exists_totMap_eq hS.exact V (X.res h g ^ n • y - totRes S.X₂ h z) (by
      rw [map_sub, map_smul, ← hz, totRes_totMap, sub_self])
    obtain ⟨m, w, hw⟩ := h₁.exists_totRes_eq x
    refine ⟨m + n, g ^ m • z + totMap U S.f w, ?_⟩
    rw [map_add, totRes_pow_smul, ← totRes_totMap, hw, map_smul, hx, smul_sub, add_sub_cancel,
      smul_smul, pow_add]
  exists_smul_eq_zero z hz := by
    obtain ⟨n, hn⟩ := h₃.exists_smul_eq_zero (totMap U S.g z)
      (by rw [← totRes_totMap, hz, map_zero])
    obtain ⟨x, hx⟩ := exists_totMap_eq hS.exact U (g ^ n • z) (by rw [map_smul, hn])
    have := hS.mono_f
    obtain ⟨m, hm⟩ := h₁.exists_smul_eq_zero x (totMap_injective S.f V (by
      rw [totRes_totMap, hx, totRes_pow_smul, hz, smul_zero, map_zero]))
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_smul, ← hx, ← map_smul, hm, map_zero]

/-- The function may be replaced by a multiple. -/
theorem of_mul {M : X.Modules} {g' u : X.ring U} (hg : g' = u * g) (hM : Localizes M h g) :
    Localizes M h g' where
  exists_totRes_eq y := by
    obtain ⟨n, z, hz⟩ := hM.exists_totRes_eq y
    exact ⟨n, u ^ n • z, by
      rw [totRes_pow_smul, hz, smul_smul, hg, map_mul, mul_pow]⟩
  exists_smul_eq_zero z hz := by
    obtain ⟨n, hn⟩ := hM.exists_smul_eq_zero z hz
    exact ⟨n, by rw [hg, mul_pow, mul_smul, hn, smul_zero]⟩

end Localizes

/-- In terms of Mathlib's localised modules. -/
theorem Localizes.isLocalizedModule {M : X.Modules} {h : U ≤ V} {g : X.ring U}
    (hM : Localizes M h g)
    (hg : letI := (X.res h).toRingHom.toAlgebra; IsLocalization.Away g (X.ring V)) :
    IsLocalizedModule (Submonoid.powers g) (totResHom M h).hom := by
  let := (X.res h).toRingHom.toAlgebra
  refine ⟨?_, fun y => ?_, fun {y₁ y₂} hy => ?_⟩
  · rintro ⟨_, n, rfl⟩
    obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := X.ring V) g).pow n
    refine (Module.End.isUnit_iff _).2 (Function.bijective_iff_has_inverse.2
      ⟨fun y => (u⁻¹ : (X.ring V)ˣ) • (show Tot M V from y), fun y => ?_, fun y => ?_⟩)
    · show (u⁻¹ : (X.ring V)ˣ) • (X.res h (g ^ n) • (show Tot M V from y)) = _
      rw [map_pow, show (X.res h g) ^ n = (u : X.ring V) from hu.symm, ← Units.smul_def,
        inv_smul_smul]
    · show X.res h (g ^ n) • ((u⁻¹ : (X.ring V)ˣ) • (show Tot M V from y)) = _
      rw [map_pow, show (X.res h g) ^ n = (u : X.ring V) from hu.symm, ← Units.smul_def,
        smul_inv_smul]
  · obtain ⟨n, z, hz⟩ := hM.exists_totRes_eq y
    refine ⟨⟨z, ⟨_, n, rfl⟩⟩, ?_⟩
    rw [← map_pow] at hz
    exact hz.symm
  · change Tot M U at y₁ y₂
    obtain ⟨n, hn⟩ := hM.exists_smul_eq_zero (y₁ - y₂)
      ((map_sub (totRes M h) _ _).trans (sub_eq_zero.2 hy))
    exact ⟨⟨_, n, rfl⟩, sub_eq_zero.1 ((smul_sub (g ^ n) y₁ y₂).symm.trans hn)⟩

/-- Coherent modules localise at a function that cuts out the smaller open. -/
theorem localizes_of_isCoherent {M : X.Modules} (hM : IsCoherent M) (h : U ≤ V) (g : X.ring U)
    (hg : letI := (X.res h).toRingHom.toAlgebra; IsLocalization.Away g (X.ring V)) :
    Localizes M h g := by
  have := hM.isLocalizedModule_totRes h g hg
  refine ⟨fun y => ?_, fun z hz => ?_⟩
  · obtain ⟨⟨z, ⟨_, n, rfl⟩⟩, hz⟩ :=
      IsLocalizedModule.surj (Submonoid.powers g) (totResHom M h).hom y
    refine ⟨n, z, ?_⟩
    rw [← map_pow]
    exact hz.symm
  · obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g)
      (totResHom M h).hom).1 hz
    exact ⟨n, hn⟩

/-- **Quasi-coherent modules**: on a smaller open the sections are localised. -/
def isQuasiCoherent (X : GradedRingDiagram P) : ObjectProperty X.Modules := fun M =>
  ∀ ⦃U V : P⦄ (h : U ≤ V) (g : X.ring U), IsCutOut V g → Localizes M h g

theorem isQuasiCoherent_of_isCoherent {M : X.Modules} (hM : IsCoherent M) : isQuasiCoherent X M :=
  fun _ _ h g hg => localizes_of_isCoherent hM h g (hg.isLocalization h)

section Closure

variable (X)

instance : (isQuasiCoherent X).ContainsZero :=
  ⟨0, isZero_zero _, isQuasiCoherent_of_isCoherent (IsCoherent.of_isZero (isZero_zero _))⟩

instance : (isQuasiCoherent X).IsClosedUnderExtensions :=
  ⟨fun hS h₁ h₃ _ _ h g hg => (h₁ h g hg).extension hS (h₃ h g hg)⟩

instance : (isQuasiCoherent X).IsClosedUnderCokernels := ⟨fun _ ⟨f, k, hk, hf⟩ _ _ h g hg => by
  have : Epi k.π := Cofork.IsColimit.epi hk
  exact Localizes.cokernel (S := ShortComplex.mk f k.π k.condition)
    (ShortComplex.exact_of_g_is_cokernel _ (IsColimit.ofIsoColimit hk (Cofork.ext (Iso.refl _))))
    (hf.1 h g hg) (hf.2 h g hg)⟩

instance : (isQuasiCoherent X).IsClosedUnderKernels := ⟨fun _ ⟨f, k, hk, hf⟩ _ _ h g hg => by
  have : Mono k.ι := Fork.IsLimit.mono hk
  exact Localizes.kernel (S := ShortComplex.mk k.ι f k.condition)
    (ShortComplex.exact_of_f_is_kernel _ (IsLimit.ofIsoLimit hk (Fork.ext (Iso.refl _))))
    (hf.1 h g hg) (hf.2 h g hg)⟩

instance : (isQuasiCoherent X).IsClosedUnderIsomorphisms := ⟨fun e hM _ _ h g hg =>
  Localizes.kernel (S := ShortComplex.mk e.inv (0 : _ ⟶ (0 : X.Modules)) comp_zero)
    ((ShortComplex.exact_iff_epi _ rfl).2 (inferInstanceAs (Epi e.inv))) (hM h g hg)
    (isQuasiCoherent_of_isCoherent (IsCoherent.of_isZero (isZero_zero _)) h g hg)⟩

instance : (isQuasiCoherent X).IsClosedUnderFiniteProducts :=
  isClosedUnderFiniteProducts_of_biprod _ fun _ _ h h' => ObjectProperty.prop_biprod _ h h'

end Closure

/-- Pullbacks of quasi-coherent modules are quasi-coherent. -/
theorem isQuasiCoherent_pullback {M N L : X.Modules} (hM : isQuasiCoherent X M)
    (hN : isQuasiCoherent X N) (hL : isQuasiCoherent X L) (f : M ⟶ L) (g : N ⟶ L) :
    isQuasiCoherent X (pullback f g) :=
  (isQuasiCoherent X).prop_of_isLimit_kernelFork
    (IsPullback.of_hasPullback f g).isLimitKernelFork ((isQuasiCoherent X).prop_biprod hM hN) hL

/-- Images of maps of quasi-coherent modules are quasi-coherent. -/
theorem isQuasiCoherent_image {M N : X.Modules} (hM : isQuasiCoherent X M)
    (hN : isQuasiCoherent X N) (f : M ⟶ N) : isQuasiCoherent X (Abelian.image f) :=
  (isQuasiCoherent X).prop_kernel _ hN ((isQuasiCoherent X).prop_cokernel f hM hN)

/-- A quasi-coherent module with finite sections is coherent. -/
theorem isCoherent_of_finite [IsNoetherianFlat X] [HasCuts X] {M : X.Modules}
    (hM : isQuasiCoherent X M) (h : ∀ U, Module.Finite (X.ring U) (Tot M U)) : IsCoherent M := by
  refine isCoherent_of_finite_of_isLocalized h fun {U V} h => ?_
  obtain ⟨g, hg⟩ := HasCuts.exists_isCutOut (X := X) h
  exact ⟨g, hg.isLocalization h, (hM h g hg).isLocalizedModule (hg.isLocalization h)⟩

end FurtherTheory

end
