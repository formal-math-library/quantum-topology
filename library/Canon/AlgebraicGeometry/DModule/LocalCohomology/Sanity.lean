import Canon.AlgebraicGeometry.DModule.LocalCohomology
import Canon.AlgebraicGeometry.DModule.Basic.Sanity
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

universe u

namespace LocalCohomologySanity

/-- The closed point `Z = V(2) ⊆ Spec ℤ`. -/
def Z2 : Closeds (PrimeSpectrum ℤ) :=
  ⟨PrimeSpectrum.zeroLocus ↑(Ideal.span {(2 : ℤ)}), PrimeSpectrum.isClosed_zeroLocus _⟩

/-- `2` vanishes on `V(2)`. -/
theorem two_mem_vanishingIdeal : (2 : ℤ) ∈ PrimeSpectrum.vanishingIdeal (Z2 : Set _) := by
  unfold Z2
  rw [Closeds.coe_mk, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  exact Ideal.le_radical (Ideal.mem_span_singleton_self 2)

/-- Every section of `ZMod 4` is supported on `V(2)`: a function vanishing there has a power
in `(4)` (nilpotence up to a power, not on the nose: `2 • 1 ≠ 0`). -/
theorem isSupportedIn_zmod4 (v : ZMod 4) : Module.IsSupportedIn (RingHom.id ℤ) Z2 v := by
  intro f hf
  unfold Z2 at hf
  rw [Closeds.coe_mk, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical] at hf
  obtain ⟨m, hm⟩ := hf
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm
  refine ⟨m * 2, ?_⟩
  rw [RingHom.id_apply, pow_mul, ← hc, zsmul_eq_mul]
  simp only [Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
  rw [mul_pow, show (2 : ZMod 4) ^ 2 = 0 by decide, mul_zero, zero_mul]

/-- `Γ_∅(F) = 0`. -/
theorem supportedSections_bot {A E F : Type*} [CommRing A] [Ring E] [AddCommGroup F]
    [Module E F] (ψ : A →+* E) : Submodule.supportedSections ψ ⊥ F = ⊥ := by
  refine eq_bot_iff.2 (iSup₂_le fun N hN v hv => (Submodule.mem_bot E).2 ?_)
  obtain ⟨n, hn⟩ := hN v hv 1 (by simp)
  simpa using hn

/-- `Γ_X(F) = F`. -/
theorem supportedSections_top {A E F : Type*} [CommRing A] [Ring E] [AddCommGroup F]
    [Module E F] (ψ : A →+* E) : Submodule.supportedSections ψ ⊤ F = ⊤ := by
  refine eq_top_iff.2 (le_iSup₂_of_le ⊤ (fun v _ f hf => ?_) le_rfl)
  simp only [Closeds.coe_top, PrimeSpectrum.vanishingIdeal_univ, mem_nilradical] at hf
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, by rw [hn, map_zero, zero_smul]⟩

/-- `Γ_{V(2)}(ZMod 4) = ZMod 4`. -/
theorem supportedSections_zmod4 :
    Submodule.supportedSections (RingHom.id ℤ) Z2 (ZMod 4) = ⊤ :=
  eq_top_iff.2 (le_iSup₂_of_le ⊤ (fun v _ => isSupportedIn_zmod4 v) le_rfl)

/-- `Γ_{V(2)}(ℤ) = 0`. -/
theorem supportedSections_int : Submodule.supportedSections (RingHom.id ℤ) Z2 ℤ = ⊥ := by
  refine eq_bot_iff.2 (iSup₂_le fun N hN v hv => (Submodule.mem_bot ℤ).2 ?_)
  obtain ⟨n, hn⟩ := hN v hv 2 two_mem_vanishingIdeal
  have h : (2 : ℤ) ^ n * v = 0 := hn
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ two_ne_zero)

/-- `ZMod 4` lies in `M_{V(2)}`. -/
theorem supportedIn_zmod4 :
    ModuleCat.supportedIn (RingHom.id ℤ) Z2 (ModuleCat.of ℤ (ZMod 4)) :=
  isSupportedIn_zmod4

/-- `ℤ` does not lie in `M_{V(2)}`. -/
theorem not_supportedIn_int :
    ¬ ModuleCat.supportedIn (RingHom.id ℤ) Z2 (ModuleCat.of ℤ ℤ) := by
  intro h
  obtain ⟨n, hn⟩ := h (1 : ℤ) 2 two_mem_vanishingIdeal
  have h' : (2 : ℤ) ^ n * 1 = 0 := hn
  simp at h'

/-- `M_Z` is closed under isomorphism. -/
theorem supportedIn_of_iso {A E : Type*} [CommRing A] [Ring E] (ψ : A →+* E)
    (Z : Closeds (PrimeSpectrum A)) {M N : ModuleCat.{0} E} (e : M ≅ N)
    (h : ModuleCat.supportedIn ψ Z N) : ModuleCat.supportedIn ψ Z M := by
  intro v f hf
  obtain ⟨n, hn⟩ := h (e.hom.hom v) f hf
  refine ⟨n, e.toLinearEquiv.injective ?_⟩
  rw [map_smul, map_zero]
  exact hn

section Derived

variable [HasDerivedCategory.{u} (ModuleCat.{0} ℤ)]

/-- `ZMod 4` placed in degree `0` lies in `D_{V(2)}`: `H^0` is `ZMod 4`, the other `H^n` vanish. -/
theorem derivedSupportedIn_single_zmod4 :
    DerivedCategory.supportedIn (RingHom.id ℤ) Z2
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 4))) := by
  intro n
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · intro v
    rw [(ModuleCat.isZero_iff_subsingleton.1
      (DerivedCategory.isZero_of_isGE _ 0 n hn)).elim v 0]
    exact fun _ _ => ⟨0, smul_zero _⟩
  · exact supportedIn_of_iso _ _ ((DerivedCategory.singleFunctorCompHomologyFunctorIso
      (ModuleCat.{0} ℤ) 0).app (ModuleCat.of ℤ (ZMod 4))) supportedIn_zmod4
  · intro v
    rw [(ModuleCat.isZero_iff_subsingleton.1
      (DerivedCategory.isZero_of_isLE _ 0 n hn)).elim v 0]
    exact fun _ _ => ⟨0, smul_zero _⟩

/-- `ℤ` placed in degree `1` does not lie in `D_{V(2)}`: `H^0 = 0`, but `H^1 = ℤ` is not
supported at `(2)`. -/
theorem not_derivedSupportedIn_single_one_int :
    ¬ DerivedCategory.supportedIn (RingHom.id ℤ) Z2
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)) := fun h =>
  not_supportedIn_int (supportedIn_of_iso _ _ ((DerivedCategory.singleFunctorCompHomologyFunctorIso
    (ModuleCat.{0} ℤ) 1).app (ModuleCat.of ℤ ℤ)).symm (h 1))

end Derived

/-- `O_X → D_Xᵐᵒᵖ` sends `a` to multiplication by `a`. -/
theorem diffOpOfFunOp_apply (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] (a b : A) :
    (Algebra.diffOpOfFunOp k A a).unop.1 b = a * b :=
  rfl

/-- `V_[Y,0] = 0` (`J⁰ = O_X`). -/
theorem powTorsionBy_zero {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (J : Ideal A) : Submodule.powTorsionBy J V 0 = ⊥ := by
  refine eq_bot_iff.2 fun v hv => (Submodule.mem_bot A).2 ?_
  have h := (Submodule.mem_torsionBySet_iff _ _).1 hv ⟨1, by simp⟩
  simpa using h

/-- `V_[Y,2] = ZMod 4` for `J = (2)`. -/
theorem powTorsionBy_two_zmod4 :
    Submodule.powTorsionBy (Ideal.span {(2 : ℤ)}) (ZMod 4) 2 = ⊤ := by
  refine eq_top_iff.2 fun v _ => (Submodule.mem_torsionBySet_iff _ _).2 fun ⟨a, ha⟩ => ?_
  rw [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  obtain ⟨c, rfl⟩ := ha
  rw [zsmul_eq_mul]
  simp only [Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
  rw [show (2 : ZMod 4) ^ 2 = 0 by decide, zero_mul, zero_mul]

/-- `1 ∉ V_[Y,1]` in `ZMod 4` for `J = (2)`. -/
theorem one_notMem_powTorsionBy_one :
    (1 : ZMod 4) ∉ Submodule.powTorsionBy (Ideal.span {(2 : ℤ)}) (ZMod 4) 1 := by
  intro h
  have h2 := (Submodule.mem_torsionBySet_iff _ _).1 h
    ⟨2, by rw [pow_one]; exact Ideal.mem_span_singleton_self 2⟩
  change (2 : ℤ) • (1 : ZMod 4) = 0 at h2
  rw [two_zsmul] at h2
  exact absurd h2 (by decide)

/-- `Γ_[Y](ℤ) = 0` for `J = (2)` (Mathlib's `Ideal.primaryComponent`). -/
theorem primaryComponent_int : Ideal.primaryComponent ℤ (Ideal.span {(2 : ℤ)}) = ⊥ := by
  refine eq_bot_iff.2 fun v hv => (Submodule.mem_bot ℤ).2 ?_
  obtain ⟨p, hp⟩ := (Ideal.primaryComponent_mem _ _ v).1 hv
  have h := (Submodule.mem_torsionBySet_iff _ _).1 hp
    ⟨2 ^ p, Ideal.pow_mem_pow (Ideal.mem_span_singleton_self 2) p⟩
  have h' : (2 : ℤ) ^ p * v = 0 := h
  exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero _ two_ne_zero)

/-- `Γ_[Y](ZMod 4) = ZMod 4` for `J = (2)`: the union contains `V_[Y,2]`. -/
theorem primaryComponent_zmod4 :
    Ideal.primaryComponent (ZMod 4) (Ideal.span {(2 : ℤ)}) = ⊤ :=
  eq_top_iff.2 fun v _ => (Ideal.primaryComponent_mem _ _ v).2
    ⟨2, (powTorsionBy_two_zmod4.symm ▸ Submodule.mem_top :
      v ∈ Submodule.powTorsionBy (Ideal.span {(2 : ℤ)}) (ZMod 4) 2)⟩

section Weyl

variable {R ι : Type u} [CommRing R] (j : ι)

/-- `∂_i ∈ D_Y[x_j]` for `i ≠ j`. -/
theorem D_mem_hyperplaneSubring {i : ι} (h : i ≠ j) :
    (WeylAlgebra.D i : WeylAlgebra R ι) ∈ WeylAlgebra.hyperplaneSubring R j :=
  Algebra.subset_adjoin (Or.inr ⟨i, h, rfl⟩)

/-- `x_j δ = 0` in the δ-module. -/
theorem X_smul_delta : (WeylAlgebra.X j : WeylAlgebra R ι) • WeylAlgebra.delta R ι = 0 := by
  show (WeylAlgebra.X j : WeylAlgebra R ι) • Submodule.Quotient.mk (1 : WeylAlgebra R ι) = 0
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- `δ ∈ M₀ = ker x_j`. -/
theorem delta_mem_hyperplaneNbhd_one :
    WeylAlgebra.delta R ι ∈
      WeylAlgebra.hyperplaneNbhd (R := R) j (WeylAlgebra.DeltaModule R ι) 1 :=
  show WeylAlgebra.X j ^ 1 • _ = 0 by rw [pow_one]; exact X_smul_delta (R := R) j

/-- `x_j ∂_j = ∂_j x_j - 1`. -/
theorem X_mul_D_self : (WeylAlgebra.X j : WeylAlgebra R ι) * WeylAlgebra.D j =
    WeylAlgebra.D j * WeylAlgebra.X j - 1 := by
  have h : (WeylAlgebra.D j : WeylAlgebra R ι) * WeylAlgebra.X j =
      WeylAlgebra.X j * WeylAlgebra.D j + 1 := by
    simpa only [map_mul, map_add, map_one, WeylAlgebra.X, WeylAlgebra.D] using
      RingQuot.mkAlgHom_rel R (WeylAlgebra.Rel.DXSelf (R := R) j)
  rw [h, add_sub_cancel_right]

/-- `x_j² ∂_j m = 0` whenever `x_j m = 0` (from `∂_j x_j = x_j ∂_j + 1`). -/
theorem X_sq_D_smul {M : Type*} [AddCommGroup M] [Module (WeylAlgebra R ι) M] (m : M)
    (hm : (WeylAlgebra.X j : WeylAlgebra R ι) • m = 0) :
    (WeylAlgebra.X j : WeylAlgebra R ι) ^ 2 • (WeylAlgebra.D j : WeylAlgebra R ι) • m = 0 := by
  rw [pow_two, mul_smul, ← mul_smul (WeylAlgebra.X j) (WeylAlgebra.D j), X_mul_D_self,
    sub_smul, one_smul, mul_smul, hm, smul_zero, zero_sub, smul_neg, hm, neg_zero]

/-- `∂_j δ ∈ Γ_[Y](δ)` (killed by `x_j²`, not by `x_j`). -/
theorem D_smul_delta_mem_hyperplaneLocalSections :
    (WeylAlgebra.D j : WeylAlgebra R ι) • WeylAlgebra.delta R ι ∈
      WeylAlgebra.hyperplaneLocalSections (R := R) j (WeylAlgebra.DeltaModule R ι) :=
  Submodule.mem_iSup_of_mem 2 (X_sq_D_smul (R := R) j _ (X_smul_delta (R := R) j))

/-- `∂_j δ ∉ M₀ = ker x_j` for nontrivial `R`: `x_j ∂_j δ = -δ ≠ 0`. -/
theorem D_smul_delta_notMem_hyperplaneNbhd_one [Nontrivial R] :
    (WeylAlgebra.D j : WeylAlgebra R ι) • WeylAlgebra.delta R ι ∉
      WeylAlgebra.hyperplaneNbhd (R := R) j (WeylAlgebra.DeltaModule R ι) 1 := by
  intro h
  change (WeylAlgebra.X j : WeylAlgebra R ι) ^ 1 • _ = 0 at h
  rw [pow_one, ← mul_smul, X_mul_D_self, sub_smul, one_smul, mul_smul, X_smul_delta,
    smul_zero, zero_sub, neg_eq_zero] at h
  exact WeylAlgebra.delta_ne_zero (R := R) (ι := ι) h

/-- `∂_j ∉ D_Y[x_j]` for nontrivial `R`: `D_Y[x_j]` preserves `ker x_j ∋ δ`, while
`∂_j δ ∉ ker x_j`. -/
theorem D_notMem_hyperplaneSubring [Nontrivial R] :
    (WeylAlgebra.D j : WeylAlgebra R ι) ∉ WeylAlgebra.hyperplaneSubring R j := fun h =>
  D_smul_delta_notMem_hyperplaneNbhd_one (R := R) j
    ((WeylAlgebra.hyperplaneNbhd (R := R) j (WeylAlgebra.DeltaModule R ι) 1).smul_mem ⟨_, h⟩
      (delta_mem_hyperplaneNbhd_one (R := R) j))

/-- If `M` is supported on `Y` (every section killed by a power of `x_j`), then
`Γ_[Y](M) = M`. -/
theorem hyperplaneLocalSections_eq_top {M : Type*} [AddCommGroup M]
    [Module (WeylAlgebra R ι) M]
    (h : ∀ m : M, ∃ p, (WeylAlgebra.X j : WeylAlgebra R ι) ^ p • m = 0) :
    WeylAlgebra.hyperplaneLocalSections (R := R) j M = ⊤ :=
  eq_top_iff.2 fun m _ => (h m).elim fun p hp => Submodule.mem_iSup_of_mem p hp

variable (M : ModuleCat.{u} (WeylAlgebra R ι)) (m : WeylAlgebra.hyperplaneNbhd (R := R) j M 1)

/-- `i^+(M₀) → M` sends `1 ⊗ m` to `m`. -/
theorem hyperplaneInverseImageMap_one_tmul :
    (WeylAlgebra.hyperplaneInverseImageMap j M).hom (Submodule.Quotient.mk
      (p := ModuleCat.balancedRel (D := WeylAlgebra.hyperplaneSubring R j)
        (E := WeylAlgebra R ι) (WeylAlgebra R ι) (WeylAlgebra.hyperplaneNbhd (R := R) j M 1))
      ((1 : WeylAlgebra R ι) ⊗ₜ[ℤ] m)) = (m : M) :=
  one_smul _ (m : M)

/-- The image of `∂_j ⊗ m` lies in `Γ_[Y](M)`. -/
theorem hyperplaneInverseImageMap_D_tmul_mem :
    (WeylAlgebra.hyperplaneInverseImageMap j M).hom (Submodule.Quotient.mk
      (p := ModuleCat.balancedRel (D := WeylAlgebra.hyperplaneSubring R j)
        (E := WeylAlgebra R ι) (WeylAlgebra R ι) (WeylAlgebra.hyperplaneNbhd (R := R) j M 1))
      ((WeylAlgebra.D j : WeylAlgebra R ι) ⊗ₜ[ℤ] m)) ∈
        WeylAlgebra.hyperplaneLocalSections (R := R) j M :=
  Submodule.mem_iSup_of_mem 2 (X_sq_D_smul (R := R) j (m : M) (by
    have h2 : (WeylAlgebra.X j : WeylAlgebra R ι) ^ 1 • (m : M) = 0 := m.2
    rwa [pow_one] at h2))

end Weyl

/-- `γ_U` is an isomorphism for `π = id`. -/
theorem isIso_pullbackSectionsMap_id {X : Scheme.{u}} (V : X.Modules) (U : X.Opens) :
    IsIso (Scheme.Modules.pullbackSectionsMap (𝟙 X) V U) := by
  have : (Scheme.Modules.pullback (𝟙 X)).Full :=
    Functor.Full.of_iso (Scheme.Modules.pullbackId X).symm
  have : (Scheme.Modules.pullback (𝟙 X)).Faithful :=
    Functor.Faithful.of_iso (Scheme.Modules.pullbackId X).symm
  have h : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app V) :=
    inferInstance
  exact Scheme.Modules.Hom.isIso_iff_isIso_app.mp h U

/-- `γ` commutes with restriction `U' ⊆ U`. -/
theorem pullbackSectionsMap_restrict {X Y : Scheme.{u}} (π : Y ⟶ X) (V : X.Modules)
    {U U' : X.Opens} (i : U' ⟶ U) :
    V.presheaf.map i.op ≫ Scheme.Modules.pullbackSectionsMap π V U' =
      Scheme.Modules.pullbackSectionsMap π V U ≫
        ((Scheme.Modules.pullback π).obj V).presheaf.map ((Opens.map π.base).map i).op :=
  (Scheme.Modules.Hom.mapPresheaf
    ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app V)).naturality i.op

/-- Triangle identity: for `V = π_*W`, `γ_U` followed by the counit `π^*π_*W → W` on sections
over `π⁻¹U` is the identity of `Γ(U, π_*W) = Γ(π⁻¹U, W)`. -/
theorem pullbackSectionsMap_comp_counit_app {X Y : Scheme.{u}} (π : Y ⟶ X) (W : Y.Modules)
    (U : X.Opens) :
    Scheme.Modules.pullbackSectionsMap π ((Scheme.Modules.pushforward π).obj W) U ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app W).app (π ⁻¹ᵁ U) =
        𝟙 _ :=
  congrArg (fun f => Scheme.Modules.Hom.app f U)
    ((Scheme.Modules.pullbackPushforwardAdjunction π).right_triangle_components W)

/-- `K(𝟭) ≅ 𝟭` is the identity at every complex (pins the plumbing iso along which `α` is
transported). -/
theorem mapHomotopyCategoryIdIso_hom_app_quotient {C : Type*} [Category C] [Abelian C]
    (K : CochainComplex C ℤ) :
    (Functor.mapHomotopyCategoryIdIso (C := C)).hom.app
      ((HomotopyCategory.quotient C (.up ℤ)).obj K) = 𝟙 _ := by
  have h : (Functor.mapHomologicalComplexIdIso C (.up ℤ)).hom.app K = 𝟙 K := by
    ext; rfl
  change (Functor.mapHomotopyCategoryFactors (𝟭 C) (.up ℤ)).hom.app K ≫
    (HomotopyCategory.quotient C (.up ℤ)).map
      ((Functor.mapHomologicalComplexIdIso C (.up ℤ)).hom.app K) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  rw [h, CategoryTheory.Functor.map_id]
  simp only [Functor.mapHomotopyCategoryFactors, Quotient.lift.isLift_hom]
  erw [Category.id_comp, Category.id_comp, Category.id_comp]
  rfl

section RightDerived

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D] [EnoughInjectives C]

/-- `R(τ)` composed with the unit is `τ` on complexes (defining property). -/
theorem rightDerivedFunctorPlus_fac {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)
    (K : HomotopyCategory.Plus C) :
    F.rightDerivedFunctorPlusUnit.app K ≫
      (NatTrans.rightDerivedFunctorPlus τ).app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map (ObjectProperty.homMk
        ((NatTrans.mapHomotopyCategory τ (.up ℤ)).app K.obj)) ≫
          G.rightDerivedFunctorPlusUnit.app K :=
  Functor.rightDerivedNatTrans_app _ _ _ _ _ _ K

/-- `R(𝟭) ≅ 𝟭` composed with the unit of `R(𝟭)` is `Q` of `K⁺(𝟭) ≅ 𝟭` (defining property). -/
theorem rightDerivedFunctorPlusIdIso_fac (K : HomotopyCategory.Plus C) :
    (𝟭 C).rightDerivedFunctorPlusUnit.app K ≫
      Functor.rightDerivedFunctorPlusIdIso.hom.app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map (Functor.mapHomotopyCategoryPlusIdIso.hom.app K) := by
  simp [Functor.rightDerivedFunctorPlusIdIso]

/-- `Q` of an identity has the identity as underlying morphism in `D`. -/
theorem Qh_map_id_hom (X : HomotopyCategory.Plus D) :
    ((DerivedCategory.Plus.Qh (C := D)).map (𝟙 X)).hom = 𝟙 _ := by
  rw [CategoryTheory.Functor.map_id]; rfl

/-- `Q` of a composite has the composite as underlying morphism in `D`. -/
theorem Qh_map_comp_hom {X Y W : HomotopyCategory.Plus D} (f : X ⟶ Y) (g : Y ⟶ W) :
    ((DerivedCategory.Plus.Qh (C := D)).map (f ≫ g)).hom =
      ((DerivedCategory.Plus.Qh (C := D)).map f).hom ≫
        ((DerivedCategory.Plus.Qh (C := D)).map g).hom := by
  rw [CategoryTheory.Functor.map_comp]; rfl

/-- `R(𝟙) = 𝟙`. -/
theorem rightDerivedFunctorPlus_id (F : C ⥤ D) [F.Additive] :
    NatTrans.rightDerivedFunctorPlus (𝟙 F) = 𝟙 _ := by
  unfold NatTrans.rightDerivedFunctorPlus
  convert Functor.rightDerivedNatTrans_id F.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso C) using 2
  ext K
  simp [NatTrans.mapHomotopyCategory_id]
  exact Qh_map_id_hom (D := D) _

/-- `R(τ ≫ σ) = R(τ) ≫ R(σ)`. -/
theorem rightDerivedFunctorPlus_comp {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
    (τ : F ⟶ G) (σ : G ⟶ H) :
    NatTrans.rightDerivedFunctorPlus (τ ≫ σ) =
      NatTrans.rightDerivedFunctorPlus τ ≫ NatTrans.rightDerivedFunctorPlus σ := by
  unfold NatTrans.rightDerivedFunctorPlus
  rw [Functor.rightDerivedNatTrans_comp]
  congr 1
  ext K
  simp [NatTrans.mapHomotopyCategory_comp]
  rw [← Qh_map_comp_hom (D := D)]; rfl

/-- `R` preserves isomorphisms. -/
theorem isIso_rightDerivedFunctorPlus {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)
    [IsIso τ] : IsIso (NatTrans.rightDerivedFunctorPlus τ) :=
  ⟨NatTrans.rightDerivedFunctorPlus (inv τ), by
    rw [← rightDerivedFunctorPlus_comp, IsIso.hom_inv_id, rightDerivedFunctorPlus_id], by
    rw [← rightDerivedFunctorPlus_comp, IsIso.inv_hom_id, rightDerivedFunctorPlus_id]⟩

end RightDerived

/-- `Γ_X → id` is an isomorphism. -/
theorem isIso_supportedSectionsι_top {A E : Type*} [CommRing A] [Ring E] (ψ : A →+* E) :
    IsIso (Module.supportedSectionsι.{0} ψ ⊤) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun F => ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨Subtype.val_injective, fun v => ⟨⟨v, ?_⟩, rfl⟩⟩
  rw [supportedSections_top]
  exact Submodule.mem_top

variable (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
  [HasDerivedCategory.{u} (ModuleCat.{0} (Algebra.diffOp k A)ᵐᵒᵖ)]

/-- `Y = X`: `Γ_X = 𝟭`, so `α : RΓ_X → id` is an isomorphism on `D⁺_X = D⁺`. -/
theorem isIso_localCohomologyToId_top : IsIso (Algebra.localCohomologyToId k A ⊤) := by
  have := isIso_supportedSectionsι_top (Algebra.diffOpOfFunOp k A)
  have := isIso_rightDerivedFunctorPlus
    (Module.supportedSectionsι (Algebra.diffOpOfFunOp k A) (⊤ : Closeds (PrimeSpectrum A)))
  unfold Algebra.localCohomologyToId
  infer_instance

/-- `Y = ∅`: `D⁺_∅` consists of acyclic complexes, which are zero in `D⁺`, so `α = 0`. -/
theorem localCohomologyToId_bot : Algebra.localCohomologyToId k A ⊥ = 0 := by
  ext K : 2
  rw [NatTrans.app_zero]
  have hH (n : ℤ) : IsZero ((DerivedCategory.homologyFunctor _ n).obj K.1.obj) := by
    refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun v w => ?_⟩
    all_goals
      have hv := K.2 n v 1 (by simp)
      have hw := K.2 n w 1 (by simp)
      obtain ⟨a, ha⟩ := hv
      obtain ⟨b, hb⟩ := hw
      simp only [one_pow, map_one, one_smul] at ha hb
      rw [ha, hb]
  have : K.1.obj.IsLE 0 := (DerivedCategory.isLE_iff _ 0).2 fun i _ => hH i
  have : K.1.obj.IsGE 1 := (DerivedCategory.isGE_iff _ 1).2 fun i _ => hH i
  have hz : IsZero K.1.obj := DerivedCategory.TStructure.t.isZero K.1.obj 0 1
  have hz' : IsZero K.1 := by
    rw [IsZero.iff_id_eq_zero]
    apply (ObjectProperty.ι _).map_injective
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact hz.eq_of_src _ _
  exact hz'.eq_of_tgt _ _

/-- Defining factorisation of `α`: at `Q K ∈ D⁺_Y`, the derived unit of `RΓ_Y` followed by `α` is
`Q` of the inclusion `Γ_Y(K) → K`, transported along `K⁺(𝟭) ≅ 𝟭`. -/
theorem localCohomologyToId_fac (Y : Closeds (PrimeSpectrum A))
    (K : HomotopyCategory.Plus (ModuleCat.{0} (Algebra.diffOp k A)ᵐᵒᵖ))
    (hK : DerivedCategory.supportedIn (Algebra.diffOpOfFunOp k A) Y
      (DerivedCategory.Plus.Qh.obj K).obj) :
    (Module.supportedSectionsFunctor (Algebra.diffOpOfFunOp k A) Y).rightDerivedFunctorPlusUnit.app
        K ≫ (Algebra.localCohomologyToId k A Y).app ⟨DerivedCategory.Plus.Qh.obj K, hK⟩ =
      DerivedCategory.Plus.Qh.map (ObjectProperty.homMk ((NatTrans.mapHomotopyCategory
        (Module.supportedSectionsι (Algebra.diffOpOfFunOp k A) Y) (.up ℤ)).app K.obj)) ≫
        DerivedCategory.Plus.Qh.map (Functor.mapHomotopyCategoryPlusIdIso.hom.app K) := by
  change _ ≫ ((NatTrans.rightDerivedFunctorPlus _).app _ ≫
    Functor.rightDerivedFunctorPlusIdIso.hom.app _) = _
  rw [← Category.assoc, rightDerivedFunctorPlus_fac, Category.assoc,
    rightDerivedFunctorPlusIdIso_fac]

end LocalCohomologySanity
