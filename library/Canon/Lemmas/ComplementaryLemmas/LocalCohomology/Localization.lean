import Canon.Lemmas.ComplementaryLemmas.LocalCohomology.Coreflection
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Localization of modules on derived categories

Localization of modules at a multiplicative set is an exact left adjoint of restriction of scalars,
and so is the functor that it induces on derived categories.

## Main definitions

* `ComplementaryLemmas.LocalCohomology.localizationAdjunction`: localization is left adjoint to
  restriction of scalars.
* `ComplementaryLemmas.LocalCohomology.derivedAdjunction`: the same on derived categories.

## Main results

* `ComplementaryLemmas.LocalCohomology.isZero_localization_iff`: a complex becomes zero exactly if its
  cohomology consists of torsion modules.
-/

universe w w' v u

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.LocalCohomology

variable {R : Type u} [CommRing R] [Small.{v} R] (S : Submonoid R)

/-- Restriction of scalars from a localization. -/
abbrev restriction : ModuleCat.{v} (Localization S) ⥤ ModuleCat.{v} R :=
  ModuleCat.restrictScalars (algebraMap R (Localization S))

omit [Small.{v} R] in
/-- Restriction of scalars is exact. -/
theorem restriction_map_exact (T : ShortComplex (ModuleCat.{v} (Localization S))) (h : T.Exact) :
    (T.map (restriction S)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  exact h

omit [Small.{v} R] in
/-- Restriction of scalars preserves finite limits and colimits. -/
theorem preservesFinite_restriction :
    PreservesFiniteLimits (restriction.{v} S) ∧ PreservesFiniteColimits (restriction.{v} S) :=
  ((Functor.exact_tfae (restriction.{v} S)).out 1 3).mp (restriction_map_exact S)

omit [Small.{v} R] in
instance : PreservesFiniteLimits (restriction.{v} S) :=
  (preservesFinite_restriction S).1

omit [Small.{v} R] in
instance : PreservesFiniteColimits (restriction.{v} S) :=
  (preservesFinite_restriction S).2

/-- The map from a module to its localization, with scalars restricted. -/
def localizationUnit (M : ModuleCat.{v} R) :
    M ⟶ (restriction S).obj ((ModuleCat.localizedModuleFunctor S).obj M) :=
  ModuleCat.ofHom (Y := (restriction S).obj (M.localizedModule S))
    { toFun x := M.localizedModuleMkLinearMap S x
      map_add' := map_add _
      map_smul' r x := ((M.localizedModuleMkLinearMap S).map_smul r x).trans
        (algebraMap_smul (Localization S) r _).symm }

omit [Small.{v} R] in
/-- Elements of a multiplicative set act invertibly on modules over the localization. -/
theorem isUnit_algebraMap_end (N : Type*) [AddCommGroup N] [Module (Localization S) N] [Module R N]
    [IsScalarTower R (Localization S) N] (s : S) : IsUnit (algebraMap R (Module.End R N) s) := by
  obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization S) s
  have h (x : N) : (s : R) • x = (u : Localization S) • x := by rw [hu, algebraMap_smul]
  refine (Module.End.isUnit_iff _).2 ⟨fun x y hxy => ?_, fun x => ⟨(↑u⁻¹ : Localization S) • x, ?_⟩⟩
  · have hxy' : (u : Localization S) • x = (u : Localization S) • y := by
      rw [← h, ← h]
      exact hxy
    simpa [smul_smul] using congrArg (fun z => (↑u⁻¹ : Localization S) • z) hxy'
  · change (s : R) • (↑u⁻¹ : Localization S) • x = x
    rw [h, smul_smul, Units.mul_inv, one_smul]

/-- Maps out of the localization of a module are the maps out of the module. -/
theorem bijective_localizationUnit_comp (M : ModuleCat.{v} R)
    (N : ModuleCat.{v} (Localization S)) :
    Function.Bijective fun φ : (ModuleCat.localizedModuleFunctor S).obj M ⟶ N =>
      localizationUnit S M ≫ (restriction S).map φ := by
  let : Module R N := Module.compHom N (algebraMap R (Localization S))
  have : IsScalarTower R (Localization S) N := ⟨fun r s x => by
    change (r • s) • x = algebraMap R (Localization S) r • s • x
    rw [Algebra.smul_def, mul_smul]⟩
  have hS := isUnit_algebraMap_end S N
  constructor
  · intro φ ψ h
    apply ModuleCat.hom_ext
    let φ' : M.localizedModule S →ₗ[Localization S] N := φ.hom
    let ψ' : M.localizedModule S →ₗ[Localization S] N := ψ.hom
    have h' : (φ'.restrictScalars R).comp (M.localizedModuleMkLinearMap S) =
        (ψ'.restrictScalars R).comp (M.localizedModuleMkLinearMap S) :=
      LinearMap.ext fun x => congrArg (fun g => g.hom x) h
    have := IsLocalizedModule.ext S (M.localizedModuleMkLinearMap S) hS h'
    exact LinearMap.ext fun x => LinearMap.congr_fun this x
  · intro ψ
    let ψ' : M →ₗ[R] N :=
      { toFun x := ψ.hom x
        map_add' := map_add _
        map_smul' r x := ψ.hom.map_smul r x }
    let φ : M.localizedModule S →ₗ[R] N :=
      IsLocalizedModule.lift S (M.localizedModuleMkLinearMap S) ψ' hS
    have hφ (x : M) : φ (M.localizedModuleMkLinearMap S x) = ψ' x :=
      IsLocalizedModule.lift_apply S _ ψ' hS x
    let φ' : M.localizedModule S →ₗ[Localization S] N :=
      LinearMap.extendScalarsOfIsLocalization (M := M.localizedModule S) S (Localization S) φ
    refine ⟨ModuleCat.ofHom (X := M.localizedModule S) φ', ?_⟩
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    exact hφ x

/-- The map to the localization is natural. -/
theorem localizationUnit_naturality {M M' : ModuleCat.{v} R} (f : M ⟶ M') :
    f ≫ localizationUnit S M' =
      localizationUnit S M ≫ (restriction S).map ((ModuleCat.localizedModuleFunctor S).map f) := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  exact (IsLocalizedModule.map_apply S (M.localizedModuleMkLinearMap S)
    (M'.localizedModuleMkLinearMap S) f.hom x).symm

/-- Localization of modules is left adjoint to restriction of scalars. -/
def localizationAdjunction : ModuleCat.localizedModuleFunctor.{v} S ⊣ restriction S :=
  Adjunction.mkOfHomEquiv
    { homEquiv M N := Equiv.ofBijective _ (bijective_localizationUnit_comp S M N)
      homEquiv_naturality_left_symm {M M' N} f g := by
        apply (Equiv.ofBijective _ (bijective_localizationUnit_comp S M N)).injective
        rw [Equiv.apply_symm_apply]
        obtain ⟨g, rfl⟩ :=
          (Equiv.ofBijective _ (bijective_localizationUnit_comp S M' N)).surjective g
        rw [Equiv.symm_apply_apply]
        simp only [Equiv.ofBijective_apply]
        rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, localizationUnit_naturality]
      homEquiv_naturality_right {M N N'} f g := by
        simp only [Equiv.ofBijective_apply, Functor.map_comp, Category.assoc] }

/-- Maps of modules over a ring between modules over a localization are linear over it. -/
instance : (restriction.{v} S).Full where
  map_surjective {M N} f := by
    let : Module R M := Module.compHom M (algebraMap R (Localization S))
    let : Module R N := Module.compHom N (algebraMap R (Localization S))
    have hM : IsScalarTower R (Localization S) M := ⟨fun r s x => by
      change (r • s) • x = algebraMap R (Localization S) r • s • x
      rw [Algebra.smul_def, mul_smul]⟩
    have hN : IsScalarTower R (Localization S) N := ⟨fun r s x => by
      change (r • s) • x = algebraMap R (Localization S) r • s • x
      rw [Algebra.smul_def, mul_smul]⟩
    let f' : M →ₗ[R] N :=
      { toFun x := f.hom x
        map_add' := map_add _
        map_smul' r x := f.hom.map_smul r x }
    exact ⟨ModuleCat.ofHom (LinearMap.extendScalarsOfIsLocalization S (Localization S) f'), rfl⟩

section Torsion

variable {S}

omit [Small.{v} R] in
/-- A linear map with torsion kernel and cokernel into a module on which a multiplicative set acts
bijectively is a localization. -/
theorem isLocalizedModule_of_exact {S : Submonoid R} {A M N B : Type*} [AddCommGroup A]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup B] [Module R A] [Module R M] [Module R N]
    [Module R B] {f : A →ₗ[R] M} {g : M →ₗ[R] N} {h : N →ₗ[R] B} (h₁ : Function.Exact f g)
    (h₂ : Function.Exact g h) (hA : Module.IsTorsion' A S) (hB : Module.IsTorsion' B S)
    (hN : ∀ s : S, Function.Bijective fun x : N => (s : R) • x) : IsLocalizedModule S g := by
  refine ⟨fun s => (Module.End.isUnit_iff _).2 (hN s), fun y => ?_, fun {x y} hxy => ?_⟩
  · obtain ⟨s, hs⟩ := @hB (h y)
    rw [Submonoid.smul_def, ← map_smul] at hs
    obtain ⟨x, hx⟩ := (h₂ _).1 hs
    exact ⟨⟨x, s⟩, hx.symm⟩
  · obtain ⟨z, hz⟩ := (h₁ (x - y)).1 (by rw [map_sub, hxy, sub_self])
    obtain ⟨s, hs⟩ := @hA z
    refine ⟨s, ?_⟩
    rw [← sub_eq_zero, ← smul_sub, ← hz, Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, hs,
      map_zero]

omit [Small.{v} R] in
/-- Elements of a multiplicative set act bijectively on modules over the localization. -/
theorem bijective_smul_of_iso {S : Submonoid R} {M : ModuleCat.{v} R}
    {N : ModuleCat.{v} (Localization S)} (e : M ≅ (restriction S).obj N) (s : S) :
    Function.Bijective fun x : M => (s : R) • x := by
  obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization S) s
  have h1 : Function.Bijective fun x : N => (u : Localization S) • x := MulAction.bijective u
  have h2 : Function.Bijective e.hom := ConcreteCategory.bijective_of_isIso e.hom
  have h3 : e.hom ∘ (fun x : M => (s : R) • x) =
      (fun x : N => (u : Localization S) • x) ∘ e.hom := by
    ext x
    refine (e.hom.hom.map_smul (s : R) x).trans ?_
    change algebraMap R (Localization S) s • (show N from e.hom x) = _
    rw [← hu]
    rfl
  exact (Function.Bijective.of_comp_iff' h2 _).1 (h3 ▸ h1.comp h2)

omit [Small.{v} R] in
/-- Being torsion is preserved by isomorphisms. -/
theorem isTorsion_of_iso {S : Submonoid R} {M N : ModuleCat.{v} R} (e : M ≅ N)
    (h : Module.IsTorsion' M S) : Module.IsTorsion' N S := fun x => by
  obtain ⟨a, ha⟩ := @h (e.inv x)
  refine ⟨a, ?_⟩
  have h' : e.hom ((a : R) • e.inv x) = 0 := by
    rw [show (a : R) • e.inv x = 0 from ha, map_zero]
  have h'' : (a : R) • x = 0 := by simpa using h'
  exact h''

/-- A module becomes zero in the localization exactly if it is torsion. -/
theorem isZero_localizedModule_iff (M : ModuleCat.{v} R) :
    IsZero ((ModuleCat.localizedModuleFunctor S).obj M) ↔ Module.IsTorsion' M S := by
  have h : IsZero ((ModuleCat.localizedModuleFunctor S).obj M) ↔
      Subsingleton (M.localizedModule S) := ModuleCat.isZero_iff_subsingleton
  rw [h]
  constructor
  · intro h x
    have := (IsLocalizedModule.eq_zero_iff S (M.localizedModuleMkLinearMap S)).1
      (Subsingleton.elim (M.localizedModuleMkLinearMap S x) 0)
    exact this
  · intro h
    refine ⟨fun a b => ?_⟩
    have h0 (a : M.localizedModule S) : a = 0 := by
      obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S (M.localizedModuleMkLinearMap S) a
      obtain ⟨t, ht⟩ := @h x
      rw [Function.uncurry_apply_pair, IsLocalizedModule.mk'_eq_zero']
      exact ⟨t, ht⟩
    rw [h0 a, h0 b]

end Torsion

section Derived

variable {A : Type*} [Category* A] [Abelian A] {B : Type*} [Category* B] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] {G : A ⥤ B} {F : B ⥤ A} [G.Additive]
  [F.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- An exact fully faithful functor with an exact left adjoint is fully faithful on derived
categories. -/
theorem isIso_counit_mapDerived (adj : G ⊣ F) [F.Full] [F.Faithful] :
    IsIso adj.mapDerived.counit := by
  have (K : CochainComplex B ℤ) :
      IsIso ((adj.mapDerived).counit.app (DerivedCategory.Q.obj K)) := by
    have : IsIso (adj.mapComplexes.counit.app K) := by
      have : ∀ n, IsIso ((adj.mapComplexes.counit.app K).f n) := fun n =>
        inferInstanceAs (IsIso (adj.counit.app (K.X n)))
      exact HomologicalComplex.Hom.isIso_of_components _
    rw [Adjunction.mapDerived, Adjunction.localization_counit_app]
    infer_instance
  have (X : DerivedCategory B) : IsIso (adj.mapDerived.counit.app X) :=
    (NatTrans.isIso_app_iff_of_iso _ (DerivedCategory.Q.objObjPreimageIso X)).1 (this _)
  exact NatIso.isIso_of_isIso_app _

end Derived

end ComplementaryLemmas.LocalCohomology
