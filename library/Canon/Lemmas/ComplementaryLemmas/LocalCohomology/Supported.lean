import Canon.Lemmas.ComplementaryLemmas.LocalCohomology.Localization
import Canon.Lemmas.Algebra.Homology.DerivedCategory.TopTriangle
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Derived local cohomology

Let `f₁, …, fₘ` be elements of a commutative ring `R`. The complexes of `R`-modules whose cohomology
is supported on `V(f₁, …, fₘ)`, that is consists of elements killed by powers of every `fᵢ`, form a
coreflective subcategory of the derived category of `R`. The right adjoint of the inclusion is the
derived functor of sections with support.

## Main definitions

* `ComplementaryLemmas.LocalCohomology.supportedComplexes f`: the complexes with supported cohomology.

## Main results

* `ComplementaryLemmas.LocalCohomology.exists_isCoreflection`: every complex has a universal complex with
  supported cohomology over it. If the complex is in degrees `≥ m`, so is the universal one, and its
  cohomology in degree `m` is the submodule of elements killed by powers of every `fᵢ`.
* `ComplementaryLemmas.LocalCohomology.isLeftAdjoint_supportedComplexes`: the inclusion has a right
  adjoint.
-/

universe w w' v u

open CategoryTheory Limits Pretriangulated DerivedCategory

noncomputable section

namespace ComplementaryLemmas.LocalCohomology

variable {R : Type u} [CommRing R]

/-- The complexes of modules whose cohomology consists of elements killed by powers of every member
of a family. -/
def supportedComplexes [HasDerivedCategory.{w} (ModuleCat.{v} R)] {ι : Type*} (f : ι → R) :
    ObjectProperty (DerivedCategory (ModuleCat.{v} R)) :=
  fun K => ∀ (i : ι) (n : ℤ), Module.IsTorsion' ((homologyFunctor (ModuleCat.{v} R) n).obj K)
    (Submonoid.powers (f i))

variable [Small.{v} R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

section Localization

variable (S : Submonoid R) [HasDerivedCategory.{w'} (ModuleCat.{v} (Localization S))]

/-- Localization is left adjoint to restriction of scalars on derived categories. -/
def derivedAdjunction : (ModuleCat.localizedModuleFunctor.{v} S).mapDerivedCategory ⊣
    (restriction S).mapDerivedCategory :=
  (localizationAdjunction S).mapDerived

/-- Restriction of scalars from a localization is fully faithful on derived categories. -/
def fullyFaithfulRestriction : ((restriction.{v} S).mapDerivedCategory).FullyFaithful :=
  have := isIso_counit_mapDerived (localizationAdjunction.{v} S)
  (localizationAdjunction.{v} S).mapDerived.fullyFaithfulROfIsIsoCounit

instance : ((restriction.{v} S).mapDerivedCategory).Full := (fullyFaithfulRestriction S).full

instance : ((restriction.{v} S).mapDerivedCategory).Faithful :=
  (fullyFaithfulRestriction S).faithful

/-- A complex becomes zero in the localization exactly if its cohomology is torsion. -/
theorem isZero_localization_iff (K : DerivedCategory (ModuleCat.{v} R)) :
    IsZero ((ModuleCat.localizedModuleFunctor.{v} S).mapDerivedCategory.obj K) ↔
      ∀ n : ℤ, Module.IsTorsion' ((homologyFunctor (ModuleCat.{v} R) n).obj K) S := by
  have h (n : ℤ) : IsZero ((homologyFunctor (ModuleCat.{v} (Localization S)) n).obj
      ((ModuleCat.localizedModuleFunctor.{v} S).mapDerivedCategory.obj K)) ↔
        Module.IsTorsion' ((homologyFunctor (ModuleCat.{v} R) n).obj K) S := by
    rw [← isZero_localizedModule_iff]
    exact (((ModuleCat.localizedModuleFunctor S).mapDerivedHomologyIso n).app K).isZero_iff
  rw [isZero_iff_homology]
  exact forall_congr' h

/-- The cohomology of the localization of a complex is the localization of its cohomology. -/
theorem isLocalizedModule_homology (K : DerivedCategory (ModuleCat.{v} R)) (n : ℤ) :
    IsLocalizedModule S
      ((homologyFunctor (ModuleCat.{v} R) n).map ((derivedAdjunction S).unit.app K)).hom := by
  obtain ⟨X, p, δ, hT, hp⟩ := exists_triangle_of_adjunction (derivedAdjunction S) K
  have hX := (isZero_localization_iff S X).1 hp.prop
  exact isLocalizedModule_of_exact
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (HomologySequence.exact₂ _ hT n))
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (HomologySequence.exact₃ _ hT n (n + 1))) (hX n) (hX (n + 1))
    fun s => bijective_smul_of_iso (((restriction S).mapDerivedHomologyIso n).app
      ((ModuleCat.localizedModuleFunctor S).mapDerivedCategory.obj K)) s

variable {S} {X K : DerivedCategory (ModuleCat.{v} R)} {p : X ⟶ K}

/-- The image in cohomology of the universal complex with torsion cohomology consists of the torsion
elements. -/
theorem range_homology_map (hp : IsCoreflection (fun T => IsZero
    ((ModuleCat.localizedModuleFunctor.{v} S).mapDerivedCategory.obj T)) p) (n : ℤ) :
    LinearMap.range ((homologyFunctor (ModuleCat.{v} R) n).map p).hom =
      Submodule.torsion' R ((homologyFunctor (ModuleCat.{v} R) n).obj K) S := by
  obtain ⟨X', p', δ, hT, hp'⟩ := exists_triangle_of_adjunction (derivedAdjunction S) K
  obtain ⟨e, he⟩ := hp.exists_iso hp'
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (HomologySequence.exact₂ _ hT n)
  have := isLocalizedModule_homology S K n
  ext x
  have h1 : x ∈ Submodule.torsion' R ((homologyFunctor (ModuleCat.{v} R) n).obj K) S ↔
      ((homologyFunctor (ModuleCat.{v} R) n).map ((derivedAdjunction S).unit.app K)).hom x = 0 := by
    rw [Submodule.mem_torsion'_iff]
    exact (IsLocalizedModule.eq_zero_iff S _).symm
  rw [h1]
  refine Iff.trans ?_ (h x).symm
  let H := homologyFunctor (ModuleCat.{v} R) n
  have h2 : Function.Surjective (H.map e.hom) := (ConcreteCategory.bijective_of_isIso _).surjective
  have h3 : H.map p = H.map e.hom ≫ H.map p' := by rw [← he, H.map_comp]
  have h4 : Set.range (H.map p) = Set.range (H.map p') := by
    rw [h3]
    exact h2.range_comp (H.map p')
  exact Set.ext_iff.1 h4 x

/-- The universal complex with torsion cohomology has no cohomology below that of the complex. -/
theorem injective_homology_map (hp : IsCoreflection (fun T => IsZero
    ((ModuleCat.localizedModuleFunctor.{v} S).mapDerivedCategory.obj T)) p) (n : ℤ)
    (hK : IsZero ((homologyFunctor (ModuleCat.{v} R) (n - 1)).obj K)) :
    Function.Injective ((homologyFunctor (ModuleCat.{v} R) n).map p) := by
  obtain ⟨X', p', δ, hT, hp'⟩ := exists_triangle_of_adjunction (derivedAdjunction S) K
  obtain ⟨e, he⟩ := hp.exists_iso hp'
  let H := homologyFunctor (ModuleCat.{v} R) n
  have h0 : IsZero ((homologyFunctor (ModuleCat.{v} R) (n - 1)).obj
      ((restriction S).mapDerivedCategory.obj
        ((ModuleCat.localizedModuleFunctor.{v} S).mapDerivedCategory.obj K))) := by
    refine IsZero.of_iso ?_ (((restriction S).mapDerivedHomologyIso (n - 1)).app _)
    refine (restriction S).map_isZero ?_
    exact ((ModuleCat.localizedModuleFunctor S).map_isZero hK).of_iso
      (((ModuleCat.localizedModuleFunctor S).mapDerivedHomologyIso (n - 1)).app K)
  have h1 : Mono (H.map p') := (HomologySequence.mono_homologyMap_mor₁_iff _ hT (n - 1) n).2
    (h0.eq_of_src _ _)
  have h3 : H.map p = H.map e.hom ≫ H.map p' := by rw [← he, H.map_comp]
  rw [← ModuleCat.mono_iff_injective]
  change Mono (H.map p)
  rw [h3]
  infer_instance

end Localization

/-- Localizing a complex keeps torsion cohomology torsion. -/
theorem isTorsion_homology_localization (S S' : Submonoid R)
    [HasDerivedCategory.{w'} (ModuleCat.{v} (Localization S))]
    (K : DerivedCategory (ModuleCat.{v} R)) (n : ℤ)
    (h : Module.IsTorsion' ((homologyFunctor (ModuleCat.{v} R) n).obj K) S') :
    Module.IsTorsion' ((homologyFunctor (ModuleCat.{v} R) n).obj
      ((restriction S).mapDerivedCategory.obj
        ((ModuleCat.localizedModuleFunctor.{v} S).mapDerivedCategory.obj K))) S' := by
  let M := (homologyFunctor (ModuleCat.{v} R) n).obj K
  let e := ((restriction S).mapDerivedHomologyIso n).app
      ((ModuleCat.localizedModuleFunctor.{v} S).mapDerivedCategory.obj K) ≪≫
    (restriction S).mapIso (((ModuleCat.localizedModuleFunctor S).mapDerivedHomologyIso n).app K)
  refine isTorsion_of_iso e.symm fun x => ?_
  obtain ⟨⟨m, s⟩, hm⟩ := IsLocalizedModule.mk'_surjective S (M.localizedModuleMkLinearMap S) x
  obtain ⟨a, ha⟩ := @h m
  refine ⟨a, ?_⟩
  have h0 : (a : R) • IsLocalizedModule.mk' (M.localizedModuleMkLinearMap S) m s = 0 := by
    rw [← IsLocalizedModule.mk'_smul, show (a : R) • m = 0 from ha, IsLocalizedModule.mk'_zero]
  have h1 : algebraMap R (Localization S) a •
      IsLocalizedModule.mk' (M.localizedModuleMkLinearMap S) m s = 0 := by
    rw [algebraMap_smul]
    exact h0
  exact (congrArg (algebraMap R (Localization S) a • ·) hm).symm.trans h1

/-- Every complex has a universal complex with supported cohomology over it. If the complex is in
degrees `≥ m`, then so is the universal one, and its cohomology in degree `m` consists of the
elements killed by powers of every member of the family. -/
theorem exists_isCoreflection {ι : Type*} [Finite ι] (f : ι → R)
    (K : DerivedCategory (ModuleCat.{v} R)) :
    ∃ (X : DerivedCategory (ModuleCat.{v} R)) (p : X ⟶ K),
      IsCoreflection (supportedComplexes f) p ∧ ∀ m, K.IsGE m → X.IsGE m ∧
        Function.Injective ((homologyFunctor (ModuleCat.{v} R) m).map p) ∧
          LinearMap.range ((homologyFunctor (ModuleCat.{v} R) m).map p).hom =
            ⨅ i, Submodule.torsion' R ((homologyFunctor (ModuleCat.{v} R) m).obj K)
              (Submonoid.powers (f i)) := by
  classical
  have := Fintype.ofFinite ι
  let T (s : Finset ι) : ObjectProperty (DerivedCategory (ModuleCat.{v} R)) := fun K =>
    ∀ i ∈ s, ∀ n : ℤ, Module.IsTorsion' ((homologyFunctor (ModuleCat.{v} R) n).obj K)
      (Submonoid.powers (f i))
  have h (s : Finset ι) : ∃ (X : DerivedCategory (ModuleCat.{v} R)) (p : X ⟶ K),
      IsCoreflection (T s) p ∧ ∀ m, K.IsGE m → X.IsGE m ∧
        Function.Injective ((homologyFunctor (ModuleCat.{v} R) m).map p) ∧
          LinearMap.range ((homologyFunctor (ModuleCat.{v} R) m).map p).hom =
            ⨅ i ∈ s, Submodule.torsion' R ((homologyFunctor (ModuleCat.{v} R) m).obj K)
              (Submonoid.powers (f i)) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨K, 𝟙 K, ⟨by simp [T], fun X _ => by simpa using! Function.bijective_id⟩, fun m hm =>
        ⟨hm, ?_, ?_⟩⟩
      · rw [CategoryTheory.Functor.map_id]
        exact Function.injective_id
      · rw [CategoryTheory.Functor.map_id]
        simp only [Finset.notMem_empty, iInf_false, iInf_top]
        exact LinearMap.range_id
    | insert a s ha ih =>
      obtain ⟨Y, q, hq, hq'⟩ := ih
      let (i : ι) : HasDerivedCategory (ModuleCat.{v} (Localization (Submonoid.powers (f i)))) :=
        HasDerivedCategory.standard _
      have hT (i : ι) (K : DerivedCategory (ModuleCat.{v} R)) :=
        isZero_localization_iff (Submonoid.powers (f i)) K
      obtain ⟨X, p, hp, hpq⟩ := hq.exists_inf (derivedAdjunction (Submonoid.powers (f a)))
        (fun Δ hΔ h₂ h₃ i hi => (hT i _).1 (Triangle.isZero₁_of_isZero₂₃ _
          (Functor.map_distinguished _ _ hΔ) ((hT i _).2 (h₂ i hi)) ((hT i _).2 (h₃ i hi))))
        fun X hX i hi n => isTorsion_homology_localization _ _ X n (hX i hi n)
      have hP : T (insert a s) = fun K => IsZero ((ModuleCat.localizedModuleFunctor.{v}
          (Submonoid.powers (f a))).mapDerivedCategory.obj K) ∧ T s K := by
        ext K
        simp only [T, Finset.mem_insert, forall_eq_or_imp, hT]
      refine ⟨X, p ≫ q, hP ▸ hpq, fun m hm => ?_⟩
      obtain ⟨hY, hi, hr⟩ := hq' m hm
      have hY' := (isGE_iff _ _).1 hY
      have hp' (n : ℤ) (hn : n ≤ m) :
          Function.Injective ((homologyFunctor (ModuleCat.{v} R) n).map p) :=
        injective_homology_map hp n (hY' (n - 1) (by lia))
      have hc : ⇑((homologyFunctor (ModuleCat.{v} R) m).map (p ≫ q)) =
          (homologyFunctor (ModuleCat.{v} R) m).map q ∘
            (homologyFunctor (ModuleCat.{v} R) m).map p := by
        rw [Functor.map_comp]
        rfl
      refine ⟨(isGE_iff _ _).2 fun n hn => ?_, hc ▸ hi.comp (hp' m le_rfl), ?_⟩
      · have := ModuleCat.subsingleton_of_isZero (hY' n hn)
        exact ModuleCat.isZero_iff_subsingleton.2 (hp' n hn.le).subsingleton
      · rw [Finset.iInf_insert, ← hr]
        ext x
        have hx : x ∈ LinearMap.range ((homologyFunctor (ModuleCat.{v} R) m).map (p ≫ q)).hom ↔
            ∃ y ∈ LinearMap.range ((homologyFunctor (ModuleCat.{v} R) m).map p).hom,
              (homologyFunctor (ModuleCat.{v} R) m).map q y = x := by
          change x ∈ Set.range ((homologyFunctor (ModuleCat.{v} R) m).map (p ≫ q)) ↔ _
          rw [hc]
          simp
        rw [hx, range_homology_map hp m, Submodule.mem_inf, Submodule.mem_torsion'_iff]
        have hq (c : R) (y) : (homologyFunctor (ModuleCat.{v} R) m).map q (c • y) =
            c • (homologyFunctor (ModuleCat.{v} R) m).map q y :=
          ((homologyFunctor (ModuleCat.{v} R) m).map q).hom.map_smul c y
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨c, hc⟩ := (Submodule.mem_torsion'_iff _ _).1 hy
          exact ⟨⟨c, (hq c y).symm.trans ((congrArg _ hc).trans (map_zero _))⟩, y, rfl⟩
        · rintro ⟨⟨c, hc⟩, y, rfl⟩
          exact ⟨y, (Submodule.mem_torsion'_iff _ _).2 ⟨c, hi ((hq c y).trans (hc.trans
            (map_zero _).symm))⟩, rfl⟩
  obtain ⟨X, p, hp, hp'⟩ := h Finset.univ
  have hT : T Finset.univ = supportedComplexes f := by
    ext K
    simp [T, supportedComplexes]
  exact ⟨X, p, hT ▸ hp, by simpa using hp'⟩

/-- The inclusion of the complexes with supported cohomology has a right adjoint. -/
theorem isLeftAdjoint_supportedComplexes {ι : Type*} [Finite ι] (f : ι → R) :
    (supportedComplexes (R := R) f).ι.IsLeftAdjoint :=
  isLeftAdjoint_ι fun K => by
    obtain ⟨X, p, hp, -⟩ := exists_isCoreflection f K
    exact ⟨X, p, hp⟩

end ComplementaryLemmas.LocalCohomology
