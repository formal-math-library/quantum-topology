import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.AffineCover
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DegreeZero
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.PullbackComplex
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.BaseChange
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.Packaging
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso

/-!
# Sections of a flat family of coherent modules after a base change

For a coherent module on a scheme proper over a Noetherian ring `A`, flat over `A`, one map
`d : K₀ ⟶ K₁` of finitely generated projective `A`-modules has the global sections of the module
as kernel, and after every change of base `A ⟶ A'` its kernel is the module of global sections of
the pullback, compatibly with pullback of sections.
This is the tool of semicontinuity and of the seesaw theorem.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_sectionsModel`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits ModuleCat
open scoped ChangeOfRings

noncomputable section

namespace CochainComplex

variable {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{u} R) ℤ}

/-- A quasi-isomorphism between complexes in non-negative degrees is bijective on the cocycles of
degree zero. -/
theorem existsUnique_cocycle_of_quasiIsoAt_zero (φ : K ⟶ L) [QuasiIsoAt φ 0] [K.IsStrictlyGE 0]
    [L.IsStrictlyGE 0] {z : L.X 0} (hz : L.d 0 1 z = 0) :
    ∃! x : K.X 0, K.d 0 1 x = 0 ∧ φ.f 0 x = z := by
  obtain ⟨hsurj, hinj⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff φ (-1) 0 1
    (by simp) (by simp)).1 inferInstance
  have := ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyGE 0 (-1) (by norm_num))
  have := ModuleCat.subsingleton_of_isZero (L.isZero_of_isStrictlyGE 0 (-1) (by norm_num))
  obtain ⟨x, w, hx, rfl⟩ := hsurj z hz
  refine ⟨x, ⟨hx, ?_⟩, fun y ⟨hy, hxy⟩ ↦ ?_⟩
  · rw [Subsingleton.elim w 0, map_zero, add_zero]
  · rw [Subsingleton.elim w 0, map_zero, add_zero] at hxy
    obtain ⟨v, hv⟩ := hinj (y - x) 0 (by rw [map_sub, hy, hx, sub_zero])
      (by rw [map_sub, hxy, sub_self, map_zero])
    rw [Subsingleton.elim v 0, map_zero, sub_eq_zero] at hv
    exact hv

/-- A quasi-isomorphism between complexes in non-negative degrees induces an additive bijection
of the cocycles of degree zero. -/
theorem exists_equiv_cocycles_of_quasiIsoAt_zero (φ : K ⟶ L) [QuasiIsoAt φ 0] [K.IsStrictlyGE 0]
    [L.IsStrictlyGE 0] :
    ∃ e : LinearMap.ker (K.d 0 1).hom ≃ₗ[R] LinearMap.ker (L.d 0 1).hom,
      ∀ x, (e x).1 = φ.f 0 x.1 := by
  let F : LinearMap.ker (K.d 0 1).hom →ₗ[R] LinearMap.ker (L.d 0 1).hom :=
    ((φ.f 0).hom.comp (Submodule.subtype _)).codRestrict _ fun x ↦ by
      have h := congr($(φ.comm 0 1).hom x.1)
      exact LinearMap.mem_ker.2 (h.trans ((congrArg _ (LinearMap.mem_ker.1 x.2)).trans (map_zero (φ.f 1).hom)))
  refine ⟨LinearEquiv.ofBijective F ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩, fun _ ↦ rfl⟩
  · exact Subtype.ext ((existsUnique_cocycle_of_quasiIsoAt_zero φ
      (z := (F x).1) (LinearMap.mem_ker.1 (F x).2)).unique ⟨x.2, rfl⟩
        ⟨y.2, congrArg Subtype.val h.symm⟩)
  · obtain ⟨x, ⟨hx, hxz⟩, -⟩ := existsUnique_cocycle_of_quasiIsoAt_zero φ
      (z := z.1) (LinearMap.mem_ker.1 z.2)
    exact ⟨⟨x, LinearMap.mem_ker.2 hx⟩, Subtype.ext hxz⟩

end CochainComplex

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ModuleCat.extendScalars_additive_of_adj

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)

/-- The cocycles of degree zero of the integer-indexed Čech complex are the global sections. -/
theorem exists_equiv_cechModuleComplex_cocycles {ι : Type} [LinearOrder ι] [Fintype ι]
    (U : ι → X.Opens) (M : X.Modules) (hU : ⨆ i, U i = ⊤) :
    ∃ e : LinearMap.ker ((cechModuleComplex f U M).d 0 1).hom ≃+ Γ(M, ⊤),
      (∀ (a : A) x, e (a • x) = baseToSections f ⊤ a • e x) ∧
        ∀ x s, cechComponent f U M (((FinsetComplex.complex (cechModuleSystem f U M)).extendXIso
          ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom x.1) s = M.res le_top (e x) := by
  obtain ⟨e, he, hes⟩ := exists_equiv_cocycles f U M hU
  let C := FinsetComplex.complex (cechModuleSystem f U M)
  let i₀ : (cechModuleComplex f U M).X 0 ≅ C.X 0 :=
    C.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl
  let i₁ : (cechModuleComplex f U M).X 1 ≅ C.X 1 :=
    C.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl
  have hd : (cechModuleComplex f U M).d 0 1 ≫ i₁.hom =
      i₀.hom ≫ FinsetComplex.d (cechModuleSystem f U M) 0 := by
    rw [← FinsetComplex.complex_d]
    show (C.extend _).d 0 1 ≫ _ = _
    rw [C.extend_d_eq ComplexShape.embeddingUpNat (i' := 0) (j' := 1) (i := 0) (j := 1) rfl rfl]
    simp [i₀, i₁, C]
  have hmap : (LinearMap.ker ((cechModuleComplex f U M).d 0 1).hom).map i₀.toLinearEquiv.toLinearMap =
      LinearMap.ker (FinsetComplex.d (cechModuleSystem f U M) 0).hom := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [LinearMap.mem_ker]
      exact congr($(hd).hom x).symm.trans ((congrArg _ (LinearMap.mem_ker.1 hx)).trans (map_zero i₁.hom.hom))
    · intro hy
      refine ⟨i₀.inv y, LinearMap.mem_ker.2 ((ConcreteCategory.bijective_of_isIso i₁.hom).1 ?_),
        i₀.inv_hom_id_apply y⟩
      refine (congr($(hd).hom (i₀.inv y))).trans ?_
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, i₀.inv_hom_id_apply, LinearMap.mem_ker.1 hy,
        map_zero]
  let E := i₀.toLinearEquiv.ofSubmodules _ _ hmap
  exact ⟨E.toAddEquiv.trans e, fun a x ↦ (congrArg e (E.map_smul a x)).trans (he a (E x)),
    fun x s ↦ hes (E x) s⟩

/-- A complex computing Čech cohomology has finitely generated cohomology. -/
theorem finite_homology_cechModuleComplex [IsNoetherianRing A] [IsProper f] {ι : Type}
    [LinearOrder ι] [Fintype ι] {U : ι → X.Opens} {M : X.Modules} (hM : coherent M)
    (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i)) (i : ℤ) :
    Module.Finite A ((cechModuleComplex f U M).homology i) := by
  classical
  have : X.IsSeparated := isSeparated_of_spec f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have hfin := (isExactClass_hasFiniteCech f haff).of_coherent
    (fun η ↦ exists_isTestModule_hasFiniteCech f hU haff η) hM
  by_cases hi : ∃ k, ComplexShape.embeddingUpNat.f k = i
  · obtain ⟨k, hk⟩ := hi
    have := hfin k
    exact Module.Finite.equiv ((FinsetComplex.complex (cechModuleSystem f U M)).extendHomologyIso
      ComplexShape.embeddingUpNat hk).symm.toLinearEquiv
  · have hz : IsZero ((cechModuleComplex f U M).homology i) :=
      HomologicalComplex.exactAt_iff_isZero_homology _ _ |>.1
        ((FinsetComplex.complex (cechModuleSystem f U M)).extend_exactAt _ i fun k hk ↦ hi ⟨k, hk⟩)
    have := ModuleCat.subsingleton_of_isZero hz
    infer_instance

section Model

variable {A' : CommRingCat.{u}} {X' : Scheme.{u}} [X.IsSeparated] {f' : X' ⟶ Spec A'}
  {g : X' ⟶ X} {φ : A ⟶ A'} (h : IsPullback g f' f (Spec.map φ))
  {ι : Type} [LinearOrder ι] [Fintype ι] {U : ι → X.Opens} {M : X.Modules} [M.IsQuasicoherent]
  (hM : IsFlatOverSpec f M) (haff : ∀ i, IsAffineOpen (U i))
  {K : CochainComplex (ModuleCat.{u} A) ℤ} (q : K ⟶ cechModuleComplex f U M) [QuasiIso q]
  (n : ℕ) [K.IsStrictlyLE n] (hK : ∀ i, Module.Flat A (K.X i))

include hM haff q n hK in
/-- A flat model of the Čech complex, extended to a base `A'`, is a model of the Čech complex of
the pullback. -/
theorem quasiIso_extendScalars_comp_cechModuleComplexMap :
    QuasiIso (((extendScalars.{u, u, u} φ.hom).mapHomologicalComplex _).map q ≫
      (ModuleCat.extendRestrictScalarsAdj φ.hom).transposeComplexHom
        (cechModuleComplexMap f f' g h.w (cechPullbackComplex g M U))) := by
  let N : ℤ := max n (Fintype.card ι)
  have : K.IsStrictlyLE N := K.isStrictlyLE_of_le n N (le_max_left _ _)
  have : (cechModuleComplex f U M).IsStrictlyLE N :=
    CochainComplex.isStrictlyLE_of_le _ (Fintype.card ι) N (le_max_right _ _)
  have := CochainComplex.quasiIso_map_extendScalars φ.hom q N hK (flat_cechModuleComplex f hM haff)
  have := isIso_transposeComplexHom_cechPullbackComplex M h haff
  infer_instance

include hM haff q n hK in
/-- A flat model of the Čech complex computes the sections of the module, and after every change
of base those of the pullback, compatibly with pullback of sections. -/
theorem exists_equiv_cocycles_extendScalars [K.IsStrictlyGE 0] (hU : ⨆ i, U i = ⊤) :
    ∃ e : LinearMap.ker (K.d 0 1).hom ≃+ Γ(M, ⊤),
      (∀ (a : A) x, e (a • x) = baseToSections f ⊤ a • e x) ∧
      ∀ {A' : CommRingCat.{u}} (φ : A ⟶ A') {X' : Scheme.{u}} (f' : X' ⟶ Spec A') (g : X' ⟶ X)
        (_ : IsPullback g f' f (Spec.map φ)),
      ∃ e' : LinearMap.ker ((extendScalars.{u, u, u} φ.hom).map (K.d 0 1)).hom ≃+
          Γ((pullback g).obj M, ⊤),
        (∀ (a : A') x, e' (a • x) = baseToSections f' ⊤ a • e' x) ∧
        ∀ x : LinearMap.ker (K.d 0 1).hom, ∀ hx, e' ⟨(1 : A') ⊗ₜ[A, φ.hom] x.1, hx⟩ =
          pullbackSectionHom g M (le_top : (⊤ : X'.Opens) ≤ g ⁻¹ᵁ ⊤) (e x) := by
  obtain ⟨eq, heq⟩ := CochainComplex.exists_equiv_cocycles_of_quasiIsoAt_zero q
  obtain ⟨eC, heC, heCs⟩ := exists_equiv_cechModuleComplex_cocycles f U M hU
  refine ⟨eq.toAddEquiv.trans eC,
    fun a x ↦ (congrArg eC (eq.map_smul a x)).trans (heC a (eq x)), ?_⟩
  intro A' φ X' f' g h
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom
  let ψ := cechModuleComplexMap f f' g h.w (cechPullbackComplex g M U)
  let P : CochainComplex (ModuleCat.{u} A') ℤ :=
    ((extendScalars.{u, u, u} φ.hom).mapHomologicalComplex _).obj K
  have : P.IsStrictlyGE 0 := CochainComplex.isStrictlyGE_mapHomologicalComplex _ _ _
  let q' : P ⟶ cechModuleComplex f' (preimageCover g U) ((pullback g).obj M) :=
    ((extendScalars.{u, u, u} φ.hom).mapHomologicalComplex _).map q ≫ adj.transposeComplexHom ψ
  have : QuasiIso q' := quasiIso_extendScalars_comp_cechModuleComplexMap f h hM haff q n hK
  obtain ⟨eq', heq'⟩ := CochainComplex.exists_equiv_cocycles_of_quasiIsoAt_zero q'
  have hU' : ⨆ i, preimageCover g U i = ⊤ := by
    refine top_le_iff.1 fun x _ ↦ ?_
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hU.ge (show g x ∈ (⊤ : X.Opens) from trivial))
    exact Opens.mem_iSup.2 ⟨j, hj⟩
  obtain ⟨eC', heC', heCs'⟩ :=
    exists_equiv_cechModuleComplex_cocycles f' (preimageCover g U) ((pullback g).obj M) hU'
  refine ⟨eq'.toAddEquiv.trans eC', fun a x ↦ (congrArg eC' (eq'.map_smul a x)).trans
    (heC' a (eq' x)), fun x hx ↦ eq_of_res_eq (preimageCover g U) _ hU' fun s ↦ ?_⟩
  refine (heCs' (eq' ⟨_, hx⟩) s).symm.trans ?_
  have key : (eq' ⟨(1 : A') ⊗ₜ[A, φ.hom] x.1, hx⟩).1 = ψ.f 0 (eq x).1 := by
    rw [heq', heq]
    have h := adj.homEquiv_unit _ _ ((adj.transposeComplexHom ψ).f 0)
    exact congr($(((adj.homEquiv _ _).apply_symm_apply (ψ.f 0)).symm.trans h).hom
      (q.f 0 x.1)).symm
  rw [key]
  have hψ := cechModuleComplexMap_cechPullbackComplex_f g M U f f' h.w
    (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
  refine (congrArg (fun z ↦ cechComponent f' (preimageCover g U) ((pullback g).obj M) z s)
    ((congrArg _ congr($(hψ).hom (eq x).1)).trans
      (Iso.inv_hom_id_apply ((FinsetComplex.complex (cechModuleSystem f' (preimageCover g U)
        ((pullback g).obj M))).extendXIso ComplexShape.embeddingUpNat
          (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)) _))).trans ?_
  refine (cechComponent_cechModulePullback f U M f' g h.w 0 _ s).trans ?_
  refine (congrArg (pullbackSectionHom g M (inf_preimageCover g U s.1).le)
    (heCs (eq x) s)).trans ?_
  rw [res_pullbackSection, pullbackSection_res]
  rfl

end Model

/-- **Sections of a flat family**: one map of finitely generated projective modules computes the
global sections of a flat coherent family after every change of base, compatibly with pullback of
sections. -/
theorem exists_sectionsModel [IsNoetherianRing A] [IsProper f] {M : X.Modules} (hM : coherent M)
    (hflat : IsFlatOverSpec f M) :
    ∃ (K₀ K₁ : ModuleCat.{u} A) (d : K₀ ⟶ K₁),
      (Module.Finite A K₀ ∧ Module.Projective A K₀) ∧
      (Module.Finite A K₁ ∧ Module.Projective A K₁) ∧
      ∃ e : LinearMap.ker d.hom ≃+ Γ(M, ⊤),
        (∀ (a : A) x, e (a • x) = baseToSections f ⊤ a • e x) ∧
        ∀ {A' : CommRingCat.{u}} (φ : A ⟶ A') {X' : Scheme.{u}} (f' : X' ⟶ Spec A')
          (g : X' ⟶ X) (_ : IsPullback g f' f (Spec.map φ)),
          ∃ e' : LinearMap.ker ((extendScalars.{u, u, u} φ.hom).map d).hom ≃+
              Γ((pullback g).obj M, ⊤),
            (∀ (a : A') x, e' (a • x) = baseToSections f' ⊤ a • e' x) ∧
            ∀ x : LinearMap.ker d.hom, ∀ hx, e' ⟨(1 : A') ⊗ₜ[A, φ.hom] x.1, hx⟩ =
              pullbackSectionHom g M (le_top : (⊤ : X'.Opens) ≤ g ⁻¹ᵁ ⊤) (e x) := by
  classical
  have : X.IsSeparated := isSeparated_of_spec f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have := hM.1
  obtain ⟨n, U, haff, hU⟩ := Scheme.exists_finite_affine_cover X
  obtain ⟨K, q, hK0, hKn, hKfp, hq⟩ := CochainComplex.exists_finite_projective_quasiIso
    (Fintype.card (Fin n)) (cechModuleComplex f U M) (flat_cechModuleComplex f hflat haff)
    (finite_homology_cechModuleComplex f hM hU haff)
  have hflatK (i : ℤ) : Module.Flat A (K.X i) := by
    have := (hKfp i).2
    infer_instance
  exact ⟨K.X 0, K.X 1, K.d 0 1, hKfp 0, hKfp 1,
    exists_equiv_cocycles_extendScalars f hflat haff q (Fintype.card (Fin n)) hflatK hU⟩

end AlgebraicGeometry.Scheme.Modules
