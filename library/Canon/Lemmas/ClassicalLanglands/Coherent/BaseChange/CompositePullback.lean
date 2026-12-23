/-
The pull back of cohomology classes along a composite.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoOpenClass
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.AffineCover
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DegreeZero
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Natural
import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# The pull back of cohomology classes along a composite

To pull back a class of a quasi-coherent module along `g' ≫ g` is to pull it back along `g` and then
along `g'`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.cohomologyPullback_comp`
-/

universe w₁ w₂ w₃ w₄ w₅ w₆ u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A A' A'' : CommRingCat.{u}} {φ : A ⟶ A'} {φ' : A' ⟶ A''} {X X' X'' : Scheme.{u}}
  (f : X ⟶ Spec A) (f' : X' ⟶ Spec A') (f'' : X'' ⟶ Spec A'') (g : X' ⟶ X) (g' : X'' ⟶ X')
  (hg : g ≫ f = f' ≫ Spec.map φ) (hg' : g' ≫ f' = f'' ≫ Spec.map φ') (M : X.Modules)

section Cech

variable {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens)

/-- The components of the image of a Čech cochain under a map of modules. -/
theorem cechComponent_cechModuleRefine {M M' : X.Modules} (u : M ⟶ M') (k : ℕ)
    (x : (cechModuleComplex f U M).X k) (s : FinsetComplex.Simplex ι k) :
    cechComponent f U M' (((FinsetComplex.complex (cechModuleSystem f U M')).extendXIso
        ComplexShape.embeddingUpNat (i := k) rfl).hom
          ((cechModuleRefine u (fun _ ↦ le_rfl) f).f k x)) s =
      u.app _ (cechComponent f U M (((FinsetComplex.complex (cechModuleSystem f U M)).extendXIso
        ComplexShape.embeddingUpNat (i := k) rfl).hom x) s) := by
  let α := Functor.whiskerRight (cechRefineSystem u (U := U) fun _ ↦ le_rfl) (sectionsFunctor f)
  let L := FinsetComplex.complex (cechModuleSystem f U M')
  have h := HomologicalComplex.extendMap_f (FinsetComplex.map α) ComplexShape.embeddingUpNat
    (i := k) (i' := k) rfl
  have h' := (congrArg _ congr($(h).hom x)).trans (Iso.inv_hom_id_apply
    (L.extendXIso ComplexShape.embeddingUpNat (i := k) rfl) _)
  refine (congrArg (fun z ↦ cechComponent f U M' z s) h').trans ?_
  refine (congrArg (cechTermEquiv f U M' s.1) (GradedCech.π_mapObj α _ s)).trans ?_
  exact (cechTermEquiv_cechRefineSystem u (fun _ ↦ le_rfl) f s.1 _).trans
    (congrArg _ (res_self _))

/-- The components of the pull back of a Čech cochain. -/
theorem cechComponent_cechModuleComplexMap (k : ℕ) (x : (cechModuleComplex f U M).X k)
    (s : FinsetComplex.Simplex ι k) :
    cechComponent f' (preimageCover g U) ((pullback g).obj M)
        (((FinsetComplex.complex (cechModuleSystem f' (preimageCover g U)
          ((pullback g).obj M))).extendXIso ComplexShape.embeddingUpNat (i := k) rfl).hom
            ((cechModuleComplexMap f f' g hg (cechPullbackComplex g M U)).f k x)) s =
      pullbackSectionHom g M (inf_preimageCover g U s.1).le (cechComponent f U M
        (((FinsetComplex.complex (cechModuleSystem f U M)).extendXIso ComplexShape.embeddingUpNat
          (i := k) rfl).hom x) s) := by
  refine Eq.trans ?_ (cechComponent_cechModulePullback f U M f' g hg k _ s)
  refine congrArg (fun z ↦ cechComponent f' (preimageCover g U) ((pullback g).obj M) z s) ?_
  have hψ := cechModuleComplexMap_cechPullbackComplex_f g M U f f' hg
    (show ComplexShape.embeddingUpNat.f k = (k : ℤ) from rfl)
  refine (congrArg _ congr($(hψ).hom x)).trans ?_
  exact Iso.inv_hom_id_apply ((FinsetComplex.complex (cechModuleSystem f' (preimageCover g U)
    ((pullback g).obj M))).extendXIso ComplexShape.embeddingUpNat (i := k) rfl) _

variable {c : X'' ⟶ X} (e : g' ≫ g = c)

/-- The pull back of Čech cochains along a composite. -/
theorem cechModuleRefine_cechModuleComplexMap (hc : c ≫ f = f'' ≫ Spec.map (φ ≫ φ'))
    (hU : ∀ i, preimageCover c U i ≤ preimageCover g' (preimageCover g U) i) (i : ℤ)
    (x : (cechModuleComplex f U M).X i) :
    (cechModuleRefine (pullbackCompCongrIso e M).hom hU f'').f i
      ((cechModuleComplexMap f' f'' g' hg' (cechPullbackComplex g' ((pullback g).obj M)
        (preimageCover g U))).f i
          ((cechModuleComplexMap f f' g hg (cechPullbackComplex g M U)).f i x)) =
      (cechModuleComplexMap f f'' c hc (cechPullbackComplex c M U)).f i x := by
  subst e
  by_cases hi : ∃ k : ℕ, (k : ℤ) = i
  · obtain ⟨k, rfl⟩ := hi
    let e := (FinsetComplex.complex (cechModuleSystem f'' (preimageCover (g' ≫ g) U)
      ((pullback (g' ≫ g)).obj M))).extendXIso ComplexShape.embeddingUpNat (i := k) (i' := k) rfl
    apply (ConcreteCategory.bijective_of_isIso e.hom).1
    refine cechObj_ext f'' _ fun s ↦ ?_
    refine Eq.trans ?_ (cechComponent_cechModuleComplexMap f f'' (g' ≫ g) hc M U k x s).symm
    refine (cechComponent_cechModuleRefine f'' (preimageCover g' (preimageCover g U))
      (pullbackCompCongrIso rfl M).hom k _ s).trans ?_
    have h1 := cechComponent_cechModuleComplexMap f' f'' g' hg' ((pullback g).obj M)
      (preimageCover g U) k ((cechModuleComplexMap f f' g hg (cechPullbackComplex g M U)).f k x) s
    rw [cechComponent_cechModuleComplexMap f f' g hg M U k x s] at h1
    exact (congrArg ((pullbackCompCongrIso rfl M).hom.app _) h1).trans
      (pullbackCompCongr_app_pullbackSection rfl M _ _ _ _)
  · have := ModuleCat.subsingleton_of_isZero ((FinsetComplex.complex (cechModuleSystem f''
      (preimageCover (g' ≫ g) U) ((pullback (g' ≫ g)).obj M))).isZero_extend_X
        ComplexShape.embeddingUpNat i fun k hk ↦ hi ⟨k, hk⟩)
    exact this.elim _ _

variable [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₃} X'.Modules] [HasDerivedCategory.{w₄} (ModuleCat.{u} A')]

/-- The pull back of the class of a Čech cocycle is the class of its pull back. -/
theorem exists_cohomologyPullback_eq (hU : ⨆ i, U i = ⊤) (hU' : ⨆ i, preimageCover g U i = ⊤)
    {i : ℤ} (z : (cechModuleComplex f U M).cycles i) :
    ∃ w : (cechModuleComplex f' (preimageCover g U) ((pullback g).obj M)).cycles i,
      (cechModuleComplex f' (preimageCover g U) ((pullback g).obj M)).iCycles i w =
        (cechModuleComplexMap f f' g hg (cechPullbackComplex g M U)).f i
          ((cechModuleComplex f U M).iCycles i z) ∧
      cohomologyPullback f f' g hg M i (cohomologyOfHom f (cechToDerivedSections f M hU) i
          ((cechModuleComplex f U M).homologyπ i z)) =
        cohomologyOfHom f' (cechToDerivedSections f' _ hU') i
          ((cechModuleComplex f' (preimageCover g U) ((pullback g).obj M)).homologyπ i w) := by
  let ψ := cechModuleComplexMap f f' g hg (cechPullbackComplex g M U)
  let K := cechModuleComplex f U M
  let K' := cechModuleComplex f' (preimageCover g U) ((pullback g).obj M)
  have hd : K'.d i (i + 1) (ψ.f i (K.iCycles i z)) = 0 :=
    (ConcreteCategory.congr_hom (ψ.comm i (i + 1)) (K.iCycles i z)).trans
      ((congrArg (ψ.f (i + 1)) (ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z)).trans
        (map_zero (ψ.f (i + 1)).hom))
  have hw := K'.i_cyclesMk (ψ.f i (K.iCycles i z)) (i + 1) (by simp) hd
  refine ⟨K'.cyclesMk _ (i + 1) (by simp) hd, hw, ?_⟩
  exact (ConcreteCategory.congr_hom (cohomologyOfHom_comp_cohomologyPullback f f' g hg _ _ _
    (cechToDerivedSections_comp_pullbackSectionsHom f f' g hg (M := M) hU hU') i) _).trans
      (HomologicalComplex.homologyMap_comp_restrictScalars_homologyπ φ.hom ψ i z _ hw _)

end Cech

variable [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₃} X'.Modules] [HasDerivedCategory.{w₄} (ModuleCat.{u} A')]
  [HasDerivedCategory.{w₅} X''.Modules] [HasDerivedCategory.{w₆} (ModuleCat.{u} A'')]

/-- **The pull back of a class along a composite** is the pull back along both maps. -/
theorem cohomologyPullback_comp [IsSeparated f] [QuasiCompact f] [M.IsQuasicoherent] {c : X'' ⟶ X}
    (e : g' ≫ g = c) (hc : c ≫ f = f'' ≫ Spec.map (φ ≫ φ')) {i : ℤ} (x : cohomologyModule f M i) :
    (cohomologyFunctor f'' i).map (pullbackCompCongrIso e M).hom
        (cohomologyPullback f' f'' g' hg' ((pullback g).obj M) i
          (cohomologyPullback f f' g hg M i x)) =
      cohomologyPullback f f'' c hc M i x := by
  subst e
  have := isSeparated_of_spec f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨n, U, haff, hU⟩ := X.exists_finite_affine_cover
  have hU' : ⨆ i, preimageCover g U i = ⊤ := by
    rw [← Scheme.Hom.preimage_top g, ← hU, Scheme.Hom.preimage_iSup]
  have hU'' : ⨆ i, preimageCover g' (preimageCover g U) i = ⊤ := by
    rw [← Scheme.Hom.preimage_top g', ← hU', Scheme.Hom.preimage_iSup]
  have hs : Function.Surjective (cohomologyOfHom f (cechToDerivedSections f M hU) i) :=
    (ConcreteCategory.bijective_of_isIso
      (cohomologyIsoOfIso f (derivedSectionsObjCechIso f M hU haff) i).hom).2
  obtain ⟨y, rfl⟩ := hs x
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((cechModuleComplex f U M).homologyπ i)).1
    inferInstance y
  obtain ⟨w, hw, h1⟩ := exists_cohomologyPullback_eq f f' g hg M U hU hU' z
  obtain ⟨w', hw', h2⟩ := exists_cohomologyPullback_eq f' f'' g' hg' ((pullback g).obj M)
    (preimageCover g U) hU' hU'' w
  obtain ⟨v, hv, h3⟩ := exists_cohomologyPullback_eq f f'' (g' ≫ g) hc M U hU hU'' z
  let u := (pullbackCompCongrIso (rfl : g' ≫ g = g' ≫ g) M).hom
  let r := cechModuleRefine (U := preimageCover g' (preimageCover g U))
    (U' := preimageCover (g' ≫ g) U) u (fun _ ↦ le_rfl) f''
  let L := cechModuleComplex f'' (preimageCover (g' ≫ g) U) ((pullback (g' ≫ g)).obj M)
  have h4 : HomologicalComplex.cyclesMap r i w' = v := by
    refine (ModuleCat.mono_iff_injective (L.iCycles i)).1 inferInstance ?_
    refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i r i) w').trans ?_
    refine (congrArg (r.f i) (hw'.trans (congrArg _ hw))).trans (Eq.trans ?_ hv.symm)
    exact cechModuleRefine_cechModuleComplexMap f f' f'' g g' hg hg' M U rfl hc (fun _ ↦ le_rfl) i _
  have h5 := cohomologyOfHom_comp_map f'' u _ _ r
    (cechToDerivedSections_comp_map f'' u (fun _ ↦ le_rfl) hU'' hU'') i
  rw [h1, h2, h3, ← h4]
  refine (ConcreteCategory.congr_hom h5 _).trans ?_
  exact congrArg (cohomologyOfHom f'' (cechToDerivedSections f'' _ hU'') i)
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality r i) w')

end AlgebraicGeometry.Scheme.Modules
