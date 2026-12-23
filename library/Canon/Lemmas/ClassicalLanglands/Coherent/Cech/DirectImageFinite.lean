import Canon.Lemmas.Algebra.Homology.AlternatingCech.HomologyClass
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedPushforward
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.ModuleOnKFlat

/-!
# The Čech complex of the direct image of a coherent module

For `f : X ⟶ Y` proper, `Y` locally Noetherian and a finite affine cover of `X`, the direct image
of the ordered Čech complex of a coherent module has coherent homology: over an affine open `W` of
`Y` its sections are the Čech complex of the module on `f ⁻¹ W` over the ring of `W`.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Modules.qcDirectImageSystem`: the direct image of the Čech system.
* `AlgebraicGeometry.Scheme.Modules.coherent_homology_qcDirectImageSystem`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The restriction of a coherent module to an open is coherent. -/
theorem coherent.restrict {M : X.Modules} (hM : coherent M) (D : X.Opens) :
    coherent (M.restrict D.ι) := by
  have := hM.1
  have := isQuasicoherent_pullback_of_isOpenImmersion D.ι M
  refine ⟨isQuasicoherent_of_iso ((restrictFunctorIsoPullback D.ι).app M).symm, fun V hV ↦ ?_⟩
  have := hM.2 _ (hV.image_of_isOpenImmersion D.ι)
  let e : Γ(M, D.ι ''ᵁ V) →ₛₗ[((D.ι.appIso V).hom.hom : Γ(X, D.ι ''ᵁ V) →+* Γ(D, V))]
      Γ(M.restrict D.ι, V) :=
    { toFun := fun x ↦ (M.restrictAppIso D.ι V).inv x
      map_add' := map_add _
      map_smul' := fun r x ↦ congr($(M.smul_restrictAppIso_inv D.ι V r) x) }
  have : RingHomSurjective ((D.ι.appIso V).hom.hom : Γ(X, D.ι ''ᵁ V) →+* Γ(D, V)) :=
    ⟨(ConcreteCategory.bijective_of_isIso (D.ι.appIso V).hom).surjective⟩
  exact Module.Finite.of_surjective e
    (ConcreteCategory.bijective_of_isIso (M.restrictAppIso D.ι V).inv).surjective

/-- The sections over an open of the base, as modules, are exact on quasi-coherent modules over
an affine open. -/
theorem preservesHomology_qcModuleSections {W : Y.Opens} (hW : IsAffineOpen W) :
    ((qcProp Y).ι ⋙ openModuleSections W).PreservesHomology := by
  refine Functor.preservesHomology_of_map_exact _ fun S hS ↦ ?_
  exact (ShortComplex.exact_map_iff_of_faithful _ (forget₂ (ModuleCat Γ(Y, W)) Ab)).1
    (exact_affineSections hW hS)

/-- The preimage of an affine open, over the spectrum of its ring. -/
abbrev overAffine {W : Y.Opens} (hW : IsAffineOpen W) : (f ⁻¹ᵁ W).toScheme ⟶ Spec Γ(Y, W) :=
  (f ∣_ W) ≫ hW.isoSpec.hom

/-- The functions on the base act through their pullbacks. -/
theorem baseToSections_overAffine {W : Y.Opens} (hW : IsAffineOpen W)
    (V : (f ⁻¹ᵁ W).toScheme.Opens) (a : Γ(Y, W)) :
    baseToSections (overAffine f hW) V a =
      f.appLE W ((f ⁻¹ᵁ W).ι ''ᵁ V) ((f ⁻¹ᵁ W).ι_image_le V) a := by
  have : baseToSections (overAffine f hW) V =
      f.appLE W ((f ⁻¹ᵁ W).ι ''ᵁ V) ((f ⁻¹ᵁ W).ι_image_le V) := by
    simp only [baseToSections, overAffine, Scheme.Hom.comp_appTop,
      IsAffineOpen.isoSpec_hom_appTop, Category.assoc, Iso.inv_hom_id_assoc,
      morphismRestrict_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.toScheme_presheaf_map,
      Scheme.Hom.appLE]
    rw [f.naturality_assoc]
    simp only [← Functor.map_comp]
    rfl
  exact congr($this a)

variable {ι : Type} [LinearOrder ι] (U : ι → X.Opens)

omit [LinearOrder ι] in
theorem image_finsetInf_preimage (W : X.Opens) (s : Finset ι) :
    W.ι ''ᵁ (s.inf fun i ↦ W.ι ⁻¹ᵁ U i) = s.inf U ⊓ W := by
  have : s.inf (fun i ↦ W.ι ⁻¹ᵁ U i) = W.ι ⁻¹ᵁ s.inf U := by
    classical
    induction s using Finset.induction with
    | empty => rfl
    | insert i t _ h => rw [Finset.inf_insert, Finset.inf_insert, h]; rfl
  rw [this, image_preimage_ι, inf_comm]

/-- A cochain of the system over the base ring, as a section of the direct image. -/
def directImageTermEquiv (M : X.Modules) {W : Y.Opens} (hW : IsAffineOpen W) (s : Finset ι) :
    ↑((cechModuleSystem (overAffine f hW) (fun i ↦ (f ⁻¹ᵁ W).ι ⁻¹ᵁ U i)
      (M.restrict (f ⁻¹ᵁ W).ι)).obj s) ≃ₗ[Γ(Y, W)]
      ↑((openModuleSections W).obj ((pushforward f).obj (extendOpen (s.inf U) M))) where
  toFun x := (extendEquiv (s.inf U) M (f ⁻¹ᵁ W)).symm
    (M.res (image_finsetInf_preimage U _ s).ge (cechTermEquiv _ _ _ s x))
  invFun y := (cechTermEquiv _ _ _ s).symm
    (M.res (image_finsetInf_preimage U _ s).le (extendEquiv (s.inf U) M (f ⁻¹ᵁ W) y))
  left_inv x := by
    simp only [AddEquiv.apply_symm_apply]
    apply (cechTermEquiv _ _ _ s).injective
    rw [AddEquiv.apply_symm_apply]
    exact (res_res _ _ _).trans (res_self _)
  right_inv y := by
    simp only [AddEquiv.apply_symm_apply]
    apply (extendEquiv (s.inf U) M (f ⁻¹ᵁ W)).injective
    rw [AddEquiv.apply_symm_apply]
    exact (res_res _ _ _).trans (res_self _)
  map_add' x y := by
    rw [map_add]
    exact (congrArg _ (map_add (M.presheaf.map _).hom _ _)).trans (map_add _ _ _)
  map_smul' a x := by
    apply (extendEquiv (s.inf U) M (f ⁻¹ᵁ W)).injective
    let V := s.inf fun i ↦ (f ⁻¹ᵁ W).ι ⁻¹ᵁ U i
    let z : Γ(M, (f ⁻¹ᵁ W).ι ''ᵁ V) := cechTermEquiv _ _ _ s x
    have hz : (cechTermEquiv _ _ _ s (a • x) : Γ(M, (f ⁻¹ᵁ W).ι ''ᵁ V)) =
        f.appLE W _ ((f ⁻¹ᵁ W).ι_image_le V) a • z := by
      rw [← baseToSections_overAffine f hW V a]
      refine (cechTermEquiv_smul _ _ _ s a x).trans ?_
      change ((f ⁻¹ᵁ W).ι.appIso V).inv (baseToSections _ V a) • z = _
      rw [Scheme.Opens.ι_appIso]
      rfl
    rw [AddEquiv.apply_symm_apply, hz, res_smul, RingHom.id_apply]
    change _ = extendEquiv (s.inf U) M (f ⁻¹ᵁ W) (f.app W a • (extendEquiv _ M _).symm _)
    rw [extendEquiv_smul, AddEquiv.apply_symm_apply]
    congr 1
    simp only [Scheme.Hom.appLE]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Category.assoc,
      ← Functor.map_comp]
    rfl

omit [LinearOrder ι] in
/-- The section of the module given by the identification. -/
theorem extendEquiv_directImageTermEquiv (M : X.Modules) {W : Y.Opens} (hW : IsAffineOpen W)
    (s : Finset ι) (x : (cechModuleSystem (overAffine f hW) (fun i ↦ (f ⁻¹ᵁ W).ι ⁻¹ᵁ U i)
      (M.restrict (f ⁻¹ᵁ W).ι)).obj s) :
    extendEquiv (s.inf U) M (f ⁻¹ᵁ W) (directImageTermEquiv f U M hW s x) =
      M.res (image_finsetInf_preimage U _ s).ge (cechTermEquiv _ _ _ s x) :=
  (extendEquiv (s.inf U) M (f ⁻¹ᵁ W)).apply_symm_apply _

/-- Restriction of the sections of a module restricted to an open. -/
theorem res_res_restrict_ι (M : X.Modules) {D E E' : X.Opens} {V V' : D.toScheme.Opens}
    (h : V' ≤ V) (x : Γ(M.restrict D.ι, V)) (ha : E' ≤ D.ι ''ᵁ V') (hb : E' ≤ E)
    (hc : E ≤ D.ι ''ᵁ V) :
    M.res ha ((M.restrict D.ι).res h x) = M.res hb (M.res hc x) := by
  let x' : Γ(M, D.ι ''ᵁ V) := x
  change M.res ha (M.res (D.ι.image_mono h) x') = M.res hb (M.res hc x')
  rw [res_res, res_res]

omit [LinearOrder ι] in
/-- The identification commutes with the transition maps. -/
theorem directImageTermEquiv_naturality (M : X.Modules) {W : Y.Opens} (hW : IsAffineOpen W)
    {s t : Finset ι} (h : s ⊆ t)
    (x : (cechModuleSystem (overAffine f hW) (fun i ↦ (f ⁻¹ᵁ W).ι ⁻¹ᵁ U i)
      (M.restrict (f ⁻¹ᵁ W).ι)).obj s) :
    directImageTermEquiv f U M hW t (FinsetComplex.trans (cechModuleSystem (overAffine f hW)
        (fun i ↦ (f ⁻¹ᵁ W).ι ⁻¹ᵁ U i) (M.restrict (f ⁻¹ᵁ W).ι)) h x) =
      (extendMap (Finset.inf_mono h) M).app (f ⁻¹ᵁ W) (directImageTermEquiv f U M hW s x) := by
  apply (extendEquiv (t.inf U) M (f ⁻¹ᵁ W)).injective
  refine (extendEquiv_directImageTermEquiv f U M hW t _).trans ?_
  refine Eq.trans ?_ (extendEquiv_map (Finset.inf_mono h) (W := f ⁻¹ᵁ W) (M := M)
    (directImageTermEquiv f U M hW s x)).symm
  refine Eq.trans ?_ (congrArg (M.res _) (extendEquiv_directImageTermEquiv f U M hW s x)).symm
  rw [cechTermEquiv_trans]
  exact res_res_restrict_ι M (Finset.inf_mono h) _ _ _ _

variable [∀ s : Finset ι, QuasiCompact (s.inf U).ι] [QuasiCompact f] [QuasiSeparated f]

/-- The direct image of the Čech system of quasi-coherent modules. -/
abbrev qcDirectImageSystem : (qcProp X).FullSubcategory ⥤ Finset ι ⥤ (qcProp Y).FullSubcategory :=
  qcCechSystem U ⋙ (Functor.whiskeringRight _ _ _).obj (qcPushforward f)

/-- Over an affine open the sections of the direct image of the Čech system are the Čech system
of the preimage over the ring of the open. -/
def directImageSectionsIso (H : (qcProp X).FullSubcategory) {W : Y.Opens} (hW : IsAffineOpen W) :
    cechModuleSystem (overAffine f hW) (fun i ↦ (f ⁻¹ᵁ W).ι ⁻¹ᵁ U i)
        (H.obj.restrict (f ⁻¹ᵁ W).ι) ≅
      (qcDirectImageSystem f U).obj H ⋙ (qcProp Y).ι ⋙ openModuleSections W :=
  NatIso.ofComponents (fun s ↦ (directImageTermEquiv f U H.obj hW s).toModuleIso)
    fun h ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      directImageTermEquiv_naturality f U H.obj hW h.le x

variable [Fintype ι]

/-- Over an affine open the sections of the homology of the direct image of the Čech complex are
the homology of the Čech complex over the ring of the open. -/
def homologyDirectImageSectionsIso (H : (qcProp X).FullSubcategory) {W : Y.Opens}
    (hW : IsAffineOpen W) (q : ℕ) :
    (FinsetComplex.complex (cechModuleSystem (overAffine f hW) (fun i ↦ (f ⁻¹ᵁ W).ι ⁻¹ᵁ U i)
        (H.obj.restrict (f ⁻¹ᵁ W).ι))).homology q ≅
      (openModuleSections W).obj
        ((FinsetComplex.complex ((qcDirectImageSystem f U).obj H)).homology q).obj :=
  have := preservesHomology_qcModuleSections hW
  (HomologicalComplex.homologyFunctor _ _ q).mapIso
    (@asIso _ _ _ _ _ (AlternatingCech.isIso_finsetComplexMap
      (directImageSectionsIso f U H hW).hom) ≪≫
      (FinsetComplex.mapIso ((qcDirectImageSystem f U).obj H)
        ((qcProp Y).ι ⋙ openModuleSections W)).symm) ≪≫
    ((FinsetComplex.complex ((qcDirectImageSystem f U).obj H)).sc q).mapHomologyIso
      ((qcProp Y).ι ⋙ openModuleSections W)

variable [IsProper f] [IsLocallyNoetherian Y]
  (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))

include hUf in
/-- **Finiteness.** The direct image of the Čech complex of a coherent module has coherent
homology. -/
theorem coherent_homology_qcDirectImageSystem (hU : ⨆ i, U i = ⊤)
    (H : (qcProp X).FullSubcategory) (hH : coherent H.obj) (q : ℕ) :
    coherent ((FinsetComplex.complex ((qcDirectImageSystem f U).obj H)).homology q).obj := by
  refine ⟨ObjectProperty.FullSubcategory.property _, fun W hW ↦ ?_⟩
  have := isNoetherianRing_sections hW
  let U' (i : ι) := (f ⁻¹ᵁ W).ι ⁻¹ᵁ U i
  have hU' : ⨆ i, U' i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hU]
    rfl
  have haff (i : ι) : IsAffineOpen (U' i) := by
    rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (f ⁻¹ᵁ W).ι, image_preimage_ι, inf_comm]
    simpa using hUf {i} (Finset.singleton_nonempty i) W hW
  have : (f ⁻¹ᵁ W).toScheme.IsSeparated := isSeparated_of_spec (overAffine f hW)
  have : IsLocallyNoetherian (f ⁻¹ᵁ W).toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (overAffine f hW)
  have : CompactSpace ↥(f ⁻¹ᵁ W).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (overAffine f hW)
  have : IsNoetherian (f ⁻¹ᵁ W).toScheme := {}
  have hfin : HasFiniteCech (overAffine f hW) U' (H.obj.restrict (f ⁻¹ᵁ W).ι) :=
    (isExactClass_hasFiniteCech (overAffine f hW) haff).of_coherent
      (fun η ↦ exists_isTestModule_hasFiniteCech (overAffine f hW) hU' haff η)
      (hH.restrict _)
  have := hfin q
  exact Module.Finite.equiv (homologyDirectImageSectionsIso f U H hW q).toLinearEquiv

end AlgebraicGeometry.Scheme.Modules
