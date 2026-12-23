import Canon.ClassicalLanglands.CohomologyBaseChange
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Comparison
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackSection

/-!
# Pullback maps of Čech complexes

For `g : X' ⟶ X`, a module `M` on `X` and opens `U i` with preimages `U' i`, pullback of
sections gives a map from the Čech complex of `M` to the pushforward of that of `g^* M`,
compatible with the augmentations. For `X'` over `Spec A'` it gives a map of the Čech systems of
`A`-modules, scalars being restricted along `A ⟶ A'`.

## Main definitions and results

* `cechPullbackSystem`, `cechPullback`: the maps of systems and of complexes of sheaves.
* `cechAugmentation_pullback`: compatibility with the augmentations.
* `cechModulePullbackSystem`: the map of systems of modules, with `cechTermEquiv_pullback`.
* `map_cechPullback_sections`: it is the image of `cechPullback` under global sections.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace CategoryTheory.FinsetComplex

universe w v v' u₁ u₂

variable {ι : Type w} [Fintype ι] {C : Type u₁} [Category.{v} C] [Preadditive C]
  [HasFiniteProducts C]

/-- A map of systems commutes with the projections. -/
lemma mapObj_proj {G G' : Finset ι ⥤ C} (α : G ⟶ G') (n : ℕ) (s : Finset ι) :
    mapObj α n ≫ proj G' n s = proj G n s ≫ α.app s := by
  by_cases hs : s.card = n + 1 <;> simp [mapObj, proj, hs]

variable [LinearOrder ι] {D : Type u₂} [Category.{v'} D] [Preadditive D] [HasFiniteProducts D]
  (G : Finset ι ⥤ C) (F : C ⥤ D) [F.Additive]
  [∀ n, PreservesLimit (Discrete.functor fun s : Simplex ι n ↦ G.obj s.1) F]

/-- The comparison with the image under a functor commutes with the projections. -/
lemma mapIso_hom_f_proj (n : ℕ) (s : Finset ι) :
    (mapIso G F).hom.f n ≫ proj (G ⋙ F) n s = F.map (proj G n s) := by
  by_cases hs : s.card = n + 1
  · simp only [proj, hs, ↓reduceDIte]
    exact piComparison_comp_π F _ _
  · simp only [proj, hs, ↓reduceDIte, F.map_zero]
    exact comp_zero

end CategoryTheory.FinsetComplex

/-- The components of a whiskered transformation followed by another one. -/
lemma CategoryTheory.NatTrans.whiskerRight_comp_whiskerLeft_app {A B C D E : Type*} [Category* A]
    [Category* B] [Category* C] [Category* D] [Category* E] {F : A ⥤ B} {G : A ⥤ C} {P : C ⥤ B}
    {S : B ⥤ D} {T : C ⥤ E} {R : E ⥤ D} (α : F ⟶ G ⋙ P) (η : P ⋙ S ⟶ T ⋙ R) (a : A) :
    (Functor.whiskerRight α S ≫ (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ η ≫
      (Functor.associator _ _ _).inv).app a = S.map (α.app a) ≫ η.app (G.obj a) := by
  simp

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X X' : Scheme.{u}} (g : X' ⟶ X) (M : X.Modules) {ι : Type}

variable {g} in
/-- The opens used by `extendPullback`. -/
lemma preimage_inf_le_of_le {D : X.Opens} {D' : X'.Opens} (h : D' ≤ g ⁻¹ᵁ D) (W : X.Opens) :
    D' ⊓ g ⁻¹ᵁ W ≤ g ⁻¹ᵁ (D ⊓ W) :=
  fun _ ha ↦ ⟨h ha.1, ha.2⟩

/-- Pullback of sections on the extensions from opens `D` and `D' ≤ g⁻¹ D`. -/
def extendPullback {D : X.Opens} {D' : X'.Opens} (h : D' ≤ g ⁻¹ᵁ D) :
    extendOpen D M ⟶ (pushforward g).obj (extendOpen D' ((pullback g).obj M)) :=
  homOfSections
    (fun W ↦ ((extendEquiv D' ((pullback g).obj M) (g ⁻¹ᵁ W)).symm.toAddMonoidHom.comp
      (pullbackSectionHom g M (preimage_inf_le_of_le h W))).comp (extendEquiv D M W).toAddMonoidHom)
    (fun {W V} hVW x ↦ by
      let e := fun W ↦ extendEquiv D' ((pullback g).obj M) (g ⁻¹ᵁ W)
      let N := extendOpen D' ((pullback g).obj M)
      change (e V).symm (pullbackSectionHom g M (preimage_inf_le_of_le h V)
          (extendEquiv D M V ((extendOpen D M).res hVW x))) =
        N.res (g.preimage_mono hVW) ((e W).symm (pullbackSectionHom g M (preimage_inf_le_of_le h W)
          (extendEquiv D M W x)))
      apply (e V).injective
      rw [AddEquiv.apply_symm_apply, extendEquiv_res, extendEquiv_res, AddEquiv.apply_symm_apply,
        pullbackSection_res, res_pullbackSection])
    (fun W r x ↦ by
      let e := extendEquiv D' ((pullback g).obj M) (g ⁻¹ᵁ W)
      let z : Γ(extendOpen D' ((pullback g).obj M), g ⁻¹ᵁ W) :=
        e.symm (pullbackSectionHom g M (preimage_inf_le_of_le h W) (extendEquiv D M W x))
      change e.symm (pullbackSectionHom g M (preimage_inf_le_of_le h W) (extendEquiv D M W (r • x))) =
        g.app W r • z
      apply e.injective
      rw [AddEquiv.apply_symm_apply, extendEquiv_smul, pullbackSection_smul, extendEquiv_smul,
        AddEquiv.apply_symm_apply]
      congr 1
      simp only [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE]
      rfl)

lemma extendEquiv_extendPullback {D : X.Opens} {D' : X'.Opens} (h : D' ≤ g ⁻¹ᵁ D) (W : X.Opens)
    (x : Γ(extendOpen D M, W)) :
    extendEquiv D' ((pullback g).obj M) (g ⁻¹ᵁ W) ((extendPullback g M h).app W x) =
      pullbackSectionHom g M (preimage_inf_le_of_le h W) (extendEquiv D M W x) :=
  (extendEquiv D' ((pullback g).obj M) (g ⁻¹ᵁ W)).apply_symm_apply _

/-- Pullback of sections commutes with the transition maps. -/
lemma extendMap_extendPullback {D E : X.Opens} {D' E' : X'.Opens} (hD : D' ≤ g ⁻¹ᵁ D)
    (hE : E' ≤ g ⁻¹ᵁ E) (hle : E ≤ D) (hle' : E' ≤ D') :
    extendMap hle M ≫ extendPullback g M hE =
      extendPullback g M hD ≫ (pushforward g).map (extendMap hle' ((pullback g).obj M)) := by
  refine hom_ext _ _ fun W ↦ ?_
  ext x
  let M' := (pullback g).obj M
  let a : Γ(extendOpen E' M', g ⁻¹ᵁ W) := (extendPullback g M hE).app W ((extendMap hle M).app W x)
  let b : Γ(extendOpen D' M', g ⁻¹ᵁ W) := (extendPullback g M hD).app W x
  show a = (extendMap hle' M').app (g ⁻¹ᵁ W) b
  apply (extendEquiv E' M' (g ⁻¹ᵁ W)).injective
  rw [extendEquiv_map, extendEquiv_extendPullback, extendEquiv_map, extendEquiv_extendPullback,
    pullbackSection_res, res_pullbackSection]

variable (U : ι → X.Opens)

/-- The preimages of the opens. -/
abbrev preimageCover : ι → X'.Opens := fun i ↦ g ⁻¹ᵁ U i

/-- The intersection of the preimages is the preimage of the intersection. -/
lemma inf_preimageCover (s : Finset ι) : s.inf (preimageCover g U) = g ⁻¹ᵁ s.inf U := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.inf_cons, Finset.inf_cons, ih, Scheme.Hom.preimage_inf]

/-- Pullback of sections as a map of Čech systems. -/
def cechPullbackSystem :
    cechSystem U M ⟶ cechSystem (preimageCover g U) ((pullback g).obj M) ⋙ pushforward g where
  app s := extendPullback g M (inf_preimageCover g U s).le
  naturality s t h := extendMap_extendPullback g M (inf_preimageCover g U s).le
    (inf_preimageCover g U t).le (Finset.inf_mono h.le) (Finset.inf_mono h.le)

/-- The units of extension commute with pullback. -/
lemma extendUnit_extendPullback {D : X.Opens} {D' : X'.Opens} (h : D' ≤ g ⁻¹ᵁ D) :
    extendUnit D M ≫ extendPullback g M h =
      (pullbackPushforwardAdjunction g).unit.app M ≫
        (pushforward g).map (extendUnit D' ((pullback g).obj M)) := by
  refine hom_ext _ _ fun W ↦ ?_
  ext x
  let M' := (pullback g).obj M
  apply (extendEquiv D' M' (g ⁻¹ᵁ W)).injective
  let a : Γ(extendOpen D' M', g ⁻¹ᵁ W) := (extendPullback g M h).app W ((extendUnit D M).app W x)
  let b : Γ(M', g ⁻¹ᵁ W) := ((pullbackPushforwardAdjunction g).unit.app M).app W x
  show extendEquiv D' M' _ a = extendEquiv D' M' _ ((extendUnit D' M').app (g ⁻¹ᵁ W) b)
  rw [extendEquiv_extendPullback, extendEquiv_unit, extendEquiv_unit, pullbackSection_res]
  rfl

variable [LinearOrder ι] [Fintype ι]

/-- Pullback of sections as a map of Čech complexes of sheaves. -/
def cechPullback : cechComplex U M ⟶ ((pushforward g).mapHomologicalComplex _).obj
    (cechComplex (preimageCover g U) ((pullback g).obj M)) :=
  FinsetComplex.map (cechPullbackSystem g M U) ≫
    (FinsetComplex.mapIso (cechSystem (preimageCover g U) ((pullback g).obj M))
      (pushforward g)).inv

lemma cechPullback_f_proj (n : ℕ) (s : Finset ι) :
    (cechPullback g M U).f n ≫ (pushforward g).map
        (FinsetComplex.proj (cechSystem (preimageCover g U) ((pullback g).obj M)) n s) =
      FinsetComplex.proj (cechSystem U M) n s ≫ (cechPullbackSystem g M U).app s := by
  rw [← FinsetComplex.mapIso_hom_f_proj, ← Category.assoc, cechPullback,
    ← HomologicalComplex.comp_f, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    FinsetComplex.map_f, FinsetComplex.mapObj_proj]

/-- The pullback map commutes with the augmentations. -/
lemma cechAugmentation_pullback :
    cechAugmentation U M ≫ (cechPullback g M U).f 0 =
      (pullbackPushforwardAdjunction g).unit.app M ≫
        (pushforward g).map (cechAugmentation (preimageCover g U) ((pullback g).obj M)) := by
  let U' := preimageCover g U
  let M' := (pullback g).obj M
  let e := PreservesProduct.iso (pushforward g)
    fun s : FinsetComplex.Simplex ι 0 ↦ (cechSystem U' M').obj s.1
  refine (cancel_mono e.hom).1 (Pi.hom_ext _ _ fun s ↦ ?_)
  have hπ : e.hom ≫ Pi.π _ s = (pushforward g).map (FinsetComplex.proj (cechSystem U' M') 0 s.1) := by
    rw [FinsetComplex.proj, dif_pos s.2]
    exact piComparison_comp_π _ _ _
  simp only [Category.assoc, hπ]
  rw [cechPullback_f_proj, ← Functor.map_comp, cechAugmentation, cechAugmentation,
    Category.assoc, Category.assoc, FinsetComplex.augmentation_proj _ s.2,
    ← Category.assoc (FinsetComplex.augmentation _),
    FinsetComplex.augmentation_proj _ s.2, Functor.map_comp,
    (cechPullbackSystem g M U).naturality, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (pushforward g).map (FinsetComplex.trans (cechSystem U' M')
    (Finset.empty_subset s.1))) (extendUnit_extendPullback g M (inf_preimageCover g U ∅).le)

section Sections

variable {A A' : CommRingCat.{u}} {φ : A ⟶ A'} (f : X ⟶ Spec A) (f' : X' ⟶ Spec A')
  (h : g ≫ f = f' ≫ Spec.map φ)

omit [LinearOrder ι] [Fintype ι] in
/-- The identification `Γ(X, g_* N) = Γ(X', N)` leaves sections unchanged. -/
lemma sectionsPushforwardIso_hom_app_apply (N : X'.Modules) (x : Γ(N, ⊤)) :
    sectionsFunctorEquiv f' N ((sectionsPushforwardIso f f' g h).hom.app N x) = x := by
  show N.res le_top x = x
  exact res_self x

omit [LinearOrder ι] [Fintype ι] in
/-- Pullback of sections as a map of the Čech systems of modules. -/
def cechModulePullbackSystem :
    cechModuleSystem f U M ⟶
      cechModuleSystem f' (preimageCover g U) ((pullback g).obj M) ⋙
        ModuleCat.restrictScalars φ.hom :=
  Functor.whiskerRight (cechPullbackSystem g M U) (sectionsFunctor f) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (sectionsPushforwardIso f f' g h).hom ≫
    (Functor.associator _ _ _).inv

omit [LinearOrder ι] [Fintype ι] in
/-- Pullback on extensions, read on global sections, is pullback of sections. -/
lemma res_extendEquiv_sections_extendPullback {D : X.Opens} {D' : X'.Opens} (hD : D' ≤ g ⁻¹ᵁ D)
    (x : (sectionsFunctor f).obj (extendOpen D M)) :
    ((pullback g).obj M).res (le_inf le_rfl le_top) (extendEquiv D' ((pullback g).obj M) ⊤
        (sectionsFunctorEquiv f' _ ((sectionsPushforwardIso f f' g h).hom.app _
          ((sectionsFunctor f).map (extendPullback g M hD) x)))) =
      pullbackSectionHom g M hD
        (M.res (le_inf le_rfl le_top) (extendEquiv D M ⊤ (sectionsFunctorEquiv f _ x))) := by
  let y : Γ(extendOpen D M, ⊤) := sectionsFunctorEquiv f _ x
  let z : Γ(extendOpen D' ((pullback g).obj M), ⊤) := (extendPullback g M hD).app ⊤ y
  show ((pullback g).obj M).res _ (extendEquiv D' _ ⊤
      (sectionsFunctorEquiv f' _ ((sectionsPushforwardIso f f' g h).hom.app
        (extendOpen D' ((pullback g).obj M)) z))) =
    pullbackSectionHom g M hD (M.res _ (extendEquiv D M ⊤ y))
  rw [sectionsPushforwardIso_hom_app_apply, pullbackSection_res]
  refine (congrArg (((pullback g).obj M).res _)
    (extendEquiv_extendPullback g M hD ⊤ y)).trans ?_
  exact res_pullbackSection M _ _ _

omit [LinearOrder ι] [Fintype ι] in
/-- The component of the map of systems of modules. -/
lemma cechModulePullbackSystem_app (s : Finset ι) :
    (cechModulePullbackSystem g M U f f' h).app s =
      (sectionsFunctor f).map ((cechPullbackSystem g M U).app s) ≫
        (sectionsPushforwardIso f f' g h).hom.app _ :=
  NatTrans.whiskerRight_comp_whiskerLeft_app _ _ s

omit [LinearOrder ι] [Fintype ι] in
/-- The component of the map of systems of modules, on sections. -/
lemma cechModulePullbackSystem_app_apply (s : Finset ι) (x : (cechModuleSystem f U M).obj s) :
    (cechModulePullbackSystem g M U f f' h).app s x =
      (sectionsPushforwardIso f f' g h).hom.app _
        ((sectionsFunctor f).map (extendPullback g M (inf_preimageCover g U s).le) x) := by
  rw [cechModulePullbackSystem_app]
  rfl

omit [LinearOrder ι] [Fintype ι] in
/-- The map of systems of modules is pullback of sections. -/
lemma cechTermEquiv_pullback (s : Finset ι) (x : (cechModuleSystem f U M).obj s) :
    cechTermEquiv f' (preimageCover g U) ((pullback g).obj M) s
        ((cechModulePullbackSystem g M U f f' h).app s x) =
      pullbackSectionHom g M (inf_preimageCover g U s).le (cechTermEquiv f U M s x) := by
  rw [cechModulePullbackSystem_app_apply]
  exact res_extendEquiv_sections_extendPullback g M f f' h (inf_preimageCover g U s).le x

/-- The map of complexes of modules induced by pullback of sections. -/
def cechModulePullback :
    FinsetComplex.complex (cechModuleSystem f U M) ⟶
      ((ModuleCat.restrictScalars φ.hom).mapHomologicalComplex _).obj
        (FinsetComplex.complex (cechModuleSystem f' (preimageCover g U) ((pullback g).obj M))) :=
  FinsetComplex.map (cechModulePullbackSystem g M U f f' h) ≫
    (FinsetComplex.mapIso (cechModuleSystem f' (preimageCover g U) ((pullback g).obj M))
      (ModuleCat.restrictScalars φ.hom)).inv

lemma cechModulePullback_f_proj (n : ℕ) (s : Finset ι) :
    (cechModulePullback g M U f f' h).f n ≫ (ModuleCat.restrictScalars φ.hom).map
        (FinsetComplex.proj
          (cechModuleSystem f' (preimageCover g U) ((pullback g).obj M)) n s) =
      FinsetComplex.proj (cechModuleSystem f U M) n s ≫
        (cechModulePullbackSystem g M U f f' h).app s := by
  rw [← FinsetComplex.mapIso_hom_f_proj, ← Category.assoc, cechModulePullback,
    ← HomologicalComplex.comp_f, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    FinsetComplex.map_f, FinsetComplex.mapObj_proj]

/-- The map of complexes of modules is the image of the map of complexes of sheaves under global
sections. -/
lemma map_cechPullback_sections :
    ((sectionsFunctor f).mapHomologicalComplex _).map (cechPullback g M U) ≫
        (NatTrans.mapHomologicalComplex (sectionsPushforwardIso f f' g h).hom _).app _ ≫
          ((ModuleCat.restrictScalars φ.hom).mapHomologicalComplex _).map
            (FinsetComplex.mapIso (cechSystem (preimageCover g U) ((pullback g).obj M))
              (sectionsFunctor f')).hom =
      (FinsetComplex.mapIso (cechSystem U M) (sectionsFunctor f)).hom ≫
        cechModulePullback g M U f f' h := by
  let U' := preimageCover g U
  let M' := (pullback g).obj M
  let R := ModuleCat.restrictScalars.{u} φ.hom
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  let e := PreservesProduct.iso R
    fun s : FinsetComplex.Simplex ι n ↦ (cechModuleSystem f' U' M').obj s.1
  refine (cancel_mono e.hom).1 (Pi.hom_ext _ _ fun s ↦ ?_)
  have hπ : e.hom ≫ Pi.π _ s =
      R.map (FinsetComplex.proj (cechModuleSystem f' U' M') n s.1) := by
    rw [FinsetComplex.proj, dif_pos s.2]
    exact piComparison_comp_π _ _ _
  simp only [HomologicalComplex.comp_f, Category.assoc, hπ,
    Functor.mapHomologicalComplex_map_f, NatTrans.mapHomologicalComplex_app_f]
  rw [cechModulePullback_f_proj, ← R.map_comp, FinsetComplex.mapIso_hom_f_proj,
    ← Category.assoc ((FinsetComplex.mapIso _ _).hom.f n), FinsetComplex.mapIso_hom_f_proj]
  have hnat := (sectionsPushforwardIso f f' g h).hom.naturality
    (FinsetComplex.proj (cechSystem U' M') n s.1)
  refine (congrArg ((sectionsFunctor f).map ((cechPullback g M U).f n) ≫ ·) hnat.symm).trans ?_
  rw [← Category.assoc, Functor.comp_map, ← (sectionsFunctor f).map_comp, cechPullback_f_proj,
    (sectionsFunctor f).map_comp, Category.assoc, cechModulePullbackSystem_app]

end Sections

end AlgebraicGeometry.Scheme.Modules
