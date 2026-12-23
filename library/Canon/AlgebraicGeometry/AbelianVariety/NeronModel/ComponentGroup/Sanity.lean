import Canon.AlgebraicGeometry.AbelianVariety.NeronModel.ComponentGroup
import Mathlib.CategoryTheory.Sites.Abelian

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite

namespace AlgebraicGeometry.GroupScheme

section General

variable {S : Scheme.{u}} (𝒜 : Over S) [GrpObj 𝒜] [IsCommMonObj 𝒜]

omit [IsCommMonObj 𝒜] in
/-- The identity section lies in `𝒜°`: `e(s) ∈ 𝒜°_s` for every `s ∈ S`. -/
theorem identity_mem_neutralComponent (s : S) : η[𝒜].left s ∈ neutralComponent 𝒜 := by
  have sec : 𝒜.hom (η[𝒜].left s) = s := by
    rw [← Scheme.Hom.comp_apply, Over.w η[𝒜]]; rfl
  show η[𝒜].left s ∈ connectedComponentIn (𝒜.hom ⁻¹' {𝒜.hom (η[𝒜].left s)})
    (η[𝒜].left (𝒜.hom (η[𝒜].left s)))
  rw [sec]
  exact mem_connectedComponentIn sec

omit [IsCommMonObj 𝒜] in
/-- `𝒜°` is the library's fibrewise identity component `Scheme.fiberwiseIdentityComponent`. -/
theorem neutralComponent_eq_fiberwiseIdentityComponent :
    neutralComponent 𝒜 = Scheme.fiberwiseIdentityComponent 𝒜 :=
  rfl

omit [IsCommMonObj 𝒜] in
/-- `𝒜°` lies in every open and closed subset of `𝒜` containing the identity section (it is not
all of `𝒜` when the identity section has a proper clopen neighbourhood). -/
theorem neutralComponent_subset_of_isClopen {U : Set 𝒜.left} (hU : IsClopen U)
    (hη : ∀ s : S, η[𝒜].left s ∈ U) : neutralComponent 𝒜 ⊆ U := fun x hx =>
  hU.connectedComponent_subset (hη _) (connectedComponentIn_univ (η[𝒜].left (𝒜.hom x)) ▸
    connectedComponentIn_mono _ (Set.subset_univ _) hx)

omit [IsCommMonObj 𝒜] in
theorem mem_neutralPoints_of_range_subset {T : Over S} (σ : T ⟶ 𝒜)
    (hσ : Set.range σ.left ⊆ neutralComponent 𝒜) : Additive.ofMul σ ∈ neutralPoints 𝒜 T :=
  AddSubgroup.subset_closure hσ

omit [IsCommMonObj 𝒜] in
/-- `𝒜°(T)` lies in every subgroup of `𝒜(T)` of the form `{σ | range σ ⊆ U}`, `U` clopen and
containing the identity section. -/
theorem neutralPoints_le_of_isClopen {T : Over S} {U : Set 𝒜.left} (hU : IsClopen U)
    (hη : ∀ s : S, η[𝒜].left s ∈ U) (G : AddSubgroup (Additive (T ⟶ 𝒜)))
    (hG : (G : Set (Additive (T ⟶ 𝒜))) = {σ | Set.range (Additive.toMul σ).left ⊆ U}) :
    neutralPoints 𝒜 T ≤ G :=
  (AddSubgroup.closure_le G).mpr fun σ hσ => by
    rw [hG]
    exact Set.Subset.trans hσ (neutralComponent_subset_of_isClopen 𝒜 hU hη)

/-- Non-vanishing: a `T`-point leaving a clopen `U ∋ e` whose `T`-points form a subgroup has
non-zero class in `𝒜(T)/𝒜°(T)`. -/
theorem mk_ne_zero_of_not_range_subset {T : Over S} {U : Set 𝒜.left} (hU : IsClopen U)
    (hη : ∀ s : S, η[𝒜].left s ∈ U) (G : AddSubgroup (Additive (T ⟶ 𝒜)))
    (hG : (G : Set (Additive (T ⟶ 𝒜))) = {σ | Set.range (Additive.toMul σ).left ⊆ U})
    (σ : T ⟶ 𝒜) (hσ : ¬ Set.range σ.left ⊆ U) :
    (QuotientAddGroup.mk (Additive.ofMul σ) : Additive (T ⟶ 𝒜) ⧸ neutralPoints 𝒜 T) ≠ 0 :=
  fun h => hσ <| by
    have hG' := neutralPoints_le_of_isClopen 𝒜 hU hη G hG ((QuotientAddGroup.eq_zero_iff _).mp h)
    rw [← SetLike.mem_coe, hG] at hG'
    exact hG'

/-- Non-vanishing of `𝒜(T)/𝒜°(T)`: it is non-trivial as soon as a `T`-point leaves a clopen
`U ∋ e` whose `T`-points form a subgroup (e.g. `μ₂` over `ℚ`, `U` the identity point). -/
theorem nontrivial_componentPresheaf_obj {T : Over S} {U : Set 𝒜.left} (hU : IsClopen U)
    (hη : ∀ s : S, η[𝒜].left s ∈ U) (G : AddSubgroup (Additive (T ⟶ 𝒜)))
    (hG : (G : Set (Additive (T ⟶ 𝒜))) = {σ | Set.range (Additive.toMul σ).left ⊆ U})
    (σ : T ⟶ 𝒜) (hσ : ¬ Set.range σ.left ⊆ U) :
    Nontrivial ((componentPresheaf 𝒜).obj (op T)) :=
  ⟨⟨(QuotientAddGroup.mk (Additive.ofMul σ) : Additive (T ⟶ 𝒜) ⧸ neutralPoints 𝒜 T), 0,
    mk_ne_zero_of_not_range_subset 𝒜 hU hη G hG σ hσ⟩⟩

theorem ComponentSubscheme.exists_lift_of_range_subset
    [HasSheafify (Scheme.etaleTopology.over S) AddCommGrpCat.{u}]
    {Γ : ∀ T : Over S, AddSubgroup ((componentGroup 𝒜).obj.obj (op T))}
    (H : ComponentSubscheme 𝒜 Γ) {T : Over S} (σ : T ⟶ 𝒜)
    (hσ : Set.range σ.left ⊆ neutralComponent 𝒜) : ∃ τ : T ⟶ H.obj, τ ≫ H.incl = σ := by
  refine (H.exists_lift_iff T σ).mpr ?_
  have h0 : (QuotientAddGroup.mk (Additive.ofMul σ) : Additive (T ⟶ 𝒜) ⧸ neutralPoints 𝒜 T) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure hσ)
  refine (congrArg (· ∈ Γ T) ((congrArg
    (((toSheafify (Scheme.etaleTopology.over S) (componentPresheaf 𝒜)).app (op T)).hom) h0).trans
      (map_zero _))).mpr (Γ T).zero_mem

/-- The inclusion `𝒜_Γ ⟶ 𝒜` is a monomorphism (an open immersion). -/
theorem ComponentSubscheme.mono_incl [HasSheafify (Scheme.etaleTopology.over S) AddCommGrpCat.{u}]
    {Γ : ∀ T : Over S, AddSubgroup ((componentGroup 𝒜).obj.obj (op T))}
    (H : ComponentSubscheme 𝒜 Γ) : Mono H.incl :=
  have := H.isOpenImmersion
  Over.mono_of_mono_left _

/-- `𝒜_Γ` is unique up to isomorphism over `𝒜`. -/
theorem ComponentSubscheme.exists_iso [HasSheafify (Scheme.etaleTopology.over S) AddCommGrpCat.{u}]
    {Γ : ∀ T : Over S, AddSubgroup ((componentGroup 𝒜).obj.obj (op T))}
    (H H' : ComponentSubscheme 𝒜 Γ) : ∃ e : H.obj ≅ H'.obj, e.hom ≫ H'.incl = H.incl := by
  have := H.mono_incl
  have := H'.mono_incl
  obtain ⟨f, hf⟩ := (H'.exists_lift_iff _ H.incl).mpr
    ((H.exists_lift_iff _ H.incl).mp ⟨𝟙 _, Category.id_comp _⟩)
  obtain ⟨g, hg⟩ := (H.exists_lift_iff _ H'.incl).mpr
    ((H'.exists_lift_iff _ H'.incl).mp ⟨𝟙 _, Category.id_comp _⟩)
  refine ⟨⟨f, g, (cancel_mono H.incl).mp ?_, (cancel_mono H'.incl).mp ?_⟩, hf⟩
  · rw [Category.assoc, hg, hf, Category.id_comp]
  · rw [Category.assoc, hf, hg, Category.id_comp]

/-- `𝒜_Φ = 𝒜`: for `Γ = Φ` the inclusion `𝒜_Γ ⟶ 𝒜` is an isomorphism. -/
theorem ComponentSubscheme.isIso_incl_of_top
    [HasSheafify (Scheme.etaleTopology.over S) AddCommGrpCat.{u}]
    (H : ComponentSubscheme 𝒜 fun _ => ⊤) : IsIso H.incl := by
  have := H.mono_incl
  obtain ⟨τ, hτ⟩ := (H.exists_lift_iff 𝒜 (𝟙 𝒜)).mpr (AddSubgroup.mem_top _)
  exact ⟨τ, (cancel_mono H.incl).mp (by rw [Category.assoc, hτ, Category.comp_id,
    Category.id_comp]), hτ⟩

omit [IsCommMonObj 𝒜] in
/-- `Ker(φ°) ⊆ 𝒜°`: the kernel of `φ°` consists of points of the identity component. -/
theorem neutralKernelPoints_le {ℬ : Over S} [GrpObj ℬ] [IsCommMonObj ℬ] (φ : 𝒜 ⟶ ℬ) [IsMonHom φ]
    (T : Over S) : neutralKernelPoints φ T ≤ neutralPoints 𝒜 T :=
  inf_le_left

/-- `Ker((𝟙 𝒜)°) = 0` on points. -/
theorem neutralKernelPoints_id (T : Over S) : neutralKernelPoints (𝟙 𝒜) T = ⊥ := by
  refine eq_bot_iff.mpr fun σ hσ => ?_
  have h : Additive.toMul σ ≫ 𝟙 𝒜 = 1 := AddMonoidHom.mem_ker.mp (AddSubgroup.mem_inf.mp hσ).2
  rw [Category.comp_id] at h
  exact AddSubgroup.mem_bot.mpr (congrArg Additive.ofMul h)

/-- `Ker((𝟙 𝒜)°) = 0` as a sheaf. -/
theorem neutralKernel_id_isZero [HasSheafify (Scheme.etaleTopology.over S) AddCommGrpCat.{u}] :
    IsZero (neutralKernel (𝟙 𝒜)) := by
  refine (presheafToSheaf _ _).map_isZero (Functor.isZero _ fun T => ?_)
  have : Subsingleton (neutralKernelPoints (𝟙 𝒜) T.unop) := by
    rw [neutralKernelPoints_id]
    exact ⟨fun a b => Subtype.ext
      ((AddSubgroup.mem_bot.mp a.2).trans (AddSubgroup.mem_bot.mp b.2).symm)⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

omit [IsCommMonObj 𝒜] in
/-- Non-vanishing: the kernel of the trivial map `𝒜 ⟶ 𝟙_` restricted to `𝒜°` is all of `𝒜°(T)`. -/
theorem neutralKernelPoints_toUnit (T : Over S) :
    neutralKernelPoints (toUnit 𝒜) T = neutralPoints 𝒜 T :=
  inf_eq_left.mpr fun _ _ => AddMonoidHom.mem_ker.mpr
    (Additive.toMul.injective (toUnit_unique _ _))

/-- The presheaf `T ↦ 𝒜°(T)` on `S`-schemes, restriction being precomposition. -/
noncomputable def neutralPointsPresheaf : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of (neutralPoints 𝒜 T.unop)
  map {T T'} f :=
    let ψ : Additive (T.unop ⟶ 𝒜) →+ Additive (T'.unop ⟶ 𝒜) :=
      { toFun := fun σ => Additive.ofMul (f.unop ≫ Additive.toMul σ)
        map_zero' := congrArg Additive.ofMul (MonObj.comp_one f.unop)
        map_add' := fun σ τ => congrArg Additive.ofMul (MonObj.comp_mul f.unop _ _) }
    AddCommGrpCat.ofHom <| ((ψ.comp (neutralPoints 𝒜 T.unop).subtype).codRestrict
      (neutralPoints 𝒜 T'.unop)) fun σ => AddSubgroup.mem_comap.mp ((AddSubgroup.closure_le
        ((neutralPoints 𝒜 T'.unop).comap ψ)).mpr (fun τ hτ => AddSubgroup.subset_closure (by
          rintro _ ⟨t, rfl⟩
          exact hτ ⟨f.unop.left t,
            (Scheme.Hom.comp_apply f.unop.left (Additive.toMul τ).left t).symm⟩)) σ.2)
  map_id T := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    Subtype.ext (congrArg Additive.ofMul (Category.id_comp (Additive.toMul x.1)))
  map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    Subtype.ext (congrArg Additive.ofMul (Category.assoc _ _ (Additive.toMul x.1)))

/-- Non-vanishing, sheaf level: the kernel sheaf `N` of the trivial map `𝒜 ⟶ 𝟙_` is the
sheafification of `T ↦ 𝒜°(T)`. -/
theorem nonempty_neutralKernel_toUnit_iso
    [HasSheafify (Scheme.etaleTopology.over S) AddCommGrpCat.{u}] :
    Nonempty (neutralKernel (toUnit 𝒜) ≅ (presheafToSheaf _ _).obj (neutralPointsPresheaf 𝒜)) :=
  ⟨(presheafToSheaf _ _).mapIso (NatIso.ofComponents
    (fun T => (AddEquiv.addSubgroupCongr (neutralKernelPoints_toUnit 𝒜 T.unop)).toAddCommGrpIso)
    fun _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => Subtype.ext rfl))⟩

/-- The presheaf of points `T ↦ 𝒜(T)` on `S`-schemes, restriction being precomposition. -/
noncomputable def overPointsPresheaf : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of (Additive (T.unop ⟶ 𝒜))
  map f := AddCommGrpCat.ofHom
    { toFun := fun σ => Additive.ofMul (f.unop ≫ Additive.toMul σ)
      map_zero' := congrArg Additive.ofMul (MonObj.comp_one f.unop)
      map_add' := fun _ _ => congrArg Additive.ofMul (MonObj.comp_mul f.unop _ _) }
  map_id _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    congrArg Additive.ofMul (Category.id_comp (Additive.toMul x))
  map_comp _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    congrArg Additive.ofMul (Category.assoc _ _ (Additive.toMul x))

/-- The inclusion `𝒜° ⟶ 𝒜` of presheaves of points. -/
noncomputable def neutralPointsι : neutralPointsPresheaf 𝒜 ⟶ overPointsPresheaf 𝒜 where
  app T := AddCommGrpCat.ofHom (neutralPoints 𝒜 T.unop).subtype
  naturality _ _ _ := rfl

/-- The class map `𝒜 ⟶ 𝒜/𝒜°` of presheaves, `σ ↦ [σ]`. -/
noncomputable def componentπ : overPointsPresheaf 𝒜 ⟶ componentPresheaf 𝒜 where
  app T := AddCommGrpCat.ofHom
    { toFun := QuotientAddGroup.mk (s := neutralPoints 𝒜 T.unop)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  naturality _ _ _ := rfl

/-- `𝒜° ⟶ 𝒜 ⟶ 𝒜/𝒜°` is zero. -/
theorem neutralPointsι_comp_componentπ : neutralPointsι 𝒜 ≫ componentπ 𝒜 = 0 := by
  ext T σ
  exact (QuotientAddGroup.eq_zero_iff _).mpr σ.2

/-- The class map `𝒜 ⟶ 𝒜/𝒜°` is an epimorphism of presheaves. -/
instance epi_componentπ : Epi (componentπ 𝒜) :=
  @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ fun _ =>
    (AddCommGrpCat.epi_iff_surjective _).mpr (QuotientAddGroup.mk_surjective (s := _))

/-- `𝒜 ⟶ 𝒜/𝒜°` is a cokernel of `𝒜° ⟶ 𝒜` in presheaves. -/
noncomputable def isColimitComponentπ :
    IsColimit (CokernelCofork.ofπ _ (neutralPointsι_comp_componentπ 𝒜)) :=
  CokernelCofork.IsColimit.ofπ' _ _ fun {_} k hk =>
    ⟨{ app T := AddCommGrpCat.ofHom <| QuotientAddGroup.lift _ (k.app T).hom fun σ hσ => by
         exact congrArg (fun g => (g.app T).hom ⟨σ, hσ⟩) hk
       naturality _ _ f := by
         ext x
         refine QuotientAddGroup.induction_on x fun σ => ?_
         exact congrArg (fun g => g.hom σ) (k.naturality f) },
      by ext; rfl⟩

/-- The exact sequence `𝒜° → 𝒜 → Φ → 0`: `Φ` is the cokernel in étale sheaves of the sheafified
inclusion `𝒜° ⟶ 𝒜`. -/
theorem nonempty_componentGroup_iso_cokernel
    [HasSheafify (Scheme.etaleTopology.over S) AddCommGrpCat.{u}] :
    Nonempty (componentGroup 𝒜 ≅ cokernel ((presheafToSheaf _ _).map (neutralPointsι 𝒜))) :=
  ⟨(presheafToSheaf _ _).mapIso ((isColimitComponentπ 𝒜).coconePointUniqueUpToIso
      (cokernelIsCokernel _)) ≪≫ PreservesCokernel.iso _ _⟩

end General

section Field

variable {K : Type u} [Field K] (𝒜 : Over (Spec (.of K))) [GrpObj 𝒜] [IsCommMonObj 𝒜]
  [ConnectedSpace 𝒜.left]

omit [IsCommMonObj 𝒜] in
/-- For a group scheme over a field with connected underlying space, `𝒜° = 𝒜`. -/
theorem neutralComponent_eq_univ_of_connectedSpace : neutralComponent 𝒜 = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  have hF : 𝒜.hom ⁻¹' {𝒜.hom x} = Set.univ :=
    Set.eq_univ_of_forall fun y => Subsingleton.elim (𝒜.hom y) (𝒜.hom x)
  show x ∈ connectedComponentIn (𝒜.hom ⁻¹' {𝒜.hom x}) (η[𝒜].left (𝒜.hom x))
  rw [hF, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  trivial

omit [IsCommMonObj 𝒜] in
/-- For `𝒜` connected over a field, `𝒜°(T)` is `AddSubgroup.closure` of all of `𝒜(T)`. -/
theorem neutralPoints_eq_closure_univ (T : Over (Spec (.of K))) :
    neutralPoints 𝒜 T = AddSubgroup.closure Set.univ := by
  rw [neutralPoints, neutralComponent_eq_univ_of_connectedSpace]
  simp only [Set.subset_univ, Set.ofPred_true]

/-- For `𝒜` connected over a field, `𝒜(T)/𝒜°(T) = 0` for every `T`. -/
theorem componentPresheaf_obj_subsingleton (T : Over (Spec (.of K))) :
    Subsingleton ((componentPresheaf 𝒜).obj (op T)) := by
  show Subsingleton (Additive (T ⟶ 𝒜) ⧸ neutralPoints 𝒜 T)
  rw [neutralPoints_eq_closure_univ, AddSubgroup.closure_univ]
  exact QuotientAddGroup.subsingleton_quotient_top

/-- For `𝒜` connected over a field, the component group `Φ` is zero. -/
theorem componentGroup_isZero_of_connectedSpace
    [HasSheafify (Scheme.etaleTopology.over (Spec (.of K))) AddCommGrpCat.{u}] :
    IsZero (componentGroup 𝒜) := by
  refine (presheafToSheaf _ _).map_isZero (Functor.isZero _ fun T => ?_)
  have := componentPresheaf_obj_subsingleton 𝒜 T.unop
  exact AddCommGrpCat.isZero_of_subsingleton _

omit [IsCommMonObj 𝒜] in
/-- For `𝒜` connected over a field, the kernel of `𝒜 ⟶ 𝟙_` on `𝒜°(T)` is all of `𝒜(T)`. -/
theorem neutralKernelPoints_toUnit_eq_top (T : Over (Spec (.of K))) :
    neutralKernelPoints (toUnit 𝒜) T = ⊤ := by
  rw [neutralKernelPoints_toUnit, neutralPoints_eq_closure_univ, AddSubgroup.closure_univ]

end Field

section Top

variable {S : Scheme.{u}} (𝒜 : Over S) [GrpObj 𝒜] [IsCommMonObj 𝒜]
  [HasSheafify (Scheme.etaleTopology.over S) AddCommGrpCat.{u}]

/-- `𝒜_Φ = 𝒜`: for `Γ = Φ` the subscheme is `𝒜` itself, included by the identity. -/
def ComponentSubscheme.top : ComponentSubscheme 𝒜 (fun _ => ⊤) where
  obj := 𝒜
  incl := 𝟙 𝒜
  isOpenImmersion := by rw [Over.id_left]; infer_instance
  exists_lift_iff T σ := iff_of_true ⟨σ, Category.comp_id σ⟩ (AddSubgroup.mem_top _)

end Top

section Empty

/-- A scheme over `∅` is empty. -/
instance isEmpty_left_of_over_empty (X : Over (∅ : Scheme.{u})) : IsEmpty X.left :=
  ⟨fun x => isEmptyElim (X.hom x)⟩

/-- Any two schemes over `∅` are isomorphic over `∅` (both are empty). -/
noncomputable def overEmptyIso (X Y : Over (∅ : Scheme.{u})) : X ≅ Y :=
  Over.isoMk ((isInitialOfIsEmpty (X := X.left)).uniqueUpToIso isInitialOfIsEmpty)
    ((isInitialOfIsEmpty (X := X.left)).hom_ext _ _)

/-- `Over ∅` is essentially small (it has one isomorphism class). -/
theorem overEmpty_essentiallySmall : EssentiallySmall.{u} (Over (∅ : Scheme.{u})) :=
  (essentiallySmall_iff _).2 ⟨small_of_surjective
    (f := fun _ : PUnit.{u + 1} => toSkeleton (Over.mk (𝟙 (∅ : Scheme.{u}))))
    fun x => ⟨PUnit.unit, Quotient.inductionOn x fun _ => Quotient.sound ⟨overEmptyIso _ _⟩⟩,
    inferInstance⟩

attribute [local instance] overEmpty_essentiallySmall in
/-- The big étale site of `∅` (essentially small) has sheafification in the same
universe; over a non-empty base Mathlib supplies no such instance. -/
theorem hasSheafify_etale_overEmpty :
    HasSheafify (Scheme.etaleTopology.over (∅ : Scheme.{u})) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite _ _

attribute [local instance] hasSheafify_etale_overEmpty

/-- Degenerate `ComponentSubscheme`: `𝒜_Φ = 𝒜` for the trivial group scheme over `S = ∅`. -/
noncomputable def componentSubschemeEmpty :
    ComponentSubscheme (CommGrp.trivial (Over (∅ : Scheme.{0}))).X (fun _ => ⊤) :=
  ComponentSubscheme.top _

end Empty

end AlgebraicGeometry.GroupScheme

namespace AlgebraicGeometry

section Extension

variable {K : Type u} [Field K] {S : Scheme.{u}} {j : Spec (.of K) ⟶ S}
  {B A : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B] [IsAbelianVariety B] [GrpObj A]
  [IsCommMonObj A] [IsAbelianVariety A]
  [EnoughInjectives (SheafOfModules.{u} (B ⊗ A).left.ringCatSheaf)]
  {L : (B ⊗ A).left.Modules} {ℬ 𝒜 : Over S} [GrpObj ℬ] [IsCommMonObj ℬ] [GrpObj 𝒜]
  [IsCommMonObj 𝒜] [HasSheafify (Scheme.etaleTopology.over S) AddCommGrpCat.{u}]
  {P : PoincareBiextension B A L} {eB : (Over.pullback j).obj ℬ ≅ B}
  {eA : (Over.pullback j).obj 𝒜 ≅ A}
  {Γ' : ∀ T : Over S, AddSubgroup ((GroupScheme.componentGroup ℬ).obj.obj (op T))}
  {Γ : ∀ T : Over S, AddSubgroup ((GroupScheme.componentGroup 𝒜).obj.obj (op T))}
  {H' : GroupScheme.ComponentSubscheme ℬ Γ'} {H : GroupScheme.ComponentSubscheme 𝒜 Γ}

omit [IsAbelianVariety B] [IsAbelianVariety A] in
/-- The generic fibre of an extension lies over `B × A` through `P`: `π_W = E_K ≅ W ⟶ B × A`. -/
theorem PoincareBiextension.ComponentExtension.pi_eq
    (E : PoincareBiextension.ComponentExtension j P eB eA H' H) :
    P.biext.π = E.genericIso.inv ≫ (Over.pullback j).map (E.biext.π ≫ (H'.incl ⊗ₘ H.incl)) ≫
      (Functor.Monoidal.μIso (Over.pullback j) ℬ 𝒜).inv ≫ (eB.hom ⊗ₘ eA.hom) := by
  rw [← E.genericIso_π, Iso.inv_hom_id_assoc]

omit [IsAbelianVariety B] [IsAbelianVariety A] in
/-- Two extensions `E₁`, `E₂` of `W` to `(ℬ_Γ', 𝒜_Γ)`: the comparison `E₁,K ≅ W ≅ E₂,K` of their
generic total spaces lies over `ℬ_K × 𝒜_K`. -/
theorem PoincareBiextension.ComponentExtension.genericIso_trans_symm_comp
    (E₁ E₂ : PoincareBiextension.ComponentExtension j P eB eA H' H) :
    (E₁.genericIso ≪≫ E₂.genericIso.symm).hom ≫
        (Over.pullback j).map (E₂.biext.π ≫ (H'.incl ⊗ₘ H.incl)) =
      (Over.pullback j).map (E₁.biext.π ≫ (H'.incl ⊗ₘ H.incl)) := by
  rw [← cancel_mono ((Functor.Monoidal.μIso (Over.pullback j) ℬ 𝒜).inv ≫ (eB.hom ⊗ₘ eA.hom))]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← E₂.genericIso_π, Iso.inv_hom_id_assoc, E₁.genericIso_π]

omit [IsAbelianVariety B] [IsAbelianVariety A] in
/-- The inverse `W ≅ E_K` is also `𝔾_m`-equivariant on `T`-points, `T` over `K`. -/
theorem PoincareBiextension.ComponentExtension.genericIso_inv_act
    (E : PoincareBiextension.ComponentExtension j P eB eA H' H) (T : Over (Spec (.of K)))
    (v : T ⟶ P.biext.W) (g : (Over.map j).obj T ⟶ (GroupScheme.mu S 0).X) :
    lift v ((GroupScheme.muZeroEquiv T).symm (GroupScheme.muZeroEquiv ((Over.map j).obj T) g)) ≫
        RightActObj.act ≫ E.genericIso.inv =
      (Over.mapPullbackAdj j).homEquiv _ _
        (lift (((Over.mapPullbackAdj j).homEquiv _ _).symm (v ≫ E.genericIso.inv)) g ≫
          RightActObj.act) := by
  have h :=
    E.genericIso_act T (((Over.mapPullbackAdj j).homEquiv _ _).symm (v ≫ E.genericIso.inv)) g
  simp only [Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Extension

end AlgebraicGeometry

