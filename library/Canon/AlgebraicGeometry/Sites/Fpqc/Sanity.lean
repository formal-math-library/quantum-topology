import Canon.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

/-- The empty family is a `P`-cover of the empty scheme, for every class `P`. -/
theorem bot_mem_finiteAffinePrecoverage_of_isEmpty (P : MorphismProperty Scheme.{u})
    (X : Scheme.{u}) [IsEmpty X] : ⊥ ∈ finiteAffinePrecoverage P X := by
  refine ⟨0, Fin.elim0, fun i => i.elim0, le_antisymm bot_le ?_, fun x => isEmptyElim x,
    fun i => i.elim0⟩
  rintro _ _ ⟨i⟩
  exact i.elim0

/-- The empty family is not a `P`-cover of a nonempty scheme: covers are jointly surjective. -/
theorem bot_not_mem_finiteAffinePrecoverage (P : MorphismProperty Scheme.{u})
    (X : Scheme.{u}) [Nonempty X] : ⊥ ∉ finiteAffinePrecoverage P X := by
  rintro ⟨n, V, f, hR, hsurj, -⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i, -⟩ := hsurj x
  have h : Presieve.ofArrows V f (f i) := Presieve.ofArrows.mk i
  rw [← hR] at h
  exact h

/-- For the empty class `P = ⊥`, no presieve is a `P`-cover of a nonempty scheme: the members
of a cover must have property `P` over every affine open. -/
theorem not_mem_finiteAffinePrecoverage_bot (X : Scheme.{u}) [Nonempty X] (R : Presieve X) :
    R ∉ finiteAffinePrecoverage ⊥ X := by
  rintro ⟨n, V, f, -, hsurj, hP⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i, -⟩ := hsurj x
  exact (hP i ⊥ (isAffineOpen_bot X)).2

/-- The identity of an affine scheme is a Zariski `P`-cover (`P` = open immersions). -/
theorem singleton_id_mem_finiteAffinePrecoverage (R : CommRingCat.{u}) :
    Presieve.singleton (𝟙 (Spec R)) ∈ finiteAffinePrecoverage @IsOpenImmersion (Spec R) := by
  refine ⟨1, fun _ => Spec R, fun _ => 𝟙 _, le_antisymm ?_ ?_, fun x => ⟨0, x, rfl⟩,
    fun _ U hU => ⟨hU, IsZariskiLocalAtTarget.restrict (P := @IsOpenImmersion) inferInstance U⟩⟩
  · rintro _ _ ⟨⟩
    exact Presieve.ofArrows.mk 0
  · rintro _ _ ⟨i⟩
    exact Presieve.singleton.mk

set_option backward.isDefEq.respectTransparency.types false in
/-- Goerss's fppf topology is coarser than the standard fppf topology: its covers are flat and
locally of finite presentation. -/
theorem quasiFiniteFppfTopology_le_fppfTopology :
    quasiFiniteFppfTopology.{u} ≤ fppfTopology.{u} := by
  refine Precoverage.toGrothendieck_mono ?_
  rintro X _ ⟨n, V, f, rfl, hsurj, hP⟩
  change Presieve.ofArrows V f ∈ precoverage _ X
  rw [ofArrows_mem_precoverage_iff]
  refine ⟨hsurj, fun i => ⟨?_, ?_⟩⟩
  · exact IsZariskiLocalAtTarget.of_iSup_eq_top (fun U : X.affineOpens => (U : X.Opens))
      (iSup_affineOpens_eq_top X) fun U => (hP i U U.2).2.1.1
  · exact IsZariskiLocalAtTarget.of_iSup_eq_top (fun U : X.affineOpens => (U : X.Opens))
      (iSup_affineOpens_eq_top X) fun U => (hP i U U.2).2.1.2

set_option backward.isDefEq.respectTransparency.types false in
/-- A surjective, flat, finitely presented, quasi-finite map of affine schemes generates a
covering sieve of Goerss's fppf topology. -/
theorem generate_singleton_mem_quasiFiniteFppfTopology {A B : CommRingCat.{u}}
    (f : Spec B ⟶ Spec A) [Flat f] [Surjective f] [LocallyOfFinitePresentation f]
    [LocallyQuasiFinite f] :
    Sieve.generate (Presieve.singleton f) ∈ quasiFiniteFppfTopology (Spec A) := by
  refine Precoverage.generate_mem_toGrothendieck
    ⟨1, fun _ => Spec B, fun _ => f, le_antisymm ?_ ?_, fun x => ⟨0, Surjective.surj x⟩,
      fun _ U hU => ⟨hU.preimage f, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
  · rintro _ _ ⟨⟩
    exact Presieve.ofArrows.mk 0
  · rintro _ _ ⟨i⟩
    exact Presieve.singleton.mk
  · exact IsZariskiLocalAtTarget.restrict (P := @Flat) inferInstance U
  · exact IsZariskiLocalAtTarget.restrict (P := @LocallyOfFinitePresentation) inferInstance U
  · exact IsZariskiLocalAtTarget.restrict (P := @LocallyQuasiFinite) inferInstance U

/-- Goerss's defining formula: `O_X^P(Spec B ⟶ X) ≅ B`. -/
theorem nonempty_bigStructurePresheaf_obj_Spec (X : Scheme.{u}) {B : CommRingCat.{u}}
    (f : Spec B ⟶ X) : Nonempty (X.bigStructurePresheaf.obj (op (Over.mk f)) ≅ B) :=
  ⟨Scheme.ΓSpecIso B⟩

/-- On an open `U ⊆ X`, viewed as the object `U ⟶ X` of the big site, `O_X^P` agrees with the
Zariski structure sheaf: `O_X^P(U ⟶ X) ≅ O_X(U)`. -/
theorem nonempty_bigStructurePresheaf_obj_opens (X : Scheme.{u}) (U : X.Opens) :
    Nonempty (X.bigStructurePresheaf.obj (op (Over.mk U.ι)) ≅ X.presheaf.obj (op U)) :=
  ⟨U.topIso⟩

/-- `ε_*` restricts to the open immersions: the sections of `ε_* M` over an open `U ⊆ X` are
the sections of `M` over `U ⟶ X`. -/
theorem bigModulesRestrict_obj_val_obj (X : Scheme.{u}) (J : GrothendieckTopology (Over X))
    (h : Presheaf.IsSheaf J (X.bigStructurePresheaf ⋙ forget₂ CommRingCat RingCat))
    [X.restrictFunctor.IsContinuous (Opens.grothendieckTopology X) J]
    (M : SheafOfModules.{u} (⟨_, h⟩ : Sheaf J RingCat.{u})) (U : X.Opens) :
    (((X.bigModulesRestrict J h).obj M).val.obj (op U) : Type u) =
      M.val.obj (op (Over.mk U.ι)) :=
  rfl

/-- `ε_*` sends the unit module `O_X^P` to the unit module `O_X`: the `O_X`-action on
`ε_* O_X^P` is the one transported along `O_X(U) ≅ Γ(U, O_U)`, so the canonical map
`O_X ⟶ ε_* O_X^P` is an isomorphism. -/
theorem nonempty_bigModulesRestrict_obj_unit_iso (X : Scheme.{u})
    (J : GrothendieckTopology (Over X))
    (h : Presheaf.IsSheaf J (X.bigStructurePresheaf ⋙ forget₂ CommRingCat RingCat))
    [X.restrictFunctor.IsContinuous (Opens.grothendieckTopology X) J] :
    Nonempty ((X.bigModulesRestrict J h).obj (SheafOfModules.unit _) ≅
      SheafOfModules.unit X.ringCatSheaf) := by
  let φ : X.ringCatSheaf ⟶ (X.restrictFunctor.sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology X) J).obj ⟨_, h⟩ :=
    ⟨Functor.whiskerRight
      (X.restrictFunctorΓ : X.restrictFunctor.op ⋙ X.bigStructurePresheaf ≅ X.presheaf).inv
      (forget₂ CommRingCat RingCat)⟩
  have : IsIso (SheafOfModules.unitToPushforwardObjUnit φ) := by
    have : IsIso ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map
        (SheafOfModules.unitToPushforwardObjUnit φ)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro U
      exact (forget₂ RingCat AddCommGrpCat).map_isIso
        ((forget₂ CommRingCat RingCat).map (X.restrictFunctorΓ.inv.app U))
    exact isIso_of_reflects_iso _ (SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _)
  exact ⟨(asIso (SheafOfModules.unitToPushforwardObjUnit φ)).symm⟩

/-- On an open `U ⊆ X`, the ring map `O_X ⟶ ε_* O_X^P` is the canonical isomorphism
`O_X(U) ≅ Γ(U, O_U)`, the inverse of `restrictFunctorΓ` at `U`. -/
theorem bigStructureSheafComparison_hom_app (X : Scheme.{u})
    (J : GrothendieckTopology (Over X))
    (h : Presheaf.IsSheaf J (X.bigStructurePresheaf ⋙ forget₂ CommRingCat RingCat))
    [X.restrictFunctor.IsContinuous (Opens.grothendieckTopology X) J] (U : X.Opens) :
    (X.bigStructureSheafComparison J h).hom.app (op U) =
      (forget₂ CommRingCat RingCat).map (X.restrictFunctorΓ.inv.app (op U)) :=
  rfl

/-- `ε^*` is Mathlib's pull-back of sheaves of modules along the ring map
`O_X ⟶ ε_* O_X^P`. -/
theorem bigModulesPullback_eq_pullback (X : Scheme.{u})
    (J : GrothendieckTopology (Over X))
    (h : Presheaf.IsSheaf J (X.bigStructurePresheaf ⋙ forget₂ CommRingCat RingCat))
    [X.restrictFunctor.IsContinuous (Opens.grothendieckTopology X) J]
    [(X.bigModulesRestrict J h).IsRightAdjoint] :
    have : (SheafOfModules.pushforward.{u} (X.bigStructureSheafComparison J h)).IsRightAdjoint :=
      ‹(X.bigModulesRestrict J h).IsRightAdjoint›
    X.bigModulesPullback J h = SheafOfModules.pullback.{u} (X.bigStructureSheafComparison J h) :=
  rfl

/-- Equation 1.2: `ε^*` is left adjoint to `ε_*`. -/
theorem nonempty_bigModulesPullback_adjunction (X : Scheme.{u})
    (J : GrothendieckTopology (Over X))
    (h : Presheaf.IsSheaf J (X.bigStructurePresheaf ⋙ forget₂ CommRingCat RingCat))
    [X.restrictFunctor.IsContinuous (Opens.grothendieckTopology X) J]
    [(X.bigModulesRestrict J h).IsRightAdjoint] :
    Nonempty (X.bigModulesPullback J h ⊣ X.bigModulesRestrict J h) :=
  have : (SheafOfModules.pushforward.{u} (X.bigStructureSheafComparison J h)).IsRightAdjoint :=
    ‹(X.bigModulesRestrict J h).IsRightAdjoint›
  ⟨SheafOfModules.pullbackPushforwardAdjunction _⟩

/-- Over the empty index category there is exactly one cartesian module. -/
theorem nonempty_unique_cartesianModule_empty :
    Nonempty (Unique (CartesianModule (Functor.empty.{0} Scheme.{u}))) := by
  have : Subsingleton (CartesianModule (Functor.empty.{0} Scheme.{u})) := by
    constructor
    rintro ⟨o₁, q₁, i₁, c₁⟩ ⟨o₂, q₂, i₂, c₂⟩
    obtain rfl : o₁ = o₂ := funext fun i => i.as.elim
    obtain rfl : @i₁ = @i₂ := by
      funext i
      exact i.as.elim
    rfl
  exact ⟨uniqueOfSubsingleton
    { obj := fun i => i.as.elim
      isQuasicoherent := fun i => i.as.elim
      iso := fun {i} _ => i.as.elim
      iso_comp := fun {i} _ _ => i.as.elim }⟩

/-- The isomorphisms `θ` along equal arrows differ by the canonical `pullbackCongr`. -/
theorem CartesianModule.iso_hom_congr {I : Type*} [Category* I] {X : I ⥤ Scheme.{u}}
    (M : CartesianModule X) {i j : I} {k k' : i ⟶ j} (hk : k = k') :
    (M.iso k).hom = (Modules.pullbackCongr (congrArg X.map hk)).hom.app (M.obj j) ≫
      (M.iso k').hom := by
  subst hk
  simp only [Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The cocycle condition at `(𝟙, 𝟙)` forces `θ_𝟙` to be the canonical isomorphism, stated with
the two arrows `a = X(𝟙)` and `b = X(𝟙 ≫ 𝟙)` generalised. -/
private theorem iso_hom_eq_pullbackId_of_cocycle {Y : Scheme.{u}} (F : Y.Modules)
    (a b : Y ⟶ Y) (ha : a = 𝟙 Y) (hb : b = a) (hb' : b = a ≫ a)
    (θ : (Modules.pullback a).obj F ≅ F)
    (h : (Modules.pullbackCongr hb).hom.app F ≫ θ.hom =
      (Modules.pullbackCongr hb').hom.app F ≫ (Modules.pullbackComp a a).inv.app F ≫
        (Modules.pullback a).map θ.hom ≫ θ.hom) :
    θ.hom = (Modules.pullbackCongr ha).hom.app F ≫ (Modules.pullbackId Y).hom.app F := by
  subst ha
  subst hb
  have hr := NatTrans.congr_app (Modules.pseudofunctor_right_unitality (𝟙 Y)) F
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    eqToHom_app] at hr
  simp only [Modules.pullbackCongr, eqToIso.hom, eqToHom_refl,
    NatTrans.id_app, Category.id_comp] at h ⊢
  simp only [eqToHom_refl] at hr
  have e1 : (Modules.pullbackComp (𝟙 Y) (𝟙 Y)).inv.app F ≫
      (Modules.pullback (𝟙 Y)).map θ.hom = 𝟙 ((Modules.pullback (𝟙 Y)).obj F) := by
    rw [← cancel_mono θ.hom, Category.assoc, ← h]
    exact (Category.id_comp _).symm
  have e2 := (congrArg ((Modules.pullbackComp (𝟙 Y) (𝟙 Y)).inv.app F ≫ ·)
    (Category.comp_id ((Modules.pullbackId Y).hom.app ((Modules.pullback (𝟙 Y)).obj F))).symm).trans
      hr
  have h1 : (Modules.pullback (𝟙 Y)).map θ.hom =
      (Modules.pullbackId Y).hom.app ((Modules.pullback (𝟙 Y)).obj F) :=
    (cancel_epi ((Modules.pullbackComp (𝟙 Y) (𝟙 Y)).inv.app F)).1 (e1.trans e2.symm)
  have h2 := (Modules.pullbackId Y).hom.naturality θ.hom
  rw [h1, Functor.id_map] at h2
  exact ((cancel_epi _).1 h2).symm

/-- `θ_𝟙` is the canonical isomorphism `X(𝟙)^* Fᵢ ≅ 𝟙^* Fᵢ ≅ Fᵢ`: no unit condition is needed,
because it follows from the cocycle condition and invertibility. -/
theorem CartesianModule.iso_id {I : Type*} [Category* I] {X : I ⥤ Scheme.{u}}
    (M : CartesianModule X) (i : I) :
    (M.iso (𝟙 i)).hom = (Modules.pullbackCongr (X.map_id i)).hom.app (M.obj i) ≫
      (Modules.pullbackId (X.obj i)).hom.app (M.obj i) := by
  refine iso_hom_eq_pullbackId_of_cocycle (M.obj i) (X.map (𝟙 i)) (X.map (𝟙 i ≫ 𝟙 i))
    (X.map_id i) (congrArg X.map (Category.comp_id _)) (X.map_comp _ _) (M.iso (𝟙 i)) ?_
  rw [← M.iso_hom_congr (Category.comp_id (𝟙 i)), M.iso_comp]

/-- On the constant one-object diagram at `Y`, every quasi-coherent sheaf `M` on `Y` underlies
a cartesian module, with `θ_id` the canonical isomorphism `(𝟙 Y)^* M ≅ M`. -/
theorem exists_cartesianModule_const (Y : Scheme.{u}) (M : Y.Modules) [M.IsQuasicoherent] :
    ∃ F : CartesianModule ((Functor.const (Discrete PUnit.{1})).obj Y), F.obj ⟨⟨⟩⟩ = M := by
  refine ⟨CartesianModule.mk (fun _ => M) (fun _ => inferInstance)
    (fun _ => (Modules.pullbackId Y).app M) (fun f g => ?_), rfl⟩
  have h := NatTrans.congr_app (Modules.pseudofunctor_left_unitality (𝟙 Y)) M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    eqToHom_app] at h
  simp only [Functor.const_obj_map, Iso.app_hom, Modules.pullbackCongr, eqToIso.hom,
    eqToHom_app]
  rw [reassoc_of% h]
  simp only [Functor.const_obj_obj, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end AlgebraicGeometry.Scheme
