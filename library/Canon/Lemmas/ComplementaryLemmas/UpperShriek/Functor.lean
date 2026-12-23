import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Finite
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.QuasiFinite

/-!
# The exceptional inverse image as a functor

The exceptional inverse image functors `functor f` of quasi-finite ring maps of finite type, their
composition isomorphisms over Noetherian rings, and the comparison with coextension of scalars for
finite maps and with extension of scalars for étale maps.
-/

noncomputable section

universe u

open CategoryTheory

namespace ComplementaryLemmas.UpperShriek

variable {A B C D : CommRingCat.{u}}

/-- The exceptional inverse image functor of a quasi-finite ring map of finite type. -/
def functor (f : A ⟶ B) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) :
    ModuleCat.{u} A ⥤ ModuleCat.{u} B :=
  letI := f.hom.toAlgebra
  haveI : Algebra.QuasiFinite A B := hq
  haveI : Algebra.FiniteType A B := ht
  { obj := fun M => ModuleCat.of B (Shriek A B M)
    map := fun g => ModuleCat.ofHom (shriekMap g.hom)
    map_id := fun M => by
      ext γ
      obtain ⟨φ, hφ, rfl⟩ := exists_germ γ
      exact shriekMap_germ _ hφ
    map_comp := fun g g' => by
      ext γ
      obtain ⟨φ, hφ, rfl⟩ := exists_germ γ
      change shriekMap (g ≫ g').hom (germ A φ) = shriekMap g'.hom (shriekMap g.hom (germ A φ))
      rw [shriekMap_germ _ hφ, shriekMap_germ _ hφ, shriekMap_germ _ (comp_mem_nearlyLinear _ hφ)]
      rfl }

/-- The composition isomorphism over a Noetherian ring. -/
def compIso [IsNoetherianRing A] (f : A ⟶ B) (g : B ⟶ C) (hq : f.hom.QuasiFinite)
    (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite) (ht' : g.hom.FiniteType) :
    functor (f ≫ g) (hq'.comp hq) (ht'.comp ht) ≅ functor f hq ht ⋙ functor g hq' ht' :=
  letI := f.hom.toAlgebra
  letI := g.hom.toAlgebra
  letI := (f ≫ g).hom.toAlgebra
  haveI : IsScalarTower A B C := .of_algebraMap_eq' rfl
  haveI : Algebra.QuasiFinite A B := hq
  haveI : Algebra.FiniteType A B := ht
  haveI : Algebra.QuasiFinite B C := hq'
  haveI : Algebra.FiniteType B C := ht'
  haveI : Algebra.QuasiFinite A C := hq'.comp hq
  haveI : Algebra.FiniteType A C := ht'.comp ht
  NatIso.ofComponents
    (fun M => (compEquiv B : Shriek A C M ≃ₗ[C] Shriek B C (Shriek A B M)).toModuleIso)
    fun {M N} g => by
      ext γ
      obtain ⟨φ, hφ, rfl⟩ := exists_germ γ
      change compMap B (shriekMap g.hom (germ A φ)) =
        shriekMap (shriekMap g.hom) (compMap B (germ A φ))
      rw [shriekMap_germ _ hφ, compMap_germ hφ, compMap_germ (comp_mem_nearlyLinear _ hφ),
        shriekMap_germ _ (germ_smul_mem_nearlyLinear hφ)]
      refine germ_congr ?_
      filter_upwards [eventually_smul_mem_nearlyLinear (B := B) hφ] with c hc
      exact (shriekMap_germ _ hc).symm

/-- The composition isomorphisms are associative. -/
theorem compIso_assoc [IsNoetherianRing A] [IsNoetherianRing B] (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite)
    (ht' : g.hom.FiniteType) (hq'' : h.hom.QuasiFinite) (ht'' : h.hom.FiniteType) :
    compIso (f ≫ g) h (hq'.comp hq) (ht'.comp ht) hq'' ht'' ≪≫
        Functor.isoWhiskerRight (compIso f g hq ht hq' ht') (functor h hq'' ht'') =
      compIso f (g ≫ h) hq ht (hq''.comp hq') (ht''.comp ht') ≪≫
        Functor.isoWhiskerLeft (functor f hq ht) (compIso g h hq' ht' hq'' ht'') := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  let := h.hom.toAlgebra
  let := (f ≫ g).hom.toAlgebra
  let := (g ≫ h).hom.toAlgebra
  let : Algebra A D := (f ≫ g ≫ h).hom.toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq' rfl
  have : IsScalarTower B C D := .of_algebraMap_eq' rfl
  have : IsScalarTower A B D := .of_algebraMap_eq' rfl
  have : IsScalarTower A C D := .of_algebraMap_eq' rfl
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  have : Algebra.QuasiFinite B C := hq'
  have : Algebra.FiniteType B C := ht'
  have : Algebra.QuasiFinite C D := hq''
  have : Algebra.FiniteType C D := ht''
  have : Algebra.QuasiFinite A C := hq'.comp hq
  have : Algebra.FiniteType A C := ht'.comp ht
  have : Algebra.QuasiFinite B D := hq''.comp hq'
  have : Algebra.FiniteType B D := ht''.comp ht'
  have : Algebra.QuasiFinite A D := (hq''.comp hq').comp hq
  have : Algebra.FiniteType A D := (ht''.comp ht').comp ht
  ext M γ
  exact compMap_assoc γ

/-- An element of the coextension of scalars as a linear map. -/
def coextendLinear (f : A ⟶ B) {M : ModuleCat.{u} A} (φ : (ModuleCat.coextendScalars f.hom).obj M) :
    letI := f.hom.toAlgebra; B →ₗ[A] M :=
  letI := f.hom.toAlgebra
  { toFun := fun b => φ b
    map_add' := fun x y => map_add (ModuleCat.CoextendScalars.equiv f.hom M φ) x y
    map_smul' := fun a x => map_smul (ModuleCat.CoextendScalars.equiv f.hom M φ) a x }

/-- The germ of a linear map, as a map from the coextension of scalars. -/
def coextendMap (f : A ⟶ B) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (M : ModuleCat.{u} A) :
    (ModuleCat.coextendScalars f.hom).obj M ⟶ (functor f hq ht).obj M :=
  letI := f.hom.toAlgebra
  haveI : Algebra.QuasiFinite A B := hq
  haveI : Algebra.FiniteType A B := ht
  ModuleCat.ofHom (Y := Shriek A B M)
    { toFun := fun φ => germ A (coextendLinear f φ)
      map_add' := fun φ ψ => germ_add (linearMap_mem_nearlyLinear (coextendLinear f φ))
        (linearMap_mem_nearlyLinear (coextendLinear f ψ))
      map_smul' := fun b φ => by
        rw [RingHom.id_apply, smul_germ b (linearMap_mem_nearlyLinear (coextendLinear f φ))]
        exact congrArg (germ A) (funext fun x => congrArg φ (mul_comm x b)) }

theorem isIso_coextendMap (f : A ⟶ B) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType)
    (hf : f.hom.Finite) (M : ModuleCat.{u} A) : IsIso (coextendMap f hq ht M) := by
  let := f.hom.toAlgebra
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  have : Module.Finite A B := hf
  rw [← isIso_iff_of_reflects_iso _ (forget (ModuleCat.{u} B)), isIso_iff_bijective]
  obtain ⟨h1, h2⟩ := bijective_germ_linearMap (A := A) (B := B) (M := M)
  refine ⟨fun φ ψ h => ?_, fun γ => ?_⟩
  · have := h1 (a₁ := coextendLinear f φ) (a₂ := coextendLinear f ψ) h
    exact ModuleCat.CoextendScalars.ext (LinearMap.ext fun b => LinearMap.congr_fun this b)
  · obtain ⟨φ, hφ⟩ := h2 γ
    refine ⟨(ModuleCat.CoextendScalars.equiv f.hom M).symm
      { toFun := fun b => φ b
        map_add' := fun x y => map_add φ x y
        map_smul' := fun a x => map_smul φ a x }, hφ⟩

theorem coextendMap_naturality (f : A ⟶ B) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType)
    {M N : ModuleCat.{u} A} (g : M ⟶ N) :
    (ModuleCat.coextendScalars f.hom).map g ≫ coextendMap f hq ht N =
      coextendMap f hq ht M ≫ (functor f hq ht).map g := by
  let := f.hom.toAlgebra
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  ext φ
  exact (shriekMap_germ g.hom (linearMap_mem_nearlyLinear (coextendLinear f φ))).symm

/-- For finite `f` the exceptional inverse image is the coextension of scalars. -/
def finiteIso (f : A ⟶ B) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (hf : f.hom.Finite) :
    functor f hq ht ≅ ModuleCat.coextendScalars f.hom :=
  (NatIso.ofComponents (fun M => @asIso _ _ _ _ _ (isIso_coextendMap f hq ht hf M))
    fun g => coextendMap_naturality f hq ht g).symm

/-- On finite maps the composition isomorphism sends `φ` to `c ↦ (b ↦ φ (b c))`. -/
theorem compIso_hom_app_coextendMap [IsNoetherianRing A] (f : A ⟶ B) (g : B ⟶ C)
    (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite)
    (ht' : g.hom.FiniteType) (M : ModuleCat.{u} A)
    (φ : (ModuleCat.coextendScalars (f ≫ g).hom).obj M)
    (ψ : (ModuleCat.coextendScalars g.hom).obj ((ModuleCat.coextendScalars f.hom).obj M))
    (h : ∀ (c : C) (b : B), ψ c b = φ (g.hom b * c)) :
    ((compIso f g hq ht hq' ht').hom.app M).hom ((coextendMap (f ≫ g) (hq'.comp hq)
      (ht'.comp ht) M).hom φ) = ((functor g hq' ht').map (coextendMap f hq ht M)).hom
        ((coextendMap g hq' ht' _).hom ψ) := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  let := (f ≫ g).hom.toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq' rfl
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  have : Algebra.QuasiFinite B C := hq'
  have : Algebra.FiniteType B C := ht'
  have : Algebra.QuasiFinite A C := hq'.comp hq
  have : Algebra.FiniteType A C := ht'.comp ht
  refine (compMap_germ (linearMap_mem_nearlyLinear (coextendLinear (f ≫ g) φ))).trans
    (Eq.trans ?_ (shriekMap_germ (A := B) (B := C) (coextendMap f hq ht M).hom
      (linearMap_mem_nearlyLinear (coextendLinear g ψ))).symm)
  exact congrArg _ (funext fun c => congrArg _ (funext fun b => (h c b).symm))

/-- `τ : B → A` is a trace of the ring map `f : A → B`. -/
def IsTraceOf (f : A ⟶ B) (τ : B → A) : Prop :=
  letI := f.hom.toAlgebra; ∃ J : Submodule A B, IsTrace J τ

theorem exists_isTraceOf [IsNoetherianRing A] (f : A ⟶ B) (hq : f.hom.QuasiFinite)
    (he : f.hom.Etale) : ∃ τ, IsTraceOf f τ := by
  let := f.hom.toAlgebra
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.Etale A B := he
  obtain ⟨J, τ, h⟩ := exists_isTrace (A := A) (B := B)
  exact ⟨τ, J, h⟩

/-- The map `b ⊗ m ↦ (x ↦ τ(b x) m)` from the extension of scalars. -/
def extendMap (f : A ⟶ B) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) {τ : B → A}
    (h : IsTraceOf f τ) (M : ModuleCat.{u} A) :
    (ModuleCat.extendScalars f.hom).obj M ⟶ (functor f hq ht).obj M :=
  letI := f.hom.toAlgebra
  haveI : Algebra.QuasiFinite A B := hq
  haveI : Algebra.FiniteType A B := ht
  ModuleCat.ofHom (X := TensorProduct A B M) (Y := Shriek A B M) (h.choose_spec.tensorMap M)

theorem isIso_extendMap (f : A ⟶ B) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType)
    (he : f.hom.Etale) {τ : B → A} (h : IsTraceOf f τ) (M : ModuleCat.{u} A) :
    IsIso (extendMap f hq ht h M) := by
  let := f.hom.toAlgebra
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  have : Algebra.Etale A B := he
  rw [← isIso_iff_of_reflects_iso _ (forget (ModuleCat.{u} B)), isIso_iff_bijective]
  exact h.choose_spec.tensorMap_bijective (M := M)

theorem extendMap_naturality (f : A ⟶ B) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType)
    {τ : B → A} (h : IsTraceOf f τ) {M N : ModuleCat.{u} A} (g : M ⟶ N) :
    (ModuleCat.extendScalars f.hom).map g ≫ extendMap f hq ht h N =
      extendMap f hq ht h M ≫ (functor f hq ht).map g := by
  let := f.hom.toAlgebra
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  refine ModuleCat.ExtendScalars.hom_ext fun m => ?_
  refine Eq.trans ?_ (shriekMap_germ g.hom (h.choose_spec.smul_mem_nearlyLinear 1 m)).symm
  change (germ A fun x : B => τ (1 * x) • g.hom m) = _
  exact congrArg _ (funext fun x => (map_smul g.hom _ _).symm)

/-- For étale `f` the exceptional inverse image is the extension of scalars. -/
def etaleIso [IsNoetherianRing A] (f : A ⟶ B) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType)
    (he : f.hom.Etale) : functor f hq ht ≅ ModuleCat.extendScalars f.hom :=
  (NatIso.ofComponents (fun M => @asIso _ _ _ _ _
      (isIso_extendMap f hq ht he (exists_isTraceOf f hq he).choose_spec M))
    fun g => extendMap_naturality f hq ht (exists_isTraceOf f hq he).choose_spec g).symm

/-- On étale maps the composition isomorphism is the one of extension of scalars. -/
theorem extendMap_comp [IsNoetherianRing A] (f : A ⟶ B) (g : B ⟶ C) (hq : f.hom.QuasiFinite)
    (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite) (ht' : g.hom.FiniteType) (he : f.hom.Etale)
    (he' : g.hom.Etale) {τ : B → A} {σ : C → B} {τ' : C → A} (h : IsTraceOf f τ)
    (hσ : IsTraceOf g σ) (h' : IsTraceOf (f ≫ g) τ') (M : ModuleCat.{u} A) :
    extendMap (f ≫ g) (hq'.comp hq) (ht'.comp ht) h' M ≫ (compIso f g hq ht hq' ht').hom.app M =
      (ModuleCat.extendScalarsComp f.hom g.hom).hom.app M ≫ extendMap g hq' ht' hσ _ ≫
        (functor g hq' ht').map (extendMap f hq ht h M) := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  let := (f ≫ g).hom.toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq' rfl
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  have : Algebra.QuasiFinite B C := hq'
  have : Algebra.FiniteType B C := ht'
  have : Algebra.QuasiFinite A C := hq'.comp hq
  have : Algebra.FiniteType A C := ht'.comp ht
  have : Algebra.Etale A B := he
  have : Algebra.Etale B C := he'
  refine ModuleCat.ExtendScalars.hom_ext fun m => ?_
  refine (h.choose_spec.compMap_tensorMap hσ.choose_spec h'.choose_spec 1 m).trans ?_
  exact congrArg (fun z => ((functor g hq' ht').map (extendMap f hq ht h M)).hom
    ((extendMap g hq' ht' hσ _).hom z))
      (ModuleCat.extendScalarsComp_hom_app_one_tmul f.hom g.hom M m).symm

@[reassoc]
theorem extendMap_etaleIso_hom_app [IsNoetherianRing A] (f : A ⟶ B) (hq : f.hom.QuasiFinite)
    (ht : f.hom.FiniteType) (he : f.hom.Etale) (M : ModuleCat.{u} A) :
    extendMap f hq ht (exists_isTraceOf f hq he).choose_spec M ≫ (etaleIso f hq ht he).hom.app M =
      𝟙 _ :=
  (etaleIso f hq ht he).inv_hom_id_app M

/-- On étale maps `compIso` is the composition isomorphism of `B ⊗ -`. -/
theorem compIso_etale [IsNoetherianRing A] [IsNoetherianRing B] (f : A ⟶ B) (g : B ⟶ C)
    (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite)
    (ht' : g.hom.FiniteType) (he : f.hom.Etale) (he' : g.hom.Etale) :
    compIso f g hq ht hq' ht' ≪≫ Functor.isoWhiskerRight (etaleIso f hq ht he) _ ≪≫
        Functor.isoWhiskerLeft _ (etaleIso g hq' ht' he') =
      etaleIso (f ≫ g) _ _ (RingHom.Etale.stableUnderComposition _ _ he he') ≪≫
        ModuleCat.extendScalarsComp f.hom g.hom := by
  ext1
  ext1
  funext M
  have := isIso_extendMap (f ≫ g) (hq'.comp hq) (ht'.comp ht)
    (RingHom.Etale.stableUnderComposition _ _ he he')
    (exists_isTraceOf (f ≫ g) (hq'.comp hq)
      (RingHom.Etale.stableUnderComposition _ _ he he')).choose_spec M
  rw [← cancel_epi (extendMap (f ≫ g) (hq'.comp hq) (ht'.comp ht)
    (exists_isTraceOf (f ≫ g) (hq'.comp hq)
      (RingHom.Etale.stableUnderComposition _ _ he he')).choose_spec M)]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [extendMap_etaleIso_hom_app_assoc, ← Category.assoc, extendMap_comp f g hq ht hq' ht' he he'
    (exists_isTraceOf f hq he).choose_spec (exists_isTraceOf g hq' he').choose_spec]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, extendMap_etaleIso_hom_app, CategoryTheory.Functor.map_id,
    Category.id_comp, extendMap_etaleIso_hom_app]
  exact Category.comp_id _

@[reassoc]
theorem coextendMap_finiteIso_hom_app (f : A ⟶ B) (hq : f.hom.QuasiFinite)
    (ht : f.hom.FiniteType) (hf : f.hom.Finite) (M : ModuleCat.{u} A) :
    coextendMap f hq ht M ≫ (finiteIso f hq ht hf).hom.app M = 𝟙 _ :=
  (finiteIso f hq ht hf).inv_hom_id_app M

/-- On finite maps `compIso` is the composition isomorphism `e` of `Hom_A(B, -)`, which sends `φ` to
`c ↦ (b ↦ φ (b c))`. -/
theorem compIso_finite [IsNoetherianRing A] (f : A ⟶ B) (g : B ⟶ C) (hq : f.hom.QuasiFinite)
    (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite) (ht' : g.hom.FiniteType)
    (hf : f.hom.Finite) (hg : g.hom.Finite)
    (e : ModuleCat.coextendScalars.{u} (f ≫ g).hom ≅
      ModuleCat.coextendScalars.{u} f.hom ⋙ ModuleCat.coextendScalars.{u} g.hom)
    (he : ∀ (M : ModuleCat.{u} A) (φ : (ModuleCat.coextendScalars (f ≫ g).hom).obj M) (c : C)
      (b : B), ModuleCat.CoextendScalars.equiv f.hom M (ModuleCat.CoextendScalars.equiv g.hom _
        ((e.hom.app M).hom φ) c) b = ModuleCat.CoextendScalars.equiv _ M φ (g.hom b * c : C)) :
    compIso f g hq ht hq' ht' ≪≫ Functor.isoWhiskerRight (finiteIso f hq ht hf) _ ≪≫
        Functor.isoWhiskerLeft _ (finiteIso g hq' ht' hg) =
      finiteIso (f ≫ g) _ _ (hg.comp hf) ≪≫ e := by
  ext1
  ext1
  funext M
  have := isIso_coextendMap (f ≫ g) (hq'.comp hq) (ht'.comp ht) (hg.comp hf) M
  rw [← cancel_epi (coextendMap (f ≫ g) (hq'.comp hq) (ht'.comp ht) M)]
  have h : coextendMap (f ≫ g) (hq'.comp hq) (ht'.comp ht) M ≫
      (compIso f g hq ht hq' ht').hom.app M = e.hom.app M ≫ coextendMap g hq' ht' _ ≫
        (functor g hq' ht').map (coextendMap f hq ht M) := by
    ext φ
    exact compIso_hom_app_coextendMap f g hq ht hq' ht' M φ ((e.hom.app M).hom φ) (he M φ)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [coextendMap_finiteIso_hom_app_assoc, ← Category.assoc, h]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, coextendMap_finiteIso_hom_app, CategoryTheory.Functor.map_id,
    Category.id_comp, coextendMap_finiteIso_hom_app]
  exact Category.comp_id _

end ComplementaryLemmas.UpperShriek
