import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSingleHomology
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSystems
import Canon.Lemmas.InfinityCat.NerveCoCartesianSections

/-!
# Modules over the values of a diagram of rings

For a functor `r` to commutative algebras the modules over algebras identified with the values of
`r` lie over its index category, cofibred by base change.  The coCartesian sections are the
systems of modules over `r` whose transition maps are base changes.

## Main definitions and results

* `DerivedGeometry.IndexedModule r`, with `IndexedModule.proj r` to the index category.
* `DerivedGeometry.IndexedModule.isCoCartesianEdge_iff`, `isCoCartesianFibration_proj`.
* `DerivedGeometry.IndexedModule.ofSystem r`: systems as coCartesian sections, an equivalence.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {I : Type (u + 1)} [SmallCategory I]
  (r : I ⥤ CommAlgCat.{u} k)

/-- An index and an algebra with a module, the algebra identified with the value at the index. -/
structure IndexedModule : Type (u + 1) where
  /-- The index. -/
  base : I
  /-- The algebra and the module. -/
  value : RingModule k
  /-- The identification of the algebra. -/
  iso : r.obj base ≅ value.ring

namespace IndexedModule

variable {r}

/-- An arrow of indices and a map of algebras with modules over it. -/
@[ext]
structure Hom (x y : IndexedModule r) : Type (u + 1) where
  /-- The arrow of indices. -/
  base : x.base ⟶ y.base
  /-- The map of algebras and modules. -/
  map : x.value ⟶ y.value
  /-- It lies over the map of algebras of the arrow. -/
  comm : r.map base ≫ y.iso.hom = x.iso.hom ≫ map.ring

instance category : SmallCategory (IndexedModule r) where
  Hom := Hom
  id x := ⟨𝟙 _, 𝟙 _, by
    rw [r.map_id, Category.id_comp]
    exact (Category.comp_id _).symm⟩
  comp f g := ⟨f.base ≫ g.base, f.map ≫ g.map, by
    rw [r.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]
    rfl⟩

variable (r) in
/-- The index. -/
@[simps]
def proj : IndexedModule r ⥤ I where
  obj x := x.base
  map f := f.base

variable {x y z : IndexedModule r}

/-- The map of algebras is that of the arrow of indices. -/
theorem map_ring_eq (f : x ⟶ y) : f.map.ring = x.iso.inv ≫ r.map f.base ≫ y.iso.hom := by
  rw [f.comm, Iso.inv_hom_id_assoc]

/-- Maps with one arrow of indices and one map of modules are equal. -/
theorem hom_ext {f g : x ⟶ y} (hb : f.base = g.base) (h : ∀ m, f.map.map m = g.map.map m) :
    f = g :=
  Hom.ext hb (RingModule.Hom.ext (by rw [map_ring_eq, map_ring_eq, hb]) (AddMonoidHom.ext h))

/-- An arrow that exhibits a base change is coCartesian. -/
theorem isCoCartesianEdge_of_isSemilinearBaseChange (f : x ⟶ y)
    (hf : f.map.semilinear.IsSemilinearBaseChange) :
    IsCoCartesianEdge (nerveMap (proj r)) (ComposableArrows.mk₁ f) := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  intro z g w hw
  change y.base ⟶ z.base at w
  replace hw : f.base ≫ w = g.base := hw
  let ψ : y.value.ring ⟶ z.value.ring := y.iso.inv ≫ r.map w ≫ z.iso.hom
  have hc : f.map.ring ≫ ψ = g.map.ring := by
    rw [map_ring_eq, map_ring_eq, ← hw]
    simp [ψ, r.map_comp]
  have hc' : g.map.ring.hom.toRingHom = ψ.hom.toRingHom.comp f.map.ring.hom.toRingHom := by
    rw [← hc]
    rfl
  let l := hf.liftAlong ψ.hom.toRingHom g.map.semilinear hc'
  let h : y ⟶ z := ⟨w, ⟨ψ, l.toAddMonoidHom, l.map_smulₛₗ⟩, by simp [ψ]⟩
  refine ⟨h, ⟨rfl, hom_ext hw fun m => hf.liftAlong_apply _ _ hc' m⟩, ?_⟩
  rintro h' ⟨hb, hfh⟩
  replace hb : h'.base = w := hb
  refine hom_ext hb fun m => ?_
  have hring : h'.map.ring = ψ := by rw [map_ring_eq, hb]
  obtain ⟨b, ⟨ρ, μ, hμ⟩, c⟩ := h'
  obtain rfl : ρ = ψ := hring
  let l' : y.value.module →ₛₗ[ψ.hom.toRingHom] z.value.module :=
    { toFun := μ, map_add' := map_add μ, map_smul' := hμ }
  refine LinearMap.congr_fun (hf.hom_ext (g := l') (g' := l) fun n => ?_) m
  exact (congrArg (fun q : x ⟶ z => q.map.map n) hfh).trans
    (hf.liftAlong_apply _ g.map.semilinear hc' n).symm

/-- The base change along an arrow of indices. -/
noncomputable abbrev pushforward (x : IndexedModule r) {b : I} (θ : x.base ⟶ b) :
    IndexedModule r :=
  ⟨b, ⟨r.obj b, (ModuleCat.extendScalars.{u, u, u} (x.iso.inv ≫ r.map θ).hom.toRingHom).obj
    x.value.module⟩, Iso.refl _⟩

/-- The arrow to the base change. -/
noncomputable def toPushforward (x : IndexedModule r) {b : I} (θ : x.base ⟶ b) :
    x ⟶ x.pushforward θ where
  base := θ
  map := ⟨x.iso.inv ≫ r.map θ,
    (ModuleCat.oneTmul (x.iso.inv ≫ r.map θ).hom.toRingHom x.value.module).toAddMonoidHom,
    (ModuleCat.oneTmul (x.iso.inv ≫ r.map θ).hom.toRingHom x.value.module).map_smulₛₗ⟩
  comm := by simp

theorem isSemilinearBaseChange_toPushforward (x : IndexedModule r) {b : I} (θ : x.base ⟶ b) :
    (x.toPushforward θ).map.semilinear.IsSemilinearBaseChange :=
  ModuleCat.isSemilinearBaseChange_oneTmul (x.iso.inv ≫ r.map θ).hom.toRingHom x.value.module

variable (r) in
/-- **The indexed modules are cofibred over the indices.** -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration (nerveMap (proj r)) := by
  refine ⟨innerFibration_nerveMap _, fun v f hvf => ?_⟩
  obtain ⟨c, b, w, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective v
  have hc : x.base = c := (congrArg (fun s : ComposableArrows I 0 => s.obj 0) hvf).symm
  subst hc
  refine ⟨ComposableArrows.mk₁ (x.toPushforward w), ComposableArrows.ext₀ rfl, ?_,
    isCoCartesianEdge_of_isSemilinearBaseChange _ (x.isSemilinearBaseChange_toPushforward w)⟩
  rw [nerveMap_app_mk₁]
  rfl

/-- The map of modules of an isomorphism, as an equivalence of groups. -/
noncomputable def addEquivOfIso (e : x ≅ y) : x.value.module ≃+ y.value.module where
  toFun := e.hom.map.map
  invFun := e.inv.map.map
  left_inv m := congrArg (fun q : x ⟶ x => q.map.map m) e.hom_inv_id
  right_inv m := congrArg (fun q : y ⟶ y => q.map.map m) e.inv_hom_id
  map_add' := map_add _

/-- A coCartesian arrow exhibits a base change. -/
theorem isSemilinearBaseChange_of_isCoCartesianEdge (f : x ⟶ y)
    (hf : IsCoCartesianEdge (nerveMap (proj r)) (ComposableArrows.mk₁ f)) :
    f.map.semilinear.IsSemilinearBaseChange := by
  have hbc := x.isSemilinearBaseChange_toPushforward f.base
  have h₀ := isCoCartesianEdge_of_isSemilinearBaseChange _ hbc
  rw [isCoCartesianEdge_nerveMap_mk₁_iff] at hf h₀
  obtain ⟨h, ⟨hb, hfac⟩, -⟩ := h₀ f (𝟙 y.base) (Category.comp_id f.base)
  obtain ⟨h', ⟨hb', hfac'⟩, -⟩ := hf (x.toPushforward f.base) (𝟙 y.base) 
    (Category.comp_id f.base)
  replace hb : h.base = 𝟙 y.base := hb
  replace hb' : h'.base = 𝟙 y.base := hb'
  have e₁ : h ≫ h' = 𝟙 _ := (h₀ (x.toPushforward f.base) (𝟙 y.base)
      (Category.comp_id f.base)).unique
    ⟨by change h.base ≫ h'.base = _; rw [hb, hb', Category.comp_id],
      by rw [← Category.assoc, hfac, hfac']⟩
    ⟨rfl, Category.comp_id _⟩
  have e₂ : h' ≫ h = 𝟙 _ := (hf f (𝟙 y.base) (Category.comp_id f.base)).unique
    ⟨by change h'.base ≫ h.base = _; rw [hb, hb', Category.comp_id],
      by rw [← Category.assoc, hfac', hfac]⟩
    ⟨rfl, Category.comp_id _⟩
  let e : x.pushforward f.base ≅ y := ⟨h, h', e₁, e₂⟩
  have hring : Function.Bijective h.map.ring.hom.toRingHom := by
    let er : (x.pushforward f.base).value.ring ≅ y.value.ring :=
      ⟨h.map.ring, h'.map.ring,
        congrArg (fun q : x.pushforward f.base ⟶ x.pushforward f.base => q.map.ring) e₁,
        congrArg (fun q : y ⟶ y => q.map.ring) e₂⟩
    have : IsIso h.map.ring := er.isIso_hom
    exact ConcreteCategory.bijective_of_isIso h.map.ring
  have hc : f.map.ring.hom.toRingHom =
      h.map.ring.hom.toRingHom.comp (x.toPushforward f.base).map.ring.hom.toRingHom :=
    (congrArg (fun q : x ⟶ y => q.map.ring.hom.toRingHom) hfac).symm
  refine ((LinearMap.IsSemilinearBaseChange.of_bijective (g := h.map.semilinear) hring
    (addEquivOfIso e).bijective).compAlong hbc hc).congr rfl fun m => ?_
  exact congrArg (fun q : x ⟶ y => q.map.map m) hfac

/-- The coCartesian arrows are those that exhibit base changes. -/
theorem isCoCartesianEdge_iff (f : x ⟶ y) :
    IsCoCartesianEdge (nerveMap (proj r)) (ComposableArrows.mk₁ f) ↔
      f.map.semilinear.IsSemilinearBaseChange :=
  ⟨isSemilinearBaseChange_of_isCoCartesianEdge f, isCoCartesianEdge_of_isSemilinearBaseChange f⟩

end IndexedModule

namespace BaseChangeSystem

variable {r}

/-- A system, as a functor to the indexed modules. -/
@[simps]
def sectionFunctor (M : BaseChangeSystem r) : I ⥤ IndexedModule r where
  obj a := ⟨a, ⟨r.obj a, M.obj a⟩, Iso.refl _⟩
  map θ := ⟨θ, ⟨r.map θ, (M.map θ).toAddMonoidHom, (M.map θ).map_smulₛₗ⟩, by simp⟩
  map_id a := IndexedModule.hom_ext rfl fun m => M.map_id a m
  map_comp θ θ' := IndexedModule.hom_ext rfl fun m => M.map_comp θ θ' m

end BaseChangeSystem

namespace IndexedModule

/-- Systems, as coCartesian sections of the indexed modules. -/
noncomputable def ofSystem :
    BaseChangeSystem r ⥤ CoCartesianSectionCat (proj r) (𝟭 I) where
  obj M := ⟨⟨M.sectionFunctor, rfl⟩,
    fun θ => isCoCartesianEdge_of_isSemilinearBaseChange _ (M.isBaseChange θ)⟩
  map {M N} f := ObjectProperty.homMk
    ⟨{ app := fun a => ⟨𝟙 a, ⟨𝟙 _, (f.app a).hom.toAddMonoidHom,
          fun c m => (f.app a).hom.map_smul c m⟩, by
          change r.map (𝟙 a) ≫ 𝟙 (r.obj a) = 𝟙 (r.obj a) ≫ 𝟙 (r.obj a)
          rw [r.map_id]⟩
       naturality := fun a b θ => IndexedModule.hom_ext
          ((Category.comp_id θ).trans (Category.id_comp θ).symm) fun m => f.comm θ m },
      fun _ => rfl⟩
  map_id _ := by
    refine ObjectProperty.hom_ext _ (SectionCat.Hom.ext (NatTrans.ext (funext fun a => ?_)))
    exact IndexedModule.hom_ext rfl fun _ => rfl
  map_comp _ _ := by
    refine ObjectProperty.hom_ext _ (SectionCat.Hom.ext (NatTrans.ext (funext fun a => ?_)))
    exact IndexedModule.hom_ext (Category.comp_id (𝟙 a)).symm fun _ => rfl

variable {r}

/-- The arrows of a map of systems lie over identities of rings. -/
theorem map_ring_ofSystem {M N : BaseChangeSystem r}
    (g : (ofSystem r).obj M ⟶ (ofSystem r).obj N) (a : I) :
    (g.hom.app.app a).base = 𝟙 a ∧ (g.hom.app.app a).map.ring = 𝟙 _ := by
  have hb : (g.hom.app.app a).base = 𝟙 a := g.hom.w a
  refine ⟨hb, ?_⟩
  rw [map_ring_eq, hb]
  change 𝟙 (r.obj a) ≫ r.map (𝟙 a) ≫ 𝟙 (r.obj a) = 𝟙 (r.obj a)
  rw [r.map_id, Category.id_comp, Category.id_comp]

variable (r) in
instance faithful_ofSystem : (ofSystem r).Faithful :=
  ⟨fun {M N} _ _ h => BaseChangeSystem.Hom.ext (funext fun a => ModuleCat.hom_ext
    (LinearMap.ext fun m => congrArg
      (fun q : (ofSystem r).obj M ⟶ (ofSystem r).obj N => (q.hom.app.app a).map.map m) h))⟩

variable (r) in
instance full_ofSystem : (ofSystem r).Full := ⟨fun {M N} g => by
  let f : ∀ a, M.obj a ⟶ N.obj a := fun a => ModuleCat.ofHom
    { toFun := (g.hom.app.app a).map.map
      map_add' := map_add _
      map_smul' := fun c m => by
        refine ((g.hom.app.app a).map.map_smul c m).trans ?_
        rw [(map_ring_ofSystem g a).2]
        rfl }
  refine ⟨⟨f, fun {a b} θ m => ?_⟩, ?_⟩
  · exact congrArg (fun q : (M.sectionFunctor).obj a ⟶ (N.sectionFunctor).obj b => q.map.map m)
      (g.hom.app.naturality θ)
  · refine ObjectProperty.hom_ext _ (SectionCat.Hom.ext (NatTrans.ext (funext fun a => ?_)))
    exact IndexedModule.hom_ext (map_ring_ofSystem g a).1.symm fun _ => rfl⟩

variable (r) in
instance essSurj_ofSystem : (ofSystem r).EssSurj := ⟨fun s => by
  let F := s.obj.toFunctor
  have hbase : ∀ a, (F.obj a).base = a := fun a =>
    Functor.congr_obj s.obj.comp_eq a
  let ρ : ∀ a, r.obj a ≅ (F.obj a).value.ring := fun a =>
    eqToIso (congrArg r.obj (hbase a).symm) ≪≫ (F.obj a).iso
  have hρ : ∀ {a b : I} (θ : a ⟶ b), r.map θ ≫ (ρ b).hom =
      (ρ a).hom ≫ (F.map θ).map.ring := by
    intro a b θ
    have h : (F.map θ).base = eqToHom (hbase a) ≫ θ ≫ eqToHom (hbase b).symm :=
      Functor.congr_hom s.obj.comp_eq θ
    simp only [ρ, Iso.trans_hom, eqToIso.hom, Category.assoc]
    rw [← (F.map θ).comm, h]
    simp [eqToHom_map]
  let res : ∀ a, ModuleCat.{u} (r.obj a) := fun a =>
    (ModuleCat.restrictScalars (ρ a).hom.hom.toRingHom).obj (F.obj a).value.module
  have hsmul : ∀ {a b : I} (θ : a ⟶ b) (c : r.obj a) (m : res a),
      (F.map θ).map.map (c • m) =
        (show res b from (r.map θ).hom c • (show res b from (F.map θ).map.map m)) :=
    fun θ c m =>
    ((F.map θ).map.map_smul _ _).trans (congrArg (fun q : r.obj _ ⟶ _ => q.hom c •
      (F.map θ).map.map m) (hρ θ).symm)
  let M : BaseChangeSystem r :=
    { obj := res
      map := fun {a b} θ =>
        { toFun := (F.map θ).map.map
          map_add' := map_add _
          map_smul' := hsmul θ }
      map_id := fun a m => congrArg (fun q : F.obj a ⟶ F.obj a => q.map.map m) (F.map_id a)
      map_comp := fun {a b c} θ θ' m =>
        congrArg (fun q : F.obj a ⟶ F.obj c => q.map.map m) (F.map_comp θ θ')
      isBaseChange := fun {a b} θ => by
        refine (isSemilinearBaseChange_of_isCoCartesianEdge _ (s.property θ)).of_equiv _
          (ρ a).inv.hom.toRingHom (ρ b).inv.hom.toRingHom (AddMonoidHom.id _) (AddMonoidHom.id _)
          (ConcreteCategory.bijective_of_isIso (ρ b).inv).2 Function.surjective_id
          Function.bijective_id (fun d => ?_) (fun c m => ?_) (fun c m => ?_) (fun _ => rfl)
        · have h : (ρ a).inv ≫ r.map θ = (F.map θ).map.ring ≫ (ρ b).inv := by
            rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
            exact hρ θ
          exact (congrArg (fun q : (F.obj a).value.ring ⟶ r.obj b => q.hom d) h).symm
        · exact congrArg (· • (show (F.obj a).value.module from m))
            (congrArg (fun q : (F.obj a).value.ring ⟶ (F.obj a).value.ring => q.hom c)
              (ρ a).inv_hom_id).symm
        · exact congrArg (· • (show (F.obj b).value.module from m))
            (congrArg (fun q : (F.obj b).value.ring ⟶ (F.obj b).value.ring => q.hom c)
              (ρ b).inv_hom_id).symm }
  let app : ∀ a, M.sectionFunctor.obj a ⟶ F.obj a := fun a =>
    ⟨eqToHom (hbase a).symm, ⟨(ρ a).hom, AddMonoidHom.id _, fun _ _ => rfl⟩, by
      change r.map (eqToHom (hbase a).symm) ≫ (F.obj a).iso.hom = 𝟙 (r.obj a) ≫ (ρ a).hom
      rw [Category.id_comp, eqToHom_map]
      rfl⟩
  let inv' : ∀ a, F.obj a ⟶ M.sectionFunctor.obj a := fun a =>
    ⟨eqToHom (hbase a), ⟨(ρ a).inv, AddMonoidHom.id _, fun c m =>
      congrArg (· • (show (F.obj a).value.module from m))
        (congrArg (fun q : (F.obj a).value.ring ⟶ (F.obj a).value.ring => q.hom c)
          (ρ a).inv_hom_id).symm⟩, by
      change r.map (eqToHom (hbase a)) ≫ 𝟙 (r.obj a) = (F.obj a).iso.hom ≫ (ρ a).inv
      rw [Category.comp_id, Iso.eq_comp_inv, eqToHom_map]
      simp [ρ]⟩
  have e₁ : ∀ a, app a ≫ inv' a = 𝟙 _ := fun a =>
    hom_ext ((eqToHom_trans (hbase a).symm (hbase a)).trans (eqToHom_refl a _)) fun _ => rfl
  have e₂ : ∀ a, inv' a ≫ app a = 𝟙 _ := fun a =>
    hom_ext ((eqToHom_trans (hbase a) (hbase a).symm).trans (eqToHom_refl (F.obj a).base _))
      fun _ => rfl
  let ν : M.sectionFunctor ≅ F := NatIso.ofComponents
    (fun a => ⟨app a, inv' a, e₁ a, e₂ a⟩) fun {a b} θ => hom_ext (by
      change θ ≫ eqToHom (hbase b).symm = eqToHom (hbase a).symm ≫ (F.map θ).base
      rw [show (F.map θ).base = eqToHom (hbase a) ≫ θ ≫ eqToHom (hbase b).symm from
        Functor.congr_hom s.obj.comp_eq θ, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
      fun _ => rfl
  exact ⟨M, ⟨ObjectProperty.isoMk _
    { hom := ⟨ν.hom, fun a => rfl⟩
      inv := ⟨ν.inv, fun a => rfl⟩
      hom_inv_id := SectionCat.Hom.ext ν.hom_inv_id
      inv_hom_id := SectionCat.Hom.ext ν.inv_hom_id }⟩⟩⟩

/-- **Systems are the coCartesian sections.** -/
theorem isEquivalence_ofSystem : (ofSystem r).IsEquivalence where

end IndexedModule

end DerivedGeometry
