/-
Cocones on representatives of the objects over a fixed object.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskFunctor

/-!
# Cocones on representatives

Let every object over `M` with the property `P` map to one of a family of objects over `M`, and
every factorisation over `M` descend to these images: for instance the open unions of disks of a
surface, to which the objects over the surface are isomorphic, or their families for a family of
surfaces.  A cocone on all the objects over `M` is then determined by its restriction to this
family.

## Main results

* `DiskFunctor.Representatives`: such a family.
* `DiskFunctor.Representatives.Cocone`: the cocones on the family, a category.
* `DiskFunctor.Representatives.restriction`: the restriction functor, an equivalence of
  categories.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe vE uE v u vC uC uJ

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop}

variable (P) in
/-- A family of objects over `M` to one of which every object over `M` maps over `M`, compatibly
with the maps over `M`. -/
structure Representatives (M : C) (J : Type uJ) where
  /-- The object of an index. -/
  obj : J → {D : C // P D}
  /-- Its map to `M`. -/
  incl : ∀ j, (obj j).1 ⟶ M
  mono : ∀ j, Mono (incl j)
  /-- The index of an object over `M`. -/
  rep : ∀ (D : {D : C // P D}), (D.1 ⟶ M) → J
  /-- The map to the representative. -/
  toRep : ∀ (D : {D : C // P D}) (f : D.1 ⟶ M), D.1 ⟶ (obj (rep D f)).1
  toRep_incl : ∀ (D : {D : C // P D}) (f : D.1 ⟶ M), toRep D f ≫ incl (rep D f) = f
  exists_repHom : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M),
    a ≫ f' = f → ∃ p : (obj (rep D f)).1 ⟶ (obj (rep D' f')).1,
      toRep D f ≫ p = a ≫ toRep D' f' ∧ p ≫ incl (rep D' f') = incl (rep D f)

namespace Representatives

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
/-- Factorisations descend along isomorphisms over `M`. -/
theorem exists_hom_of_iso {M D D' R R' : C} (i : D ≅ R) {t' : D' ⟶ R'} {ι : R ⟶ M} {ι' : R' ⟶ M}
    {a : D ⟶ D'} {f' : D' ⟶ M} {f : D ⟶ M} (hi : i.hom ≫ ι = f) (ht : t' ≫ ι' = f')
    (w : a ≫ f' = f) : ∃ p : R ⟶ R', i.hom ≫ p = a ≫ t' ∧ p ≫ ι' = ι :=
  ⟨i.inv ≫ a ≫ t', i.hom_inv_id_assoc _, by
    rw [Category.assoc, Category.assoc, ht, w, Iso.inv_comp_eq, hi]⟩

variable {M : C} {J : Type uJ} (R : Representatives P M J) (F : DiskFunctor.{v, u} hC P)
  (E : Type uE) [Category.{vE} E]

/-- A cocone on the family: functors at the indices and isomorphisms at the maps over `M`. -/
structure Cocone where
  /-- The functor at an index. -/
  app : ∀ j, F.obj (R.obj j) ⥤ E
  /-- The isomorphism at a map over `M`. -/
  iso : ∀ {i j : J} (a : (R.obj i).1 ⟶ (R.obj j).1), a ≫ R.incl j = R.incl i →
    (app i ≅ (F.map (R.obj i) (R.obj j)).obj ⟨a⟩ ⋙ app j)
  iso_comp : ∀ {i j l : J} (a : (R.obj i).1 ⟶ (R.obj j).1) (b : (R.obj j).1 ⟶ (R.obj l).1)
    (c : (R.obj i).1 ⟶ (R.obj l).1) (hc : a ≫ b = c) (ha : a ≫ R.incl j = R.incl i)
    (hb : b ≫ R.incl l = R.incl j) (hc' : c ≫ R.incl l = R.incl i) (x : F.obj (R.obj i)),
    (iso a ha).hom.app x ≫ (iso b hb).hom.app (((F.map (R.obj i) (R.obj j)).obj ⟨a⟩).obj x) =
      (iso c hc').hom.app x ≫ (app l).map ((F.mapComp a b c hc).hom.app x)

variable {R F E}

namespace Cocone

attribute [reassoc] iso_comp

/-- A map of cocones on the family. -/
@[ext]
structure Hom (ψ ψ' : R.Cocone F E) where
  /-- The map at an index. -/
  app : ∀ j, ψ.app j ⟶ ψ'.app j
  comm : ∀ {i j : J} (a : (R.obj i).1 ⟶ (R.obj j).1) (w : a ≫ R.incl j = R.incl i),
    app i ≫ (ψ'.iso a w).hom =
      (ψ.iso a w).hom ≫ Functor.whiskerLeft ((F.map (R.obj i) (R.obj j)).obj ⟨a⟩) (app j)

attribute [reassoc] Hom.comm

instance : Category (R.Cocone F E) where
  Hom := Hom
  id ψ := ⟨fun j => 𝟙 _, fun a w => by simp⟩
  comp m m' := ⟨fun j => m.app j ≫ m'.app j, fun a w => by
    rw [Category.assoc, m'.comm, m.comm_assoc, Functor.whiskerLeft_comp]⟩

@[ext]
theorem hom_ext {ψ ψ' : R.Cocone F E} {m m' : ψ ⟶ ψ'} (h : ∀ j, m.app j = m'.app j) : m = m' :=
  Hom.ext (funext h)

@[simp]
theorem id_app (ψ : R.Cocone F E) (j : J) : (𝟙 ψ : ψ ⟶ ψ).app j = 𝟙 _ :=
  rfl

@[simp]
theorem comp_app {ψ ψ' ψ'' : R.Cocone F E} (m : ψ ⟶ ψ') (m' : ψ' ⟶ ψ'') (j : J) :
    (m ≫ m').app j = m.app j ≫ m'.app j :=
  rfl

/-- An isomorphism of cocones on the family from isomorphisms at the indices. -/
def isoMk {ψ ψ' : R.Cocone F E} (e : ∀ j, ψ.app j ≅ ψ'.app j)
    (h : ∀ {i j : J} (a : (R.obj i).1 ⟶ (R.obj j).1) (w : a ≫ R.incl j = R.incl i),
      (e i).hom ≫ (ψ'.iso a w).hom =
        (ψ.iso a w).hom ≫ Functor.whiskerLeft ((F.map (R.obj i) (R.obj j)).obj ⟨a⟩) (e j).hom) :
    ψ ≅ ψ' where
  hom := ⟨fun j => (e j).hom, h⟩
  inv := ⟨fun j => (e j).inv, fun {i j} a w => by
    rw [Iso.inv_comp_eq, reassoc_of% (h a w), ← Functor.whiskerLeft_comp, Iso.hom_inv_id,
      Functor.whiskerLeft_id', Category.comp_id]⟩
  hom_inv_id := hom_ext fun j => (e j).hom_inv_id
  inv_hom_id := hom_ext fun j => (e j).inv_hom_id

/-- The map of representatives of a factorisation. -/
def repHom (R : Representatives P M J) {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M)
    (f : D.1 ⟶ M) (w : a ≫ f' = f) : (R.obj (R.rep D f)).1 ⟶ (R.obj (R.rep D' f')).1 :=
  (R.exists_repHom a f' f w).choose

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem repHom_incl (R : Representatives P M J) {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1)
    (f' : D'.1 ⟶ M) (f : D.1 ⟶ M) (w : a ≫ f' = f) :
    repHom R a f' f w ≫ R.incl (R.rep D' f') = R.incl (R.rep D f) :=
  (R.exists_repHom a f' f w).choose_spec.2

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem toRep_repHom (R : Representatives P M J) {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1)
    (f' : D'.1 ⟶ M) (f : D.1 ⟶ M) (w : a ≫ f' = f) :
    R.toRep D f ≫ repHom R a f' f w = a ≫ R.toRep D' f' :=
  (R.exists_repHom a f' f w).choose_spec.1

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem repHom_comp (R : Representatives P M J) {D D' D'' : {D : C // P D}} (a : D.1 ⟶ D'.1)
    (b : D'.1 ⟶ D''.1) (c : D.1 ⟶ D''.1) (f'' : D''.1 ⟶ M) (f' : D'.1 ⟶ M)
    (f : D.1 ⟶ M) (h : a ≫ f' = f) (h' : b ≫ f'' = f') (h'' : c ≫ f'' = f) :
    repHom R a f' f h ≫ repHom R b f'' f' h' = repHom R c f'' f h'' :=
  (R.mono _).right_cancellation _ _ (by
    rw [Category.assoc, repHom_incl, repHom_incl, repHom_incl])

/-- The comparison of the extended cocone at a factorisation. -/
def extendCell (ψ : R.Cocone F E) {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M)
    (f : D.1 ⟶ M) (w : a ≫ f' = f) :
    (F.map D _).obj ⟨(R.toRep D f)⟩ ⋙ ψ.app (R.rep D f) ≅
      (F.map D D').obj ⟨a⟩ ⋙ (F.map D' _).obj ⟨(R.toRep D' f')⟩ ⋙ ψ.app (R.rep D' f') :=
  Functor.isoWhiskerLeft _ (ψ.iso (repHom R a f' f w) (repHom_incl R a f' f w)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((F.mapComp (R.toRep D f) (repHom R a f' f w)
      (a ≫ (R.toRep D' f')) (toRep_repHom R a f' f w)).symm ≪≫
      F.mapComp a (R.toRep D' f') (a ≫ (R.toRep D' f')) rfl) (ψ.app _) ≪≫
    Functor.associator _ _ _

theorem extendCell_app (ψ : R.Cocone F E) {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1)
    (f' : D'.1 ⟶ M) (f : D.1 ⟶ M) (w : a ≫ f' = f) (x : F.obj D) :
    (extendCell ψ a f' f w).hom.app x =
      (ψ.iso (repHom R a f' f w) (repHom_incl R a f' f w)).hom.app
          (((F.map D _).obj ⟨(R.toRep D f)⟩).obj x) ≫
        (ψ.app _).map ((F.mapComp (R.toRep D f) (repHom R a f' f w)
            (a ≫ (R.toRep D' f')) (toRep_repHom R a f' f w)).inv.app x ≫
          (F.mapComp a (R.toRep D' f') (a ≫ (R.toRep D' f')) rfl).hom.app x) := by
  simp [extendCell]

/-- The cocone on all objects over `M` that a cocone on the family gives. -/
def extend (ψ : R.Cocone F E) : F.SliceCocone M E where
  leg D f := (F.map D _).obj ⟨(R.toRep D f)⟩ ⋙ ψ.app (R.rep D f)
  cell a f' f w := extendCell ψ a f' f w
  cell_comp {D D' D''} a b c f'' f' f hc h' h h'' x := by
    simp only [extendCell_app, Category.assoc, Functor.comp_map]
    erw [(ψ.iso (repHom R b f'' f' h') (repHom_incl R b f'' f' h')).hom.naturality_assoc]
    rw [ψ.iso_comp_assoc (repHom R a f' f h) (repHom R b f'' f' h') (repHom R c f'' f h'')
      (repHom_comp R a b c f'' f' f h h' h'') (repHom_incl R a f' f h) (repHom_incl R b f'' f' h')
      (repHom_incl R c f'' f h'')]
    simp only [Functor.comp_map, ← Functor.map_comp]
    congr 1
    apply (ψ.app _).congr_map
    let t := (R.toRep D f)
    let t' := (R.toRep D' f')
    let t'' := (R.toRep D'' f'')
    let p := repHom R a f' f h
    let q := repHom R b f'' f' h'
    let r := repHom R c f'' f h''
    let n := a ≫ t'
    let k := b ≫ t''
    let e := c ≫ t''
    have hpq : p ≫ q = r := repHom_comp R a b c f'' f' f h h' h''
    have hq : t' ≫ q = k := toRep_repHom R b f'' f' h'
    have hp : t ≫ p = n := toRep_repHom R a f' f h
    have hr : t ≫ r = e := toRep_repHom R c f'' f h''
    have hnq : n ≫ q = e := by rw [← hp, Category.assoc, hpq, hr]
    have hak : a ≫ k = e := by simp [k, e, ← hc]
    have A1 := F.mapComp_assoc t p q n r e hp hpq hnq hr x
    have A2 := F.mapComp_assoc a t' q n k e rfl hq hnq hak x
    have A3 := F.mapComp_assoc a b t'' c k e hc rfl rfl hak x
    rw [← cancel_epi ((F.mapComp t r e hr).hom.app x)]
    simp only [Functor.map_comp, Category.assoc]
    rw [← reassoc_of% A1, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id]
    erw [Category.id_comp]
    rw [reassoc_of% A2, Iso.hom_inv_id_app_assoc]
    exact A3.symm.trans ((Iso.hom_inv_id_app_assoc (F.mapComp t r e hr) x _).symm)

end Cocone

variable (R F E)

/-- The restriction of a cocone to the family. -/
def restriction : F.SliceCocone M E ⥤ R.Cocone F E where
  obj G :=
    { app := fun j => G.leg (R.obj j) (R.incl j)
      iso := fun a w => G.cell a _ _ w
      iso_comp := fun a b c hc ha hb hc' x => G.cell_comp a b c _ _ _ hc hb ha hc' x }
  map m := ⟨fun j => m.app (R.obj j) (R.incl j), fun a w => m.comm a _ _ w⟩

instance : (R.restriction F E).Faithful where
  map_injective {G G' m m'} h := by
    refine SliceCocone.hom_ext fun D f => ?_
    have h' : m.app _ (R.incl (R.rep D f)) = m'.app _ (R.incl (R.rep D f)) :=
      congrArg (fun n : Cocone.Hom ((R.restriction F E).obj G) ((R.restriction F E).obj G') =>
        n.app (R.rep D f)) h
    rw [← cancel_mono (G'.cell (R.toRep D f) _ f (R.toRep_incl D f)).hom, m.comm, m'.comm, h']

instance : (R.restriction F E).Full where
  map_surjective {G G'} n := by
    let n' : ∀ j, G.leg (R.obj j) (R.incl j) ⟶ G'.leg (R.obj j) (R.incl j) := n.app
    have hn' : ∀ {i j : J} (a : (R.obj i).1 ⟶ (R.obj j).1) (w : a ≫ R.incl j = R.incl i),
        n' i ≫ (G'.cell a _ _ w).hom = (G.cell a _ _ w).hom ≫
          Functor.whiskerLeft ((F.map (R.obj i) (R.obj j)).obj ⟨a⟩) (n' j) := fun a w => n.comm a w
    refine ⟨⟨fun D f => (G.cell (R.toRep D f) _ f (R.toRep_incl D f)).hom ≫
      Functor.whiskerLeft _ (n' (R.rep D f)) ≫
        (G'.cell (R.toRep D f) _ f (R.toRep_incl D f)).inv,
      fun {D D'} a f' f w => ?_⟩, ?_⟩
    · ext x
      let t := (R.toRep D f)
      let t' := (R.toRep D' f')
      let p := Cocone.repHom R a f' f w
      have hp : t ≫ p = a ≫ t' := Cocone.toRep_repHom R a _ _ w
      have hc : (a ≫ t') ≫ R.incl (R.rep D' f') = f := by
        rw [Category.assoc, R.toRep_incl, w]
      have hi := Cocone.repHom_incl R a f' f w
      have hn := NatTrans.congr_app (hn' p hi) (((F.map D _).obj ⟨t⟩).obj x)
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hn
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc]
      rw [← cancel_mono ((G'.cell t' _ f' (R.toRep_incl D' f')).hom.app
        (((F.map D D').obj ⟨a⟩).obj x))]
      simp only [Category.assoc, t', Iso.inv_hom_id_app]
      erw [Category.comp_id]
      rw [G'.cell_comp a (R.toRep D' f') _ _ f' f rfl (R.toRep_incl D' f') w hc x,
        G.cell_comp_assoc a (R.toRep D' f') _ _ f' f rfl (R.toRep_incl D' f') w hc x]
      have key : (G'.cell t _ f (R.toRep_incl D f)).inv.app x ≫
          (G'.cell (a ≫ t') _ f hc).hom.app x =
          (G'.cell p _ _ hi).hom.app (((F.map D _).obj ⟨t⟩).obj x) ≫
            (G'.leg _ (R.incl (R.rep D' f'))).map ((F.mapComp t p _ hp).inv.app x) := by
        rw [← cancel_epi ((G'.cell t _ f (R.toRep_incl D f)).hom.app x), Iso.hom_inv_id_app_assoc,
          G'.cell_comp_assoc t p (a ≫ t') _ _ f hp hi (R.toRep_incl D f) hc x,
          ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
      rw [reassoc_of% key, ← Functor.map_comp]
      erw [reassoc_of% hn]
      erw [(G.cell_comp_assoc t p (a ≫ t') _ _ f hp hi (R.toRep_incl D f) hc x)]
      congr 1
      erw [← (n' (R.rep D' f')).naturality]
      simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc]
      rfl
    · refine Cocone.hom_ext fun j => ?_
      have h := hn' (R.toRep (R.obj j) (R.incl j)) (R.toRep_incl _ _)
      change _ ≫ _ ≫ _ = n' j
      rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

instance : (R.restriction F E).EssSurj where
  mem_essImage ψ := by
    have hm := R.mono
    refine ⟨ψ.extend, ⟨Cocone.isoMk
      (fun j => (ψ.iso (R.toRep (R.obj j) (R.incl j)) (R.toRep_incl _ _)).symm)
      fun {i j} a w => ?_⟩⟩
    let t := (R.toRep (R.obj i) (R.incl i))
    let t' := (R.toRep (R.obj j) (R.incl j))
    let p := Cocone.repHom R a (R.incl j) (R.incl i) w
    have hp : t ≫ p = a ≫ t' := Cocone.toRep_repHom R a _ _ w
    have hc : (a ≫ t') ≫ R.incl (R.rep (R.obj j) (R.incl j)) = R.incl i := by
      rw [Category.assoc, R.toRep_incl, w]
    ext x
    simp only [restriction, Cocone.extend, NatTrans.comp_app, Functor.whiskerLeft_app,
      Iso.symm_hom]
    rw [← cancel_epi ((ψ.iso t (R.toRep_incl _ _)).hom.app x), Iso.hom_inv_id_app_assoc,
      Cocone.extendCell_app]
    simp only [Category.assoc]
    rw [ψ.iso_comp_assoc t p (a ≫ t') hp (R.toRep_incl _ _)
      (Cocone.repHom_incl R a _ _ w) hc, ← Functor.map_comp_assoc,
      Iso.hom_inv_id_app_assoc, ← ψ.iso_comp_assoc a t' (a ≫ t') rfl w (R.toRep_incl _ _) hc x,
      Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm

instance : (R.restriction F E).IsEquivalence where

end Representatives

end FactorizationHomology.Bridge.DiskFunctor

end
