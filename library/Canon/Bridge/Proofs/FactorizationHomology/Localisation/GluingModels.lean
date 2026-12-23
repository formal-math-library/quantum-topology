/-
Local cocones from models over a fixed object, glued on their overlaps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceTransport
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Transport

/-!
# Local cocones from models

Let objects over `M`, indexed by an ordered set, come with functors out of their values, let each
two of them have an overlap on which the two composites are identified, and let the identifications
compose on triple overlaps.  The functors then give cocones with actions of paths on the maps to
`M` that factor through the models, compared on the common maps.

## Main definitions

* `FactorizationHomology.Bridge.orderIso`: isomorphisms of increasing pairs, for all pairs.
* `DiskFunctor.GluingModels`: the models and their overlaps.
* `DiskFunctor.GluingModels.localCocones`: the local cocones, on the objects of a class.
-/

open CategoryTheory Topology

noncomputable section

namespace FactorizationHomology.Bridge

section Order

universe v u

variable {ι : Type*} [LinearOrder ι] {A : Type u} [Category.{v} A] (X : ι → A)
  (c : ∀ i j, i < j → (X i ≅ X j))

/-- Isomorphisms given for increasing pairs, for all pairs. -/
def orderIso (i j : ι) : X i ≅ X j :=
  if h : i < j then c i j h else if h' : j < i then (c j i h').symm
  else eqToIso (congrArg X (le_antisymm (not_lt.1 h') (not_lt.1 h)))

theorem orderIso_of_lt {i j : ι} (h : i < j) : orderIso X c i j = c i j h :=
  dif_pos h

theorem orderIso_of_gt {i j : ι} (h : j < i) : orderIso X c i j = (c j i h).symm := by
  rw [orderIso, dif_neg h.not_gt, dif_pos h]

theorem orderIso_self (i : ι) : orderIso X c i i = Iso.refl _ := by
  rw [orderIso, dif_neg (lt_irrefl i), dif_neg (lt_irrefl i), eqToIso_refl]

/-- They compose as soon as the increasing ones do. -/
theorem orderIso_trans (hc : ∀ i j k (h : i < j) (h' : j < k),
    c i j h ≪≫ c j k h' = c i k (h.trans h')) (i j k : ι) :
    orderIso X c i j ≪≫ orderIso X c j k = orderIso X c i k := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rcases lt_trichotomy j k with hjk | rfl | hjk
    · rw [orderIso_of_lt X c hij, orderIso_of_lt X c hjk, orderIso_of_lt X c (hij.trans hjk),
        hc]
    · rw [orderIso_self, Iso.trans_refl]
    · rcases lt_trichotomy i k with hik | rfl | hik
      · rw [orderIso_of_lt X c hij, orderIso_of_gt X c hjk, orderIso_of_lt X c hik,
          ← hc i k j hik hjk, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
      · rw [orderIso_of_lt X c hij, orderIso_of_gt X c hjk, orderIso_self, Iso.self_symm_id]
      · rw [orderIso_of_lt X c hij, orderIso_of_gt X c hjk, orderIso_of_gt X c hik,
          ← hc k i j hik hij, Iso.trans_symm, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  · rw [orderIso_self, Iso.refl_trans]
  · rcases lt_trichotomy j k with hjk | rfl | hjk
    · rcases lt_trichotomy i k with hik | rfl | hik
      · rw [orderIso_of_gt X c hij, orderIso_of_lt X c hjk, orderIso_of_lt X c hik,
          ← hc j i k hij hik, ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
      · rw [orderIso_of_gt X c hij, orderIso_of_lt X c hjk, orderIso_self, Iso.symm_self_id]
      · rw [orderIso_of_gt X c hij, orderIso_of_lt X c hjk, orderIso_of_gt X c hik,
          ← hc j k i hjk hik, Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
    · rw [orderIso_self, Iso.trans_refl]
    · rw [orderIso_of_gt X c hij, orderIso_of_gt X c hjk, orderIso_of_gt X c (hjk.trans hij),
        ← hc k j i hjk hij, Iso.trans_symm]

/-- They are natural as soon as the increasing ones are. -/
theorem orderIso_natural {B : Type*} [Category B] (G : A ⥤ B) (Y : ι → B)
    (d : ∀ i j, i < j → (Y i ≅ Y j)) (η : ∀ i, Y i ⟶ G.obj (X i))
    (h : ∀ i j (hij : i < j), (d i j hij).hom ≫ η j = η i ≫ G.map (c i j hij).hom) (i j : ι) :
    (orderIso Y d i j).hom ≫ η j = η i ≫ G.map (orderIso X c i j).hom := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [orderIso_of_lt X c hij, orderIso_of_lt Y d hij, h]
  · rw [orderIso_self, orderIso_self]
    simp
  · rw [orderIso_of_gt X c hij, orderIso_of_gt Y d hij, Iso.symm_hom, Iso.symm_hom,
      Iso.inv_comp_eq, reassoc_of% (h j i hij), ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

end Order

namespace DiskFunctor

universe wι vE uE w vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor.{w, w + 1} hC P)
  (P₀ : C → Prop) (h₀ : ∀ X, P₀ X → P X) (M : C) (E : Type uE) [Category.{vE} E]

variable {F} {E} in
/-- An identification on an overlap, pulled back along a map to it. -/
def glueAt {D N I J : {X : C // P X}} {s : N.1 ⟶ I.1} {t : N.1 ⟶ J.1} {Φ : F.obj I ⥤ E}
    {Ψ : F.obj J ⥤ E} (θ : (F.map N I).obj ⟨s⟩ ⋙ Φ ≅ (F.map N J).obj ⟨t⟩ ⋙ Ψ)
    (c : D.1 ⟶ N.1) (a : D.1 ⟶ I.1) (b : D.1 ⟶ J.1) (ha : c ≫ s = a) (hb : c ≫ t = b) :
    (F.map D I).obj ⟨a⟩ ⋙ Φ ≅ (F.map D J).obj ⟨b⟩ ⋙ Ψ :=
  NatIso.ofComponents (fun x => Φ.mapIso ((F.mapComp c s a ha).app x) ≪≫
      θ.app (((F.map D N).obj ⟨c⟩).obj x) ≪≫ Ψ.mapIso ((F.mapComp c t b hb).app x).symm)
    fun {x y} g => by
      have h₁ := (F.mapComp c s a ha).hom.naturality g
      have h₂ := θ.hom.naturality (((F.map D N).obj ⟨c⟩).map g)
      have h₃ := (F.mapComp c t b hb).inv.naturality g
      simp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂ h₃
      simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
        Iso.app_inv, Category.assoc, Functor.comp_obj]
      rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, reassoc_of% h₂,
        ← Functor.map_comp, ← Functor.map_comp, h₃]

/-- Models over `M` with functors out of their values, glued on the overlaps of each two. -/
structure GluingModels (ι : Type wι) [LinearOrder ι] where
  /-- The models. -/
  one : ι → {X : C // P X}
  /-- Their maps to `M`. -/
  incl : ∀ i, (one i).1 ⟶ M
  isEmbedding_one : ∀ (D : {X : C // P₀ X}) i,
    IsEmbedding fun a : D.1 ⟶ (one i).1 => a ≫ incl i
  /-- The functors out of their values. -/
  leg : ∀ i, F.obj (one i) ⥤ E
  /-- The overlaps. -/
  two : ∀ i j : ι, i < j → {X : C // P X}
  /-- The map of an overlap to the first model. -/
  fst : ∀ (i j : ι) (h : i < j), (two i j h).1 ⟶ (one i).1
  /-- The map of an overlap to the second model. -/
  snd : ∀ (i j : ι) (h : i < j), (two i j h).1 ⟶ (one j).1
  square : ∀ (i j : ι) (h : i < j), fst i j h ≫ incl i = snd i j h ≫ incl j
  isEmbedding_two : ∀ (D : {X : C // P₀ X}) (i j : ι) (h : i < j),
    IsEmbedding fun a : D.1 ⟶ (two i j h).1 => a ≫ fst i j h ≫ incl i
  exists_two : ∀ (D : {X : C // P₀ X}) (i j : ι) (h : i < j) (a : D.1 ⟶ (one i).1)
    (b : D.1 ⟶ (one j).1), a ≫ incl i = b ≫ incl j → ∃ c, c ≫ fst i j h ≫ incl i = a ≫ incl i
  /-- The identification on an overlap. -/
  glue : ∀ (i j : ι) (h : i < j), (F.map (two i j h) (one i)).obj ⟨fst i j h⟩ ⋙ leg i ≅
    (F.map (two i j h) (one j)).obj ⟨snd i j h⟩ ⋙ leg j
  exists_glue_comp : ∀ (i j k : ι) (h : i < j) (h' : j < k),
    ∃ (N : {X : C // P X}) (u : N.1 ⟶ (two i j h).1) (v : N.1 ⟶ (two j k h').1)
      (z : N.1 ⟶ (two i k (h.trans h')).1) (a : N.1 ⟶ (one i).1) (b : N.1 ⟶ (one j).1)
      (c : N.1 ⟶ (one k).1) (ha : u ≫ fst i j h = a) (hb : u ≫ snd i j h = b)
      (hb' : v ≫ fst j k h' = b) (hc : v ≫ snd j k h' = c)
      (ha' : z ≫ fst i k _ = a) (hc' : z ≫ snd i k _ = c),
      (∀ (D : {X : C // P₀ X}) (f : D.1 ⟶ M), (∃ d, d ≫ incl i = f) → (∃ d, d ≫ incl j = f) →
        (∃ d, d ≫ incl k = f) → ∃ d : D.1 ⟶ N.1, d ≫ a ≫ incl i = f) ∧
      glueAt (glue i j h) u a b ha hb ≪≫ glueAt (glue j k h') v b c hb' hc =
        glueAt (glue i k (h.trans h')) z a c ha' hc'

variable {F P₀ h₀ M E}

/-- An identification pulled back in two steps. -/
theorem glueAt_comp {D D' N I J : {X : C // P X}} {s : N.1 ⟶ I.1} {t : N.1 ⟶ J.1}
    {Φ : F.obj I ⥤ E} {Ψ : F.obj J ⥤ E}
    (θ : (F.map N I).obj ⟨s⟩ ⋙ Φ ≅ (F.map N J).obj ⟨t⟩ ⋙ Ψ) (d : D.1 ⟶ D'.1)
    (c' : D'.1 ⟶ N.1) (c : D.1 ⟶ N.1) (hc : d ≫ c' = c) (a' : D'.1 ⟶ I.1) (b' : D'.1 ⟶ J.1)
    (a : D.1 ⟶ I.1) (b : D.1 ⟶ J.1) (ha' : c' ≫ s = a') (hb' : c' ≫ t = b') (ha : c ≫ s = a)
    (hb : c ≫ t = b) (va : d ≫ a' = a) (vb : d ≫ b' = b) (x : F.obj D) :
    (glueAt θ c a b ha hb).hom.app x ≫ Ψ.map ((F.mapComp d b' b vb).hom.app x) =
      Φ.map ((F.mapComp d a' a va).hom.app x) ≫
        (glueAt θ c' a' b' ha' hb').hom.app (((F.map D D').obj ⟨d⟩).obj x) := by
  have h₁ := congrArg Φ.map (F.mapComp_assoc d c' s c a' a hc ha' ha va x)
  have h₂ := θ.hom.naturality ((F.mapComp d c' c hc).hom.app x)
  have h₃ := congrArg Ψ.map (F.mapComp_assoc d c' t c b' b hc hb' hb vb x)
  simp only [Functor.map_comp, Functor.comp_map] at h₁ h₂ h₃
  simp only [glueAt, NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.symm_hom, Iso.app_inv, Category.assoc, Functor.comp_obj]
  rw [← reassoc_of% h₁, reassoc_of% h₂]
  congr 2
  rw [← cancel_epi (Ψ.map ((F.mapComp c t b hb).hom.app x)), ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% h₃,
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id]

/-- An identification pulled back along isotopic maps. -/
theorem glueAt_move {D N I J : {X : C // P X}} {s : N.1 ⟶ I.1} {t : N.1 ⟶ J.1}
    {Φ : F.obj I ⥤ E} {Ψ : F.obj J ⥤ E}
    (θ : (F.map N I).obj ⟨s⟩ ⋙ Φ ≅ (F.map N J).obj ⟨t⟩ ⋙ Ψ) {c c' : D.1 ⟶ N.1}
    (γ : Path c c') {a a' : D.1 ⟶ I.1} {b b' : D.1 ⟶ J.1} (ha : c ≫ s = a) (hb : c ≫ t = b)
    (ha' : c' ≫ s = a') (hb' : c' ≫ t = b') (x : F.obj D) :
    Φ.map (((F.map D I).map (X := ⟨a⟩) (Y := ⟨a'⟩)
        (Path.Homotopic.Quotient.mk (pathPostcomp hC γ s ha ha'))).app x) ≫
        (glueAt θ c' a' b' ha' hb').hom.app x =
      (glueAt θ c a b ha hb).hom.app x ≫ Ψ.map (((F.map D J).map (X := ⟨b⟩) (Y := ⟨b'⟩)
        (Path.Homotopic.Quotient.mk (pathPostcomp hC γ t hb hb'))).app x) := by
  have h₁ := congrArg Φ.map (F.mapComp_left γ s ha ha' x)
  have h₂ := θ.hom.naturality
    (((F.map D N).map (X := ⟨c⟩) (Y := ⟨c'⟩) (Path.Homotopic.Quotient.mk γ)).app x)
  have h₃ := congrArg Ψ.map (F.mapComp_left γ t hb hb' x)
  simp only [Functor.map_comp, Functor.comp_map] at h₁ h₂ h₃
  simp only [glueAt, NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.symm_hom, Iso.app_inv, Category.assoc, Functor.comp_obj]
  rw [reassoc_of% h₁, reassoc_of% h₂]
  congr 2
  rw [← cancel_epi (Ψ.map ((F.mapComp c t b hb).hom.app x)), ← reassoc_of% h₃,
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]

namespace GluingModels

variable {ι : Type wι} [LinearOrder ι] (G : F.GluingModels P₀ M E ι)

/-- The maps that factor through a model. -/
def mem (D : {X : C // P₀ X}) (i : ι) : Set (D.1 ⟶ M) :=
  Set.range fun a : D.1 ⟶ (G.one i).1 => a ≫ G.incl i

theorem comp_mem {D D' : {X : C // P₀ X}} (a : D.1 ⟶ D'.1) {i : ι} {f' : D'.1 ⟶ M}
    (h : f' ∈ G.mem D' i) : a ≫ f' ∈ G.mem D i := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨a ≫ b, Category.assoc _ _ _⟩

/-- The factorisation through a model. -/
def lift {D : {X : C // P₀ X}} {i : ι} (f : G.mem D i) : D.1 ⟶ (G.one i).1 :=
  f.2.choose

theorem lift_comp {D : {X : C // P₀ X}} {i : ι} (f : G.mem D i) : G.lift f ≫ G.incl i = f.1 :=
  f.2.choose_spec

theorem continuous_lift (D : {X : C // P₀ X}) (i : ι) :
    Continuous (G.lift (D := D) (i := i)) := by
  refine (G.isEmbedding_one D i).continuous_iff.2 ?_
  exact continuous_subtype_val.congr fun f => (G.lift_comp f).symm

theorem lift_eq {D : {X : C // P₀ X}} {i : ι} (f : G.mem D i) {a : D.1 ⟶ (G.one i).1}
    (ha : a ≫ G.incl i = f.1) : G.lift f = a :=
  (G.isEmbedding_one D i).injective ((G.lift_comp f).trans ha.symm)

theorem lift_precomp {D D' : {X : C // P₀ X}} (a : D.1 ⟶ D'.1) {i : ι} (f' : G.mem D' i)
    (f : G.mem D i) (w : a ≫ f'.1 = f.1) : a ≫ G.lift f' = G.lift f :=
  (G.lift_eq f (by rw [Category.assoc, G.lift_comp, w])).symm

theorem exists_common {D : {X : C // P₀ X}} {i j : ι} (h : i < j) {f : D.1 ⟶ M}
    (hi : f ∈ G.mem D i) (hj : f ∈ G.mem D j) :
    ∃ c : D.1 ⟶ (G.two i j h).1, c ≫ G.fst i j h ≫ G.incl i = f := by
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨b, hb⟩ := hj
  exact G.exists_two D i j h a b hb.symm

/-- The factorisation of a common map through the overlap. -/
def common {D : {X : C // P₀ X}} {i j : ι} (h : i < j) {f : D.1 ⟶ M} (hi : f ∈ G.mem D i)
    (hj : f ∈ G.mem D j) : D.1 ⟶ (G.two i j h).1 :=
  (G.exists_common h hi hj).choose

theorem common_comp {D : {X : C // P₀ X}} {i j : ι} (h : i < j) {f : D.1 ⟶ M}
    (hi : f ∈ G.mem D i) (hj : f ∈ G.mem D j) :
    G.common h hi hj ≫ G.fst i j h ≫ G.incl i = f :=
  (G.exists_common h hi hj).choose_spec

theorem common_fst {D : {X : C // P₀ X}} {i j : ι} (h : i < j) {f : D.1 ⟶ M}
    (hi : f ∈ G.mem D i) (hj : f ∈ G.mem D j) :
    G.common h hi hj ≫ G.fst i j h = G.lift ⟨f, hi⟩ :=
  (G.lift_eq ⟨f, hi⟩ ((Category.assoc _ _ _).trans (G.common_comp h hi hj))).symm

theorem common_snd {D : {X : C // P₀ X}} {i j : ι} (h : i < j) {f : D.1 ⟶ M}
    (hi : f ∈ G.mem D i) (hj : f ∈ G.mem D j) :
    G.common h hi hj ≫ G.snd i j h = G.lift ⟨f, hj⟩ :=
  (G.lift_eq ⟨f, hj⟩ (by rw [Category.assoc, ← G.square, G.common_comp])).symm

theorem common_eq {D : {X : C // P₀ X}} {i j : ι} (h : i < j) {f : D.1 ⟶ M}
    (hi : f ∈ G.mem D i) (hj : f ∈ G.mem D j) {c : D.1 ⟶ (G.two i j h).1}
    (hc : c ≫ G.fst i j h = G.lift ⟨f, hi⟩) : G.common h hi hj = c :=
  (G.isEmbedding_two D i j h).injective ((G.common_comp h hi hj).trans
    ((G.lift_comp ⟨f, hi⟩).symm.trans
      ((congrArg (fun a => a ≫ G.incl i) hc.symm).trans (Category.assoc _ _ _))))

variable (h₀) in
/-- The cocone on the maps through a model, with its action of paths. -/
abbrev sys (D : {X : C // P₀ X}) (i : ι) :
    FundamentalGroupoid (G.mem D i) ⥤ (F.obj ⟨D.1, h₀ D.1 D.2⟩ ⥤ E) :=
  FundamentalGroupoid.map ⟨G.lift, G.continuous_lift D i⟩ ⋙
    F.map ⟨D.1, h₀ D.1 D.2⟩ (G.one i) ⋙ (Functor.whiskeringRight _ _ E).obj (G.leg i)

variable (h₀) in
/-- The comparison of two models at a common map, the first index the smaller one. -/
def compareLt {D : {X : C // P₀ X}} {i j : ι} (h : i < j) {f : D.1 ⟶ M} (hi : f ∈ G.mem D i)
    (hj : f ∈ G.mem D j) :
    (G.sys h₀ D i).obj ⟨⟨f, hi⟩⟩ ≅ (G.sys h₀ D j).obj ⟨⟨f, hj⟩⟩ :=
  glueAt (G.glue i j h) (G.common h hi hj) _ _ (G.common_fst h hi hj) (G.common_snd h hi hj)

theorem compareLt_trans {D : {X : C // P₀ X}} {i j k : ι} (h : i < j) (h' : j < k)
    {f : D.1 ⟶ M} (hi : f ∈ G.mem D i) (hj : f ∈ G.mem D j) (hk : f ∈ G.mem D k) :
    G.compareLt h₀ h hi hj ≪≫ G.compareLt h₀ h' hj hk =
      G.compareLt h₀ (h.trans h') hi hk := by
  obtain ⟨N, u, v, z, a, b, c, ha, hb, hb', hc, ha', hc', hlift, hglue⟩ :=
    G.exists_glue_comp i j k h h'
  obtain ⟨d, hd⟩ := hlift D f hi hj hk
  have da : d ≫ a = G.lift ⟨f, hi⟩ := (G.lift_eq ⟨f, hi⟩ (by rw [Category.assoc, hd])).symm
  have db : d ≫ b = G.lift ⟨f, hj⟩ := (G.lift_eq ⟨f, hj⟩ (by
    rw [Category.assoc, ← hb, Category.assoc, ← G.square, ← Category.assoc u, ha, hd])).symm
  have dc : d ≫ c = G.lift ⟨f, hk⟩ := (G.lift_eq ⟨f, hk⟩ (by
    rw [Category.assoc, ← hc', Category.assoc, ← G.square, ← Category.assoc z, ha', hd])).symm
  have du : d ≫ u = G.common h hi hj :=
    (G.common_eq h hi hj (by rw [Category.assoc, ha, da])).symm
  have dv : d ≫ v = G.common h' hj hk :=
    (G.common_eq h' hj hk (by rw [Category.assoc, hb', db])).symm
  have dz : d ≫ z = G.common (h.trans h') hi hk :=
    (G.common_eq _ hi hk (by rw [Category.assoc, ha', da])).symm
  refine Iso.ext (NatTrans.ext (funext fun x => ?_))
  have h₁ := glueAt_comp (G.glue i j h) d u _ du a b _ _ ha hb (G.common_fst h hi hj)
    (G.common_snd h hi hj) da db (D := ⟨D.1, h₀ D.1 D.2⟩) x
  have h₂ := glueAt_comp (G.glue j k h') d v _ dv b c _ _ hb' hc (G.common_fst h' hj hk)
    (G.common_snd h' hj hk) db dc (D := ⟨D.1, h₀ D.1 D.2⟩) x
  have h₃ := glueAt_comp (G.glue i k (h.trans h')) d z _ dz a c _ _ ha' hc'
    (G.common_fst _ hi hk) (G.common_snd _ hi hk) da dc (D := ⟨D.1, h₀ D.1 D.2⟩) x
  rw [← hglue, Iso.trans_hom, NatTrans.comp_app, ← reassoc_of% h₁, ← h₂, ← Category.assoc] at h₃
  exact ((cancel_mono _).1 h₃).symm

theorem compareLt_natural {D D' : {X : C // P₀ X}} (a : D.1 ⟶ D'.1) {i j : ι} (h : i < j)
    {f' : D'.1 ⟶ M} (hi' : f' ∈ G.mem D' i) (hj' : f' ∈ G.mem D' j) {f : D.1 ⟶ M}
    (hi : f ∈ G.mem D i) (hj : f ∈ G.mem D j) (w : a ≫ f' = f)
    (x : F.obj ⟨D.1, h₀ D.1 D.2⟩) :
    (G.compareLt h₀ h hi hj).hom.app x ≫ (G.leg j).map
        ((F.mapComp (D' := ⟨D'.1, h₀ D'.1 D'.2⟩) a (G.lift ⟨f', hj'⟩) (G.lift ⟨f, hj⟩)
          (G.lift_precomp a ⟨f', hj'⟩ ⟨f, hj⟩ w)).hom.app x) =
      (G.leg i).map ((F.mapComp (D' := ⟨D'.1, h₀ D'.1 D'.2⟩) a (G.lift ⟨f', hi'⟩)
          (G.lift ⟨f, hi⟩) (G.lift_precomp a ⟨f', hi'⟩ ⟨f, hi⟩ w)).hom.app x) ≫
        (G.compareLt h₀ h hi' hj').hom.app
          (((F.map ⟨D.1, h₀ D.1 D.2⟩ ⟨D'.1, h₀ D'.1 D'.2⟩).obj ⟨a⟩).obj x) :=
  glueAt_comp (D := ⟨D.1, h₀ D.1 D.2⟩) (D' := ⟨D'.1, h₀ D'.1 D'.2⟩) (G.glue i j h) a
    (G.common h hi' hj') (G.common h hi hj)
    (G.common_eq h hi hj (by
      rw [Category.assoc, G.common_fst, G.lift_precomp a ⟨f', hi'⟩ ⟨f, hi⟩ w])).symm
    (G.lift ⟨f', hi'⟩) (G.lift ⟨f', hj'⟩) (G.lift ⟨f, hi⟩) (G.lift ⟨f, hj⟩)
    (G.common_fst h hi' hj') (G.common_snd h hi' hj') (G.common_fst h hi hj)
    (G.common_snd h hi hj) (G.lift_precomp a ⟨f', hi'⟩ ⟨f, hi⟩ w)
    (G.lift_precomp a ⟨f', hj'⟩ ⟨f, hj⟩ w) x

variable (hId : ∀ X Y : C, Continuous fun f : X ⟶ Y => (𝟭 C).map f)

/-- The deformable sieve of the maps that factor through the models. -/
abbrev sieve (cover : ∀ D, DeformationCover (G.mem D)) : SieveCover P₀ M ι :=
  ⟨G.mem, G.comp_mem, cover⟩

variable (h₀) in
/-- The comparison of the models at a common map. -/
def compareAll {D : {X : C // P₀ X}} (f : D.1 ⟶ M) (i j : {i : ι // f ∈ G.mem D i}) :
    (G.sys h₀ D i.1).obj ⟨⟨f, i.2⟩⟩ ≅ (G.sys h₀ D j.1).obj ⟨⟨f, j.2⟩⟩ :=
  orderIso (fun l : {i : ι // f ∈ G.mem D i} => (G.sys h₀ D l.1).obj ⟨⟨f, l.2⟩⟩)
    (fun i j h => G.compareLt h₀ h i.2 j.2) i j

theorem compareAll_trans {D : {X : C // P₀ X}} (f : D.1 ⟶ M)
    (a b c : {i : ι // f ∈ G.mem D i}) :
    G.compareAll h₀ f a b ≪≫ G.compareAll h₀ f b c = G.compareAll h₀ f a c :=
  orderIso_trans (fun l : {i : ι // f ∈ G.mem D i} => (G.sys h₀ D l.1).obj ⟨⟨f, l.2⟩⟩) _
    (fun a b c h h' => G.compareLt_trans h h' a.2 b.2 c.2) a b c

theorem compareAll_natural {D : {X : C // P₀ X}} {f g : D.1 ⟶ M} (γ : Path f g) {i j : ι}
    (hi : f ∈ G.mem D i) (hi' : g ∈ G.mem D i) (hγi : ∀ t, γ t ∈ G.mem D i)
    (hj : f ∈ G.mem D j) (hj' : g ∈ G.mem D j) (hγj : ∀ t, γ t ∈ G.mem D j) :
    (G.sys h₀ D i).map (Path.Homotopic.Quotient.mk (pathInside γ hi hi' hγi)) ≫
        (G.compareAll h₀ g ⟨i, hi'⟩ ⟨j, hj'⟩).hom =
      (G.compareAll h₀ f ⟨i, hi⟩ ⟨j, hj⟩).hom ≫
        (G.sys h₀ D j).map (Path.Homotopic.Quotient.mk (pathInside γ hj hj' hγj)) := by
  have key : ∀ {i j : ι} (h : i < j) (hi : f ∈ G.mem D i) (hi' : g ∈ G.mem D i)
      (hγi : ∀ t, γ t ∈ G.mem D i) (hj : f ∈ G.mem D j) (hj' : g ∈ G.mem D j)
      (hγj : ∀ t, γ t ∈ G.mem D j),
      (G.sys h₀ D i).map (Path.Homotopic.Quotient.mk (pathInside γ hi hi' hγi)) ≫
          (G.compareLt h₀ h hi' hj').hom =
        (G.compareLt h₀ h hi hj).hom ≫
          (G.sys h₀ D j).map (Path.Homotopic.Quotient.mk (pathInside γ hj hj' hγj)) := by
    intro i j h hi hi' hγi hj hj' hγj
    let δ : Path (G.common h hi hj) (G.common h hi' hj') :=
      { toFun := fun t => G.common h (hγi t) (hγj t)
        continuous_toFun := (G.isEmbedding_two D i j h).continuous_iff.2
          (γ.continuous.congr fun t => (G.common_comp h (hγi t) (hγj t)).symm)
        source' := G.common_eq h hi hj ((G.common_fst h _ _).trans
          (congrArg G.lift (Subtype.ext γ.source))) |>.symm
        target' := G.common_eq h hi' hj' ((G.common_fst h _ _).trans
          (congrArg G.lift (Subtype.ext γ.target))) |>.symm }
    have e : ∀ (l : ι) (hl hl' hγl) (p : (G.two i j h).1 ⟶ (G.one l).1)
        (w : G.common h hi hj ≫ p = G.lift ⟨f, hl⟩)
        (w' : G.common h hi' hj' ≫ p = G.lift ⟨g, hl'⟩),
        (∀ t, G.common h (hγi t) (hγj t) ≫ p = G.lift ⟨γ t, hγl t⟩) →
          pathPostcomp hC δ p w w' =
            (pathInside γ hl hl' hγl).map (G.continuous_lift D l) :=
      fun l hl hl' hγl p w w' ht => Path.ext (funext fun t => ht t)
    refine NatTrans.ext (funext fun x => ?_)
    have := glueAt_move (G.glue i j h) δ (G.common_fst h hi hj) (G.common_snd h hi hj)
      (G.common_fst h hi' hj') (G.common_snd h hi' hj') (D := ⟨D.1, h₀ D.1 D.2⟩) x
    rw [e i hi hi' hγi _ _ _ fun t => G.common_fst h _ _,
      e j hj hj' hγj _ _ _ fun t => G.common_snd h _ _] at this
    exact this
  rcases lt_trichotomy i j with h | rfl | h
  · rw [compareAll, compareAll, orderIso_of_lt _ _ (i := (⟨i, hi'⟩ : {l : ι // g ∈ G.mem D l}))
      (j := ⟨j, hj'⟩) h,
      orderIso_of_lt _ _ (i := (⟨i, hi⟩ : {l : ι // f ∈ G.mem D l})) (j := ⟨j, hj⟩) h]
    exact key h hi hi' hγi hj hj' hγj
  · rw [compareAll, compareAll, orderIso_self, orderIso_self]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [compareAll, compareAll, orderIso_of_gt _ _ (i := (⟨i, hi'⟩ : {l : ι // g ∈ G.mem D l}))
      (j := ⟨j, hj'⟩) h,
      orderIso_of_gt _ _ (i := (⟨i, hi⟩ : {l : ι // f ∈ G.mem D l})) (j := ⟨j, hj⟩) h,
      Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc]
    exact ((congrArg (fun η => _ ≫ η) (key h hj hj' hγj hi hi' hγi)).trans
      (Iso.inv_hom_id_assoc _ _)).symm

variable (h₀) in
/-- The comparison at a factorisation of maps through a model. -/
def cellIso {D D' : {X : C // P₀ X}} (a : D.1 ⟶ D'.1) (i : ι) (f' : D'.1 ⟶ M)
    (h' : f' ∈ G.mem D' i) (f : D.1 ⟶ M) (h : f ∈ G.mem D i) (w : a ≫ f' = f) :
    (G.sys h₀ D i).obj ⟨⟨f, h⟩⟩ ≅
      (F.map ⟨D.1, h₀ D.1 D.2⟩ ⟨D'.1, h₀ D'.1 D'.2⟩).obj ⟨a⟩ ⋙
        (G.sys h₀ D' i).obj ⟨⟨f', h'⟩⟩ :=
  NatIso.ofComponents (fun x => (G.leg i).mapIso ((F.mapComp
      (D := ⟨D.1, h₀ D.1 D.2⟩) (D' := ⟨D'.1, h₀ D'.1 D'.2⟩)
    a (G.lift ⟨f', h'⟩) (G.lift ⟨f, h⟩) (G.lift_precomp a ⟨f', h'⟩ ⟨f, h⟩ w)).app x))
    fun g => by
        change (G.leg i).map _ ≫ (G.leg i).map _ = (G.leg i).map _ ≫ (G.leg i).map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ ((F.mapComp _ _ _ _).hom.naturality g)

/-- **The local cocones of the models.** -/
def localCocones (cover : ∀ D, DeformationCover (G.mem D)) :
    LocalCocones (F.comap (hC := hC) (𝟭 C) hId (P := P₀) h₀) E (G.sieve cover) where
  sys D :=
    { sys := G.sys h₀ D
      compare := fun i j f hi hj => (G.compareAll h₀ f ⟨i, hi⟩ ⟨j, hj⟩).hom
      compare_self := fun i f h => congrArg Iso.hom (orderIso_self _ _ _)
      compare_comp := fun i j k f hi hj hk =>
        congrArg Iso.hom (G.compareAll_trans f ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩)
      compare_natural := fun _ _ _ _ γ hi hi' hγi hj hj' hγj =>
        G.compareAll_natural γ hi hi' hγi hj hj' hγj }
  cell {D D'} a i f' h' f h w := G.cellIso h₀ a i f' h' f h w
  cell_comp {D D' D''} a b c i f'' h₂ f' h₁ f hf hc w' w w'' x := by
    refine ((G.leg i).map_comp _ _).symm.trans ((congrArg (G.leg i).map
      (F.mapComp_assoc (D₀ := ⟨D.1, h₀ D.1 D.2⟩) (D₁ := ⟨D'.1, h₀ D'.1 D'.2⟩)
        (D₂ := ⟨D''.1, h₀ D''.1 D''.2⟩)
        a b (G.lift ⟨f'', h₂⟩) c (G.lift ⟨f', h₁⟩) (G.lift ⟨f, hf⟩) hc
        (G.lift_precomp b ⟨f'', h₂⟩ ⟨f', h₁⟩ w') (G.lift_precomp c ⟨f'', h₂⟩ ⟨f, hf⟩ w'')
        (G.lift_precomp a ⟨f', h₁⟩ ⟨f, hf⟩ w) x).symm).trans ((G.leg i).map_comp _ _))
  cell_compare {D D'} a i j f' hi' hj' f hi hj w := by
    refine NatTrans.ext (funext fun x => ?_)
    let T := fun (D : {X : C // P₀ X}) (f : D.1 ⟶ M) (l : {i : ι // f ∈ G.mem D i}) =>
      (G.sys h₀ D l.1).obj ⟨⟨f, l.2⟩⟩
    let sel : {l : ι // f' ∈ G.mem D' l} → {l : ι // f ∈ G.mem D l} :=
      fun l => ⟨l.1, w ▸ G.comp_mem a l.2⟩
    have := congrArg (fun η => NatTrans.app η x) (orderIso_natural (T D' f')
      (fun l m h => G.compareLt h₀ h l.2 m.2)
      ((Functor.whiskeringLeft (F.obj ⟨D.1, h₀ D.1 D.2⟩) _ E).obj
        ((F.map ⟨D.1, h₀ D.1 D.2⟩ ⟨D'.1, h₀ D'.1 D'.2⟩).obj ⟨a⟩))
      (fun l => T D f (sel l)) (fun l m h => G.compareLt h₀ h (sel l).2 (sel m).2)
      (fun l => (G.cellIso h₀ a l.1 f' l.2 f (sel l).2 w).hom)
      (fun l m h => NatTrans.ext (funext fun y =>
        G.compareLt_natural a h l.2 m.2 (sel l).2 (sel m).2 w y))
      ⟨i, hi'⟩ ⟨j, hj'⟩)
    have e : orderIso (fun l => T D f (sel l))
        (fun l m h => G.compareLt h₀ h (sel l).2 (sel m).2) ⟨i, hi'⟩ ⟨j, hj'⟩ =
          G.compareAll h₀ f ⟨i, hi⟩ ⟨j, hj⟩ := by
      rcases lt_trichotomy i j with h | rfl | h
      · rw [compareAll, orderIso_of_lt _ _ (i := (⟨i, hi'⟩ : {l : ι // f' ∈ G.mem D' l}))
            (j := ⟨j, hj'⟩) h,
          orderIso_of_lt _ _ (i := (⟨i, hi⟩ : {l : ι // f ∈ G.mem D l})) (j := ⟨j, hj⟩) h]
      · rw [compareAll, orderIso_self, orderIso_self]
      · rw [compareAll, orderIso_of_gt _ _ (i := (⟨i, hi'⟩ : {l : ι // f' ∈ G.mem D' l}))
            (j := ⟨j, hj'⟩) h,
          orderIso_of_gt _ _ (i := (⟨i, hi⟩ : {l : ι // f ∈ G.mem D l})) (j := ⟨j, hj⟩) h]
    rw [e] at this
    exact this
  cell_move {D D'} a i {f' g'} γ hf' hg' hγ {f g} hf hg w w' h := by
    refine NatTrans.ext (funext fun x => ?_)
    refine ((G.leg i).map_comp _ _).symm.trans (Eq.trans ?_ ((G.leg i).map_comp _ _))
    refine congrArg (G.leg i).map ?_
    refine Eq.trans ?_ (F.mapComp_right (D := ⟨D.1, h₀ D.1 D.2⟩)
      (D' := ⟨D'.1, h₀ D'.1 D'.2⟩) a
      ((pathInside γ hf' hg' hγ).map (G.continuous_lift D' i))
      (G.lift_precomp a ⟨f', hf'⟩ ⟨f, hf⟩ w) (G.lift_precomp a ⟨g', hg'⟩ ⟨g, hg⟩ w') x)
    refine congrArg (fun η => NatTrans.app η x ≫ _) (congrArg _ ?_)
    exact Path.ext (funext fun t => (G.lift_precomp a ⟨γ t, hγ t⟩
      ⟨pathPrecomp hC a γ w w' t, h t⟩ rfl).symm) |> congrArg _
  cell_act {D D' a a'} α i f' h' {f g} hf hg w w' h := by
    refine NatTrans.ext (funext fun x => ?_)
    refine ((G.leg i).map_comp _ _).symm.trans (Eq.trans ?_ ((G.leg i).map_comp _ _))
    refine congrArg (G.leg i).map ?_
    refine Eq.trans ?_ ((F.mapComp_left (D := ⟨D.1, h₀ D.1 D.2⟩)
      (D' := ⟨D'.1, h₀ D'.1 D'.2⟩)
      (α.map (hId D.1 D'.1)) (G.lift ⟨f', h'⟩)
      (G.lift_precomp a ⟨f', h'⟩ ⟨f, hf⟩ w) (G.lift_precomp a' ⟨f', h'⟩ ⟨g, hg⟩ w') x))
    refine congrArg (fun η => NatTrans.app η x ≫ _) (congrArg _ ?_)
    exact Path.ext (funext fun t => (G.lift_precomp (α t) ⟨f', h'⟩
      ⟨pathPostcomp hC α f' w w' t, h t⟩ rfl).symm) |> congrArg _

end GluingModels

end DiskFunctor

end FactorizationHomology.Bridge

end
