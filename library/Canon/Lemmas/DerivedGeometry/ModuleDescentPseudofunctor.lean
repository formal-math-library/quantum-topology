import Canon.Lemmas.DerivedGeometry.ModuleDescentNerve
import Canon.Lemmas.DerivedGeometry.ModuleDescentPullback
import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-!
# Descent data over an affine and descent data for a pseudofunctor

Over the spectrum of the ground ring, descent data along affine schemes `X i` are the descent data,
in Mathlib's sense, of the pseudofunctor of modules.

## Main definitions and results, in `DerivedGeometry.ModuleDescent`

* `affineModules k`: modules over affine schemes, with their pullbacks.
* `ofDescentData`: the functor from Mathlib's descent data, an equivalence; `toDescentData`: the
  functor back.
-/

universe u

open CategoryTheory Opposite

noncomputable section

namespace DerivedGeometry.ModuleDescent

open DescentPullback Pseudofunctor.LocallyDiscreteOpToCat

variable (k : Type u) [CommRing k]

/-- Modules over the affine schemes over `k`, with their pullbacks. -/
abbrev affineModules : Pseudofunctor (LocallyDiscrete (CommAlgCat.{u} k)ᵒᵖᵒᵖ) Cat.{u, u + 1} :=
  (unopUnop (CommAlgCat.{u} k) ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).toPseudofunctor.comp
    CommRingCat.moduleCatExtendScalarsPseudofunctor

variable {k}

theorem mapComp_hom_app {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) (M : ModuleCat.{u} R) :
    ((affineModules k).mapComp f.op.op.toLoc g.op.op.toLoc).hom.toNatTrans.app M =
      (ModuleCat.extendScalarsComp f.hom.toRingHom g.hom.toRingHom).hom.app M := by
  simp
  rfl

theorem mapComp_inv_app {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) (M : ModuleCat.{u} R) :
    ((affineModules k).mapComp f.op.op.toLoc g.op.op.toLoc).inv.toNatTrans.app M =
      (ModuleCat.extendScalarsComp f.hom.toRingHom g.hom.toRingHom).inv.app M := by
  simp
  rfl

/-- Base change in one step and in two. -/
theorem extendScalarsComp_inv_oneTmul {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (M : ModuleCat.{u} R) (b : (ModuleCat.extendScalars f).obj M) :
    (ModuleCat.extendScalarsComp f g).inv.app M (ModuleCat.oneTmul g _ b) =
      extendScalarsMap (rfl : g.comp f = g.comp f) M b :=
  LinearMap.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul f M).hom_ext
    (g := ((ModuleCat.extendScalarsComp f g).inv.app M).hom.compAlong
      (ModuleCat.oneTmul g ((ModuleCat.extendScalars f).obj M)) (RingHom.id_comp g).symm)
    (g' := baseMap rfl M) fun m => by
      refine Eq.trans ?_ (baseMap_oneTmul rfl M m).symm
      exact (congrArg ((ModuleCat.extendScalarsComp f g).inv.app M)
        (ModuleCat.extendScalarsComp_hom_app_one_tmul f g M m).symm).trans
        (ConcreteCategory.congr_hom ((ModuleCat.extendScalarsComp f g).hom_inv_id_app M) _)) b

/-- A linear map of base changes pulled back to a further ring, as a composite. -/
theorem pullHom_eq {R R' S T : CommAlgCat.{u} k} {f : R ⟶ S} {f' : R' ⟶ S} (g : S ⟶ T)
    {M : ModuleCat.{u} R} {M' : ModuleCat.{u} R'}
    (φ : (ModuleCat.extendScalars f.hom.toRingHom).obj M ⟶
      (ModuleCat.extendScalars f'.hom.toRingHom).obj M') :
    pullHom (F := affineModules k) (M₁ := M) (M₂ := M') (f₁ := f.op) (f₂ := f'.op) φ g.op
      (f ≫ g).op (f' ≫ g).op rfl rfl =
    (ModuleCat.extendScalarsComp f.hom.toRingHom g.hom.toRingHom).hom.app M ≫
      (ModuleCat.extendScalars g.hom.toRingHom).map φ ≫
        (ModuleCat.extendScalarsComp f'.hom.toRingHom g.hom.toRingHom).inv.app M' := by
  rw [← mapComp_hom_app f g M, ← mapComp_inv_app f' g M']
  unfold Pseudofunctor.LocallyDiscreteOpToCat.pullHom
  rw [← Pseudofunctor.mapComp'_eq_mapComp, ← Pseudofunctor.mapComp'_eq_mapComp]
  rfl

/-- A linear map of base changes and its pullback to a further ring. -/
theorem comp_extendScalarsMap_ring {R R' S T : Type u} [CommRing R] [CommRing R'] [CommRing S]
    [CommRing T] (f : R →+* S) (f' : R' →+* S) (g : S →+* T) {M : ModuleCat.{u} R}
    {M' : ModuleCat.{u} R'} (φ : (ModuleCat.extendScalars f).obj M ⟶
      (ModuleCat.extendScalars f').obj M') :
    φ ≫ extendScalarsMap (rfl : g.comp f' = _) M' =
      extendScalarsMap (rfl : g.comp f = _) M ≫ (ModuleCat.restrictScalars g).map
        ((ModuleCat.extendScalarsComp f g).hom.app M ≫ (ModuleCat.extendScalars g).map φ ≫
          (ModuleCat.extendScalarsComp f' g).inv.app M') := by
  refine ModuleCat.hom_ext (LinearMap.ext fun b => ?_)
  have h₃ : (ModuleCat.extendScalarsComp f g).hom.app M
      (extendScalarsMap (rfl : g.comp f = _) M b) = ModuleCat.oneTmul g _ b :=
    (congrArg _ (extendScalarsComp_inv_oneTmul f g M b).symm).trans (ConcreteCategory.congr_hom
      ((ModuleCat.extendScalarsComp f g).inv_hom_id_app M) _)
  have h₄ : (ModuleCat.extendScalars g).map φ ((ModuleCat.extendScalarsComp f g).hom.app M
      (extendScalarsMap (rfl : g.comp f = _) M b)) = ModuleCat.oneTmul g _ (φ b) :=
    (congrArg _ h₃).trans (ModuleCat.ExtendScalars.map_tmul g φ 1 b)
  exact ((congrArg ((ModuleCat.extendScalarsComp f' g).inv.app M') h₄).trans
    (extendScalarsComp_inv_oneTmul f' g M' (φ b))).symm

/-- Mathlib's pullback of a map of base changes is the one that commutes with `extendScalarsMap`. -/
theorem comp_extendScalarsMap {R R' S T : CommAlgCat.{u} k} {f : R ⟶ S} {f' : R' ⟶ S} (g : S ⟶ T)
    {M : ModuleCat.{u} R} {M' : ModuleCat.{u} R'}
    (φ : (ModuleCat.extendScalars f.hom.toRingHom).obj M ⟶
      (ModuleCat.extendScalars f'.hom.toRingHom).obj M')
    (c : R ⟶ T) (c' : R' ⟶ T) (h : f ≫ g = c) (h' : f' ≫ g = c')
    (hc : c.hom.toRingHom = g.hom.toRingHom.comp f.hom.toRingHom)
    (hc' : c'.hom.toRingHom = g.hom.toRingHom.comp f'.hom.toRingHom) :
    φ ≫ extendScalarsMap hc' M' =
      extendScalarsMap hc M ≫ (ModuleCat.restrictScalars g.hom.toRingHom).map
        (pullHom (F := affineModules k) (M₁ := M) (M₂ := M') (f₁ := f.op) (f₂ := f'.op) φ g.op
          c.op c'.op (congrArg Quiver.Hom.op h) (congrArg Quiver.Hom.op h')) := by
  subst h h'
  exact (comp_extendScalarsMap_ring f.hom.toRingHom f'.hom.toRingHom g.hom.toRingHom φ).trans
    (congrArg (fun ψ => extendScalarsMap hc M ≫ (ModuleCat.restrictScalars g.hom.toRingHom).map ψ)
      (pullHom_eq g φ).symm)

/-- The isomorphisms of Mathlib's descent data commute with the maps of base changes. -/
theorem iso_comp_extendScalarsMap {ι : Type*} {X : ι → CommAlgCat.{u} k} {Z : (CommAlgCat.{u} k)ᵒᵖ}
    {p : ∀ i, op (X i) ⟶ Z} (E : (affineModules k).DescentData p) {i j : ι} {S T : CommAlgCat.{u} k}
    (q : op S ⟶ Z) (q' : op T ⟶ Z) (f : X i ⟶ S) (f' : X j ⟶ S) (c : X i ⟶ T) (c' : X j ⟶ T)
    (g : S ⟶ T) (hf : f.op ≫ p i = q) (hf' : f'.op ≫ p j = q) (h : f ≫ g = c) (h' : f' ≫ g = c')
    (e : c.op ≫ p i = q') (e' : c'.op ≫ p j = q')
    (hc : c.hom.toRingHom = g.hom.toRingHom.comp f.hom.toRingHom)
    (hc' : c'.hom.toRingHom = g.hom.toRingHom.comp f'.hom.toRingHom) :
    (show (ModuleCat.extendScalars f.hom.toRingHom).obj (E.obj i) ⟶
        (ModuleCat.extendScalars f'.hom.toRingHom).obj (E.obj j) from E.hom q f.op f'.op hf hf') ≫
      extendScalarsMap hc' (E.obj j) =
      extendScalarsMap hc (E.obj i) ≫ (ModuleCat.restrictScalars g.hom.toRingHom).map
        (E.hom q' c.op c'.op e e') := by
  rw [← E.pullHom_hom g.op q q' (by rw [← hf, ← e, ← h]; rfl) f.op f'.op hf hf' c.op c'.op
    (congrArg Quiver.Hom.op h) (congrArg Quiver.Hom.op h')]
  exact comp_extendScalarsMap g _ c c' h h' hc hc'

section Cover

open SSet Simplicial

variable {ι : Type (u + 1)} {X : ι → CommAlgCat.{u} k}

/-- The ground ring has one map to each algebra. -/
theorem ground_hom_ext {Z : (CommAlgCat.{u} k)ᵒᵖ} (q q' : Z ⟶ op (CommAlgCat.of k k)) : q = q' :=
  Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun r =>
    (q.unop.hom.commutes r).trans (q'.unop.hom.commutes r).symm))

variable (X) in
/-- The maps of affine schemes to the spectrum of the ground ring. -/
abbrev groundMap (i : ι) : op (X i) ⟶ op (CommAlgCat.of k k) :=
  (CommAlgCat.ofHom (Algebra.ofId k (X i))).op

/-- The map of the algebra of a point to the ground ring. -/
abbrev groundPoint (z : (nerve (CommAlgCat.{u} k)) _⦋0⦌) :
    op (pointRing (𝟙 (nerve (CommAlgCat.{u} k))) (𝟙 _) z) ⟶ op (CommAlgCat.of k k) :=
  (CommAlgCat.ofHom (Algebra.ofId k _)).op

/-- Mathlib's descent data, read at the points of the members. -/
def ofDescentData : (affineModules k).DescentData (groundMap X) ⥤
    ModuleDescentDatum (𝟙 (nerve (CommAlgCat.{u} k))) (𝟙 _) (nervePoint X) where
  obj E :=
    { obj := E.obj
      glue := fun i j w => E.iso (groundPoint w.1.1) (pointHom (overlap.fst w)).op
        (pointHom (overlap.snd w)).op (ground_hom_ext _ _) (ground_hom_ext _ _)
      natural := fun i j w w' e =>
        iso_comp_extendScalarsMap E (S := nerveEquiv w.1.1) (T := nerveEquiv w'.1.1)
          (groundPoint w.1.1) (groundPoint w'.1.1) (pointHom (overlap.fst w))
          (pointHom (overlap.snd w)) (pointHom (overlap.fst w')) (pointHom (overlap.snd w'))
          (nerve.homEquiv (overlap.edge e)) (ground_hom_ext _ _) (ground_hom_ext _ _)
          (pointHom_comp (x := overlap.fst w) (x' := overlap.fst w')
            (e.map ((overlap (nervePoint X) i j).ι ≫ CartesianMonoidalCategory.snd _ _ ≫
              CartesianMonoidalCategory.fst _ _)) (overlap.edge e) e.edge.2.1)
          (pointHom_comp (x := overlap.snd w) (x' := overlap.snd w')
            (e.map ((overlap (nervePoint X) i j).ι ≫ CartesianMonoidalCategory.snd _ _ ≫
              CartesianMonoidalCategory.snd _ _)) (overlap.edge e) e.edge.2.2)
          (ground_hom_ext _ _) (ground_hom_ext _ _)
          (overlap.projectionMap_fst (𝟙 (nerve (CommAlgCat.{u} k))) (𝟙 _) e)
          (overlap.projectionMap_snd (𝟙 (nerve (CommAlgCat.{u} k))) (𝟙 _) e)
      cocycle := fun i j l w => (E.hom_comp _ _ _ _ _ _ _).symm }
  map φ :=
    { hom := φ.hom
      comm := fun i j w => φ.comm (groundPoint w.1.1) (pointHom (overlap.fst w)).op
        (pointHom (overlap.snd w)).op (ground_hom_ext _ _) (ground_hom_ext _ _) }

instance : (ofDescentData (X := X)).Faithful where
  map_injective h := Pseudofunctor.DescentData.hom_ext fun i =>
    congrFun (congrArg ModuleDescentDatum.Hom.hom h) i

instance : (ofDescentData (X := X)).Full where
  map_surjective t :=
    ⟨{ hom := t.hom
       comm := fun Z q i j f f' _ _ => by
        obtain rfl := ground_hom_ext q (groundPoint (nerveEquiv.symm Z.unop))
        obtain ⟨x, hx⟩ := exists_pointHom (a := X) f.unop
        obtain ⟨y, hy⟩ := exists_pointHom (a := X) f'.unop
        obtain rfl : (pointHom x).op = f := congrArg Quiver.Hom.op hx
        obtain rfl : (pointHom y).op = f' := congrArg Quiver.Hom.op hy
        exact t.comm i j ⟨(_, x.1, y.1), x.2, y.2⟩ }, rfl⟩

section Reverse

variable (D : ModuleDescentDatum (𝟙 (nerve (CommAlgCat.{u} k))) (𝟙 _) (nervePoint X)) {i j : ι}
  {Z : CommAlgCat.{u} k}

/-- A module over the ring of a member, extended along a map of algebras. -/
abbrev extended (f : X i ⟶ Z) : ModuleCat.{u} Z :=
  (ModuleCat.extendScalars f.hom.toRingHom).obj (D.obj i)

/-- The isomorphism of a datum at the points of two maps of algebras. -/
def homOf (f : X i ⟶ Z) (f' : X j ⟶ Z) : extended D f ⟶ extended D f' :=
  eqToHom (congrArg (extended D) (exists_pointHom f).choose_spec.symm) ≫
    (D.iso i j _ (exists_pointHom f).choose (exists_pointHom f').choose).hom ≫
      eqToHom (congrArg (extended D) (exists_pointHom f').choose_spec)

theorem homOf_pointHom (x : PointOver (nervePoint X) i (nerveEquiv.symm Z))
    (y : PointOver (nervePoint X) j (nerveEquiv.symm Z)) :
    homOf D (pointHom x) (pointHom y) = (D.iso i j _ x y).hom := by
  have key : ∀ (x' : PointOver (nervePoint X) i (nerveEquiv.symm Z))
      (y' : PointOver (nervePoint X) j (nerveEquiv.symm Z)) (hx : pointHom x' = pointHom x)
      (hy : pointHom y' = pointHom y), eqToHom (congrArg (extended D) hx.symm) ≫
        (D.iso i j _ x' y').hom ≫ eqToHom (congrArg (extended D) hy) = (D.iso i j _ x y).hom := by
    intro x' y' hx hy
    obtain rfl := pointHom_injective hx
    obtain rfl := pointHom_injective hy
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact key _ _ (exists_pointHom (pointHom x)).choose_spec
    (exists_pointHom (pointHom y)).choose_spec

/-- Along a map of algebras a datum has one isomorphism that commutes with base change. -/
theorem eq_iso_of_comm {Z' : CommAlgCat.{u} k} (t : Z ⟶ Z')
    (x : PointOver (nervePoint X) i (nerveEquiv.symm Z))
    (y : PointOver (nervePoint X) j (nerveEquiv.symm Z))
    (x' : PointOver (nervePoint X) i (nerveEquiv.symm Z'))
    (y' : PointOver (nervePoint X) j (nerveEquiv.symm Z'))
    (hx : pointHom x ≫ t = pointHom x') (hy : pointHom y ≫ t = pointHom y')
    (cx : (pointHom x').hom.toRingHom = t.hom.toRingHom.comp (pointHom x).hom.toRingHom)
    (cy : (pointHom y').hom.toRingHom = t.hom.toRingHom.comp (pointHom y).hom.toRingHom)
    (ψ : extended D (pointHom x') ⟶ extended D (pointHom y'))
    (hψ : (D.iso i j _ x y).hom ≫ extendScalarsMap cy (D.obj j) =
      extendScalarsMap cx (D.obj i) ≫ (ModuleCat.restrictScalars t.hom.toRingHom).map ψ) :
    ψ = (D.iso i j _ x' y').hom := by
  obtain ⟨ω₁, h₁⟩ := exists_pointEdge t x x' hx
  obtain ⟨ω₂, h₂⟩ := exists_pointEdge t y y' hy
  refine ModuleCat.hom_ext ((ModuleCat.isSemilinearBaseChange_oneTmul _ (D.obj i)).hom_ext
    fun m => ?_)
  have e₁ := iso_oneTmul_of_overEdges D x y x' y' ω₁ ω₂ (nerve.edgeMk t) h₁ h₂ m
  have e₂ := ConcreteCategory.congr_hom hψ
    (ModuleCat.oneTmul (pointHom x).hom.toRingHom (D.obj i) m)
  have hg : t.hom.toRingHom = (nerve.homEquiv (nerve.edgeMk t)).hom.toRingHom :=
    congrArg (fun t => t.hom.toRingHom) (nerve.homEquiv_edgeMk t).symm
  refine (congrArg ψ (baseMap_oneTmul cx (D.obj i) m).symm).trans (e₂.symm.trans (Eq.trans ?_
    e₁.symm))
  exact baseMap_congr hg cy _ (D.obj j) _

/-- Mathlib's descent datum of a datum at the points. -/
def descentData : (affineModules k).DescentData (groundMap X) where
  obj := D.obj
  hom Z _ i j f f' _ _ := homOf D f.unop f'.unop
  pullHom_hom Z' Z g q q' hq i j f f' h h' c c' hc hc' := by
    obtain ⟨x, hx⟩ := exists_pointHom (a := X) f.unop
    obtain ⟨y, hy⟩ := exists_pointHom (a := X) f'.unop
    obtain ⟨x', hx'⟩ := exists_pointHom (a := X) c.unop
    obtain ⟨y', hy'⟩ := exists_pointHom (a := X) c'.unop
    obtain rfl : (pointHom x).op = f := congrArg Quiver.Hom.op hx
    obtain rfl : (pointHom y).op = f' := congrArg Quiver.Hom.op hy
    obtain rfl : (pointHom x').op = c := congrArg Quiver.Hom.op hx'
    obtain rfl : (pointHom y').op = c' := congrArg Quiver.Hom.op hy'
    have hx : pointHom x ≫ g.unop = pointHom x' := congrArg Quiver.Hom.unop hc
    have hy : pointHom y ≫ g.unop = pointHom y' := congrArg Quiver.Hom.unop hc'
    have cx : (pointHom x').hom.toRingHom = g.unop.hom.toRingHom.comp (pointHom x).hom.toRingHom :=
      RingHom.ext fun a => congrArg (fun f => f.hom a) hx.symm
    have cy : (pointHom y').hom.toRingHom = g.unop.hom.toRingHom.comp (pointHom y).hom.toRingHom :=
      RingHom.ext fun a => congrArg (fun f => f.hom a) hy.symm
    refine Eq.trans ?_ (homOf_pointHom D x' y').symm
    refine eq_iso_of_comm D g.unop x y x' y' hx hy cx cy _ ?_
    refine Eq.trans (congrArg (· ≫ _) (homOf_pointHom D x y).symm) ?_
    exact comp_extendScalarsMap g.unop (homOf D (pointHom x) (pointHom y)) _ _ hx hy cx cy
  hom_self Z q i f h := by
    obtain ⟨x, hx⟩ := exists_pointHom (a := X) f.unop
    obtain rfl : (pointHom x).op = f := congrArg Quiver.Hom.op hx
    have e : (D.iso i i _ x x).hom = 𝟙 _ := by
      rw [← cancel_epi (D.iso i i _ x x).hom, Category.comp_id]
      exact (D.cocycle i i i ⟨(_, x.1, x.1, x.1), x.2, x.2, x.2⟩).symm
    exact (homOf_pointHom D x x).trans e
  hom_comp Z q i j l f f' f'' h h' h'' := by
    obtain ⟨x, hx⟩ := exists_pointHom (a := X) f.unop
    obtain ⟨y, hy⟩ := exists_pointHom (a := X) f'.unop
    obtain ⟨t, ht⟩ := exists_pointHom (a := X) f''.unop
    obtain rfl : (pointHom x).op = f := congrArg Quiver.Hom.op hx
    obtain rfl : (pointHom y).op = f' := congrArg Quiver.Hom.op hy
    obtain rfl : (pointHom t).op = f'' := congrArg Quiver.Hom.op ht
    refine (congrArg₂ (· ≫ ·) (homOf_pointHom D x y) (homOf_pointHom D y t)).trans ?_
    exact (D.cocycle i j l ⟨(_, x.1, y.1, t.1), x.2, y.2, t.2⟩).symm.trans
      (homOf_pointHom D x t).symm

theorem glue_descentData (w : (overlap (nervePoint X) i j : SSet.{u + 1}) _⦋0⦌) :
    ((ofDescentData.obj (descentData D)).glue i j w).hom = (D.glue i j w).hom := by
  obtain ⟨⟨z, x, y⟩, hx, hy⟩ := w
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  exact homOf_pointHom D ⟨x, hx⟩ ⟨y, hy⟩

/-- It gives the datum back. -/
def ofDescentDataIso : ofDescentData.obj (descentData D) ≅ D where
  hom :=
    { hom := fun i => 𝟙 (D.obj i)
      comm := fun i j w => by
        rw [glue_descentData]
        exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          ((Category.id_comp _).trans ((congrArg (_ ≫ ·)
            (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm) }
  inv :=
    { hom := fun i => 𝟙 (D.obj i)
      comm := fun i j w => by
        rw [glue_descentData]
        exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          ((Category.id_comp _).trans ((congrArg (_ ≫ ·)
            (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm) }
  hom_inv_id := ModuleDescentDatum.Hom.ext (funext fun i => Category.comp_id (𝟙 (D.obj i)))
  inv_hom_id := ModuleDescentDatum.Hom.ext (funext fun i => Category.comp_id (𝟙 (D.obj i)))

end Reverse

instance : (ofDescentData (X := X)).EssSurj where
  mem_essImage D := ⟨descentData D, ⟨ofDescentDataIso D⟩⟩

/-- Data at the points are Mathlib's descent data. -/
instance isEquivalence_ofDescentData : (ofDescentData (X := X)).IsEquivalence where

/-- The functor to Mathlib's descent data. -/
def toDescentData : ModuleDescentDatum (𝟙 (nerve (CommAlgCat.{u} k))) (𝟙 _) (nervePoint X) ⥤
    (affineModules k).DescentData (groundMap X) where
  obj := descentData
  map {D D'} t :=
    { hom := t.hom
      comm := fun Z q i j f f' _ _ => by
        obtain ⟨x, hx⟩ := exists_pointHom (a := X) f.unop
        obtain ⟨y, hy⟩ := exists_pointHom (a := X) f'.unop
        obtain rfl : (pointHom x).op = f := congrArg Quiver.Hom.op hx
        obtain rfl : (pointHom y).op = f' := congrArg Quiver.Hom.op hy
        exact (congrArg (_ ≫ ·) (homOf_pointHom D' x y)).trans
          ((t.comm i j ⟨(_, x.1, y.1), x.2, y.2⟩).trans
            (congrArg (· ≫ _) (homOf_pointHom D x y).symm)) }

/-- It is inverse to the one back. -/
def toDescentDataIso : toDescentData (X := X) ⋙ ofDescentData ≅ 𝟭 _ :=
  NatIso.ofComponents ofDescentDataIso fun t => ModuleDescentDatum.Hom.ext (funext fun i =>
    (Category.comp_id (t.hom i)).trans (Category.id_comp (t.hom i)).symm)

instance isEquivalence_toDescentData : (toDescentData (X := X)).IsEquivalence :=
  have : (toDescentData (X := X) ⋙ ofDescentData).IsEquivalence :=
    Functor.isEquivalence_of_iso toDescentDataIso.symm
  Functor.isEquivalence_of_comp_right _ ofDescentData

end Cover

end DerivedGeometry.ModuleDescent
