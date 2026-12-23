/-
Coherent functors from cocones with the universal property.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone

/-!
# Extension of a functor on disks from universal cocones

Let cocones be given at objects `ι i` together with a functor and an isomorphism of cocones for
every morphism between them, such that the functors considered are determined, with their
isomorphisms, by composition with the cocones.  Then the functors of the morphisms have coherent
comparisons, and are natural in the paths of morphisms.

* `DiskFunctor.PathCocone.pathIso`, `PathCocone.whiskerIso`: the isomorphisms of cocones of a
  path and of an isomorphism of functors.
* `DiskFunctor.ExtensionData`: the given data.
* `ExtensionData.mapId`, `ExtensionData.mapComp`: the
  comparisons, with the laws of a `DiskFunctor`.
* `ExtensionData.eq_mapComp`, `ExtensionData.eq_pathMap`, `ExtensionData.eq_mapId`: they are
  determined by their values on the legs.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe uI vE uE vE' uE' v' u' v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}

namespace PathCocone

variable {M N : C} {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E']

theorem pathHom_trans (G : F.PathCocone N E) {f g h : M ⟶ N} (γ : Path f g) (δ : Path g h) :
    G.pathHom (γ.trans δ) = G.pathHom γ ≫ G.pathHom δ := by
  refine hom_ext fun D e => ?_
  refine Eq.trans ?_ (G.action.move_trans D _ _)
  refine congrArg _ (Path.ext (funext fun t => ?_))
  simp only [pathPrecomp_apply, Path.trans_apply]
  split_ifs <;> rfl

theorem pathHom_congr (G : F.PathCocone N E) {f g : M ⟶ N} {γ δ : Path f g}
    (h : Path.Homotopic γ δ) : G.pathHom γ = G.pathHom δ :=
  hom_ext fun D e => G.action.move_congr D
    (h.map ⟨_, (hC D.1 M N).comp (continuous_const.prodMk continuous_id)⟩ :
      Path.Homotopic (pathPrecomp hC e γ rfl rfl) (pathPrecomp hC e δ rfl rfl))

theorem pathHom_refl (G : F.PathCocone N E) (f : M ⟶ N) : G.pathHom (Path.refl f) = 𝟙 _ :=
  hom_ext fun D e => (congrArg _ (Path.ext rfl)).trans (G.action.move_refl D (e ≫ f))

/-- The isomorphism between composites with the two ends of a path of morphisms. -/
def pathIso (G : F.PathCocone N E) {f g : M ⟶ N} (γ : Path f g) : G.precomp f ≅ G.precomp g where
  hom := G.pathHom γ
  inv := G.pathHom γ.symm
  hom_inv_id := by
    rw [← pathHom_trans, pathHom_congr G ⟨(Path.Homotopy.reflTransSymm γ).symm⟩, pathHom_refl]
  inv_hom_id := by
    rw [← pathHom_trans, pathHom_congr G ⟨(Path.Homotopy.reflSymmTrans γ).symm⟩, pathHom_refl]

/-- An isomorphism of functors out of the vertex gives one of the composed cocones. -/
def whiskerIso (G : F.PathCocone M E) {Φ Ψ : E ⥤ E'} (θ : Φ ≅ Ψ) : G.postcomp Φ ≅ G.postcomp Ψ :=
  isoMk (fun D f => Functor.isoWhiskerLeft (G.cocone.leg D f) θ)
    (fun {D D'} a f' f w => by
      ext x
      change θ.hom.app _ ≫ Ψ.map _ ≫ 𝟙 _ = (Φ.map _ ≫ 𝟙 _) ≫ θ.hom.app _
      exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (θ.hom.naturality _).symm).trans
        (congrArg (· ≫ _) (Category.comp_id _).symm))
    (fun D f g γ => by
      ext x
      exact θ.hom.naturality _)

end PathCocone

set_option linter.checkUnivs false in
/-- Cocones at the objects `ι i`, a functor with an isomorphism of cocones for every morphism
between them, and a class of functors that are determined by composition with the cocones. -/
structure ExtensionData (F : DiskFunctor.{v, u} hC P) {I : Type uI} (ι : I → C) where
  /-- The category of an index. -/
  obj : I → Cat.{v', u'}
  /-- The cocone at an index. -/
  col : ∀ i, F.PathCocone (ι i) (obj i)
  /-- The class of functors. -/
  Good : ∀ {i j : I}, (ι i ⟶ ι j) → (obj i ⥤ obj j) → Prop
  good_id : ∀ i, Good (𝟙 (ι i)) (𝟭 (obj i))
  good_comp : ∀ {i j l : I} {f : ι i ⟶ ι j} {g : ι j ⟶ ι l} {Φ : obj i ⥤ obj j}
    {Ψ : obj j ⥤ obj l}, Good f Φ → Good g Ψ → Good (f ≫ g) (Φ ⋙ Ψ)
  good_path : ∀ {i j : I} {f g : ι i ⟶ ι j} {Φ : obj i ⥤ obj j}, Path f g → Good f Φ → Good g Φ
  /-- The functor of a morphism. -/
  fn : ∀ {i j : I}, (ι i ⟶ ι j) → (obj i ⥤ obj j)
  good_fn : ∀ {i j : I} (f : ι i ⟶ ι j), Good f (fn f)
  /-- The isomorphism of cocones of a morphism. -/
  filler : ∀ {i j : I} (f : ι i ⟶ ι j), (col i).postcomp (fn f) ≅ (col j).precomp f
  existsUnique : ∀ {i j : I} (f : ι i ⟶ ι j) {Φ Ψ : obj i ⥤ obj j}, Good f Φ → Good f Ψ →
    ∀ e : (col i).postcomp Φ ≅ (col i).postcomp Ψ,
      ∃! θ : Φ ≅ Ψ, ∀ D d x,
        θ.hom.app (((col i).cocone.leg D d).obj x) = (e.hom.hom.app D d).app x

namespace ExtensionData

variable {I : Type uI} {ι : I → C} (S : ExtensionData.{uI, v', u'} F ι)

/-- The leg of the cocone at an index. -/
abbrev leg (i : I) (D : {D : C // P D}) (d : D.1 ⟶ ι i) : F.obj D ⥤ S.obj i :=
  (S.col i).cocone.leg D d

/-- The component of the isomorphism of cocones of a morphism. -/
def fillerApp {i j : I} (f : ι i ⟶ ι j) (D : {D : C // P D}) (d : D.1 ⟶ ι i) (x : F.obj D) :
    (S.fn f).obj ((S.leg i D d).obj x) ≅ (S.leg j D (d ≫ f)).obj x :=
  (PathCocone.appIso (S.filler f) D d).app x

theorem fillerApp_move {i j : I} (f : ι i ⟶ ι j) (D : {D : C // P D}) {d d' : D.1 ⟶ ι i}
    (γ : Path d d') (x : F.obj D) :
    (S.fn f).map (((S.col i).action.move D γ).app x) ≫ (S.fillerApp f D d' x).hom =
      (S.fillerApp f D d x).hom ≫
        ((S.col j).action.move D (pathPostcomp hC γ f rfl rfl)).app x :=
  NatTrans.congr_app ((S.filler f).hom.move_comm D γ) x

theorem fillerApp_inv_congr {i j : I} (f : ι i ⟶ ι j) (D : {D : C // P D}) {d d' : D.1 ⟶ ι i}
    (h : d = d') (x : F.obj D) :
    (S.fillerApp f D d x).inv ≫
        (S.fn f).map (eqToHom (congrArg (fun d => (S.leg i D d).obj x) h)) =
      eqToHom (congrArg (fun d => (S.leg j D (d ≫ f)).obj x) h) ≫
        (S.fillerApp f D d' x).inv := by
  subst h
  simp

theorem eqToHom_app_leg {i : I} {D : {D : C // P D}} {d d' : D.1 ⟶ ι i} (h : d = d')
    (x : F.obj D) :
    (eqToHom (congrArg (S.leg i D) h)).app x =
      eqToHom (congrArg (fun d => (S.leg i D d).obj x) h) :=
  eqToHom_app _ _

/-- Two isomorphisms of functors with equal values on the legs are equal. -/
theorem iso_ext {i j : I} (f₀ : ι i ⟶ ι j) {Φ Ψ : S.obj i ⥤ S.obj j} (hΦ : S.Good f₀ Φ)
    (hΨ : S.Good f₀ Ψ) {θ θ' : Φ ≅ Ψ}
    (h : ∀ D d x, θ.hom.app ((S.leg i D d).obj x) = θ'.hom.app ((S.leg i D d).obj x)) :
    θ = θ' :=
  (S.existsUnique f₀ hΦ hΨ (PathCocone.whiskerIso (S.col i) θ)).unique (fun _ _ _ => rfl)
    fun D d x => (h D d x).symm

/-- The isomorphism of functors with given values on the legs. -/
def descend {i j : I} (f₀ : ι i ⟶ ι j) {Φ Ψ : S.obj i ⥤ S.obj j} (hΦ : S.Good f₀ Φ)
    (hΨ : S.Good f₀ Ψ) (e : (S.col i).postcomp Φ ≅ (S.col i).postcomp Ψ) : Φ ≅ Ψ :=
  (S.existsUnique f₀ hΦ hΨ e).choose

theorem descend_app {i j : I} (f₀ : ι i ⟶ ι j) {Φ Ψ : S.obj i ⥤ S.obj j} (hΦ : S.Good f₀ Φ)
    (hΨ : S.Good f₀ Ψ) (e : (S.col i).postcomp Φ ≅ (S.col i).postcomp Ψ) (D : {D : C // P D})
    (d : D.1 ⟶ ι i) (x : F.obj D) :
    (S.descend f₀ hΦ hΨ e).hom.app ((S.leg i D d).obj x) = (e.hom.hom.app D d).app x :=
  (S.existsUnique f₀ hΦ hΨ e).choose_spec.1 D d x

/-! ### Paths -/

/-- The isomorphism of functors of a path of morphisms. -/
def pathMap {i j : I} {f g : ι i ⟶ ι j} (γ : Path f g) : S.fn f ≅ S.fn g :=
  S.descend f (S.good_fn f) (S.good_path γ.symm (S.good_fn g))
    (S.filler f ≪≫ (S.col j).pathIso γ ≪≫ (S.filler g).symm)

theorem pathMap_app {i j : I} {f g : ι i ⟶ ι j} (γ : Path f g) (D : {D : C // P D})
    (d : D.1 ⟶ ι i) (x : F.obj D) :
    (S.pathMap γ).hom.app ((S.leg i D d).obj x) = (S.fillerApp f D d x).hom ≫
      ((S.col j).action.move D (pathPrecomp hC d γ rfl rfl)).app x ≫
        (S.fillerApp g D d x).inv :=
  S.descend_app _ _ _ _ D d x

/-- An isomorphism with the values of the isomorphism of a path is that isomorphism. -/
theorem eq_pathMap {i j : I} {f g : ι i ⟶ ι j} (γ : Path f g) {θ : S.fn f ≅ S.fn g}
    (h : ∀ D d x, θ.hom.app ((S.leg i D d).obj x) = (S.fillerApp f D d x).hom ≫
      ((S.col j).action.move D (pathPrecomp hC d γ rfl rfl)).app x ≫
        (S.fillerApp g D d x).inv) : θ = S.pathMap γ :=
  S.iso_ext f (S.good_fn f) (S.good_path γ.symm (S.good_fn g)) fun D d x =>
    (h D d x).trans (S.pathMap_app γ D d x).symm

theorem pathMap_congr {i j : I} {f g : ι i ⟶ ι j} {γ δ : Path f g} (h : Path.Homotopic γ δ) :
    S.pathMap γ = S.pathMap δ :=
  S.eq_pathMap δ fun D d x => by
    rw [pathMap_app, show (S.col j).action.move D (pathPrecomp hC d γ rfl rfl) =
      (S.col j).action.move D (pathPrecomp hC d δ rfl rfl) from
      congrArg (fun m => m.hom.app D d) ((S.col j).pathHom_congr h)]

theorem pathMap_trans {i j : I} {f g h : ι i ⟶ ι j} (γ : Path f g) (δ : Path g h) :
    S.pathMap (γ.trans δ) = S.pathMap γ ≪≫ S.pathMap δ :=
  (S.eq_pathMap _ fun D d x => by
    rw [show (S.col j).action.move D (pathPrecomp hC d (γ.trans δ) rfl rfl) =
      (S.col j).action.move D (pathPrecomp hC d γ rfl rfl) ≫
        (S.col j).action.move D (pathPrecomp hC d δ rfl rfl) from
      congrArg (fun m => m.hom.app D d) ((S.col j).pathHom_trans γ δ)]
    simp [pathMap_app]).symm

theorem pathMap_refl {i j : I} (f : ι i ⟶ ι j) : S.pathMap (Path.refl f) = Iso.refl _ :=
  (S.eq_pathMap _ fun D d x => by
    rw [show (S.col j).action.move D (pathPrecomp hC d (Path.refl f) rfl rfl) = 𝟙 _ from
      congrArg (fun m => m.hom.app D d) ((S.col j).pathHom_refl f)]
    simp).symm

/-! ### Identities and composites -/

/-- The comparison for an identity. -/
def mapId (i : I) : S.fn (𝟙 (ι i)) ≅ 𝟭 (S.obj i) :=
  S.descend (𝟙 _) (S.good_fn _) (S.good_id i)
    (S.filler (𝟙 _) ≪≫ (S.col i).precompId ≪≫ (S.col i).postcompId.symm)

theorem mapId_app (i : I) (D : {D : C // P D}) (d : D.1 ⟶ ι i) (x : F.obj D) :
    (S.mapId i).hom.app ((S.leg i D d).obj x) = (S.fillerApp (𝟙 _) D d x).hom ≫
      eqToHom (congrArg (fun d => (S.leg i D d).obj x) (Category.comp_id d)) := by
  refine (S.descend_app _ _ _ _ D d x).trans ?_
  refine congrArg ((S.fillerApp _ D d x).hom ≫ ·) ?_
  exact (Category.comp_id _).trans (S.eqToHom_app_leg (Category.comp_id d) x)

/-- An isomorphism with the values of the comparison for an identity is that comparison. -/
theorem eq_mapId {i : I} {θ : S.fn (𝟙 (ι i)) ≅ 𝟭 (S.obj i)}
    (h : ∀ D d x, θ.hom.app ((S.leg i D d).obj x) = (S.fillerApp (𝟙 _) D d x).hom ≫
      eqToHom (congrArg (fun d => (S.leg i D d).obj x) (Category.comp_id d))) :
    θ = S.mapId i :=
  S.iso_ext (𝟙 _) (S.good_fn _) (S.good_id i) fun D d x =>
    (h D d x).trans (S.mapId_app i D d x).symm

/-- The comparison for a composite. -/
def mapComp {i j l : I} (f : ι i ⟶ ι j) (g : ι j ⟶ ι l) (h : ι i ⟶ ι l) (w : f ≫ g = h) :
    S.fn h ≅ S.fn f ⋙ S.fn g :=
  S.descend h (S.good_fn h) (w ▸ S.good_comp (S.good_fn f) (S.good_fn g))
    (S.filler h ≪≫ (S.col l).precompComp f g h w ≪≫
      PathCocone.precompMapIso (S.filler g).symm f ≪≫ (S.col j).postcompPrecomp f (S.fn g) ≪≫
        PathCocone.postcompMapIso (S.filler f).symm (S.fn g) ≪≫
          (S.col i).postcompComp (S.fn f) (S.fn g))

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
/-- The equality of composites that the comparison uses. -/
theorem comp_eq_of_eq {A B B' E : C} {d : A ⟶ B} {f : B ⟶ B'} {g : B' ⟶ E} {h : B ⟶ E}
    (w : f ≫ g = h) : d ≫ h = (d ≫ f) ≫ g := by
  rw [Category.assoc, w]

theorem mapComp_app {i j l : I} (f : ι i ⟶ ι j) (g : ι j ⟶ ι l) (h : ι i ⟶ ι l)
    (w : f ≫ g = h) (D : {D : C // P D}) (d : D.1 ⟶ ι i) (x : F.obj D) :
    (S.mapComp f g h w).hom.app ((S.leg i D d).obj x) = (S.fillerApp h D d x).hom ≫
      eqToHom (congrArg (fun d => (S.leg l D d).obj x) (comp_eq_of_eq w)) ≫
        (S.fillerApp g D (d ≫ f) x).inv ≫ (S.fn g).map (S.fillerApp f D d x).inv := by
  refine (S.descend_app _ _ _ _ D d x).trans ?_
  refine congrArg ((S.fillerApp h D d x).hom ≫ ·) ?_
  refine congr (congrArg (fun a b => a ≫ b) (S.eqToHom_app_leg (comp_eq_of_eq w) x)) ?_
  refine congrArg ((S.fillerApp g D (d ≫ f) x).inv ≫ ·) ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- An isomorphism with the values of the comparison for a composite is that comparison. -/
theorem eq_mapComp {i j l : I} (f : ι i ⟶ ι j) (g : ι j ⟶ ι l) (h : ι i ⟶ ι l) (w : f ≫ g = h)
    {θ : S.fn h ≅ S.fn f ⋙ S.fn g}
    (hθ : ∀ D d x, θ.hom.app ((S.leg i D d).obj x) = (S.fillerApp h D d x).hom ≫
      eqToHom (congrArg (fun d => (S.leg l D d).obj x) (comp_eq_of_eq w)) ≫
        (S.fillerApp g D (d ≫ f) x).inv ≫ (S.fn g).map (S.fillerApp f D d x).inv) :
    θ = S.mapComp f g h w :=
  S.iso_ext h (S.good_fn h) (w ▸ S.good_comp (S.good_fn f) (S.good_fn g)) fun D d x =>
    (hθ D d x).trans (S.mapComp_app f g h w D d x).symm

/-- A component of the action between equal maps. -/
theorem move_app_congr {l : I} {D : {D : C // P D}} {a b a' b' : D.1 ⟶ ι l} (γ : Path a b)
    (γ' : Path a' b') (ha : a = a') (hb : b = b') (h : ∀ t, γ t = γ' t) (x : F.obj D) :
    ((S.col l).action.move D γ).app x ≫
        eqToHom (congrArg (fun d => (S.leg l D d).obj x) hb) =
      eqToHom (congrArg (fun d => (S.leg l D d).obj x) ha) ≫
        ((S.col l).action.move D γ').app x := by
  subst ha hb
  obtain rfl : γ = γ' := Path.ext (funext h)
  simp

theorem mapComp_left {i j l : I} {f f' : ι i ⟶ ι j} (α : Path f f') (g : ι j ⟶ ι l)
    {h h' : ι i ⟶ ι l} (w : f ≫ g = h) (w' : f' ≫ g = h') (x : S.obj i) :
    (S.pathMap (pathPostcomp hC α g w w')).hom.app x ≫ (S.mapComp f' g h' w').hom.app x =
      (S.mapComp f g h w).hom.app x ≫ (S.fn g).map ((S.pathMap α).hom.app x) := by
  have key : S.pathMap (pathPostcomp hC α g w w') ≪≫ S.mapComp f' g h' w' =
      S.mapComp f g h w ≪≫ Functor.isoWhiskerRight (S.pathMap α) (S.fn g) := by
    refine S.iso_ext h (S.good_fn h) (w ▸ S.good_comp (S.good_path α.symm (S.good_fn f'))
      (S.good_fn g)) fun D d y => ?_
    have hm := S.move_app_congr (l := l)
      (pathPrecomp hC d (pathPostcomp hC α g w w') rfl rfl)
      (pathPostcomp hC (pathPrecomp hC d α rfl rfl) g rfl rfl) (comp_eq_of_eq w)
      (comp_eq_of_eq w') (fun t => (Category.assoc _ _ _).symm) y
    have hf := S.fillerApp_move g D (pathPrecomp hC d α rfl rfl) y
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, pathMap_app, mapComp_app, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [reassoc_of% hm, ← Functor.map_comp, Iso.inv_hom_id_assoc, Functor.map_comp]
    congr 2
    rw [Iso.eq_inv_comp, reassoc_of% hf.symm]
    simp
  exact congrArg (fun e => e.hom.app x) key

theorem mapComp_right {i j l : I} (f : ι i ⟶ ι j) {g g' : ι j ⟶ ι l} (β : Path g g')
    {h h' : ι i ⟶ ι l} (w : f ≫ g = h) (w' : f ≫ g' = h') (x : S.obj i) :
    (S.pathMap (pathPrecomp hC f β w w')).hom.app x ≫ (S.mapComp f g' h' w').hom.app x =
      (S.mapComp f g h w).hom.app x ≫ (S.pathMap β).hom.app ((S.fn f).obj x) := by
  have key : S.pathMap (pathPrecomp hC f β w w') ≪≫ S.mapComp f g' h' w' =
      S.mapComp f g h w ≪≫ Functor.isoWhiskerLeft (S.fn f) (S.pathMap β) := by
    refine S.iso_ext h (S.good_fn h) (w ▸ S.good_comp (S.good_fn f)
      (S.good_path β.symm (S.good_fn g'))) fun D d y => ?_
    have hm := S.move_app_congr (l := l)
      (pathPrecomp hC d (pathPrecomp hC f β w w') rfl rfl)
      (pathPrecomp hC (d ≫ f) β rfl rfl) (comp_eq_of_eq w)
      (comp_eq_of_eq w') (fun t => (Category.assoc _ _ _).symm) y
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, pathMap_app, mapComp_app, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [reassoc_of% hm, (S.pathMap β).hom.naturality, pathMap_app]
    simp
  exact congrArg (fun e => e.hom.app x) key

theorem mapComp_assoc {i₀ i₁ i₂ i₃ : I} (f : ι i₀ ⟶ ι i₁) (g : ι i₁ ⟶ ι i₂) (h : ι i₂ ⟶ ι i₃)
    (fg : ι i₀ ⟶ ι i₂) (gh : ι i₁ ⟶ ι i₃) (e : ι i₀ ⟶ ι i₃) (h₁ : f ≫ g = fg)
    (h₂ : g ≫ h = gh) (h₃ : fg ≫ h = e) (h₄ : f ≫ gh = e) (x : S.obj i₀) :
    (S.mapComp fg h e h₃).hom.app x ≫ (S.fn h).map ((S.mapComp f g fg h₁).hom.app x) =
      (S.mapComp f gh e h₄).hom.app x ≫
        (S.mapComp g h gh h₂).hom.app ((S.fn f).obj x) := by
  have key : S.mapComp fg h e h₃ ≪≫ Functor.isoWhiskerRight (S.mapComp f g fg h₁) (S.fn h) =
      S.mapComp f gh e h₄ ≪≫ Functor.isoWhiskerLeft (S.fn f) (S.mapComp g h gh h₂) ≪≫
        (Functor.associator _ _ _).symm := by
    refine S.iso_ext e (S.good_fn e)
      (h₃ ▸ h₁ ▸ S.good_comp (S.good_comp (S.good_fn f) (S.good_fn g)) (S.good_fn h))
      fun D d y => ?_
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Iso.symm_hom, Functor.associator_inv_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, mapComp_app, Category.assoc]
    erw [Category.comp_id, (S.mapComp g h gh h₂).hom.naturality, mapComp_app]
    rw [← Functor.map_comp, Iso.inv_hom_id_assoc, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.comp_map, eqToHom_trans_assoc]
    rw [reassoc_of% (S.fillerApp_inv_congr h D (comp_eq_of_eq h₁) y), eqToHom_trans_assoc]
  have k := congrArg (fun e => e.hom.app x) key
  simpa using k

theorem mapId_comp {i j : I} (g : ι i ⟶ ι j) (x : S.obj i) :
    (S.mapComp (𝟙 (ι i)) g g (Category.id_comp g)).hom.app x ≫
      (S.fn g).map ((S.mapId i).hom.app x) = 𝟙 _ := by
  have key : S.mapComp (𝟙 (ι i)) g g (Category.id_comp g) ≪≫
      Functor.isoWhiskerRight (S.mapId i) (S.fn g) ≪≫ Functor.leftUnitor _ = Iso.refl _ := by
    refine S.iso_ext g (S.good_fn g) (S.good_fn g) fun D d y => ?_
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, mapComp_app, mapId_app, Category.assoc, Functor.leftUnitor_hom_app,
      Iso.refl_hom, NatTrans.id_app]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc (S.fn g), Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, reassoc_of% (S.fillerApp_inv_congr g D (Category.comp_id d) y),
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id_assoc]
  have k := congrArg (fun e => e.hom.app x) key
  simpa using k

theorem mapComp_id {i j : I} (f : ι i ⟶ ι j) (x : S.obj i) :
    (S.mapComp f (𝟙 (ι j)) f (Category.comp_id f)).hom.app x ≫
      (S.mapId j).hom.app ((S.fn f).obj x) = 𝟙 _ := by
  have key : S.mapComp f (𝟙 (ι j)) f (Category.comp_id f) ≪≫
      Functor.isoWhiskerLeft (S.fn f) (S.mapId j) ≪≫ Functor.rightUnitor _ = Iso.refl _ := by
    refine S.iso_ext f (S.good_fn f) (S.good_fn f) fun D d y => ?_
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, mapComp_app, Category.assoc, Functor.rightUnitor_hom_app,
      Iso.refl_hom, NatTrans.id_app]
    rw [(S.mapId j).hom.naturality_assoc, mapId_app]
    simp
  have k := congrArg (fun e => e.hom.app x) key
  simpa using k

end ExtensionData

end FactorizationHomology.Bridge.DiskFunctor

end
