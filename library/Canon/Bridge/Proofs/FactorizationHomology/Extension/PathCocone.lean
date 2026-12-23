/-
Cocones on disks over an object with an action of isotopies.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskFunctor
import Mathlib.Topology.Homotopy.Product

/-!
# Cocones with an action of paths

A cocone on the objects over `M` together with an action of the path classes of maps to `M` is
what a functor that extends a functor on disks gives at `M`.

* `DiskFunctor.PathCocone`: these cocones; their maps commute with the actions.
* `PathCocone.postcomp`, `PathCocone.precomp`: composition with a functor out of the vertex and
  with a morphism to `M`.
* `PathCocone.pathIso`: the isomorphism of composites with the two ends of a path.
* `PathCocone.precompComp`, `PathCocone.postcompPrecomp`, `PathCocone.postcompComp`: the
  comparisons between iterated compositions.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe vE uE vE' uE' v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor.{v, u} hC P) (M : C)

/-- A cocone on the objects over `M` with an action of the path classes of maps to `M`. -/
structure PathCocone (E : Type uE) [Category.{vE} E] where
  /-- The cocone on the strict factorisations. -/
  cocone : F.SliceCocone M E
  /-- The action of the path classes. -/
  action : cocone.PathAction

namespace PathCocone

variable {F} {M} {E : Type uE} [Category.{vE} E]

/-- A map of cocones that commutes with the actions. -/
structure Hom (G G' : F.PathCocone M E) where
  /-- The map of cocones. -/
  hom : G.cocone ⟶ G'.cocone
  move_comm : ∀ (D : {D : C // P D}) {f g : D.1 ⟶ M} (γ : Path f g),
    G.action.move D γ ≫ hom.app D g = hom.app D f ≫ G'.action.move D γ

attribute [reassoc] Hom.move_comm

/-- The cocones with an action form a category. -/
instance : Category (F.PathCocone M E) where
  Hom := Hom
  id G := ⟨𝟙 _, fun D f g γ => by simp⟩
  comp m m' := ⟨m.hom ≫ m'.hom, fun D f g γ => by
    rw [SliceCocone.comp_app, SliceCocone.comp_app, m.move_comm_assoc, m'.move_comm,
      Category.assoc]⟩
  id_comp m := by cases m; simp
  comp_id m := by cases m; simp
  assoc m m' m'' := by cases m; cases m'; cases m''; simp

@[ext]
theorem hom_ext {G G' : F.PathCocone M E} {m m' : G ⟶ G'}
    (h : ∀ D f, m.hom.app D f = m'.hom.app D f) : m = m' := by
  cases m
  cases m'
  congr 1
  ext1
  exact h _ _

@[simp]
theorem id_app (G : F.PathCocone M E) (D : {D : C // P D}) (f : D.1 ⟶ M) :
    (𝟙 G : G ⟶ G).hom.app D f = 𝟙 _ :=
  rfl

@[simp]
theorem comp_app {G G' G'' : F.PathCocone M E} (m : G ⟶ G') (m' : G' ⟶ G'')
    (D : {D : C // P D}) (f : D.1 ⟶ M) : (m ≫ m').hom.app D f = m.hom.app D f ≫ m'.hom.app D f :=
  rfl

/-- An isomorphism of cocones with an action from isomorphisms of the legs. -/
def isoMk {G G' : F.PathCocone M E} (e : ∀ D f, G.cocone.leg D f ≅ G'.cocone.leg D f)
    (comm : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M)
      (w : a ≫ f' = f), (e D f).hom ≫ (G'.cocone.cell a f' f w).hom =
        (G.cocone.cell a f' f w).hom ≫
          Functor.whiskerLeft ((F.map D D').obj ⟨a⟩) (e D' f').hom)
    (move : ∀ (D : {D : C // P D}) {f g : D.1 ⟶ M} (γ : Path f g),
      G.action.move D γ ≫ (e D g).hom = (e D f).hom ≫ G'.action.move D γ) : G ≅ G' where
  hom := ⟨⟨fun D f => (e D f).hom, comm⟩, move⟩
  inv := ⟨⟨fun D f => (e D f).inv, fun a f' f w => by
    rw [Iso.inv_comp_eq, ← Category.assoc, comm a f' f w, Category.assoc,
      ← Functor.whiskerLeft_comp, Iso.hom_inv_id, Functor.whiskerLeft_id']
    exact (Category.comp_id _).symm⟩, fun D f g γ => by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (move D γ).symm⟩
  hom_inv_id := hom_ext fun D f => (e D f).hom_inv_id
  inv_hom_id := hom_ext fun D f => (e D f).inv_hom_id

/-- The leg components of an isomorphism. -/
def appIso {G G' : F.PathCocone M E} (e : G ≅ G') (D : {D : C // P D}) (f : D.1 ⟶ M) :
    G.cocone.leg D f ≅ G'.cocone.leg D f where
  hom := e.hom.hom.app D f
  inv := e.inv.hom.app D f
  hom_inv_id := by rw [← comp_app, e.hom_inv_id, id_app]
  inv_hom_id := by rw [← comp_app, e.inv_hom_id, id_app]

/-! ### Composition with a functor out of the vertex -/

variable {E' : Type uE'} [Category.{vE'} E']

/-- A cocone on strict factorisations composed with a functor out of the vertex. -/
def postcompCocone (G : F.SliceCocone M E) (Φ : E ⥤ E') : F.SliceCocone M E' where
  leg D f := G.leg D f ⋙ Φ
  cell a f' f w := Functor.isoWhiskerRight (G.cell a f' f w) Φ ≪≫ Functor.associator _ _ _
  cell_comp a b c f'' f' f hc h' h h'' x := by
    change (Φ.map ((G.cell a f' f h).hom.app x) ≫ 𝟙 _) ≫
        Φ.map ((G.cell b f'' f' h').hom.app _) ≫ 𝟙 _ =
      (Φ.map ((G.cell c f'' f h'').hom.app x) ≫ 𝟙 _) ≫
        Φ.map ((G.leg _ f'').map ((F.mapComp a b c hc).hom.app x))
    refine Eq.trans (congrArg (· ≫ _) (Category.comp_id _)) ?_
    refine Eq.trans ?_ ((congrArg Φ.map (G.cell_comp a b c f'' f' f hc h' h h'' x)).trans ?_)
    · exact (congrArg _ (Category.comp_id _)).trans (Φ.map_comp _ _).symm
    · exact (Φ.map_comp _ _).trans (congrArg (· ≫ _) (Category.comp_id _).symm)

theorem act_postcompCocone (G : F.SliceCocone M E) (Φ : E ⥤ E') {X D : {D : C // P D}}
    {a a' : X.1 ⟶ D.1} (α : Path a a') (f : D.1 ⟶ M) {h h' : X.1 ⟶ M} (w : a ≫ f = h)
    (w' : a' ≫ f = h') :
    (postcompCocone G Φ).act α f w w' = Functor.whiskerRight (G.act α f w w') Φ := by
  ext x
  simp [SliceCocone.act_app, postcompCocone]

theorem push_postcompCocone (G : F.SliceCocone M E) (Φ : E ⥤ E') {X D : {D : C // P D}}
    (r : X.1 ⟶ D.1) {e e' : D.1 ⟶ M} (φ : G.leg D e ⟶ G.leg D e') {h h' : X.1 ⟶ M}
    (w : r ≫ e = h) (w' : r ≫ e' = h') :
    (postcompCocone G Φ).push r (Functor.whiskerRight φ Φ) w w' =
      Functor.whiskerRight (G.push r φ w w') Φ := by
  ext x
  simp [SliceCocone.push_app, postcompCocone]

/-- A cocone composed with a functor out of the vertex. -/
def postcomp (G : F.PathCocone M E) (Φ : E ⥤ E') : F.PathCocone M E' where
  cocone := postcompCocone G.cocone Φ
  action :=
    { move := fun D {f g} γ => Functor.whiskerRight (G.action.move D γ) Φ
      move_congr := fun D {f g γ γ'} h => by rw [G.action.move_congr D h]
      move_refl := fun D f => by rw [G.action.move_refl]; exact Functor.whiskerRight_id' _
      move_trans := fun D {f g h} γ γ' => by
        rw [G.action.move_trans]
        exact Functor.whiskerRight_comp _ _ _
      move_postcomp := fun {X D a a'} α f {h h'} w w' => by
        rw [G.action.move_postcomp α f w w', act_postcompCocone]
      move_precomp := fun {X D} a {f f'} γ {h h'} w w' => by
        rw [G.action.move_precomp a γ w w', push_postcompCocone] }

/-- A map of cocones composed with a functor out of the vertex. -/
def postcompMap {G G' : F.PathCocone M E} (m : G ⟶ G') (Φ : E ⥤ E') :
    G.postcomp Φ ⟶ G'.postcomp Φ where
  hom :=
    { app := fun D f => Functor.whiskerRight (m.hom.app D f) Φ
      comm := fun {D D'} a f' f w => by
        ext x
        have h := NatTrans.congr_app (m.hom.comm a f' f w) x
        simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h
        change Φ.map _ ≫ Φ.map _ ≫ 𝟙 _ = (Φ.map _ ≫ 𝟙 _) ≫ Φ.map _
        exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Φ.map_comp _ _).symm).trans
          ((congrArg Φ.map h).trans ((Φ.map_comp _ _).trans
            (congrArg (· ≫ _) (Category.comp_id _).symm))) }
  move_comm D f g γ := by
    change Functor.whiskerRight _ Φ ≫ Functor.whiskerRight _ Φ =
      Functor.whiskerRight _ Φ ≫ Functor.whiskerRight _ Φ
    rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp, m.move_comm D γ]

/-- An isomorphism of cocones composed with a functor out of the vertex. -/
def postcompMapIso {G G' : F.PathCocone M E} (e : G ≅ G') (Φ : E ⥤ E') :
    G.postcomp Φ ≅ G'.postcomp Φ where
  hom := postcompMap e.hom Φ
  inv := postcompMap e.inv Φ
  hom_inv_id := hom_ext fun D f => (Functor.isoWhiskerRight (appIso e D f) Φ).hom_inv_id
  inv_hom_id := hom_ext fun D f => (Functor.isoWhiskerRight (appIso e D f) Φ).inv_hom_id

/-- Composing with two functors in turn. -/
def postcompComp {E'' : Type*} [Category E''] (G : F.PathCocone M E) (Φ : E ⥤ E')
    (Ψ : E' ⥤ E'') : (G.postcomp Φ).postcomp Ψ ≅ G.postcomp (Φ ⋙ Ψ) :=
  isoMk (fun _ _ => Functor.associator _ _ _)
    (fun _ _ _ _ => by ext x; simp [postcomp, postcompCocone])
    (fun D f g γ => by
      ext x
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- A cocone composed with the identity of its vertex. -/
def postcompId (G : F.PathCocone M E) : G.postcomp (𝟭 E) ≅ G :=
  isoMk (fun _ _ => Functor.rightUnitor _)
    (fun _ _ _ _ => by ext x; simp [postcomp, postcompCocone])
    (fun D f g γ => by
      ext x
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-! ### Composition with a morphism to `M` -/

variable {N N' : C}

/-- A cocone on strict factorisations composed with a morphism. -/
def precompCocone (G : F.SliceCocone N E) (f : M ⟶ N) : F.SliceCocone M E where
  leg D e := G.leg D (e ≫ f)
  cell a e' e w := G.cell a (e' ≫ f) (e ≫ f) (by rw [← w, Category.assoc])
  cell_comp a b c e'' e' e hc h' h h'' x := G.cell_comp a b c _ _ _ hc _ _ _ x

/-- A cocone composed with a morphism. -/
def precomp (G : F.PathCocone N E) (f : M ⟶ N) : F.PathCocone M E where
  cocone := precompCocone G.cocone f
  action :=
    { move := fun D {e e'} γ => G.action.move D (pathPostcomp hC γ f rfl rfl)
      move_congr := fun D {e e' γ γ'} h =>
        G.action.move_congr D (h.map ⟨_, (hC _ _ _).comp (continuous_id.prodMk continuous_const)⟩)
      move_refl := fun D e => (congrArg _ (Path.ext rfl)).trans (G.action.move_refl D (e ≫ f))
      move_trans := fun D {e e' e''} γ γ' => by
        refine Eq.trans (congrArg _ (Path.ext (funext fun t => ?_))) (G.action.move_trans D _ _)
        simp only [pathPostcomp_apply, Path.trans_apply]
        split_ifs <;> rfl
      move_postcomp := fun {X D b b'} α e {h h'} w w' => by
        refine (congrArg _ (Path.ext (funext fun t => ?_))).trans
          (G.action.move_postcomp α (e ≫ f) (by rw [← w, Category.assoc])
            (by rw [← w', Category.assoc]))
        exact Category.assoc _ _ _
      move_precomp := fun {X D} a {e e'} γ {h h'} w w' => by
        refine (congrArg _ (Path.ext (funext fun t => ?_))).trans
          (G.action.move_precomp a (pathPostcomp hC γ f rfl rfl) (by rw [← w, Category.assoc])
            (by rw [← w', Category.assoc]))
        exact Category.assoc _ _ _ }

/-- A map of cocones composed with a morphism. -/
def precompMap {G G' : F.PathCocone N E} (m : G ⟶ G') (f : M ⟶ N) :
    G.precomp f ⟶ G'.precomp f where
  hom := { app := fun D e => m.hom.app D (e ≫ f), comm := fun a _ _ _ => m.hom.comm a _ _ _ }
  move_comm D _ _ _ := m.move_comm D _

/-- An isomorphism of cocones composed with a morphism. -/
def precompMapIso {G G' : F.PathCocone N E} (e : G ≅ G') (f : M ⟶ N) :
    G.precomp f ≅ G'.precomp f where
  hom := precompMap e.hom f
  inv := precompMap e.inv f
  hom_inv_id := hom_ext fun D a => (appIso e D (a ≫ f)).hom_inv_id
  inv_hom_id := hom_ext fun D a => (appIso e D (a ≫ f)).inv_hom_id

theorem cell_eqToHom (G : F.SliceCocone N E) {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1)
    {f f₁ : D.1 ⟶ N} {f' f₁' : D'.1 ⟶ N} (w : a ≫ f' = f) (w₁ : a ≫ f₁' = f₁) (h : f = f₁)
    (h' : f' = f₁') :
    eqToHom (congrArg (G.leg D) h) ≫ (G.cell a f₁' f₁ w₁).hom =
      (G.cell a f' f w).hom ≫
        Functor.whiskerLeft ((F.map D D').obj ⟨a⟩) (eqToHom (congrArg (G.leg D') h')) := by
  subst h h'
  simp

theorem move_eqToHom (G : F.PathCocone N E) (D : {D : C // P D}) {f g f₁ g₁ : D.1 ⟶ N}
    (γ : Path f g) (γ₁ : Path f₁ g₁) (hf : f = f₁) (hg : g = g₁) (h : ∀ t, γ t = γ₁ t) :
    G.action.move D γ ≫ eqToHom (congrArg (G.cocone.leg D) hg) =
      eqToHom (congrArg (G.cocone.leg D) hf) ≫ G.action.move D γ₁ := by
  subst hf hg
  obtain rfl : γ = γ₁ := Path.ext (funext h)
  simp

/-- Composing with two morphisms in turn. -/
def precompComp (G : F.PathCocone N' E) (f : M ⟶ N) (g : N ⟶ N') (h : M ⟶ N') (w : f ≫ g = h) :
    G.precomp h ≅ (G.precomp g).precomp f :=
  isoMk (fun D e => eqToIso (congrArg (G.cocone.leg D)
      ((congrArg (e ≫ ·) w.symm).trans (Category.assoc e f g).symm)))
    (fun a e' e _ => cell_eqToHom G.cocone a _ _
      ((congrArg (e ≫ ·) w.symm).trans (Category.assoc e f g).symm)
      ((congrArg (e' ≫ ·) w.symm).trans (Category.assoc e' f g).symm))
    (fun D e e' γ => move_eqToHom G D _ _
      ((congrArg (e ≫ ·) w.symm).trans (Category.assoc e f g).symm)
      ((congrArg (e' ≫ ·) w.symm).trans (Category.assoc e' f g).symm) fun t => by
      simp only [pathPostcomp_apply]
      rw [Category.assoc, w])

/-- Composition with a functor and with a morphism commute. -/
def postcompPrecomp (G : F.PathCocone N E) (f : M ⟶ N) (Φ : E ⥤ E') :
    (G.postcomp Φ).precomp f ≅ (G.precomp f).postcomp Φ :=
  isoMk (fun _ _ => Iso.refl _)
    (fun _ _ _ _ => by ext x; simp [postcomp, precomp, postcompCocone, precompCocone])
    (fun D e e' γ => by
      ext x
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- A cocone composed with the identity. -/
def precompId (G : F.PathCocone M E) : G.precomp (𝟙 M) ≅ G :=
  isoMk (fun D e => eqToIso (congrArg (G.cocone.leg D) (Category.comp_id e)))
    (fun a e' e _ => cell_eqToHom G.cocone a _ _ (Category.comp_id e) (Category.comp_id e'))
    (fun D e e' _ => move_eqToHom G D _ _ (Category.comp_id e) (Category.comp_id e') fun _ =>
      Category.comp_id _)

/-- The map between composites with the two ends of a path of morphisms. -/
def pathHom (G : F.PathCocone N E) {f g : M ⟶ N} (γ : Path f g) : G.precomp f ⟶ G.precomp g where
  hom :=
    { app := fun D e => G.action.move D (pathPrecomp hC e γ rfl rfl)
      comm := fun {D D'} a e' e w => by
        have h : G.action.move D (pathPrecomp hC e γ rfl rfl) =
            G.cocone.push a (G.action.move D' (pathPrecomp hC e' γ rfl rfl))
              (by rw [← w, Category.assoc]) (by rw [← w, Category.assoc]) := by
          refine (congrArg _ (Path.ext (funext fun t => ?_))).trans
            (G.action.move_precomp a (pathPrecomp hC e' γ rfl rfl) _ _)
          simp only [pathPrecomp_apply]
          rw [← w, Category.assoc]
        change G.action.move D (pathPrecomp hC e γ rfl rfl) ≫ (G.cocone.cell a _ _ _).hom = _
        rw [h]
        simp only [SliceCocone.push, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl }
  move_comm D e e' δ := by
    change G.action.move D (pathPostcomp hC δ f rfl rfl) ≫
      G.action.move D (pathPrecomp hC e' γ rfl rfl) =
        G.action.move D (pathPrecomp hC e γ rfl rfl) ≫
          G.action.move D (pathPostcomp hC δ g rfl rfl)
    rw [← G.action.move_trans, ← G.action.move_trans]
    refine G.action.move_congr D ?_
    have h₁ : Path.Homotopic ((δ.prod (Path.refl f)).trans ((Path.refl e').prod γ)) (δ.prod γ) := by
      rw [Path.trans_prod_eq_prod_trans]
      exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl δ) (Path.Homotopy.reflTrans γ)⟩
    have h₂ : Path.Homotopic ((Path.refl e).prod γ |>.trans (δ.prod (Path.refl g))) (δ.prod γ) := by
      rw [Path.trans_prod_eq_prod_trans]
      exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.reflTrans δ) (Path.Homotopy.transRefl γ)⟩
    have h₃ := (h₁.trans h₂.symm).map ⟨_, hC D.1 M N⟩
    simp only [Path.map_trans] at h₃
    exact h₃

end PathCocone

end FactorizationHomology.Bridge.DiskFunctor

end
