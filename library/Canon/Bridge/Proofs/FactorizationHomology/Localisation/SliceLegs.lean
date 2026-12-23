/-
The cocone with an action of paths that a cocone on the data over an object gives.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.OneMember
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceReading

/-!
# Cocones on the part over an object

* `SliceReading.legFun`, `SliceReading.edgeIso`: the functor at a morphism to `M` and the
  isomorphism at a morphism over `M` of a cocone on the data.
* `SliceReading.edgeIso_comp`: the equation at a triangle.
* `SliceReading.pathCocone`: the resulting cocone with an action of paths.
-/

universe w

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam DiskFunctor LinearStructure

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P} {K : SSet.{w + 2}} {L : F.LinearStructure k}
  {Large : C → Prop} {hP : ∀ D : {D : C // P D}, ¬ Large D.1} {M : C} {T : CellMap k K}

/-- Two constant paths have constant composite. -/
theorem trans_apply_const {Y : Type*} [TopologicalSpace Y] {a b c v : Y} {p : Path a b}
    {q : Path b c} (hp : ∀ t, p t = v) (hq : ∀ t, q t = v) (t : unitInterval) :
    (p.trans q) t = v := by
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-- An equation at transported ends. -/
theorem comp_eq_of_transported {A : Type*} [Category A] {a b c b' c' : A} (u : a ⟶ b)
    (p : b = b') (v' : b' ⟶ c') (v : b ⟶ c) (q : c = c') (m : a ⟶ c')
    (hv : v' = eqToHom p.symm ≫ v ≫ eqToHom q) (key : u ≫ v = m ≫ eqToHom q.symm) :
    (u ≫ eqToHom p) ≫ v' = m := by
  subst p q hv
  simpa using key

namespace DiskFunctor

/-- The isomorphism of a constant path is a transport. -/
theorem map_app_const {D D' : {D : C // P D}} {a a' : D.1 ⟶ D'.1} (α : Path a a')
    (hα : ∀ t, α t = a) (x : F.obj D)
    (e : ((F.map D D').obj ⟨a⟩).obj x = ((F.map D D').obj ⟨a'⟩).obj x) :
    ((F.map D D').map (X := ⟨a⟩) (Y := ⟨a'⟩) (Path.Homotopic.Quotient.mk α)).app x =
      eqToHom e := by
  obtain rfl : a = a' := ((hα 1).symm.trans α.target)
  obtain rfl : α = Path.refl a := Path.ext (funext hα)
  exact (NatTrans.congr_app ((F.map D D').map_id ⟨a⟩) x).trans (eqToHom_refl _ _).symm

theorem map_app_cast {D D' : {D : C // P D}} {a a' b : D.1 ⟶ D'.1} (α : Path a a')
    (w₀ : b = a') (x : F.obj D) :
    ((F.map D D').map (X := ⟨a⟩) (Y := ⟨b⟩)
        (Path.Homotopic.Quotient.mk (α.cast rfl w₀))).app x =
      ((F.map D D').map (X := ⟨a⟩) (Y := ⟨a'⟩) (Path.Homotopic.Quotient.mk α)).app x ≫
        eqToHom (by rw [w₀]) := by
  subst w₀
  simp

theorem IsStrictId.id_mapComp_app (hF : F.IsStrictId) {D D' : {D : C // P D}}
    (g h : D.1 ⟶ D'.1) (w₀ : 𝟙 D.1 ≫ g = h) (x : F.obj D)
    (e : ((F.map D D').obj ⟨h⟩).obj x =
      ((F.map D D').obj ⟨g⟩).obj (((F.map D D).obj ⟨𝟙 D.1⟩).obj x)) :
    (F.mapComp (𝟙 D.1) g h w₀).hom.app x = eqToHom e := by
  obtain rfl : g = h := (Category.id_comp g).symm.trans w₀
  have h' := F.mapId_comp g x
  rw [hF.mapId_eq, eqToIso.hom, eqToHom_app, eqToHom_map] at h'
  exact ((comp_eqToHom_iff _ _ _).1 h').trans (Category.id_comp _)

end DiskFunctor

namespace SliceReading

variable (R : SliceReading L Large hP M T) {E : Pr.{w, w, w + 1} k}
  (G : EdgeCocone T (single E))

/-- The functor of the morphism of a cocone at the vertex of a morphism to `M`. -/
abbrev legFun (D : {D : C // P D}) (f : D.1 ⟶ M) : F.obj D ⥤ E.carrier :=
  memb (R.obj_vertex D f) (rfl : single E = single E) (G.leg (R.vertex D f))

theorem isLinearLeg_legFun (D : {D : C // P D}) (f : D.1 ⟶ M) :
    L.IsLinearLeg (E := asPresentable E) (R.legFun G D f) := by
  obtain ⟨h₁, h₂, h₃⟩ := additive_linear_preservesColimits_oneMap (R.obj_vertex D f)
    (rfl : single E = single E) (G.leg _) (G.isUnary_leg _)
  exact ⟨h₁, h₂, h₃⟩

theorem memb_map_edge {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
    (γ : Path f (a ≫ f')) :
    memb (R.obj_vertex D f) (R.obj_vertex D' f') (T.map (R.edge a f' γ)) =
      (F.map D D').obj ⟨a⟩ :=
  memb_of_heq _ _ (R.map_edge a f' γ)

/-- The isomorphism of a cocone at a morphism over `M`. -/
def edgeIso {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
    (γ : Path f (a ≫ f')) : R.legFun G D f ≅ (F.map D D').obj ⟨a⟩ ⋙ R.legFun G D' f' :=
  membTri (R.obj_vertex D f) (R.obj_vertex D' f') rfl (R.memb_map_edge a f' γ)
    (G.cell (R.edge a f' γ))

/-- The equation at a triangle. -/
theorem edgeIso_comp {D D' D'' : {D : C // P D}} (a : D.1 ⟶ D'.1) (b : D'.1 ⟶ D''.1)
    (c : D.1 ⟶ D''.1) (f'' : D''.1 ⟶ M) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M) (α : Path c (a ≫ b))
    (β : Path f' (b ≫ f'')) (γ : Path f (a ≫ f')) (δ : Path f (c ≫ f''))
    (h : (γ.trans (pathPrecomp hC a β rfl rfl)).Homotopic
      ((δ.trans (pathPostcomp hC α f'' rfl rfl)).cast rfl (Category.assoc a b f'').symm))
    (x : F.obj D) :
    (R.edgeIso G a f' γ).hom.app x ≫
        (R.edgeIso G b f'' β).hom.app (((F.map D D').obj ⟨a⟩).obj x) =
      (R.edgeIso G c f'' δ).hom.app x ≫ (R.legFun G D'' f'').map
        (((F.map D D'').map (X := ⟨c⟩) (Y := ⟨a ≫ b⟩) (Path.Homotopic.Quotient.mk α)).app x ≫
          (F.mapComp a b (a ≫ b) rfl).hom.app x) := by
  obtain ⟨t, ht⟩ := R.triangle a b c f'' f' f α β γ δ h
  exact membTri_cocycle (R.obj_vertex D f) (R.obj_vertex D' f') (R.obj_vertex D'' f'') rfl
    (T.cell t) _ _ _ _ ht (R.memb_map_edge a f' γ) (R.memb_map_edge b f'' β)
    (R.memb_map_edge c f'' δ) (G.cell _) (G.cell _) (G.cell _) (G.cell_comp t) x

/-! ### The action of paths -/

variable (hF : F.IsStrictId)

/-- The isomorphism of functors of a path of morphisms to `M`. -/
def move (D : {D : C // P D}) {f g : D.1 ⟶ M} (γ : Path f g) :
    R.legFun G D f ⟶ R.legFun G D g :=
  (R.edgeIso G (𝟙 D.1) g (γ.cast rfl (Category.id_comp g))).hom ≫
    eqToHom (congrArg (· ⋙ R.legFun G D g) (hF.map_id D))

theorem move_app (D : {D : C // P D}) {f g : D.1 ⟶ M} (γ : Path f g) (x : F.obj D) :
    (R.move G hF D γ).app x =
      (R.edgeIso G (𝟙 D.1) g (γ.cast rfl (Category.id_comp g))).hom.app x ≫
        eqToHom (congrArg (fun Φ : F.obj D ⥤ F.obj D => (R.legFun G D g).obj (Φ.obj x))
          (hF.map_id D)) :=
  congrArg (_ ≫ ·) (eqToHom_app _ x)

theorem move_comp_edgeIso {D D' : {D : C // P D}} (b : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M)
    {f g : D.1 ⟶ M} (γ : Path f g) (β : Path g (b ≫ f')) (δ : Path f (b ≫ f'))
    (h : δ.Homotopic (γ.trans β)) (x : F.obj D) :
    (R.move G hF D γ).app x ≫ (R.edgeIso G b f' β).hom.app x =
      (R.edgeIso G b f' δ).hom.app x := by
  have key := R.edgeIso_comp G (𝟙 D.1) b b f' g f ((Path.refl b).cast rfl (Category.id_comp b))
    β (γ.cast rfl (Category.id_comp g)) δ
    (homotopic_cast (Path.Homotopic.trans h.symm (Path.Homotopic.trans_refl δ).symm) rfl
      (Category.id_comp _)
      (trans_apply_congr (fun _ => rfl) fun _ => Category.id_comp _)
      (trans_apply_congr (fun _ => rfl) fun _ => rfl)) x
  rw [map_app_const _ (fun _ => rfl) x (by rw [Category.id_comp]),
    hF.id_mapComp_app b _ rfl x (by rw [hF.map_id, Category.id_comp]; rfl),
    eqToHom_trans, eqToHom_map] at key
  rw [move_app]
  exact comp_eq_of_transported _ _ _ _ _ _ (app_of_eq (R.edgeIso G b f' β).hom
    (show x = ((F.map D D).obj ⟨𝟙 D.1⟩).obj x from (Functor.congr_obj (hF.map_id D) x).symm)) key

theorem edgeIso_comp_move {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) {f : D.1 ⟶ M}
    {g g' : D'.1 ⟶ M} (γ : Path f (a ≫ g)) (β : Path g g') (δ : Path f (a ≫ g'))
    (h : δ.Homotopic (γ.trans (pathPrecomp hC a β rfl rfl))) (x : F.obj D) :
    (R.edgeIso G a g γ).hom.app x ≫ (R.move G hF D' β).app (((F.map D D').obj ⟨a⟩).obj x) =
      (R.edgeIso G a g' δ).hom.app x := by
  have key := R.edgeIso_comp G a (𝟙 D'.1) a g' g f ((Path.refl a).cast rfl (Category.comp_id a))
    (β.cast rfl (Category.id_comp g')) γ δ
    (homotopic_cast (Path.Homotopic.trans h.symm (Path.Homotopic.trans_refl δ).symm) rfl
      (by rw [Category.id_comp])
      (trans_apply_congr (fun _ => rfl) fun _ => rfl)
      (trans_apply_congr (fun _ => rfl) fun _ => rfl)) x
  rw [map_app_const _ (fun _ => rfl) x (by rw [Category.comp_id]),
    hF.mapComp_id_app a _ rfl x (by rw [hF.map_id, Category.comp_id]; rfl),
    eqToHom_trans, eqToHom_map] at key
  rw [move_app, reassoc_of% key]
  simp

theorem move_refl (D : {D : C // P D}) (f : D.1 ⟶ M) (x : F.obj D) :
    (R.move G hF D (Path.refl f)).app x = 𝟙 _ := by
  have h := R.move_comp_edgeIso G hF (𝟙 D.1) f (Path.refl f)
    ((Path.refl f).cast rfl (Category.id_comp f)) ((Path.refl f).cast rfl (Category.id_comp f))
    (homotopic_cast (Path.Homotopic.refl_trans (Path.refl f)).symm rfl (Category.id_comp f)
      (fun _ => rfl) (trans_apply_congr (fun _ => rfl) fun _ => rfl)) x
  rw [← cancel_mono ((R.edgeIso G (𝟙 D.1) f _).hom.app x)]
  exact h.trans (Category.id_comp _).symm

include hF in
theorem edgeIso_congr {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
    {γ δ : Path f (a ≫ f')} (h : γ.Homotopic δ) (x : F.obj D) :
    (R.edgeIso G a f' γ).hom.app x = (R.edgeIso G a f' δ).hom.app x :=
  (R.move_comp_edgeIso G hF a f' (Path.refl f) δ γ
    (Path.Homotopic.trans h (Path.Homotopic.refl_trans δ).symm) x).symm.trans
    ((congrArg (· ≫ _) (R.move_refl G hF D f x)).trans (Category.id_comp _))

/-- The isomorphism at a morphism over `M` is that of the path followed by that of a
factorisation. -/
theorem edgeIso_eq {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
    (γ : Path f (a ≫ f')) (x : F.obj D) :
    (R.edgeIso G a f' γ).hom.app x = (R.move G hF D γ).app x ≫
      (R.edgeIso G a f' ((Path.refl (a ≫ f')).cast rfl rfl)).hom.app x :=
  (R.move_comp_edgeIso G hF a f' γ _ γ (Path.Homotopic.trans_refl γ).symm x).symm

/-- The cocone on strict factorisations. -/
def sliceCocone : F.SliceCocone M E.carrier where
  leg := R.legFun G
  cell a f' f w₀ := R.edgeIso G a f' ((Path.refl f).cast rfl w₀)
  cell_comp := fun {D D' D''} a b c f'' f' f hc h' h h'' x => by
    subst hc
    have key := R.edgeIso_comp G a b (a ≫ b) f'' f' f (Path.refl _)
      ((Path.refl f').cast rfl h') ((Path.refl f).cast rfl h) ((Path.refl f).cast rfl h'')
      (homotopic_cast (Path.Homotopic.refl (Path.refl f)) rfl
        (by rw [← h, ← h'])
        (trans_apply_const (fun _ => rfl) fun _ => h)
        (trans_apply_const (fun _ => rfl) fun _ => h'')) x
    refine key.trans (congrArg (fun m => _ ≫ (R.legFun G D'' f'').map m) ?_)
    exact (congrArg (· ≫ _) (map_app_const _ (fun _ => rfl) x rfl)).trans (Category.id_comp _)

/-- The cocone with an action of paths of a cocone on the data. -/
def pathCocone : F.PathCocone M E.carrier where
  cocone := R.sliceCocone G
  action :=
    { move := fun D {_ _} γ => R.move G hF D γ
      move_congr := fun D {f g γ γ'} h => NatTrans.ext (funext fun x => by
        rw [move_app, move_app, R.edgeIso_congr G hF _ _ (h.pathCast rfl (Category.id_comp g)) x])
      move_refl := fun D f => NatTrans.ext (funext (R.move_refl G hF D f))
      move_trans := fun D {f g h} γ γ' => NatTrans.ext (funext fun x => by
        have key := R.move_comp_edgeIso G hF (𝟙 D.1) h γ (γ'.cast rfl (Category.id_comp h))
          ((γ.trans γ').cast rfl (Category.id_comp h))
          (homotopic_cast (Path.Homotopic.refl (γ.trans γ')) rfl (Category.id_comp h)
            (fun _ => rfl) (trans_apply_congr (fun _ => rfl) fun _ => rfl)) x
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (R.move_app G hF D γ' x)).symm
        rw [move_app R G hF D (γ.trans γ'), reassoc_of% key])
      move_postcomp := fun {X D a a'} α f {h h'} w₀ w₁ => NatTrans.ext (funext fun x => by
        let Q := pathPostcomp hC α f w₀ w₁
        have key := R.edgeIso_comp G a' (𝟙 D.1) a f f h (α.cast rfl (Category.comp_id a'))
          ((Path.refl f).cast rfl (Category.id_comp f)) (Q.cast rfl w₁)
          ((Path.refl h).cast rfl w₀)
          (homotopic_cast (Path.Homotopic.trans (Path.Homotopic.trans_refl Q)
              (Path.Homotopic.refl_trans Q).symm) rfl
            (by rw [Category.id_comp, w₁])
            (trans_apply_congr (fun _ => rfl) fun _ => w₁)
            (trans_apply_congr (fun _ => rfl) fun _ => rfl)) x
        have hr := R.move_refl G hF D f (((F.map X D).obj ⟨a'⟩).obj x)
        rw [move_app] at hr
        have hq := R.move_comp_edgeIso G hF a' f Q ((Path.refl h').cast rfl w₁) (Q.cast rfl w₁)
          (homotopic_cast (Path.Homotopic.trans_refl Q).symm rfl w₁ (fun _ => rfl)
            (trans_apply_congr (fun _ => rfl) fun _ => rfl)) x
        refine Eq.trans ?_ ((R.sliceCocone G).act_app α f w₀ w₁ x).symm
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine (Iso.eq_comp_inv ((R.edgeIso G a' f ((Path.refl h').cast rfl w₁)).app x)).2 ?_
        refine hq.trans ?_
        rw [map_app_cast α (Category.comp_id a') x,
          hF.mapComp_id_app a' _ rfl x (by rw [hF.map_id, Category.comp_id]; rfl),
          Category.assoc, eqToHom_trans, Functor.map_comp, eqToHom_map,
          (comp_eqToHom_iff _ _ _).1 hr, Category.id_comp, ← Category.assoc] at key
        exact (cancel_mono _).1 key)
      move_precomp := fun {X D} a {f f'} β {h h'} w₀ w₁ => NatTrans.ext (funext fun x => by
        let Q := pathPrecomp hC a β w₀ w₁
        have h₁ := R.edgeIso_comp_move G hF a ((Path.refl h).cast rfl w₀) β (Q.cast rfl w₁)
          (homotopic_cast (Path.Homotopic.refl_trans Q).symm rfl w₁ (fun _ => rfl)
            (trans_apply_congr (fun _ => rfl) fun _ => rfl)) x
        have h₂ := R.move_comp_edgeIso G hF a f' Q ((Path.refl h').cast rfl w₁) (Q.cast rfl w₁)
          (homotopic_cast (Path.Homotopic.trans_refl Q).symm rfl w₁ (fun _ => rfl)
            (trans_apply_congr (fun _ => rfl) fun _ => rfl)) x
        refine Eq.trans ?_ ((R.sliceCocone G).push_app a (R.move G hF D β) w₀ w₁ x).symm
        refine Eq.trans ?_ (Category.assoc _ _ _)
        exact (Iso.eq_comp_inv ((R.edgeIso G a f' ((Path.refl h').cast rfl w₁)).app x)).2
          (h₂.trans h₁.symm)) }

end SliceReading

end FactorizationHomology.Bridge

end
