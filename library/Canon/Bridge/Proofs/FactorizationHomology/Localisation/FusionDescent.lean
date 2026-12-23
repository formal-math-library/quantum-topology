/-
Cocones descended along universal morphisms.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Transport

/-!
# Descent of cocones along fusions

Let every object `D` of `C'` with a property carry a morphism `src D ⟶ Φ D` of `C` through which
the morphisms between the `D` lift uniquely, and let composition with the functor of this
morphism be bijective on the maps between a class of functors out of the value at `Φ D`.  Then a
cocone on the sources whose legs factor through these functors descends to a cocone on the `D`,
and so does a map of cocones.

* `DiskFunctor.FusionSystem`: the morphisms.
* `DiskFunctor.FusionSystem.exists_descent`: the descended cocone.
* `exists_hom`: maps of descended cocones.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe vE uE w vC uC vC' uC'

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {hC' : ContinuousComp C'} {P : C → Prop}

section Square

variable (F : DiskFunctor.{w, w + 1} hC P)

/-- The comparison of the two functors of a commuting square. -/
def squareIso {X Y X' Y' : {D : C // P D}} (f : X.1 ⟶ X'.1) (g : X'.1 ⟶ Y'.1) (p : X.1 ⟶ Y.1)
    (q : Y.1 ⟶ Y'.1) (h : f ≫ g = p ≫ q) :
    (F.map X X').obj ⟨f⟩ ⋙ (F.map X' Y').obj ⟨g⟩ ≅
      (F.map X Y).obj ⟨p⟩ ⋙ (F.map Y Y').obj ⟨q⟩ :=
  (F.mapComp f g (p ≫ q) h).symm ≪≫ F.mapComp p q (p ≫ q) rfl

/-- The comparison of two adjacent squares is that of the outer one. -/
theorem squareIso_comp {X Y Z X' Y' Z' : {D : C // P D}} (f : X.1 ⟶ X'.1) (p : X.1 ⟶ Y.1)
    (g : X'.1 ⟶ Y'.1) (q : Y.1 ⟶ Y'.1) (f₂ : Y.1 ⟶ Z.1) (g₂ : Y'.1 ⟶ Z'.1) (r : Z.1 ⟶ Z'.1)
    (f₃ : X.1 ⟶ Z.1) (g₃ : X'.1 ⟶ Z'.1) (h₁ : p ≫ q = f ≫ g) (h₂ : f₂ ≫ r = q ≫ g₂)
    (hp : p ≫ f₂ = f₃) (hg : g ≫ g₂ = g₃) (h₃ : f₃ ≫ r = f ≫ g₃) (x : F.obj X) :
    ((F.map Z Z').obj ⟨r⟩).map ((F.mapComp p f₂ f₃ hp).hom.app x) ≫
        (F.squareIso f₂ r q g₂ h₂).hom.app (((F.map X Y).obj ⟨p⟩).obj x) ≫
          ((F.map Y' Z').obj ⟨g₂⟩).map ((F.squareIso p q f g h₁).hom.app x) =
      (F.squareIso f₃ r f g₃ h₃).hom.app x ≫
        (F.mapComp g g₂ g₃ hg).hom.app (((F.map X X').obj ⟨f⟩).obj x) := by
  have hn : p ≫ q ≫ g₂ = f ≫ g₃ := by rw [← Category.assoc, h₁, Category.assoc, hg]
  have hm : (f ≫ g) ≫ g₂ = f ≫ g₃ := by rw [Category.assoc, hg]
  have A₁ := F.mapComp_assoc p f₂ r f₃ (q ≫ g₂) (f ≫ g₃) hp h₂ h₃ hn x
  have A₂ := F.mapComp_assoc p q g₂ (f ≫ g) (q ≫ g₂) (f ≫ g₃) h₁ rfl hm hn x
  have A₃ := F.mapComp_assoc f g g₂ (f ≫ g) g₃ (f ≫ g₃) rfl hg hm rfl x
  simp only [squareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp,
    Category.assoc]
  rw [← cancel_epi ((F.mapComp f₃ r (f ≫ g₃) h₃).hom.app x), reassoc_of% A₁,
    Iso.hom_inv_id_app_assoc, reassoc_of% A₂.symm]
  erw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  rw [A₃, Iso.hom_inv_id_app_assoc]

end Square

variable (Φ : C' ⥤ C)

/-- Morphisms to the images through which the morphisms between them lift uniquely. -/
structure FusionSystem (P' : C' → Prop) (P₀ : C → Prop) where
  /-- The source. -/
  src : {D : C' // P' D} → {X : C // P₀ X}
  /-- The morphism to the image. -/
  fuse : ∀ D : {D : C' // P' D}, (src D).1 ⟶ Φ.obj D.1
  existsUnique_lift : ∀ {D D' : {D : C' // P' D}} (a : D.1 ⟶ D'.1),
    ∃! a₀ : (src D).1 ⟶ (src D').1, a₀ ≫ fuse D' = fuse D ≫ Φ.map a

namespace FusionSystem

variable {Φ} {P' : C' → Prop} {P₀ : C → Prop} (T : FusionSystem Φ P' P₀)

/-- The lift of a morphism. -/
def lift {D D' : {D : C' // P' D}} (a : D.1 ⟶ D'.1) : (T.src D).1 ⟶ (T.src D').1 :=
  (T.existsUnique_lift a).choose

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C', TopologicalSpace (X ⟶ Y)] in
theorem lift_comp {D D' : {D : C' // P' D}} (a : D.1 ⟶ D'.1) :
    T.lift a ≫ T.fuse D' = T.fuse D ≫ Φ.map a :=
  (T.existsUnique_lift a).choose_spec.1

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C', TopologicalSpace (X ⟶ Y)] in
theorem lift_lift {D D' D'' : {D : C' // P' D}} {a : D.1 ⟶ D'.1} {b : D'.1 ⟶ D''.1}
    {c : D.1 ⟶ D''.1} (h : a ≫ b = c) : T.lift a ≫ T.lift b = T.lift c :=
  (T.existsUnique_lift c).choose_spec.2 _ (by
    change (T.lift a ≫ T.lift b) ≫ T.fuse D'' = T.fuse D ≫ Φ.map c
    rw [Category.assoc, T.lift_comp b, ← Category.assoc, T.lift_comp a, Category.assoc,
      ← Φ.map_comp, h])

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C', TopologicalSpace (X ⟶ Y)] in
theorem lift_comp_map {D D' : {D : C' // P' D}} {a : D.1 ⟶ D'.1} {M : C'} {f' : D'.1 ⟶ M}
    {f : D.1 ⟶ M} (w : a ≫ f' = f) :
    T.lift a ≫ T.fuse D' ≫ Φ.map f' = T.fuse D ≫ Φ.map f := by
  rw [← Category.assoc, T.lift_comp, Category.assoc, ← Φ.map_comp, w]

variable (F : DiskFunctor.{w, w + 1} hC P)
  (hΦ : ∀ X Y : C', Continuous fun f : X ⟶ Y => Φ.map f) (hP' : ∀ X, P' X → P (Φ.obj X))
  (hId : ∀ X Y : C, Continuous fun f : X ⟶ Y => (𝟭 C).map f) (h₀ : ∀ X, P₀ X → P X)
  {E : Type uE} [Category.{vE} E]

/-- The functor of the morphism to an image. -/
abbrev fuseMap (D : {D : C' // P' D}) :
    F.obj (comapObj (𝟭 C) h₀ (T.src D)) ⥤ F.obj (comapObj Φ hP' D) :=
  (F.map (comapObj (𝟭 C) h₀ (T.src D)) (comapObj Φ hP' D)).obj ⟨T.fuse D⟩

variable {T F hP' h₀} in
omit [∀ X Y : C', TopologicalSpace (X ⟶ Y)] in
/-- An isomorphism after the morphism to an image comes from one. -/
theorem exists_preimageIso {D : {D : C' // P' D}} {G G' : F.obj (comapObj Φ hP' D) ⥤ E}
    (h₁ : Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft (T.fuseMap F hP' h₀ D) η)
    (h₂ : Function.Bijective fun η : G' ⟶ G => Functor.whiskerLeft (T.fuseMap F hP' h₀ D) η)
    (h₁' : Function.Injective fun η : G ⟶ G => Functor.whiskerLeft (T.fuseMap F hP' h₀ D) η)
    (h₂' : Function.Injective fun η : G' ⟶ G' => Functor.whiskerLeft (T.fuseMap F hP' h₀ D) η)
    (e : T.fuseMap F hP' h₀ D ⋙ G ≅ T.fuseMap F hP' h₀ D ⋙ G') :
    ∃ θ : G ≅ G', ∀ x, θ.hom.app ((T.fuseMap F hP' h₀ D).obj x) = e.hom.app x := by
  obtain ⟨η, hη⟩ := h₁.2 e.hom
  obtain ⟨θ, hθ⟩ := h₂.2 e.inv
  simp only at hη hθ
  refine ⟨⟨η, θ, h₁' ?_, h₂' ?_⟩, fun x => NatTrans.congr_app hη x⟩ <;>
    simp [Functor.whiskerLeft_comp, hη, hθ]

/-- **The descended cocone.** -/
theorem exists_descent (M : C')
    (G₀ : (F.comap (hC := hC) (𝟭 C) hId h₀).SliceCocone (Φ.obj M) E)
    (Good : ∀ D : {D : C' // P' D}, (F.obj (comapObj Φ hP' D) ⥤ E) → Prop)
    (hbij : ∀ D {G G'}, Good D G → Good D G' →
      Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft (T.fuseMap F hP' h₀ D) η)
    (hcomp : ∀ {D D' : {D : C' // P' D}} (a : D.1 ⟶ D'.1) {G}, Good D' G →
      Good D ((F.map (comapObj Φ hP' D) (comapObj Φ hP' D')).obj ⟨Φ.map a⟩ ⋙ G))
    (hleg : ∀ (D : {D : C' // P' D}) (f : D.1 ⟶ M), ∃ G, Good D G ∧
      Nonempty (T.fuseMap F hP' h₀ D ⋙ G ≅ G₀.leg (T.src D) (T.fuse D ≫ Φ.map f))) :
    ∃ (G : (F.comap (hC := hC') Φ hΦ hP').SliceCocone M E)
      (e : ∀ D f, T.fuseMap F hP' h₀ D ⋙ G.leg D f ≅
        G₀.leg (T.src D) (T.fuse D ≫ Φ.map f)),
      (∀ D f, Good D (G.leg D f)) ∧
        ∀ {D D' : {D : C' // P' D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M)
          (w : a ≫ f' = f) (x : F.obj (comapObj (𝟭 C) h₀ (T.src D))),
          (G.cell a f' f w).hom.app ((T.fuseMap F hP' h₀ D).obj x) =
            (e D f).hom.app x ≫ (G₀.cell (T.lift a) _ _ (T.lift_comp_map w)).hom.app x ≫
              (e D' f').inv.app _ ≫ (G.leg D' f').map ((F.squareIso
                (X := comapObj (𝟭 C) h₀ (T.src D)) (X' := comapObj (𝟭 C) h₀ (T.src D'))
                (Y := comapObj Φ hP' D) (Y' := comapObj Φ hP' D')
                (T.lift a) (T.fuse D') (T.fuse D) (Φ.map a) (T.lift_comp a)).hom.app x) := by
  choose leg hgood hleg using hleg
  let e (D : {D : C' // P' D}) (f : D.1 ⟶ M) := (hleg D f).some
  have hcell : ∀ {D D' : {D : C' // P' D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M)
      (w : a ≫ f' = f), ∃ θ : leg D f ≅
        (F.map (comapObj Φ hP' D) (comapObj Φ hP' D')).obj ⟨Φ.map a⟩ ⋙ leg D' f',
      ∀ x, θ.hom.app ((T.fuseMap F hP' h₀ D).obj x) =
        (e D f).hom.app x ≫ (G₀.cell (T.lift a) _ _ (T.lift_comp_map w)).hom.app x ≫
          (e D' f').inv.app _ ≫ (leg D' f').map ((F.squareIso
            (X := comapObj (𝟭 C) h₀ (T.src D)) (X' := comapObj (𝟭 C) h₀ (T.src D'))
            (Y := comapObj Φ hP' D) (Y' := comapObj Φ hP' D')
            (T.lift a) (T.fuse D') (T.fuse D) (Φ.map a) (T.lift_comp a)).hom.app x) := by
    intro D D' a f' f w
    let ψ := e D f ≪≫ G₀.cell (T.lift a) _ _ (T.lift_comp_map w) ≪≫
      Functor.isoWhiskerLeft _ (e D' f').symm ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (F.squareIso (X := comapObj (𝟭 C) h₀ (T.src D))
          (X' := comapObj (𝟭 C) h₀ (T.src D')) (Y := comapObj Φ hP' D)
          (Y' := comapObj Φ hP' D') (T.lift a) (T.fuse D') (T.fuse D) (Φ.map a) (T.lift_comp a))
          (leg D' f') ≪≫ Functor.associator _ _ _
    obtain ⟨θ, hθ⟩ := exists_preimageIso (hbij D (hgood D f) (hcomp a (hgood D' f')))
      (hbij D (hcomp a (hgood D' f')) (hgood D f)) (hbij D (hgood D f) (hgood D f)).1
      (hbij D (hcomp a (hgood D' f')) (hcomp a (hgood D' f'))).1 ψ
    refine ⟨θ, fun x => (hθ x).trans ?_⟩
    simp only [ψ]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      ((Category.id_comp _).trans (Category.comp_id _))))
  choose cell hcell using @hcell
  refine ⟨⟨leg, fun {D D'} a f' f w => @cell D D' a f' f w, ?_⟩, e, hgood,
    fun {D D'} a f' f w x => @hcell D D' a f' f w x⟩
  intro D D' D'' a b c f'' f' f hc h' h h'' x
  have key : (cell a f' f h).hom ≫ Functor.whiskerLeft _ (cell b f'' f' h').hom =
      (cell c f'' f h'').hom ≫ Functor.whiskerRight
        (((F.comap (hC := hC') Φ hΦ hP').mapComp a b c hc).hom) (leg D'' f'') ≫
          (Functor.associator _ _ _).hom := by
    refine (hbij D (hgood D f) (hcomp a (hcomp b (hgood D'' f'')))).1 ?_
    refine NatTrans.ext (funext fun y => ?_)
    change (cell a f' f h).hom.app _ ≫ (cell b f'' f' h').hom.app _ =
      (cell c f'' f h'').hom.app _ ≫ (leg D'' f'').map _ ≫ 𝟙 _
    rw [Category.comp_id, hcell, hcell, Category.assoc, Category.assoc, Category.assoc]
    erw [(cell b f'' f' h').hom.naturality, hcell]
    simp only [Category.assoc]
    erw [Iso.inv_hom_id_app_assoc]
    rw [G₀.cell_comp_assoc (T.lift a) (T.lift b) (T.lift c) _ _ _ (T.lift_lift hc)
      (T.lift_comp_map h') (T.lift_comp_map h) (T.lift_comp_map h'') y]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    erw [(e D'' f'').inv.naturality_assoc]
    refine congrArg (_ ≫ ·) (Eq.trans ?_ ((leg D'' f'').map_comp _ _))
    refine (congrArg (_ ≫ ·) ((leg D'' f'').map_comp _ _).symm).trans
      (((leg D'' f'').map_comp _ _).symm.trans ((leg D'' f'').congr_map ?_))
    exact F.squareIso_comp (X := comapObj (𝟭 C) h₀ (T.src D))
      (Y := comapObj (𝟭 C) h₀ (T.src D')) (Z := comapObj (𝟭 C) h₀ (T.src D''))
      (X' := comapObj Φ hP' D) (Y' := comapObj Φ hP' D') (Z' := comapObj Φ hP' D'')
      (T.fuse D) (T.lift a) (Φ.map a) (T.fuse D') (T.lift b) (Φ.map b) (T.fuse D'') (T.lift c)
      (Φ.map c) (T.lift_comp a) (T.lift_comp b) (T.lift_lift hc)
      ((Φ.map_comp a b).symm.trans (congrArg Φ.map hc)) (T.lift_comp c) y
  exact NatTrans.congr_app key x |>.trans (congrArg (_ ≫ ·) (Category.comp_id _))

/-- **Descended maps.**  Maps of the legs after the morphisms to the images which commute with
the comparisons come from one map of cocones. -/
theorem exists_hom {Good : ∀ D : {D : C' // P' D}, (F.obj (comapObj Φ hP' D) ⥤ E) → Prop}
    (hbij : ∀ D {G G'}, Good D G → Good D G' →
      Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft (T.fuseMap F hP' h₀ D) η)
    (hcomp : ∀ {D D' : {D : C' // P' D}} (a : D.1 ⟶ D'.1) {G}, Good D' G →
      Good D ((F.map (comapObj Φ hP' D) (comapObj Φ hP' D')).obj ⟨Φ.map a⟩ ⋙ G))
    {M : C'} {G G' : (F.comap (hC := hC') Φ hΦ hP').SliceCocone M E}
    (hG : ∀ D f, Good D (G.leg D f)) (hG' : ∀ D f, Good D (G'.leg D f))
    (η : ∀ D f, T.fuseMap F hP' h₀ D ⋙ G.leg D f ⟶ T.fuseMap F hP' h₀ D ⋙ G'.leg D f)
    (hη : ∀ {D D' : {D : C' // P' D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M)
      (w : a ≫ f' = f) (x : F.obj (comapObj (𝟭 C) h₀ (T.src D))),
      let σ := (F.squareIso (X := comapObj (𝟭 C) h₀ (T.src D))
        (X' := comapObj (𝟭 C) h₀ (T.src D')) (Y := comapObj Φ hP' D)
        (Y' := comapObj Φ hP' D') (T.lift a) (T.fuse D') (T.fuse D) (Φ.map a)
        (T.lift_comp a)).app x
      (η D f).app x ≫ (G'.cell a f' f w).hom.app _ ≫ (G'.leg D' f').map σ.inv =
        (G.cell a f' f w).hom.app _ ≫ (G.leg D' f').map σ.inv ≫ (η D' f').app _) :
    ∃ m : G ⟶ G', ∀ D f x, (m.app D f).app ((T.fuseMap F hP' h₀ D).obj x) = (η D f).app x := by
  choose m hm using fun D f => (hbij D (hG D f) (hG' D f)).2 (η D f)
  simp only at hm
  have hmx : ∀ D f x, (m D f).app ((T.fuseMap F hP' h₀ D).obj x) = (η D f).app x :=
    fun D f x => NatTrans.congr_app (hm D f) x
  refine ⟨⟨m, fun {D D'} a f' f w => ?_⟩, hmx⟩
  refine (hbij D (hG D f) (hcomp a (hG' D' f'))).1 (NatTrans.ext (funext fun x => ?_))
  change (m D f).app _ ≫ (G'.cell a f' f w).hom.app _ =
    (G.cell a f' f w).hom.app _ ≫ (m D' f').app _
  refine (cancel_mono ((G'.leg D' f').mapIso ((F.squareIso (X := comapObj (𝟭 C) h₀ (T.src D))
    (X' := comapObj (𝟭 C) h₀ (T.src D')) (Y := comapObj Φ hP' D) (Y' := comapObj Φ hP' D')
    (T.lift a) (T.fuse D') (T.fuse D) (Φ.map a) (T.lift_comp a)).app x).symm).hom).1 ?_
  rw [hmx]
  refine ((Category.assoc _ _ _).trans (hη a f' f w x)).trans
    (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  rw [← hmx D' f']
  exact (m D' f').naturality _

end FusionSystem

end FactorizationHomology.Bridge.DiskFunctor

end
