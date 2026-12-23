/-
Cocones with legs replaced by isomorphic functors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone

/-!
# Replacing the legs of a cocone

* `DiskFunctor.PathCocone.replace`, `DiskFunctor.PathCocone.replaceIso`: a cocone with the legs
  replaced by isomorphic functors, and the isomorphism with the cocone.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.PathCocone

universe vE uE v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {M : C}
  {E : Type uE} [Category.{vE} E] (G : F.PathCocone M E)
  {L : ∀ D : {D : C // P D}, (D.1 ⟶ M) → (F.obj D ⥤ E)} (e : ∀ D f, L D f ≅ G.cocone.leg D f)

/-- The comparisons of the replaced legs. -/
def replaceCocone : F.SliceCocone M E where
  leg := L
  cell a f' f w := e _ f ≪≫ G.cocone.cell a f' f w ≪≫ Functor.isoWhiskerLeft _ (e _ f').symm
  cell_comp a b c f'' f' f hc h' h h'' x := by
    have h₁ := G.cocone.cell_comp a b c f'' f' f hc h' h h'' x
    have h₂ := (e _ f'').inv.naturality ((F.mapComp a b c hc).hom.app x)
    exact comp_paste ((e _ f).app x) ((e _ f').app _) h₁ h₂
where
  comp_paste {A : Type uE} [Category.{vE} A] {l₀ g₀ l₁ g₁ p q l g : A}
      (u₀ : l₀ ≅ g₀) (u₁ : l₁ ≅ g₁) {ca : g₀ ⟶ g₁} {cb : g₁ ⟶ p} {cc : g₀ ⟶ g} {Gm : g ⟶ p}
      {ip : p ⟶ q} {ig : g ⟶ l} {Lm : l ⟶ q}
      (h₁ : ca ≫ cb = cc ≫ Gm) (h₂ : Gm ≫ ip = ig ≫ Lm) :
      (u₀.hom ≫ ca ≫ u₁.inv) ≫ (u₁.hom ≫ cb ≫ ip) = (u₀.hom ≫ cc ≫ ig) ≫ Lm := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h₁, h₂]

theorem act_replaceCocone {X D : {D : C // P D}} {a a' : X.1 ⟶ D.1} (α : Path a a')
    (f : D.1 ⟶ M) {h h' : X.1 ⟶ M} (w : a ≫ f = h) (w' : a' ≫ f = h') :
    (replaceCocone G e).act α f w w' =
      (e X h).hom ≫ G.cocone.act α f w w' ≫ (e X h').inv := by
  ext x
  have hn := (e D f).inv.naturality
    (((F.map X D).map (X := ⟨a⟩) (Y := ⟨a'⟩) (Path.Homotopic.Quotient.mk α)).app x)
  simp only [SliceCocone.act_app, NatTrans.comp_app, replaceCocone, Iso.trans_hom, Iso.trans_inv,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.whiskerLeft_app, Category.assoc]
  rw [← reassoc_of% hn, Iso.inv_hom_id_app_assoc]

theorem push_replaceCocone {X D : {D : C // P D}} (r : X.1 ⟶ D.1) {f f' : D.1 ⟶ M}
    (φ : G.cocone.leg D f ⟶ G.cocone.leg D f') {h h' : X.1 ⟶ M} (w : r ≫ f = h)
    (w' : r ≫ f' = h') :
    (replaceCocone G e).push r ((e D f).hom ≫ φ ≫ (e D f').inv) w w' =
      (e X h).hom ≫ G.cocone.push r φ w w' ≫ (e X h').inv := by
  ext x
  simp [SliceCocone.push_app, replaceCocone]

theorem conj_id {A : Type*} [Category A] {l g : A} (u : l ≅ g) : u.hom ≫ 𝟙 g ≫ u.inv = 𝟙 l := by
  simp

theorem conj_comp {A : Type*} [Category A] {l g l' g' l'' g'' : A} {m : g ⟶ g'} {m' : g' ⟶ g''}
    (u : l ≅ g) (u' : l' ≅ g') (u'' : l'' ≅ g'') :
    u.hom ≫ (m ≫ m') ≫ u''.inv = (u.hom ≫ m ≫ u'.inv) ≫ u'.hom ≫ m' ≫ u''.inv := by
  simp

/-- A cocone with the legs replaced. -/
def replace : F.PathCocone M E where
  cocone := replaceCocone G e
  action :=
    { move := fun D {f g} γ => (e D f).hom ≫ G.action.move D γ ≫ (e D g).inv
      move_congr := fun D {f g γ γ'} h => by rw [G.action.move_congr D h]
      move_refl := fun D f =>
        (congrArg (fun t => (e D f).hom ≫ t ≫ (e D f).inv) (G.action.move_refl D f)).trans
          (conj_id (e D f))
      move_trans := fun D {f g h} γ γ' =>
        (congrArg (fun t => (e D f).hom ≫ t ≫ (e D h).inv) (G.action.move_trans D γ γ')).trans
          (conj_comp (e D f) (e D g) (e D h))
      move_postcomp := fun {X D a a'} α f {h h'} w w' =>
        (congrArg (fun t => (e X h).hom ≫ t ≫ (e X h').inv)
          (G.action.move_postcomp α f w w')).trans (act_replaceCocone G e α f w w').symm
      move_precomp := fun {X D} a {f f'} γ {h h'} w w' =>
        (congrArg (fun t => (e X h).hom ≫ t ≫ (e X h').inv)
          (G.action.move_precomp a γ w w')).trans (push_replaceCocone G e a _ w w').symm }

/-- A cocone with the legs replaced is isomorphic to it. -/
def replaceIso : replace G e ≅ G :=
  isoMk e
    (fun a f' f w => by
      ext x
      simp [replace, replaceCocone])
    fun D {f g} γ => by
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (e D g).inv_hom_id).trans (Category.comp_id _))))

end FactorizationHomology.Bridge.DiskFunctor.PathCocone

end
