/-
Isomorphisms of cocones seen at chosen factorisations.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskFunctor

/-!
# Isomorphisms seen at anchors

Let every object over `M` be sent to a chosen one, its anchor, so that every factorisation lifts to
the anchors.  Isomorphisms of the legs of two cocones at the anchors which commute with the
comparisons of these lifts give an isomorphism of the cocones.

* `DiskFunctor.SliceCocone.isoMk`: isomorphisms of cocones from isomorphisms of the legs.
* `DiskFunctor.SliceCocone.exists_iso_of_anchors`: isomorphisms from the anchors.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.SliceCocone

universe vE uE v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {M : C}
  {E : Type uE} [Category.{vE} E] {G G' : F.SliceCocone M E}

/-- An isomorphism of cocones from isomorphisms of the legs. -/
def isoMk (e : ∀ D f, G.leg D f ≅ G'.leg D f)
    (comm : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M)
      (w : a ≫ f' = f), (e D f).hom ≫ (G'.cell a f' f w).hom =
        (G.cell a f' f w).hom ≫ Functor.whiskerLeft ((F.map D D').obj ⟨a⟩) (e D' f').hom) :
    G ≅ G' where
  hom := ⟨fun D f => (e D f).hom, comm⟩
  inv := ⟨fun D f => (e D f).inv, fun a f' f w => by
    rw [Iso.inv_comp_eq, ← Category.assoc, comm a f' f w, Category.assoc,
      ← Functor.whiskerLeft_comp, Iso.hom_inv_id, Functor.whiskerLeft_id']
    exact (Category.comp_id _).symm⟩
  hom_inv_id := hom_ext fun D f => (e D f).hom_inv_id
  inv_hom_id := hom_ext fun D f => (e D f).inv_hom_id

/-- Isomorphisms at anchors which commute with the comparisons of the lifted factorisations give
an isomorphism of cocones. -/
theorem exists_iso_of_anchors (A : ∀ D : {D : C // P D}, (D.1 ⟶ M) → {D : C // P D})
    (anchor : ∀ D f, (A D f).1 ⟶ M) (l : ∀ D f, D.1 ⟶ (A D f).1)
    (hl : ∀ D f, l D f ≫ anchor D f = f)
    (e : ∀ D f, G.leg (A D f) (anchor D f) ≅ G'.leg (A D f) (anchor D f))
    (he : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M),
      a ≫ f' = f → ∃ (b : (A D f).1 ⟶ (A D' f').1) (hb : b ≫ anchor D' f' = anchor D f),
        l D f ≫ b = a ≫ l D' f' ∧ (e D f).hom ≫ (G'.cell b _ _ hb).hom =
          (G.cell b _ _ hb).hom ≫
            Functor.whiskerLeft ((F.map (A D f) (A D' f')).obj ⟨b⟩) (e D' f').hom) :
    Nonempty (G ≅ G') := by
  let θ : ∀ D f, G.leg D f ≅ G'.leg D f := fun D f =>
    G.cell (l D f) _ _ (hl D f) ≪≫ Functor.isoWhiskerLeft _ (e D f) ≪≫
      (G'.cell (l D f) _ _ (hl D f)).symm
  refine ⟨isoMk θ fun {D D'} a f' f w => ?_⟩
  obtain ⟨b, hb, hc, hcell⟩ := he a f' f w
  refine NatTrans.ext (funext fun x => ?_)
  have hm : (l D f ≫ b) ≫ anchor D' f' = f := by rw [Category.assoc, hb, hl]
  have p₁ := G.cell_comp (l D f) b (l D f ≫ b) (anchor D' f') (anchor D f) f rfl hb (hl D f) hm x
  have p₂ := G.cell_comp a (l D' f') (l D f ≫ b) (anchor D' f') f' f hc.symm (hl D' f') w hm x
  have q₁ := G'.cell_comp (l D f) b (l D f ≫ b) (anchor D' f') (anchor D f) f rfl hb (hl D f) hm x
  have q₂ := G'.cell_comp a (l D' f') (l D f ≫ b) (anchor D' f') f' f hc.symm (hl D' f') w hm x
  have hy := congrArg (fun η => η.app (((F.map D (A D f)).obj ⟨l D f⟩).obj x)) hcell
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hy
  rw [← cancel_mono ((G'.cell (l D' f') _ _ (hl D' f')).hom.app (((F.map D D').obj ⟨a⟩).obj x))]
  simp only [θ, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id, q₂, reassoc_of% p₂]
  rw [← cancel_epi ((G.cell (l D f) _ _ (hl D f)).inv.app x)]
  have q₁' : (G'.cell (l D f ≫ b) (anchor D' f') f hm).hom.app x =
      (G'.cell (l D f) _ _ (hl D f)).hom.app x ≫
        (G'.cell b _ _ hb).hom.app (((F.map D (A D f)).obj ⟨l D f⟩).obj x) ≫
        (G'.leg _ _).map ((F.mapComp (l D f) b (l D f ≫ b) rfl).inv.app x) := by
    rw [reassoc_of% q₁, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.comp_id]
  have p₁' : (G.cell (l D f ≫ b) (anchor D' f') f hm).hom.app x =
      (G.cell (l D f) _ _ (hl D f)).hom.app x ≫
        (G.cell b _ _ hb).hom.app (((F.map D (A D f)).obj ⟨l D f⟩).obj x) ≫
        (G.leg _ _).map ((F.mapComp (l D f) b (l D f ≫ b) rfl).inv.app x) := by
    rw [reassoc_of% p₁, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.comp_id]
  rw [q₁', p₁']
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% hy]
  congr 1
  rw [← Functor.map_comp, ← Functor.map_comp_assoc]
  exact ((e D' f').hom.naturality _).symm

end FactorizationHomology.Bridge.DiskFunctor.SliceCocone

end
