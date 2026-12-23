/-
Maps of models of the planes and the products they carry.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Reading

/-!
# Maps of models of the planes

A map from a functor on disks with a model of the planes to another one is a functor of the values
at the planes with readings of the morphisms of configurations, natural in paths and compatible
with composition. It carries products at the planes, with their laws.

## Main definitions

* `FactorizationHomology.Bridge.PlaneModelMap`: the maps; `PlaneModelMap.comp`: their composite.
* `PlaneProducts.transfer`: the products carried along a map.

## Main results

* `PlaneProducts.laws_transfer`: the laws are kept.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge

universe uA vA v u v' u' v'' u'' vC uC vC' uC' vC'' uC''

open DiskFunctor

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {C' : Type uC'} [Category.{vC'} C']
  [∀ X Y : C', TopologicalSpace (X ⟶ Y)] {hC' : ContinuousComp C'} {P' : C' → Prop}
  {C'' : Type uC''} [Category.{vC''} C''] [∀ X Y : C'', TopologicalSpace (X ⟶ Y)]
  {hC'' : ContinuousComp C''} {P'' : C'' → Prop}

/-- A map of functors on disks at the models of the planes. -/
structure PlaneModelMap (G : DiskFunctor.{v', u'} hC' P') (D' : PlaneModel P')
    (F : DiskFunctor.{v, u} hC P) (D : PlaneModel P) where
  /-- The functor of the values at the planes. -/
  functor : ∀ n, G.obj (D'.obj n) ⥤ F.obj (D.obj n)
  /-- The reading of the morphism of a configuration. -/
  iso : ∀ {s r : ℕ} (c : DiscConfiguration s r),
    functor s ⋙ (F.map (D.obj s) (D.obj r)).obj ⟨D.hom c⟩ ≅
      (G.map (D'.obj s) (D'.obj r)).obj ⟨D'.hom c⟩ ⋙ functor r
  iso_natural : ∀ {s r : ℕ} {c c' : DiscConfiguration s r} (p : Path c c') (x : G.obj (D'.obj s)),
    ((F.map (D.obj s) (D.obj r)).map (X := ⟨D.hom c⟩) (Y := ⟨D.hom c'⟩)
        (Path.Homotopic.Quotient.mk (p.map D.hom.continuous))).app ((functor s).obj x) ≫
        (iso c').hom.app x =
      (iso c).hom.app x ≫ (functor r).map (((G.map (D'.obj s) (D'.obj r)).map (X := ⟨D'.hom c⟩)
        (Y := ⟨D'.hom c'⟩) (Path.Homotopic.Quotient.mk (p.map D'.hom.continuous))).app x)
  iso_comp : ∀ {q s r : ℕ} (c : DiscConfiguration q s) (d : DiscConfiguration s r)
    (x : G.obj (D'.obj q)),
    (iso (compConfig c d)).hom.app x ≫ (functor r).map
        ((G.mapComp (D'.hom c) (D'.hom d) _ (D'.hom_comp c d)).hom.app x) =
      (F.mapComp (D.hom c) (D.hom d) _ (D.hom_comp c d)).hom.app ((functor q).obj x) ≫
        ((F.map (D.obj s) (D.obj r)).obj ⟨D.hom d⟩).map ((iso c).hom.app x) ≫
          (iso d).hom.app (((G.map (D'.obj q) (D'.obj s)).obj ⟨D'.hom c⟩).obj x)

namespace PlaneModelMap

variable {G : DiskFunctor.{v', u'} hC' P'} {D' : PlaneModel P'} {F : DiskFunctor.{v, u} hC P}
  {D : PlaneModel P} {H : DiskFunctor.{v'', u''} hC'' P''} {D'' : PlaneModel P''}

/-- The composite of two maps. -/
def comp (J : PlaneModelMap H D'' G D') (J' : PlaneModelMap G D' F D) :
    PlaneModelMap H D'' F D where
  functor n := J.functor n ⋙ J'.functor n
  iso {_ r} c :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (J'.iso c) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (J.iso c) (J'.functor r) ≪≫
        Functor.associator _ _ _
  iso_natural {_ r c c'} p x := by
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Category.id_comp, Category.comp_id, Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [reassoc_of% (J'.iso_natural p ((J.functor _).obj x)), ← Functor.map_comp,
      J.iso_natural p x, Functor.map_comp]
  iso_comp {q s r} c d x := by
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Category.id_comp, Category.comp_id, Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [← Functor.map_comp, J.iso_comp c d x, Functor.map_comp, Functor.map_comp,
      reassoc_of% (J'.iso_comp c d ((J.functor q).obj x))]
    have h := (J'.iso d).hom.naturality ((J.iso c).hom.app x)
    simp only [Functor.comp_map] at h
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% h]

end PlaneModelMap

namespace PlaneProducts

variable {G : DiskFunctor.{v', u'} hC' P'} {D' : PlaneModel P'} {F : DiskFunctor.{v, u} hC P}
  {D : PlaneModel P} (J : PlaneModelMap G D' F D) {A : Type uA} [Category.{vA} A]
  [MonoidalCategory A] (Q : PlaneProducts G D' A)

/-- Products carried along a map of models of the planes. -/
def transfer : PlaneProducts F D A where
  mult n := Q.mult n ⋙ J.functor n
  relabel {r} τ :=
    Functor.isoWhiskerLeft (DiscTuple.relabel A τ ⋙ Q.mult r)
        (J.iso (DiscConfiguration.relabel τ)) ≪≫
      Functor.isoWhiskerRight (Q.relabel τ) (J.functor r)
  fuse r :=
    Functor.isoWhiskerLeft (Q.mult (r + 2)) (J.iso (DiscConfiguration.pair r)) ≪≫
      Functor.isoWhiskerRight (Q.fuse r) (J.functor (r + 1))
  unit r :=
    Functor.isoWhiskerLeft (Q.mult r) (J.iso (DiscConfiguration.drop r)) ≪≫
      Functor.isoWhiskerRight (Q.unit r) (J.functor (r + 1))

/-- An operation followed by the functor of the planes is the carried operation. -/
theorem map_operation {q s r : ℕ} (c : DiscConfiguration q s) (d : DiscConfiguration s r)
    {u : G.obj (D'.obj q)} {z : G.obj (D'.obj s)}
    (f : ((G.map (D'.obj q) (D'.obj s)).obj ⟨D'.hom c⟩).obj u ⟶ z) :
    (J.functor r).map ((G.mapComp (D'.hom c) (D'.hom d) _ (D'.hom_comp c d)).hom.app u ≫
        ((G.map (D'.obj s) (D'.obj r)).obj ⟨D'.hom d⟩).map f) ≫ (J.iso d).inv.app z =
      (J.iso (compConfig c d)).inv.app u ≫
        (F.mapComp (D.hom c) (D.hom d) _ (D.hom_comp c d)).hom.app ((J.functor q).obj u) ≫
          ((F.map (D.obj s) (D.obj r)).obj ⟨D.hom d⟩).map
            ((J.iso c).hom.app u ≫ (J.functor s).map f) := by
  rw [← cancel_epi ((J.iso (compConfig c d)).hom.app u), Iso.hom_inv_id_app_assoc,
    Functor.map_comp, Category.assoc, reassoc_of% (J.iso_comp c d u), Functor.map_comp]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  have h := (J.iso d).inv.naturality f
  simp only [Functor.comp_map] at h
  rw [h, Iso.hom_inv_id_app_assoc]

/-- The values inside planes followed by the functor are the carried ones. -/
def transferValueIso (n r : ℕ) :
    Q.selfValue n r ⋙ (Functor.whiskeringRight _ _ _).obj (J.functor n) ≅
      FundamentalGroupoid.map ((DiscSystem.Map.id (DiscSystem.conf n)).toMap r) ⋙
        (Q.transfer J).selfValue n r :=
  NatIso.ofComponents
    (fun c => Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (Q.mult r) (J.iso c.as).symm ≪≫
      (Functor.associator _ _ _).symm) <| by
    intro c c' g
    obtain ⟨p⟩ := g
    ext X
    have h := J.iso_natural p ((Q.mult r).obj X)
    refine ((congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))).trans ?_).trans
      (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).symm
    change (J.functor n).map (((G.map _ _).map
        (Path.Homotopic.Quotient.mk (p.map D'.hom.continuous))).app _) ≫ (J.iso c'.as).inv.app _ =
      (J.iso c.as).inv.app _ ≫ ((F.map _ _).map (Path.Homotopic.Quotient.mk
        ((p.map continuous_id).map D.hom.continuous))).app _
    rw [show p.map continuous_id = p from Path.ext rfl, ← cancel_mono ((J.iso c'.as).hom.app _),
      Category.assoc, Category.assoc, Iso.inv_hom_id_app, h, Iso.inv_hom_id_app_assoc]
    exact Category.comp_id _

/-- The operations inside planes followed by the functor are the carried ones. -/
def transferComparison (n : ℕ) :
    DiscSystem.Comparison (Q.selfOps n) ((Q.transfer J).selfOps n)
      (DiscSystem.Map.id (DiscSystem.conf n)) (J.functor n) where
  app := Q.transferValueIso J n
  relabel_comm τ e X :=
    (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))).trans
      ((map_operation J (DiscConfiguration.relabel τ) e ((Q.relabel τ).hom.app X)).trans
        (congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)).symm
          (Category.id_comp _).symm))
  fuse_comm {r} e X :=
    (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))).trans
      ((map_operation J (DiscConfiguration.pair r) e ((Q.fuse r).hom.app X)).trans
        (congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)).symm
          (Category.id_comp _).symm))
  unit_comm {r} e X :=
    (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))).trans
      ((map_operation J (DiscConfiguration.drop r) e ((Q.unit r).hom.app X)).trans
        (congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)).symm
          (Category.id_comp _).symm))

/-- Carried products keep the laws. -/
theorem laws_transfer [BraidedCategory A] [BalancedBraided A] (h : Q.Laws) :
    (Q.transfer J).Laws :=
  fun n => ((Q.transferComparison J n).lawsOn_image (h n)).mono fun _ e _ => ⟨e, trivial, rfl⟩

end PlaneProducts

end FactorizationHomology.Bridge

end
