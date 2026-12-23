/-
Cocones read on round models, compared along maps of models of the planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Comparisons
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ImageLegs
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ModelMaps
import Canon.Bridge.Proofs.FactorizationHomology.Reading.UnionModelMap

/-!
# Readings compared along maps of models

When the legs of a cocone at the families of one round model are the functors of a map of models
followed by the legs of another cocone, compatibly with paths and configurations, the values read
from the two cocones compare, with the products carried along the map.

## Main definitions

* `FactorizationHomology.Bridge.LegMap`: such isomorphisms of legs; `LegMap.comp`.
* `LegMap.comparison`: the comparison of the values with operations.
* `LegMap.cover`, `LegMap.conj`: along covers and along isomorphisms of values.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge

universe uA vA uE vE v u v' u' v'' u'' vC uC vC' uC' vC'' uC'' uY uY' uY'' w

open DiskFunctor

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {C' : Type uC'} [Category.{vC'} C']
  [∀ X Y : C', TopologicalSpace (X ⟶ Y)] {hC' : ContinuousComp C'} {P' : C' → Prop}
  {C'' : Type uC''} [Category.{vC''} C''] [∀ X Y : C'', TopologicalSpace (X ⟶ Y)]
  {hC'' : ContinuousComp C''} {P'' : C'' → Prop}
  {E : Type uE} [Category.{vE} E]

theorem DiskFunctor.SliceCocone.eqToHom_cell {F : DiskFunctor.{v, u} hC P} {M : C}
    (G : F.SliceCocone M E) {X Y : {X : C // P X}} (a : X.1 ⟶ Y.1) (f' : Y.1 ⟶ M) {f g : X.1 ⟶ M}
    (e : f = g) (w : a ≫ f' = f) (w' : a ≫ f' = g) (x : F.obj X) :
    eqToHom (congrArg (fun f => (G.leg X f).obj x) e) ≫ (G.cell a f' g w').hom.app x =
      (G.cell a f' f w).hom.app x := by
  subst e
  simp

variable {G : DiskFunctor.{v', u'} hC' P'} {D' : PlaneModel P'} {F : DiskFunctor.{v, u} hC P}
  {D : PlaneModel P} {M' : C'} {M : C}

/-- Isomorphisms of the legs at the families with the functors of a map of models followed by the
legs at the images. -/
structure LegMap (J : PlaneModelMap G D' F D) (R' : RoundModel.{vC', uC', uY'} D' M')
    (R : RoundModel.{vC, uC, uY} D M) (φ : DiscSystem.Map R'.system R.system)
    (H : G.PathCocone M' E) (H₀ : F.PathCocone M E) where
  /-- The isomorphism at a family. -/
  app : ∀ {r : ℕ} (y : R'.system.Y r), H.cocone.leg (D'.obj r) (R'.map r y) ≅
    J.functor r ⋙ H₀.cocone.leg (D.obj r) (R.map r (φ.toMap r y))
  natural : ∀ {r : ℕ} {y y' : R'.system.Y r} (p : Path y y') (x : G.obj (D'.obj r)),
    (H.action.move (D'.obj r) (p.map (R'.map r).continuous)).app x ≫ (app y').hom.app x =
      (app y).hom.app x ≫ (H₀.action.move (D.obj r)
        ((p.map (φ.toMap r).continuous).map (R.map r).continuous)).app ((J.functor r).obj x)
  comm : ∀ {s r : ℕ} (c : DiscConfiguration s r) (y : R'.system.Y r) (z : R'.system.Y s)
    (_ : R'.system.pre c y = z) (h : D'.hom c ≫ R'.map r y = R'.map s z)
    (h₀ : D.hom c ≫ R.map r (φ.toMap r y) = R.map s (φ.toMap s z)) (x : G.obj (D'.obj s)),
    (H.cocone.cell (D'.hom c) (R'.map r y) (R'.map s z) h).hom.app x ≫
        (app y).hom.app (((G.map (D'.obj s) (D'.obj r)).obj ⟨D'.hom c⟩).obj x) =
      (app z).hom.app x ≫ (H₀.cocone.cell (D.hom c) (R.map r (φ.toMap r y))
          (R.map s (φ.toMap s z)) h₀).hom.app ((J.functor s).obj x) ≫
        (H₀.cocone.leg (D.obj r) (R.map r (φ.toMap r y))).map ((J.iso c).hom.app x)

namespace LegMap

variable {J : PlaneModelMap G D' F D} {R' : RoundModel.{vC', uC', uY'} D' M'}
  {R : RoundModel.{vC, uC, uY} D M} {φ : DiscSystem.Map R'.system R.system}
  {H : G.PathCocone M' E} {H₀ : F.PathCocone M E}

section Comparison

variable (Λ : LegMap J R' R φ H H₀) {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  (Q : PlaneProducts G D' A)

/-- An operation of the first reading is one of the second. -/
theorem map_operation {s r : ℕ} (c : DiscConfiguration s r) (y : R'.system.Y r)
    (x : G.obj (D'.obj s)) {x' : G.obj (D'.obj r)}
    (f : ((G.map (D'.obj s) (D'.obj r)).obj ⟨D'.hom c⟩).obj x ⟶ x') :
    ((H.cocone.cell (D'.hom c) (R'.map r y) (R'.map s (R'.system.pre c y))
        (R'.map_pre c y).symm).hom.app x ≫ (H.cocone.leg _ (R'.map r y)).map f) ≫
          (Λ.app y).hom.app x' =
      (Λ.app (R'.system.pre c y)).hom.app x ≫
        eqToHom (congrArg (fun y => (H₀.cocone.leg _ (R.map s y)).obj ((J.functor s).obj x))
          (φ.toMap_pre c y)) ≫
        (H₀.cocone.cell (D.hom c) (R.map r (φ.toMap r y))
          (R.map s (R.system.pre c (φ.toMap r y))) (R.map_pre c _).symm).hom.app
            ((J.functor s).obj x) ≫
        (H₀.cocone.leg _ (R.map r (φ.toMap r y))).map
          ((J.iso c).hom.app x ≫ (J.functor r).map f) := by
  have h₀ : D.hom c ≫ R.map r (φ.toMap r y) = R.map s (φ.toMap s (R'.system.pre c y)) := by
    rw [φ.toMap_pre, R.map_pre]
  rw [Category.assoc, (Λ.app y).hom.naturality f, Functor.map_comp,
    reassoc_of% (Λ.comm c y _ rfl (R'.map_pre c y).symm h₀ x)]
  refine congrArg (_ ≫ ·) ?_
  rw [← Category.assoc (eqToHom _),
    H₀.cocone.eqToHom_cell (D.hom c) _ (congrArg (R.map s) (φ.toMap_pre c y)) h₀]
  rfl

/-- The values of the first reading as those of the second. -/
def valueIso (r : ℕ) : Q.value R' H r ⋙ (Functor.whiskeringRight _ _ _).obj (𝟭 E) ≅
    FundamentalGroupoid.map (φ.toMap r) ⋙ (Q.transfer J).value R H₀ r :=
  NatIso.ofComponents (fun y => Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Q.mult r) (Functor.rightUnitor _ ≪≫ Λ.app y.as) ≪≫
      (Functor.associator _ _ _).symm) <| by
    intro y y' q
    obtain ⟨p⟩ := q
    ext X
    have h := Λ.natural p ((Q.mult r).obj X)
    refine ((congrArg (_ ≫ ·) ((Category.id_comp _).trans
      ((Category.comp_id _).trans (Category.id_comp _)))).trans h).trans
        (congrArg (· ≫ _) ((Category.id_comp _).trans
          ((Category.comp_id _).trans (Category.id_comp _)))).symm

/-- The two readings compare. -/
def comparison : DiscSystem.Comparison (Q.ops R' H) ((Q.transfer J).ops R H₀) φ (𝟭 E) where
  app := Λ.valueIso Q
  relabel_comm τ y X :=
    (congrArg (_ ≫ ·) ((Category.id_comp _).trans
      ((Category.comp_id _).trans (Category.id_comp _)))).trans
      ((Λ.map_operation (DiscConfiguration.relabel τ) y _ ((Q.relabel τ).hom.app X)).trans
        (congrArg (· ≫ _) ((Category.id_comp _).trans
          ((Category.comp_id _).trans (Category.id_comp _))).symm))
  fuse_comm {r} y X :=
    (congrArg (_ ≫ ·) ((Category.id_comp _).trans
      ((Category.comp_id _).trans (Category.id_comp _)))).trans
      ((Λ.map_operation (DiscConfiguration.pair r) y _ ((Q.fuse r).hom.app X)).trans
        (congrArg (· ≫ _) ((Category.id_comp _).trans
          ((Category.comp_id _).trans (Category.id_comp _))).symm))
  unit_comm {r} y X :=
    (congrArg (_ ≫ ·) ((Category.id_comp _).trans
      ((Category.comp_id _).trans (Category.id_comp _)))).trans
      ((Λ.map_operation (DiscConfiguration.drop r) y _ ((Q.unit r).hom.app X)).trans
        (congrArg (· ≫ _) ((Category.id_comp _).trans
          ((Category.comp_id _).trans (Category.id_comp _))).symm))

end Comparison

section Comp

variable {K : DiskFunctor.{v'', u''} hC'' P''} {D'' : PlaneModel P''} {M'' : C''}
  {R'' : RoundModel.{vC'', uC'', uY''} D'' M''} {J' : PlaneModelMap K D'' G D'}
  {φ' : DiscSystem.Map R''.system R'.system} {H' : K.PathCocone M'' E}

/-- The composite of two. -/
def comp (Λ' : LegMap J' R'' R' φ' H' H) (Λ : LegMap J R' R φ H H₀) :
    LegMap (J'.comp J) R'' R (φ'.comp φ) H' H₀ where
  app {r} y := Λ'.app y ≪≫ Functor.isoWhiskerLeft (J'.functor r) (Λ.app (φ'.toMap r y)) ≪≫
    (Functor.associator _ _ _).symm
  natural {r y y'} p x := by
    change _ ≫ (Λ'.app y').hom.app x ≫
        (Λ.app (φ'.toMap r y')).hom.app ((J'.functor r).obj x) ≫ 𝟙 _ =
      ((Λ'.app y).hom.app x ≫ (Λ.app (φ'.toMap r y)).hom.app ((J'.functor r).obj x) ≫ 𝟙 _) ≫
        (H₀.action.move (D.obj r) (((p.map (φ'.toMap r).continuous).map
          (φ.toMap r).continuous).map (R.map r).continuous)).app
            ((J.functor r).obj ((J'.functor r).obj x))
    simp only [Category.comp_id, Category.assoc]
    rw [reassoc_of% (Λ'.natural p x), Λ.natural (p.map (φ'.toMap r).continuous)]
  comm {s r} c y z hz h h₀ x := by
    have hz' : R'.system.pre c (φ'.toMap r y) = φ'.toMap s z := by rw [← hz, φ'.toMap_pre]
    have h' : D'.hom c ≫ R'.map r (φ'.toMap r y) = R'.map s (φ'.toMap s z) := by
      rw [← hz', R'.map_pre]
    have e₁ := Λ.comm c (φ'.toMap r y) (φ'.toMap s z) hz' h' h₀ ((J'.functor s).obj x)
    have e₂ := Λ'.comm c y z hz h h' x
    change (H'.cocone.cell _ _ _ h).hom.app x ≫ (Λ'.app y).hom.app _ ≫
        (Λ.app (φ'.toMap r y)).hom.app ((J'.functor r).obj _) ≫ 𝟙 _ =
      ((Λ'.app z).hom.app x ≫
          (Λ.app (φ'.toMap s z)).hom.app ((J'.functor s).obj x) ≫ 𝟙 _) ≫
        (H₀.cocone.cell (D.hom c) (R.map r (φ.toMap r (φ'.toMap r y)))
          (R.map s (φ.toMap s (φ'.toMap s z))) h₀).hom.app
            ((J.functor s).obj ((J'.functor s).obj x)) ≫
        (H₀.cocone.leg (D.obj r) (R.map r (φ.toMap r (φ'.toMap r y)))).map
          (𝟙 _ ≫ (J.iso c).hom.app ((J'.functor s).obj x) ≫ 𝟙 _ ≫
            (J.functor r).map ((J'.iso c).hom.app x) ≫ 𝟙 _)
    simp only [Category.comp_id, Category.id_comp, Category.assoc]
    rw [reassoc_of% e₂]
    erw [(Λ.app (φ'.toMap r y)).hom.naturality, reassoc_of% e₁]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm))

end Comp

end LegMap

namespace LegMap

section Cover

variable {G : DiskFunctor.{w, w + 1} hC' P'} (Φ : C ⥤ C')
  (hΦ : ∀ X Y : C, Continuous fun f : X ⟶ Y => Φ.map f) (hP : ∀ X, P X → P' (Φ.obj X))
  (a : ∀ n, (D'.obj n).1 ⟶ Φ.obj (D.obj n).1)
  (ha : ∀ {s r} (c : Canon.DiscConfiguration s r), D'.hom c ≫ a r = a s ≫ Φ.map (D.hom c))
  (R : RoundModel.{vC, uC, uY} D M) (R' : RoundModel.{vC', uC', uY'} D' (Φ.obj M))
  (φ : DiscSystem.Map R'.system R.system)
  (hR : ∀ r (y : R'.system.Y r), a r ≫ Φ.map (R.map r (φ.toMap r y)) = R'.map r y)
  (H : G.PathCocone (Φ.obj M) E)

/-- Along the morphisms of covers, by the comparisons of the cocone. -/
def cover : LegMap (G.coverModelMap (hC := hC) D' D Φ hΦ hP a ha) R' R φ H
    (H.comap Φ hΦ hP) where
  app {r} y := H.cocone.cell (D := D'.obj r) (D' := comapObj Φ hP (D.obj r)) (a r)
    (Φ.map (R.map r (φ.toMap r y))) (R'.map r y) (hR r y)
  natural {r y y'} p x := by
    let γ : Path (Φ.map (R.map r (φ.toMap r y))) (Φ.map (R.map r (φ.toMap r y'))) :=
      ((p.map (φ.toMap r).continuous).map (R.map r).continuous).map (hΦ _ _)
    rw [show p.map (R'.map r).continuous = pathPrecomp hC' (a r) γ (hR r y) (hR r y') from
      Path.ext (funext fun t => (hR r (p t)).symm),
      H.action.move_precomp (D := comapObj Φ hP (D.obj r)) (a r) γ (hR r y) (hR r y')]
    simp only [SliceCocone.push, NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc]
    erw [Iso.inv_hom_id_app, Category.comp_id]
    rfl
  comm {s r} c y z hz h h₀ x := by
    have h₁ : Φ.map (D.hom c) ≫ Φ.map (R.map r (φ.toMap r y)) =
        Φ.map (R.map s (φ.toMap s z)) := (Φ.map_comp _ _).symm.trans (congrArg Φ.map h₀)
    have hm : (a s ≫ Φ.map (D.hom c)) ≫ Φ.map (R.map r (φ.toMap r y)) = R'.map s z := by
      rw [Category.assoc, h₁, hR]
    have e₁ := H.cocone.cell_comp (D := D'.obj s) (D' := D'.obj r)
      (D'' := comapObj Φ hP (D.obj r)) (D'.hom c) (a r) (a s ≫ Φ.map (D.hom c))
      (Φ.map (R.map r (φ.toMap r y))) (R'.map r y) (R'.map s z) (ha c) (hR r y) h hm x
    have e₂ := H.cocone.cell_comp (D := D'.obj s) (D' := comapObj Φ hP (D.obj s))
      (D'' := comapObj Φ hP (D.obj r)) (a s) (Φ.map (D.hom c)) (a s ≫ Φ.map (D.hom c))
      (Φ.map (R.map r (φ.toMap r y))) (Φ.map (R.map s (φ.toMap s z))) (R'.map s z) rfl h₁
      (hR s z) hm x
    refine e₁.trans (Eq.symm ?_)
    change _ ≫ (H.cocone.cell (D := comapObj Φ hP (D.obj s)) (D' := comapObj Φ hP (D.obj r))
      (Φ.map (D.hom c)) _ _ h₁).hom.app _ ≫ (H.cocone.leg (comapObj Φ hP (D.obj r)) _).map
        ((G.mapComp (D := D'.obj s) (D' := comapObj Φ hP (D.obj s))
            (D'' := comapObj Φ hP (D.obj r)) (a s) (Φ.map (D.hom c)) _ rfl).inv.app x ≫
          (G.mapComp (D := D'.obj s) (D' := D'.obj r) (D'' := comapObj Φ hP (D.obj r))
            (D'.hom c) (a r) _ (ha c)).hom.app x) = _
    rw [reassoc_of% e₂, ← Functor.map_comp, Iso.hom_inv_id_app_assoc]

end Cover

section Conj

theorem comp_eqToHom_conj {A : Type*} [Category A] {a b c d : A} (f : a ⟶ b) (h : b = c)
    (h₁ : a = d) (h₂ : d = a) (h₃ : b = c) :
    f ≫ eqToHom h = eqToHom h₁ ≫ eqToHom h₂ ≫ f ≫ eqToHom h₃ := by
  subst h h₁
  simp

variable {F : DiskFunctor.{w, w + 1} hC P} (V : {X : C // P X} → Cat.{w, w + 1})
  (i : ∀ X, V X ⥤ F.obj X) (e : ∀ X, F.obj X ⥤ V X) (hie : ∀ X, i X ⋙ e X = 𝟭 (V X))
  (hei : ∀ X, e X ⋙ i X = 𝟭 (F.obj X)) (R : RoundModel.{vC, uC, uY} D M)
  (H : F.PathCocone M E)

/-- To isomorphic values. -/
def conj : LegMap (F.conjModelMap V i e hie hei D) R R (DiscSystem.Map.id R.system) H
    (H.conj V i e hie hei) where
  app {r} y := eqToIso (congrArg (fun Φ => Φ ⋙ H.cocone.leg (D.obj r) (R.map r y))
    (hei (D.obj r)).symm)
  natural {r y y'} p x := by
    erw [PathCocone.app_eqToIso, PathCocone.app_eqToIso,
      show (p.map ((DiscSystem.Map.id R.system).toMap r).continuous) = p from Path.ext rfl]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (app_of_eq (H.action.move (D.obj r)
      (p.map (R.map r).continuous)) (obj_of_comp_eq_id (hei (D.obj r)) x)).symm)
    exact comp_eqToHom_conj _ _ _ _ _
  comm {s r} c y z hz h h₀ x := by
    erw [PathCocone.app_eqToIso, PathCocone.app_eqToIso]
    change _ = _ ≫ (PathCocone.conjCell V i e hei H.cocone (D.hom c) (R.map r y) (R.map s z)
      h₀).hom.app ((e (D.obj s)).obj x) ≫ (H.cocone.leg (D.obj r) (R.map r y)).map
        ((i (D.obj r)).map ((eqToIso (congrArg
          (fun Φ => (Φ ⋙ (F.map (D.obj s) (D.obj r)).obj ⟨D.hom c⟩) ⋙ e (D.obj r))
          (hei (D.obj s)))).hom.app x))
    erw [PathCocone.conjCell_hom_app, PathCocone.app_eqToIso, eqToHom_map, eqToHom_map,
      app_of_eq (H.cocone.cell (D.hom c) (R.map r y) (R.map s z) h₀).hom
        (obj_of_comp_eq_id (hei (D.obj s)) x)]
    simp
    exact comp_eqToHom_conj _ _ _ _ _

end Conj

end LegMap

end FactorizationHomology.Bridge

end
