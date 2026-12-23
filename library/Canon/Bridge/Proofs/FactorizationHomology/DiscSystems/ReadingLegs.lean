/-
The isomorphisms of legs at round maps given by a morphism of cocones read on a round model.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.CrossPush
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.PlaneCocones
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ReadingCocone

/-!
# Legs at round maps from morphisms of read cocones

A morphism between the cocones read on a round model from two cocones on disks gives, by
universality of the functors of several variables, isomorphisms of the legs at round maps. They
commute with the paths of families, and with the morphisms of configurations as the two induced
comparisons agree at the whole discs.

## Main definitions

* `DiscSystem.Comparison.changeFunctor`, `DiscSystem.Comparison.followedBy`: a comparison over an
  isomorphic functor and followed by a morphism of cocones.
* `PlaneProducts.roundIso`: the isomorphisms of legs at round maps.

## Main results

* `PlaneProducts.roundIso_move`: naturality in paths of families.
* `PlaneProducts.roundIso_pre`: compatibility with configurations.
-/

open CategoryTheory Limits MonoidalCategory Canon
open FactorizationHomology.Bridge.DiskFunctor
open PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

universe w vC uC uY uZ u v uA vA uE vE uF vF

namespace DiscSystem

variable {S : DiscSystem.{uY}} {T : DiscSystem.{uZ}} {A : Type uA} [Category.{vA} A]
  [MonoidalCategory A] {E : Type uE} [Category.{vE} E] {E' : Type uF} [Category.{vF} E']
  {V : Value S A E} {φ : Map S T} {Φ : E ⥤ E'} {O : Ops V}

omit [MonoidalCategory A] in
/-- A transformation of values commutes with the casts of families. -/
theorem Value.cast_comm {W W' : Value T A E'} {r : ℕ} (η : W r ⟶ W' r) {x y : T.Y r}
    (h : x = y) (X : Fin r → A) :
    (W.cast h rfl).hom ≫ (η.app ⟨y⟩).app X = (η.app ⟨x⟩).app X ≫ (W'.cast h rfl).hom := by
  subst h
  simp [Value.cast]

namespace Comparison

/-- A comparison over a functor, as one over an isomorphic functor. -/
def changeFunctor {Φ' : E ⥤ E'} {V' : Value T A E'} {O' : Ops V'}
    (κ : Comparison O O' φ Φ') (θ : Φ ≅ Φ') : Comparison O O' φ Φ where
  app r := Functor.isoWhiskerLeft (V r) ((Functor.whiskeringRight _ _ _).mapIso θ) ≪≫ κ.app r
  relabel_comm τ e X :=
    (θ.hom.naturality_assoc _ _).trans
      ((congrArg (_ ≫ ·) (κ.relabel_comm τ e X)).trans (Category.assoc _ _ _).symm)
  fuse_comm e X :=
    (θ.hom.naturality_assoc _ _).trans
      ((congrArg (_ ≫ ·) (κ.fuse_comm e X)).trans (Category.assoc _ _ _).symm)
  unit_comm e X :=
    (θ.hom.naturality_assoc _ _).trans
      ((congrArg (_ ≫ ·) (κ.unit_comm e X)).trans (Category.assoc _ _ _).symm)

variable {k : Type w} [CommRing k] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  [Linear k A] [Preadditive E'] [Linear k E'] {σ σ' : Cocone T A E' k}

/-- A comparison with a cocone followed by a morphism of cocones. -/
def followedBy (κ : Comparison O σ.ops φ Φ) (f : σ ⟶ σ') : Comparison O σ'.ops φ Φ where
  app r := κ.app r ≪≫ Functor.isoWhiskerLeft _ (f.iso r)
  relabel_comm τ e X := by
    have h := congr_app (congr_app (f.relabel_comm τ) ⟨φ.toMap _ e⟩) X
    simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
      Functor.whiskerLeft_app, Category.assoc]
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (κ.relabel_comm τ e X)).trans
      (Category.assoc _ _ _))).trans (congrArg (_ ≫ ·) ?_)
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
    exact Value.cast_comm (f.iso _).hom (φ.toMap_pre _ e) _
  fuse_comm {r} e X := by
    have h := congr_app (congr_app (f.fuse_comm r) ⟨φ.toMap _ e⟩) X
    simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
      Functor.whiskerLeft_app, Category.assoc]
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (κ.fuse_comm e X)).trans
      (Category.assoc _ _ _))).trans (congrArg (_ ≫ ·) ?_)
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
    exact Value.cast_comm (f.iso _).hom (φ.toMap_pre _ e) _
  unit_comm {r} e X := by
    have h := congr_app (congr_app (f.unit_comm r) ⟨φ.toMap _ e⟩) X
    simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
      Functor.whiskerLeft_app, Category.assoc]
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (κ.unit_comm e X)).trans
      (Category.assoc _ _ _))).trans (congrArg (_ ≫ ·) ?_)
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
    exact Value.cast_comm (f.iso _).hom (φ.toMap_pre _ e) _

end Comparison

end DiscSystem

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P} {D : PlaneModel P} {A : Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier] {L : F.LinearStructure k} {Q : PlaneProducts F D A.carrier}
  {E : PresentableLinearCategory.{w, w, w + 1} k}

namespace PlaneProducts

omit [MonoidalCategory A.carrier] in
/-- A cocontinuous linear functor out of a value is tested by the identity. -/
theorem isTested_leg {n : ℕ} {Φ : F.obj (D.obj n) ⥤ E.carrier} (h : L.IsLinearLeg Φ) :
    IsTested (idTests (asPr (L.value (D.obj n)))) (D := asPr E) Φ :=
  let := L.preadditive (D.obj n)
  let := L.linear (D.obj n)
  (isTested_id_iff (P := asPr (L.value (D.obj n))) (D := asPr E) (F := Φ)).2
    ⟨h.additive, h.linear, h.preservesColimits⟩

/-- Maps of cocontinuous linear functors out of the values at planes agree when they agree at
products. -/
theorem IsUniversal.hom_ext (hQ : Q.IsUniversal L) {n : ℕ}
    {Φ Φ' : F.obj (D.obj n) ⥤ E.carrier} (h : L.IsLinearLeg Φ) (h' : L.IsLinearLeg Φ')
    {η η' : Φ ⟶ Φ'}
    (he : ∀ X, η.app ((Q.mult n).obj X) = η'.app ((Q.mult n).obj X)) : η = η' :=
  ((hQ n).bijective (D := asPr E) (isTested_leg h) (isTested_leg h')).1
    (NatTrans.ext (funext he))

variable [BraidedCategory A.carrier] [BalancedBraided A.carrier] {M : C}
  {R : RoundModel.{vC, uC, uY} D M} {hQ : Q.IsUniversal L} {hl : Q.Laws}
  {G G' : F.PathCocone M E.carrier} {hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f)}
  {hG' : ∀ X f, L.IsLinearLeg (G'.cocone.leg X f)}
  (f : cocone R hQ hl G hG ⟶ cocone R hQ hl G' hG')

include hQ hG hG' in
/-- There is an isomorphism of legs at a round map which is the given one at products. -/
theorem exists_roundIso {r : ℕ} (y : R.system.Y r) :
    ∃ e : G.cocone.leg (D.obj r) (R.map r y) ≅ G'.cocone.leg (D.obj r) (R.map r y),
      Functor.whiskerLeft (Q.mult r) e.hom = (f.iso r).hom.app ⟨y⟩ :=
  (hQ r).exists_iso (D := asPr E) (isTested_leg (hG _ _)) (isTested_leg (hG' _ _))
    ((f.iso r).app ⟨y⟩)

/-- The isomorphism of legs at a round map. -/
def roundIso {r : ℕ} (y : R.system.Y r) :
    G.cocone.leg (D.obj r) (R.map r y) ≅ G'.cocone.leg (D.obj r) (R.map r y) :=
  (exists_roundIso f y).choose

theorem roundIso_app {r : ℕ} (y : R.system.Y r) (X : Fin r → A.carrier) :
    (roundIso f y).hom.app ((Q.mult r).obj X) = ((f.iso r).hom.app ⟨y⟩).app X :=
  congr_app (exists_roundIso f y).choose_spec X

/-- The isomorphisms at round maps commute with the paths of families. -/
theorem roundIso_move {r : ℕ} {y y' : R.system.Y r} (p : Path y y') :
    G.action.move (D.obj r) (p.map (R.map r).continuous) ≫ (roundIso f y').hom =
      (roundIso f y).hom ≫ G'.action.move (D.obj r) (p.map (R.map r).continuous) := by
  refine hQ.hom_ext (hG _ _) (hG' _ _) fun X => ?_
  have h := congr_app ((f.iso r).hom.naturality
    (Path.Homotopic.Quotient.mk p : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y')) X
  rw [NatTrans.comp_app, NatTrans.comp_app, roundIso_app f y' X, roundIso_app f y X]
  exact h

/-- The isomorphisms at round maps are compatible with the morphisms of configurations. -/
theorem roundIso_pre {s r : ℕ} (c : DiscConfiguration s r) (y : R.system.Y r) :
    roundIso f (R.system.pre c y) = SliceCocone.crossPush G.cocone G'.cocone (D.hom c)
      (roundIso f y) (R.map_pre c y).symm := by
  let κ₁ : DiscSystem.Comparison (Q.selfOps r) (cocone R hQ hl G' hG').ops (R.system.orbitMap y)
      (G.cocone.leg (D.obj r) (R.map r y)) :=
    DiscSystem.Comparison.followedBy (σ := cocone R hQ hl G hG) (Q.orbitComparison R G y) f
  let κ₂ : DiscSystem.Comparison (Q.selfOps r) (cocone R hQ hl G' hG').ops (R.system.orbitMap y)
      (G.cocone.leg (D.obj r) (R.map r y)) :=
    (Q.orbitComparison R G' y).changeFunctor (roundIso f y)
  have h₁ : ∀ {s : ℕ} (d : DiscConfiguration s r) (X : Fin s → A.carrier),
      ((κ₁.app s).hom.app ⟨d⟩).app X =
        (G.cocone.cell (D.hom d) (R.map r y) (R.map s (R.system.pre d y))
            (R.map_pre d y).symm).inv.app ((Q.mult s).obj X) ≫
          (roundIso f (R.system.pre d y)).hom.app ((Q.mult s).obj X) := fun d X => by
    rw [roundIso_app f _ X]
    rfl
  have h₂ : ∀ {s : ℕ} (d : DiscConfiguration s r) (X : Fin s → A.carrier),
      ((κ₂.app s).hom.app ⟨d⟩).app X =
        (G.cocone.cell (D.hom d) (R.map r y) (R.map s (R.system.pre d y))
            (R.map_pre d y).symm).inv.app ((Q.mult s).obj X) ≫
          (SliceCocone.crossPush G.cocone G'.cocone (D.hom d) (roundIso f y)
            (R.map_pre d y).symm).hom.app ((Q.mult s).obj X) := fun d X => by
    rw [SliceCocone.crossPush_app, Iso.inv_hom_id_app_assoc]
    rfl
  have hone : SliceCocone.crossPush G.cocone G'.cocone
      (D.hom (DiscConfiguration.relabel (1 : Equiv.Perm (Fin r)))) (roundIso f y)
      (R.map_pre _ y).symm = roundIso f (R.system.pre (DiscConfiguration.relabel 1) y) :=
    SliceCocone.crossPush_eq_of_eq_id _ _ (D.hom_one r)
      (congrArg (R.map r) (R.system.pre_one y)) _ _ _
      (congr_arg_heq (fun z => roundIso f z) (R.system.pre_one y))
  have h : κ₁.app = κ₂.app := DiscSystem.Comparison.app_eq_conf <| by
    refine NatTrans.ext (funext fun X => ?_)
    rw [h₁ _ X, h₂ _ X, hone]
  refine Iso.ext (hQ.hom_ext (hG _ _) (hG' _ _) fun X => ?_)
  have hX := congrArg (fun i => (i.hom.app ⟨c⟩).app X) (congrFun h s)
  rw [← cancel_epi ((G.cocone.cell (D.hom c) (R.map r y) (R.map s (R.system.pre c y))
    (R.map_pre c y).symm).inv.app ((Q.mult s).obj X))]
  exact (h₁ c X).symm.trans (hX.trans (h₂ c X))

end PlaneProducts

end FactorizationHomology.Bridge

end
