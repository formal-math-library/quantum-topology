/-
Stabilisation of coloured G-graphs.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Stabilisation

/-!
# Stabilisation of coloured `G`-graphs

A coloured `G`-graph is stabilised by inserting a small coupon in the middle of an arc.  The colours
are those of the graph, and the new coupon has the identity.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredXGraph.stabilise`: the stabilised graph.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : GGraph X x}

namespace Precolouring

variable (u : Precolouring S φ P) {Γ' : RibbonGraph P.space} (J : P.graph.Insertion Γ')
  (h : Disjoint P.points Γ'.support)

/-- The restriction of a precolouring to the stabilised graph: a track has the colour of the track
in the old graph that it gives. -/
def stabilise : Precolouring S φ (P.stabilise J h) where
  colour γ := u.colour (GGraph.arcTrack J h γ)
  colour_mem γ := GGraph.degree_arcTrack φ J h γ ▸ u.colour_mem (GGraph.arcTrack J h γ)
  iso {p q _} β γ γ' hγ a ha := u.iso (p := GGraph.oldPoint J h p) (q := GGraph.oldPoint J h q)
    (β.map J.incl) (GGraph.arcTrack J h γ) (GGraph.arcTrack J h γ')
    (hγ ▸ GGraph.trans_arcTrack J h β γ) a ((GGraph.elem_stabilise φ J h β).trans ha)
  iso_refl γ _ _ := u.iso_refl (GGraph.arcTrack J h γ) _ _
  iso_trans _ _ _ _ _ _ _ _ _ _ _ _ _ :=
    u.iso_trans' _ _ _ (map_trans_class _ _ _) _ _ _ _ _ _ _ _ _ _ _

variable [RightRigidCategory C]

theorem signed_old {p : (P.stabilise J h).Point} {c : Fin P.graph.coupons}
    (γ : (P.stabilise J h).Track p (.inr (J.coupon (some c)))) (top : Bool)
    (i : Fin (Γ'.legs (J.coupon (some c)) top).length) :
    signed (((Γ'.legs (J.coupon (some c)) top).get i).2 != top)
        ((u.stabilise J h).colour (GGraph.leg γ top i)) =
      signed (((P.graph.legs c top).get (i.cast (GGraph.length_legs J c top))).2 != top)
        (u.colour (GGraph.leg (GGraph.couponTrack J h γ) top
          (i.cast (GGraph.length_legs J c top)))) := by
  have hi := GGraph.get_legs J c top i
  exact u.signed_colour_congr (congrArg Prod.fst hi).symm (GGraph.arcTrack_leg J h γ top i)
    (congrArg (fun a : Fin P.graph.arcs × Bool => a.2 != top) hi).symm

/-- The object of a base of an old coupon. -/
theorem base_old {p : (P.stabilise J h).Point} {c : Fin P.graph.coupons}
    (γ : (P.stabilise J h).Track p (.inr (J.coupon (some c)))) (top : Bool) :
    (u.stabilise J h).base γ top = u.base (GGraph.couponTrack J h γ) top :=
  tensorObj_congr (GGraph.length_legs J c top) (u.signed_old J h γ top)

theorem baseIso_old {p q : (P.stabilise J h).Point} {c : Fin P.graph.coupons}
    (β : (P.stabilise J h).Detour p q)
    (γ : (P.stabilise J h).Track q (.inr (J.coupon (some c))))
    (γ' : (P.stabilise J h).Track p (.inr (J.coupon (some c)))) (hγ : β.trans γ = γ') (a : G)
    (ha : GGraph.elem φ β = a) (top : Bool) (hγ' ha') :
    ((u.stabilise J h).baseIso β γ γ' hγ a ha top).hom ≫
        (S.action.F a).map (eqToHom (u.base_old J h γ top)) =
      eqToHom (u.base_old J h γ' top) ≫
        (u.baseIso (p := GGraph.oldPoint J h p) (q := GGraph.oldPoint J h q) (β.map J.incl)
          (GGraph.couponTrack J h γ) (GGraph.couponTrack J h γ') hγ' a ha' top).hom :=
  tensorIso_congr _ (GGraph.length_legs J c top) (u.signed_old J h γ' top) (u.signed_old J h γ top)
    fun i => by
      have hi := GGraph.get_legs J c top i
      exact u.signedIso_congr _ a ha' (congrArg Prod.fst hi).symm (GGraph.arcTrack_leg J h γ top i)
        (GGraph.arcTrack_leg J h γ' top i)
        (congrArg (fun a : Fin P.graph.arcs × Bool => a.2 != top) hi).symm _ _

theorem signed_new {p : (P.stabilise J h).Point}
    (γ : (P.stabilise J h).Track p (.inr (J.coupon none)))
    (i : Fin (Γ'.legs (J.coupon none) false).length) :
    signed (((Γ'.legs (J.coupon none) false).get i).2 != false)
        ((u.stabilise J h).colour (GGraph.leg γ false i)) =
      signed (((Γ'.legs (J.coupon none) true).get
        (i.cast ((GGraph.length_new J false).trans (GGraph.length_new J true).symm))).2 != true)
        ((u.stabilise J h).colour (GGraph.leg γ true
          (i.cast ((GGraph.length_new J false).trans (GGraph.length_new J true).symm)))) :=
  u.signed_colour_congr ((GGraph.get_new J _ _).1.trans (GGraph.get_new J _ _).1.symm)
    ((GGraph.arcTrack_new J h γ false i).trans (GGraph.arcTrack_new J h γ true _).symm)
    ((GGraph.get_new J _ _).2.trans (GGraph.get_new J _ _).2.symm)

/-- The objects of the two bases of the new coupon are the same. -/
theorem base_new {p : (P.stabilise J h).Point}
    (γ : (P.stabilise J h).Track p (.inr (J.coupon none))) :
    (u.stabilise J h).base γ false = (u.stabilise J h).base γ true :=
  tensorObj_congr ((GGraph.length_new J false).trans (GGraph.length_new J true).symm)
    (u.signed_new J h γ)

theorem baseIso_new {p q : (P.stabilise J h).Point} (β : (P.stabilise J h).Detour p q)
    (γ : (P.stabilise J h).Track q (.inr (J.coupon none)))
    (γ' : (P.stabilise J h).Track p (.inr (J.coupon none))) (hγ : β.trans γ = γ') (a : G)
    (ha : GGraph.elem φ β = a) :
    ((u.stabilise J h).baseIso β γ γ' hγ a ha false).hom ≫
        (S.action.F a).map (eqToHom (u.base_new J h γ)) =
      eqToHom (u.base_new J h γ') ≫ ((u.stabilise J h).baseIso β γ γ' hγ a ha true).hom :=
  tensorIso_congr _ ((GGraph.length_new J false).trans (GGraph.length_new J true).symm)
    (u.signed_new J h γ') (u.signed_new J h γ) fun i =>
      u.signedIso_congr _ a ((GGraph.elem_stabilise φ J h β).trans ha)
        ((GGraph.get_new J _ _).1.trans (GGraph.get_new J _ _).1.symm)
        ((GGraph.arcTrack_new J h γ false i).trans (GGraph.arcTrack_new J h γ true _).symm)
        ((GGraph.arcTrack_new J h γ' false i).trans (GGraph.arcTrack_new J h γ' true _).symm)
        ((GGraph.get_new J _ _).2.trans (GGraph.get_new J _ _).2.symm) _ _

end Precolouring

variable [RightRigidCategory C]

namespace Colouring

variable (v : Colouring S φ P) {Γ' : RibbonGraph P.space} (J : P.graph.Insertion Γ')
  (h : Disjoint P.points Γ'.support)

/-- The morphism of a coupon of the stabilised graph: the identity for the new coupon. -/
def stabiliseHom {p : (P.stabilise J h).Point} {c : Fin Γ'.coupons} :
    ∀ γ : (P.stabilise J h).Track p (.inr c),
      (v.toPrecolouring.stabilise J h).base γ false ⟶
        (v.toPrecolouring.stabilise J h).base γ true :=
  J.coupon.piCongrLeft (fun c => ∀ γ : (P.stabilise J h).Track p (.inr c),
      (v.toPrecolouring.stabilise J h).base γ false ⟶ (v.toPrecolouring.stabilise J h).base γ true)
    (fun
      | none => fun γ => eqToHom (v.base_new J h γ)
      | some _ => fun γ => eqToHom (v.base_old J h γ false) ≫ v.hom (GGraph.couponTrack J h γ) ≫
          eqToHom (v.base_old J h γ true).symm) c

theorem stabiliseHom_none {p : (P.stabilise J h).Point}
    (γ : (P.stabilise J h).Track p (.inr (J.coupon none))) :
    v.stabiliseHom J h γ = eqToHom (v.base_new J h γ) :=
  congrFun (J.coupon.piCongrLeft_apply_apply (fun c => ∀ γ : (P.stabilise J h).Track p (.inr c),
      (v.toPrecolouring.stabilise J h).base γ false ⟶ (v.toPrecolouring.stabilise J h).base γ true)
      _ none) γ

theorem stabiliseHom_some {p : (P.stabilise J h).Point} {c : Fin P.graph.coupons}
    (γ : (P.stabilise J h).Track p (.inr (J.coupon (some c)))) :
    v.stabiliseHom J h γ = eqToHom (v.base_old J h γ false) ≫ v.hom (GGraph.couponTrack J h γ) ≫
      eqToHom (v.base_old J h γ true).symm :=
  congrFun (J.coupon.piCongrLeft_apply_apply (fun c => ∀ γ : (P.stabilise J h).Track p (.inr c),
      (v.toPrecolouring.stabilise J h).base γ false ⟶ (v.toPrecolouring.stabilise J h).base γ true)
      _ (some c)) γ

/-- The colouring of the stabilised graph: the restriction of the colouring, with the identity for
the tracks of the new coupon. -/
def stabilise : Colouring S φ (P.stabilise J h) where
  toPrecolouring := v.toPrecolouring.stabilise J h
  hom γ := v.stabiliseHom J h γ
  hom_natural {p q c} β γ γ' hγ a ha := by
    obtain ⟨_ | c, rfl⟩ := J.coupon.surjective c
    · erw [v.stabiliseHom_none, v.stabiliseHom_none]
      exact (v.baseIso_new J h β γ γ' hγ a ha).symm
    · erw [v.stabiliseHom_some, v.stabiliseHom_some]
      have hγ' := hγ ▸ GGraph.trans_couponTrack J h β γ
      have ha' := (GGraph.elem_stabilise φ J h β).trans ha
      exact comp_eq_comp_of_eqToHom (v.base_old J h γ false) (v.base_old J h γ true)
        (v.base_old J h γ' false) (v.base_old J h γ' true)
        (v.baseIso_old J h β γ γ' hγ a ha false hγ' ha')
        (v.baseIso_old J h β γ γ' hγ a ha true hγ' ha')
        (v.hom_natural (p := GGraph.oldPoint J h p) (q := GGraph.oldPoint J h q)
          (β.map J.incl) _ _ hγ' a ha')

end Colouring

/-- The **stabilisation** of a coloured `G`-graph: a small coupon is inserted in an arc, tracks keep
their colours and the new coupon has the identity.  The place and the size of the coupon are free:
they are given by the insertion `J`.

See more: turaev-virelizier-3-dimensional-homotopy p.13 -/
def ColouredXGraph.stabilise (P : ColouredXGraph S φ) {Γ' : RibbonGraph P.space}
    (J : P.graph.Insertion Γ') (h : Disjoint P.points Γ'.support) : ColouredXGraph S φ :=
  ⟨P.toXGraph.stabilise J h, P.colouring.stabilise J h⟩

end FurtherTheory.GraphHQFT
