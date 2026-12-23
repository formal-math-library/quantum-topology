/-
The planar operation of an arc diagram made of two parts without arcs between them.
-/
import Canon.Lemmas.BarNatan.DisjointUnion
import Canon.Lemmas.BarNatan.PlanarUnit
import Canon.Lemmas.BarNatan.ReadCobordism

/-!
# Split arc diagrams

An arc diagram without marked points on its outer circle splits when its holes fall into two
parts with no arc between them.  The smoothing that it composes is then the disjoint union of
those that the parts compose, and the cobordism that it composes from cobordisms in its holes is
the disjoint union of those of the parts.

## Main definitions

* `BarNatan.ArcDiagram.Splitting`: a diagram split into two.
* `BarNatan.ArcDiagram.Splitting.smoothingIso`: its smoothings.

## Main results

* `BarNatan.ArcDiagram.Splitting.map_eq_transport`: the composed cobordism is a disjoint union.
-/

namespace BarNatan

/-! ### Two systems of curves side by side -/

section Sum

variable {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}

theorem eqvGen_liftRel_inl (x y : α) :
    Relation.EqvGen (Sum.LiftRel r s) (Sum.inl x) (Sum.inl y) ↔ Relation.EqvGen r x y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key : ∀ u v, Relation.EqvGen (Sum.LiftRel r s) u v →
        Sum.LiftRel (Relation.EqvGen r) (Relation.EqvGen s) u v := by
      intro u v h
      induction h with
      | rel u v h => exact h.mono (fun _ _ => .rel _ _) (fun _ _ => .rel _ _)
      | refl u => cases u <;> constructor <;> exact .refl _
      | symm u v _ ih => cases ih <;> constructor <;> exact .symm _ _ ‹_›
      | trans u v w _ _ ih ih' =>
        cases ih <;> cases ih' <;> constructor <;> exact .trans _ _ _ ‹_› ‹_›
    exact Sum.liftRel_inl_inl.1 (key _ _ h)
  · induction h with
    | rel u v h => exact .rel _ _ (Sum.LiftRel.inl h)
    | refl u => exact .refl _
    | symm u v _ ih => exact .symm _ _ ih
    | trans u v w _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem eqvGen_liftRel_inr (x y : β) :
    Relation.EqvGen (Sum.LiftRel r s) (Sum.inr x) (Sum.inr y) ↔ Relation.EqvGen s x y := by
  have h : ∀ u v, Sum.LiftRel r s (Equiv.sumComm β α u) (Equiv.sumComm β α v) ↔
      Sum.LiftRel s r u v := by
    intro u v
    rcases u with u | u <;> rcases v with v | v <;> simp
  exact (eqvGen_equiv_iff (Equiv.sumComm β α) h (Sum.inl x) (Sum.inl y)).trans
    (eqvGen_liftRel_inl x y)

theorem not_eqvGen_liftRel_inl_inr (x : α) (y : β) :
    ¬ Relation.EqvGen (Sum.LiftRel r s) (Sum.inl x) (Sum.inr y) := by
  intro h
  have key : ∀ u v, Relation.EqvGen (Sum.LiftRel r s) u v → u.isLeft = v.isLeft := by
    intro u v h
    induction h with
    | rel u v h => cases h <;> rfl
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  exact Bool.noConfusion (key _ _ h)

variable {a b : α → α} {c d : β → β} (ha : Function.Involutive a) (hb : Function.Involutive b)
  (hc : Function.Involutive c) (hd : Function.Involutive d)

include ha hc in
theorem involutive_sumMap : Function.Involutive (Sum.map a c) := by
  rintro (x | y)
  · exact congrArg Sum.inl (ha x)
  · exact congrArg Sum.inr (hc y)

theorem curveSetoid_sumMap_iff (u v : α ⊕ β) :
    (curveSetoid (involutive_sumMap ha hc) (involutive_sumMap hb hd)).r u v ↔
      Relation.EqvGen (Sum.LiftRel (fun x y => y = a x ∨ y = b x)
        (fun x y => y = c x ∨ y = d x)) u v := by
  rw [curveSetoid_iff_eqvGen]
  have : (fun u v => v = Sum.map a c u ∨ v = Sum.map b d u) =
      Sum.LiftRel (fun x y => y = a x ∨ y = b x) (fun x y => y = c x ∨ y = d x) := by
    funext u v
    rcases u with u | u <;> rcases v with v | v <;> simp
  rw [this]

/-- The closed curves of two systems side by side are those of either system. -/
noncomputable def closedCurveSum :
    ClosedCurve ha hb ⊕ ClosedCurve hc hd ≃
      ClosedCurve (involutive_sumMap ha hc) (involutive_sumMap hb hd) :=
  Equiv.ofBijective
    (Sum.elim
      (fun γ => ⟨Quotient.map Sum.inl (fun x y h => (curveSetoid_sumMap_iff ha hb hc hd _ _).2
          ((eqvGen_liftRel_inl x y).2 ((curveSetoid_iff_eqvGen ha hb x y).1 h))) γ.1, by
        obtain ⟨q, hq⟩ := γ
        induction q using Quotient.inductionOn with
        | _ z =>
          rintro (x | y) hx
          · have := (eqvGen_liftRel_inl x z).1
              ((curveSetoid_sumMap_iff ha hb hc hd _ _).1 (Quotient.exact hx))
            exact fun h => hq x (Quotient.sound ((curveSetoid_iff_eqvGen ha hb _ _).2 this))
              (Sum.inl_injective h)
          · exact absurd (Relation.EqvGen.symm _ _
              ((curveSetoid_sumMap_iff ha hb hc hd _ _).1 (Quotient.exact hx)))
              (not_eqvGen_liftRel_inl_inr z y)⟩)
      (fun γ => ⟨Quotient.map Sum.inr (fun x y h => (curveSetoid_sumMap_iff ha hb hc hd _ _).2
          ((eqvGen_liftRel_inr x y).2 ((curveSetoid_iff_eqvGen hc hd x y).1 h))) γ.1, by
        obtain ⟨q, hq⟩ := γ
        induction q using Quotient.inductionOn with
        | _ z =>
          rintro (x | y) hx
          · exact absurd ((curveSetoid_sumMap_iff ha hb hc hd _ _).1 (Quotient.exact hx))
              (not_eqvGen_liftRel_inl_inr x z)
          · have := (eqvGen_liftRel_inr y z).1
              ((curveSetoid_sumMap_iff ha hb hc hd _ _).1 (Quotient.exact hx))
            exact fun h => hq y (Quotient.sound ((curveSetoid_iff_eqvGen hc hd _ _).2 this))
              (Sum.inr_injective h)⟩))
    ⟨by
      rintro (⟨q, hq⟩ | ⟨q, hq⟩) (⟨q', hq'⟩ | ⟨q', hq'⟩) h <;>
        induction q using Quotient.inductionOn with
        | _ z =>
          induction q' using Quotient.inductionOn with
          | _ z' =>
            have h' := (curveSetoid_sumMap_iff ha hb hc hd _ _).1
              (Quotient.exact (congrArg Subtype.val h))
            first
              | exact congrArg Sum.inl (Subtype.ext (Quotient.sound
                  ((curveSetoid_iff_eqvGen ha hb _ _).2 ((eqvGen_liftRel_inl _ _).1 h'))))
              | exact congrArg Sum.inr (Subtype.ext (Quotient.sound
                  ((curveSetoid_iff_eqvGen hc hd _ _).2 ((eqvGen_liftRel_inr _ _).1 h'))))
              | exact absurd h' (not_eqvGen_liftRel_inl_inr _ _)
              | exact absurd (Relation.EqvGen.symm _ _ h') (not_eqvGen_liftRel_inl_inr _ _),
    by
      rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn with
      | _ z =>
        rcases z with z | z
        · refine ⟨Sum.inl ⟨Quotient.mk _ z, fun x hx hfix => hq (Sum.inl x) (Quotient.sound
            ((curveSetoid_sumMap_iff ha hb hc hd _ _).2 ((eqvGen_liftRel_inl x z).2
              ((curveSetoid_iff_eqvGen ha hb _ _).1 (Quotient.exact hx)))))
            (congrArg Sum.inl hfix)⟩, rfl⟩
        · refine ⟨Sum.inr ⟨Quotient.mk _ z, fun x hx hfix => hq (Sum.inr x) (Quotient.sound
            ((curveSetoid_sumMap_iff ha hb hc hd _ _).2 ((eqvGen_liftRel_inr x z).2
              ((curveSetoid_iff_eqvGen hc hd _ _).1 (Quotient.exact hx)))))
            (congrArg Sum.inr hfix)⟩, rfl⟩⟩

/-- Points on the closed curves of two systems side by side. -/
theorem mk_eq_closedCurveSum_iff (z : α ⊕ β) (γ : ClosedCurve ha hb ⊕ ClosedCurve hc hd) :
    Quotient.mk (curveSetoid (involutive_sumMap ha hc) (involutive_sumMap hb hd)) z =
        (closedCurveSum ha hb hc hd γ).1 ↔
      Sum.LiftRel (fun x (γ : ClosedCurve ha hb) => Quotient.mk (curveSetoid ha hb) x = γ.1)
        (fun y (γ : ClosedCurve hc hd) => Quotient.mk (curveSetoid hc hd) y = γ.1) z γ := by
  rcases γ with γ | γ <;> obtain ⟨w, hw⟩ := Quotient.exists_rep γ.1
  · have h : (closedCurveSum ha hb hc hd (Sum.inl γ)).1 = Quotient.mk _ (Sum.inl w) :=
      by
        obtain ⟨q, hq⟩ := γ
        obtain rfl : Quotient.mk _ w = q := hw
        rfl
    rw [h, Quotient.eq_iff_equiv]
    refine (curveSetoid_sumMap_iff ha hb hc hd z _).trans ?_
    rcases z with z | z
    · rw [eqvGen_liftRel_inl, Sum.liftRel_inl_inl, ← hw, Quotient.eq_iff_equiv]
      exact (curveSetoid_iff_eqvGen ha hb z w).symm
    · exact iff_of_false (fun h => not_eqvGen_liftRel_inl_inr _ _ (.symm _ _ h))
        Sum.not_liftRel_inr_inl
  · have h : (closedCurveSum ha hb hc hd (Sum.inr γ)).1 = Quotient.mk _ (Sum.inr w) :=
      by
        obtain ⟨q, hq⟩ := γ
        obtain rfl : Quotient.mk _ w = q := hw
        rfl
    rw [h, Quotient.eq_iff_equiv]
    refine (curveSetoid_sumMap_iff ha hb hc hd z _).trans ?_
    rcases z with z | z
    · exact iff_of_false (not_eqvGen_liftRel_inl_inr _ _) Sum.not_liftRel_inl_inr
    · rw [eqvGen_liftRel_inr, Sum.liftRel_inr_inr, ← hw, Quotient.eq_iff_equiv]
      exact (curveSetoid_iff_eqvGen hc hd z w).symm

end Sum

/-- A family over the indices of two parts, as a family over their disjoint union, renamed. -/
def holeSum {α β ι : Type} (f : α ⊕ β ≃ ι) {F : ι → Type} {FA : α → Type} {FB : β → Type}
    (l : ∀ a, FA a ≃ F (f (Sum.inl a))) (r : ∀ b, FB b ≃ F (f (Sum.inr b))) :
    (Σ a, FA a) ⊕ (Σ b, FB b) ≃ Σ i, F i :=
  ((Equiv.sumCongr (Equiv.sigmaCongrRight l) (Equiv.sigmaCongrRight r)).trans
    (Equiv.sumSigmaDistrib fun x => F (f x)).symm).trans (Equiv.sigmaCongrLeft f)

@[simp] theorem holeSum_inl {α β ι : Type} (f : α ⊕ β ≃ ι) {F : ι → Type} {FA : α → Type}
    {FB : β → Type} (l : ∀ a, FA a ≃ F (f (Sum.inl a))) (r : ∀ b, FB b ≃ F (f (Sum.inr b)))
    (a : α) (x : FA a) : holeSum f l r (Sum.inl ⟨a, x⟩) = ⟨f (Sum.inl a), l a x⟩ := rfl

@[simp] theorem holeSum_inr {α β ι : Type} (f : α ⊕ β ≃ ι) {F : ι → Type} {FA : α → Type}
    {FB : β → Type} (l : ∀ a, FA a ≃ F (f (Sum.inl a))) (r : ∀ b, FB b ≃ F (f (Sum.inr b)))
    (b : β) (x : FB b) : holeSum f l r (Sum.inr ⟨b, x⟩) = ⟨f (Sum.inr b), r b x⟩ := rfl

namespace ArcDiagram

variable {ι α β : Type} {ks : ι → ℕ} {as : α → ℕ} {bs : β → ℕ}

/-- The marked points of two parts, as marked points of the whole. -/
def splitEnd (f : α ⊕ β ≃ ι) (l : ∀ a, Fin (as a) ≃ Fin (ks (f (Sum.inl a))))
    (r : ∀ b, Fin (bs b) ≃ Fin (ks (f (Sum.inr b)))) :
    ArcEnd α as 0 ⊕ ArcEnd β bs 0 ≃ ArcEnd ι ks 0 :=
  ((Equiv.sumCongr (Equiv.emptySum (Fin 0) _) (Equiv.emptySum (Fin 0) _)).trans
    (holeSum (F := fun i => Fin (ks i)) f l r)).trans (Equiv.emptySum (Fin 0) _).symm

/-- The diagram `Z` splits into `A` and `B`: its holes are those of `A` and of `B`, with as many
marked points, its arcs are the arcs of either and so are its closed arcs. -/
structure Splitting (Z : ArcDiagram ι ks 0) (A : ArcDiagram α as 0) (B : ArcDiagram β bs 0) where
  /-- The holes of `Z` are those of `A` and those of `B`. -/
  hole : α ⊕ β ≃ ι
  /-- The marked points at a hole of `A`. -/
  left : ∀ a, Fin (as a) ≃ Fin (ks (hole (Sum.inl a)))
  /-- The marked points at a hole of `B`. -/
  right : ∀ b, Fin (bs b) ≃ Fin (ks (hole (Sum.inr b)))
  /-- The arcs are those of the parts. -/
  pair_eq : ∀ x, Z.pair (splitEnd hole left right x) =
    splitEnd hole left right (Sum.map A.pair B.pair x)
  /-- The closed arcs are those of the parts. -/
  loop : Fin A.loops ⊕ Fin B.loops ≃ Fin Z.loops

namespace Splitting

variable {Z : ArcDiagram ι ks 0} {A : ArcDiagram α as 0} {B : ArcDiagram β bs 0}
  (s : Splitting Z A B)

section Points

variable {OA : ∀ a, Smoothing (as a)} {OB : ∀ b, Smoothing (bs b)}
  {O : ∀ i, Smoothing (ks i)}
  (p : ∀ a, Smoothing.Reading (s.left a) (OA a) (O (s.hole (Sum.inl a))))
  (q : ∀ b, Smoothing.Reading (s.right b) (OB b) (O (s.hole (Sum.inr b))))

/-- The marked points of the pieces. -/
def substEnd : SubstEnd α as 0 (fun _ => Fin 0) (fun _ i => i.elim0) ⊕
      SubstEnd β bs 0 (fun _ => Fin 0) (fun _ i => i.elim0) ≃
    SubstEnd ι ks 0 (fun _ => Fin 0) (fun _ i => i.elim0) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr (splitEnd s.hole s.left s.right)
    (holeSum (F := fun i => ArcEnd (Fin 0) (fun x : Fin 0 => x.elim0) (ks i)) s.hole
      (fun a => Equiv.sumCongr (s.left a) (Equiv.equivOfIsEmpty _ _))
      (fun b => Equiv.sumCongr (s.right b) (Equiv.equivOfIsEmpty _ _))))

include p q in
theorem substEnd_substArc (z) :
    s.substEnd (Sum.map (substArc A fun a => (OA a).toArcDiagram)
        (substArc B fun b => (OB b).toArcDiagram) z) =
      substArc Z (fun i => (O i).toArcDiagram) (s.substEnd z) := by
  rcases z with (x | ⟨a, x | y⟩) | (x | ⟨b, x | y⟩)
  · exact congrArg Sum.inl (s.pair_eq (Sum.inl x)).symm
  · exact congrArg (fun t : Fin (ks (s.hole (Sum.inl a))) =>
      (Sum.inr ⟨s.hole (Sum.inl a), Sum.inl t⟩ :
        SubstEnd ι ks 0 (fun _ => Fin 0) (fun _ i => i.elim0))) ((p a).pair_map x).symm
  · exact y.1.elim0
  · exact congrArg Sum.inl (s.pair_eq (Sum.inr x)).symm
  · exact congrArg (fun t : Fin (ks (s.hole (Sum.inr b))) =>
      (Sum.inr ⟨s.hole (Sum.inr b), Sum.inl t⟩ :
        SubstEnd ι ks 0 (fun _ => Fin 0) (fun _ i => i.elim0))) ((q b).pair_map x).symm
  · exact y.1.elim0

theorem substEnd_substSeam (z) :
    s.substEnd (Sum.map substSeam substSeam z) = substSeam (s.substEnd z) := by
  rcases z with ((x | ⟨a, x⟩) | ⟨a, x | y⟩) | ((x | ⟨b, x⟩) | ⟨b, x | y⟩) <;>
    first | exact x.elim0 | exact y.1.elim0 | rfl

variable [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The closed curves of the composed smoothing are those of either part. -/
noncomputable def curveEquiv :
    A.SubstLoop (fun a => (OA a).toArcDiagram) ⊕ B.SubstLoop (fun b => (OB b).toArcDiagram) ≃
      Z.SubstLoop fun i => (O i).toArcDiagram :=
  (closedCurveSum (substArc_involutive A fun a => (OA a).toArcDiagram) substSeam_involutive
    (substArc_involutive B fun b => (OB b).toArcDiagram) substSeam_involutive).trans
    (closedCurveEquiv (substArc_involutive Z fun i => (O i).toArcDiagram) substSeam_involutive
      _ _ s.substEnd (s.substEnd_substArc p q) s.substEnd_substSeam)

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem mk_eq_curveEquiv_iff (z) (γ) :
    Quotient.mk _ (s.substEnd z) = (s.curveEquiv p q γ).1 ↔
      Sum.LiftRel (fun x (γ : A.SubstLoop fun a => (OA a).toArcDiagram) => Quotient.mk _ x = γ.1)
        (fun y (γ : B.SubstLoop fun b => (OB b).toArcDiagram) => Quotient.mk _ y = γ.1) z γ :=
  (mk_eq_closedCurveEquiv_iff _ _ _ _ s.substEnd (s.substEnd_substArc p q) s.substEnd_substSeam
    z _).trans (mk_eq_closedCurveSum_iff _ _ _ _ z γ)

/-- **The smoothing of a split diagram** is the disjoint union of those of its parts. -/
noncomputable def smoothingIso :
    ((A.smoothing OA).union (B.smoothing OB)).Iso (Z.smoothing O) where
  pair_eq x := x.elim0
  loop := (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr s.loop
    ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr
      (holeSum (F := fun i => (O i).Loop) s.hole (fun a => (p a).loop) (fun b => (q b).loop))
      (s.curveEquiv p q))))

end Points

variable [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {OA OA' : ∀ a, Smoothing (as a)} {OB OB' : ∀ b, Smoothing (bs b)}
  {O O' : ∀ i, Smoothing (ks i)}
  (p : ∀ a, Smoothing.Reading (s.left a) (OA a) (O (s.hole (Sum.inl a))))
  (q : ∀ b, Smoothing.Reading (s.right b) (OB b) (O (s.hole (Sum.inr b))))
  (p' : ∀ a, Smoothing.Reading (s.left a) (OA' a) (O' (s.hole (Sum.inl a))))
  (q' : ∀ b, Smoothing.Reading (s.right b) (OB' b) (O' (s.hole (Sum.inr b))))

/-- The places of the two composed surfaces, as places of the whole one. -/
noncomputable def vertex :
    A.MapVertex OA OA' ⊕ B.MapVertex OB OB' ≃ Z.MapVertex O O' :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr
    ((unionSide (A.smoothing OA) (A.smoothing OA') (B.smoothing OB) (B.smoothing OB')).symm.trans
      (portEquiv (s.smoothingIso p q) (s.smoothingIso p' q')))
    (holeSum (F := fun i => Port (O i) (O' i)) s.hole (fun a => readPort (p a) (p' a))
      (fun b => readPort (q b) (q' b))))

theorem vertex_seamVertex (z) :
    s.vertex p q p' q' (Sum.map (A.seamVertex OA OA') (B.seamVertex OB OB') z) =
      Z.seamVertex O O' (s.substEnd z) := by
  rcases z with ((x | ⟨a, x⟩) | ⟨a, x | y⟩) | ((x | ⟨b, x⟩) | ⟨b, x | y⟩) <;>
    first | exact x.elim0 | exact y.1.elim0 | rfl

theorem vertex_endVertex (x) :
    s.vertex p q p' q' (Sum.map (A.endVertex OA OA') (B.endVertex OB OB') x) =
      Z.endVertex O O' (splitEnd s.hole s.left s.right x) := by
  rcases x with (x | ⟨a, x⟩) | (x | ⟨b, x⟩) <;> first | exact x.elim0 | rfl

variable {C : ∀ i, Cobordism (O i) (O' i)} {CA : ∀ a, Cobordism (OA a) (OA' a)}
  {CB : ∀ b, Cobordism (OB b) (OB' b)}
  (hA : ∀ a, Cobordism.IsReading (p a) (p' a) (CA a) (C (s.hole (Sum.inl a))))
  (hB : ∀ b, Cobordism.IsReading (q b) (q' b) (CB b) (C (s.hole (Sum.inr b))))

include hA hB in
theorem mapAdj_vertex_iff (u v) :
    Z.mapAdj C (s.vertex p q p' q' u) (s.vertex p q p' q' v) ↔
      Sum.LiftRel (A.mapAdj CA) (B.mapAdj CB) u v := by
  constructor
  · rintro (⟨i, x, y, hu, hv, h⟩ | ⟨x, hu, hv⟩ | ⟨l, hu, hv⟩ | ⟨i, l, hu, hv⟩ |
      ⟨i, l, hu, hv⟩ | ⟨γ, z, hz, hu, hv⟩ | ⟨γ, z, hz, hu, hv⟩ | ⟨x, -⟩ | ⟨x, -⟩)
    · obtain ⟨(a | b), rfl⟩ := s.hole.surjective i
      · obtain ⟨x, rfl⟩ := (readPort (p a) (p' a)).surjective x
        obtain ⟨y, rfl⟩ := (readPort (p a) (p' a)).surjective y
        obtain rfl : u = Sum.inl (A.holePort OA OA' a x) := (s.vertex p q p' q').injective hu
        obtain rfl : v = Sum.inl (A.holePort OA OA' a y) := (s.vertex p q p' q').injective hv
        exact .inl (.inl ⟨a, x, y, rfl, rfl, ((hA a).rel_iff x y).1 h⟩)
      · obtain ⟨x, rfl⟩ := (readPort (q b) (q' b)).surjective x
        obtain ⟨y, rfl⟩ := (readPort (q b) (q' b)).surjective y
        obtain rfl : u = Sum.inr (B.holePort OB OB' b x) := (s.vertex p q p' q').injective hu
        obtain rfl : v = Sum.inr (B.holePort OB OB' b y) := (s.vertex p q p' q').injective hv
        exact .inr (.inl ⟨b, x, y, rfl, rfl, ((hB b).rel_iff x y).1 h⟩)
    · obtain ⟨x, rfl⟩ := (splitEnd s.hole s.left s.right).surjective x
      rw [s.pair_eq, ← s.vertex_endVertex p q p' q'] at hv
      rw [← s.vertex_endVertex p q p' q'] at hu
      obtain rfl := (s.vertex p q p' q').injective hu
      obtain rfl := (s.vertex p q p' q').injective hv
      rcases x with x | x
      · exact .inl (.inr (.inl ⟨x, rfl, rfl⟩))
      · exact .inr (.inr (.inl ⟨x, rfl, rfl⟩))
    · obtain ⟨(l | l), rfl⟩ := s.loop.surjective l
      · obtain rfl : u = Sum.inl (A.botLoop OA OA' (.inl l)) := (s.vertex p q p' q').injective hu
        obtain rfl : v = Sum.inl (A.topLoop OA OA' (.inl l)) := (s.vertex p q p' q').injective hv
        exact .inl (.inr (.inr (.inl ⟨l, rfl, rfl⟩)))
      · obtain rfl : u = Sum.inr (B.botLoop OB OB' (.inl l)) := (s.vertex p q p' q').injective hu
        obtain rfl : v = Sum.inr (B.topLoop OB OB' (.inl l)) := (s.vertex p q p' q').injective hv
        exact .inr (.inr (.inr (.inl ⟨l, rfl, rfl⟩)))
    · obtain ⟨(a | b), rfl⟩ := s.hole.surjective i
      · obtain ⟨l, rfl⟩ := (p a).loop.surjective l
        obtain rfl : u = Sum.inl (A.botLoop OA OA' (.inr (.inl ⟨a, l⟩))) :=
          (s.vertex p q p' q').injective hu
        obtain rfl : v = Sum.inl (A.holePort OA OA' a (.inr (.inl l))) :=
          (s.vertex p q p' q').injective hv
        exact .inl (.inr (.inr (.inr (.inl ⟨a, l, rfl, rfl⟩))))
      · obtain ⟨l, rfl⟩ := (q b).loop.surjective l
        obtain rfl : u = Sum.inr (B.botLoop OB OB' (.inr (.inl ⟨b, l⟩))) :=
          (s.vertex p q p' q').injective hu
        obtain rfl : v = Sum.inr (B.holePort OB OB' b (.inr (.inl l))) :=
          (s.vertex p q p' q').injective hv
        exact .inr (.inr (.inr (.inr (.inl ⟨b, l, rfl, rfl⟩))))
    · obtain ⟨(a | b), rfl⟩ := s.hole.surjective i
      · obtain ⟨l, rfl⟩ := (p' a).loop.surjective l
        obtain rfl : u = Sum.inl (A.topLoop OA OA' (.inr (.inl ⟨a, l⟩))) :=
          (s.vertex p q p' q').injective hu
        obtain rfl : v = Sum.inl (A.holePort OA OA' a (.inr (.inr l))) :=
          (s.vertex p q p' q').injective hv
        exact .inl (.inr (.inr (.inr (.inr (.inl ⟨a, l, rfl, rfl⟩)))))
      · obtain ⟨l, rfl⟩ := (q' b).loop.surjective l
        obtain rfl : u = Sum.inr (B.topLoop OB OB' (.inr (.inl ⟨b, l⟩))) :=
          (s.vertex p q p' q').injective hu
        obtain rfl : v = Sum.inr (B.holePort OB OB' b (.inr (.inr l))) :=
          (s.vertex p q p' q').injective hv
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨b, l, rfl, rfl⟩)))))
    · obtain ⟨γ, rfl⟩ := (s.curveEquiv p q).surjective γ
      obtain ⟨z, rfl⟩ := s.substEnd.surjective z
      rw [← s.vertex_seamVertex p q p' q'] at hv
      obtain rfl := (s.vertex p q p' q').injective hv
      rcases (s.mk_eq_curveEquiv_iff p q z γ).1 hz with @⟨x, γ', h⟩ | @⟨x, γ', h⟩
      · obtain rfl : u = Sum.inl (A.botLoop OA OA' (.inr (.inr γ'))) :=
          (s.vertex p q p' q').injective hu
        exact .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨γ', x, h, rfl, rfl⟩))))))
      · obtain rfl : u = Sum.inr (B.botLoop OB OB' (.inr (.inr γ'))) :=
          (s.vertex p q p' q').injective hu
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨γ', x, h, rfl, rfl⟩))))))
    · obtain ⟨γ, rfl⟩ := (s.curveEquiv p' q').surjective γ
      obtain ⟨z, rfl⟩ := s.substEnd.surjective z
      rw [← s.vertex_seamVertex p q p' q'] at hv
      obtain rfl := (s.vertex p q p' q').injective hv
      rcases (s.mk_eq_curveEquiv_iff p' q' z γ).1 hz with @⟨x, γ', h⟩ | @⟨x, γ', h⟩
      · obtain rfl : u = Sum.inl (A.topLoop OA OA' (.inr (.inr γ'))) :=
          (s.vertex p q p' q').injective hu
        exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨γ', x, h, rfl, rfl⟩)))))))
      · obtain rfl : u = Sum.inr (B.topLoop OB OB' (.inr (.inr γ'))) :=
          (s.vertex p q p' q').injective hu
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨γ', x, h, rfl, rfl⟩)))))))
    · exact x.elim0
    · exact x.elim0
  · rintro (@⟨u, v, ⟨a, x, y, rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨a, l, rfl, rfl⟩ |
      ⟨a, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨x, -⟩ | ⟨x, -⟩⟩ |
      @⟨u, v, ⟨b, x, y, rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨b, l, rfl, rfl⟩ |
      ⟨b, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨x, -⟩ | ⟨x, -⟩⟩)
    · exact .inl ⟨_, _, _, rfl, rfl, ((hA a).rel_iff x y).2 h⟩
    · exact .inr (.inl ⟨_, s.vertex_endVertex p q p' q' (.inl x),
        (s.vertex_endVertex p q p' q' (.inl (A.pair x))).trans
          (congrArg _ (s.pair_eq (.inl x)).symm)⟩)
    · exact .inr (.inr (.inl ⟨s.loop (.inl l), rfl, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, (p a).loop l, rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨_, (p' a).loop l, rfl, rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _,
        (s.mk_eq_curveEquiv_iff p q (.inl z) (.inl γ)).2 (.inl hz), rfl,
        s.vertex_seamVertex p q p' q' (.inl z)⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _,
        (s.mk_eq_curveEquiv_iff p' q' (.inl z) (.inl γ)).2 (.inl hz), rfl,
        s.vertex_seamVertex p q p' q' (.inl z)⟩))))))
    · exact x.elim0
    · exact x.elim0
    · exact .inl ⟨_, _, _, rfl, rfl, ((hB b).rel_iff x y).2 h⟩
    · exact .inr (.inl ⟨_, s.vertex_endVertex p q p' q' (.inr x),
        (s.vertex_endVertex p q p' q' (.inr (B.pair x))).trans
          (congrArg _ (s.pair_eq (.inr x)).symm)⟩)
    · exact .inr (.inr (.inl ⟨s.loop (.inr l), rfl, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, (q b).loop l, rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨_, (q' b).loop l, rfl, rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _,
        (s.mk_eq_curveEquiv_iff p q (.inr z) (.inr γ)).2 (.inr hz), rfl,
        s.vertex_seamVertex p q p' q' (.inr z)⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _,
        (s.mk_eq_curveEquiv_iff p' q' (.inr z) (.inr γ)).2 (.inr hz), rfl,
        s.vertex_seamVertex p q p' q' (.inr z)⟩))))))
    · exact x.elim0
    · exact x.elim0

include hA hB in
theorem mapGlue_vertex_iff (u v) :
    (Z.mapGlue C).r (s.vertex p q p' q' u) (s.vertex p q p' q' v) ↔
      Relation.EqvGen (Sum.LiftRel (A.mapAdj CA) (B.mapAdj CB)) u v :=
  eqvGen_equiv_iff (s.vertex p q p' q') (s.mapAdj_vertex_iff p q p' q' hA hB) u v

include hA hB in
theorem mapCls_vertex_inl (u) :
    Z.mapCls C (s.vertex p q p' q' (Sum.inl u)) =
      (A.mapCls CA u).map (Function.Embedding.inl.trans (s.vertex p q p' q').toEmbedding) := by
  ext w
  obtain ⟨(w | w), rfl⟩ := (s.vertex p q p' q').surjective w
  · rw [mem_mapCls, s.mapGlue_vertex_iff p q p' q' hA hB, eqvGen_liftRel_inl]
    refine Iff.trans ?_ (Finset.mem_map'
      (Function.Embedding.inl.trans (s.vertex p q p' q').toEmbedding)).symm
    rw [mem_mapCls]
    exact Iff.rfl
  · rw [mem_mapCls, s.mapGlue_vertex_iff p q p' q' hA hB]
    refine iff_of_false (not_eqvGen_liftRel_inl_inr _ _) fun h => ?_
    obtain ⟨x, -, hx⟩ := Finset.mem_map.1 h
    exact Sum.inl_ne_inr ((s.vertex p q p' q').injective hx)

include hA hB in
theorem mapCls_vertex_inr (u) :
    Z.mapCls C (s.vertex p q p' q' (Sum.inr u)) =
      (B.mapCls CB u).map (Function.Embedding.inr.trans (s.vertex p q p' q').toEmbedding) := by
  ext w
  obtain ⟨(w | w), rfl⟩ := (s.vertex p q p' q').surjective w
  · rw [mem_mapCls, s.mapGlue_vertex_iff p q p' q' hA hB]
    refine iff_of_false (fun h => not_eqvGen_liftRel_inl_inr _ _ (.symm _ _ h)) fun h => ?_
    obtain ⟨x, -, hx⟩ := Finset.mem_map.1 h
    exact Sum.inr_ne_inl ((s.vertex p q p' q').injective hx)
  · rw [mem_mapCls, s.mapGlue_vertex_iff p q p' q' hA hB, eqvGen_liftRel_inr]
    refine Iff.trans ?_ (Finset.mem_map'
      (Function.Embedding.inr.trans (s.vertex p q p' q').toEmbedding)).symm
    rw [mem_mapCls]
    exact Iff.rfl

/-- Without marked points on the outer circle no port is a boundary point. -/
theorem pointCount_eq_zero_of_isEmpty {γ : Type} [DecidableEq γ] (K : Finset (Fin 0 ⊕ γ)) :
    pointCount K = 0 := by
  simp [pointCount]

include hA in
theorem mapGenus_vertex_inl (K : Finset (A.MapVertex OA OA')) :
    Z.mapGenus C (K.map (Function.Embedding.inl.trans (s.vertex p q p' q').toEmbedding)) =
      A.mapGenus CA K := by
  set W := Function.Embedding.inl.trans (s.vertex p q p' q').toEmbedding with hW
  have hout : (Finset.univ.filter fun x => Z.outPort O O' x ∈ K.map W) =
      ((Finset.univ.filter fun x => A.outPort OA OA' x ∈ K).map
        (Cobordism.leftPort _ _ _ _)).map
          (portEquiv (s.smoothingIso p q) (s.smoothingIso p' q')).toEmbedding := by
    ext x
    obtain ⟨x, rfl⟩ := (portEquiv (s.smoothingIso p q) (s.smoothingIso p' q')).surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
    constructor
    · intro h
      obtain ⟨y, hy, hxy⟩ := Finset.mem_map.1 h
      rcases y with y | ⟨a, y⟩
      · exact Finset.mem_map.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩,
          (portEquiv _ _).injective (Sum.inl_injective hxy)⟩
      · exact absurd hxy (by intro h'; exact Sum.inr_ne_inl h')
    · intro h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 h
      exact Finset.mem_map.2 ⟨A.outPort OA OA' y, (Finset.mem_filter.1 hy).2, rfl⟩
  have hweight : Z.mapWeight C (K.map W) = A.mapWeight CA K := by
    unfold mapWeight
    rw [← s.hole.sum_comp, Fintype.sum_sum_type, add_eq_left.2]
    · refine Finset.sum_congr rfl fun a _ => ?_
      have h : (Finset.univ.filter fun x => Z.holePort O O' (s.hole (Sum.inl a)) x ∈ K.map W) =
          (Finset.univ.filter fun x => A.holePort OA OA' a x ∈ K).map
            (readPort (p a) (p' a)).toEmbedding := by
        ext x
        obtain ⟨x, rfl⟩ := (readPort (p a) (p' a)).surjective x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
          Equiv.symm_apply_apply]
        exact Finset.mem_map' W (a := A.holePort OA OA' a x)
      rw [h]
      exact (hA a).sum_partWeight _
    · refine Finset.sum_eq_zero fun b _ => ?_
      have h : (Finset.univ.filter fun x => Z.holePort O O' (s.hole (Sum.inr b)) x ∈ K.map W) =
          ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun x _ h => ?_
        obtain ⟨x, rfl⟩ := (readPort (q b) (q' b)).surjective x
        obtain ⟨y, -, hy⟩ := Finset.mem_map.1 h
        exact Sum.inl_ne_inr ((s.vertex p q p' q').injective
          (a₂ := Sum.inr (B.holePort OB OB' b x)) hy)
      rw [h]
      rfl
  unfold mapGenus mapEuler
  rw [hout, hweight, circleCount_map, Cobordism.circleCount_leftPort,
    pointCount_eq_zero_of_isEmpty, pointCount_eq_zero_of_isEmpty]

include hB in
theorem mapGenus_vertex_inr (K : Finset (B.MapVertex OB OB')) :
    Z.mapGenus C (K.map (Function.Embedding.inr.trans (s.vertex p q p' q').toEmbedding)) =
      B.mapGenus CB K := by
  set W := Function.Embedding.inr.trans (s.vertex p q p' q').toEmbedding with hW
  have hout : (Finset.univ.filter fun x => Z.outPort O O' x ∈ K.map W) =
      ((Finset.univ.filter fun x => B.outPort OB OB' x ∈ K).map
        (Cobordism.rightPort _ _ _ _)).map
          (portEquiv (s.smoothingIso p q) (s.smoothingIso p' q')).toEmbedding := by
    ext x
    obtain ⟨x, rfl⟩ := (portEquiv (s.smoothingIso p q) (s.smoothingIso p' q')).surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
    constructor
    · intro h
      obtain ⟨y, hy, hxy⟩ := Finset.mem_map.1 h
      rcases y with y | ⟨b, y⟩
      · exact Finset.mem_map.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩,
          (portEquiv _ _).injective (Sum.inl_injective hxy)⟩
      · exact absurd hxy (by intro h'; exact Sum.inr_ne_inl h')
    · intro h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 h
      exact Finset.mem_map.2 ⟨B.outPort OB OB' y, (Finset.mem_filter.1 hy).2, rfl⟩
  have hweight : Z.mapWeight C (K.map W) = B.mapWeight CB K := by
    unfold mapWeight
    rw [← s.hole.sum_comp, Fintype.sum_sum_type, add_eq_right.2]
    · refine Finset.sum_congr rfl fun b _ => ?_
      have h : (Finset.univ.filter fun x => Z.holePort O O' (s.hole (Sum.inr b)) x ∈ K.map W) =
          (Finset.univ.filter fun x => B.holePort OB OB' b x ∈ K).map
            (readPort (q b) (q' b)).toEmbedding := by
        ext x
        obtain ⟨x, rfl⟩ := (readPort (q b) (q' b)).surjective x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
          Equiv.symm_apply_apply]
        exact Finset.mem_map' W (a := B.holePort OB OB' b x)
      rw [h]
      exact (hB b).sum_partWeight _
    · refine Finset.sum_eq_zero fun a _ => ?_
      have h : (Finset.univ.filter fun x => Z.holePort O O' (s.hole (Sum.inl a)) x ∈ K.map W) =
          ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun x _ h => ?_
        obtain ⟨x, rfl⟩ := (readPort (p a) (p' a)).surjective x
        obtain ⟨y, -, hy⟩ := Finset.mem_map.1 h
        exact Sum.inr_ne_inl ((s.vertex p q p' q').injective
          (a₂ := Sum.inl (A.holePort OA OA' a x)) hy)
      rw [h]
      rfl
  unfold mapGenus mapEuler
  rw [hout, hweight, circleCount_map, Cobordism.circleCount_rightPort,
    pointCount_eq_zero_of_isEmpty, pointCount_eq_zero_of_isEmpty]

include hA hB in
/-- **The cobordism composed by a split diagram** is the disjoint union of those that its parts
compose, read along the renamings of the loops. -/
theorem map_eq_transport :
    Z.map C = ((A.map CA).disjointUnion (B.map CB)).transport (s.smoothingIso p q)
      (s.smoothingIso p' q') := by
  rw [Cobordism.eq_transport_iff]
  refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (portEquiv (s.smoothingIso p q) (s.smoothingIso p' q')).surjective x
    obtain ⟨y, rfl⟩ := (portEquiv (s.smoothingIso p q) (s.smoothingIso p' q')).surjective y
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Cobordism.disjointUnion_rel]
    obtain ⟨x, rfl⟩ := (unionSide _ _ _ _).symm.surjective x
    obtain ⟨y, rfl⟩ := (unionSide _ _ _ _).symm.surjective y
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have key := s.mapGlue_vertex_iff p q p' q' hA hB
      (Sum.map (A.outPort OA OA') (B.outPort OB OB') x)
      (Sum.map (A.outPort OA OA') (B.outPort OB OB') y)
    rcases x with x | x <;> rcases y with y | y
    · exact key.trans (eqvGen_liftRel_inl _ _)
    · exact key.trans (iff_of_false (not_eqvGen_liftRel_inl_inr _ _)
        (sumSetoid_inl_inr _ _ _ _))
    · exact key.trans (iff_of_false (fun h => not_eqvGen_liftRel_inl_inr _ _ (.symm _ _ h))
        (sumSetoid_inr_inl _ _ _ _))
    · exact key.trans (eqvGen_liftRel_inr _ _)
  · obtain ⟨x, rfl⟩ := (portEquiv (s.smoothingIso p q) (s.smoothingIso p' q')).surjective x
    rw [Equiv.symm_apply_apply, Cobordism.disjointUnion_genus]
    obtain ⟨x, rfl⟩ := (unionSide _ _ _ _).symm.surjective x
    rw [Equiv.apply_symm_apply]
    rcases x with x | x
    · exact (congrArg (Z.mapGenus C) (s.mapCls_vertex_inl p q p' q' hA hB (A.outPort OA OA' x))).trans
        (s.mapGenus_vertex_inl p q p' q' hA _)
    · exact (congrArg (Z.mapGenus C) (s.mapCls_vertex_inr p q p' q' hA hB (B.outPort OB OB' x))).trans
        (s.mapGenus_vertex_inr p q p' q' hB _)
  · show ∑ i, (C i).closed = (∑ a, (CA a).closed) + ∑ b, (CB b).closed
    rw [← s.hole.sum_comp, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => (hA a).closed_eq)
      (Finset.sum_congr rfl fun b _ => (hB b).closed_eq)

end Splitting

end ArcDiagram

end BarNatan
