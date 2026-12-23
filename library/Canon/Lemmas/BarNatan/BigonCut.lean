/-
A bigon contained in the record of a link diagram.
-/
import Canon.BarNatan.LinkCode
import Canon.Lemmas.BarNatan.SubtangleCut

/-!
# A bigon in a diagram

The bigon of a second Reidemeister move can be cut out of a diagram.  A diagram contains it when
two darts that are next to one another at a crossing lead to one other crossing and bound a face
there, the first of them passes over at both crossings and the face touches nothing else.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.isCutShape_bigon`;
* `BarNatan.OrientedTangleDiagram.IsBigonAt`, `IsBigonAt.subtangle`: the bigon in a diagram, with
  its darts.
-/

noncomputable section

namespace BarNatan.OrientedTangleDiagram

open ArcDiagram

/-- A bigon can be cut out of a diagram. -/
theorem isCutShape_bigon (a c : Bool) : IsCutShape (bigon a c) where
  loops_eq := rfl
  length_pos := Nat.succ_pos _
  pair_end := by
    show ∀ q : Fin 4, ∃ y, TangleDiagram.bigon.arcs.pair (Sum.inl q) = Sum.inr y
    decide +kernel
  numPieces_eq := by
    show TangleDiagram.bigon.arcs.numPieces = 1
    decide +kernel
  regions_eq := rfl
  region_end_injective := by
    show Function.Injective fun q : Fin 4 => TangleDiagram.bigon.region (Sum.inl q)
    decide +kernel
  region_inner_unique := by
    show ∀ y y' : (_ : Fin 2) × Fin 4,
      (∀ q : Fin 4, TangleDiagram.bigon.region (Sum.inl q) ≠
        TangleDiagram.bigon.region (Sum.inr y)) →
      (∀ q : Fin 4, TangleDiagram.bigon.region (Sum.inl q) ≠
        TangleDiagram.bigon.region (Sum.inr y')) →
      TangleDiagram.bigon.region (Sum.inr y) = TangleDiagram.bigon.region (Sum.inr y')
    decide +kernel

/-- The dart at each end of the bigon. -/
theorem endDart_bigon (a c : Bool) (q : Fin 4) :
    Subtangle.endDart (isCutShape_bigon a c) q =
      (![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩] : Fin 4 → (_ : Fin 2) × Fin 4) q := by
  have key : ∀ q : Fin 4, @Eq (ArcEnd (Fin 2) (fun _ => 4) 4)
      (TangleDiagram.bigon.arcs.pair (Sum.inl q))
      (Sum.inr ((![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩] : Fin 4 → (_ : Fin 2) × Fin 4) q)) := by
    intro q
    fin_cases q <;> rfl
  exact Sum.inr_injective ((Subtangle.pair_inl (isCutShape_bigon a c) q).symm.trans (key q))

variable (U : OrientedTangleDiagram []) (x : U.toCode.1.Dart)

/-- The dart `x` and the next one at its crossing are the sides of a bigon, the first passing
over at both ends, and the face between them touches nothing else. -/
structure IsBigonAt : Prop where
  /-- The two corners are different crossings. -/
  crossing_ne : (U.toCode.1.edge x).1 ≠ x.1
  /-- The sides bound a face. -/
  face : U.toCode.1.rot (U.toCode.1.edge (U.toCode.1.rot x)) = U.toCode.1.edge x
  /-- The first side is over at the first corner. -/
  over : U.toCode.1.isOver x = true
  /-- The first side is over at the second corner. -/
  over_edge : U.toCode.1.isOver (U.toCode.1.edge x) = true
  /-- No other dart is at the region inside. -/
  region_ne : ∀ d : U.toCode.1.Dart, d ≠ x → d ≠ U.toCode.1.rot x → d ≠ U.toCode.1.edge x →
    d ≠ U.toCode.1.edge (U.toCode.1.rot x) →
    U.region (Sum.inr ⟨d.1, d.2⟩) ≠
      U.region (Sum.inr ⟨(U.toCode.1.rot x).1, (U.toCode.1.rot x).2⟩)
  /-- The region inside is not the outer one. -/
  base_ne : U.base none ≠ U.region (Sum.inr ⟨(U.toCode.1.rot x).1, (U.toCode.1.rot x).2⟩)
  /-- No closed curve is at the region inside. -/
  sides_ne : ∀ l, U.region (Sum.inr ⟨(U.toCode.1.rot x).1, (U.toCode.1.rot x).2⟩) ∉ U.sides l

namespace IsBigonAt

variable {U x} (h : U.IsBigonAt x)

/-- The first corner and the second. -/
def corners (_ : U.IsBigonAt x) : Fin 2 → Fin U.numCrossings := ![x.1, (U.toCode.1.edge x).1]

/-- The turns at the two corners. -/
def turns (_ : U.IsBigonAt x) : Fin 2 → Fin 4 :=
  ![(show Fin 4 from x.2) - 2, (show Fin 4 from (U.toCode.1.edge x).2) - 1]

/-- The place of a dart of the bigon. -/
def place (y : (_ : Fin 2) × Fin 4) : U.toCode.1.Dart :=
  (h.corners y.1, (y.2 + h.turns y.1 : Fin 4))

theorem place_zero_two : h.place ⟨0, 2⟩ = x :=
  Prod.ext rfl ((by decide : ∀ p : Fin 4, 2 + (p - 2) = p) x.2)

theorem place_zero_three : h.place ⟨0, 3⟩ = U.toCode.1.rot x :=
  Prod.ext rfl ((by decide : ∀ p : Fin 4, 3 + (p - 2) = p + 1) x.2)

theorem place_one_one : h.place ⟨1, 1⟩ = U.toCode.1.edge x :=
  Prod.ext rfl ((by decide : ∀ p : Fin 4, 1 + (p - 1) = p) (U.toCode.1.edge x).2)

theorem place_one_zero : h.place ⟨1, 0⟩ = U.toCode.1.edge (U.toCode.1.rot x) :=
  Prod.ext (congrArg Prod.fst h.face).symm
    ((by decide : ∀ p p' : Fin 4, p + 1 = p' → 0 + (p' - 1) = p)
      (U.toCode.1.edge (U.toCode.1.rot x)).2 (U.toCode.1.edge x).2 (congrArg Prod.snd h.face))

theorem place_opp (y : (_ : Fin 2) × Fin 4) :
    h.place ⟨y.1, y.2 + 2⟩ = U.toCode.1.opp (h.place y) :=
  Prod.ext rfl (add_right_comm y.2 2 (h.turns y.1))

theorem place_injective : Function.Injective h.place := by
  rintro ⟨i, p⟩ ⟨i', p'⟩ e
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  obtain rfl : i = i' := by
    have hne := h.crossing_ne
    fin_cases i <;> fin_cases i'
    exacts [rfl, absurd e1.symm hne, absurd e1 hne, rfl]
  exact congrArg (Sigma.mk i) (add_right_cancel (a := p) (c := p') e2)

/-- The inner dart of the bigon as a marked point of the diagram. -/
theorem inr_place_zero_three :
    (Sum.inr ⟨h.corners 0, (3 : Fin 4) + h.turns 0⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) =
      Sum.inr ⟨(U.toCode.1.rot x).1, (U.toCode.1.rot x).2⟩ :=
  congrArg (fun d : U.toCode.1.Dart => (Sum.inr ⟨d.1, d.2⟩ :
    ArcEnd (Fin U.numCrossings) (fun _ => 4) 0)) h.place_zero_three

/-- **The bigon in the diagram**, directed as its sides are. -/
def subtangle : Subtangle U
    (bigon (U.toCode.2.out x) (U.toCode.2.out (U.toCode.1.rot x))) where
  crossing := h.corners
  rot := h.turns
  crossing_injective i i' e := by
    have hne := h.crossing_ne
    change (![x.1, (U.toCode.1.edge x).1] : Fin 2 → _) i =
      (![x.1, (U.toCode.1.edge x).1] : Fin 2 → _) i' at e
    fin_cases i <;> fin_cases i'
    exacts [rfl, absurd e.symm hne, absurd e hne, rfl]
  pair_eq y y' hy := by
    have key : ∀ y y' : (_ : Fin 2) × Fin 4,
        @Eq (ArcEnd (Fin 2) (fun _ => 4) 4) (TangleDiagram.bigon.arcs.pair (Sum.inr y))
          (Sum.inr y') →
        (y = ⟨0, 2⟩ ∧ y' = ⟨1, 1⟩) ∨ (y = ⟨1, 1⟩ ∧ y' = ⟨0, 2⟩) ∨
          (y = ⟨0, 3⟩ ∧ y' = ⟨1, 0⟩) ∨ y = ⟨1, 0⟩ ∧ y' = ⟨0, 3⟩ := by
      rintro ⟨i, p⟩ y' e
      change Fin 2 at i
      fin_cases i <;> fin_cases p
      all_goals cases e
      all_goals first
        | exact .inl ⟨rfl, rfl⟩
        | exact .inr (.inl ⟨rfl, rfl⟩)
        | exact .inr (.inr (.inl ⟨rfl, rfl⟩))
        | exact .inr (.inr (.inr ⟨rfl, rfl⟩))
    have hedge : U.toCode.1.edge (h.place y) = h.place y' := by
      rcases key y y' hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h.place_zero_two, h.place_one_one]
      · rw [h.place_zero_two, h.place_one_one, U.toCode.1.edge_edge]
      · rw [h.place_zero_three, h.place_one_zero]
      · rw [h.place_zero_three, h.place_one_zero, U.toCode.1.edge_edge]
    exact (inr_dartOf _).symm.trans
      (congrArg (fun d : U.toCode.1.Dart => (Sum.inr ⟨d.1, d.2⟩ :
        ArcEnd (Fin U.numCrossings) (fun _ => 4) 0)) hedge)
  oddOver_eq := by
    have k₀ : ∀ (b : Bool) (p : Fin 4), (decide (p = 1 ∨ p = 3) == b) = true →
        b = (false != decide (p - 2 = 1 ∨ p - 2 = 3)) := by decide
    have k₁ : ∀ (b : Bool) (p : Fin 4), (decide (p = 1 ∨ p = 3) == b) = true →
        b = (true != decide (p - 1 = 1 ∨ p - 1 = 3)) := by decide
    show ∀ i : Fin 2, U.oddOver (h.corners i) =
      (TangleDiagram.bigon.oddOver i != decide (h.turns i = 1 ∨ h.turns i = 3))
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have e := k₀ (U.oddOver x.1) (x.2 : Fin 4) h.over
      rw [show TangleDiagram.bigon.oddOver (0 : Fin 2) = false from rfl,
        show h.corners 0 = x.1 from rfl, show h.turns 0 = (show Fin 4 from x.2) - 2 from rfl]
      exact e
    · have e := k₁ (U.oddOver (U.toCode.1.edge x).1) ((U.toCode.1.edge x).2 : Fin 4) h.over_edge
      rw [show TangleDiagram.bigon.oddOver (1 : Fin 2) = true from rfl,
        show h.corners 1 = (U.toCode.1.edge x).1 from rfl,
        show h.turns 1 = (show Fin 4 from (U.toCode.1.edge x).2) - 1 from rfl]
      exact e
  start_eq := by
    have hopp : ∀ y, U.toCode.2.out (h.place ⟨y.1, y.2 + 2⟩) = !U.toCode.2.out (h.place y) :=
      fun y => (congrArg U.toCode.2.out (h.place_opp y)).trans (U.toCode.2.out_opp _)
    have h02 := congrArg U.toCode.2.out h.place_zero_two
    have h03 := congrArg U.toCode.2.out h.place_zero_three
    have h11 : U.toCode.2.out (h.place ⟨1, 1⟩) = !U.toCode.2.out x :=
      (congrArg U.toCode.2.out h.place_one_one).trans (U.toCode.2.out_edge _)
    have h10 : U.toCode.2.out (h.place ⟨1, 0⟩) = !U.toCode.2.out (U.toCode.1.rot x) :=
      (congrArg U.toCode.2.out h.place_one_zero).trans (U.toCode.2.out_edge _)
    have h00 := hopp ⟨0, 2⟩
    have h01 := hopp ⟨0, 3⟩
    have h13 := hopp ⟨1, 1⟩
    have h12 := hopp ⟨1, 0⟩
    rw [h02] at h00
    rw [h03] at h01
    rw [h11, Bool.not_not] at h13
    rw [h10, Bool.not_not] at h12
    rintro ⟨i, p⟩
    show U.toCode.2.out (h.place ⟨i, p⟩) = _
    change Fin 2 at i
    fin_cases i <;> fin_cases p
    exacts [h00, h01, h02, h03, h10, h11, h12, h13]
  innerDart := (⟨0, 3⟩ : (_ : Fin 2) × Fin 4)
  innerDart_ne := by
    show ∀ q : Fin 4, TangleDiagram.bigon.region (Sum.inl q) ≠
      TangleDiagram.bigon.region (Sum.inr (⟨0, 3⟩ : (_ : Fin 2) × Fin 4))
    decide +kernel
  region_ne z hz := by
    have hz' : ∀ y y' : (_ : Fin 2) × Fin 4, TangleDiagram.bigon.arcs.pair (Sum.inr y) =
        Sum.inr y' → dartOf z ≠ h.place y := fun y y' e e' => hz y y' e
      ((inr_dartOf z).symm.trans (congrArg (fun d : U.toCode.1.Dart =>
        (Sum.inr ⟨d.1, d.2⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0)) e'))
    have harc : ∀ u : (_ : Fin 2) × Fin 4,
        (u = ⟨0, 2⟩ ∨ u = ⟨0, 3⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨1, 0⟩) →
        ∃ u', TangleDiagram.bigon.arcs.pair (Sum.inr u) = Sum.inr u' := by
      have t : ∀ u u' : (_ : Fin 2) × Fin 4,
          ((u = ⟨0, 2⟩ ∧ u' = ⟨1, 1⟩) ∨ (u = ⟨1, 1⟩ ∧ u' = ⟨0, 2⟩) ∨
            (u = ⟨0, 3⟩ ∧ u' = ⟨1, 0⟩) ∨ u = ⟨1, 0⟩ ∧ u' = ⟨0, 3⟩) →
          TangleDiagram.bigon.arcs.pair (Sum.inr u) = Sum.inr u' := by
        rintro u u' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
      rintro u (rfl | rfl | rfl | rfl)
      exacts [⟨_, t _ _ (.inl ⟨rfl, rfl⟩)⟩, ⟨_, t _ _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩,
        ⟨_, t _ _ (.inr (.inl ⟨rfl, rfl⟩))⟩, ⟨_, t _ _ (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩]
    have hne : ∀ u : (_ : Fin 2) × Fin 4,
        (u = ⟨0, 2⟩ ∨ u = ⟨0, 3⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨1, 0⟩) → dartOf z ≠ h.place u := fun u hu =>
      let ⟨u', hu'⟩ := harc u hu
      hz' u u' hu'
    have key := h.region_ne (dartOf z) (h.place_zero_two ▸ hne _ (.inl rfl))
      (h.place_zero_three ▸ hne _ (.inr (.inl rfl)))
      (h.place_one_one ▸ hne _ (.inr (.inr (.inl rfl))))
      (h.place_one_zero ▸ hne _ (.inr (.inr (.inr rfl))))
    intro e
    exact key ((congrArg U.region (inr_dartOf z)).trans
      (e.trans (congrArg U.region h.inr_place_zero_three)))
  base_ne e := h.base_ne (e.trans (congrArg U.region h.inr_place_zero_three))
  sides_ne l e := h.sides_ne l
    (Eq.mp (congrArg (fun z => U.region z ∈ U.sides l) h.inr_place_zero_three) e)

end IsBigonAt

end BarNatan.OrientedTangleDiagram

end
