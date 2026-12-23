/-
Colourings of link diagrams by quandles with good involutions, and the Reidemeister moves.
-/
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Lemmas.Diagram.FoxColouringMoves
import Canon.Lemmas.Diagram.Orientable
import Mathlib.Algebra.Quandle

/-!
# Colourings of link diagrams by quandles with good involutions

A good involution `ι` of a quandle `R` (Kamada) commutes with the action and makes the action of
`ι h` inverse to that of `h`; for a class of elements of a group that is closed under inverses it
is the inverse.  A colouring gives each dart an element of `R`, the two darts of an edge getting
elements exchanged by `ι`, so that no orientation of the diagram enters.  At a crossing the
overcrossing strand keeps its element and the element of the undercrossing strand is moved by the
action of the overcrossing one.

The number of these colourings is an invariant of Reidemeister equivalence.  It can separate
mutants, which the Fox colourings cannot.

## Main results

* `Diagram.PD.numQuandleColourings`: the number of colourings.
* `Diagram.PD.ReidemeisterEquivalent.numQuandleColourings_eq`: the invariance.
-/

open Function Quandles

/-- A good involution of a quandle. -/
structure Quandle.GoodInvolution (R : Type*) [Quandle R] where
  /-- The involution. -/
  inv : R → R
  /-- The map is an involution. -/
  inv_inv : ∀ x, inv (inv x) = x
  /-- The involution commutes with the action. -/
  act_inv : ∀ h x : R, h ◃ inv x = inv (h ◃ x)
  /-- The action of the image of `h` is inverse to that of `h`. -/
  inv_act : ∀ h x : R, inv h ◃ x = h ◃⁻¹ x

namespace Quandle.GoodInvolution

variable {R : Type*} [Quandle R] (ρ : GoodInvolution R)

theorem invAct_inv (h x : R) : h ◃⁻¹ ρ.inv x = ρ.inv (h ◃⁻¹ x) := by
  rw [← ρ.inv_act, ρ.act_inv, ρ.inv_act]

theorem inv_invAct (h x : R) : ρ.inv h ◃⁻¹ x = h ◃ x := by
  rw [← ρ.inv_act, ρ.inv_inv]

theorem self_act_inv (x : R) : x ◃ ρ.inv x = ρ.inv x := by
  rw [ρ.act_inv, Quandle.fix]

theorem inv_act_self (x : R) : ρ.inv x ◃ x = x := by
  rw [ρ.inv_act, Quandle.fix_inv]

theorem act_inv_act (h x : R) : ρ.inv h ◃ (h ◃ x) = x := by
  rw [ρ.inv_act, Rack.invAct_act_eq]

theorem inv_injective : Function.Injective ρ.inv :=
  Function.LeftInverse.injective ρ.inv_inv

end Quandle.GoodInvolution

namespace Diagram

namespace PD

variable {R : Type*} [Quandle R] (ρ : Quandle.GoodInvolution R)

/-- The rule of a colouring at the dart `d`: on the overcrossing strand the opposite dart has the
involute colour, and on the undercrossing strand the involute of the colour moved by the next
dart. -/
def QuandleRule (D : PD) (κ : D.Dart → R) (d : D.Dart) : Prop :=
  (D.isOver d = true → κ (D.opp d) = ρ.inv (κ d)) ∧
    (D.isOver d = false → κ (D.opp d) = ρ.inv (κ (D.rot d) ◃ κ d))

/-- The number of colourings of a diagram by a quandle with a good involution: a component
without crossings is coloured freely. -/
noncomputable def numQuandleColourings (D : PD) : ℕ :=
  Nat.card {κ : D.Dart → R // (∀ d, κ (D.edge d) = ρ.inv (κ d)) ∧ ∀ d, D.QuandleRule ρ κ d} *
    Nat.card R ^ D.loops

/-! ### Erasing crossings -/

/-- A colour or its involute, according to a label of the dart. -/
def twist (b : Bool) (x : R) : R := if b then x else ρ.inv x

theorem twist_twist (b : Bool) (x : R) : twist ρ b (twist ρ b x) = x := by
  cases b <;> simp [twist, ρ.inv_inv]

theorem twist_not (b : Bool) (x : R) : twist ρ (!b) x = ρ.inv (twist ρ b x) := by
  cases b <;> simp [twist, ρ.inv_inv]

/-- An orientation is carried along when the strands through crossings are pulled straight. -/
theorem out_straightened (D : PD) (o : D.Orientation) {cs : List D.Crossing} (hcs : cs.Nodup)
    (d : D.Dart) : o.out (D.straightened cs d) = !o.out d := by
  induction cs generalizing d with
  | nil => exact o.out_edge d
  | cons c cs ih =>
    have hcs' := (List.nodup_cons.1 hcs).2
    have h02 : ((c, 0) : D.Dart) ≠ (c, 2) := mk_ne_mk_of_ne c (by decide)
    have h13 : ((c, 1) : D.Dart) ≠ (c, 3) := mk_ne_mk_of_ne c (by decide)
    have key : ∀ (g : D.Dart → D.Dart) (a b : D.Dart), (∀ x, g (g x) = x) → (∀ x, g x ≠ x) →
        a ≠ b → (∀ x, o.out (g x) = !o.out x) → o.out b = !o.out a →
        ∀ x, o.out (detach g a b x) = !o.out x := by
      intro g a b g2 gne hab hg hb x
      have hsw : ∀ y, o.out (Equiv.swap a (g b) y) = o.out y := fun y => by
        have : o.out (g b) = o.out a := by rw [hg, hb, Bool.not_not]
        rcases eq_or_ne y a with rfl | h1
        · rw [Equiv.swap_apply_left, this]
        rcases eq_or_ne y (g b) with rfl | h2
        · rw [Equiv.swap_apply_right, this]
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      show o.out (Equiv.swap a (g b) (g (Equiv.swap a (g b) x))) = _
      rw [hsw, hg, hsw]
    show o.out (detach (detach (D.straightened cs) (c, 0) (c, 2)) (c, 1) (c, 3) d) = _
    exact key _ _ _ (detach_detach (D.straightened_straightened cs) _ _)
      (detach_ne (D.straightened_ne cs) _ _) h13
      (key _ _ _ (D.straightened_straightened cs) (D.straightened_ne cs) h02 (ih hcs')
        (o.out_opp (c, 0))) (o.out_opp (c, 1)) d

/-- The functions that are exchanged by the involution along a pairing are the twists of those
that are constant along it. -/
theorem twist_pair_iff {D : PD} (o : D.Orientation) {g : D.Dart → D.Dart}
    (hg : ∀ d, o.out (g d) = !o.out d) (θ : D.Dart → R) :
    (∀ d, twist ρ (o.out (g d)) (θ (g d)) = ρ.inv (twist ρ (o.out d) (θ d))) ↔
      ∀ d, θ (g d) = θ d := by
  refine forall_congr' fun d => ?_
  rw [hg, twist_not]
  constructor
  · intro h
    have := congrArg (twist ρ (o.out d)) (ρ.inv_injective h)
    rwa [twist_twist, twist_twist] at this
  · intro h
    rw [h]

/-- Passing straight through a crossing, for a twisted function. -/
theorem twist_straight_iff {D : PD} (o : D.Orientation) (θ : D.Dart → R) (c : D.Crossing)
    (i : ZMod 4) :
    twist ρ (o.out (c, i + 2)) (θ (c, i + 2)) = ρ.inv (twist ρ (o.out (c, i)) (θ (c, i))) ↔
      θ (c, i) = θ (c, i + 2) := by
  rw [show o.out (c, i + 2) = !o.out (c, i) from o.out_opp (c, i), twist_not]
  constructor
  · intro h
    have := congrArg (twist ρ (o.out (c, i))) (ρ.inv_injective h)
    rw [twist_twist, twist_twist] at this
    exact this.symm
  · intro h
    rw [h]

/-- **Erasing crossings.**  The colourings of a diagram with crossings erased are the colourings
of the bigger diagram that pass straight through the erased crossings. -/
theorem ErasesVia.numQuandleColourings_eq [Nonempty R] {D' D : PD} {cs : List D'.Crossing}
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} (hcs : cs.Nodup)
    (h : D'.ErasesVia cs D f r) :
    D.numQuandleColourings ρ =
      Nat.card {κ : D'.Dart → R // (∀ d, κ (D'.edge d) = ρ.inv (κ d)) ∧
        (∀ c ∈ cs, ∀ i, κ (c, i + 2) = ρ.inv (κ (c, i))) ∧
          ∀ d, d.1 ∉ cs → D'.QuandleRule ρ κ d} * Nat.card R ^ D'.loops := by
  classical
  obtain ⟨z⟩ := ‹Nonempty R›
  obtain ⟨o⟩ := D'.nonempty_orientation
  let _ : Zero R := ⟨z⟩
  have e1 : Nat.card {κ : D'.Dart → R // (∀ d, κ (D'.edge d) = ρ.inv (κ d)) ∧
        (∀ c ∈ cs, ∀ i, κ (c, i + 2) = ρ.inv (κ (c, i))) ∧
          ∀ d, d.1 ∉ cs → D'.QuandleRule ρ κ d} =
      Nat.card {θ : D'.Dart → R // (∀ d, θ (D'.edge d) = θ d) ∧
        (∀ c ∈ cs, ∀ i, θ (c, i) = θ (c, i + 2)) ∧
          ∀ d, d.1 ∉ cs → D'.QuandleRule ρ (fun e => twist ρ (o.out e) (θ e)) d} := by
    refine Nat.card_congr (Equiv.subtypeEquiv
      ⟨fun κ e => twist ρ (o.out e) (κ e), fun θ e => twist ρ (o.out e) (θ e),
        fun κ => funext fun e => twist_twist ρ _ _, fun θ => funext fun e => twist_twist ρ _ _⟩
      fun κ => ?_)
    show _ ↔ (∀ d, twist ρ (o.out (D'.edge d)) (κ (D'.edge d)) = twist ρ (o.out d) (κ d)) ∧
      (∀ c ∈ cs, ∀ i, twist ρ (o.out (c, i)) (κ (c, i)) =
        twist ρ (o.out (c, i + 2)) (κ (c, i + 2))) ∧
      ∀ d, d.1 ∉ cs → D'.QuandleRule ρ (fun e => twist ρ (o.out e) (twist ρ (o.out e) (κ e))) d
    have hk : (fun e => twist ρ (o.out e) (twist ρ (o.out e) (κ e))) = κ :=
      funext fun e => twist_twist ρ _ _
    refine and_congr ?_ (and_congr (forall_congr' fun c => imp_congr_right fun _ =>
      forall_congr' fun i => ?_) (by rw [hk]))
    · conv_lhs => rw [← hk]
      exact twist_pair_iff ρ o o.out_edge fun e => twist ρ (o.out e) (κ e)
    · conv_lhs => rw [← hk]
      exact twist_straight_iff ρ o (fun e => twist ρ (o.out e) (κ e)) c i
  rw [e1, D'.card_straightened hcs
    (fun θ : D'.Dart → R => ∀ d, d.1 ∉ cs →
      D'.QuandleRule ρ (fun e => twist ρ (o.out e) (θ e)) d)
    (fun θ θ' hθ => forall_congr' fun d => imp_congr_right fun hd => by
      unfold QuandleRule
      dsimp only
      rw [hθ d hd, hθ (D'.opp d) hd, hθ (D'.rot d) hd])]
  obtain ⟨hloops, hf, hrange, hedge, hover⟩ := h
  rw [numQuandleColourings, hloops, pow_add]
  have hnotmem : ∀ x, f x ∉ cs := fun x hx => (hrange (f x)).1 hx x rfl
  have hex : ∀ b, b ∉ cs → ∃ x, f x = b := fun b hb => by
    by_contra hne
    exact hb ((hrange b).2 fun x hx => hne ⟨x, hx⟩)
  let j : D.Dart → D'.Dart := fun d => (f d.1, d.2 + r d.1)
  have hj_edge : ∀ d, D'.straightened cs (j d) = j (D.edge d) := fun d => hedge d.1 d.2
  have hj_over : ∀ d, D'.isOver (j d) = D.isOver d := fun d => hover d.1 d.2
  have hj_opp : ∀ d, D'.opp (j d) = j (D.opp d) := fun d =>
    Prod.ext rfl (add_right_comm d.2 (r d.1) 2)
  have hj_rot : ∀ d, D'.rot (j d) = j (D.rot d) := fun d =>
    Prod.ext rfl (add_right_comm d.2 (r d.1) 1)
  have hrule : ∀ (κ' : D'.Dart → R) (d : D.Dart),
      D'.QuandleRule ρ κ' (j d) ↔ D.QuandleRule ρ (κ' ∘ j) d := fun κ' d => by
    unfold QuandleRule
    rw [hj_over, hj_opp, hj_rot]
    rfl
  have hsurj : ∀ d' : D'.Dart, d'.1 ∉ cs → ∃ d, j d = d' := fun d' hd' => by
    obtain ⟨x, hx⟩ := hex d'.1 hd'
    exact ⟨(x, d'.2 - r x), Prod.ext hx (sub_add_cancel d'.2 (r x))⟩
  have hjinj : Function.Injective j := fun d d' e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have := hf e1
    exact Prod.ext this (by rw [this] at e2; exact add_right_cancel e2)
  have e2 : Nat.card {κ : D.Dart → R // (∀ d, κ (D.edge d) = ρ.inv (κ d)) ∧
        ∀ d, D.QuandleRule ρ κ d} =
      Nat.card {θ : D'.Dart → R // (∀ d, θ (D'.straightened cs d) = θ d) ∧
        (∀ c ∈ cs, ∀ i, θ (c, i) = 0) ∧
          ∀ d, d.1 ∉ cs → D'.QuandleRule ρ (fun e => twist ρ (o.out e) (θ e)) d} := by
    refine (Nat.card_congr (Equiv.ofBijective
      (fun θ : {θ : D'.Dart → R // (∀ d, θ (D'.straightened cs d) = θ d) ∧
        (∀ c ∈ cs, ∀ i, θ (c, i) = 0) ∧
          ∀ d, d.1 ∉ cs → D'.QuandleRule ρ (fun e => twist ρ (o.out e) (θ e)) d} =>
        (⟨fun d => twist ρ (o.out (j d)) (θ.1 (j d)), fun d => ?edge,
          fun d => (hrule _ d).1 (θ.2.2.2 (j d) (hnotmem d.1))⟩ :
            {κ : D.Dart → R // (∀ d, κ (D.edge d) = ρ.inv (κ d)) ∧ ∀ d, D.QuandleRule ρ κ d}))
      (Function.bijective_iff_has_inverse.2
        ⟨fun κ => ⟨Function.extend j (fun d => twist ρ (o.out (j d)) (κ.1 d)) fun _ => 0,
          fun d' => ?straight, fun c hc i => ?zero, fun d' hd' => ?rule⟩,
          fun θ => Subtype.ext (funext fun d' => ?li),
          fun κ => Subtype.ext (funext fun d => ?ri)⟩))).symm
    case edge =>
      show twist ρ (o.out (j (D.edge d))) (θ.1 (j (D.edge d))) = _
      rw [← hj_edge, out_straightened D' o hcs, twist_not, θ.2.1]
    case straight =>
      by_cases hd' : d'.1 ∈ cs
      · have hn : ∀ e : D'.Dart, e.1 ∈ cs → ¬∃ d, j d = e := fun e he ⟨d, hd⟩ =>
          hnotmem d.1 (by rw [← hd] at he; exact he)
        rw [Function.extend_apply' _ _ _ (hn d' hd'), Function.extend_apply' _ _ _ (hn _ ?_)]
        rw [show D'.straightened cs d' = (d'.1, d'.2 + 2) from D'.straightened_of_mem hd' d'.2]
        exact hd'
      · obtain ⟨d, rfl⟩ := hsurj d' hd'
        rw [hj_edge, hjinj.extend_apply, hjinj.extend_apply, κ.2.1, ← hj_edge,
          out_straightened D' o hcs, twist_not]
        cases o.out (j d) <;> simp [twist, ρ.inv_inv]
    case zero =>
      exact Function.extend_apply' _ _ _ fun ⟨d, hd⟩ =>
        hnotmem d.1 (by rw [show f d.1 = c from congrArg Prod.fst hd]; exact hc)
    case rule =>
      obtain ⟨d, rfl⟩ := hsurj d' hd'
      refine (hrule _ d).2 ?_
      have e : (fun e => twist ρ (o.out e)
          (Function.extend j (fun d => twist ρ (o.out (j d)) (κ.1 d)) (fun _ => 0) e)) ∘ j = κ.1 :=
        funext fun d => by
          show twist ρ _ _ = _
          rw [hjinj.extend_apply, twist_twist]
      rw [e]
      exact κ.2.2 d
    case li =>
      show Function.extend j (fun d => twist ρ (o.out (j d)) (twist ρ (o.out (j d)) (θ.1 (j d))))
        (fun _ => 0) d' = θ.1 d'
      by_cases hd' : d'.1 ∈ cs
      · rw [Function.extend_apply' _ _ _ fun ⟨d, hd⟩ =>
          hnotmem d.1 (by rw [← hd] at hd'; exact hd')]
        exact (θ.2.2.1 d'.1 hd' d'.2).symm
      · obtain ⟨d, rfl⟩ := hsurj d' hd'
        rw [hjinj.extend_apply, twist_twist]
    case ri =>
      show twist ρ (o.out (j d))
        (Function.extend j (fun d => twist ρ (o.out (j d)) (κ.1 d)) (fun _ => 0) (j d)) = κ.1 d
      rw [hjinj.extend_apply, twist_twist]
  rw [e2]
  ring

/-! ### Crossings -/

/-- The rule at a crossing, for the colours of its four darts in their order around it: `o` tells
whether the first dart lies on the overcrossing strand. -/
def QuandleCrossingRule (o : Bool) (v₀ v₁ v₂ v₃ : R) : Prop :=
  if o then v₂ = ρ.inv v₀ ∧ v₃ = ρ.inv (v₂ ◃ v₁) else v₃ = ρ.inv v₁ ∧ v₂ = ρ.inv (v₁ ◃ v₀)

/-- The rule at the four darts of a crossing, counted from a dart of the undercrossing strand. -/
theorem forall_quandleRule_iff (D : PD) (κ : D.Dart → R) {c : D.Crossing} {k : ZMod 4}
    (hk : D.isOver (c, k) = false) :
    (∀ i, D.QuandleRule ρ κ (c, i)) ↔
      κ (c, k + 3) = ρ.inv (κ (c, k + 1)) ∧ κ (c, k + 2) = ρ.inv (κ (c, k + 1) ◃ κ (c, k)) := by
  obtain ⟨e12, e22, e32, e21, e31, -⟩ := dartLabel_add_add k
  have o1 : D.isOver (c, k + 1) = true := by rw [D.isOver_rot, hk]; rfl
  have o2 : D.isOver (c, k + 2) = false := by
    rw [show k + 2 = k + 1 + 1 by ring, D.isOver_rot, o1]; rfl
  have o3 : D.isOver (c, k + 3) = true := by rw [← e21, D.isOver_rot, o2]; rfl
  constructor
  · intro h
    refine ⟨?_, (h k).2 hk⟩
    have := (h (k + 1)).1 o1
    change κ (c, k + 1 + 2) = _ at this
    rwa [e12] at this
  · rintro ⟨h1, h2⟩ i
    rcases dartLabel_eq_add i k with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd (hk.symm.trans h) (by decide), fun _ => h2⟩
    · refine ⟨fun _ => ?_, fun h => absurd (o1.symm.trans h) (by decide)⟩
      show κ (c, k + 1 + 2) = _
      rw [e12]
      exact h1
    · refine ⟨fun h => absurd (o2.symm.trans h) (by decide), fun _ => ?_⟩
      show κ (c, k + 2 + 2) = ρ.inv (κ (c, k + 2 + 1) ◃ κ (c, k + 2))
      rw [e22, e21, h1, h2, ρ.act_inv, ρ.act_inv_act, ρ.inv_inv]
    · refine ⟨fun _ => ?_, fun h => absurd (o3.symm.trans h) (by decide)⟩
      show κ (c, k + 3 + 2) = ρ.inv (κ (c, k + 3))
      rw [e32, h1, ρ.inv_inv]

/-- The rule at the four darts of a crossing, counted from any of them. -/
theorem forall_quandleRule_iff_crossingRule (D : PD) (κ : D.Dart → R) (c : D.Crossing)
    (k : ZMod 4) :
    (∀ i, D.QuandleRule ρ κ (c, i)) ↔ QuandleCrossingRule ρ (D.isOver (c, k)) (κ (c, k))
      (κ (c, k + 1)) (κ (c, k + 2)) (κ (c, k + 3)) := by
  cases h : D.isOver (c, k) with
  | false => exact D.forall_quandleRule_iff ρ κ h
  | true =>
    have h' : D.isOver (c, k + 1) = false := by rw [D.isOver_rot, h]; rfl
    rw [D.forall_quandleRule_iff ρ κ h', (by decide : ∀ k : ZMod 4, k + 1 + 1 = k + 2) k,
      (by decide : ∀ k : ZMod 4, k + 1 + 3 = k) k, (by decide : ∀ k : ZMod 4, k + 1 + 2 = k + 3) k]
    show _ ↔ κ (c, k + 2) = ρ.inv (κ (c, k)) ∧ _
    refine and_congr ⟨fun e => ?_, fun e => ?_⟩ Iff.rfl <;> rw [e, ρ.inv_inv]

/-- A function passes straight through a crossing exactly if it does so along the two strands,
counted from any dart. -/
theorem forall_straight_iff (D : PD) (κ : D.Dart → R) (c : D.Crossing) (k : ZMod 4) :
    (∀ i, κ (c, i + 2) = ρ.inv (κ (c, i))) ↔
      κ (c, k + 2) = ρ.inv (κ (c, k)) ∧ κ (c, k + 3) = ρ.inv (κ (c, k + 1)) := by
  obtain ⟨e12, e22, e32, -, -, -⟩ := dartLabel_add_add k
  constructor
  · intro h
    refine ⟨h k, ?_⟩
    have := h (k + 1)
    rwa [e12] at this
  · rintro ⟨h1, h2⟩ i
    rcases dartLabel_eq_add i k with rfl | rfl | rfl | rfl
    · exact h1
    · rw [e12]; exact h2
    · rw [e22, h1, ρ.inv_inv]
    · rw [e32, h2, ρ.inv_inv]

/-! ### The first move -/

/-- Adding a curl does not change the number of colourings. -/
theorem AddsCurl.numQuandleColourings_eq [Nonempty R] {D D' : PD} {positive : Bool}
    (h : AddsCurl positive D D') : D.numQuandleColourings ρ = D'.numQuandleColourings ρ := by
  obtain ⟨⟨c, k⟩, hd, -, f, r, h⟩ := h
  rw [h.numQuandleColourings_eq ρ (List.nodup_singleton _), numQuandleColourings]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun κ => and_congr_right fun hκ => ?_)
  have h1 : κ (c, k + 1) = ρ.inv (κ (c, k)) := by
    have := hκ (c, k)
    rwa [hd] at this
  have hcross : (∀ i, D'.QuandleRule ρ κ (c, i)) ↔ ∀ i, κ (c, i + 2) = ρ.inv (κ (c, i)) := by
    rw [D'.forall_quandleRule_iff_crossingRule ρ κ c k, D'.forall_straight_iff ρ κ c k, h1,
      QuandleCrossingRule]
    cases D'.isOver (c, k) with
    | true =>
      rw [if_pos rfl]
      refine and_congr_right fun h2 => ?_
      rw [h2, Quandle.fix]
    | false =>
      rw [if_neg (by decide), ρ.inv_act_self]
      exact and_comm
  constructor
  · rintro ⟨hs, hr⟩ ⟨c', i⟩
    rcases eq_or_ne c' c with rfl | hc
    · exact hcross.2 (hs c' List.mem_cons_self) i
    · exact hr _ (by simpa using hc)
  · intro hr
    refine ⟨fun c' hc' i => ?_, fun d' _ => hr d'⟩
    obtain rfl : c' = c := List.mem_singleton.1 hc'
    exact hcross.1 (fun i => hr _) i

/-- A first Reidemeister move does not change the number of colourings. -/
theorem IsOmega1.numQuandleColourings_eq [Nonempty R] {D D' : PD} (h : D.IsOmega1 D') :
    D.numQuandleColourings ρ = D'.numQuandleColourings ρ := by
  rcases h with ⟨s, h⟩ | ⟨s, h⟩
  · exact h.numQuandleColourings_eq ρ
  · exact (h.numQuandleColourings_eq ρ).symm

/-! ### The second move -/

/-- The colourings at a face with two sides correspond to those that pass straight through its two
crossings. -/
theorem card_quandleRule_bigon (D : PD) {A B : D.Crossing} (hAB : A ≠ B) {k l : ZMod 4}
    (he : D.edge (A, k) = (B, l)) (hA : D.isOver (A, k) = false) (hB : D.isOver (B, l) = false)
    (hov : D.edge (B, l + 1) = (A, k + 3) ∨ D.edge (A, k + 1) = (B, l + 3)) :
    Nat.card {κ : D.Dart → R // (∀ d, κ (D.edge d) = ρ.inv (κ d)) ∧ ∀ d, D.QuandleRule ρ κ d} =
      Nat.card {κ : D.Dart → R // (∀ d, κ (D.edge d) = ρ.inv (κ d)) ∧
        (∀ c ∈ [A, B], ∀ i, κ (c, i + 2) = ρ.inv (κ (c, i))) ∧
          ∀ d, d.1 ∉ [A, B] → D.QuandleRule ρ κ d} := by
  classical
  have he' : D.edge (B, l) = (A, k) := by rw [← he, D.edge_edge]
  have hne : ((A, k) : D.Dart) ≠ (B, l) := fun e => hAB (congrArg Prod.fst e)
  let upd : (D.Dart → R) → R → D.Dart → R := fun κ x => update (update κ (A, k) x) (B, l) (ρ.inv x)
  have uA : ∀ κ x, upd κ x (A, k) = x := fun κ x => by
    simp only [upd, update_of_ne hne, update_self]
  have uB : ∀ κ x, upd κ x (B, l) = ρ.inv x := fun κ x => update_self _ _ _
  have uo : ∀ κ x d, d ≠ (A, k) → d ≠ (B, l) → upd κ x d = κ d := fun κ x d hda hdb => by
    simp only [upd, update_of_ne hdb, update_of_ne hda]
  have uj : ∀ (κ : D.Dart → R) x (j : ZMod 4), j ≠ 0 →
      upd κ x (A, k + j) = κ (A, k + j) ∧ upd κ x (B, l + j) = κ (B, l + j) := fun κ x j hj =>
    ⟨uo κ x _ (fun e => hj (by simpa using congrArg Prod.snd e))
      (fun e => hAB (congrArg Prod.fst e)),
     uo κ x _ (fun e => hAB (congrArg Prod.fst e).symm)
      (fun e => hj (by simpa using congrArg Prod.snd e))⟩
  have uout : ∀ κ x (d : D.Dart), d.1 ∉ [A, B] →
      (D.QuandleRule ρ (upd κ x) d ↔ D.QuandleRule ρ κ d) := fun κ x d hd => by
    have : ∀ e : D.Dart, e.1 = d.1 → upd κ x e = κ e := fun e h =>
      uo κ x e (fun e' => hd (by simp [← h, e'])) (fun e' => hd (by simp [← h, e']))
    unfold QuandleRule
    rw [this d rfl, this (D.opp d) rfl, this (D.rot d) rfl]
  have uedge : ∀ κ x, (∀ d, κ (D.edge d) = ρ.inv (κ d)) →
      ∀ d, upd κ x (D.edge d) = ρ.inv (upd κ x d) := fun κ x hκ d => by
    by_cases hda : d = (A, k)
    · rw [hda, he, uA, uB]
    by_cases hdb : d = (B, l)
    · rw [hdb, he', uA, uB, ρ.inv_inv]
    rw [uo κ x d hda hdb, uo κ x _ (fun e => hdb (by rw [← he, ← e, D.edge_edge]))
      (fun e => hda (by rw [← he', ← e, D.edge_edge])), hκ]
  have hover : ∀ κ : D.Dart → R, (∀ d, κ (D.edge d) = ρ.inv (κ d)) →
      κ (A, k + 3) = ρ.inv (κ (A, k + 1)) → κ (B, l + 3) = ρ.inv (κ (B, l + 1)) →
      κ (A, k + 1) = κ (B, l + 1) := fun κ hκ h1 h2 => by
    rcases hov with h | h
    · have := hκ (B, l + 1)
      rw [h, h1] at this
      exact ρ.inv_injective this
    · have := hκ (A, k + 1)
      rw [h, h2] at this
      exact (ρ.inv_injective this).symm
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have hedgeAB : ∀ κ : D.Dart → R, (∀ d, κ (D.edge d) = ρ.inv (κ d)) →
      κ (B, l) = ρ.inv (κ (A, k)) := fun κ hκ => by rw [← he, hκ]
  have mA : A ∈ [A, B] := List.mem_cons_self
  have mB : B ∈ [A, B] := List.mem_cons_of_mem _ List.mem_cons_self
  refine Nat.card_congr
    { toFun := fun κ => ⟨upd κ.1 (ρ.inv (κ.1 (A, k + 2))), uedge _ _ κ.2.1, ?_,
        fun d hd => (uout _ _ d hd).2 (κ.2.2 d)⟩
      invFun := fun κ => ⟨upd κ.1 (κ.1 (A, k + 1) ◃⁻¹ ρ.inv (κ.1 (A, k + 2))),
        uedge _ _ κ.2.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨κ, hκ, hr⟩ := κ
    obtain ⟨a1, a2⟩ := (D.forall_quandleRule_iff ρ κ hA).1 fun i => hr (A, i)
    obtain ⟨b1, b2⟩ := (D.forall_quandleRule_iff ρ κ hB).1 fun i => hr (B, i)
    intro c hc
    show ∀ i, upd κ (ρ.inv (κ (A, k + 2))) (c, i + 2) = ρ.inv (upd κ (ρ.inv (κ (A, k + 2))) (c, i))
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [D.forall_straight_iff ρ _ c k, uA, (uj _ _ 2 h20).1, (uj _ _ 1 h10).1,
        (uj _ _ 3 h30).1, ρ.inv_inv]
      exact ⟨rfl, a1⟩
    · obtain rfl : c = B := List.mem_singleton.1 hc
      rw [D.forall_straight_iff ρ _ c l, uB, (uj _ _ 2 h20).2, (uj _ _ 1 h10).2,
        (uj _ _ 3 h30).2, ρ.inv_inv]
      refine ⟨?_, b1⟩
      rw [b2, hedgeAB κ hκ, ← hover κ hκ a1 b1, a2, ρ.act_inv, ρ.inv_inv]
  · obtain ⟨κ, hκ, hs, hr⟩ := κ
    obtain ⟨a1, a2⟩ := (D.forall_straight_iff ρ κ A k).1 (hs A mA)
    obtain ⟨b1, b2⟩ := (D.forall_straight_iff ρ κ B l).1 (hs B mB)
    intro d
    show D.QuandleRule ρ (upd κ (κ (A, k + 1) ◃⁻¹ ρ.inv (κ (A, k + 2)))) d
    by_cases hd : d.1 ∈ [A, B]
    · obtain ⟨c, i⟩ := d
      rcases List.mem_cons.1 hd with rfl | hd
      · refine (D.forall_quandleRule_iff ρ _ hA).2 ?_ i
        rw [uA, (uj _ _ 2 h20).1, (uj _ _ 1 h10).1, (uj _ _ 3 h30).1, Rack.act_invAct_eq,
          ρ.inv_inv]
        exact ⟨a2, rfl⟩
      · obtain rfl : c = B := List.mem_singleton.1 hd
        refine (D.forall_quandleRule_iff ρ _ hB).2 ?_ i
        rw [uB, (uj _ _ 2 h20).2, (uj _ _ 1 h10).2, (uj _ _ 3 h30).2, ← hover κ hκ a2 b2,
          ρ.act_inv, ρ.inv_inv, Rack.act_invAct_eq]
        refine ⟨?_, ?_⟩
        · rw [b2, hover κ hκ a2 b2]
        · rw [b1, hedgeAB κ hκ, a1, ρ.inv_inv]
    · exact (uout _ _ d hd).2 (hr d hd)
  · rintro ⟨κ, hκ, hr⟩
    obtain ⟨a1, a2⟩ := (D.forall_quandleRule_iff ρ κ hA).1 fun i => hr (A, i)
    apply Subtype.ext
    funext d
    show upd (upd κ (ρ.inv (κ (A, k + 2))))
      (upd κ (ρ.inv (κ (A, k + 2))) (A, k + 1) ◃⁻¹
        ρ.inv (upd κ (ρ.inv (κ (A, k + 2))) (A, k + 2))) d = κ d
    rw [(uj _ _ 1 h10).1, (uj _ _ 2 h20).1, a2, ρ.inv_inv, Rack.invAct_act_eq]
    by_cases hda : d = (A, k)
    · rw [hda, uA]
    by_cases hdb : d = (B, l)
    · rw [hdb, uB, hedgeAB κ hκ]
    rw [uo _ _ d hda hdb, uo _ _ d hda hdb]
  · rintro ⟨κ, hκ, hs, hr⟩
    obtain ⟨a1, -⟩ := (D.forall_straight_iff ρ κ A k).1 (hs A mA)
    apply Subtype.ext
    funext d
    show upd (upd κ (κ (A, k + 1) ◃⁻¹ ρ.inv (κ (A, k + 2))))
      (ρ.inv (upd κ (κ (A, k + 1) ◃⁻¹ ρ.inv (κ (A, k + 2))) (A, k + 2))) d = κ d
    rw [(uj _ _ 2 h20).1, a1, ρ.inv_inv]
    by_cases hda : d = (A, k)
    · rw [hda, uA]
    by_cases hdb : d = (B, l)
    · rw [hdb, uB, hedgeAB κ hκ]
    rw [uo _ _ d hda hdb, uo _ _ d hda hdb]

/-- Pushing one strand over another does not change the number of colourings. -/
theorem AddsBigon.numQuandleColourings_eq [Nonempty R] {D D' : PD} (h : AddsBigon D D') :
    D.numQuandleColourings ρ = D'.numQuandleColourings ρ := by
  obtain ⟨⟨A, ka⟩, ⟨B, kb⟩, hAB, h1, h2, ho, f, r, h⟩ := h
  have hAB' : A ≠ B := hAB
  change D'.edge (A, ka + 1) = (B, kb) at h1
  change D'.edge (B, kb + 1) = (A, ka) at h2
  rw [h.numQuandleColourings_eq ρ (by simpa using hAB'), numQuandleColourings]
  congr 1
  obtain ⟨-, -, -, -, -, e13⟩ := dartLabel_add_add ka
  obtain ⟨-, -, -, -, -, e13'⟩ := dartLabel_add_add kb
  cases hoa : D'.isOver (A, ka) with
  | true =>
    have hob : D'.isOver (B, kb) = false := by
      cases hb : D'.isOver (B, kb) with
      | true => exact absurd (hoa.trans hb.symm) ho
      | false => rfl
    exact (D'.card_quandleRule_bigon ρ hAB' h1 (by rw [D'.isOver_rot, hoa]; rfl) hob
      (Or.inl (by rw [e13]; exact h2))).symm
  | false =>
    have hob : D'.isOver (B, kb) = true := by
      cases hb : D'.isOver (B, kb) with
      | true => rfl
      | false => exact absurd (hoa.trans hb.symm) ho
    exact (D'.card_quandleRule_bigon ρ hAB' (by rw [← h2, D'.edge_edge]) hoa
      (by rw [D'.isOver_rot, hob]; rfl) (Or.inr (by rw [e13']; exact h1))).symm

/-- A second Reidemeister move does not change the number of colourings. -/
theorem IsOmega2.numQuandleColourings_eq [Nonempty R] {D D' : PD} (h : D.IsOmega2 D') :
    D.numQuandleColourings ρ = D'.numQuandleColourings ρ := by
  rcases h.addsBigon with h | h
  · exact h.numQuandleColourings_eq ρ
  · exact (h.numQuandleColourings_eq ρ).symm

/-! ### Relabellings -/

/-- The number of colourings does not depend on the labelling of the crossings and darts. -/
theorem Iso.numQuandleColourings_eq {D D' : PD} (h : D.Iso D') :
    D.numQuandleColourings ρ = D'.numQuandleColourings ρ := by
  obtain ⟨e, r, hv⟩ := (iso_iff D D').1 h
  rw [numQuandleColourings, numQuandleColourings, hv.loops_eq]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr hv.dartEquiv (Equiv.refl R))
    fun κ => ?_)
  have hk : ∀ d, (Equiv.arrowCongr hv.dartEquiv (Equiv.refl R)) κ (hv.dartEquiv d) = κ d :=
    fun d => by simp [Equiv.arrowCongr]
  refine and_congr ?_ ?_
  · refine ⟨fun hκ d' => ?_, fun hκ d => ?_⟩
    · obtain ⟨d, rfl⟩ := hv.dartEquiv.surjective d'
      rw [hv.edge_dartEquiv, hk, hk, hκ]
    · have := hκ (hv.dartEquiv d)
      rwa [hv.edge_dartEquiv, hk, hk] at this
  · refine ⟨fun hκ d' => ?_, fun hκ d => ?_⟩
    · obtain ⟨d, rfl⟩ := hv.dartEquiv.surjective d'
      have := hκ d
      unfold QuandleRule at this ⊢
      rw [hv.isOver_dartEquiv, hv.opp_dartEquiv, hv.rot_dartEquiv, hk, hk, hk]
      exact this
    · have := hκ (hv.dartEquiv d)
      unfold QuandleRule at this ⊢
      rwa [hv.isOver_dartEquiv, hv.opp_dartEquiv, hv.rot_dartEquiv, hk, hk, hk] at this

/-! ### The third move -/

open Goeritz

/-- The third move for colours: three strands in three layers bound a triangle, the rule holds at
its three crossings, and so it holds at a crossing of the flipped triangle. -/
theorem quandleCrossingRule_flip {x y z : Bool} (h : ¬(x = y ∧ y = z))
    {P₀ P₁ P₂ Q₀ Q₁ Q₂ S₀ S₁ S₂ : R}
    (h₀ : QuandleCrossingRule ρ x (ρ.inv Q₂) Q₀ S₂ P₀)
    (h₁ : QuandleCrossingRule ρ y (ρ.inv Q₀) Q₁ S₀ P₁)
    (h₂ : QuandleCrossingRule ρ z (ρ.inv Q₁) Q₂ S₁ P₂) :
    QuandleCrossingRule ρ x P₂ S₀ (if x then ρ.inv P₂ else ρ.inv (S₀ ◃ P₂))
      (if y then P₀ else S₁ ◃ P₀) := by
  cases x <;> cases y <;> cases z <;>
    simp [QuandleCrossingRule, ρ.inv_inv, ρ.act_inv, ρ.inv_act] at h h₀ h₁ h₂ ⊢ <;>
    obtain ⟨rfl, rfl⟩ := h₀ <;> obtain ⟨rfl, rfl⟩ := h₁ <;> obtain ⟨rfl, rfl⟩ := h₂ <;>
    (try simp only [ρ.act_inv, ρ.inv_invAct]) <;>
    first
    | rfl
    | exact congrArg ρ.inv Shelf.self_distrib
    | exact congrArg ρ.inv Shelf.self_distrib.symm

/-- The colours of the twelve darts at a triangle after the flip, on the model of the darts: the
outer ends keep their colours and each strand gets between its two crossings the colour that the
rule asks for. -/
def quandleFlipModel (o : Fin 3 → Bool) (k : Fin 3 × ZMod 4 → R) (q : Fin 3 × ZMod 4) : R :=
  if q.2 = 0 then k (q.1 - 1, 3) else if q.2 = 1 then k (q.1 + 1, 2)
  else if q.2 = 2 then
    (if o q.1 then ρ.inv (k (q.1 - 1, 3)) else ρ.inv (k (q.1 + 1, 2) ◃ k (q.1 - 1, 3)))
  else (if o (q.1 + 1) then k (q.1, 3) else k (q.1 + 2, 2) ◃ k (q.1, 3))

section Model

variable (o : Fin 3 → Bool) (k : Fin 3 × ZMod 4 → R)

/-- The model at a corner of the triangle. -/
theorem quandleFlipModel_zero (j : Fin 3) : quandleFlipModel ρ o k (j, 0) = k (j - 1, 3) :=
  if_pos rfl

/-- The model at the dart after a corner. -/
theorem quandleFlipModel_one (j : Fin 3) : quandleFlipModel ρ o k (j, 1) = k (j + 1, 2) := by
  rw [quandleFlipModel, if_neg (by decide : (1 : ZMod 4) ≠ 0), if_pos rfl]

/-- The model across a crossing from a corner. -/
theorem quandleFlipModel_two (j : Fin 3) :
    quandleFlipModel ρ o k (j, 2) =
      if o j then ρ.inv (k (j - 1, 3)) else ρ.inv (k (j + 1, 2) ◃ k (j - 1, 3)) := by
  rw [quandleFlipModel, if_neg (by decide : (2 : ZMod 4) ≠ 0),
    if_neg (by decide : (2 : ZMod 4) ≠ 1), if_pos rfl]

/-- The model at the dart before a corner. -/
theorem quandleFlipModel_three (j : Fin 3) :
    quandleFlipModel ρ o k (j, 3) =
      if o (j + 1) then k (j, 3) else k (j + 2, 2) ◃ k (j, 3) := by
  rw [quandleFlipModel, if_neg (by decide : (3 : ZMod 4) ≠ 0),
    if_neg (by decide : (3 : ZMod 4) ≠ 1), if_neg (by decide : (3 : ZMod 4) ≠ 2)]

/-- The model at the darts that were on the sides of the triangle. -/
theorem quandleFlipModel_of_inner (q : Fin 3 × ZMod 4) (hq : q.2 = 0 ∨ q.2 = 1) :
    quandleFlipModel ρ o k q = k (triSwap q) := by
  obtain ⟨j, m⟩ := q
  rcases hq with hq | hq
  · change m = 0 at hq
    subst hq
    rw [quandleFlipModel_zero, (by decide : ∀ j : Fin 3, triSwap (j, 0) = (j - 1, 3)) j]
  · change m = 1 at hq
    subst hq
    rw [quandleFlipModel_one, (by decide : ∀ j : Fin 3, triSwap (j, 1) = (j + 1, 2)) j]

/-- On the model the colours are exchanged by the involution along the new sides. -/
theorem quandleFlipModel_side (j : Fin 3) :
    quandleFlipModel ρ o k (j + 1, 2) = ρ.inv (quandleFlipModel ρ o k (j, 3)) := by
  rw [quandleFlipModel_three, quandleFlipModel_two, (by decide : ∀ j : Fin 3, j + 1 - 1 = j) j,
    (by decide : ∀ j : Fin 3, j + 1 + 1 = j + 2) j]
  split_ifs <;> rfl

/-- On the model the rule holds after the flip. -/
theorem crossingRule_quandleFlipModel (ho : ¬(o 0 = o 1 ∧ o 1 = o 2))
    (hside : ∀ j, k (j + 1, 0) = ρ.inv (k (j, 1)))
    (hk : ∀ j, QuandleCrossingRule ρ (o j) (k (j, 0)) (k (j, 1)) (k (j, 2)) (k (j, 3)))
    (j : Fin 3) :
    QuandleCrossingRule ρ (o j) (quandleFlipModel ρ o k (j, 0)) (quandleFlipModel ρ o k (j, 1))
      (quandleFlipModel ρ o k (j, 2)) (quandleFlipModel ρ o k (j, 3)) := by
  rw [quandleFlipModel_zero, quandleFlipModel_one, quandleFlipModel_two, quandleFlipModel_three]
  have ho' : ¬(o j = o (j + 1) ∧ o (j + 1) = o (j + 2)) := by
    rintro ⟨h1, h2⟩
    apply ho
    fin_cases j
    · exact ⟨h1, h2⟩
    · exact ⟨(h1.trans h2).symm, h1⟩
    · exact ⟨h2, (h1.trans h2).symm⟩
  have e0 : k (j, 0) = ρ.inv (k (j + 2, 1)) := by
    rw [← hside (j + 2), (by decide : ∀ j : Fin 3, j + 2 + 1 = j) j]
  have e2 : k (j + 2, 0) = ρ.inv (k (j + 1, 1)) := by
    rw [← hside (j + 1), (by decide : ∀ j : Fin 3, j + 1 + 1 = j + 2) j]
  have e3 : k (j + 2, 3) = k (j - 1, 3) := by
    rw [(by decide : ∀ j : Fin 3, j + 2 = j - 1) j]
  have h₀ := hk j
  rw [e0] at h₀
  have h₁ := hk (j + 1)
  rw [hside j] at h₁
  have h₂ := hk (j + 2)
  rw [e2, e3] at h₂
  exact quandleCrossingRule_flip ρ ho' h₀ h₁ h₂

/-- On the model, flipping back gives the colours back. -/
theorem quandleFlipModel_quandleFlipModel (hside : ∀ j, k (j + 1, 0) = ρ.inv (k (j, 1)))
    (hk : ∀ j, QuandleCrossingRule ρ (o j) (k (j, 0)) (k (j, 1)) (k (j, 2)) (k (j, 3)))
    (q : Fin 3 × ZMod 4) :
    quandleFlipModel ρ o (fun q' => quandleFlipModel ρ o k (q'.1, q'.2 + 2)) (q.1, q.2 + 2) =
      k q := by
  obtain ⟨j, m⟩ := q
  have e1 : ∀ j : Fin 3, j - 1 + 1 = j := by decide
  have e2 : ∀ j : Fin 3, j + 1 - 1 = j := by decide
  rcases (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) m with rfl | rfl | rfl | rfl
  · show quandleFlipModel ρ o (fun q' => quandleFlipModel ρ o k (q'.1, q'.2 + 2)) (j, 2) = k (j, 0)
    rw [quandleFlipModel_two]
    show (if o j then ρ.inv (quandleFlipModel ρ o k (j - 1, 1)) else
      ρ.inv (quandleFlipModel ρ o k (j + 1, 0) ◃ quandleFlipModel ρ o k (j - 1, 1))) = k (j, 0)
    rw [quandleFlipModel_one, quandleFlipModel_zero, e1, e2]
    have h := hk j
    unfold QuandleCrossingRule at h
    split_ifs at h ⊢ with ho
    · rw [h.1, ρ.inv_inv]
    · rw [h.1, h.2, ρ.act_inv, ρ.act_inv_act, ρ.inv_inv]
  · show quandleFlipModel ρ o (fun q' => quandleFlipModel ρ o k (q'.1, q'.2 + 2)) (j, 3) = k (j, 1)
    rw [quandleFlipModel_three]
    show (if o (j + 1) then quandleFlipModel ρ o k (j, 1) else
      quandleFlipModel ρ o k (j + 2, 0) ◃ quandleFlipModel ρ o k (j, 1)) = k (j, 1)
    rw [quandleFlipModel_one, quandleFlipModel_zero,
      (by decide : ∀ j : Fin 3, j + 2 - 1 = j + 1) j]
    have h := hk (j + 1)
    rw [hside j] at h
    unfold QuandleCrossingRule at h
    split_ifs at h ⊢ with ho
    · rw [h.1, ρ.inv_inv]
    · rw [h.1, h.2]; simp only [ρ.act_inv, ρ.inv_inv, ρ.act_inv_act]
  · show quandleFlipModel ρ o (fun q' => quandleFlipModel ρ o k (q'.1, q'.2 + 2)) (j, 0) = k (j, 2)
    rw [quandleFlipModel_zero]
    show quandleFlipModel ρ o k (j - 1, 1) = k (j, 2)
    rw [quandleFlipModel_one, e1]
  · show quandleFlipModel ρ o (fun q' => quandleFlipModel ρ o k (q'.1, q'.2 + 2)) (j, 1) = k (j, 3)
    rw [quandleFlipModel_one]
    show quandleFlipModel ρ o k (j + 1, 0) = k (j, 3)
    rw [quandleFlipModel_zero, e2]

end Model

/-- The rule at a corner of a triangle, on the model of its darts. -/
theorem forall_quandleRule_triDart_iff (D : PD) (a b c : D.Dart) (κ : D.Dart → R) (j : Fin 3) :
    (∀ m, D.QuandleRule ρ κ (triDart D a b c (j, m))) ↔
      QuandleCrossingRule ρ (D.isOver (triDart D a b c (j, 0))) (κ (triDart D a b c (j, 0)))
        (κ (triDart D a b c (j, 1))) (κ (triDart D a b c (j, 2)))
        (κ (triDart D a b c (j, 3))) := by
  show (∀ m, D.QuandleRule ρ κ (![a.1, b.1, c.1] j, ![a.2, b.2, c.2] j + m)) ↔
    QuandleCrossingRule ρ (D.isOver (![a.1, b.1, c.1] j, ![a.2, b.2, c.2] j + 0))
      (κ (![a.1, b.1, c.1] j, ![a.2, b.2, c.2] j + 0))
      (κ (![a.1, b.1, c.1] j, ![a.2, b.2, c.2] j + 1))
      (κ (![a.1, b.1, c.1] j, ![a.2, b.2, c.2] j + 2))
      (κ (![a.1, b.1, c.1] j, ![a.2, b.2, c.2] j + 3))
  rw [add_zero, ← forall_quandleRule_iff_crossingRule]
  exact ⟨fun h i => by have := h (i - ![a.2, b.2, c.2] j); rwa [add_sub_cancel] at this,
    fun h m => h _⟩

/-- The colouring of the darts after the flip of the triangle with corners `a`, `b`, `c`. -/
noncomputable def quandleFlip (D : PD) (a b c : D.Dart) (κ : D.Dart → R) : D.Dart → R :=
  Function.extend (triDart D a b c)
    (quandleFlipModel ρ (fun j => D.isOver (triDart D a b c (j, 0))) (κ ∘ triDart D a b c)) κ

section FlipDarts

variable {D : PD} {a b c : D.Dart}

/-- The flipped colouring at a dart of the triangle. -/
theorem quandleFlip_triDart (hτ : Injective (triDart D a b c)) (κ : D.Dart → R)
    (q : Fin 3 × ZMod 4) :
    quandleFlip ρ D a b c κ (triDart D a b c q) =
      quandleFlipModel ρ (fun j => D.isOver (triDart D a b c (j, 0))) (κ ∘ triDart D a b c) q :=
  hτ.extend_apply _ _ q

/-- The flipped colouring away from the triangle. -/
theorem quandleFlip_of_notMem (κ : D.Dart → R) {d : D.Dart}
    (hd : d ∉ Set.range (triDart D a b c)) : quandleFlip ρ D a b c κ d = κ d :=
  Function.extend_apply' _ _ _ (by rintro ⟨q, hq⟩; exact hd ⟨q, hq⟩)

/-- The colours at the two ends of a side of a triangle are exchanged by the involution. -/
theorem quandle_triDart_side {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d)
    (h1 : e (D.rot a) = b) (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a) {κ : D.Dart → R}
    (hκ : ∀ d, κ (e d) = ρ.inv (κ d)) (j : Fin 3) :
    κ (triDart D a b c (j + 1, 0)) = ρ.inv (κ (triDart D a b c (j, 1))) := by
  rw [← hκ (triDart D a b c (j, 1)), pair_triDart he h1 h2 h3 (j, 1) (Or.inr rfl)]
  rfl

/-- The flipped colouring follows the rule. -/
theorem quandleRule_quandleFlip (hτ : Injective (triDart D a b c))
    (hov : ¬(D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) {κ : D.Dart → R}
    (hside : ∀ j : Fin 3, κ (triDart D a b c (j + 1, 0)) = ρ.inv (κ (triDart D a b c (j, 1))))
    (hκ : ∀ d, D.QuandleRule ρ κ d) (d : D.Dart) :
    D.QuandleRule ρ (quandleFlip ρ D a b c κ) d := by
  by_cases hd : d ∈ Set.range (triDart D a b c)
  · obtain ⟨⟨j, m⟩, rfl⟩ := hd
    refine (forall_quandleRule_triDart_iff ρ D a b c _ j).2 ?_ m
    rw [quandleFlip_triDart ρ hτ, quandleFlip_triDart ρ hτ, quandleFlip_triDart ρ hτ,
      quandleFlip_triDart ρ hτ]
    refine crossingRule_quandleFlipModel ρ (fun j => D.isOver (triDart D a b c (j, 0)))
      (κ ∘ triDart D a b c) ?_ hside
      (fun j => (forall_quandleRule_triDart_iff ρ D a b c κ j).1 fun m => hκ _) j
    show ¬(D.isOver (triDart D a b c (0, 0)) = D.isOver (triDart D a b c (1, 0)) ∧
      D.isOver (triDart D a b c (1, 0)) = D.isOver (triDart D a b c (2, 0)))
    rw [triDart_zero, triDart_one, triDart_two]
    exact hov
  · unfold QuandleRule
    rw [quandleFlip_of_notMem ρ κ hd, quandleFlip_of_notMem ρ κ (opp_notMem_range hd),
      quandleFlip_of_notMem ρ κ (rot_notMem_range hd)]
    exact hκ d

/-- The flipped colouring is exchanged along the arcs of the flipped triangle, for an arbitrary
pairing `e` of the darts in the place of the arcs. -/
theorem quandleFlip_pair (hτ : Injective (triDart D a b c)) {e : D.Dart → D.Dart}
    (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b) (h2 : e (D.rot b) = c)
    (h3 : e (D.rot c) = a) {κ : D.Dart → R} (hκ : ∀ d, κ (e d) = ρ.inv (κ d)) (d : D.Dart) :
    quandleFlip ρ D a b c κ (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))) =
      ρ.inv (quandleFlip ρ D a b c κ d) := by
  have key : ∀ q : Fin 3 × ZMod 4, (q.2 = 2 ∨ q.2 = 3) →
      D.trianglePerm a b c (e ((D.trianglePerm a b c).symm (triDart D a b c q))) =
        triDart D a b c (triSwap (triEdge (triSwap q))) := by
    intro q hq
    have hin : (triSwap q).2 = 0 ∨ (triSwap q).2 = 1 :=
      (by decide : ∀ q : Fin 3 × ZMod 4, (q.2 = 2 ∨ q.2 = 3) →
        (triSwap q).2 = 0 ∨ (triSwap q).2 = 1) q hq
    rw [trianglePerm_symm_apply hτ, trianglePerm_triDart hτ, pair_triDart he h1 h2 h3 _ hin,
      trianglePerm_triDart hτ]
  by_cases hd : ∃ q : Fin 3 × ZMod 4, (q.2 = 2 ∨ q.2 = 3) ∧ triDart D a b c q = d
  · obtain ⟨⟨j, m⟩, hm, rfl⟩ := hd
    rw [key _ hm]
    rcases hm with hm | hm
    · change m = 2 at hm
      subst hm
      rw [(by decide : ∀ j : Fin 3, triSwap (triEdge (triSwap (j, 2))) = (j - 1, 3)) j,
        quandleFlip_triDart ρ hτ, quandleFlip_triDart ρ hτ]
      have := quandleFlipModel_side ρ (fun j => D.isOver (triDart D a b c (j, 0)))
        (κ ∘ triDart D a b c) (j - 1)
      rw [(by decide : ∀ j : Fin 3, j - 1 + 1 = j) j] at this
      rw [this, ρ.inv_inv]
    · change m = 3 at hm
      subst hm
      rw [triSwap_triEdge_triSwap, quandleFlip_triDart ρ hτ, quandleFlip_triDart ρ hτ,
        quandleFlipModel_side]
  · have hY : ∀ d', (¬∃ q : Fin 3 × ZMod 4, (q.2 = 2 ∨ q.2 = 3) ∧ triDart D a b c q = d') →
        quandleFlip ρ D a b c κ d' = κ (D.trianglePerm a b c d') := by
      intro d' hd'
      by_cases hr : d' ∈ Set.range (triDart D a b c)
      · obtain ⟨q, rfl⟩ := hr
        have hq : q.2 = 0 ∨ q.2 = 1 := by
          rcases (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) q.2 with
            h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd ⟨q, Or.inl h, rfl⟩ hd'
          · exact absurd ⟨q, Or.inr h, rfl⟩ hd'
        rw [quandleFlip_triDart ρ hτ, quandleFlipModel_of_inner ρ _ _ _ hq,
          trianglePerm_triDart hτ]
        rfl
      · rw [quandleFlip_of_notMem ρ κ hr, trianglePerm_of_notMem hr]
    have hX : ¬∃ q : Fin 3 × ZMod 4, (q.2 = 2 ∨ q.2 = 3) ∧
        triDart D a b c q = D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d)) := by
      rintro ⟨q, hq, hqd⟩
      apply hd
      refine ⟨triSwap (triEdge (triSwap q)),
        (by decide : ∀ q : Fin 3 × ZMod 4, (q.2 = 2 ∨ q.2 = 3) →
          ((triSwap (triEdge (triSwap q))).2 = 2 ∨ (triSwap (triEdge (triSwap q))).2 = 3)) q hq,
        ?_⟩
      rw [← key q hq, hqd, Equiv.symm_apply_apply, he, Equiv.apply_symm_apply]
    rw [hY _ hX, hY _ hd, trianglePerm_trianglePerm hτ, hκ, trianglePerm_symm_apply hτ]

/-- Flipping back, seen from the darts across the crossings, gives the colouring back. -/
theorem quandleFlip_opp_quandleFlip (hτ : Injective (triDart D a b c)) {κ : D.Dart → R}
    (hside : ∀ j : Fin 3, κ (triDart D a b c (j + 1, 0)) = ρ.inv (κ (triDart D a b c (j, 1))))
    (hκ : ∀ d, D.QuandleRule ρ κ d) :
    quandleFlip ρ D (D.opp a) (D.opp b) (D.opp c) (quandleFlip ρ D a b c κ) = κ := by
  have hτ' := triDart_opp_injective hτ
  funext d
  by_cases hd : d ∈ Set.range (triDart D a b c)
  · obtain ⟨q, rfl⟩ := hd
    have hq : triDart D a b c q = triDart D (D.opp a) (D.opp b) (D.opp c) (q.1, q.2 + 2) := by
      rw [triDart_opp]
      exact congrArg _ (Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 + 2 = i) q.2).symm)
    have ho : (fun j => D.isOver (triDart D (D.opp a) (D.opp b) (D.opp c) (j, 0))) =
        fun j => D.isOver (triDart D a b c (j, 0)) := by
      funext j
      rw [triDart_opp, ← opp_triDart, isOver_opp_eq]
    have hk : quandleFlip ρ D a b c κ ∘ triDart D (D.opp a) (D.opp b) (D.opp c) = fun q' =>
        quandleFlipModel ρ (fun j => D.isOver (triDart D a b c (j, 0))) (κ ∘ triDart D a b c)
          (q'.1, q'.2 + 2) := by
      funext q'
      show quandleFlip ρ D a b c κ (triDart D (D.opp a) (D.opp b) (D.opp c) q') = _
      rw [triDart_opp, quandleFlip_triDart ρ hτ]
    conv_lhs => rw [hq]
    rw [quandleFlip_triDart ρ hτ', ho, hk]
    exact quandleFlipModel_quandleFlipModel ρ (fun j => D.isOver (triDart D a b c (j, 0)))
      (κ ∘ triDart D a b c) hside
      (fun j => (forall_quandleRule_triDart_iff ρ D a b c κ j).1 fun m => hκ _) q
  · have hd' : d ∉ Set.range (triDart D (D.opp a) (D.opp b) (D.opp c)) := by
      rintro ⟨q, hq⟩
      exact hd ⟨_, (triDart_opp D a b c q).symm.trans hq⟩
    rw [quandleFlip_of_notMem ρ _ hd', quandleFlip_of_notMem ρ κ hd]

/-- **The third move, for functions on the darts**, with an arbitrary pairing `e` in the place of
the arcs. -/
theorem card_quandleRule_flip (D : PD) {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b)
    (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a)
    (hov : ¬(D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) :
    Nat.card {κ : D.Dart → R // (∀ d, κ (e d) = ρ.inv (κ d)) ∧ ∀ d, D.QuandleRule ρ κ d} =
      Nat.card {κ : D.Dart → R //
        (∀ d, κ (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))) = ρ.inv (κ d)) ∧
          ∀ d, D.QuandleRule ρ κ d} := by
  have hτ := triDart_injective hab hbc hac
  have hτ' := triDart_opp_injective hτ
  have he' : ∀ d, D.trianglePerm a b c (e ((D.trianglePerm a b c).symm
      (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))))) = d := by
    intro d
    rw [Equiv.symm_apply_apply, he, Equiv.apply_symm_apply]
  have hr : ∀ j : Fin 3, D.trianglePerm a b c (e ((D.trianglePerm a b c).symm
      (triDart D a b c (j, 3)))) = triDart D a b c (j + 1, 2) := by
    intro j
    have hin : (triSwap (j, 3)).2 = 0 ∨ (triSwap (j, 3)).2 = 1 := by
      revert j; decide
    rw [trianglePerm_symm_apply hτ, trianglePerm_triDart hτ, pair_triDart he h1 h2 h3 _ hin,
      trianglePerm_triDart hτ, triSwap_triEdge_triSwap]
  have e3 : ∀ d : D.Dart, D.rot (D.opp d) = (d.1, d.2 + 3) := fun d =>
    Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 + 1 = i + 3) d.2)
  have hov' : ¬ (D.isOver (D.opp a) = D.isOver (D.opp b) ∧
      D.isOver (D.opp b) = D.isOver (D.opp c)) := by
    rw [isOver_opp_eq, isOver_opp_eq, isOver_opp_eq]
    exact hov
  have h1' : D.trianglePerm a b c (e ((D.trianglePerm a b c).symm (D.rot (D.opp a)))) =
      D.opp b := by
    rw [e3]
    exact hr 0
  have h2' : D.trianglePerm a b c (e ((D.trianglePerm a b c).symm (D.rot (D.opp b)))) =
      D.opp c := by
    rw [e3]
    exact hr 1
  have h3' : D.trianglePerm a b c (e ((D.trianglePerm a b c).symm (D.rot (D.opp c)))) =
      D.opp a := by
    rw [e3]
    exact hr 2
  have hback : ∀ d, D.trianglePerm (D.opp a) (D.opp b) (D.opp c)
      (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm
        ((D.trianglePerm (D.opp a) (D.opp b) (D.opp c)).symm d)))) = e d := by
    intro d
    have hsymm : (D.trianglePerm (D.opp a) (D.opp b) (D.opp c)).symm d =
        D.trianglePerm a b c d := by
      rw [Equiv.symm_apply_eq, trianglePerm_opp hτ, trianglePerm_trianglePerm hτ]
    rw [hsymm, Equiv.symm_apply_apply, trianglePerm_opp hτ, trianglePerm_trianglePerm hτ]
  have hside' : ∀ κ : D.Dart → R,
      (∀ d, κ (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))) = ρ.inv (κ d)) →
        ∀ j : Fin 3, κ (triDart D (D.opp a) (D.opp b) (D.opp c) (j + 1, 0)) =
          ρ.inv (κ (triDart D (D.opp a) (D.opp b) (D.opp c) (j, 1))) := fun κ hκ =>
    quandle_triDart_side ρ
      (e := fun d => D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d)))
      he' h1' h2' h3' hκ
  refine Nat.card_congr
    { toFun := fun κ => ⟨quandleFlip ρ D a b c κ.1, quandleFlip_pair ρ hτ he h1 h2 h3 κ.2.1,
        quandleRule_quandleFlip ρ hτ hov (quandle_triDart_side ρ he h1 h2 h3 κ.2.1) κ.2.2⟩
      invFun := fun κ => ⟨quandleFlip ρ D (D.opp a) (D.opp b) (D.opp c) κ.1, fun d => ?_,
        quandleRule_quandleFlip ρ hτ' hov' (hside' κ.1 κ.2.1) κ.2.2⟩
      left_inv := fun κ => Subtype.ext
        (quandleFlip_opp_quandleFlip ρ hτ (quandle_triDart_side ρ he h1 h2 h3 κ.2.1) κ.2.2)
      right_inv := fun κ => Subtype.ext ?_ }
  · have h := quandleFlip_pair ρ
      (e := fun d => D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d)))
      hτ' he' h1' h2' h3' κ.2.1 d
    rw [← hback d]
    exact h
  · have h := quandleFlip_opp_quandleFlip ρ hτ' (hside' κ.1 κ.2.1) κ.2.2
    rwa [D.opp_opp, D.opp_opp, D.opp_opp] at h

end FlipDarts

/-- Moving a strand across a crossing does not change the number of colourings. -/
theorem FlipsTriangle.numQuandleColourings_eq {D D' : PD} (h : FlipsTriangle D D') :
    D.numQuandleColourings ρ = D'.numQuandleColourings ρ := by
  obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3, hov, hiso⟩ := flipsTriangle_iff.1 h
  rw [← hiso.numQuandleColourings_eq ρ, flipTriangle_eq_conjEdge]
  have e : (D.conjEdge (D.trianglePerm a b c)).edge =
      fun d => D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)) :=
    funext fun d => conjEdge_trianglePerm_edge hab hbc hac h1 h2 h3 d
  show _ = Nat.card {κ : D.Dart → R //
    (∀ d, κ ((D.conjEdge (D.trianglePerm a b c)).edge d) = ρ.inv (κ d)) ∧
      ∀ d, D.QuandleRule ρ κ d} * Nat.card R ^ D.loops
  rw [e, numQuandleColourings,
    D.card_quandleRule_flip ρ hab hbc hac D.edge_edge h1 h2 h3 hov]

/-- A third Reidemeister move does not change the number of colourings. -/
theorem IsOmega3.numQuandleColourings_eq {D D' : PD} (h : D.IsOmega3 D') :
    D.numQuandleColourings ρ = D'.numQuandleColourings ρ := by
  rcases h with h | h
  · exact h.numQuandleColourings_eq ρ
  · exact (h.numQuandleColourings_eq ρ).symm

/-- Reidemeister moves keep the number of colourings. -/
theorem IsReidemeisterMove.numQuandleColourings_eq [Nonempty R] {D D' : PD}
    (h : D.IsReidemeisterMove D') : D.numQuandleColourings ρ = D'.numQuandleColourings ρ := by
  rcases h with h | h | h
  · exact h.numQuandleColourings_eq ρ
  · exact h.numQuandleColourings_eq ρ
  · exact h.numQuandleColourings_eq ρ

/-- **The number of colourings is an invariant of links given by diagrams.** -/
theorem ReidemeisterEquivalent.numQuandleColourings_eq [Nonempty R] {D D' : PD}
    (h : D.ReidemeisterEquivalent D') :
    D.numQuandleColourings ρ = D'.numQuandleColourings ρ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    exact ih.trans
      (hstep.elim (fun h => h.numQuandleColourings_eq ρ) fun h => h.numQuandleColourings_eq ρ)

end PD

end Diagram
