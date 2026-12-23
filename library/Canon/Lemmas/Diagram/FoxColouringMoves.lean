/-
Reidemeister moves do not change the number of Fox colourings of a link diagram.
-/
import Canon.Lemmas.Diagram.MoveForms
import Canon.Diagram.FoxColouring
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.StraightenedPath
import Canon.Lemmas.Goeritz.Triangle
import Canon.Lemmas.Diagram.FlipTriangle

/-!
# Reidemeister moves keep the number of Fox colourings

The number `Diagram.PD.numFoxColourings` of Fox colourings modulo `p` of a planar diagram code
does not depend on the labelling of the code and does not change under the three Reidemeister
moves.

The first two moves erase crossings, and erasing crossings rejoins the arcs of the diagram
through the erased crossings.  So the colourings of the smaller diagram are counted on the larger
one: they are the colourings of its darts which are constant on the arcs, pass straight through
the erased crossings and follow the rule of a Fox colouring at the others, the components which
close up while the strands are pulled straight being coloured freely.  At a curl the rule of a
Fox colouring says that the colouring passes straight through the crossing, and at a face with
two sides the colour of the arc of the lower strand between the two crossings is determined by
the others.

For the third move the twelve darts at the three crossings of the triangle are modelled on
`Fin 3 × ZMod 4` as in `Canon.Lemmas.Goeritz.Triangle`.  A colouring is carried across the flip
by keeping the colours of the outer ends of the three strands and giving each strand, between
its two crossings, the colour that the rule asks for; flipping back, with the triangle seen from
the darts across its crossings, returns the colouring.  As there, the statement is made for an
arbitrary pairing of the darts in the place of the arcs.

## Main results

* `Diagram.card_detach`: cutting a pair out of a pairing, for functions constant on the pairs.
* `Diagram.PD.card_straightened`: pulling the strands straight through a list of crossings, for
  functions constant on the arcs.
* `Diagram.PD.ErasesVia.numFoxColourings_eq`: the Fox colourings of a diagram with crossings
  erased, counted on the diagram before erasing.
* `Diagram.PD.card_foxRule_flip`: flipping a triangle, for functions on the darts.
* `Diagram.PD.Iso.numFoxColourings_eq`: relabelling keeps the number of Fox colourings.
* `Diagram.PD.IsOmega1.numFoxColourings_eq`, `Diagram.PD.IsOmega2.numFoxColourings_eq`,
  `Diagram.PD.IsOmega3.numFoxColourings_eq`, `Diagram.PD.IsReidemeisterMove.numFoxColourings_eq`:
  the moves keep the number of Fox colourings.
* `Diagram.PD.ReidemeisterEquivalent.numFoxColourings_eq`: diagrams joined by a sequence of
  relabellings and moves have the same number of Fox colourings.
-/

open Function

namespace Diagram

section Detach

variable {α : Type*} [DecidableEq α] {R : Type*} [Zero R]

/-- Cutting a pair `a`, `b` that is not yet a pair out of a pairing `g`: the functions that are
constant on the pairs of `g` and take the same value at `a` and `b` correspond to the functions
that are constant on the pairs of the new pairing and vanish at `a` and `b`.  A side condition
`P` that does not depend on the values at `a` and `b` is carried along. -/
theorem card_detach_of_ne {g : α → α} (h2 : ∀ x, g (g x) = x) (h : ∀ x, g x ≠ x) {a b : α}
    (hab : a ≠ b) (hg : g a ≠ b) (P : (α → R) → Prop)
    (hP : ∀ κ κ' : α → R, (∀ d, d ≠ a → d ≠ b → κ d = κ' d) → (P κ ↔ P κ')) :
    Nat.card {κ : α → R // (∀ d, κ (g d) = κ d) ∧ κ a = κ b ∧ P κ} =
      Nat.card {κ : α → R // (∀ d, κ (detach g a b d) = κ d) ∧ κ a = 0 ∧ κ b = 0 ∧ P κ} := by
  have hga : g a ≠ a := h a
  have hgb : g b ≠ b := h b
  have hgb' : g b ≠ a := fun e => hg (by rw [← e, h2])
  have hupd : ∀ (κ : α → R) (x y : R) (d : α), d ≠ a → d ≠ b →
      update (update κ a x) b y d = κ d := fun κ x y d hda hdb => by
    rw [update_of_ne hdb, update_of_ne hda]
  have hupda : ∀ (κ : α → R) (x y : R), update (update κ a x) b y a = x := fun κ x y => by
    rw [update_of_ne hab, update_self]
  have hupdb : ∀ (κ : α → R) (x y : R), update (update κ a x) b y b = y := fun κ x y => by
    rw [update_self]
  have hdga : detach g a b (g a) = g b := detach_partner h2 h hab
  refine Nat.card_congr
    { toFun := fun κ => ⟨update (update κ.1 a 0) b 0, ?_, hupda _ _ _, hupdb _ _ _,
        (hP _ _ fun d hda hdb => hupd _ _ _ d hda hdb).2 κ.2.2.2⟩
      invFun := fun κ => ⟨update (update κ.1 a (κ.1 (g a))) b (κ.1 (g a)), ?_,
        (hupda _ _ _).trans (hupdb _ _ _).symm,
        (hP _ _ fun d hda hdb => hupd _ _ _ d hda hdb).2 κ.2.2.2.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨κ, hκ, hκab, -⟩ := κ
    intro d
    show update (update κ a 0) b 0 (detach g a b d) = update (update κ a 0) b 0 d
    by_cases hda : d = a
    · rw [hda, detach_left h2 h hab, hupda, hupdb]
    by_cases hdb : d = b
    · rw [hdb, detach_right h hab, hupda, hupdb]
    rw [hupd _ _ _ d hda hdb]
    by_cases hea : g d = a
    · rw [detach_apply_of_eq_left h2 h hab hea, hupd _ _ _ _ hgb' hgb, hκ, ← hκab, ← hea, hκ]
    by_cases heb : g d = b
    · rw [detach_apply_of_eq_right h2 h hab heb, hupd _ _ _ _ hga hg, hκ, hκab, ← heb, hκ]
    rw [detach_apply_of_ne_of_ne h2 hda hdb hea heb, hupd _ _ _ _ hea heb, hκ]
  · obtain ⟨κ, hκ, hκa, hκb, -⟩ := κ
    intro d
    show update (update κ a (κ (g a))) b (κ (g a)) (g d) =
      update (update κ a (κ (g a))) b (κ (g a)) d
    have hκgb : κ (g b) = κ (g a) := by rw [← hdga, hκ]
    by_cases hda : d = a
    · rw [hda, hupda, hupd _ _ _ _ hga hg]
    by_cases hdb : d = b
    · rw [hdb, hupdb, hupd _ _ _ _ hgb' hgb, hκgb]
    rw [hupd _ _ _ d hda hdb]
    by_cases hea : g d = a
    · have hd : d = g a := by rw [← hea, h2]
      rw [hea, hupda, hd]
    by_cases heb : g d = b
    · have hd : d = g b := by rw [← heb, h2]
      rw [heb, hupdb, hd, hκgb]
    rw [hupd _ _ _ _ hea heb, ← detach_apply_of_ne_of_ne h2 hda hdb hea heb, hκ]
  · rintro ⟨κ, hκ, hκab, -⟩
    apply Subtype.ext
    funext d
    show update (update (update (update κ a 0) b 0) a (update (update κ a 0) b 0 (g a))) b
      (update (update κ a 0) b 0 (g a)) d = κ d
    rw [hupd _ _ _ _ hga hg]
    by_cases hda : d = a
    · rw [hda, hupda, hκ]
    by_cases hdb : d = b
    · rw [hdb, hupdb, hκ, hκab]
    rw [hupd _ _ _ d hda hdb, hupd _ _ _ d hda hdb]
  · rintro ⟨κ, hκ, hκa, hκb, -⟩
    apply Subtype.ext
    funext d
    show update (update (update (update κ a (κ (g a))) b (κ (g a))) a 0) b 0 d = κ d
    by_cases hda : d = a
    · rw [hda, hupda, hκa]
    by_cases hdb : d = b
    · rw [hdb, hupdb, hκb]
    rw [hupd _ _ _ d hda hdb, hupd _ _ _ d hda hdb]

/-- Cutting out of a pairing `g` a pair `a`, `b` that is a pair of `g` already: the functions
that are constant on the pairs of `g` correspond to the functions that are constant on the pairs
and vanish at `a` and `b`, together with a value, the common value at `a` and `b`.  A side
condition `P` that does not depend on the values at `a` and `b` is carried along. -/
theorem card_detach_of_eq {g : α → α} (h2 : ∀ x, g (g x) = x) {a b : α}
    (hab : a ≠ b) (hg : g a = b) (P : (α → R) → Prop)
    (hP : ∀ κ κ' : α → R, (∀ d, d ≠ a → d ≠ b → κ d = κ' d) → (P κ ↔ P κ')) :
    Nat.card {κ : α → R // (∀ d, κ (g d) = κ d) ∧ κ a = κ b ∧ P κ} =
      Nat.card {κ : α → R // (∀ d, κ (detach g a b d) = κ d) ∧ κ a = 0 ∧ κ b = 0 ∧ P κ} *
        Nat.card R := by
  have hgb : g b = a := by rw [← hg, h2]
  have hupd : ∀ (κ : α → R) (x y : R) (d : α), d ≠ a → d ≠ b →
      update (update κ a x) b y d = κ d := fun κ x y d hda hdb => by
    rw [update_of_ne hdb, update_of_ne hda]
  have hupda : ∀ (κ : α → R) (x y : R), update (update κ a x) b y a = x := fun κ x y => by
    rw [update_of_ne hab, update_self]
  have hupdb : ∀ (κ : α → R) (x y : R), update (update κ a x) b y b = y := fun κ x y => by
    rw [update_self]
  have hne : ∀ d, d ≠ a → d ≠ b → g d ≠ a ∧ g d ≠ b := fun d hda hdb =>
    ⟨fun e => hdb (by rw [← hg, ← e, h2]), fun e => hda (by rw [← hgb, ← e, h2])⟩
  rw [detach_eq_self h2 hg, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun κ => (⟨update (update κ.1 a 0) b 0, ?_, hupda _ _ _, hupdb _ _ _,
        (hP _ _ fun d hda hdb => hupd _ _ _ d hda hdb).2 κ.2.2.2⟩, κ.1 a)
      invFun := fun κ => ⟨update (update κ.1.1 a κ.2) b κ.2, ?_,
        (hupda _ _ _).trans (hupdb _ _ _).symm,
        (hP _ _ fun d hda hdb => hupd _ _ _ d hda hdb).2 κ.1.2.2.2.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨κ, hκ, hκab, -⟩ := κ
    intro d
    show update (update κ a 0) b 0 (g d) = update (update κ a 0) b 0 d
    by_cases hda : d = a
    · rw [hda, hg, hupda, hupdb]
    by_cases hdb : d = b
    · rw [hdb, hgb, hupda, hupdb]
    rw [hupd _ _ _ d hda hdb, hupd _ _ _ _ (hne d hda hdb).1 (hne d hda hdb).2, hκ]
  · obtain ⟨⟨κ, hκ, hκa, hκb, -⟩, x⟩ := κ
    intro d
    show update (update κ a x) b x (g d) = update (update κ a x) b x d
    by_cases hda : d = a
    · rw [hda, hg, hupda, hupdb]
    by_cases hdb : d = b
    · rw [hdb, hgb, hupda, hupdb]
    rw [hupd _ _ _ d hda hdb, hupd _ _ _ _ (hne d hda hdb).1 (hne d hda hdb).2, hκ]
  · rintro ⟨κ, hκ, hκab, -⟩
    apply Subtype.ext
    funext d
    show update (update (update (update κ a 0) b 0) a (κ a)) b (κ a) d = κ d
    by_cases hda : d = a
    · rw [hda, hupda]
    by_cases hdb : d = b
    · rw [hdb, hupdb, hκab]
    rw [hupd _ _ _ d hda hdb, hupd _ _ _ d hda hdb]
  · rintro ⟨⟨κ, hκ, hκa, hκb, -⟩, x⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext d
      show update (update (update (update κ a x) b x) a 0) b 0 d = κ d
      by_cases hda : d = a
      · rw [hda, hupda, hκa]
      by_cases hdb : d = b
      · rw [hdb, hupdb, hκb]
      rw [hupd _ _ _ d hda hdb, hupd _ _ _ d hda hdb]
    · show update (update κ a x) b x a = x
      rw [hupda]

/-- Cutting a pair `a`, `b` out of a pairing `g`, in one statement: the number of functions that
are constant on the pairs of `g` and take the same value at `a` and `b` is the number of
functions that are constant on the pairs of the new pairing and vanish at `a` and `b`, times the
number of values if `a`, `b` was a pair of `g` already. -/
theorem card_detach {g : α → α} (h2 : ∀ x, g (g x) = x) (h : ∀ x, g x ≠ x) {a b : α}
    (hab : a ≠ b) (P : (α → R) → Prop)
    (hP : ∀ κ κ' : α → R, (∀ d, d ≠ a → d ≠ b → κ d = κ' d) → (P κ ↔ P κ')) :
    Nat.card {κ : α → R // (∀ d, κ (g d) = κ d) ∧ κ a = κ b ∧ P κ} =
      Nat.card {κ : α → R // (∀ d, κ (detach g a b d) = κ d) ∧ κ a = 0 ∧ κ b = 0 ∧ P κ} *
        Nat.card R ^ (if g a = b then 1 else 0) := by
  by_cases hg : g a = b
  · rw [if_pos hg, pow_one]
    exact card_detach_of_eq h2 hab hg P hP
  · rw [if_neg hg, pow_zero, mul_one]
    exact card_detach_of_ne h2 h hab hg P hP

end Detach

namespace PD

section Straightened

variable (D : PD) {R : Type*} [Zero R]

/-- Pulling the strands through the crossings of a list straight, for functions on the darts:
the number of functions that are constant on the arcs of the diagram and pass straight through
the crossings of the list (the two ends of each strand there have the same value) is the number
of functions that are constant on the straightened arcs and vanish at the crossings of the list,
times the number of values to the power the number of strands that close up.  A side condition
`P` that does not depend on the values at the crossings of the list is carried along. -/
theorem card_straightened {cs : List D.Crossing} (hcs : cs.Nodup) (P : (D.Dart → R) → Prop)
    (hP : ∀ κ κ' : D.Dart → R, (∀ d, d.1 ∉ cs → κ d = κ' d) → (P κ ↔ P κ')) :
    Nat.card {κ : D.Dart → R // (∀ d, κ (D.edge d) = κ d) ∧
        (∀ c ∈ cs, ∀ i, κ (c, i) = κ (c, i + 2)) ∧ P κ} =
      Nat.card {κ : D.Dart → R // (∀ d, κ (D.straightened cs d) = κ d) ∧
        (∀ c ∈ cs, ∀ i, κ (c, i) = 0) ∧ P κ} * Nat.card R ^ D.closedStrands cs := by
  induction cs generalizing P with
  | nil =>
    rw [show D.closedStrands [] = 0 from rfl, pow_zero, mul_one]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun κ => by
      simp only [List.not_mem_nil, false_imp_iff, implies_true, true_and]
      rfl)
  | cons c cs ih =>
    have hc : c ∉ cs := (List.nodup_cons.1 hcs).1
    have hcs' : cs.Nodup := (List.nodup_cons.1 hcs).2
    have g2 := D.straightened_straightened cs
    have gne := D.straightened_ne cs
    have g₁2 : ∀ x, detach (D.straightened cs) (c, 0) (c, 2)
        (detach (D.straightened cs) (c, 0) (c, 2) x) = x := detach_detach g2 _ _
    have g₁ne : ∀ x, detach (D.straightened cs) (c, 0) (c, 2) x ≠ x := detach_ne gne _ _
    have hne : ∀ c' ∈ cs, ∀ i j : ZMod 4, ((c', i) : D.Dart) ≠ (c, j) := fun c' hc' i j e =>
      hc ((Prod.mk.inj e).1 ▸ hc')
    have h02 : ((c, 0) : D.Dart) ≠ (c, 2) := mk_ne_mk_of_ne c (by decide)
    have h13 : ((c, 1) : D.Dart) ≠ (c, 3) := mk_ne_mk_of_ne c (by decide)
    have h10 : ((c, 1) : D.Dart) ≠ (c, 0) := mk_ne_mk_of_ne c (by decide)
    have h12 : ((c, 1) : D.Dart) ≠ (c, 2) := mk_ne_mk_of_ne c (by decide)
    have h30 : ((c, 3) : D.Dart) ≠ (c, 0) := mk_ne_mk_of_ne c (by decide)
    have h32 : ((c, 3) : D.Dart) ≠ (c, 2) := mk_ne_mk_of_ne c (by decide)
    have hfst : ∀ (d : D.Dart) (j : ZMod 4), d.1 ∉ c :: cs → d ≠ (c, j) := fun d j hd e =>
      hd (e ▸ List.mem_cons_self)
    have hPc : ∀ κ κ' : D.Dart → R, (∀ d, d.1 ≠ c → κ d = κ' d) → (P κ ↔ P κ') :=
      fun κ κ' hκ => hP κ κ' fun d hd => hκ d fun e => hd (e ▸ List.mem_cons_self)
    -- the condition at the crossing `c` is moved into the side condition
    have hA : Nat.card {κ : D.Dart → R // (∀ d, κ (D.edge d) = κ d) ∧
          (∀ c' ∈ c :: cs, ∀ i, κ (c', i) = κ (c', i + 2)) ∧ P κ} =
        Nat.card {κ : D.Dart → R // (∀ d, κ (D.edge d) = κ d) ∧
          (∀ c' ∈ cs, ∀ i, κ (c', i) = κ (c', i + 2)) ∧
            (κ (c, 0) = κ (c, 2) ∧ κ (c, 1) = κ (c, 3) ∧ P κ)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun κ => by
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, fun c' hc' => h2 c' (List.mem_cons_of_mem _ hc'),
            h2 c List.mem_cons_self 0, h2 c List.mem_cons_self 1, h3⟩
        · rintro ⟨h1, h2, h3, h4, h5⟩
          refine ⟨h1, fun c' hc' i => ?_, h5⟩
          rcases List.mem_cons.1 hc' with rfl | hc'
          · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
              (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) i
            rcases hi with rfl | rfl | rfl | rfl
            · exact h3
            · exact h4
            · exact h3.symm
            · exact h4.symm
          · exact h2 c' hc' i)
    rw [hA, ih hcs' (fun κ => κ (c, 0) = κ (c, 2) ∧ κ (c, 1) = κ (c, 3) ∧ P κ)
      (fun κ κ' hκ => by
        rw [hκ (c, 0) hc, hκ (c, 1) hc, hκ (c, 2) hc, hκ (c, 3) hc,
          hP κ κ' fun d hd => hκ d fun hd' => hd (List.mem_cons_of_mem _ hd')])]
    -- the first strand through `c` is cut out
    have hB : Nat.card {κ : D.Dart → R // (∀ d, κ (D.straightened cs d) = κ d) ∧
          (∀ c' ∈ cs, ∀ i, κ (c', i) = 0) ∧
            (κ (c, 0) = κ (c, 2) ∧ κ (c, 1) = κ (c, 3) ∧ P κ)} =
        Nat.card {κ : D.Dart → R // (∀ d, κ (D.straightened cs d) = κ d) ∧
          κ (c, 0) = κ (c, 2) ∧
            ((∀ c' ∈ cs, ∀ i, κ (c', i) = 0) ∧ κ (c, 1) = κ (c, 3) ∧ P κ)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun κ => by tauto)
    rw [hB, card_detach g2 gne h02
      (fun κ : D.Dart → R => (∀ c' ∈ cs, ∀ i, κ (c', i) = 0) ∧ κ (c, 1) = κ (c, 3) ∧ P κ)
      (fun κ κ' hκ => by
        have e1 : ∀ c' ∈ cs, ∀ i, κ (c', i) = κ' (c', i) := fun c' hc' i =>
          hκ _ (hne c' hc' i 0) (hne c' hc' i 2)
        rw [hκ (c, 1) h10 h12, hκ (c, 3) h30 h32,
          hPc κ κ' fun d hd => hκ d (fun e => hd (congrArg Prod.fst e))
            (fun e => hd (congrArg Prod.fst e))]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun c' hc' i => by rw [← e1 c' hc' i]; exact h1 c' hc' i, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun c' hc' i => by rw [e1 c' hc' i]; exact h1 c' hc' i, h2⟩)]
    -- the second strand through `c` is cut out
    have hC : Nat.card {κ : D.Dart → R //
          (∀ d, κ (detach (D.straightened cs) (c, 0) (c, 2) d) = κ d) ∧ κ (c, 0) = 0 ∧
            κ (c, 2) = 0 ∧ ((∀ c' ∈ cs, ∀ i, κ (c', i) = 0) ∧ κ (c, 1) = κ (c, 3) ∧ P κ)} =
        Nat.card {κ : D.Dart → R //
          (∀ d, κ (detach (D.straightened cs) (c, 0) (c, 2) d) = κ d) ∧ κ (c, 1) = κ (c, 3) ∧
            ((∀ c' ∈ cs, ∀ i, κ (c', i) = 0) ∧ κ (c, 0) = 0 ∧ κ (c, 2) = 0 ∧ P κ)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun κ => by tauto)
    rw [hC, card_detach g₁2 g₁ne h13
      (fun κ : D.Dart → R => (∀ c' ∈ cs, ∀ i, κ (c', i) = 0) ∧ κ (c, 0) = 0 ∧ κ (c, 2) = 0 ∧ P κ)
      (fun κ κ' hκ => by
        have e1 : ∀ c' ∈ cs, ∀ i, κ (c', i) = κ' (c', i) := fun c' hc' i =>
          hκ _ (hne c' hc' i 1) (hne c' hc' i 3)
        rw [hκ (c, 0) h10.symm h30.symm, hκ (c, 2) h12.symm h32.symm,
          hPc κ κ' fun d hd => hκ d (fun e => hd (congrArg Prod.fst e))
            (fun e => hd (congrArg Prod.fst e))]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun c' hc' i => by rw [← e1 c' hc' i]; exact h1 c' hc' i, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun c' hc' i => by rw [e1 c' hc' i]; exact h1 c' hc' i, h2⟩)]
    -- the conditions are collected
    have hE : Nat.card {κ : D.Dart → R //
          (∀ d, κ (detach (detach (D.straightened cs) (c, 0) (c, 2)) (c, 1) (c, 3) d) = κ d) ∧
            κ (c, 1) = 0 ∧ κ (c, 3) = 0 ∧
              ((∀ c' ∈ cs, ∀ i, κ (c', i) = 0) ∧ κ (c, 0) = 0 ∧ κ (c, 2) = 0 ∧ P κ)} =
        Nat.card {κ : D.Dart → R // (∀ d, κ (D.straightened (c :: cs) d) = κ d) ∧
          (∀ c' ∈ c :: cs, ∀ i, κ (c', i) = 0) ∧ P κ} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun κ => by
        constructor
        · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
          refine ⟨h1, fun c' hc' i => ?_, h7⟩
          rcases List.mem_cons.1 hc' with rfl | hc'
          · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
              (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) i
            rcases hi with rfl | rfl | rfl | rfl
            · exact h5
            · exact h2
            · exact h6
            · exact h3
          · exact h4 c' hc' i
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h2 c List.mem_cons_self 1, h2 c List.mem_cons_self 3,
            fun c' hc' => h2 c' (List.mem_cons_of_mem _ hc'), h2 c List.mem_cons_self 0,
            h2 c List.mem_cons_self 2, h3⟩)
    rw [hE, closedStrands_cons, pow_add, pow_add]
    ring

end Straightened

/-! ### Fox colourings as functions on the darts -/

variable {p : ℕ}

/-- The rule of a Fox colouring at the dart `d`, for a function on the darts: a dart of the
overcrossing strand has the colour of the opposite dart, and the colours of a dart of the
undercrossing strand and of the opposite dart add up to twice the colour of the next dart, which
lies on the overcrossing strand. -/
def FoxRule (D : PD) (κ : D.Dart → ZMod p) (d : D.Dart) : Prop :=
  (D.isOver d = true → κ (D.opp d) = κ d) ∧
    (D.isOver d = false → κ d + κ (D.opp d) = 2 * κ (D.rot d))

/-- A Fox colouring is a function on the darts that is constant on the arcs and follows the rule
at every dart, together with a colour for each component without crossings. -/
theorem numFoxColourings_eq_card_mul (D : PD) (p : ℕ) :
    D.numFoxColourings p =
      Nat.card {κ : D.Dart → ZMod p // (∀ d, κ (D.edge d) = κ d) ∧ ∀ d, D.FoxRule κ d} *
        Nat.card (ZMod p) ^ D.loops := by
  have h : Nat.card (Fin D.loops → ZMod p) = Nat.card (ZMod p) ^ D.loops := by
    rw [Nat.card_fun, Nat.card_fin]
  rw [numFoxColourings, ← h, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun c => (⟨c.dart, c.dart_edge, fun d => ⟨c.dart_opp d, c.dart_add d⟩⟩, c.loop)
      invFun := fun x => ⟨x.1.1, x.2, x.1.2.1, fun d => (x.1.2.2 d).1, fun d => (x.1.2.2 d).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### Erasing crossings -/

/-- Relabelling the remaining crossings: if `D` is `D'` with the crossings of a list erased, the
functions on the darts of `D'` that are constant on the straightened arcs, vanish at the erased
crossings and follow the rule of a Fox colouring at the other crossings correspond to the
functions on the darts of `D` that are constant on the arcs and follow the rule everywhere. -/
theorem ErasesVia.card_foxRule_eq {D' D : PD} {cs : List D'.Crossing}
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r)
    (p : ℕ) :
    Nat.card {κ : D'.Dart → ZMod p // (∀ d, κ (D'.straightened cs d) = κ d) ∧
        (∀ c ∈ cs, ∀ i, κ (c, i) = 0) ∧ ∀ d, d.1 ∉ cs → D'.FoxRule κ d} =
      Nat.card {κ : D.Dart → ZMod p // (∀ d, κ (D.edge d) = κ d) ∧ ∀ d, D.FoxRule κ d} := by
  classical
  obtain ⟨-, hf, hrange, hedge, hover⟩ := h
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
  have hrule : ∀ (κ' : D'.Dart → ZMod p) (d : D.Dart),
      D'.FoxRule κ' (j d) ↔ D.FoxRule (κ' ∘ j) d := fun κ' d => by
    unfold FoxRule
    rw [hj_over, hj_opp, hj_rot]
    rfl
  have hsurj : ∀ d' : D'.Dart, d'.1 ∉ cs → ∃ d, j d = d' := fun d' hd' => by
    obtain ⟨x, hx⟩ := hex d'.1 hd'
    exact ⟨(x, d'.2 - r x), Prod.ext hx (sub_add_cancel d'.2 (r x))⟩
  let lift : (D.Dart → ZMod p) → D'.Dart → ZMod p := fun κ d' =>
    if h : ∃ x, f x = d'.1 then κ (h.choose, d'.2 - r h.choose) else 0
  have hlift_j : ∀ (κ : D.Dart → ZMod p) (d : D.Dart), lift κ (j d) = κ d := fun κ d => by
    have hex' : ∃ x, f x = (j d).1 := ⟨d.1, rfl⟩
    have hch : hex'.choose = d.1 := hf hex'.choose_spec
    show (if h : ∃ x, f x = (j d).1 then κ (h.choose, (j d).2 - r h.choose) else 0) = κ d
    rw [dif_pos hex', hch]
    show κ (d.1, d.2 + r d.1 - r d.1) = κ d
    rw [add_sub_cancel_right]
  have hlift_mem : ∀ (κ : D.Dart → ZMod p) (d' : D'.Dart), d'.1 ∈ cs → lift κ d' = 0 :=
    fun κ d' hd' => dif_neg fun ⟨x, hx⟩ => hnotmem x (hx ▸ hd')
  refine Nat.card_congr
    { toFun := fun κ' =>
        ⟨κ'.1 ∘ j, fun d => ?_, fun d => (hrule _ d).1 (κ'.2.2.2 (j d) (hnotmem d.1))⟩
      invFun := fun κ => ⟨lift κ.1, fun d' => ?_, fun c hc i => hlift_mem _ _ hc, fun d' hd' => ?_⟩
      left_inv := fun κ' => Subtype.ext (funext fun d' => ?_)
      right_inv := fun κ => Subtype.ext (funext fun d => hlift_j _ d) }
  · show κ'.1 (j (D.edge d)) = κ'.1 (j d)
    rw [← hj_edge, κ'.2.1]
  · by_cases hd' : d'.1 ∈ cs
    · have e : D'.straightened cs d' = (d'.1, d'.2 + 2) := D'.straightened_of_mem hd' d'.2
      rw [hlift_mem _ _ hd', e, hlift_mem _ _ (show ((d'.1, d'.2 + 2) : D'.Dart).1 ∈ cs from hd')]
    · obtain ⟨d, rfl⟩ := hsurj d' hd'
      rw [hj_edge, hlift_j, hlift_j, κ.2.1]
  · obtain ⟨d, rfl⟩ := hsurj d' hd'
    refine (hrule _ d).2 ?_
    have e : lift κ.1 ∘ j = κ.1 := funext (hlift_j _)
    rw [e]
    exact κ.2.2 d
  · show lift (κ'.1 ∘ j) d' = κ'.1 d'
    by_cases hd' : d'.1 ∈ cs
    · rw [hlift_mem _ _ hd']
      exact (κ'.2.2.1 d'.1 hd' d'.2).symm
    · obtain ⟨d, rfl⟩ := hsurj d' hd'
      exact hlift_j _ d

/-- **Erasing crossings.**  If `D` is `D'` with the crossings of a list without repetitions
erased, then the Fox colourings of `D` correspond to the colourings of the darts of `D'` that are
constant on the arcs, pass straight through the erased crossings (the two ends of each strand
there have the same colour) and follow the rule of a Fox colouring at the other crossings,
together with a colour for each component of `D'` without crossings. -/
theorem ErasesVia.numFoxColourings_eq {D' D : PD} {cs : List D'.Crossing}
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} (hcs : cs.Nodup)
    (h : D'.ErasesVia cs D f r) (p : ℕ) :
    D.numFoxColourings p =
      Nat.card {κ : D'.Dart → ZMod p // (∀ d, κ (D'.edge d) = κ d) ∧
        (∀ c ∈ cs, ∀ i, κ (c, i) = κ (c, i + 2)) ∧ ∀ d, d.1 ∉ cs → D'.FoxRule κ d} *
          Nat.card (ZMod p) ^ D'.loops := by
  rw [numFoxColourings_eq_card_mul, ← h.card_foxRule_eq p, h.1, pow_add,
    D'.card_straightened hcs (fun κ : D'.Dart → ZMod p => ∀ d, d.1 ∉ cs → D'.FoxRule κ d)
      (fun κ κ' hκ => by
        have e : ∀ d : D'.Dart, d.1 ∉ cs → (D'.FoxRule κ d ↔ D'.FoxRule κ' d) := fun d hd => by
          unfold FoxRule
          rw [hκ d hd, hκ (D'.opp d) hd, hκ (D'.rot d) hd]
        exact forall_congr' fun d => imp_congr_right fun hd => e d hd)]
  ring

/-! ### The first move -/

/-- The four darts of a crossing, counted from one of them. -/
theorem dartLabel_eq_add (i k : ZMod 4) : i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3 :=
  (by decide : ∀ i k : ZMod 4, i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3) i k

/-- Adding a curl does not change the number of Fox colourings: the four darts at the crossing of
a curl have the same colour. -/
theorem AddsCurl.numFoxColourings_eq {D D' : PD} {positive : Bool}
    (h : AddsCurl positive D D') (p : ℕ) : D.numFoxColourings p = D'.numFoxColourings p := by
  obtain ⟨d, hd, -, f, r, h⟩ := h
  rw [h.numFoxColourings_eq (List.nodup_singleton _) p, numFoxColourings_eq_card_mul D' p]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun κ => and_congr_right fun hκ => ?_)
  obtain ⟨c, k⟩ := d
  have h1 : κ (c, k + 1) = κ (c, k) := by
    have := hκ (c, k)
    rwa [hd] at this
  have hall : κ (c, k + 2) = κ (c, k) → κ (c, k + 3) = κ (c, k) →
      ∀ i, κ (c, i) = κ (c, k) := fun h2 h3 i => by
    rcases dartLabel_eq_add i k with rfl | rfl | rfl | rfl
    · rfl
    · exact h1
    · exact h2
    · exact h3
  constructor
  · rintro ⟨hs, hr⟩ d'
    by_cases hd' : d'.1 ∈ [c]
    · have hd'' : d'.1 = c := List.mem_singleton.1 hd'
      have h2 : κ (c, k + 2) = κ (c, k) := (hs c List.mem_cons_self k).symm
      have h3 : κ (c, k + 3) = κ (c, k) := by
        have := hs c List.mem_cons_self (k + 1)
        rw [h1, add_assoc] at this
        exact this.symm
      obtain ⟨c', i⟩ := d'
      subst hd''
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · show κ (c', i + 2) = κ (c', i)
        rw [hall h2 h3 (i + 2), hall h2 h3 i]
      · show κ (c', i) + κ (c', i + 2) = 2 * κ (c', i + 1)
        rw [hall h2 h3 (i + 2), hall h2 h3 i, hall h2 h3 (i + 1), two_mul]
    · exact hr d' hd'
  · intro hr
    refine ⟨fun c' hc' i => ?_, fun d' _ => hr d'⟩
    obtain rfl : c' = c := List.mem_singleton.1 hc'
    have e11 : (k + 1 + 1 : ZMod 4) = k + 2 := by ring
    have e12 : (k + 1 + 2 : ZMod 4) = k + 3 := by ring
    have h23 : κ (c', k + 2) = κ (c', k) ∧ κ (c', k + 3) = κ (c', k) := by
      cases ho : D'.isOver (c', k) with
      | true =>
        have a1 : κ (c', k + 2) = κ (c', k) := (hr (c', k)).1 ho
        have ho' : D'.isOver (c', k + 1) = false := by rw [D'.isOver_rot, ho]; rfl
        have a2 := (hr (c', k + 1)).2 ho'
        change κ (c', k + 1) + κ (c', k + 1 + 2) = 2 * κ (c', k + 1 + 1) at a2
        rw [e11, e12, a1, h1, two_mul] at a2
        exact ⟨a1, add_left_cancel a2⟩
      | false =>
        have ho' : D'.isOver (c', k + 1) = true := by rw [D'.isOver_rot, ho]; rfl
        have a1 := (hr (c', k + 1)).1 ho'
        change κ (c', k + 1 + 2) = κ (c', k + 1) at a1
        rw [e12, h1] at a1
        have a2 := (hr (c', k)).2 ho
        change κ (c', k) + κ (c', k + 2) = 2 * κ (c', k + 1) at a2
        rw [h1, two_mul] at a2
        exact ⟨add_left_cancel a2, a1⟩
    rw [hall h23.1 h23.2 i, hall h23.1 h23.2 (i + 2)]

/-- A first Reidemeister move does not change the number of Fox colourings. -/
theorem IsOmega1.numFoxColourings_eq {D D' : PD} (h : D.IsOmega1 D') (p : ℕ) :
    D.numFoxColourings p = D'.numFoxColourings p := by
  rcases h with ⟨s, h⟩ | ⟨s, h⟩
  · exact h.numFoxColourings_eq p
  · exact (h.numFoxColourings_eq p).symm

/-! ### The second move -/

/-- Sums of labels of darts around a crossing. -/
theorem dartLabel_add_add (k : ZMod 4) :
    k + 1 + 2 = k + 3 ∧ k + 2 + 2 = k ∧ k + 3 + 2 = k + 1 ∧ k + 2 + 1 = k + 3 ∧ k + 3 + 1 = k ∧
      k + 1 + 3 = k :=
  (by decide : ∀ k : ZMod 4, k + 1 + 2 = k + 3 ∧ k + 2 + 2 = k ∧ k + 3 + 2 = k + 1 ∧
    k + 2 + 1 = k + 3 ∧ k + 3 + 1 = k ∧ k + 1 + 3 = k) k

/-- A function on the darts passes straight through a crossing exactly if it does so along the
two strands, counted from any dart. -/
theorem forall_eq_add_two_iff (D : PD) {β : Type*} (κ : D.Dart → β) (c : D.Crossing)
    (k : ZMod 4) :
    (∀ i, κ (c, i) = κ (c, i + 2)) ↔ κ (c, k) = κ (c, k + 2) ∧ κ (c, k + 1) = κ (c, k + 3) := by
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
    · rw [e22]; exact h1.symm
    · rw [e32]; exact h2.symm

/-- The rule of a Fox colouring at the four darts of a crossing, counted from a dart `(c, k)` of
the undercrossing strand: the two darts of the overcrossing strand have the same colour, and the
colours of the two darts of the undercrossing strand add up to twice that colour. -/
theorem forall_foxRule_iff (D : PD) (κ : D.Dart → ZMod p) {c : D.Crossing} {k : ZMod 4}
    (hk : D.isOver (c, k) = false) :
    (∀ i, D.FoxRule κ (c, i)) ↔
      κ (c, k + 1) = κ (c, k + 3) ∧ κ (c, k) + κ (c, k + 2) = 2 * κ (c, k + 1) := by
  obtain ⟨e12, e22, e32, e21, e31, -⟩ := dartLabel_add_add k
  have o1 : D.isOver (c, k + 1) = true := by rw [D.isOver_rot, hk]; rfl
  have o2 : D.isOver (c, k + 2) = false := by
    rw [show k + 2 = k + 1 + 1 by ring, D.isOver_rot, o1]; rfl
  have o3 : D.isOver (c, k + 3) = true := by rw [← e21, D.isOver_rot, o2]; rfl
  constructor
  · intro h
    refine ⟨?_, (h k).2 hk⟩
    have := (h (k + 1)).1 o1
    change κ (c, k + 1 + 2) = κ (c, k + 1) at this
    rw [e12] at this
    exact this.symm
  · rintro ⟨h1, h2⟩ i
    rcases dartLabel_eq_add i k with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd (hk.symm.trans h) (by decide), fun _ => h2⟩
    · refine ⟨fun _ => ?_, fun h => absurd (o1.symm.trans h) (by decide)⟩
      show κ (c, k + 1 + 2) = κ (c, k + 1)
      rw [e12]
      exact h1.symm
    · refine ⟨fun h => absurd (o2.symm.trans h) (by decide), fun _ => ?_⟩
      show κ (c, k + 2) + κ (c, k + 2 + 2) = 2 * κ (c, k + 2 + 1)
      rw [e22, e21, ← h1, add_comm]
      exact h2
    · refine ⟨fun _ => ?_, fun h => absurd (o3.symm.trans h) (by decide)⟩
      show κ (c, k + 3 + 2) = κ (c, k + 3)
      rw [e32]
      exact h1

/-- The colourings at a face with two sides.  Let `(A, k)` and `(B, l)` be the ends of an arc
between two different crossings, both on the undercrossing strand, and let the next darts at the
two crossings be joined, across one of the crossings, by an arc as well.  Then the functions on
the darts that are constant on the arcs and follow the rule of a Fox colouring everywhere
correspond to those that pass straight through the two crossings instead: the colour of the arc
from `(A, k)` to `(B, l)` is replaced by the colour of the strand beyond the two crossings. -/
theorem card_foxRule_bigon (D : PD) (p : ℕ) {A B : D.Crossing} (hAB : A ≠ B) {k l : ZMod 4}
    (he : D.edge (A, k) = (B, l)) (hA : D.isOver (A, k) = false) (hB : D.isOver (B, l) = false)
    (hov : D.edge (B, l + 1) = (A, k + 3) ∨ D.edge (A, k + 1) = (B, l + 3)) :
    Nat.card {κ : D.Dart → ZMod p // (∀ d, κ (D.edge d) = κ d) ∧ ∀ d, D.FoxRule κ d} =
      Nat.card {κ : D.Dart → ZMod p // (∀ d, κ (D.edge d) = κ d) ∧
        (∀ c ∈ [A, B], ∀ i, κ (c, i) = κ (c, i + 2)) ∧ ∀ d, d.1 ∉ [A, B] → D.FoxRule κ d} := by
  have he' : D.edge (B, l) = (A, k) := by rw [← he, D.edge_edge]
  have hne : ((A, k) : D.Dart) ≠ (B, l) := fun e => hAB (congrArg Prod.fst e)
  have hupd : ∀ (κ : D.Dart → ZMod p) (x y : ZMod p) (d : D.Dart), d ≠ (A, k) → d ≠ (B, l) →
      update (update κ (A, k) x) (B, l) y d = κ d := fun κ x y d hda hdb => by
    rw [update_of_ne hdb, update_of_ne hda]
  have hupda : ∀ (κ : D.Dart → ZMod p) (x y : ZMod p),
      update (update κ (A, k) x) (B, l) y (A, k) = x := fun κ x y => by
    rw [update_of_ne hne, update_self]
  have hupdb : ∀ (κ : D.Dart → ZMod p) (x y : ZMod p),
      update (update κ (A, k) x) (B, l) y (B, l) = y := fun κ x y => by
    rw [update_self]
  -- the darts at the two crossings other than `(A, k)` and `(B, l)` keep their colours
  have hAj : ∀ (κ : D.Dart → ZMod p) (x y : ZMod p) (j : ZMod 4), j ≠ 0 →
      update (update κ (A, k) x) (B, l) y (A, k + j) = κ (A, k + j) := fun κ x y j hj =>
    hupd κ x y _ (fun e => hj (by simpa using congrArg Prod.snd e))
      (fun e => hAB (congrArg Prod.fst e))
  have hBj : ∀ (κ : D.Dart → ZMod p) (x y : ZMod p) (j : ZMod 4), j ≠ 0 →
      update (update κ (A, k) x) (B, l) y (B, l + j) = κ (B, l + j) := fun κ x y j hj =>
    hupd κ x y _ (fun e => hAB (congrArg Prod.fst e).symm)
      (fun e => hj (by simpa using congrArg Prod.snd e))
  have hout : ∀ (κ : D.Dart → ZMod p) (x y : ZMod p) (d : D.Dart), d.1 ∉ [A, B] →
      update (update κ (A, k) x) (B, l) y d = κ d := fun κ x y d hd =>
    hupd κ x y d (fun e => hd (by simp [e])) (fun e => hd (by simp [e]))
  -- the rule away from the two crossings does not see the change
  have hrule : ∀ (κ : D.Dart → ZMod p) (x y : ZMod p) (d : D.Dart), d.1 ∉ [A, B] →
      (D.FoxRule (update (update κ (A, k) x) (B, l) y) d ↔ D.FoxRule κ d) := fun κ x y d hd => by
    unfold FoxRule
    rw [hout κ x y d hd, hout κ x y (D.opp d) hd, hout κ x y (D.rot d) hd]
  -- constancy on the arcs after a change of the colour of the arc from `(A, k)` to `(B, l)`
  have hedge : ∀ (κ : D.Dart → ZMod p) (x : ZMod p), (∀ d, κ (D.edge d) = κ d) →
      ∀ d, update (update κ (A, k) x) (B, l) x (D.edge d) =
        update (update κ (A, k) x) (B, l) x d := fun κ x hκ d => by
    by_cases hda : d = (A, k)
    · rw [hda, he, hupda, hupdb]
    by_cases hdb : d = (B, l)
    · rw [hdb, he', hupda, hupdb]
    rw [hupd κ x x d hda hdb, hupd κ x x _ (fun e => hdb (by rw [← he, ← e, D.edge_edge]))
      (fun e => hda (by rw [← he', ← e, D.edge_edge])), hκ]
  -- the overcrossing strand has the same colour at the two crossings
  have hover : ∀ κ : D.Dart → ZMod p, (∀ d, κ (D.edge d) = κ d) →
      κ (A, k + 1) = κ (A, k + 3) → κ (B, l + 1) = κ (B, l + 3) →
      κ (A, k + 1) = κ (B, l + 1) := fun κ hκ h1 h2 => by
    rcases hov with h | h
    · rw [h1, ← h, hκ]
    · rw [h2, ← h, hκ]
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  refine Nat.card_congr
    { toFun := fun κ => ⟨update (update κ.1 (A, k) (κ.1 (A, k + 2))) (B, l) (κ.1 (B, l + 2)),
        ?_, ?_, fun d hd => (hrule _ _ _ d hd).2 (κ.2.2 d)⟩
      invFun := fun κ => ⟨update (update κ.1 (A, k) (2 * κ.1 (A, k + 1) - κ.1 (A, k + 2))) (B, l)
        (2 * κ.1 (B, l + 1) - κ.1 (B, l + 2)), ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨κ, hκ, hr⟩ := κ
    obtain ⟨a1, a2⟩ := (D.forall_foxRule_iff κ hA).1 fun i => hr (A, i)
    obtain ⟨b1, b2⟩ := (D.forall_foxRule_iff κ hB).1 fun i => hr (B, i)
    have hx := hover κ hκ a1 b1
    have hy : κ (A, k + 2) = κ (B, l + 2) := by
      have hkl : κ (A, k) = κ (B, l) := by rw [← he, hκ]
      rw [hkl, hx, ← b2] at a2
      exact add_left_cancel a2
    show ∀ d, update (update κ (A, k) (κ (A, k + 2))) (B, l) (κ (B, l + 2)) (D.edge d) =
      update (update κ (A, k) (κ (A, k + 2))) (B, l) (κ (B, l + 2)) d
    rw [← hy]
    exact hedge κ _ hκ
  · obtain ⟨κ, hκ, hr⟩ := κ
    obtain ⟨a1, a2⟩ := (D.forall_foxRule_iff κ hA).1 fun i => hr (A, i)
    obtain ⟨b1, b2⟩ := (D.forall_foxRule_iff κ hB).1 fun i => hr (B, i)
    intro c hc
    show ∀ i, update (update κ (A, k) (κ (A, k + 2))) (B, l) (κ (B, l + 2)) (c, i) =
      update (update κ (A, k) (κ (A, k + 2))) (B, l) (κ (B, l + 2)) (c, i + 2)
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [D.forall_eq_add_two_iff _ c k, hupda, hAj _ _ _ 2 h20, hAj _ _ _ 1 h10,
        hAj _ _ _ 3 h30]
      exact ⟨rfl, a1⟩
    · obtain rfl : c = B := List.mem_singleton.1 hc
      rw [D.forall_eq_add_two_iff _ c l, hupdb, hBj _ _ _ 2 h20, hBj _ _ _ 1 h10,
        hBj _ _ _ 3 h30]
      exact ⟨rfl, b1⟩
  · obtain ⟨κ, hκ, hs, hr⟩ := κ
    obtain ⟨a1, a2⟩ := (D.forall_eq_add_two_iff κ A k).1 (hs A (by simp))
    obtain ⟨b1, b2⟩ := (D.forall_eq_add_two_iff κ B l).1 (hs B (by simp))
    have hx := hover κ hκ a2 b2
    have hy : κ (A, k + 2) = κ (B, l + 2) := by rw [← a1, ← b1, ← he, hκ]
    show ∀ d, update (update κ (A, k) (2 * κ (A, k + 1) - κ (A, k + 2))) (B, l)
        (2 * κ (B, l + 1) - κ (B, l + 2)) (D.edge d) =
      update (update κ (A, k) (2 * κ (A, k + 1) - κ (A, k + 2))) (B, l)
        (2 * κ (B, l + 1) - κ (B, l + 2)) d
    rw [← hx, ← hy]
    exact hedge κ _ hκ
  · obtain ⟨κ, hκ, hs, hr⟩ := κ
    obtain ⟨a1, a2⟩ := (D.forall_eq_add_two_iff κ A k).1 (hs A (by simp))
    obtain ⟨b1, b2⟩ := (D.forall_eq_add_two_iff κ B l).1 (hs B (by simp))
    intro d
    show D.FoxRule (update (update κ (A, k) (2 * κ (A, k + 1) - κ (A, k + 2))) (B, l)
        (2 * κ (B, l + 1) - κ (B, l + 2))) d
    by_cases hd : d.1 ∈ [A, B]
    · obtain ⟨c, i⟩ := d
      rcases List.mem_cons.1 hd with rfl | hd
      · refine (D.forall_foxRule_iff _ hA).2 ?_ i
        rw [hupda, hAj _ _ _ 2 h20, hAj _ _ _ 1 h10, hAj _ _ _ 3 h30]
        exact ⟨a2, sub_add_cancel _ _⟩
      · obtain rfl : c = B := List.mem_singleton.1 hd
        refine (D.forall_foxRule_iff _ hB).2 ?_ i
        rw [hupdb, hBj _ _ _ 2 h20, hBj _ _ _ 1 h10, hBj _ _ _ 3 h30]
        exact ⟨b2, sub_add_cancel _ _⟩
    · exact (hrule _ _ _ d hd).2 (hr d hd)
  · rintro ⟨κ, hκ, hr⟩
    obtain ⟨a1, a2⟩ := (D.forall_foxRule_iff κ hA).1 fun i => hr (A, i)
    obtain ⟨b1, b2⟩ := (D.forall_foxRule_iff κ hB).1 fun i => hr (B, i)
    apply Subtype.ext
    funext d
    show update (update (update (update κ (A, k) (κ (A, k + 2))) (B, l) (κ (B, l + 2))) (A, k)
        (2 * update (update κ (A, k) (κ (A, k + 2))) (B, l) (κ (B, l + 2)) (A, k + 1) -
          update (update κ (A, k) (κ (A, k + 2))) (B, l) (κ (B, l + 2)) (A, k + 2))) (B, l)
        (2 * update (update κ (A, k) (κ (A, k + 2))) (B, l) (κ (B, l + 2)) (B, l + 1) -
          update (update κ (A, k) (κ (A, k + 2))) (B, l) (κ (B, l + 2)) (B, l + 2)) d = κ d
    rw [hAj _ _ _ 2 h20, hAj _ _ _ 1 h10, hBj _ _ _ 2 h20, hBj _ _ _ 1 h10]
    by_cases hda : d = (A, k)
    · rw [hda, hupda, ← a2, add_sub_cancel_right]
    by_cases hdb : d = (B, l)
    · rw [hdb, hupdb, ← b2, add_sub_cancel_right]
    rw [hupd _ _ _ d hda hdb, hupd _ _ _ d hda hdb]
  · rintro ⟨κ, hκ, hs, hr⟩
    obtain ⟨a1, a2⟩ := (D.forall_eq_add_two_iff κ A k).1 (hs A (by simp))
    obtain ⟨b1, b2⟩ := (D.forall_eq_add_two_iff κ B l).1 (hs B (by simp))
    apply Subtype.ext
    funext d
    show update (update (update (update κ (A, k) (2 * κ (A, k + 1) - κ (A, k + 2))) (B, l)
        (2 * κ (B, l + 1) - κ (B, l + 2))) (A, k)
        (update (update κ (A, k) (2 * κ (A, k + 1) - κ (A, k + 2))) (B, l)
          (2 * κ (B, l + 1) - κ (B, l + 2)) (A, k + 2))) (B, l)
        (update (update κ (A, k) (2 * κ (A, k + 1) - κ (A, k + 2))) (B, l)
          (2 * κ (B, l + 1) - κ (B, l + 2)) (B, l + 2)) d = κ d
    rw [hAj _ _ _ 2 h20, hBj _ _ _ 2 h20]
    by_cases hda : d = (A, k)
    · rw [hda, hupda, a1]
    by_cases hdb : d = (B, l)
    · rw [hdb, hupdb, b1]
    rw [hupd _ _ _ d hda hdb, hupd _ _ _ d hda hdb]

/-- Pushing one strand over another does not change the number of Fox colourings: the colour of
the lower strand between the two new crossings is determined by the colours of the two
strands. -/
theorem AddsBigon.numFoxColourings_eq {D D' : PD} (h : AddsBigon D D') (p : ℕ) :
    D.numFoxColourings p = D'.numFoxColourings p := by
  obtain ⟨⟨A, ka⟩, ⟨B, kb⟩, hAB, h1, h2, ho, f, r, h⟩ := h
  have hAB' : A ≠ B := hAB
  change D'.edge (A, ka + 1) = (B, kb) at h1
  change D'.edge (B, kb + 1) = (A, ka) at h2
  rw [h.numFoxColourings_eq (by simpa using hAB') p, numFoxColourings_eq_card_mul D' p]
  congr 1
  obtain ⟨-, -, -, -, -, e13⟩ := dartLabel_add_add ka
  obtain ⟨-, -, -, -, -, e13'⟩ := dartLabel_add_add kb
  cases hoa : D'.isOver (A, ka) with
  | true =>
    have hob : D'.isOver (B, kb) = false := by
      cases hb : D'.isOver (B, kb) with
      | true => exact absurd (hoa.trans hb.symm) ho
      | false => rfl
    exact (D'.card_foxRule_bigon p hAB' h1 (by rw [D'.isOver_rot, hoa]; rfl) hob
      (Or.inl (by rw [e13]; exact h2))).symm
  | false =>
    have hob : D'.isOver (B, kb) = true := by
      cases hb : D'.isOver (B, kb) with
      | true => rfl
      | false => exact absurd (hoa.trans hb.symm) ho
    exact (D'.card_foxRule_bigon p hAB' (by rw [← h2, D'.edge_edge]) hoa
      (by rw [D'.isOver_rot, hob]; rfl) (Or.inr (by rw [e13']; exact h1))).symm

/-- A second Reidemeister move does not change the number of Fox colourings. -/
theorem IsOmega2.numFoxColourings_eq {D D' : PD} (h : D.IsOmega2 D') (p : ℕ) :
    D.numFoxColourings p = D'.numFoxColourings p := by
  rcases h.addsBigon with h | h
  · exact h.numFoxColourings_eq p
  · exact (h.numFoxColourings_eq p).symm

/-! ### Relabellings -/

/-- Transport of a colouring along a relabelling of the diagram. -/
def FoxColouring.relabel {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
    (hv : D.IsIsoVia D' e r) {p : ℕ} (c : D'.FoxColouring p) : D.FoxColouring p where
  dart d := c.dart (hv.dartEquiv d)
  loop i := c.loop (Fin.cast hv.loops_eq i)
  dart_edge d := by rw [← hv.edge_dartEquiv, c.dart_edge]
  dart_opp d h := by rw [← hv.opp_dartEquiv, c.dart_opp _ ((hv.isOver_dartEquiv d).trans h)]
  dart_add d h := by
    rw [← hv.opp_dartEquiv, ← hv.rot_dartEquiv, c.dart_add _ ((hv.isOver_dartEquiv d).trans h)]

/-- The number of Fox colourings does not depend on the labelling of the crossings and darts. -/
theorem Iso.numFoxColourings_eq {D D' : PD} (h : D.Iso D') (p : ℕ) :
    D.numFoxColourings p = D'.numFoxColourings p := by
  obtain ⟨e, r, hv⟩ := (iso_iff D D').1 h
  have hinj : Function.Injective (FoxColouring.relabel hv (p := p)) := by
    intro c c' hcc
    refine FoxColouring.ext (funext fun d' => ?_) (funext fun i => ?_)
    · have := congrArg (fun x : D.FoxColouring p => x.dart (hv.dartEquiv.symm d')) hcc
      simpa [FoxColouring.relabel] using this
    · have := congrArg (fun x : D.FoxColouring p => x.loop (Fin.cast hv.loops_eq.symm i)) hcc
      simpa [FoxColouring.relabel] using this
  have hsurj : Function.Surjective (FoxColouring.relabel hv (p := p)) := by
    intro c
    refine ⟨⟨fun d' => c.dart (hv.dartEquiv.symm d'), fun i => c.loop (Fin.cast hv.loops_eq.symm i),
      fun d' => ?_, fun d' h' => ?_, fun d' h' => ?_⟩, ?_⟩
    · obtain ⟨d, rfl⟩ := hv.dartEquiv.surjective d'
      rw [hv.edge_dartEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply, c.dart_edge]
    · obtain ⟨d, rfl⟩ := hv.dartEquiv.surjective d'
      rw [hv.isOver_dartEquiv] at h'
      rw [hv.opp_dartEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply, c.dart_opp d h']
    · obtain ⟨d, rfl⟩ := hv.dartEquiv.surjective d'
      rw [hv.isOver_dartEquiv] at h'
      rw [hv.opp_dartEquiv, hv.rot_dartEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, c.dart_add d h']
    · refine FoxColouring.ext (funext fun d => ?_) (funext fun i => ?_)
      · show c.dart (hv.dartEquiv.symm (hv.dartEquiv d)) = c.dart d
        rw [Equiv.symm_apply_apply]
      · rfl
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)).symm

/-! ### The third move -/

open Goeritz

section Flip

variable {R : Type*} [CommRing R]

/-- The rule of a Fox colouring at a crossing, for the colours `v₀`, `v₁`, `v₂`, `v₃` of its four
darts in their order around the crossing: `o` tells whether the first dart lies on the
overcrossing strand. -/
def CrossingRule (o : Bool) (v₀ v₁ v₂ v₃ : R) : Prop :=
  if o then v₂ = v₀ ∧ v₁ + v₃ = 2 * v₂ else v₁ = v₃ ∧ v₀ + v₂ = 2 * v₁

/-- The third move for colours.  Let three strands bound a triangle, not each passing over the
next, with colours `P`, `Q`, `S` before, along and after the sides of the triangle.  If the rule
of a Fox colouring holds at the three crossings, then it holds at a crossing of the flipped
triangle, where the colours `P` and `S` have changed places and the colours along the new sides
are the ones that the rule asks for. -/
theorem crossingRule_flip {x y z : Bool} (h : ¬(x = y ∧ y = z))
    {P₀ P₁ P₂ Q₀ Q₁ Q₂ S₀ S₁ S₂ : R}
    (h₀ : CrossingRule x Q₂ Q₀ S₂ P₀) (h₁ : CrossingRule y Q₀ Q₁ S₀ P₁)
    (h₂ : CrossingRule z Q₁ Q₂ S₁ P₂) :
    CrossingRule x P₂ S₀ (if x then P₂ else 2 * S₀ - P₂) (if y then P₀ else 2 * S₁ - P₀) := by
  cases x <;> cases y <;> cases z <;> simp [CrossingRule] at h h₀ h₁ h₂ ⊢ <;> grind

/-- The colours of the twelve darts at a triangle after the flip, on the model of the darts: the
colours of the outer ends of the three strands are carried along, and the colour of each strand
between its two crossings is the one that the rule of a Fox colouring asks for. -/
def triFlipModel (o : Fin 3 → Bool) (k : Fin 3 × ZMod 4 → R) (q : Fin 3 × ZMod 4) : R :=
  if q.2 = 0 then k (q.1 - 1, 3) else if q.2 = 1 then k (q.1 + 1, 2)
  else if q.2 = 2 then (if o q.1 then k (q.1 - 1, 3) else 2 * k (q.1 + 1, 2) - k (q.1 - 1, 3))
  else (if o (q.1 + 1) then k (q.1, 3) else 2 * k (q.1 + 2, 2) - k (q.1, 3))

variable (o : Fin 3 → Bool) (k : Fin 3 × ZMod 4 → R)

/-- On the model, the colour after the flip at a corner of the triangle. -/
theorem triFlipModel_zero (j : Fin 3) : triFlipModel o k (j, 0) = k (j - 1, 3) :=
  if_pos rfl

/-- On the model, the colour after the flip at the dart after a corner of the triangle. -/
theorem triFlipModel_one (j : Fin 3) : triFlipModel o k (j, 1) = k (j + 1, 2) := by
  rw [triFlipModel, if_neg (by decide : (1 : ZMod 4) ≠ 0), if_pos rfl]

/-- On the model, the colour after the flip at the dart across a crossing from a corner of the
triangle: the colour that the rule of a Fox colouring asks for at this crossing. -/
theorem triFlipModel_two (j : Fin 3) :
    triFlipModel o k (j, 2) =
      if o j then k (j - 1, 3) else 2 * k (j + 1, 2) - k (j - 1, 3) := by
  rw [triFlipModel, if_neg (by decide : (2 : ZMod 4) ≠ 0), if_neg (by decide : (2 : ZMod 4) ≠ 1),
    if_pos rfl]

/-- On the model, the colour after the flip at the dart before a corner of the triangle: the
colour that the rule of a Fox colouring asks for at the next crossing. -/
theorem triFlipModel_three (j : Fin 3) :
    triFlipModel o k (j, 3) =
      if o (j + 1) then k (j, 3) else 2 * k (j + 2, 2) - k (j, 3) := by
  rw [triFlipModel, if_neg (by decide : (3 : ZMod 4) ≠ 0), if_neg (by decide : (3 : ZMod 4) ≠ 1),
    if_neg (by decide : (3 : ZMod 4) ≠ 2)]

/-- On the model, the colours after the flip at the darts that were on the sides of the triangle
are the colours of the outer ends of the strands. -/
theorem triFlipModel_of_inner (q : Fin 3 × ZMod 4) (hq : q.2 = 0 ∨ q.2 = 1) :
    triFlipModel o k q = k (triSwap q) := by
  obtain ⟨j, m⟩ := q
  rcases hq with hq | hq
  · change m = 0 at hq
    subst hq
    rw [triFlipModel_zero, (by decide : ∀ j : Fin 3, triSwap (j, 0) = (j - 1, 3)) j]
  · change m = 1 at hq
    subst hq
    rw [triFlipModel_one, (by decide : ∀ j : Fin 3, triSwap (j, 1) = (j + 1, 2)) j]

/-- On the model, the colours after the flip are constant along the new sides of the triangle. -/
theorem triFlipModel_side (j : Fin 3) :
    triFlipModel o k (j, 3) = triFlipModel o k (j + 1, 2) := by
  rw [triFlipModel_three, triFlipModel_two, (by decide : ∀ j : Fin 3, j + 1 - 1 = j) j,
    (by decide : ∀ j : Fin 3, j + 1 + 1 = j + 2) j]

/-- On the model, the rule of a Fox colouring holds after the flip. -/
theorem crossingRule_triFlipModel (ho : ¬(o 0 = o 1 ∧ o 1 = o 2))
    (hside : ∀ j, k (j, 1) = k (j + 1, 0))
    (hk : ∀ j, CrossingRule (o j) (k (j, 0)) (k (j, 1)) (k (j, 2)) (k (j, 3))) (j : Fin 3) :
    CrossingRule (o j) (triFlipModel o k (j, 0)) (triFlipModel o k (j, 1))
      (triFlipModel o k (j, 2)) (triFlipModel o k (j, 3)) := by
  rw [triFlipModel_zero, triFlipModel_one, triFlipModel_two, triFlipModel_three]
  have ho' : ¬(o j = o (j + 1) ∧ o (j + 1) = o (j + 2)) := by
    rintro ⟨h1, h2⟩
    apply ho
    fin_cases j
    · exact ⟨h1, h2⟩
    · exact ⟨(h1.trans h2).symm, h1⟩
    · exact ⟨h2, (h1.trans h2).symm⟩
  have e0 : k (j, 0) = k (j + 2, 1) := by
    rw [hside (j + 2), (by decide : ∀ j : Fin 3, j + 2 + 1 = j) j]
  have e2 : k (j + 2, 0) = k (j + 1, 1) := by
    rw [hside (j + 1), (by decide : ∀ j : Fin 3, j + 1 + 1 = j + 2) j]
  have e3 : k (j + 2, 3) = k (j - 1, 3) := by
    rw [(by decide : ∀ j : Fin 3, j + 2 = j - 1) j]
  have h₀ := hk j
  rw [e0] at h₀
  have h₁ := hk (j + 1)
  rw [← hside j] at h₁
  have h₂ := hk (j + 2)
  rw [e2, e3] at h₂
  exact crossingRule_flip ho' h₀ h₁ h₂

/-- On the model, flipping the triangle back gives the colours back. -/
theorem triFlipModel_triFlipModel (hside : ∀ j, k (j, 1) = k (j + 1, 0))
    (hk : ∀ j, CrossingRule (o j) (k (j, 0)) (k (j, 1)) (k (j, 2)) (k (j, 3)))
    (q : Fin 3 × ZMod 4) :
    triFlipModel o (fun q' => triFlipModel o k (q'.1, q'.2 + 2)) (q.1, q.2 + 2) = k q := by
  obtain ⟨j, m⟩ := q
  have e1 : ∀ j : Fin 3, j - 1 + 1 = j := by decide
  have e2 : ∀ j : Fin 3, j + 1 - 1 = j := by decide
  rcases (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) m with rfl | rfl | rfl | rfl
  · show triFlipModel o (fun q' => triFlipModel o k (q'.1, q'.2 + 2)) (j, 2) = k (j, 0)
    rw [triFlipModel_two]
    show (if o j then triFlipModel o k (j - 1, 1) else
      2 * triFlipModel o k (j + 1, 0) - triFlipModel o k (j - 1, 1)) = k (j, 0)
    rw [triFlipModel_one, triFlipModel_zero, e1, e2]
    have h := hk j
    unfold CrossingRule at h
    split_ifs at h ⊢ with ho
    · exact h.1
    · rw [← h.1, ← h.2]; ring
  · show triFlipModel o (fun q' => triFlipModel o k (q'.1, q'.2 + 2)) (j, 3) = k (j, 1)
    rw [triFlipModel_three]
    show (if o (j + 1) then triFlipModel o k (j, 1) else
      2 * triFlipModel o k (j + 2, 0) - triFlipModel o k (j, 1)) = k (j, 1)
    rw [triFlipModel_one, triFlipModel_zero, (by decide : ∀ j : Fin 3, j + 2 - 1 = j + 1) j,
      hside j]
    have h := hk (j + 1)
    unfold CrossingRule at h
    split_ifs at h ⊢ with ho
    · exact h.1
    · rw [← h.1, ← h.2]; ring
  · show triFlipModel o (fun q' => triFlipModel o k (q'.1, q'.2 + 2)) (j, 0) = k (j, 2)
    rw [triFlipModel_zero]
    show triFlipModel o k (j - 1, 1) = k (j, 2)
    rw [triFlipModel_one, e1]
  · show triFlipModel o (fun q' => triFlipModel o k (q'.1, q'.2 + 2)) (j, 1) = k (j, 3)
    rw [triFlipModel_one]
    show triFlipModel o k (j + 1, 0) = k (j, 3)
    rw [triFlipModel_zero, e2]

end Flip

section FlipDarts

variable {D : PD} {a b c : D.Dart}

/-- The rule of a Fox colouring at the four darts of a crossing, counted from any of them. -/
theorem forall_foxRule_iff_crossingRule (D : PD) (κ : D.Dart → ZMod p) (c : D.Crossing)
    (k : ZMod 4) :
    (∀ i, D.FoxRule κ (c, i)) ↔
      CrossingRule (D.isOver (c, k)) (κ (c, k)) (κ (c, k + 1)) (κ (c, k + 2)) (κ (c, k + 3)) := by
  cases h : D.isOver (c, k) with
  | false => exact D.forall_foxRule_iff κ h
  | true =>
    have h' : D.isOver (c, k + 1) = false := by rw [D.isOver_rot, h]; rfl
    rw [D.forall_foxRule_iff κ h', (by decide : ∀ k : ZMod 4, k + 1 + 1 = k + 2) k,
      (by decide : ∀ k : ZMod 4, k + 1 + 3 = k) k, (by decide : ∀ k : ZMod 4, k + 1 + 2 = k + 3) k]
    rfl

/-- The rule of a Fox colouring at a corner of a triangle, on the model of its darts. -/
theorem forall_foxRule_triDart_iff (D : PD) (a b c : D.Dart) (κ : D.Dart → ZMod p) (j : Fin 3) :
    (∀ m, D.FoxRule κ (triDart D a b c (j, m))) ↔
      CrossingRule (D.isOver (triDart D a b c (j, 0))) (κ (triDart D a b c (j, 0)))
        (κ (triDart D a b c (j, 1))) (κ (triDart D a b c (j, 2)))
        (κ (triDart D a b c (j, 3))) := by
  show (∀ m, D.FoxRule κ (![a.1, b.1, c.1] j, ![a.2, b.2, c.2] j + m)) ↔
    CrossingRule (D.isOver (![a.1, b.1, c.1] j, ![a.2, b.2, c.2] j + 0))
      (κ (![a.1, b.1, c.1] j, ![a.2, b.2, c.2] j + 0))
      (κ (![a.1, b.1, c.1] j, ![a.2, b.2, c.2] j + 1))
      (κ (![a.1, b.1, c.1] j, ![a.2, b.2, c.2] j + 2))
      (κ (![a.1, b.1, c.1] j, ![a.2, b.2, c.2] j + 3))
  rw [add_zero, ← forall_foxRule_iff_crossingRule]
  exact ⟨fun h i => by have := h (i - ![a.2, b.2, c.2] j); rwa [add_sub_cancel] at this,
    fun h m => h _⟩

/-- The colouring of the darts after the triangle with corners at the darts `a`, `b`, `c` is
flipped: away from the triangle nothing changes, and the twelve darts at the triangle are coloured
as on the model. -/
noncomputable def triFlip (D : PD) (a b c : D.Dart) {p : ℕ} (κ : D.Dart → ZMod p) :
    D.Dart → ZMod p :=
  Function.extend (triDart D a b c)
    (triFlipModel (fun j => D.isOver (triDart D a b c (j, 0))) (κ ∘ triDart D a b c)) κ

/-- The flipped colouring at a dart of the triangle. -/
theorem triFlip_triDart (hτ : Injective (triDart D a b c)) (κ : D.Dart → ZMod p)
    (q : Fin 3 × ZMod 4) :
    triFlip D a b c κ (triDart D a b c q) =
      triFlipModel (fun j => D.isOver (triDart D a b c (j, 0))) (κ ∘ triDart D a b c) q :=
  hτ.extend_apply _ _ q

/-- The flipped colouring away from the triangle. -/
theorem triFlip_of_notMem (κ : D.Dart → ZMod p) {d : D.Dart}
    (hd : d ∉ Set.range (triDart D a b c)) : triFlip D a b c κ d = κ d :=
  Function.extend_apply' _ _ _ (by rintro ⟨q, hq⟩; exact hd ⟨q, hq⟩)

/-- A function that is constant on the arcs takes the same value at the two ends of a side of
a triangle. -/
theorem triDart_side {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b)
    (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a) {κ : D.Dart → ZMod p}
    (hκ : ∀ d, κ (e d) = κ d) (j : Fin 3) :
    κ (triDart D a b c (j, 1)) = κ (triDart D a b c (j + 1, 0)) := by
  rw [← hκ (triDart D a b c (j, 1)), pair_triDart he h1 h2 h3 (j, 1) (Or.inr rfl)]
  rfl

/-- The flipped colouring follows the rule of a Fox colouring. -/
theorem foxRule_triFlip (hτ : Injective (triDart D a b c))
    (hov : ¬(D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) {κ : D.Dart → ZMod p}
    (hside : ∀ j : Fin 3, κ (triDart D a b c (j, 1)) = κ (triDart D a b c (j + 1, 0)))
    (hκ : ∀ d, D.FoxRule κ d) (d : D.Dart) : D.FoxRule (triFlip D a b c κ) d := by
  by_cases hd : d ∈ Set.range (triDart D a b c)
  · obtain ⟨⟨j, m⟩, rfl⟩ := hd
    refine (forall_foxRule_triDart_iff D a b c _ j).2 ?_ m
    rw [triFlip_triDart hτ, triFlip_triDart hτ, triFlip_triDart hτ, triFlip_triDart hτ]
    refine crossingRule_triFlipModel (fun j => D.isOver (triDart D a b c (j, 0)))
      (κ ∘ triDart D a b c) ?_ hside
      (fun j => (forall_foxRule_triDart_iff D a b c κ j).1 fun m => hκ _) j
    show ¬(D.isOver (triDart D a b c (0, 0)) = D.isOver (triDart D a b c (1, 0)) ∧
      D.isOver (triDart D a b c (1, 0)) = D.isOver (triDart D a b c (2, 0)))
    rw [triDart_zero, triDart_one, triDart_two]
    exact hov
  · unfold FoxRule
    rw [triFlip_of_notMem κ hd, triFlip_of_notMem κ (opp_notMem_range hd),
      triFlip_of_notMem κ (rot_notMem_range hd)]
    exact hκ d

/-- The flipped colouring is constant on the arcs of the flipped triangle, for an arbitrary
pairing `e` of the darts in the place of the arcs. -/
theorem triFlip_pair (hτ : Injective (triDart D a b c)) {e : D.Dart → D.Dart}
    (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b) (h2 : e (D.rot b) = c)
    (h3 : e (D.rot c) = a) {κ : D.Dart → ZMod p} (hκ : ∀ d, κ (e d) = κ d) (d : D.Dart) :
    triFlip D a b c κ (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))) =
      triFlip D a b c κ d := by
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
        triFlip_triDart hτ, triFlip_triDart hτ, triFlipModel_side,
        (by decide : ∀ j : Fin 3, j - 1 + 1 = j) j]
    · change m = 3 at hm
      subst hm
      rw [triSwap_triEdge_triSwap, triFlip_triDart hτ, triFlip_triDart hτ, triFlipModel_side]
  · have hY : ∀ d', (¬∃ q : Fin 3 × ZMod 4, (q.2 = 2 ∨ q.2 = 3) ∧ triDart D a b c q = d') →
        triFlip D a b c κ d' = κ (D.trianglePerm a b c d') := by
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
        rw [triFlip_triDart hτ, triFlipModel_of_inner _ _ _ hq, trianglePerm_triDart hτ]
        rfl
      · rw [triFlip_of_notMem κ hr, trianglePerm_of_notMem hr]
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

/-- The model of the darts of a triangle given by the darts across the crossings is faithful. -/
theorem triDart_opp_injective (hτ : Injective (triDart D a b c)) :
    Injective (triDart D (D.opp a) (D.opp b) (D.opp c)) := by
  intro q q' h
  rw [triDart_opp, triDart_opp] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hτ h)
  exact Prod.ext h1 (add_right_cancel h2)

/-- The dart across a crossing lies on the same strand. -/
theorem isOver_opp_eq (D : PD) (d : D.Dart) : D.isOver (D.opp d) = D.isOver d := by
  have h : D.opp d = (d.1, d.2 + 1 + 1) :=
    Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 = i + 1 + 1) d.2)
  rw [h, D.isOver_rot, D.isOver_rot, Bool.not_not]

/-- Flipping a triangle back, seen from the darts across its crossings, gives a Fox colouring
back. -/
theorem triFlip_opp_triFlip (hτ : Injective (triDart D a b c)) {κ : D.Dart → ZMod p}
    (hside : ∀ j : Fin 3, κ (triDart D a b c (j, 1)) = κ (triDart D a b c (j + 1, 0)))
    (hκ : ∀ d, D.FoxRule κ d) :
    triFlip D (D.opp a) (D.opp b) (D.opp c) (triFlip D a b c κ) = κ := by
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
    have hk : triFlip D a b c κ ∘ triDart D (D.opp a) (D.opp b) (D.opp c) = fun q' =>
        triFlipModel (fun j => D.isOver (triDart D a b c (j, 0))) (κ ∘ triDart D a b c)
          (q'.1, q'.2 + 2) := by
      funext q'
      show triFlip D a b c κ (triDart D (D.opp a) (D.opp b) (D.opp c) q') = _
      rw [triDart_opp, triFlip_triDart hτ]
    conv_lhs => rw [hq]
    rw [triFlip_triDart hτ', ho, hk]
    exact triFlipModel_triFlipModel (fun j => D.isOver (triDart D a b c (j, 0)))
      (κ ∘ triDart D a b c) hside
      (fun j => (forall_foxRule_triDart_iff D a b c κ j).1 fun m => hκ _) q
  · have hd' : d ∉ Set.range (triDart D (D.opp a) (D.opp b) (D.opp c)) := by
      rintro ⟨q, hq⟩
      exact hd ⟨_, (triDart_opp D a b c q).symm.trans hq⟩
    rw [triFlip_of_notMem _ hd', triFlip_of_notMem κ hd]

/-- **The third move, for functions on the darts.**  Flipping a triangle whose three strands lie
in three layers does not change the number of functions on the darts that are constant on the
arcs and follow the rule of a Fox colouring.  The arcs are those of an arbitrary pairing `e` of
the darts. -/
theorem card_foxRule_flip (D : PD) (p : ℕ) {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b)
    (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a)
    (hov : ¬(D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) :
    Nat.card {κ : D.Dart → ZMod p // (∀ d, κ (e d) = κ d) ∧ ∀ d, D.FoxRule κ d} =
      Nat.card {κ : D.Dart → ZMod p //
        (∀ d, κ (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))) = κ d) ∧
          ∀ d, D.FoxRule κ d} := by
  have hτ := triDart_injective hab hbc hac
  have hτ' := triDart_opp_injective hτ
  -- the flipped pairing and the triangle seen from the other side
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
  have e3 : ∀ d : D.Dart, D.rot (D.opp d) = (d.1, d.2 + 3) := by
    intro d
    have h : ∀ i : ZMod 4, i + 2 + 1 = i + 3 := by decide
    exact Prod.ext rfl (h d.2)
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
  have hside' : ∀ κ : D.Dart → ZMod p,
      (∀ d, κ (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))) = κ d) → ∀ j : Fin 3,
        κ (triDart D (D.opp a) (D.opp b) (D.opp c) (j, 1)) =
          κ (triDart D (D.opp a) (D.opp b) (D.opp c) (j + 1, 0)) := fun κ hκ =>
    triDart_side (e := fun d => D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d)))
      he' h1' h2' h3' hκ
  refine Nat.card_congr
    { toFun := fun κ => ⟨triFlip D a b c κ.1, triFlip_pair hτ he h1 h2 h3 κ.2.1,
        foxRule_triFlip hτ hov (triDart_side he h1 h2 h3 κ.2.1) κ.2.2⟩
      invFun := fun κ => ⟨triFlip D (D.opp a) (D.opp b) (D.opp c) κ.1, fun d => ?_,
        foxRule_triFlip hτ' hov' (hside' κ.1 κ.2.1) κ.2.2⟩
      left_inv := fun κ =>
        Subtype.ext (triFlip_opp_triFlip hτ (triDart_side he h1 h2 h3 κ.2.1) κ.2.2)
      right_inv := fun κ => Subtype.ext ?_ }
  · have h := triFlip_pair (e := fun d => D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d)))
      hτ' he' h1' h2' h3' κ.2.1 d
    rw [← hback d]
    exact h
  · have h := triFlip_opp_triFlip hτ' (hside' κ.1 κ.2.1) κ.2.2
    rwa [D.opp_opp, D.opp_opp, D.opp_opp] at h

end FlipDarts

/-- The number of Fox colourings of a diagram whose arcs are carried along by a permutation of the
darts, counted on the darts of the given diagram. -/
theorem numFoxColourings_conjEdge (D : PD) (ρ : Equiv.Perm D.Dart) (p : ℕ) :
    (D.conjEdge ρ).numFoxColourings p =
      Nat.card {κ : D.Dart → ZMod p //
        (∀ d, κ ((D.conjEdge ρ).edge d) = κ d) ∧ ∀ d, D.FoxRule κ d} *
          Nat.card (ZMod p) ^ D.loops :=
  numFoxColourings_eq_card_mul _ p

/-- Moving a strand across a crossing does not change the number of Fox colourings. -/
theorem FlipsTriangle.numFoxColourings_eq {D D' : PD} (h : FlipsTriangle D D') (p : ℕ) :
    D.numFoxColourings p = D'.numFoxColourings p := by
  obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3, hov, hiso⟩ := flipsTriangle_iff.1 h
  have hflip : (D.flipTriangle a b c).numFoxColourings p =
      Nat.card {κ : D.Dart → ZMod p //
        (∀ d, κ (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))) = κ d) ∧
          ∀ d, D.FoxRule κ d} * Nat.card (ZMod p) ^ D.loops := by
    have e : (D.conjEdge (D.trianglePerm a b c)).edge =
        fun d => D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)) :=
      funext fun d => conjEdge_trianglePerm_edge hab hbc hac h1 h2 h3 d
    rw [flipTriangle_eq_conjEdge, numFoxColourings_conjEdge, e]
  calc D.numFoxColourings p
      = Nat.card {κ : D.Dart → ZMod p // (∀ d, κ (D.edge d) = κ d) ∧ ∀ d, D.FoxRule κ d} *
          Nat.card (ZMod p) ^ D.loops := numFoxColourings_eq_card_mul D p
    _ = Nat.card {κ : D.Dart → ZMod p //
          (∀ d, κ (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))) = κ d) ∧
            ∀ d, D.FoxRule κ d} * Nat.card (ZMod p) ^ D.loops :=
        congrArg (· * Nat.card (ZMod p) ^ D.loops)
          (D.card_foxRule_flip p hab hbc hac D.edge_edge h1 h2 h3 hov)
    _ = (D.flipTriangle a b c).numFoxColourings p := hflip.symm
    _ = D'.numFoxColourings p := hiso.numFoxColourings_eq p

/-- A third Reidemeister move does not change the number of Fox colourings. -/
theorem IsOmega3.numFoxColourings_eq {D D' : PD} (h : D.IsOmega3 D') (p : ℕ) :
    D.numFoxColourings p = D'.numFoxColourings p := by
  rcases h with h | h
  · exact h.numFoxColourings_eq p
  · exact (h.numFoxColourings_eq p).symm

/-- **Reidemeister moves keep the number of Fox colourings**: it is the same for two diagrams
that differ by a move of any of the three kinds. -/
theorem IsReidemeisterMove.numFoxColourings_eq {D D' : PD} (h : D.IsReidemeisterMove D') (p : ℕ) :
    D.numFoxColourings p = D'.numFoxColourings p := by
  rcases h with h | h | h
  · exact h.numFoxColourings_eq p
  · exact h.numFoxColourings_eq p
  · exact h.numFoxColourings_eq p

/-- **The number of Fox colourings is an invariant of links given by diagrams**: two diagrams
that are joined by a finite sequence of relabellings and Reidemeister moves have the same number
of Fox colourings. -/
theorem ReidemeisterEquivalent.numFoxColourings_eq {D D' : PD} (h : D.ReidemeisterEquivalent D')
    (p : ℕ) : D.numFoxColourings p = D'.numFoxColourings p := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    exact ih.trans (hstep.elim (fun h => h.numFoxColourings_eq p) fun h => h.numFoxColourings_eq p)

end PD

end Diagram
