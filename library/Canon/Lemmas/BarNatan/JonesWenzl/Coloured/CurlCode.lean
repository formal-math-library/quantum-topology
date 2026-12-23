/-
A negative curl on one component of a diagram code, with the cut moved behind it.
-/
import Canon.Khovanov.ColouredHomology.CutCable
import Canon.Lemmas.Diagram.CurlSum
import Canon.Lemmas.Diagram.CurlUnique
import Canon.Lemmas.Diagram.InsertCrossing
import Canon.Lemmas.Diagram.TrackedChain

/-!
# A code with a negative curl

A negative curl is put into the arc that leaves a crossing along a dart, or into a component
without crossings.  The new crossing `X` is the last one: its darts `1` and `2` are joined by the
loop of the curl, the strand comes in at `0`, goes under to `2`, around the loop to `1` and over
to `3`, where it goes on.

## Main definitions

* `Diagram.PD.curlAt`: the code with the curl.
* `Diagram.PD.curlOrientation`, `Diagram.PD.curlComponentEquiv`, `Diagram.PD.curlCutPoints`: its
  orientation, its components, and the cut points, the cut of the curled component being moved
  behind the curl.

## Main results

* `Diagram.PD.erasesCarryingTo_curlAt`: erasing the curl gives the code back.
-/

open Equiv

namespace Diagram

/-- The exchange by which a curl is put into the arc at the dart `a`, if there is one. -/
def curlSwap {n : ℕ} (a : Option (Fin n × ZMod 4)) :
    Equiv.Perm (Fin (n + 1) × ZMod 4) :=
  a.elim (Equiv.refl _) fun a => swap (liftDart a) (Fin.last n, 3)

/-- The arcs of a code with a curl on the arc at the dart `a`, or on a circle of its own. -/
def curlEdge {n : ℕ} (e : Fin n × ZMod 4 → Fin n × ZMod 4) (a : Option (Fin n × ZMod 4))
    (d : Fin (n + 1) × ZMod 4) : Fin (n + 1) × ZMod 4 :=
  curlSwap a (insBase e (curlSwap a d))

section Arcs

variable {n : ℕ} {e : Fin n × ZMod 4 → Fin n × ZMod 4} (he : ∀ d, e (e d) = d)
  (hne : ∀ d, e d ≠ d) (a : Option (Fin n × ZMod 4))

/-- The exchange is an involution. -/
theorem curlSwap_curlSwap (d : Fin (n + 1) × ZMod 4) : curlSwap a (curlSwap a d) = d := by
  cases a
  · rfl
  · exact swap_apply_self _ _ _

include he in
/-- The arcs with a curl pair the darts. -/
theorem curlEdge_curlEdge (d : Fin (n + 1) × ZMod 4) :
    curlEdge e a (curlEdge e a d) = d := by
  rw [curlEdge, curlEdge, curlSwap_curlSwap, insBase_insBase he, curlSwap_curlSwap]

include hne in
/-- The arcs with a curl join no dart to itself. -/
theorem curlEdge_ne (d : Fin (n + 1) × ZMod 4) : curlEdge e a d ≠ d := fun h =>
  insBase_ne hne (curlSwap a d) (by
    simpa [curlEdge, curlSwap_curlSwap] using congrArg (curlSwap a) h)

/-- The loop of the curl. -/
theorem curlEdge_last_one : curlEdge e a (Fin.last n, 1) = (Fin.last n, 2) := by
  have h : ∀ i : ZMod 4, i ≠ 3 → curlSwap a (Fin.last n, i) = (Fin.last n, i) := by
    intro i hi
    cases a
    · rfl
    · exact swap_apply_of_ne_of_ne (last_ne_liftDart _ _) (last_ne_last hi)
  rw [curlEdge, h 1 (by decide), insBase_last, show (3 : ZMod 4) - 1 = 2 by decide,
    h 2 (by decide)]

/-- The loop of the curl, backwards. -/
theorem curlEdge_last_two : curlEdge e a (Fin.last n, 2) = (Fin.last n, 1) := by
  have h : ∀ i : ZMod 4, i ≠ 3 → curlSwap a (Fin.last n, i) = (Fin.last n, i) := by
    intro i hi
    cases a
    · rfl
    · exact swap_apply_of_ne_of_ne (last_ne_liftDart _ _) (last_ne_last hi)
  rw [curlEdge, h 2 (by decide), insBase_last, show (3 : ZMod 4) - 2 = 1 by decide,
    h 1 (by decide)]

/-- A curl on a circle of its own keeps the arcs. -/
theorem curlEdge_none_liftDart (d : Fin n × ZMod 4) :
    curlEdge e none (liftDart d) = liftDart (e d) :=
  insBase_liftDart e d

/-- A curl on a circle of its own closes up. -/
theorem curlEdge_none_last (i : ZMod 4) : curlEdge e none (Fin.last n, i) = (Fin.last n, 3 - i) :=
  insBase_last e i

variable (b : Fin n × ZMod 4)

include hne in
/-- The arc at `b` now ends at the dart `0` of the curl. -/
theorem curlEdge_some_self : curlEdge e (some b) (liftDart b) = (Fin.last n, 0) := by
  have _ := hne b
  simp only [curlEdge, curlSwap, Option.elim, swap_apply_left, insBase_last,
    show (3 : ZMod 4) - 3 = 0 by decide]
  exact swap_apply_of_ne_of_ne (last_ne_liftDart _ _) (last_ne_last (by decide))

/-- The dart `0` of the curl is joined to `b`. -/
theorem curlEdge_some_last_zero : curlEdge e (some b) (Fin.last n, 0) = liftDart b := by
  simp only [curlEdge, curlSwap, Option.elim]
  rw [swap_apply_of_ne_of_ne (last_ne_liftDart _ _) (last_ne_last (by decide)), insBase_last,
    show (3 : ZMod 4) - 0 = 3 by decide, swap_apply_right]

include hne in
/-- The dart `3` of the curl is joined to the far end of the arc at `b`. -/
theorem curlEdge_some_last_three :
    curlEdge e (some b) (Fin.last n, 3) = liftDart (e b) := by
  simp only [curlEdge, curlSwap, Option.elim, swap_apply_right, insBase_liftDart]
  exact swap_apply_of_ne_of_ne (fun h => hne b (liftDart_injective h)) (liftDart_ne_last _ _)

include he hne in
/-- The far end of the arc at `b` is joined to the dart `3` of the curl. -/
theorem curlEdge_some_edge : curlEdge e (some b) (liftDart (e b)) = (Fin.last n, 3) := by
  rw [← curlEdge_some_last_three hne b, curlEdge_curlEdge he]

include he in
/-- The other arcs are kept. -/
theorem curlEdge_some_of_ne {d : Fin n × ZMod 4} (h₁ : d ≠ b) (h₂ : d ≠ e b) :
    curlEdge e (some b) (liftDart d) = liftDart (e d) := by
  simp only [curlEdge, curlSwap, Option.elim]
  rw [swap_apply_of_ne_of_ne (fun h => h₁ (liftDart_injective h)) (liftDart_ne_last _ _),
    insBase_liftDart,
    swap_apply_of_ne_of_ne (fun h => h₂ (by rw [← liftDart_injective h, he]))
      (liftDart_ne_last _ _)]

include he hne in
/-- **Arcs with a curl are planar** when the arcs without it are. -/
theorem isPlanarPairing_curlEdge (hp : IsPlanarPairing e) : IsPlanarPairing (curlEdge e a) := by
  refine ⟨curlEdge_curlEdge he a, faceCount_eq_of_flows _ _ (curlEdge_ne hne a) fun z hz hc => ?_⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Fin n × ZMod 4 → ℤ, ∀ d, z₀ d = z (liftDart d) := ⟨_, fun _ => rfl⟩
  have h12 : z (Fin.last n, 2) = -z (Fin.last n, 1) := by
    have h := hz (Fin.last n, 1)
    rwa [curlEdge_last_one] at h
  have h03 : z (Fin.last n, 3) = -z (Fin.last n, 0) := by
    have hu : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    have h : z (Fin.last n, 0) + (z (Fin.last n, 1) + (z (Fin.last n, 2) + z (Fin.last n, 3))) =
        0 := by
      have h := hc (Fin.last n)
      rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at h
      exact h
    omega
  have hflow : ∀ d, z₀ (e d) = -z₀ d := by
    intro d
    rw [hz₀, hz₀]
    cases a with
    | none => rw [← curlEdge_none_liftDart, hz]
    | some b =>
      have hb : z (liftDart (e b)) = -z (liftDart b) := by
        rw [← curlEdge_some_last_three hne b, hz, h03, ← hz (liftDart b),
          curlEdge_some_self hne b]
        ring
      by_cases h₁ : d = b
      · rw [h₁, hb]
      by_cases h₂ : d = e b
      · rw [h₂, he, hb, neg_neg]
      rw [← curlEdge_some_of_ne he b h₁ h₂, hz]
  obtain ⟨g, hg₁, hg₂⟩ := exists_flow_potential e he hne hp.choose_spec z₀ hflow fun c =>
    (Finset.sum_congr rfl fun i _ => hz₀ (c, i)).trans (hc c.castSucc)
  obtain ⟨A, hA⟩ : ∃ A : ℚ, A = a.elim 0 g := ⟨_, rfl⟩
  obtain ⟨G, hG₁, hG₀, hX1, hX2, hX3⟩ : ∃ G : Fin (n + 1) × ZMod 4 → ℚ,
      (∀ d, G (liftDart d) = g d) ∧ G (Fin.last n, 0) = A + z (Fin.last n, 0) ∧
        G (Fin.last n, 1) = A ∧ G (Fin.last n, 2) = A - z (Fin.last n, 1) ∧
          G (Fin.last n, 3) = A := by
    refine ⟨fun d => Fin.lastCases (motive := fun _ => ℚ)
      (if d.2 = 0 then A + z (Fin.last n, 0) else if d.2 = 2 then A - z (Fin.last n, 1) else A)
      (fun c => g (c, d.2)) d.1, fun d => ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [liftDart, Fin.lastCases_castSucc, Fin.lastCases_last, Prod.mk.eta, if_true,
        if_neg (show (1 : ZMod 4) ≠ 0 by decide), if_neg (show (1 : ZMod 4) ≠ 2 by decide),
        if_neg (show (2 : ZMod 4) ≠ 0 by decide), if_neg (show (3 : ZMod 4) ≠ 0 by decide),
        if_neg (show (3 : ZMod 4) ≠ 2 by decide)]
  have h01 : (0 : ZMod 4) + 1 = 1 := by decide
  have h11 : (1 : ZMod 4) + 1 = 2 := by decide
  have h21 : (2 : ZMod 4) + 1 = 3 := by decide
  have h31 : (3 : ZMod 4) + 1 = 0 := by decide
  have hrot : ∀ d : Fin n × ZMod 4,
      G ((liftDart (e d)).1, (liftDart (e d)).2 + 1) = g d := fun d =>
    (hG₁ ((e d).1, (e d).2 + 1)).trans (hg₁ d)
  refine ⟨G, fun d => ?_, fun d => ?_⟩
  · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · cases a with
      | none => rw [curlEdge_none_liftDart, hrot, hG₁]
      | some b =>
        by_cases h₁ : d = b
        · rw [h₁, curlEdge_some_self hne, h01, hX1, hG₁, hA]
          rfl
        by_cases h₂ : d = e b
        · rw [h₂, curlEdge_some_edge he hne, h31, hG₀, hG₁, hA]
          have h := hg₂ b
          rw [hz₀] at h
          have hb := hz (liftDart b)
          rw [curlEdge_some_self hne] at hb
          have hb' : (z (Fin.last n, 0) : ℚ) = -(z (liftDart b) : ℚ) := by exact_mod_cast hb
          simp only [Option.elim]
          linarith
        · rw [curlEdge_some_of_ne he b h₁ h₂, hrot, hG₁]
    · have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases hi i with rfl | rfl | rfl | rfl
      · cases a with
        | none => rw [curlEdge_none_last, show (3 : ZMod 4) - 0 + 1 = 0 by decide, hG₀]
        | some b =>
          rw [curlEdge_some_last_zero, hG₀, hA]
          have h := hrot (e b)
          rw [he] at h
          rw [h]
          have h' := hg₂ b
          rw [hz₀] at h'
          have hb := hz (liftDart b)
          rw [curlEdge_some_self hne] at hb
          have hb' : (z (Fin.last n, 0) : ℚ) = -(z (liftDart b) : ℚ) := by exact_mod_cast hb
          simp only [Option.elim]
          linarith
      · rw [curlEdge_last_one, h21, hX3, hX1]
      · rw [curlEdge_last_two, h11]
      · cases a with
        | none => rw [curlEdge_none_last, show (3 : ZMod 4) - 3 + 1 = 1 by decide, hX1, hX3]
        | some b => rw [curlEdge_some_last_three hne, hrot, hX3, hA]; rfl
  · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · cases a with
      | none => rw [curlEdge_none_liftDart, hG₁, hG₁, ← hg₂, hz₀]
      | some b =>
        by_cases h₁ : d = b
        · rw [h₁, curlEdge_some_self hne, hG₁, hG₀, hA]
          have hb := hz (liftDart b)
          rw [curlEdge_some_self hne] at hb
          have hb' : (z (Fin.last n, 0) : ℚ) = -(z (liftDart b) : ℚ) := by exact_mod_cast hb
          simp only [Option.elim]
          linarith
        by_cases h₂ : d = e b
        · rw [h₂, curlEdge_some_edge he hne, hG₁, hX3, hA]
          have h := hg₂ (e b)
          rw [hz₀, he] at h
          simp only [Option.elim]
          linarith
        · rw [curlEdge_some_of_ne he b h₁ h₂, hG₁, hG₁, ← hg₂, hz₀]
    · have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases hi i with rfl | rfl | rfl | rfl
      · cases a with
        | none => rw [curlEdge_none_last, show (3 : ZMod 4) - 0 = 3 by decide, hG₀, hX3]; ring
        | some b => rw [curlEdge_some_last_zero, hG₀, hG₁, hA]; simp only [Option.elim]; ring
      · rw [curlEdge_last_one, hX1, hX2]; ring
      · rw [curlEdge_last_two, hX1, hX2, h12]; push_cast; ring
      · cases a with
        | none =>
          rw [curlEdge_none_last, show (3 : ZMod 4) - 3 = 0 by decide, hG₀, hX3, h03]
          push_cast
          ring
        | some b =>
          rw [curlEdge_some_last_three hne, hX3, hG₁, hA]
          have h := hg₂ b
          rw [hz₀] at h
          have hb := hz (liftDart b)
          rw [curlEdge_some_self hne] at hb
          have h3 : (z (Fin.last n, 3) : ℚ) = (z (liftDart b) : ℚ) := by
            exact_mod_cast (show z (Fin.last n, 3) = z (liftDart b) by omega)
          simp only [Option.elim]
          linarith

end Arcs

namespace PD

variable (P : PD)

/-- **The code with a negative curl** on the arc at a dart, or on a component without
crossings. -/
abbrev curlAt (t : P.Dart ⊕ Fin P.loops) : PD where
  numCrossings := P.numCrossings + 1
  edge := curlEdge P.edge (Sum.elim some (fun _ => none) t)
  edge_edge := curlEdge_curlEdge P.edge_edge _
  edge_ne := curlEdge_ne P.edge_ne _
  isOver d := Fin.lastCases (motive := fun _ => Bool) (decide (d.2 = 1 ∨ d.2 = 3))
    (fun c => P.isOver (c, d.2)) d.1
  isOver_rot c i := by
    have key : ∀ j : ZMod 4,
        decide (j + 1 = 1 ∨ j + 1 = 3) = !decide (j = 1 ∨ j = 3) := by decide
    induction c using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact key i
    | cast c =>
      simp only [Fin.lastCases_castSucc]
      exact P.isOver_rot c i
  loops := Sum.elim (fun _ => P.loops) (fun _ => P.loops - 1) t
  planar := ⟨isPlanarPairing_curlEdge P.edge_edge P.edge_ne _ P.planar.out⟩

variable {P} {o : P.Orientation} (t : P.Dart ⊕ Fin P.loops)

/-- The dart of the curl that leaves it. -/
def curlExit : (P.curlAt t).Dart := (Fin.last P.numCrossings, 3)

/-- The component of the code that the curl is put on. -/
def curlTarget : P.Component := Sum.elim P.componentOf P.loopComponent t

/-- The darts of the code keep their levels. -/
theorem curlAt_isOver_liftDart (d : P.Dart) : (P.curlAt t).isOver (liftDart d) = P.isOver d := by
  show Fin.lastCases (motive := fun _ => Bool) _ _ d.1.castSucc = _
  rw [Fin.lastCases_castSucc]
  rfl

/-- At the curl the strand through the darts `1` and `3` passes over. -/
theorem curlAt_isOver_last (i : ZMod 4) :
    (P.curlAt t).isOver (Fin.last P.numCrossings, i) = decide (i = 1 ∨ i = 3) := by
  show Fin.lastCases (motive := fun _ => Bool) _ _ (Fin.last P.numCrossings) = _
  rw [Fin.lastCases_last]

/-- The loops of the code with a curl among those of the code. -/
def curlLoop : Fin (P.curlAt t).loops → Fin P.loops :=
  match t with
  | Sum.inl _ => id
  | Sum.inr l => fun i => if (i : ℕ) < l then ⟨i, (i.isLt : (i : ℕ) < P.loops - 1).trans_le
      (Nat.sub_le _ _)⟩ else ⟨i + 1, by have : (i : ℕ) < P.loops - 1 := i.isLt; omega⟩

/-- The directions of a code with a curl: it runs in along `0`, around the loop and out along
`3`. -/
def curlOrientation (o : P.Orientation) (ht : ∀ a, t = Sum.inl a → o.out a = true) :
    (P.curlAt t).Orientation where
  out d := Fin.lastCases (motive := fun _ => Bool) (decide (d.2 = 2 ∨ d.2 = 3))
    (fun c => o.out (c, d.2)) d.1
  out_edge := by
    have hl : ∀ d : P.Dart, Fin.lastCases (motive := fun _ => Bool)
        (decide ((liftDart d).2 = 2 ∨ (liftDart d).2 = 3))
        (fun c => o.out (c, (liftDart d).2)) (liftDart d).1 = o.out d := fun d =>
      Fin.lastCases_castSucc (motive := fun _ => Bool) d.1
    have hX : ∀ i : ZMod 4, Fin.lastCases (motive := fun _ => Bool) (decide (i = 2 ∨ i = 3))
        (fun c => o.out (c, i)) (Fin.last P.numCrossings) = decide (i = 2 ∨ i = 3) := fun i =>
      Fin.lastCases_last
    intro d
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · cases t with
      | inl a =>
        have ha := ht a rfl
        by_cases h₁ : d = a
        · rw [h₁, show (P.curlAt (Sum.inl a)).edge (liftDart a) = _ from
            curlEdge_some_self P.edge_ne a, hl, hX, ha]
          rfl
        by_cases h₂ : d = P.edge a
        · rw [h₂, show (P.curlAt (Sum.inl a)).edge (liftDart (P.edge a)) = _ from
            curlEdge_some_edge P.edge_edge P.edge_ne a, hl, hX, o.out_edge, ha]
          rfl
        rw [show (P.curlAt (Sum.inl a)).edge (liftDart d) = _ from
          curlEdge_some_of_ne P.edge_edge a h₁ h₂, hl, hl, o.out_edge]
      | inr l =>
        rw [show (P.curlAt (Sum.inr l)).edge (liftDart d) = _ from curlEdge_none_liftDart d, hl,
          hl, o.out_edge]
    · cases t with
      | inl a =>
        have ha := ht a rfl
        have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
        rcases hi i with rfl | rfl | rfl | rfl
        · rw [show (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 0) = _ from
            curlEdge_some_last_zero a, hl, hX, ha]
          rfl
        · rw [show (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 1) = _ from
            curlEdge_last_one _, hX, hX]
          rfl
        · rw [show (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 2) = _ from
            curlEdge_last_two _, hX, hX]
          rfl
        · rw [show (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 3) = _ from
            curlEdge_some_last_three P.edge_ne a, hl, hX, o.out_edge, ha]
          rfl
      | inr l =>
        rw [show (P.curlAt (Sum.inr l)).edge (Fin.last P.numCrossings, i) = _ from
          curlEdge_none_last i, hX, hX]
        exact (by decide : ∀ i : ZMod 4,
          decide (3 - i = 2 ∨ 3 - i = 3) = !decide (i = 2 ∨ i = 3)) i
  out_opp d := by
    obtain ⟨c, i⟩ := d
    show Fin.lastCases (motive := fun _ => Bool) (decide (i + 2 = 2 ∨ i + 2 = 3))
      (fun c => o.out (c, i + 2)) c = !Fin.lastCases (motive := fun _ => Bool)
        (decide (i = 2 ∨ i = 3)) (fun c => o.out (c, i)) c
    induction c using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last, Fin.lastCases_last]
      exact (by decide : ∀ j : ZMod 4,
        decide (j + 2 = 2 ∨ j + 2 = 3) = !decide (j = 2 ∨ j = 3)) i
    | cast c =>
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact o.out_opp (c, i)
  loopDir l := o.loopDir (curlLoop t l)

/-- The darts of the code keep their directions. -/
theorem curlOrientation_out_liftDart (ht : ∀ a, t = Sum.inl a → o.out a = true) (d : P.Dart) :
    (curlOrientation t o ht).out (liftDart d) = o.out d :=
  Fin.lastCases_castSucc (motive := fun _ => Bool) d.1

/-- The directions at the curl. -/
theorem curlOrientation_out_last (ht : ∀ a, t = Sum.inl a → o.out a = true) (i : ZMod 4) :
    (curlOrientation t o ht).out (Fin.last P.numCrossings, i) = decide (i = 2 ∨ i = 3) :=
  Fin.lastCases_last (motive := fun _ => Bool)

/-! ### Components -/

/-- The component of the code under a dart of the code with a curl. -/
def curlDartComponent (d : (P.curlAt t).Dart) : P.Component :=
  Fin.lastCases (motive := fun _ => P.Component) (curlTarget t)
    (fun c => P.componentOf (c, d.2)) d.1

/-- A dart of the code lies over its component. -/
theorem curlDartComponent_liftDart (d : P.Dart) :
    curlDartComponent t (liftDart d) = P.componentOf d :=
  Fin.lastCases_castSucc (motive := fun _ => P.Component) d.1

/-- The darts of the curl lie over the component of the curl. -/
theorem curlDartComponent_last (i : ZMod 4) :
    curlDartComponent t (Fin.last P.numCrossings, i) = curlTarget t :=
  Fin.lastCases_last

/-- Darts on one arc lie over one component. -/
theorem curlDartComponent_edge (d : (P.curlAt t).Dart) :
    curlDartComponent t ((P.curlAt t).edge d) = curlDartComponent t d := by
  rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · cases t with
    | inl a =>
      by_cases h₁ : d = a
      · rw [h₁, show (P.curlAt (Sum.inl a)).edge (liftDart a) = _ from
          curlEdge_some_self P.edge_ne a, curlDartComponent_last, curlDartComponent_liftDart]
        rfl
      by_cases h₂ : d = P.edge a
      · rw [h₂, show (P.curlAt (Sum.inl a)).edge (liftDart (P.edge a)) = _ from
          curlEdge_some_edge P.edge_edge P.edge_ne a, curlDartComponent_last,
          curlDartComponent_liftDart, componentOf_edge_eq]
        rfl
      rw [show (P.curlAt (Sum.inl a)).edge (liftDart d) = _ from
        curlEdge_some_of_ne P.edge_edge a h₁ h₂, curlDartComponent_liftDart,
        curlDartComponent_liftDart, componentOf_edge_eq]
    | inr l =>
      rw [show (P.curlAt (Sum.inr l)).edge (liftDart d) = _ from curlEdge_none_liftDart d,
        curlDartComponent_liftDart, curlDartComponent_liftDart, componentOf_edge_eq]
  · cases t with
    | inl a =>
      have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases hi i with rfl | rfl | rfl | rfl
      · rw [show (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 0) = _ from
          curlEdge_some_last_zero a, curlDartComponent_last, curlDartComponent_liftDart]
        rfl
      · rw [show (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 1) = _ from
          curlEdge_last_one _, curlDartComponent_last, curlDartComponent_last]
      · rw [show (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 2) = _ from
          curlEdge_last_two _, curlDartComponent_last, curlDartComponent_last]
      · rw [show (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 3) = _ from
          curlEdge_some_last_three P.edge_ne a, curlDartComponent_last,
          curlDartComponent_liftDart, componentOf_edge_eq]
        rfl
    | inr l =>
      rw [show (P.curlAt (Sum.inr l)).edge (Fin.last P.numCrossings, i) = _ from
        curlEdge_none_last i, curlDartComponent_last, curlDartComponent_last]

/-- Opposite darts lie over one component. -/
theorem curlDartComponent_opp (d : (P.curlAt t).Dart) :
    curlDartComponent t ((P.curlAt t).opp d) = curlDartComponent t d := by
  obtain ⟨c, i⟩ := d
  show Fin.lastCases (motive := fun _ => P.Component) (curlTarget t)
    (fun c => P.componentOf (c, i + 2)) c = Fin.lastCases (motive := fun _ => P.Component)
      (curlTarget t) (fun c => P.componentOf (c, i)) c
  induction c using Fin.lastCases with
  | last => rw [Fin.lastCases_last, Fin.lastCases_last]
  | cast c =>
    rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    exact P.componentOf_opp_eq (c, i)

/-- The component of the code under a component of the code with a curl. -/
def curlComponent : (P.curlAt t).Component → P.Component
  | Sum.inl q => Quotient.lift (curlDartComponent t) (fun x y h => by
      induction h with
      | rel x y h =>
        rcases h with rfl | rfl
        · exact (curlDartComponent_edge t x).symm
        · exact (curlDartComponent_opp t x).symm
      | refl x => rfl
      | symm x y _ h => exact h.symm
      | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂) q
  | Sum.inr l => Sum.inr (curlLoop t l)

/-- The component under the component through a dart. -/
theorem curlComponent_componentOf (d : (P.curlAt t).Dart) :
    curlComponent t ((P.curlAt t).componentOf d) = curlDartComponent t d :=
  rfl

/-- All darts of the curl lie on one component. -/
theorem componentOf_curlAt_last (i : ZMod 4) :
    (P.curlAt t).componentOf (Fin.last P.numCrossings, i) =
      (P.curlAt t).componentOf (curlExit t) := by
  have h31 : (P.curlAt t).componentOf (Fin.last P.numCrossings, 1) =
      (P.curlAt t).componentOf (curlExit t) :=
    ((P.curlAt t).componentOf_opp_eq (Fin.last P.numCrossings, 1)).symm
  have h21 : (P.curlAt t).componentOf (Fin.last P.numCrossings, 2) =
      (P.curlAt t).componentOf (curlExit t) := by
    rw [← h31, ← (P.curlAt t).componentOf_edge_eq (Fin.last P.numCrossings, 1)]
    exact congrArg _ (curlEdge_last_one _).symm
  have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · rw [← h21, ← (P.curlAt t).componentOf_opp_eq (Fin.last P.numCrossings, 0)]
    rfl
  · exact h31
  · exact h21
  · rfl

/-- The arcs of the code lead to darts on one component of the code with a curl. -/
theorem componentOf_liftDart_edge (d : P.Dart) :
    (P.curlAt t).componentOf (liftDart (P.edge d)) = (P.curlAt t).componentOf (liftDart d) := by
  cases t with
  | inl a =>
    have ha : (P.curlAt (Sum.inl a)).componentOf (liftDart a) =
        (P.curlAt (Sum.inl a)).componentOf (liftDart (P.edge a)) := by
      rw [← (P.curlAt (Sum.inl a)).componentOf_edge_eq (liftDart a),
        ← (P.curlAt (Sum.inl a)).componentOf_edge_eq (liftDart (P.edge a)),
        show (P.curlAt (Sum.inl a)).edge (liftDart a) = _ from curlEdge_some_self P.edge_ne a,
        show (P.curlAt (Sum.inl a)).edge (liftDart (P.edge a)) = _ from
          curlEdge_some_edge P.edge_edge P.edge_ne a,
        componentOf_curlAt_last, componentOf_curlAt_last]
    by_cases h₁ : d = a
    · rw [h₁, ha]
    by_cases h₂ : d = P.edge a
    · rw [h₂, P.edge_edge, ha]
    rw [← (P.curlAt (Sum.inl a)).componentOf_edge_eq (liftDart d)]
    exact congrArg _ (curlEdge_some_of_ne P.edge_edge a h₁ h₂).symm
  | inr l =>
    rw [← (P.curlAt (Sum.inr l)).componentOf_edge_eq (liftDart d)]
    exact congrArg _ (curlEdge_none_liftDart d).symm

/-- Darts on one component of the code stay on one component. -/
theorem componentOf_liftDart_congr {x y : P.Dart} (h : P.componentOf x = P.componentOf y) :
    (P.curlAt t).componentOf (liftDart x) = (P.curlAt t).componentOf (liftDart y) := by
  have h' := Quotient.exact (Sum.inl_injective h)
  clear h
  induction h' with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact (componentOf_liftDart_edge t x).symm
    · exact ((P.curlAt t).componentOf_opp_eq (liftDart x)).symm
  | refl x => rfl
  | symm x y _ h => exact h.symm
  | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂

/-- A dart over the component of the curl lies on the component through the curl. -/
theorem componentOf_eq_curlExit {d : (P.curlAt t).Dart}
    (h : curlDartComponent t d = curlTarget t) :
    (P.curlAt t).componentOf d = (P.curlAt t).componentOf (curlExit t) := by
  rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · rw [curlDartComponent_liftDart] at h
    cases t with
    | inl a =>
      rw [componentOf_liftDart_congr (Sum.inl a) (x := d) (y := a) h,
        ← (P.curlAt (Sum.inl a)).componentOf_edge_eq (liftDart a),
        show (P.curlAt (Sum.inl a)).edge (liftDart a) = _ from curlEdge_some_self P.edge_ne a,
        componentOf_curlAt_last]
    | inr l => exact absurd h Sum.inl_ne_inr
  · exact componentOf_curlAt_last t i

/-- The loops of the code with a curl are loops of the code, once each. -/
theorem curlLoop_injective : Function.Injective (curlLoop t) := by
  cases t with
  | inl a => exact fun x y h => h
  | inr l =>
    intro x y h
    simp only [curlLoop] at h
    refine Fin.ext ?_
    split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> omega

/-- The component of the curl is no loop of the code with the curl. -/
theorem curlTarget_ne_curlLoop (l : Fin (P.curlAt t).loops) :
    curlTarget t ≠ Sum.inr (curlLoop t l) := by
  cases t with
  | inl a => exact Sum.inl_ne_inr
  | inr i =>
    intro h
    have h' : i = curlLoop (Sum.inr i) l := Sum.inr_injective h
    simp only [curlLoop] at h'
    split_ifs at h' <;> simp only [Fin.ext_iff] at h' <;> omega

/-- The components of the code with a curl are those of the code. -/
theorem bijective_curlComponent : Function.Bijective (curlComponent t) := by
  refine ⟨?_, fun y => ?_⟩
  · have hinl : ∀ x y : (P.curlAt t).Dart, curlDartComponent t x = curlDartComponent t y →
        (P.curlAt t).componentOf x = (P.curlAt t).componentOf y := by
      intro x y h
      by_cases hx : curlDartComponent t x = curlTarget t
      · rw [componentOf_eq_curlExit t hx, componentOf_eq_curlExit t (h.symm.trans hx)]
      rcases exists_liftDart_or_last x with ⟨x, rfl⟩ | ⟨i, rfl⟩
      · rcases exists_liftDart_or_last y with ⟨y, rfl⟩ | ⟨i, rfl⟩
        · rw [curlDartComponent_liftDart, curlDartComponent_liftDart] at h
          exact componentOf_liftDart_congr t h
        · exact absurd (h.trans (curlDartComponent_last t i)) hx
      · exact absurd (curlDartComponent_last t i) hx
    have hloop : ∀ (x : (P.curlAt t).Dart) (l : Fin (P.curlAt t).loops),
        curlDartComponent t x ≠ Sum.inr (curlLoop t l) := by
      intro x l h
      rcases exists_liftDart_or_last x with ⟨x, rfl⟩ | ⟨i, rfl⟩
      · rw [curlDartComponent_liftDart] at h
        exact Sum.inl_ne_inr h
      · rw [curlDartComponent_last] at h
        exact curlTarget_ne_curlLoop t l h
    rintro (q | l) (q' | l') h
    · induction q using Quotient.inductionOn with
      | _ x =>
        induction q' using Quotient.inductionOn with
        | _ y => exact hinl x y h
    · induction q using Quotient.inductionOn with
      | _ x => exact absurd h (hloop x l')
    · induction q' using Quotient.inductionOn with
      | _ x => exact absurd h.symm (hloop x l)
    · exact congrArg Sum.inr (curlLoop_injective t (Sum.inr_injective h))
  · rcases y with q | i
    · induction q using Quotient.inductionOn with
      | _ x => exact ⟨_, (curlComponent_componentOf t (liftDart x)).trans
          (curlDartComponent_liftDart t x)⟩
    · by_cases hi : curlTarget t = Sum.inr i
      · exact ⟨_, (curlComponent_componentOf t (curlExit t)).trans
          ((curlDartComponent_last t 3).trans hi)⟩
      cases t with
      | inl a => exact ⟨Sum.inr i, rfl⟩
      | inr l =>
        have hl : (i : ℕ) ≠ l := fun h => hi (congrArg Sum.inr (Fin.ext h).symm)
        have := i.isLt
        have := l.isLt
        refine ⟨Sum.inr ⟨if (i : ℕ) < l then i else i - 1,
          show _ < P.loops - 1 by split_ifs <;> omega⟩, congrArg Sum.inr (Fin.ext ?_)⟩
        simp only [curlLoop]
        split_ifs <;> simp only [] at * <;> omega

/-- The components of the code with a curl, named by those of the code. -/
noncomputable def curlComponentEquiv : (P.curlAt t).Component ≃ P.Component :=
  Equiv.ofBijective _ (bijective_curlComponent t)

/-- The component under the component through a dart. -/
theorem curlComponentEquiv_componentOf (d : (P.curlAt t).Dart) :
    curlComponentEquiv t ((P.curlAt t).componentOf d) = curlDartComponent t d :=
  rfl

/-- The component through the curl is that of the curl. -/
theorem curlComponentEquiv_curlExit :
    curlComponentEquiv t ((P.curlAt t).componentOf (curlExit t)) = curlTarget t :=
  curlDartComponent_last t 3

/-! ### Cut points -/

/-- The cut points of the code with a curl: the cut of the curled component is moved behind the
curl, the others stay. -/
noncomputable def curlCutPoints (cut : P.CutPoints o)
    (ht : ∀ a, t = Sum.inl a → o.out a = true) :
    (P.curlAt t).CutPoints (curlOrientation t o ht) where
  dart q :=
    if curlComponent t (Sum.inl q) = curlTarget t then curlExit t
    else Sum.elim (fun p => liftDart (cut.dart p)) (fun _ => curlExit t)
      (curlComponent t (Sum.inl q))
  mk_dart q := by
    refine Sum.inl_injective ((curlComponentEquiv t).injective ?_)
    refine (curlComponentEquiv_componentOf t _).trans ?_
    change _ = curlComponent t (Sum.inl q)
    split_ifs with h
    · rw [h]
      exact curlDartComponent_last t 3
    · induction q using Quotient.inductionOn with
      | _ x =>
        rcases exists_liftDart_or_last x with ⟨x, rfl⟩ | ⟨i, rfl⟩
        · have e : curlComponent t (Sum.inl (Quotient.mk (P.curlAt t).componentSetoid
              (liftDart x))) = P.componentOf x := curlDartComponent_liftDart t x
          rw [e, componentOf, Sum.elim_inl, curlDartComponent_liftDart, componentOf,
            cut.mk_dart]
        · exact absurd (curlDartComponent_last t i) h
  out_dart q := by
    split_ifs
    · exact (curlOrientation_out_last t ht 3).trans rfl
    · cases curlComponent t (Sum.inl q) with
      | inl p => exact (curlOrientation_out_liftDart t ht _).trans (cut.out_dart p)
      | inr _ => exact (curlOrientation_out_last t ht 3).trans rfl

/-! ### Erasing the curl -/

/-- **Erasing the curl gives the code back**, with its directions and components. -/
theorem erasesCarryingTo_curlAt {ι : Type*} (e : P.Component → ι) (he : Function.Injective e)
    (ht : ∀ a, t = Sum.inl a → o.out a = true) :
    (P.curlAt t).ErasesCarryingTo [Fin.last P.numCrossings] P
      (LabelledCode.track ⟨P.curlAt t, curlOrientation t o ht, e ∘ curlComponentEquiv t,
        he.comp (curlComponentEquiv t).injective⟩)
      (LabelledCode.track ⟨P, o, e, he⟩) := by
  have hloop : (P.curlAt t).edge (Fin.last P.numCrossings, 1) =
      (P.curlAt t).rot (Fin.last P.numCrossings, 1) := curlEdge_last_one _
  refine ⟨Fin.castSucc, fun _ => 0, ⟨?_, Fin.castSucc_injective _, fun b => ?_, fun x i => ?_,
    fun x i => ?_⟩, fun x i => ?_⟩
  · rw [show [Fin.last P.numCrossings] = [((Fin.last P.numCrossings, 1) : (P.curlAt t).Dart).1]
      from rfl, (P.curlAt t).closedStrands_curl_eq hloop]
    cases t with
    | inl a =>
      rw [if_neg]
      · rfl
      · show ¬ ((P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 1 + 2)).1 = _
        rw [show (1 : ZMod 4) + 2 = 3 by decide, show (P.curlAt (Sum.inl a)).edge
          (Fin.last P.numCrossings, 3) = _ from curlEdge_some_last_three P.edge_ne a]
        exact liftDart_fst_ne_last _
    | inr l =>
      rw [if_pos]
      · have := l.isLt
        show P.loops = P.loops - 1 + 1
        omega
      · show ((P.curlAt (Sum.inr l)).edge (Fin.last P.numCrossings, 1 + 2)).1 = _
        rw [show (P.curlAt (Sum.inr l)).edge (Fin.last P.numCrossings, 1 + 2) = _ from
          curlEdge_none_last _]
  · rw [List.mem_singleton]
    refine ⟨fun h x => h ▸ Fin.castSucc_ne_last x, fun h => ?_⟩
    by_contra hb
    obtain ⟨x, hx⟩ := Fin.exists_castSucc_eq.2 hb
    exact h x hx
  · rw [add_zero, add_zero]
    change (P.curlAt t).straightened [Fin.last P.numCrossings] (liftDart (x, i)) =
      liftDart (P.edge (x, i))
    generalize ((x, i) : P.Dart) = d
    by_cases hd : ((P.curlAt t).edge (liftDart d)).1 = Fin.last P.numCrossings
    · cases t with
      | inr l =>
        rw [show (P.curlAt (Sum.inr l)).edge (liftDart d) = _ from curlEdge_none_liftDart d] at hd
        exact absurd hd (liftDart_fst_ne_last _)
      | inl a =>
        have hda : d = a ∨ d = P.edge a := by
          by_contra h
          push Not at h
          rw [show (P.curlAt (Sum.inl a)).edge (liftDart d) = _ from
            curlEdge_some_of_ne P.edge_edge a h.1 h.2] at hd
          exact liftDart_fst_ne_last _ hd
        have e0 : (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 0) = liftDart a :=
          curlEdge_some_last_zero a
        have e1 : (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 1) =
            (Fin.last P.numCrossings, 2) := curlEdge_last_one _
        have e2 : (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 2) =
            (Fin.last P.numCrossings, 1) := curlEdge_last_two _
        have e3 : (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 3) =
            liftDart (P.edge a) := curlEdge_some_last_three P.edge_ne a
        have ea : (P.curlAt (Sum.inl a)).edge (liftDart a) = (Fin.last P.numCrossings, 0) :=
          curlEdge_some_self P.edge_ne a
        have eb : (P.curlAt (Sum.inl a)).edge (liftDart (P.edge a)) =
            (Fin.last P.numCrossings, 3) := curlEdge_some_edge P.edge_edge P.edge_ne a
        show detach (detach (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 0)
          (Fin.last P.numCrossings, 2)) (Fin.last P.numCrossings, 1) (Fin.last P.numCrossings, 3)
          (liftDart d) = _
        have d3 : detach (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 0)
            (Fin.last P.numCrossings, 2) (Fin.last P.numCrossings, 3) = liftDart (P.edge a) := by
          unfold detach
          rw [e2, swap_apply_of_ne_of_ne (last_ne_last (by decide)) (last_ne_last (by decide)),
            e3, swap_apply_of_ne_of_ne (liftDart_ne_last _ _) (liftDart_ne_last _ _)]
        have dl : ∀ z : P.Dart, detach (P.curlAt (Sum.inl a)).edge (Fin.last P.numCrossings, 0)
            (Fin.last P.numCrossings, 2) (liftDart z) =
              swap (Fin.last P.numCrossings, 0) (Fin.last P.numCrossings, 1)
                ((P.curlAt (Sum.inl a)).edge (liftDart z)) := by
          intro z
          unfold detach
          rw [e2, swap_apply_of_ne_of_ne (liftDart_ne_last _ _) (liftDart_ne_last _ _)]
        rw [detach]
        rw [d3]
        rcases hda with rfl | rfl
        · rw [swap_apply_of_ne_of_ne (liftDart_ne_last _ _)
            (fun h => P.edge_ne d (liftDart_injective h).symm), dl, ea, swap_apply_left,
            swap_apply_left]
        · rw [swap_apply_right]
          unfold detach
          rw [e2, swap_apply_right, e0, swap_apply_of_ne_of_ne (liftDart_ne_last _ _)
            (liftDart_ne_last _ _), swap_apply_of_ne_of_ne (liftDart_ne_last _ _)
            (fun h => P.edge_ne a (liftDart_injective h).symm), P.edge_edge]
    · rw [straightened_singleton_of_fst_ne _ (liftDart_fst_ne_last d) hd]
      cases t with
      | inr l => exact curlEdge_none_liftDart d
      | inl a =>
        refine curlEdge_some_of_ne P.edge_edge a (fun h => hd ?_) (fun h => hd ?_)
        · rw [h, show (P.curlAt (Sum.inl a)).edge (liftDart a) = _ from
            curlEdge_some_self P.edge_ne a]
        · rw [h, show (P.curlAt (Sum.inl a)).edge (liftDart (P.edge a)) = _ from
            curlEdge_some_edge P.edge_edge P.edge_ne a]
  · rw [add_zero]
    exact curlAt_isOver_liftDart t (x, i)
  · rw [add_zero]
    exact Prod.ext (curlOrientation_out_liftDart t ht (x, i))
      (congrArg e (curlDartComponent_liftDart t (x, i)))

end PD

end Diagram
