/-
Flypes and alternating diagrams.
-/
import Canon.Diagram.Alternating
import Canon.Lemmas.Diagram.FlypeLabels
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Flypes and alternating diagrams

A flype along a flyping circle, whose points all lie on one piece of the diagram, leads from an
alternating diagram to an alternating diagram, and only an alternating diagram leads to one.

## Main results

* `Diagram.PD.IsFlypeVia.isAlternating`: the flype of an alternating diagram is alternating.
* `Diagram.PD.IsFlypeVia.isAlternating_symm`: a diagram whose flype is alternating is alternating.
-/

namespace Diagram

namespace PD

/-- The flype of an alternating diagram along any flyping circle is alternating: the over bits
of the flyped diagram differ at the two ends of every arc. -/
theorem IsFlypeVia.isAlternating {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {c : D.Crossing}
    {j : ZMod 4} {y₁ y₂ : D.Dart} {S : Finset D.Crossing} (h : D.IsFlypeVia D' e c j y₁ y₂ S)
    (ha : D.IsAlternating) : D'.IsAlternating := by
  obtain ⟨⟨h₁, f₁, f₂, f₃⟩, ⟨t₁, t₆, tt⟩, -, he, -⟩ := id h
  -- the over bit is constant along the boundary of a face of an alternating diagram
  have face : ∀ a b, (D.rotPerm * D.edgePerm).SameCycle a b → D.isOver a = D.isOver b := by
    have pw : ∀ (n : ℕ) (a : D.Dart), D.isOver (((D.rotPerm * D.edgePerm) ^ n) a) = D.isOver a := by
      intro n a
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
        show D.isOver (D.rot (D.edge _)) = _
        rw [rot, D.isOver_rot, ha, Bool.not_not]
    intro a b hab
    obtain ⟨n, -, rfl⟩ := hab.exists_pow_eq'
    exact (pw n a).symm
  -- the over bits at `c`, in terms of the over bit of `y₁`
  have o1 : D.isOver (c, j + 1) = D.isOver y₁ := face _ _ f₁
  have o2 : D.isOver (c, j + 2) = !D.isOver y₁ := by
    rw [show j + 2 = j + 1 + 1 by ring, D.isOver_rot, o1]
  have o3 : D.isOver (c, j + 3) = D.isOver y₁ := by
    rw [show j + 3 = j + 2 + 1 by ring, D.isOver_rot, o2, Bool.not_not]
  have o0 : D.isOver (c, j) = !D.isOver y₁ := by
    have := D.isOver_rot c j
    rw [o1] at this
    rw [this, Bool.not_not]
  have r2 : ∀ i, D.isOver (c, i + 2) = D.isOver (c, i) := fun i => by
    rw [show i + 2 = i + 1 + 1 by ring, D.isOver_rot, D.isOver_rot, Bool.not_not]
  let l : D.Dart ⊕ ZMod 4 → Bool :=
    Sum.elim (fun d => D.isOver d != D.flypeSide c j S d) fun a => D.isOver (c, a)
  have hl : ∀ d, l (D.flypeInsert j y₁ y₂ (D.flypeSide c j S y₁) (Sum.inl d)) =
      !l (Sum.inl d) := by
    intro d
    by_cases h₂ : y₂ = D.edge y₁
    · rw [if_pos h₂] at tt
      subst h₂
      by_cases c1 : d = y₁
      · subst c1
        cases hb : D.flypeSide c j S d <;> simp [l, flypeInsert, hb, o2, o3]
      by_cases c2 : d = D.edge y₁
      · subst c2
        cases hb : D.flypeSide c j S y₁ <;>
          simp [l, flypeInsert, hb, D.edge_ne, tt, ha y₁, o0, o1]
      · have c3 : d ≠ D.edge (D.edge y₁) := by rwa [D.edge_edge]
        simp [l, flypeInsert, c1, c2, ha d, t₆ d c1 c2 c2 c3]
    · rw [if_neg h₂] at tt
      obtain ⟨t₂, t₃, t₄, t₅⟩ := tt
      by_cases c1 : d = y₁
      · subst c1
        simp [l, flypeInsert, h₂, t₂, o3]
      by_cases c2 : d = D.edge y₁
      · subst c2
        simp [l, flypeInsert, h₂, D.edge_ne, t₄, ha y₁, o1]
      by_cases c3 : d = y₂
      · subst c3
        have := face _ _ f₂
        rw [ha] at this
        simp [l, flypeInsert, h₁, h₂, t₃, o0, ← this]
      by_cases c4 : d = D.edge y₂
      · subst c4
        have := face _ _ f₃
        rw [o3] at this
        simp [l, flypeInsert, h₂, c1, c2, c3, t₅, o2, this]
      · simp [l, flypeInsert, h₂, c1, c2, c3, c4, ha d, t₆ d c1 c3 c2 c4]
  have hl' := D.flypeInsert_label j h₁ _ l hl fun a a' ha' => by
    have k : ∀ j a a' : ZMod 4, (a = j + 1 ∧ a' = j + 2 ∨ a = j + 2 ∧ a' = j + 1) ∨
        (a = j ∧ a' = j + 3 ∨ a = j + 3 ∧ a' = j) → a' = a + 1 ∨ a = a' + 1 := by decide
    obtain ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ := D.flypeInsert_inr_eq j y₁ y₂ _ ha'
    · rcases k j a a' (Or.inl h) with rfl | rfl
      · exact D.isOver_rot c a
      · show D.isOver (c, a') = !D.isOver (c, a' + 1)
        rw [D.isOver_rot, Bool.not_not]
    · rcases k j a a' (Or.inr h) with rfl | rfl
      · exact D.isOver_rot c a
      · show D.isOver (c, a') = !D.isOver (c, a' + 1)
        rw [D.isOver_rot, Bool.not_not]
  have hc : ∀ i, l (Sum.inl (c, i + 2)) = !l (Sum.inl (c, i)) := by
    intro i
    have key : ∀ (i j : ZMod 4) (b : Bool),
        (b != (decide (i + 2 = j + 1) || decide (i + 2 = j + 2))) =
          !(b != (decide (i = j + 1) || decide (i = j + 2))) := by decide
    have side : ∀ i, D.flypeSide c j S (c, i) = (decide (i = j + 1) || decide (i = j + 2)) :=
      fun i => by simp [flypeSide, t₁]
    show (D.isOver (c, i + 2) != D.flypeSide c j S (c, i + 2)) =
      !(D.isOver (c, i) != D.flypeSide c j S (c, i))
    rw [side, side, r2]
    exact key i j _
  have hs : ∀ d, l (D.flypeStart c d) = (D.isOver d != decide (d.1 ∈ S)) := by
    rintro ⟨x, i⟩
    by_cases hx : x = c
    · subst hx
      simp [l, flypeStart, t₁]
    · simp [l, flypeStart, flypeSide, hx]
  intro d'
  obtain ⟨d, rfl⟩ := (flypeDartEquiv e S).surjective d'
  rw [show D'.edge (flypeDartEquiv e S d) = flypeDartEquiv e S _ from he d, h.2.2.isOver_apply,
    h.2.2.isOver_apply, ← hs, ← hs, D.flypeEdge_label c j h₁ _ l hl' hc]

/-- **A diagram whose flype is alternating is alternating.**  The over bits of the flyped diagram
give labels of the darts of `D` that change along every arc of `D` and agree with the over bits
of `D` off the crossing `c`.  Counting the darts with either label shows that the labels change
at every corner of `c` as well, so they are constant along the boundary of every face; the face
of the flyping circle that joins the corner of `c` to the first arc then shows that they are the
over bits of `D` at `c` too. -/
theorem IsFlypeVia.isAlternating_symm {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {c : D.Crossing}
    {j : ZMod 4} {y₁ y₂ : D.Dart} {S : Finset D.Crossing} (h : D.IsFlypeVia D' e c j y₁ y₂ S)
    (ha : D'.IsAlternating) : D.IsAlternating := by
  obtain ⟨⟨h₁, f₁, -, -⟩, ht, -, he, -⟩ := id h
  obtain ⟨t₁, t₆, tif⟩ := id ht
  generalize hin : D.flypeSide c j S y₁ = inner at he
  have ff := D.flypeInsert_flypeInsert j h₁ inner
  let back : D.Dart ⊕ ZMod 4 → D.Dart := Sum.elim id fun a => (c, a)
  let lab : D.Dart ⊕ ZMod 4 → Bool := fun z => D'.isOver (flypeDartEquiv e S (back z))
  have hold : ∀ z : D.Dart ⊕ ZMod 4, (∀ i, z ≠ Sum.inl (c, i)) →
      D.flypeStart c (back z) = z := by
    rintro (d | a) hz
    · have : d.1 ≠ c := fun h => hz d.2 (by rw [← h])
      simp [flypeStart, back, this]
    · simp [flypeStart, back]
  have tn : ∀ z, (∀ i, z ≠ Sum.inl (c, i)) → D.flypeThrough c j y₁ y₂ inner z = z := by
    rintro (d | a) hz
    · have : d.1 ≠ c := fun h => hz d.2 (by rw [← h])
      simp [flypeThrough, this]
    · rfl
  -- the over bits of the flyped diagram change along every arc of the flyped diagram
  have hE : ∀ z, (∀ i, z ≠ Sum.inl (c, i)) → lab (D.flypeThrough c j y₁ y₂ inner
      (D.flypeThrough c j y₁ y₂ inner (D.flypeInsert j y₁ y₂ inner z))) = !lab z := by
    intro z hz
    have key := ha (flypeDartEquiv e S (back z))
    rw [show D'.edge (flypeDartEquiv e S (back z)) = flypeDartEquiv e S _ from he (back z)] at key
    have e1 : D.flypeEdge c j y₁ y₂ inner (back z) = back (D.flypeThrough c j y₁ y₂ inner
        (D.flypeThrough c j y₁ y₂ inner (D.flypeInsert j y₁ y₂ inner z))) := by
      conv_rhs => rw [← hold z hz]
      rfl
    rw [e1] at key
    exact key
  have side : ∀ i, D.flypeSide c j S (c, i) = (decide (i = j + 1) || decide (i = j + 2)) :=
    fun i => by simp [flypeSide, t₁]
  obtain ⟨l, la, lb, lc⟩ := exists_label_of_flypeThrough (D.flypeInsert j y₁ y₂ inner)
    (D.flypeThrough c j y₁ y₂ inner) (fun i => Sum.inl (c, i)) j lab
    (fun a b hab => by simpa using hab) ff (D.flypeThrough_inl_self c j y₁ y₂ inner) tn
    (ht.flypeInsert_inl_self inner)
    (fun z hz i => D.flypeThrough_flypeThrough_ne c j h₁ inner hz i) hE
  -- the labels at the new crossing are the over bits of `c`
  have lr : ∀ a, l (Sum.inr a) = D.isOver (c, a) := by
    intro a
    rw [la _ (fun i => by simp)]
    show D'.isOver (flypeDartEquiv e S (c, a)) = _
    rw [h.2.2.isOver_apply]
    simp [t₁]
  have r1 : ∀ i, D.isOver (c, i + 1) = !D.isOver (c, i) := D.isOver_rot c
  have r2 : ∀ i, D.isOver (c, i + 2) = D.isOver (c, i) := fun i => by
    rw [show i + 2 = i + 1 + 1 by ring, r1, r1, Bool.not_not]
  have r3 : ∀ i, D.isOver (c, i + 3) = !D.isOver (c, i) := fun i => by
    rw [show i + 3 = i + 1 + 2 by ring, r2, r1]
  -- the labels of the darts of `D`, corrected on the side of the second tangle
  let m : D.Dart → Bool := fun d => l (Sum.inl d) != D.flypeSide c j S d
  have mdef : ∀ d, m d = (l (Sum.inl d) != D.flypeSide c j S d) := fun _ => rfl
  have lins : ∀ d a, D.flypeInsert j y₁ y₂ inner (Sum.inl d) = Sum.inr a →
      l (Sum.inl d) = !D.isOver (c, a) := by
    intro d a hda
    rw [← Bool.not_not (l (Sum.inl d)), ← lb, hda, lr]
  -- at the four ends of the arcs that are cut
  have my : m y₁ = D.isOver (c, j + 1) ∧ m (D.edge y₁) = !D.isOver (c, j + 1) ∧
      m y₂ = D.isOver (c, j) ∧ m (D.edge y₂) = !D.isOver (c, j) := by
    by_cases h₂ : y₂ = D.edge y₁
    · rw [if_pos h₂, hin] at tif
      have i1 : D.flypeInsert j y₁ y₂ inner (Sum.inl y₁) =
          Sum.inr (if inner then j + 3 else j + 2) := by simp [flypeInsert, h₂]
      have i2 : D.flypeInsert j y₁ y₂ inner (Sum.inl y₂) =
          Sum.inr (if inner then j else j + 1) := by simp [flypeInsert, h₂, D.edge_ne]
      have a1 : m y₁ = D.isOver (c, j + 1) := by
        rw [mdef, lins _ _ i1, hin]
        cases inner
        · simp [r1, r2]
        · simp [r1, r3]
      have a2 : m y₂ = D.isOver (c, j) := by
        rw [mdef, lins _ _ i2, tif]
        cases inner
        · simp [r1]
        · simp
      refine ⟨a1, ?_, a2, ?_⟩
      · rw [← h₂, a2, r1, Bool.not_not]
      · rw [h₂, D.edge_edge, a1, r1]
    · rw [if_neg h₂] at tif
      obtain ⟨t₂, t₃, t₄, t₅⟩ := tif
      have e1 : D.edge y₂ ≠ y₁ := fun h => h₂ (by rw [← h, D.edge_edge])
      have e2 : D.edge y₂ ≠ D.edge y₁ := fun h => h₁ (by rw [← D.edge_edge y₂, h, D.edge_edge])
      have e3 := D.edge_ne y₁
      have e4 := D.edge_ne y₂
      have i1 : D.flypeInsert j y₁ y₂ inner (Sum.inl y₁) = Sum.inr (j + 3) := by
        simp [flypeInsert, h₂]
      have i2 : D.flypeInsert j y₁ y₂ inner (Sum.inl (D.edge y₁)) = Sum.inr (j + 1) := by
        simp [flypeInsert, e3, h₂]
      have i3 : D.flypeInsert j y₁ y₂ inner (Sum.inl y₂) = Sum.inr j := by
        simp [flypeInsert, h₁, h₂]
      have i4 : D.flypeInsert j y₁ y₂ inner (Sum.inl (D.edge y₂)) = Sum.inr (j + 2) := by
        simp [flypeInsert, e1, e2, e4, h₂]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [mdef, lins _ _ i1, t₂, r3]
        simp [r1]
      · rw [mdef, lins _ _ i2, t₄]
        simp
      · rw [mdef, lins _ _ i3, t₃]
        simp
      · rw [mdef, lins _ _ i4, t₅, r2]
        simp
  obtain ⟨my₁, my₁', my₂, my₂'⟩ := my
  -- the corrected labels change along every arc of `D`
  have medge : ∀ d, m (D.edge d) = !m d := by
    intro d
    by_cases c1 : d = y₁
    · rw [c1, my₁, my₁']
    by_cases c2 : d = D.edge y₁
    · rw [c2, D.edge_edge, my₁, my₁', Bool.not_not]
    by_cases c3 : d = y₂
    · rw [c3, my₂, my₂']
    by_cases c4 : d = D.edge y₂
    · rw [c4, D.edge_edge, my₂, my₂', Bool.not_not]
    · have hi := D.flypeInsert_inl_of_ne j inner c1 c2 c3 c4
      rw [mdef, mdef, ← hi, lb, t₆ d c1 c3 c2 c4]
      cases l (Sum.inl d) <;> cases D.flypeSide c j S d <;> rfl
  -- off the crossing `c` they are the over bits of `D`
  have moff : ∀ d : D.Dart, d.1 ≠ c → m d = D.isOver d := by
    intro d hd
    have n1 : ∀ i, (Sum.inl d : D.Dart ⊕ ZMod 4) ≠ Sum.inl (c, i) :=
      fun i h => hd (by simpa using congrArg (Sum.elim (fun d : D.Dart => d.1) fun _ => c) h)
    rw [mdef, la _ n1]
    show (D'.isOver (flypeDartEquiv e S d) != _) = _
    rw [h.2.2.isOver_apply]
    obtain ⟨x, i⟩ := d
    have hx : x ≠ c := hd
    simp [flypeSide, hx]
  -- at the crossing `c` they agree on the two darts of each strand
  have mc2 : ∀ i, m (c, i + 2) = m (c, i) := by
    intro i
    rw [mdef, mdef, lc i, side, side]
    have key : ∀ (i j : ZMod 4) (b : Bool),
        ((!b) != (decide (i + 2 = j + 1) || decide (i + 2 = j + 2))) =
          (b != (decide (i = j + 1) || decide (i = j + 2))) := by decide
    exact key i j _
  -- counting: as many darts with the label `true` as with the label `false`
  let w : Bool → ℤ := fun b => if b then 1 else -1
  have wn : ∀ b, w (!b) = -w b := by decide
  have hsum : ∑ d : D.Dart, w (m d) = 0 := by
    have hs : ∑ d : D.Dart, w (m d) = ∑ d : D.Dart, w (m (D.edgePerm d)) :=
      (Equiv.sum_comp D.edgePerm fun d => w (m d)).symm
    have hs' : ∑ d : D.Dart, w (m (D.edgePerm d)) = -∑ d : D.Dart, w (m d) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      show w (m (D.edge d)) = _
      rw [medge, wn]
    linarith
  have hc1 : m (c, 1) = !m (c, 0) := by
    have s4 : ∀ f : ZMod 4 → ℤ, ∑ i : ZMod 4, f i = f 0 + f 1 + f 2 + f 3 := fun f =>
      Fin.sum_univ_four f
    rw [Fintype.sum_prod_type] at hsum
    rw [Finset.sum_eq_single c] at hsum
    · rw [s4] at hsum
      have h2 := mc2 0
      have h3 := mc2 1
      rw [show (0 : ZMod 4) + 2 = 2 by decide] at h2
      rw [show (1 : ZMod 4) + 2 = 3 by decide] at h3
      rw [h2, h3] at hsum
      revert hsum
      cases m (c, 0) <;> cases m (c, 1) <;> simp [w]
    · intro x _ hx
      rw [s4, moff (x, 0) hx, moff (x, 1) hx, moff (x, 2) hx, moff (x, 3) hx]
      have a1 := D.isOver_rot x 0
      have a2 := D.isOver_rot x 1
      have a3 := D.isOver_rot x 2
      rw [show (0 : ZMod 4) + 1 = 1 by decide] at a1
      rw [show (1 : ZMod 4) + 1 = 2 by decide] at a2
      rw [show (2 : ZMod 4) + 1 = 3 by decide] at a3
      rw [a3, a2, a1]
      cases D.isOver (x, 0) <;> simp [w]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  have key4 : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 2) = f i) → f 1 = !f 0 → ∀ i, f (i + 1) = !f i := by
    decide
  have mrot : ∀ d, m (D.rot d) = !m d := by
    rintro ⟨x, i⟩
    by_cases hx : x = c
    · subst hx
      exact key4 (fun i => m (x, i)) mc2 hc1 i
    · show m (x, i + 1) = _
      rw [moff (x, i + 1) hx, moff (x, i) hx, D.isOver_rot]
  -- the labels are constant along the boundary of a face
  have face : ∀ a b, (D.rotPerm * D.edgePerm).SameCycle a b → m a = m b := by
    have pw : ∀ (n : ℕ) (a : D.Dart), m (((D.rotPerm * D.edgePerm) ^ n) a) = m a := by
      intro n a
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
        show m (D.rot (D.edge _)) = _
        rw [mrot, medge, Bool.not_not]
    intro a b hab
    obtain ⟨n, -, rfl⟩ := hab.exists_pow_eq'
    exact (pw n a).symm
  have mc : ∀ i, m (c, i) = D.isOver (c, i) := by
    have key : ∀ (f g : ZMod 4 → Bool), (∀ i, f (i + 1) = !f i) → (∀ i, g (i + 1) = !g i) →
        ∀ j, f (j + 1) = g (j + 1) → ∀ i, f i = g i := by decide
    exact key (fun i => m (c, i)) (fun i => D.isOver (c, i)) (fun i => mrot (c, i))
      (D.isOver_rot c) j ((face _ _ f₁).trans my₁)
  have mall : ∀ d, m d = D.isOver d := by
    rintro ⟨x, i⟩
    by_cases hx : x = c
    · subst hx
      exact mc i
    · exact moff _ hx
  intro d
  rw [← mall, ← mall, medge]

end PD

end Diagram
