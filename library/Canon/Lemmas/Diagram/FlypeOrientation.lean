/-
Orientations of a flyped diagram.
-/
import Canon.Lemmas.Diagram.FlypeLabels
import Canon.Lemmas.Diagram.FlypePieces
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Orientations of a flyped diagram

An orientation of a diagram gives an orientation of its flype that agrees with it away from the
crossing that the flype carries over, and every orientation of the flype arises in this way.  Each
crossing keeps its sign, the new crossing having the sign of the old one.

## Main results

* `Diagram.PD.IsFlypeVia.exists_orientation`, `Diagram.PD.IsFlypeAcross.exists_orientation`,
  `Diagram.PD.IsFlypeAcrossLoop.exists_orientation`: from the diagram to its flype.
* `Diagram.PD.IsFlypeVia.exists_orientation_symm`,
  `Diagram.PD.IsFlypeAcross.exists_orientation_symm`,
  `Diagram.PD.IsFlypeAcrossLoop.exists_orientation_symm`: from the flype to the diagram.
-/

namespace Diagram

namespace PD

/-- The points where a flyping circle crosses the diagram and the two strands that leave the
crossing `c` into the second tangle are the four ends of the second tangle.  In an oriented
diagram two of the four ends point into the tangle and two out of it, so the strands at the two
points point the same way out of the second tangle exactly when the two strands at `c` do. -/
theorem IsFlypeTangle.out_eq {D : PD} {c : D.Crossing} {j : ZMod 4} {y₁ y₂ : D.Dart}
    {S : Finset D.Crossing} (ht : D.IsFlypeTangle c j y₁ y₂ S) (h₁ : y₂ ≠ y₁)
    (o : D.Orientation) :
    (o.out y₁ != o.out y₂) = (o.out (c, j + 1) != o.out (c, j + 2)) := by
  obtain ⟨t₁, t₆, tt⟩ := ht
  let σ : D.Dart → ℤ := fun d => if o.out d then 1 else -1
  have σe : ∀ d, σ (D.edge d) = -σ d := fun d => by
    simp only [σ, o.out_edge]; cases o.out d <;> simp
  have σo : ∀ x i, σ (x, i + 2) = -σ (x, i) := fun x i => by
    have := o.out_opp (x, i)
    simp only [σ, show o.out (x, i + 2) = !o.out (x, i) from this]; cases o.out (x, i) <;> simp
  let τ : D.Dart → ℤ := fun d => if D.flypeSide c j S d then σ d else 0
  -- the sum over the darts of the second tangle, crossing by crossing
  have s4 : ∀ (g : ZMod 4 → ℤ) (j : ZMod 4),
      ∑ i, g i = g j + g (j + 1) + g (j + 2) + g (j + 3) := by
    intro g j
    have s4' : ∀ g : ZMod 4 → ℤ, ∑ i, g i = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
    rw [← Equiv.sum_comp (Equiv.addLeft j) g, s4']
    simp
  have A : ∑ d, τ d = σ (c, j + 1) + σ (c, j + 2) := by
    rw [Fintype.sum_prod_type]
    have : ∀ x, ∑ i, τ (x, i) = if x = c then σ (c, j + 1) + σ (c, j + 2) else 0 := by
      intro x
      by_cases hx : x ∈ S
      · have hxc : x ≠ c := fun h => t₁ (h ▸ hx)
        rw [if_neg hxc, s4 _ 0]
        simp only [τ, flypeSide, hx, decide_true, Bool.true_or, if_true]
        have := σo x 0
        have := σo x 1
        simp only [zero_add, show (1 : ZMod 4) + 2 = 3 by decide] at *
        linarith
      · by_cases hxc : x = c
        · subst hxc
          have k : ∀ j : ZMod 4, j ≠ j + 1 ∧ j ≠ j + 2 ∧ j + 3 ≠ j + 1 ∧ j + 3 ≠ j + 2 ∧
              j + 2 ≠ j + 1 := by decide
          obtain ⟨k1, k2, k3, k4, k5⟩ := k j
          rw [if_pos rfl, s4 _ j]
          simp [τ, flypeSide, hx, k1, k2, k3, k4, k5]
        · rw [if_neg hxc]
          simp [τ, flypeSide, hx, hxc]
    simp [this]
  -- the sum over the darts of the second tangle, arc by arc
  have zero : ∀ τ' : D.Dart → ℤ, (∀ d, τ' d + τ' (D.edge d) = 0) → ∑ d, τ' d = 0 := by
    intro τ' pair
    have h2 : ∑ d, τ' (D.edge d) = ∑ d, τ' d := Equiv.sum_comp D.edgePerm τ'
    have h3 : ∑ d, (τ' d + τ' (D.edge d)) = 0 := Finset.sum_eq_zero fun d _ => pair d
    rw [Finset.sum_add_distrib, h2] at h3
    linarith
  have B : ∑ d, τ d = σ y₁ + σ y₂ := by
    by_cases h₂ : y₂ = D.edge y₁
    · rw [if_pos h₂] at tt
      subst h₂
      have side : ∀ d, D.flypeSide c j S (D.edge d) = D.flypeSide c j S d := by
        intro d
        by_cases c1 : d = y₁
        · subst c1
          exact tt
        by_cases c2 : d = D.edge y₁
        · subst c2
          rw [D.edge_edge]
          exact tt.symm
        · exact t₆ d c1 c2 c2 (by rwa [D.edge_edge])
      rw [zero τ fun d => by simp only [τ, side, σe]; split_ifs <;> simp, σe]
      ring
    · rw [if_neg h₂] at tt
      obtain ⟨t₂, t₃, t₄, t₅⟩ := tt
      let τ' : D.Dart → ℤ := fun d =>
        τ d - (if d = y₁ then σ y₁ else 0) - if d = y₂ then σ y₂ else 0
      have e1 : D.edge y₂ ≠ y₁ := fun h => h₂ (by rw [← h, D.edge_edge])
      have pair : ∀ d, τ' d + τ' (D.edge d) = 0 := by
        intro d
        by_cases c1 : d = y₁
        · subst c1
          simp [τ', τ, t₂, t₄, D.edge_ne, Ne.symm h₁, Ne.symm h₂]
        by_cases c2 : d = D.edge y₁
        · subst c2
          simp [τ', τ, t₂, t₄, D.edge_ne, D.edge_edge, Ne.symm h₁, Ne.symm h₂]
        by_cases c3 : d = y₂
        · subst c3
          simp [τ', τ, t₃, t₅, D.edge_ne, h₁, e1]
        by_cases c4 : d = D.edge y₂
        · subst c4
          simp [τ', τ, t₃, t₅, D.edge_ne, D.edge_edge, h₁, e1]
        have c5 : D.edge d ≠ y₁ := fun h => c2 (by rw [← h, D.edge_edge])
        have c7 : D.edge d ≠ y₂ := fun h => c4 (by rw [← h, D.edge_edge])
        simp [τ', τ, c1, c3, c5, c7, t₆ d c1 c3 c2 c4, σe]
        split_ifs <;> simp
      have z := zero τ' pair
      simp only [τ', Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at z
      linarith
  have key : ∀ a b a' b' : Bool, (if a then (1 : ℤ) else -1) + (if b then 1 else -1) =
      (if a' then 1 else -1) + (if b' then 1 else -1) → (a != b) = (a' != b') := by decide
  exact key _ _ _ _ (B.symm.trans A)

/-- The directions at the new crossing, given by those of the two strands that cross there, make the
sign that the directions `f` at the old crossing make. -/
private theorem sign_key : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 2) = !f i) →
    ∀ (j : ZMod 4) (b₁ b₂ : Bool), (b₁ != b₂) = (f (j + 1) != f (j + 2)) →
    ((if (0 : ZMod 4) = j + 1 then b₁ else if (0 : ZMod 4) = j + 3 then !b₁
        else if (0 : ZMod 4) = j then !b₂ else b₂) ==
      (if (1 : ZMod 4) = j + 1 then b₁ else if (1 : ZMod 4) = j + 3 then !b₁
        else if (1 : ZMod 4) = j then !b₂ else b₂)) = (f 0 == f 1) := by decide

section

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {c : D.Crossing} {j : ZMod 4} {y₁ y₂ : D.Dart}
  {S : Finset D.Crossing} {n : ℕ}

/-- The arcs that a flype gives carry directions: an orientation `o` of a diagram gives an
orientation `o'` of the diagram with these arcs that agrees with `o` on all darts but those of the
crossing `c`, under the correspondence of the darts; for it every crossing has the sign of the
crossing of `D` it comes from, the new crossing having the sign of `c`. -/
private theorem exists_orientation
    (h : D.IsFlypeResult D' e S (D.flypeEdge c j y₁ y₂ (D.flypeSide c j S y₁)) n)
    (h₁ : y₂ ≠ y₁) (ht : D.IsFlypeTangle c j y₁ y₂ S) (o : D.Orientation) :
    ∃ o' : D'.Orientation, (∀ d : D.Dart, d.1 ≠ c → o'.out (flypeDartEquiv e S d) = o.out d) ∧
      ∀ x, D'.sign o' (e x) = D.sign o x := by
  -- the directions of the darts of the picture with the new crossing
  let m : D.Dart ⊕ ZMod 4 → Bool := Sum.elim o.out fun a =>
    if a = j + 1 then o.out y₁ else if a = j + 3 then !o.out y₁ else if a = j then !o.out y₂
    else o.out y₂
  have k : ∀ j : ZMod 4, j + 3 ≠ j + 1 ∧ j ≠ j + 1 ∧ j ≠ j + 3 ∧ j + 2 ≠ j + 1 ∧ j + 2 ≠ j + 3 ∧
      j + 2 ≠ j := by decide
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k j
  have hm : ∀ d, m (D.flypeInsert j y₁ y₂ (D.flypeSide c j S y₁) (Sum.inl d)) =
      !m (Sum.inl d) := by
    intro d
    by_cases h₂ : y₂ = D.edge y₁
    · subst h₂
      by_cases c1 : d = y₁
      · subst c1
        cases D.flypeSide c j S d <;> simp [m, flypeInsert, k1, k4, k5, k6, o.out_edge]
      by_cases c2 : d = D.edge y₁
      · subst c2
        cases D.flypeSide c j S y₁ <;> simp [m, flypeInsert, D.edge_ne, k2, k3, o.out_edge]
      · simp [m, flypeInsert, c1, c2, o.out_edge]
    by_cases c1 : d = y₁
    · simp [m, flypeInsert, h₂, c1, k1]
    by_cases c2 : d = D.edge y₁
    · simp [m, flypeInsert, h₂, c2, D.edge_ne, o.out_edge]
    by_cases c3 : d = y₂
    · simp [m, flypeInsert, h₂, c3, h₁, k2, k3]
    by_cases c4 : d = D.edge y₂
    · subst c4
      simp [m, flypeInsert, h₂, c1, c2, D.edge_ne, k4, k5, k6, o.out_edge]
    · simp [m, flypeInsert, h₂, c1, c2, c3, c4, o.out_edge]
  have hm' := D.flypeInsert_label j h₁ _ m hm fun a a' ha' => by
    obtain ⟨rfl, ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ :=
      D.flypeInsert_inr_eq j y₁ y₂ _ ha' <;>
    simp [m, k1, k2, k3, k4, k5, k6, o.out_edge]
  have hc : ∀ i, m (Sum.inl (c, i + 2)) = !m (Sum.inl (c, i)) := fun i => o.out_opp (c, i)
  have hr : ∀ a, m (Sum.inr (a + 2)) = !m (Sum.inr a) := by
    have key : ∀ (b₁ b₂ : Bool) (j a : ZMod 4),
        (if a + 2 = j + 1 then b₁ else if a + 2 = j + 3 then !b₁ else if a + 2 = j then !b₂
          else b₂) = !(if a = j + 1 then b₁ else if a = j + 3 then !b₁ else if a = j then !b₂
          else b₂) := by decide
    exact fun a => key _ _ j a
  obtain ⟨o', ho'⟩ : ∃ o' : D'.Orientation, ∀ d, o'.out (flypeDartEquiv e S d) =
      m (D.flypeStart c d) := by
    refine ⟨⟨fun d' => m (D.flypeStart c ((flypeDartEquiv e S).symm d')), fun d' => ?_,
      fun d' => ?_, fun _ => true⟩,
      fun d => congrArg (fun d => m (D.flypeStart c d)) (Equiv.symm_apply_apply _ d)⟩
    · -- an arc of the flyped diagram leaves exactly one of its two ends
      obtain ⟨d, rfl⟩ := (flypeDartEquiv e S).surjective d'
      rw [show D'.edge (flypeDartEquiv e S d) = flypeDartEquiv e S _ from h.2.1 d,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact D.flypeEdge_label c j h₁ _ m hm' hc d
    · -- a strand of the flyped diagram leaves a crossing opposite to where it arrives
      obtain ⟨⟨x, a⟩, rfl⟩ := (flypeDartEquiv e S).surjective d'
      rw [opp_flypeDartEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      by_cases hx : x = c
      · simpa [flypeStart, opp, hx] using hr a
      · simp only [flypeStart, opp, hx, if_false]
        exact o.out_opp (x, a)
  have agree : ∀ d : D.Dart, d.1 ≠ c → o'.out (flypeDartEquiv e S d) = o.out d := fun d hd => by
    rw [ho']
    simp [flypeStart, hd, m]
  refine ⟨o', agree, fun x => ?_⟩
  by_cases hxc : x = c
  · subst hxc
    have e0 : ∀ i, o'.out (e x, i) = m (Sum.inr i) := fun i => by
      rw [← flypeDartEquiv_of_notMem e ht.1, ho']
      simp [flypeStart]
    have e1 : (m (Sum.inr 0) == m (Sum.inr 1)) = (o.out (x, 0) == o.out (x, 1)) :=
      sign_key (fun i => o.out (x, i)) (fun i => o.out_opp (x, i)) j _ _ (ht.out_eq h₁ o)
    unfold sign
    rw [e0, e0, e1, h.1]
    simp [ht.1]
  · exact h.sign_eq fun i => agree (x, i) hxc

/-- The directions of the arcs that a flype gives come from directions of the diagram.  An
orientation `o'` of the diagram with these arcs gives an orientation `o` of `D` that agrees with
`o'` on all darts but those of the crossing `c`, under the correspondence of the darts; for it
every crossing of `D` has the sign of the crossing that comes from it, the crossing `c` having the
sign of the new crossing. -/
private theorem exists_orientation_symm
    (h : D.IsFlypeResult D' e S (D.flypeEdge c j y₁ y₂ (D.flypeSide c j S y₁)) n)
    (h₁ : y₂ ≠ y₁) (ht : D.IsFlypeTangle c j y₁ y₂ S) (o' : D'.Orientation) :
    ∃ o : D.Orientation, (∀ d : D.Dart, d.1 ≠ c → o'.out (flypeDartEquiv e S d) = o.out d) ∧
      ∀ x, D'.sign o' (e x) = D.sign o x := by
  have he := h.2.1
  generalize hin : D.flypeSide c j S y₁ = inner at he
  have ff := D.flypeInsert_flypeInsert j h₁ inner
  let back : D.Dart ⊕ ZMod 4 → D.Dart := Sum.elim id fun a => (c, a)
  let lab : D.Dart ⊕ ZMod 4 → Bool := fun z => o'.out (flypeDartEquiv e S (back z))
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
  -- the directions of the flyped diagram change along every arc of the flyped diagram
  have hE : ∀ z, (∀ i, z ≠ Sum.inl (c, i)) → lab (D.flypeThrough c j y₁ y₂ inner
      (D.flypeThrough c j y₁ y₂ inner (D.flypeInsert j y₁ y₂ inner z))) = !lab z := by
    intro z hz
    have key := o'.out_edge (flypeDartEquiv e S (back z))
    rw [show D'.edge (flypeDartEquiv e S (back z)) = flypeDartEquiv e S _ from he (back z)] at key
    have e1 : D.flypeEdge c j y₁ y₂ inner (back z) = back (D.flypeThrough c j y₁ y₂ inner
        (D.flypeThrough c j y₁ y₂ inner (D.flypeInsert j y₁ y₂ inner z))) := by
      conv_rhs => rw [← hold z hz]
      rfl
    rw [e1] at key
    exact key
  obtain ⟨m, ma, mb, mc⟩ := exists_label_of_flypeThrough (D.flypeInsert j y₁ y₂ inner)
    (D.flypeThrough c j y₁ y₂ inner) (fun i => Sum.inl (c, i)) j lab
    (fun a b hab => by simpa using hab) ff (D.flypeThrough_inl_self c j y₁ y₂ inner) tn
    (ht.flypeInsert_inl_self inner)
    (fun z hz i => D.flypeThrough_flypeThrough_ne c j h₁ inner hz i) hE
  -- the labels at the new crossing are the directions of the flyped diagram there
  have labr : ∀ a, m (Sum.inr a) = o'.out (e c, a) := by
    intro a
    rw [ma _ (fun i => by simp)]
    exact congrArg o'.out (flypeDartEquiv_of_notMem e ht.1 a)
  have mr : ∀ a, m (Sum.inr (a + 2)) = !m (Sum.inr a) := fun a => by
    rw [labr, labr]
    exact o'.out_opp (e c, a)
  have k : ∀ j : ZMod 4, j + 3 ≠ j + 1 ∧ j + 3 ≠ j ∧ j + 1 ≠ j ∧ j + 2 ≠ j + 3 ∧ j + 2 ≠ j + 1 ∧
      j + 2 ≠ j ∧ j + 3 + 2 = j + 1 ∧ j + 1 + 2 = j + 3 ∧ j + 2 + 2 = j := by decide
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := k j
  have e3 := D.edge_ne y₁
  have e4 := D.edge_ne y₂
  -- an arc of `D` is an arc of the picture with the new crossing, or passes the new crossing
  -- once, or twice when the curve meets one arc twice
  have hsp : ∀ d, D.flypeInsert j y₁ y₂ inner (Sum.inl d) = Sum.inl (D.edge d) ∨
      (∃ a, D.flypeInsert j y₁ y₂ inner (Sum.inl d) = Sum.inr a ∧
        D.flypeInsert j y₁ y₂ inner (Sum.inr (a + 2)) = Sum.inl (D.edge d)) ∨
      ∃ a b, D.flypeInsert j y₁ y₂ inner (Sum.inl d) = Sum.inr a ∧
        D.flypeInsert j y₁ y₂ inner (Sum.inr (a + 2)) = Sum.inr b ∧
        D.flypeInsert j y₁ y₂ inner (Sum.inr (b + 2)) = Sum.inl (D.edge d) := by
    intro d
    by_cases h₂ : y₂ = D.edge y₁
    · subst h₂
      by_cases c1 : d = y₁
      · refine Or.inr (Or.inr ?_)
        cases inner
        · exact ⟨j + 2, j + 3, by simp [flypeInsert, c1], by
            simp [flypeInsert, k9, k6.symm, k3.symm], by
            simp [flypeInsert, c1, k7, k5.symm]⟩
        · exact ⟨j + 3, j + 2, by simp [flypeInsert, c1], by
            simp [flypeInsert, k7, k1.symm, k3], by
            simp [flypeInsert, c1, k9, k2.symm]⟩
      by_cases c2 : d = D.edge y₁
      · refine Or.inr (Or.inr ?_)
        cases inner
        · exact ⟨j + 1, j, by simp [flypeInsert, c2, e3], by
            simp [flypeInsert, k8, k4.symm, k1, k2], by
            simp [flypeInsert, c2, D.edge_edge]⟩
        · exact ⟨j, j + 1, by simp [flypeInsert, c2, e3], by
            simp [flypeInsert, k4, k6, k5], by
            simp [flypeInsert, c2, k8, D.edge_edge]⟩
      · exact Or.inl (by simp [flypeInsert, c1, c2])
    · have e1 : D.edge y₂ ≠ y₁ := fun h => h₂ (by rw [← h, D.edge_edge])
      have e2 : D.edge y₂ ≠ D.edge y₁ :=
        fun h => h₁ (by rw [← D.edge_edge y₂, h, D.edge_edge])
      by_cases c1 : d = y₁
      · exact Or.inr (Or.inl ⟨j + 3, by simp [flypeInsert, c1, h₂], by
          simp [flypeInsert, c1, h₂, k7, k1.symm]⟩)
      by_cases c2 : d = D.edge y₁
      · exact Or.inr (Or.inl ⟨j + 1, by simp [flypeInsert, c2, h₂, e3], by
          simp [flypeInsert, c2, h₂, k8, D.edge_edge]⟩)
      by_cases c3 : d = y₂
      · exact Or.inr (Or.inl ⟨j, by simp [flypeInsert, c3, h₁, h₂], by
          simp [flypeInsert, c3, h₂, k4, k5, k6]⟩)
      by_cases c4 : d = D.edge y₂
      · exact Or.inr (Or.inl ⟨j + 2, by simp [flypeInsert, c4, h₂, e1, e2, e4], by
          simp [flypeInsert, c4, h₂, k9, k2.symm, k3.symm, D.edge_edge]⟩)
      · exact Or.inl (by simp [flypeInsert, c1, c2, c3, c4, h₂])
  have hedge : ∀ d, m (Sum.inl (D.edge d)) = !m (Sum.inl d) := by
    intro d
    rcases hsp d with h1 | ⟨a, h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
    · rw [← h1]
      exact mb _
    · rw [← h2, mb, mr, Bool.not_not, ← h1]
      exact mb _
    · rw [← h3, mb, mr, Bool.not_not, ← h2, mb, mr, Bool.not_not, ← h1]
      exact mb _
  have hopp : ∀ d, m (Sum.inl (D.opp d)) = !m (Sum.inl d) := by
    rintro ⟨x, i⟩
    by_cases hx : x = c
    · subst hx
      exact mc i
    · have n1 : ∀ i' i'', (Sum.inl (x, i') : D.Dart ⊕ ZMod 4) ≠ Sum.inl (c, i'') :=
        fun i' i'' h => hx (by simpa using congrArg (Sum.elim (fun d : D.Dart => d.1) fun _ => c) h)
      show m (Sum.inl (x, i + 2)) = _
      rw [ma _ (n1 _), ma _ (n1 _)]
      exact (congrArg o'.out (opp_flypeDartEquiv e S (x, i))).symm.trans (o'.out_opp _)
  let o : D.Orientation :=
    ⟨fun d => m (Sum.inl d), hedge, hopp, fun _ => true⟩
  have agree : ∀ d : D.Dart, d.1 ≠ c → o'.out (flypeDartEquiv e S d) = o.out d := by
    intro d hd
    have n1 : ∀ i, (Sum.inl d : D.Dart ⊕ ZMod 4) ≠ Sum.inl (c, i) :=
      fun i h => hd (by simpa using congrArg (Sum.elim (fun d : D.Dart => d.1) fun _ => c) h)
    show _ = m (Sum.inl d)
    rw [ma _ n1]
    rfl
  refine ⟨o, agree, fun x => ?_⟩
  by_cases hxc : x = c
  · subst hxc
    -- the directions at the new crossing, from those of the two arcs
    have hmr : ∀ a, m (Sum.inr a) = if a = j + 1 then o.out y₁ else if a = j + 3 then !o.out y₁
        else if a = j then !o.out y₂ else o.out y₂ := by
      have mr' : ∀ a, m (Sum.inr a) = !m (Sum.inr (a + 2)) := fun a => by
        rw [mr, Bool.not_not]
      have oe : o.out y₂ = !o.out y₁ → o.out y₁ = !o.out y₂ := fun h => by
        rw [h, Bool.not_not]
      -- the two darts of the new crossing towards `y₁` and `y₂`
      have hv : (m (Sum.inr (j + 3)) = !o.out y₁ ∧ m (Sum.inr j) = !o.out y₂) ∨
          (o.out y₂ = !o.out y₁ ∧ m (Sum.inr (j + 2)) = !o.out y₁ ∧
            m (Sum.inr (j + 1)) = !o.out y₂) := by
        have b1 := mb (Sum.inl y₁)
        have b2 := mb (Sum.inl y₂)
        by_cases h₂ : y₂ = D.edge y₁
        · have oy : o.out y₂ = !o.out y₁ := by rw [h₂]; exact o.out_edge y₁
          cases inner
          · rw [show D.flypeInsert j y₁ y₂ false (Sum.inl y₁) = Sum.inr (j + 2) by
              simp [flypeInsert, h₂]] at b1
            rw [show D.flypeInsert j y₁ y₂ false (Sum.inl y₂) = Sum.inr (j + 1) by
              simp [flypeInsert, h₂, e3]] at b2
            exact Or.inr ⟨oy, b1, b2⟩
          · rw [show D.flypeInsert j y₁ y₂ true (Sum.inl y₁) = Sum.inr (j + 3) by
              simp [flypeInsert, h₂]] at b1
            rw [show D.flypeInsert j y₁ y₂ true (Sum.inl y₂) = Sum.inr j by
              simp [flypeInsert, h₂, e3]] at b2
            exact Or.inl ⟨b1, b2⟩
        · rw [show D.flypeInsert j y₁ y₂ inner (Sum.inl y₁) = Sum.inr (j + 3) by
            simp [flypeInsert, h₂]] at b1
          rw [show D.flypeInsert j y₁ y₂ inner (Sum.inl y₂) = Sum.inr j by
            simp [flypeInsert, h₁, h₂]] at b2
          exact Or.inl ⟨b1, b2⟩
      have v : m (Sum.inr (j + 3)) = !o.out y₁ ∧ m (Sum.inr (j + 1)) = o.out y₁ ∧
          m (Sum.inr j) = !o.out y₂ ∧ m (Sum.inr (j + 2)) = o.out y₂ := by
        rcases hv with ⟨v3, v0⟩ | ⟨oy, v2, v1⟩
        · refine ⟨v3, ?_, v0, ?_⟩
          · rw [mr' (j + 1), k8, v3, Bool.not_not]
          · rw [mr j, v0, Bool.not_not]
        · refine ⟨?_, ?_, ?_, ?_⟩
          · rw [← k8, mr, v1, oy, Bool.not_not]
          · rw [v1, oy, Bool.not_not]
          · rw [mr' j, v2, oy]
          · rw [v2, oy]
      obtain ⟨v3, v1, v0, v2⟩ := v
      intro a
      have k' : ∀ j a : ZMod 4, a = j + 1 ∨ a = j + 3 ∨ a = j ∨ a = j + 2 := by decide
      rcases k' j a with rfl | rfl | rfl | rfl
      · rw [if_pos rfl, v1]
      · rw [if_neg k1, if_pos rfl, v3]
      · rw [if_neg k3.symm, if_neg k2.symm, if_pos rfl, v0]
      · rw [if_neg k5, if_neg k4, if_neg k6, v2]
    have e6 : (m (Sum.inr 0) == m (Sum.inr 1)) = (o.out (x, 0) == o.out (x, 1)) := by
      rw [hmr, hmr]
      exact sign_key (fun i => o.out (x, i)) (fun i => o.out_opp (x, i)) j _ _ (ht.out_eq h₁ o)
    unfold sign
    rw [← labr, ← labr, e6, h.1]
    simp [ht.1]
  · exact h.sign_eq fun i => agree (x, i) hxc

/-- **A flype keeps the signs of the crossings.**  An orientation `o` of a diagram gives an
orientation `o'` of its flype that agrees with `o` on all darts but those of the crossing `c`,
under the correspondence of the darts; for it every crossing of the flyped diagram has the sign
of the crossing of `D` it comes from, the new crossing having the sign of `c`. -/
theorem IsFlypeVia.exists_orientation (h : D.IsFlypeVia D' e c j y₁ y₂ S) (o : D.Orientation) :
    ∃ o' : D'.Orientation, (∀ d : D.Dart, d.1 ≠ c → o'.out (flypeDartEquiv e S d) = o.out d) ∧
      ∀ x, D'.sign o' (e x) = D.sign o x :=
  PD.exists_orientation h.2.2 h.1.1 h.2.1 o

/-- **The directions of a flyped diagram come from directions of the diagram.**  An orientation
`o'` of the flype of a diagram `D` gives an orientation `o` of `D` that agrees with `o'` on all
darts but those of the crossing `c`, under the correspondence of the darts; for it every crossing
of `D` has the sign of the crossing of the flyped diagram that comes from it, the crossing `c`
having the sign of the new crossing. -/
theorem IsFlypeVia.exists_orientation_symm (h : D.IsFlypeVia D' e c j y₁ y₂ S)
    (o' : D'.Orientation) :
    ∃ o : D.Orientation, (∀ d : D.Dart, d.1 ≠ c → o'.out (flypeDartEquiv e S d) = o.out d) ∧
      ∀ x, D'.sign o' (e x) = D.sign o x :=
  PD.exists_orientation_symm h.2.2 h.1.1 h.2.1 o'

/-- A flype along a curve that crosses another piece keeps the signs of the crossings. -/
theorem IsFlypeAcross.exists_orientation (h : D.IsFlypeAcross D' e c j y₁ y₂ S)
    (o : D.Orientation) :
    ∃ o' : D'.Orientation, (∀ d : D.Dart, d.1 ≠ c → o'.out (flypeDartEquiv e S d) = o.out d) ∧
      ∀ x, D'.sign o' (e x) = D.sign o x :=
  PD.exists_orientation h.2.2 h.1.1 h.2.1 o

/-- The directions of a diagram that arises by a flype along a curve across another piece come from
directions of the diagram. -/
theorem IsFlypeAcross.exists_orientation_symm (h : D.IsFlypeAcross D' e c j y₁ y₂ S)
    (o' : D'.Orientation) :
    ∃ o : D.Orientation, (∀ d : D.Dart, d.1 ≠ c → o'.out (flypeDartEquiv e S d) = o.out d) ∧
      ∀ x, D'.sign o' (e x) = D.sign o x :=
  PD.exists_orientation_symm h.2.2 h.1.1 h.2.1 o'

/-- When no arc leads from the side of the second tangle to the other side, one of the two strands
at `c` on the side of the second tangle points out of the tangle and the other one into it. -/
private theorem out_ne_of_closed (hc : c ∉ S)
    (hS : ∀ d, D.flypeSide c j S (D.edge d) = D.flypeSide c j S d) (o : D.Orientation) :
    o.out (c, j + 1) ≠ o.out (c, j + 2) := by
  have ht : D.IsFlypeTangle c j (c, j) (D.edge (c, j)) S :=
    ⟨hc, fun d _ _ _ _ => hS d, by rw [if_pos rfl]; exact hS _⟩
  have h := ht.out_eq (D.edge_ne _) o
  rw [o.out_edge] at h
  intro h'
  rw [h'] at h
  simp at h

/-- A flype along a curve that crosses a component without crossings keeps the signs of the
crossings. -/
theorem IsFlypeAcrossLoop.exists_orientation (h : D.IsFlypeAcrossLoop D' e c j S)
    (o : D.Orientation) :
    ∃ o' : D'.Orientation, (∀ d : D.Dart, o'.out (flypeDartEquiv e S d) = o.out d) ∧
      ∀ x, D'.sign o' (e x) = D.sign o x := by
  obtain ⟨-, ⟨hc, hS⟩, hr⟩ := h
  have key : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 2) = !f i) → ∀ j, f (j + 1) ≠ f (j + 2) →
      ∀ i, f (2 * j + 3 - i) = !f i := by decide
  have hloop := key (fun i => o.out (c, i)) (fun i => o.out_opp (c, i)) j (out_ne_of_closed hc hS o)
  have hpass : ∀ d, o.out (D.goStraight c d) = o.out d := fun d => by
    unfold goStraight
    split_ifs
    · rw [o.out_edge, o.out_opp, Bool.not_not]
    · rfl
  obtain ⟨o', ho'⟩ : ∃ o' : D'.Orientation, ∀ d, o'.out (flypeDartEquiv e S d) = o.out d := by
    refine ⟨⟨fun d' => o.out ((flypeDartEquiv e S).symm d'), fun d' => ?_, fun d' => ?_,
      fun _ => true⟩, fun d => congrArg o.out (Equiv.symm_apply_apply _ d)⟩
    · obtain ⟨d, rfl⟩ := (flypeDartEquiv e S).surjective d'
      rw [show D'.edge (flypeDartEquiv e S d) = flypeDartEquiv e S _ from hr.2.1 d,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      by_cases hd : d.1 = c
      · rw [flypeEdgeLoop, if_pos hd, hloop]
        exact congrArg (fun d => !o.out d) (Prod.ext hd.symm rfl)
      · rw [D.flypeEdgeLoop_of_ne j hd, hpass, hpass, o.out_edge]
    · obtain ⟨d, rfl⟩ := (flypeDartEquiv e S).surjective d'
      rw [opp_flypeDartEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply, o.out_opp]
  exact ⟨o', ho', fun x => hr.sign_eq fun i => ho' (x, i)⟩

/-- The directions of a diagram that arises by a flype along a curve across a component without
crossings come from directions of the diagram. -/
theorem IsFlypeAcrossLoop.exists_orientation_symm (h : D.IsFlypeAcrossLoop D' e c j S)
    (o' : D'.Orientation) :
    ∃ o : D.Orientation, (∀ d : D.Dart, d.1 ≠ c → o'.out (flypeDartEquiv e S d) = o.out d) ∧
      ∀ x, D'.sign o' (e x) = D.sign o x := by
  obtain ⟨-, ⟨hc, hS⟩, hr⟩ := h
  have hn : ∀ z : D.Dart, (∀ i, z ≠ (c, i)) → z.1 ≠ c := fun z hz h => hz z.2 (Prod.ext h rfl)
  have he : ∀ d, o'.out (flypeDartEquiv e S (D.flypeEdgeLoop c j d)) =
      !o'.out (flypeDartEquiv e S d) := fun d => by
    rw [← o'.out_edge]
    exact congrArg o'.out (hr.2.1 d).symm
  obtain ⟨m, ma, mb, mc⟩ := exists_label_of_flypeThrough D.edge (D.goStraight c)
    (fun i => (c, i)) j (fun d => o'.out (flypeDartEquiv e S d)) (fun a b h => by simpa using h)
    D.edge_edge (fun i => if_pos rfl) (fun z hz => if_neg (hn z hz))
    (fun a b hab => eq_of_flypeSide_eq hc (fun h => D.edge_ne (c, a) (by rw [hab, h]))
      (by rw [← hab]; exact hS (c, a)))
    (fun z hz i h => D.fst_goStraight_goStraight_edge_ne (hn z hz) (congrArg Prod.fst h))
    fun z hz => by
      have := he z
      rwa [D.flypeEdgeLoop_of_ne j (hn z hz)] at this
  have agree : ∀ d : D.Dart, d.1 ≠ c → o'.out (flypeDartEquiv e S d) = m d := fun d hd =>
    (ma d fun i h => hd (congrArg Prod.fst h)).symm
  let o : D.Orientation := ⟨m, mb, fun d => by
    by_cases hd : d.1 = c
    · obtain ⟨x, i⟩ := d
      obtain rfl : x = c := hd
      exact mc i
    · rw [← agree d hd, ← agree (D.opp d) hd, ← opp_flypeDartEquiv, o'.out_opp], fun _ => true⟩
  refine ⟨o, agree, fun x => ?_⟩
  by_cases hxc : x = c
  · subst hxc
    have key : ∀ f g : ZMod 4 → Bool, (∀ i, f (i + 2) = !f i) → (∀ i, g (i + 2) = !g i) →
        ∀ j, f (j + 2) = !f (j + 1) → g (j + 1) ≠ g (j + 2) → (f 0 == f 1) = (g 0 == g 1) := by
      decide
    have h1 := he (x, j + 1)
    rw [flypeEdgeLoop, if_pos rfl, show 2 * j + 3 - (j + 1) = j + 2 by ring,
      flypeDartEquiv_of_notMem e hc, flypeDartEquiv_of_notMem e hc] at h1
    unfold sign
    rw [key (fun i => o'.out (e x, i)) (fun i => o.out (x, i)) (fun i => o'.out_opp (e x, i))
      (fun i => o.out_opp (x, i)) j h1 (out_ne_of_closed hc hS o), hr.1]
    simp [hc]
  · exact hr.sign_eq fun i => agree (x, i) hxc

end

end PD

end Diagram
