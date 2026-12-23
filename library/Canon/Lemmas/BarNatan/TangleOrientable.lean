/-
Every tangle diagram can be oriented.
-/
import Canon.BarNatan.OrientedTangleDiagram
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Every tangle diagram can be oriented

The strands of a tangle diagram can be directed: there is an oriented tangle diagram, with some
string of in and out symbols at its ends, whose diagram without directions is the given one.

Directing the strands amounts to choosing a value `start x` at every marked point `x` that
changes along every arc and across every crossing.  The arcs and the passages through the
crossings are two involutions of the marked points; the second one is not defined at the ends,
and is completed by taking two copies of the diagram and passing from one copy to the other at
the ends.  For two involutions without fixed points such a choice exists: the composite of the
two involutions runs along the strands, and a strand run through in its two directions gives two
different cycles of the composite.

## Main results

* `BarNatan.exists_alternating_of_involutive`: for two involutions without fixed points of a
  finite set there is a function to the booleans that changes under both.
* `BarNatan.TangleDiagram.exists_start`: the strands of a tangle diagram can be directed.
* `BarNatan.TangleDiagram.exists_oriented`: every tangle diagram is the diagram without
  directions of an oriented tangle diagram.
-/

namespace BarNatan

/-- For two involutions without fixed points of a finite set there is a function to the booleans
that changes under both of them. -/
theorem exists_alternating_of_involutive {Y : Type*} [Finite Y] {a b : Y → Y}
    (ha : Function.Involutive a) (hb : Function.Involutive b) (ha' : ∀ y, a y ≠ y)
    (hb' : ∀ y, b y ≠ y) : ∃ f : Y → Bool, ∀ y, f (a y) = !f y ∧ f (b y) = !f y := by
  classical
  let α : Equiv.Perm Y := ha.toPerm a
  let β : Equiv.Perm Y := hb.toPerm b
  let τ : Equiv.Perm Y := β * α
  have hα : α⁻¹ = α := by
    ext y
    exact (Equiv.symm_apply_eq α).2 (ha y).symm
  have hβ : β⁻¹ = β := by
    ext y
    exact (Equiv.symm_apply_eq β).2 (hb y).symm
  have hτ : ∀ y, τ y = b (a y) := fun y => rfl
  have hconj : ∀ (i : ℤ) (y : Y), a ((τ ^ i) y) = (τ ^ (-i)) (a y) := by
    intro i y
    have hαα : α * α = 1 := by
      ext z
      exact ha z
    have h1 : α * τ * α⁻¹ = τ⁻¹ := by
      change α * (β * α) * α⁻¹ = (β * α)⁻¹
      rw [mul_inv_rev, hα, hβ, mul_assoc, mul_assoc, hαα, mul_one]
    have h2 : α * τ ^ i * α⁻¹ = τ ^ (-i) := by
      rw [← conj_zpow, h1, inv_zpow']
    have h3 := congrArg (fun σ : Equiv.Perm Y => σ (a y)) h2
    simp only [Equiv.Perm.mul_apply] at h3
    rw [hα] at h3
    change a ((τ ^ i) (a (a y))) = _ at h3
    rwa [ha y] at h3
  have hkey : ∀ y, ¬ τ.SameCycle y (a y) := by
    rintro y ⟨i, hi⟩
    rcases Int.even_or_odd' i with ⟨j, rfl | rfl⟩
    · refine ha' ((τ ^ j) y) ?_
      rw [hconj, ← hi, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      ring
    · refine hb' (a ((τ ^ j) y)) ?_
      have e1 : a ((τ ^ j) y) = (τ ^ (j + 1)) y := by
        rw [hconj, ← hi, ← Equiv.Perm.mul_apply, ← zpow_add]
        congr 2
        ring
      have e2 : b (a ((τ ^ j) y)) = (τ ^ (j + 1)) y := by
        rw [← hτ, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm]
      rw [e2, e1]
  let m : Y → Y := fun y => Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid τ) y)
  have hm : ∀ y, τ.SameCycle (m y) y := fun y =>
    Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid τ) y
  have hm' : ∀ y z, τ.SameCycle y z → m y = m z := fun y z h =>
    congrArg Quotient.out (Quotient.sound (s := Equiv.Perm.SameCycle.setoid τ) h)
  have hne : ∀ y, m y ≠ m (a y) := fun y h =>
    hkey y (((hm y).symm.trans (h ▸ Equiv.Perm.SameCycle.refl τ _)).trans (hm (a y)))
  let e := Finite.equivFin Y
  have hne' : ∀ y, e (m y) ≠ e (m (a y)) := fun y h => hne y (e.injective h)
  refine ⟨fun y => decide (e (m y) < e (m (a y))), fun y => ⟨?_, ?_⟩⟩
  · change decide (e (m (a y)) < e (m (a (a y)))) = !decide (e (m y) < e (m (a y)))
    rw [ha y]
    rcases lt_or_gt_of_ne (hne' y) with h | h
    · simp [h, h.le]
    · simp [h, h.le]
  · change decide (e (m (b y)) < e (m (a (b y)))) = !decide (e (m y) < e (m (a y)))
    have h1 : m (b y) = m (a y) :=
      (hm' _ _ ⟨1, by rw [zpow_one, hτ, ha y]⟩).symm
    have h2 : m (a (b y)) = m y := hm' _ _ ⟨1, by rw [zpow_one, hτ, ha (b y), hb y]⟩
    rw [h1, h2]
    rcases lt_or_gt_of_ne (hne' y) with h | h
    · simp [h, h.le]
    · simp [h, h.le]

namespace TangleDiagram

variable {k : ℕ}

/-- The strands of a tangle diagram can be directed: there is a choice, at every marked point, of
whether the strand is directed away from it, that changes along every arc and across every
crossing. -/
theorem exists_start (T : TangleDiagram k) :
    ∃ start : ArcEnd (Fin T.numCrossings) (fun _ => 4) k → Bool,
      (∀ x, start (T.arcs.pair x) = !start x) ∧
      ∀ (c : Fin T.numCrossings) (p : Fin 4),
        start (Sum.inr ⟨c, p + 2⟩) = !start (Sum.inr ⟨c, p⟩) := by
  let a : ArcEnd (Fin T.numCrossings) (fun _ => 4) k × Bool →
      ArcEnd (Fin T.numCrossings) (fun _ => 4) k × Bool := fun y => (T.arcs.pair y.1, y.2)
  let b : ArcEnd (Fin T.numCrossings) (fun _ => 4) k × Bool →
      ArcEnd (Fin T.numCrossings) (fun _ => 4) k × Bool := fun y =>
    Sum.elim (fun q => (Sum.inl q, !y.2)) (fun d => (Sum.inr ⟨d.1, d.2 + 2⟩, y.2)) y.1
  have h4 : ∀ p : Fin 4, p + 2 + 2 = p ∧ p + 2 ≠ p := by decide
  have ha : Function.Involutive a := fun y => Prod.ext (T.arcs.pair_pair y.1) rfl
  have hb : Function.Involutive b := by
    rintro ⟨q | ⟨c, p⟩, i⟩
    · exact Prod.ext rfl (Bool.not_not i)
    · exact Prod.ext (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (h4 p).1))) rfl
  have ha' : ∀ y, a y ≠ y := fun y h => T.arcs.pair_ne y.1 (congrArg Prod.fst h)
  have hb' : ∀ y, b y ≠ y := by
    rintro ⟨q | ⟨c, p⟩, i⟩ h
    · exact Bool.not_ne_self i (congrArg Prod.snd h)
    · exact (h4 p).2 (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (congrArg Prod.fst h))).2)
  obtain ⟨f, hf⟩ := exists_alternating_of_involutive ha hb ha' hb'
  exact ⟨fun x => f (x, false), fun x => (hf (x, false)).1,
    fun c p => (hf (Sum.inr ⟨c, p⟩, false)).2⟩

/-- Every tangle diagram is the diagram without directions of an oriented tangle diagram, whose
ends are incoming or outgoing as some string of in and out symbols says. -/
theorem exists_oriented (T : TangleDiagram k) :
    ∃ (s : List Bool) (hs : s.length = k) (U : OrientedTangleDiagram s),
      hs ▸ U.toTangleDiagram = T := by
  obtain ⟨start, h1, h2⟩ := T.exists_start
  obtain ⟨s, hs, hget⟩ : ∃ (s : List Bool) (hs : s.length = k),
      ∀ q : Fin s.length, s.get q = start (Sum.inl (Fin.cast hs q)) :=
    ⟨List.ofFn fun q => start (Sum.inl q), List.length_ofFn, fun q => List.get_ofFn _ q⟩
  subst hs
  exact ⟨s, rfl,
    { toTangleDiagram := T
      start := start
      start_pair := h1
      start_opp := h2
      start_outer := fun q => (hget q).symm
      left := fun l => (Quot.out (T.sides l)).1
      left_mem := fun l => Sym2.out_fst_mem _ }, rfl⟩

end TangleDiagram

end BarNatan
