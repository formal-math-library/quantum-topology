/-
The elementary string interactions with some of their strands run through backwards.
-/
import Canon.BarNatan.MovieEntry
import Canon.Lemmas.BarNatan.Flip.StepColour
import Canon.Lemmas.BarNatan.ReidemeisterOne
import Canon.Lemmas.BarNatan.ReidemeisterTwo
import Canon.Lemmas.BarNatan.TriangleNumNegative
import Mathlib.Data.Sym.Sym2

/-!
# Elementary string interactions with other directions

Every elementary string interaction with some of its strands run through backwards is again one
of its kind, with the same entries, and it changes the numbers of negative crossings alike on
both sides.  Colours that respect the relations of a step agree at the ends of its disk, whatever
the interaction.

## Main results

* `BarNatan.LocalStep.exists_flip`: the interaction with strands run backwards.
* `BarNatan.ColoursRespect.hole_eq`: the colours agree at the ends of the disk.
-/

namespace BarNatan

open ArcDiagram

/-- Directions of a tangle diagram all of whose strands leave the disk are known by those at the
ends. -/
theorem start_eq_of_leadsTo {k : ℕ} (T : TangleDiagram k)
    {g g' : ArcEnd (Fin T.numCrossings) (fun _ => 4) k → Bool}
    (hg : ∀ x, g (T.arcs.pair x) = !g x)
    (hgo : ∀ c p, g (Sum.inr ⟨c, p + 2⟩) = !g (Sum.inr ⟨c, p⟩))
    (hg' : ∀ x, g' (T.arcs.pair x) = !g' x)
    (hgo' : ∀ c p, g' (Sum.inr ⟨c, p + 2⟩) = !g' (Sum.inr ⟨c, p⟩))
    (hlead : ∀ x, ∃ q, T.LeadsTo x q) (he : ∀ q, g (Sum.inl q) = g' (Sum.inl q)) : g = g' := by
  funext x
  obtain ⟨q, hq⟩ := hlead x
  have key := hq.apply_eq (h := fun x => g x == g' x)
    (fun x => by rw [hg, hg']; cases g x <;> cases g' x <;> rfl)
    (fun c p => by
      rw [hgo, hgo']
      cases g (Sum.inr ⟨c, p⟩) <;> cases g' (Sum.inr ⟨c, p⟩) <;> rfl)
  simp only [he, BEq.rfl] at key
  exact beq_iff_eq.1 key.symm

/-- A colour of the ends that is constant along the strands, on both sides of an interaction. -/
def LocalStep.IsEndColour {s₀ : List Bool} {L L' : OrientedTangleDiagram s₀} (_ : LocalStep L L')
    (c : Fin s₀.length → Bool) : Prop :=
  (∀ p q, L.toTangleDiagram.LeadsTo (Sum.inl p) q → c p = c q) ∧
    ∀ p q, L'.toTangleDiagram.LeadsTo (Sum.inl p) q → c p = c q

/-- An elementary string interaction with the strands of colour `true` run through backwards is
one of the same kind, with the same diagrams and entries, and the numbers of negative crossings
of its two sides change alike. -/
theorem LocalStep.exists_flip {s₀ : List Bool} {L L' : OrientedTangleDiagram s₀}
    (σ : LocalStep L L') (c : Fin s₀.length → Bool) (hc : σ.IsEndColour c)
    (cl : Fin L.arcs.loops → Bool) (cl' : Fin L'.arcs.loops → Bool) :
    ∃ (s₁ : List Bool) (hs : s₁.length = s₀.length) (L₁ L₁' : OrientedTangleDiagram s₁)
      (σ₁ : LocalStep L₁ L₁'),
      σ₁.kind = σ.kind ∧
      HEq L₁.toTangleDiagram L.toTangleDiagram ∧ HEq L₁'.toTangleDiagram L'.toTangleDiagram ∧
      HEq σ₁.entry σ.entry ∧
      (∀ p, s₁.get p = (s₀.get (Fin.cast hs p) != c (Fin.cast hs p))) ∧
      HEq L₁.left (fun l => if cl l then Sym2.Mem.other' (L.left_mem l) else L.left l) ∧
      HEq L₁'.left (fun l => if cl' l then Sym2.Mem.other' (L'.left_mem l) else L'.left l) ∧
      L₁.numNegative + L'.numNegative = L₁'.numNegative + L.numNegative := by
  have h0 : ∀ {α : Type} (f g : Fin 0 → α), HEq f g := fun f g => heq_of_eq (funext (·.elim0))
  cases σ with
  | r1 b a =>
    have e : c 0 = c 1 := hc.2 0 1 rfl
    refine ⟨_, ?_, _, _, LocalStep.r1 b (a != c 0), ?_⟩
    · rfl
    refine ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, ?_, h0 _ _, h0 _ _, ?_⟩
    · intro p
      refine Fin.cases rfl (fun i => ?_) p
      fin_cases i
      change (!(a != c 0)) = ((!a) != c 1)
      rw [← e]
      cases a <;> cases c 0 <;> rfl
    · rw [OrientedTangleDiagram.numNegative_of_kink b (OrientedTangleDiagram.kink b (a != c 0)) rfl,
        OrientedTangleDiagram.numNegative_of_kink b (OrientedTangleDiagram.kink b a) rfl,
        OrientedTangleDiagram.numNegative_eq_zero _ rfl,
        OrientedTangleDiagram.numNegative_eq_zero _ rfl]
      omega
  | r1Inv b a =>
    have e : c 0 = c 1 := hc.1 0 1 rfl
    refine ⟨_, ?_, _, _, LocalStep.r1Inv b (a != c 0), ?_⟩
    · rfl
    refine ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, ?_, h0 _ _, h0 _ _, ?_⟩
    · intro p
      refine Fin.cases rfl (fun i => ?_) p
      fin_cases i
      change (!(a != c 0)) = ((!a) != c 1)
      rw [← e]
      cases a <;> cases c 0 <;> rfl
    · rw [OrientedTangleDiagram.numNegative_of_kink b (OrientedTangleDiagram.kink b (a != c 0)) rfl,
        OrientedTangleDiagram.numNegative_of_kink b (OrientedTangleDiagram.kink b a) rfl,
        OrientedTangleDiagram.numNegative_eq_zero _ rfl,
        OrientedTangleDiagram.numNegative_eq_zero _ rfl]
      omega
  | r2 a b =>
    have e : c 0 = c 3 := hc.2 0 3 rfl
    have e' : c 1 = c 2 := hc.2 1 2 rfl
    refine ⟨_, ?_, _, _, LocalStep.r2 (a != c 0) (b != c 1), ?_⟩
    · rfl
    refine ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, ?_, h0 _ _, h0 _ _, ?_⟩
    · intro p
      fin_cases p
      · rfl
      · rfl
      · change (!(b != c 1)) = ((!b) != c 2)
        rw [← e']
        cases b <;> cases c 1 <;> rfl
      · change (!(a != c 0)) = ((!a) != c 3)
        rw [← e]
        cases a <;> cases c 0 <;> rfl
    · rw [OrientedTangleDiagram.numNegative_of_bigon
        (OrientedTangleDiagram.bigon (a != c 0) (b != c 1)) rfl,
        OrientedTangleDiagram.numNegative_of_bigon (OrientedTangleDiagram.bigon a b) rfl,
        OrientedTangleDiagram.numNegative_eq_zero _ rfl,
        OrientedTangleDiagram.numNegative_eq_zero _ rfl]
  | r2Inv a b =>
    have e : c 0 = c 3 := hc.1 0 3 rfl
    have e' : c 1 = c 2 := hc.1 1 2 rfl
    refine ⟨_, ?_, _, _, LocalStep.r2Inv (a != c 0) (b != c 1), ?_⟩
    · rfl
    refine ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, ?_, h0 _ _, h0 _ _, ?_⟩
    · intro p
      fin_cases p
      · rfl
      · rfl
      · change (!(b != c 1)) = ((!b) != c 2)
        rw [← e']
        cases b <;> cases c 1 <;> rfl
      · change (!(a != c 0)) = ((!a) != c 3)
        rw [← e]
        cases a <;> cases c 0 <;> rfl
    · rw [OrientedTangleDiagram.numNegative_of_bigon
        (OrientedTangleDiagram.bigon (a != c 0) (b != c 1)) rfl,
        OrientedTangleDiagram.numNegative_of_bigon (OrientedTangleDiagram.bigon a b) rfl,
        OrientedTangleDiagram.numNegative_eq_zero _ rfl,
        OrientedTangleDiagram.numNegative_eq_zero _ rfl]
  | r3 h a b d =>
    have hp : ∀ i : Fin 3, (TangleDiagram.triangle 1).LeadsTo (Sum.inl (Fin.castAdd 3 i))
        (Fin.natAdd 3 i) := by decide +kernel
    have e : c 0 = c 3 := hc.1 0 3 (hp 0)
    have e₁ : c 1 = c 4 := hc.1 1 4 (hp 1)
    have e₂ : c 2 = c 5 := hc.1 2 5 (hp 2)
    refine ⟨_, ?_, _, _, LocalStep.r3 h (a != c 0) (b != c 1) (d != c 2), ?_⟩
    · rfl
    refine ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, ?_, h0 _ _, h0 _ _, ?_⟩
    · intro p
      fin_cases p
      · rfl
      · rfl
      · rfl
      · change (!(a != c 0)) = ((!a) != c 3)
        rw [← e]
        cases a <;> cases c 0 <;> rfl
      · change (!(b != c 1)) = ((!b) != c 4)
        rw [← e₁]
        cases b <;> cases c 1 <;> rfl
      · change (!(d != c 2)) = ((!d) != c 5)
        rw [← e₂]
        cases d <;> cases c 2 <;> rfl
    · rw [OrientedTangleDiagram.numNegative_triangle_eq h
          (OrientedTangleDiagram.triangle h (a != c 0) (b != c 1) (d != c 2))
          (OrientedTangleDiagram.triangle' h (a != c 0) (b != c 1) (d != c 2)) rfl rfl,
        OrientedTangleDiagram.numNegative_triangle_eq h (OrientedTangleDiagram.triangle h a b d)
          (OrientedTangleDiagram.triangle' h a b d) rfl rfl]
  | r3Inv h a b d =>
    have hp : ∀ i : Fin 3, (TangleDiagram.triangle 1).LeadsTo (Sum.inl (Fin.castAdd 3 i))
        (Fin.natAdd 3 i) := by decide +kernel
    have e : c 0 = c 3 := hc.2 0 3 (hp 0)
    have e₁ : c 1 = c 4 := hc.2 1 4 (hp 1)
    have e₂ : c 2 = c 5 := hc.2 2 5 (hp 2)
    refine ⟨_, ?_, _, _, LocalStep.r3Inv h (a != c 0) (b != c 1) (d != c 2), ?_⟩
    · rfl
    refine ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, ?_, h0 _ _, h0 _ _, ?_⟩
    · intro p
      fin_cases p
      · rfl
      · rfl
      · rfl
      · change (!(a != c 0)) = ((!a) != c 3)
        rw [← e]
        cases a <;> cases c 0 <;> rfl
      · change (!(b != c 1)) = ((!b) != c 4)
        rw [← e₁]
        cases b <;> cases c 1 <;> rfl
      · change (!(d != c 2)) = ((!d) != c 5)
        rw [← e₂]
        cases d <;> cases c 2 <;> rfl
    · rw [← OrientedTangleDiagram.numNegative_triangle_eq h
          (OrientedTangleDiagram.triangle h (a != c 0) (b != c 1) (d != c 2))
          (OrientedTangleDiagram.triangle' h (a != c 0) (b != c 1) (d != c 2)) rfl rfl,
        OrientedTangleDiagram.numNegative_triangle_eq h (OrientedTangleDiagram.triangle h a b d)
          (OrientedTangleDiagram.triangle' h a b d) rfl rfl]
  | birth b =>
    refine ⟨_, ?_, _, _, LocalStep.birth (b != cl' ⟨0, Nat.zero_lt_one⟩), ?_⟩
    · rfl
    refine ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, fun p => p.elim0, h0 _ _, ?_, rfl⟩
    apply heq_of_eq
    obtain ⟨q, rfl⟩ : ∃ q, cl' = fun _ => q := ⟨cl' ⟨0, Nat.zero_lt_one⟩, funext fun l =>
      congrArg cl' (Fin.ext (by
        have h1 : (l : ℕ) < 1 := l.isLt
        exact Nat.lt_one_iff.1 h1))⟩
    refine funext fun l => ?_
    obtain rfl : l = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
      have h1 : (l : ℕ) < 1 := l.isLt
      exact Nat.lt_one_iff.1 h1)
    cases b <;> cases q <;> rfl
  | death b =>
    refine ⟨_, ?_, _, _, LocalStep.death (b != cl ⟨0, Nat.zero_lt_one⟩), ?_⟩
    · rfl
    refine ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, fun p => p.elim0, ?_, h0 _ _, rfl⟩
    apply heq_of_eq
    obtain ⟨q, rfl⟩ : ∃ q, cl = fun _ => q := ⟨cl ⟨0, Nat.zero_lt_one⟩, funext fun l =>
      congrArg cl (Fin.ext (by
        have h1 : (l : ℕ) < 1 := l.isLt
        exact Nat.lt_one_iff.1 h1))⟩
    refine funext fun l => ?_
    obtain rfl : l = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
      have h1 : (l : ℕ) < 1 := l.isLt
      exact Nat.lt_one_iff.1 h1)
    cases b <;> cases q <;> rfl
  | saddle a =>
    have e : c 0 = c 3 := hc.1 0 3 rfl
    have e' : c 1 = c 2 := hc.1 1 2 rfl
    have e'' : c 0 = c 1 := hc.2 0 1 rfl
    refine ⟨_, ?_, _, _, LocalStep.saddle (a != c 0), ?_⟩
    · rfl
    refine ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, ?_, h0 _ _, h0 _ _, ?_⟩
    swap
    · rw [OrientedTangleDiagram.numNegative_eq_zero _ rfl,
        OrientedTangleDiagram.numNegative_eq_zero _ rfl,
        OrientedTangleDiagram.numNegative_eq_zero _ rfl,
        OrientedTangleDiagram.numNegative_eq_zero _ rfl]
    intro p
    fin_cases p
    · rfl
    · change (!(a != c 0)) = ((!a) != c 1)
      rw [← e'']
      cases a <;> cases c 0 <;> rfl
    · change (a != c 0) = (a != c 2)
      rw [← e', ← e'']
    · change (!(a != c 0)) = ((!a) != c 3)
      rw [← e]
      cases a <;> cases c 0 <;> rfl

/-- In an elementary string interaction every marked point lies on a strand to the boundary. -/
theorem LocalStep.exists_leadsTo {s₀ : List Bool} {L L' : OrientedTangleDiagram s₀}
    (σ : LocalStep L L') :
    (∀ x, ∃ q, L.toTangleDiagram.LeadsTo x q) ∧ ∀ x, ∃ q, L'.toTangleDiagram.LeadsTo x q := by
  have hk : ∀ b, (∀ x, ∃ q, (TangleDiagram.kink b).LeadsTo x q) := by
    intro b
    have h1 : ∀ x, ∃ q, (TangleDiagram.kink false).LeadsTo x q := by decide +kernel
    cases b <;> exact h1
  have hs : ∀ x, ∃ q, TangleDiagram.strand.LeadsTo x q := by decide +kernel
  have hb : ∀ x, ∃ q, TangleDiagram.bigon.LeadsTo x q := by decide +kernel
  have hp : ∀ x, ∃ q, TangleDiagram.parallel.LeadsTo x q := by decide +kernel
  have ht : ∀ x, ∃ q, TangleDiagram.turnback.LeadsTo x q := by decide +kernel
  have hr : ∀ h, (∀ x, ∃ q, (TangleDiagram.triangle h).LeadsTo x q) ∧
      ∀ x, ∃ q, (TangleDiagram.triangle' h).LeadsTo x q := by
    intro h
    have h1 : (∀ x, ∃ q, (TangleDiagram.triangle 1).LeadsTo x q) ∧
        ∀ x, ∃ q, (TangleDiagram.triangle' 1).LeadsTo x q := by decide +kernel
    exact h1
  have hc : ∀ {n} {ccw : Fin n → Bool}, ∀ x, ∃ q,
      (OrientedTangleDiagram.circles n ccw).toTangleDiagram.LeadsTo x q := by
    rintro n ccw (q | y)
    · exact q.elim0
    · exact y.1.elim0
  cases σ with
  | r1 b a => exact ⟨hk b, hs⟩
  | r1Inv b a => exact ⟨hs, hk b⟩
  | r2 a b => exact ⟨hb, hp⟩
  | r2Inv a b => exact ⟨hp, hb⟩
  | r3 h a b c => exact hr h
  | r3Inv h a b c => exact (hr h).symm
  | birth b => exact ⟨hc, hc⟩
  | death b => exact ⟨hc, hc⟩
  | saddle a => exact ⟨hp, ht⟩

/-- Directions on a tangle diagram that agree with those of a record of it at the ends are its. -/
theorem heq_start {s₁ : List Bool} (L₁ : OrientedTangleDiagram s₁) {k : ℕ}
    (hs : s₁.length = k) {T : TangleDiagram k} (h : HEq L₁.toTangleDiagram T)
    {g : ArcEnd (Fin T.numCrossings) (fun _ => 4) k → Bool}
    (hg : ∀ x, g (T.arcs.pair x) = !g x)
    (hgo : ∀ c p, g (Sum.inr ⟨c, p + 2⟩) = !g (Sum.inr ⟨c, p⟩))
    (hlead : ∀ x, ∃ q, T.LeadsTo x q)
    (he : ∀ q, g (Sum.inl (Fin.cast hs q)) = s₁.get q) : HEq g L₁.start := by
  subst hs
  obtain rfl := eq_of_heq h
  exact heq_of_eq (start_eq_of_leadsTo _ hg hgo L₁.start_pair L₁.start_opp hlead
    fun q => (he q).trans (L₁.start_outer q).symm)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
    ([] : List Bool).length}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {ν : Fin (Fintype.card (D.SubstLoop fun i => (pieces L T i).arcs)) ≃
    D.SubstLoop fun i => (pieces L T i).arcs}
  {ν' : Fin (Fintype.card (D.SubstLoop fun i => (pieces L' T i).arcs)) ≃
    D.SubstLoop fun i => (pieces L' T i).arcs}
  {point : ArcEnd (Fin (∑ i, (pieces L T i).numCrossings)) (fun _ => 4) 0 → Bool}
  {loop : Fin (D.subst fun i => (pieces L T i).arcs).loops → Bool}
  {point' : ArcEnd (Fin (∑ i, (pieces L' T i).numCrossings)) (fun _ => 4) 0 → Bool}
  {loop' : Fin (D.subst fun i => (pieces L' T i).arcs).loops → Bool}
  {u : ActEnd L T → Bool} {u' : ActEnd L' T → Bool}

/-- Every end of the triangle leads to a crossing on both sides that persists. -/
theorem triangle_sameEnd (h : Equiv.Perm (Fin 3)) : ∀ p : Fin 6, ∃ c i c' i',
    (TangleDiagram.triangle h).SameEnd (TangleDiagram.triangle' h) c i c' i' ∧
      (TangleDiagram.triangle h).LeadsTo (Sum.inr ⟨c, i⟩) p ∧
        (TangleDiagram.triangle' h).LeadsTo (Sum.inr ⟨c', i'⟩) p := by
  have h1 (c : Fin 6 → Fin (TangleDiagram.triangle 1).numCrossings)
      (c' : Fin 6 → Fin (TangleDiagram.triangle' 1).numCrossings) (i : Fin 6 → Fin 4)
      (h : decide (∀ p : Fin 6, (TangleDiagram.triangle 1).SameEnd (TangleDiagram.triangle' 1)
        (c p) (i p) (c' p) (i p) ∧ (TangleDiagram.triangle 1).LeadsTo (Sum.inr ⟨c p, i p⟩) p ∧
          (TangleDiagram.triangle' 1).LeadsTo (Sum.inr ⟨c' p, i p⟩) p) = true) (p : Fin 6) :
      ∃ c i c' i', (TangleDiagram.triangle 1).SameEnd (TangleDiagram.triangle' 1) c i c' i' ∧
        (TangleDiagram.triangle 1).LeadsTo (Sum.inr ⟨c, i⟩) p ∧
          (TangleDiagram.triangle' 1).LeadsTo (Sum.inr ⟨c', i'⟩) p :=
    ⟨c p, i p, c' p, i p, of_decide_eq_true h p⟩
  let c : Fin 6 → Fin 3 := ![0, 0, 1, 0, 0, 1]
  exact h1 c c ![0, 1, 1, 2, 3, 3] (by decide +kernel)

/-- Each end of a kink leads at once to its crossing and along it to the other end. -/
theorem kink_ends : ∀ b : Bool,
    (∀ p : Fin 2, ∃ c i, (TangleDiagram.kink b).arcs.pair (Sum.inl p) = Sum.inr ⟨c, i⟩) ∧
      ∀ p q : Fin 2, TangleDiagram.strand.arcs.pair (Sum.inl p) = Sum.inl q →
        (TangleDiagram.kink b).LeadsTo (Sum.inl p) q := by
  intro b
  have h1 : (∀ p : Fin 2, ∃ (c : Fin (TangleDiagram.kink false).numCrossings) (i : Fin 4),
      (TangleDiagram.kink false).arcs.pair (Sum.inl p) = Sum.inr ⟨c, i⟩) ∧
      ∀ p q : Fin 2, TangleDiagram.strand.arcs.pair (Sum.inl p) = Sum.inl q →
        (TangleDiagram.kink false).LeadsTo (Sum.inl p) q := by
    decide +kernel
  cases b <;> exact h1

/-- Each end of a bigon leads at once to a crossing and along it to the end opposite. -/
theorem bigon_ends :
    (∀ p : Fin 4, ∃ (c : Fin TangleDiagram.bigon.numCrossings) (i : Fin 4),
      TangleDiagram.bigon.arcs.pair (Sum.inl p) = Sum.inr ⟨c, i⟩) ∧
      ∀ p q : Fin 4, TangleDiagram.parallel.arcs.pair (Sum.inl p) = Sum.inl q →
        TangleDiagram.bigon.LeadsTo (Sum.inl p) q := by
  decide +kernel

/-- The pairs of ends before and after a saddle. -/
theorem saddle_ends :
    (∀ p : Fin 4, TangleDiagram.parallel.arcs.pair (Sum.inl p) =
      Sum.inl ((![3, 2, 1, 0] : Fin 4 → Fin 4) p)) ∧
    (∀ p : Fin 4, TangleDiagram.turnback.arcs.pair (Sum.inl p) =
      Sum.inl ((![1, 0, 3, 2] : Fin 4 → Fin 4) p)) ∧
    (∀ p : Fin 4, (![3, 2, 1, 0] : Fin 4 → Fin 4) p ≠ (![1, 0, 3, 2] : Fin 4 → Fin 4) p) ∧
    ∀ p : Fin 4, (![1, 0, 3, 2] : Fin 4 → Fin 4) ((![3, 2, 1, 0] : Fin 4 → Fin 4) p) =
      (![3, 2, 1, 0] : Fin 4 → Fin 4) ((![1, 0, 3, 2] : Fin 4 → Fin 4) p) := by
  decide +kernel

/-- Colours that respect the relations of an elementary string interaction agree at the ends of
its disk. -/
theorem ColoursRespect.hole_eq (σ : LocalStep L L')
    (hD : D.IsOrientedBy (withActiveString s₀ ss) ([] : List Bool))
    (h : ColoursRespect D L L' T ν ν' (decide (σ.kind = .reidemeister)) point loop point' loop')
    (hu : D.IsColour (pieces L T) ν point loop u)
    (hu' : D.IsColour (pieces L' T) ν' point' loop' u')
    (hκ : σ.kind = .saddle → ∃ κ : Bool,
      (∀ n, (∀ n', ¬actLoop D L L' T ν ν' n n') →
        (∀ y, ¬D.LoopOnStrand (pieces L T) (pieces L' T) ν false n y) → loop n = κ) ∧
      ∀ n', (∀ n, ¬actLoop D L' L T ν' ν n' n) →
        (∀ x, ¬D.LoopOnStrand (pieces L' T) (pieces L T) ν' false n' x) → loop' n' = κ)
    (p : Fin s₀.length) : u (holeEnd L T p) = u' (holeEnd L' T p) := by
  cases σ with
  | r1 b a =>
    exact (h.symm.hole_eq_of_crossingless hu' hu rfl (kink_ends b).1 (kink_ends b).2 p).symm
  | r1Inv b a => exact h.hole_eq_of_crossingless hu hu' rfl (kink_ends b).1 (kink_ends b).2 p
  | r2 a b =>
    exact (h.symm.hole_eq_of_crossingless hu' hu rfl bigon_ends.1 bigon_ends.2 p).symm
  | r2Inv a b => exact h.hole_eq_of_crossingless hu hu' rfl bigon_ends.1 bigon_ends.2 p
  | r3 g a b c => exact h.hole_eq_of_sameEnd hu hu' (triangle_sameEnd g) p
  | r3Inv g a b c =>
    exact (h.symm.hole_eq_of_sameEnd hu' hu (triangle_sameEnd g) p).symm
  | birth b => exact p.elim0
  | death b => exact p.elim0
  | saddle a =>
    obtain ⟨κ, h₁, h₂⟩ := hκ rfl
    have hadj : ∀ a : Bool, ∀ p r : Fin ([a, !a, a, !a] : List Bool).length,
        [a, !a, a, !a].get r ≠ [a, !a, a, !a].get p →
          r = (![3, 2, 1, 0] : Fin 4 → Fin 4) p ∨ r = (![1, 0, 3, 2] : Fin 4 → Fin 4) p := by
      decide
    exact h.hole_eq_of_saddle hu hu' hD (l := (![3, 2, 1, 0] : Fin 4 → Fin 4))
      (l' := (![1, 0, 3, 2] : Fin 4 → Fin 4)) saddle_ends.1 saddle_ends.2.1 (hadj a)
      saddle_ends.2.2.1 saddle_ends.2.2.2 h₁ h₂ p

end BarNatan
