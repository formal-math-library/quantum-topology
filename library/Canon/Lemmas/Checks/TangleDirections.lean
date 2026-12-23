/-
The directions of a tangle diagram are free choices, one for each of its closed components.
-/
import Canon.BarNatan.OrientedTangleDiagram
import Canon.Lemmas.BarNatan.RegionTree
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The directions of a tangle diagram

Bar-Natan sorts the oriented tangle diagrams in a disk by the string of in and out symbols at
their ends. The library records the directions at all marked points. The two agree: a diagram
without directions has directions with a given string at its ends exactly when the two ends of
each of its strands have different symbols, and then the directions are a free choice of one of
two directions for each closed component.

## Main definition

* `Checks.TangleDirections.Strand`: the components with crossings or ends of a tangle diagram.

## Main results

* `Checks.TangleDirections.exists_toTangleDiagram_eq_iff`
* `Checks.TangleDirections.card_toTangleDiagram_eq`
-/

open BarNatan

namespace Checks.TangleDirections

/-- Two involutions without fixed points of one set are reversed by one function with two
values. -/
theorem exists_alternating {X : Type*} {a b : Equiv.Perm X} (ha : ∀ x, a (a x) = x)
    (ha' : ∀ x, a x ≠ x) (hb : ∀ x, b (b x) = x) (hb' : ∀ x, b x ≠ x) :
    ∃ f : X → Bool, (∀ x, f (a x) = !f x) ∧ ∀ x, f (b x) = !f x := by
  have ha2 : a⁻¹ = a := Equiv.ext fun x => by rw [Equiv.Perm.inv_eq_iff_eq, ha]
  have hb2 : b⁻¹ = b := Equiv.ext fun x => by rw [Equiv.Perm.inv_eq_iff_eq, hb]
  set t := b * a with ht
  have hta : ∀ (j : ℤ) x, a ((t ^ j) x) = (t ^ (-j)) (a x) := by
    intro j x
    have h : a * t ^ j * a⁻¹ = t ^ (-j) := by
      rw [← conj_zpow, ht, ha2, zpow_neg, ← inv_zpow, mul_inv_rev, ha2, hb2, ← mul_assoc a b a,
        mul_assoc _ a a, show a * a = 1 from Equiv.ext ha, mul_one]
    have := congrArg (fun g : Equiv.Perm X => g (a x)) h
    simpa [ha2, ha] using this
  have hfree : ∀ x, ¬ t.SameCycle x (a x) := by
    rintro x ⟨j, hj⟩
    obtain ⟨i, rfl | rfl⟩ := j.even_or_odd'
    · refine ha' ((t ^ i) x) ?_
      rw [hta, ← hj, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      ring
    · refine hb' ((t ^ (i + 1)) x) ?_
      have h1 : b = t * a := by rw [ht, mul_assoc, show a * a = 1 from Equiv.ext ha, mul_one]
      rw [h1, Equiv.Perm.mul_apply, hta, ← hj, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        ← zpow_one_add, ← zpow_add]
      congr 2
      ring
  classical
  let c : X → Quotient (Equiv.Perm.SameCycle.setoid t) := fun x => Quotient.mk _ x
  have hc : ∀ {x y}, c x = c y ↔ t.SameCycle x y := Quotient.eq
  let := linearOrderOfSTO (α := Quotient (Equiv.Perm.SameCycle.setoid t)) WellOrderingRel
  have hca : ∀ x, c (b x) = c (a x) := fun x => (hc.2 ⟨1, by simp [ht, ha]⟩).symm
  have hcaa : ∀ x, c (a (b x)) = c x := fun x => hc.2 ⟨1, by simp [ht, ha, hb]⟩
  have hne : ∀ x, c x ≠ c (a x) := fun x h => hfree x (hc.1 h)
  have key : ∀ x, decide (c (a x) < c x) = !decide (c x < c (a x)) := fun x => by
    rcases lt_or_gt_of_ne (hne x) with h | h
    · simp [h, h.le]
    · simp [h, h.le]
  refine ⟨fun x => decide (c x < c (a x)), fun x => ?_, fun x => ?_⟩
  · simpa only [ha] using key x
  · simpa only [hca, hcaa] using key x

section

variable {k : ℕ}

/-- The marked points of a tangle diagram: its ends and the darts of its crossings. -/
abbrev Point (D : TangleDiagram k) : Type := ArcEnd (Fin D.numCrossings) (fun _ => 4) k

/-- One step along a strand: along an arc, or straight through a crossing. -/
def Next (D : TangleDiagram k) (x y : Point D) : Prop :=
  y = D.arcs.pair x ∨ ∃ c p, x = Sum.inr ⟨c, p⟩ ∧ y = Sum.inr ⟨c, p + 2⟩

/-- The components of a tangle diagram that have crossings or ends: marked points are in the same
component when a walk along the strands leads from one to the other. -/
abbrev Strand (D : TangleDiagram k) : Type := Quot (Next D)

/-- The component of a marked point. -/
def strand (D : TangleDiagram k) (x : Point D) : Strand D := Quot.mk _ x

/-- Directions of the strands of a tangle diagram. -/
def IsDirected (D : TangleDiagram k) (f : Point D → Bool) : Prop :=
  (∀ x, f (D.arcs.pair x) = !f x) ∧
    ∀ (c : Fin D.numCrossings) (p : Fin 4), f (Sum.inr ⟨c, p + 2⟩) = !f (Sum.inr ⟨c, p⟩)

/-- The place opposite to the opposite place of a crossing is the place itself. -/
theorem add_two_add_two (p : Fin 4) : p + 2 + 2 = p := by revert p; decide

/-- The strands of every tangle diagram have directions. -/
theorem exists_isDirected (D : TangleDiagram k) : ∃ f, IsDirected D f := by
  let a : Equiv.Perm (Point D × Bool) := D.arcs.pairPerm.prodCongr (Equiv.refl _)
  let o : Point D × Bool → Point D × Bool := fun z =>
    Sum.elim (fun q => (Sum.inl q, !z.2)) (fun y => (Sum.inr ⟨y.1, y.2 + 2⟩, z.2)) z.1
  have ho : ∀ z, o (o z) = z := by
    rintro ⟨q | ⟨c, p⟩, i⟩
    · simp [o]
    · simp [o, add_two_add_two]
  obtain ⟨f, hfa, hfb⟩ := exists_alternating (a := a) (b := ⟨o, o, ho, ho⟩)
    (fun z => Prod.ext (D.arcs.pair_pair z.1) rfl)
    (fun z h => D.arcs.pair_ne z.1 (congrArg Prod.fst h)) ho (by
      rintro ⟨q | ⟨c, p⟩, i⟩ h
      · exact Bool.not_ne_self i (congrArg Prod.snd h)
      · have h1 : (Sum.inr ⟨c, p + 2⟩ : Point D) = Sum.inr ⟨c, p⟩ := congrArg Prod.fst h
        simp at h1)
  exact ⟨fun x => f (x, false), fun x => hfa (x, false), fun c p => hfb (Sum.inr ⟨c, p⟩, false)⟩

/-- The marked points on the strand from an end, with the parity of the steps. -/
inductive Reach (D : TangleDiagram k) (q : Fin k) : Bool → Point D → Prop
  | base : Reach D q false (Sum.inl q)
  | pair {x : Point D} : Reach D q false x → Reach D q true (D.arcs.pair x)
  | opp {c : Fin D.numCrossings} {p : Fin 4} :
      Reach D q true (Sum.inr ⟨c, p⟩) → Reach D q false (Sum.inr ⟨c, p + 2⟩)

/-- A step along a strand can be taken backwards. -/
theorem Next.symm {D : TangleDiagram k} {x y : Point D} (h : Next D x y) : Next D y x := by
  rcases h with rfl | ⟨c, p, rfl, rfl⟩
  · exact Or.inl (D.arcs.pair_pair x).symm
  · exact Or.inr ⟨c, p + 2, rfl, by rw [add_two_add_two]⟩

/-- A step from a marked point on the strand of the end `q` leads to a marked point on this strand.
-/
theorem Reach.next {D : TangleDiagram k} {q : Fin k} {x y : Point D} (h : Next D x y) {b : Bool}
    (hb : Reach D q b x) : ∃ b', Reach D q b' y := by
  rcases h with rfl | ⟨c, p, rfl, rfl⟩
  · cases b with
    | false => exact ⟨true, hb.pair⟩
    | true =>
      cases hb with
      | pair h => exact ⟨false, by rwa [D.arcs.pair_pair]⟩
  · cases b with
    | true => exact ⟨false, hb.opp⟩
    | false =>
      generalize hx : (Sum.inr ⟨c, p⟩ : Point D) = x at hb
      cases hb with
      | base => cases hx
      | opp h =>
        cases hx
        exact ⟨true, by rwa [add_two_add_two]⟩

/-- The direction at a marked point on the strand of the end `q` is that at `q`, turned round when
the number of steps is odd. -/
theorem Reach.apply_eq {D : TangleDiagram k} {f : Point D → Bool} (hf : IsDirected D f)
    {q : Fin k} {b : Bool} {x : Point D} (h : Reach D q b x) : f x = (f (Sum.inl q) ^^ b) := by
  induction h with
  | base => simp
  | pair h ih => rw [hf.1, ih]; simp
  | opp h ih => rw [hf.2, ih]; simp

/-- The two ends of a strand have different directions: the strand enters the disk at one of them
and leaves it at the other. -/
theorem IsDirected.ne_of_strand_eq {D : TangleDiagram k} {f : Point D → Bool}
    (hf : IsDirected D f) {q q' : Fin k} (hq : q ≠ q')
    (h : strand D (Sum.inl q) = strand D (Sum.inl q')) : f (Sum.inl q) ≠ f (Sum.inl q') := by
  have key : ∀ {x y}, Relation.EqvGen (Next D) x y →
      ((∃ b, Reach D q b x) ↔ ∃ b, Reach D q b y) := by
    intro x y hxy
    induction hxy with
    | rel x y h => exact ⟨fun ⟨_, hb⟩ => hb.next h, fun ⟨_, hb⟩ => hb.next h.symm⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  obtain ⟨b, hb⟩ := (key (Quot.eqvGen_exact h)).1 ⟨false, .base⟩
  have hb1 : b = true := by
    generalize hx : (Sum.inl q' : Point D) = x at hb
    cases hb with
    | base => exact absurd (Sum.inl_injective hx).symm hq
    | pair h => rfl
    | opp h => cases hx
  rw [hb.apply_eq hf, hb1]
  simp

/-- Changing the directions of whole strands. -/
theorem IsDirected.xor {D : TangleDiagram k} {f : Point D → Bool} (hf : IsDirected D f)
    (u : Strand D → Bool) : IsDirected D fun x => f x ^^ u (strand D x) := by
  refine ⟨fun x => ?_, fun c p => ?_⟩
  · have h : strand D x = strand D (D.arcs.pair x) := Quot.sound (r := Next D) (Or.inl rfl)
    simp only [← h, hf.1, Bool.not_xor]
  · have h : strand D (Sum.inr ⟨c, p⟩) = strand D (Sum.inr ⟨c, p + 2⟩) :=
      Quot.sound (r := Next D) (Or.inr ⟨c, p, rfl, rfl⟩)
    simp only [← h, hf.2, Bool.not_xor]

/-- Two choices of directions differ by changes of the directions of whole strands. -/
theorem IsDirected.exists_xor {D : TangleDiagram k} {f g : Point D → Bool} (hf : IsDirected D f)
    (hg : IsDirected D g) : ∃ u : Strand D → Bool, g = fun x => f x ^^ u (strand D x) := by
  refine ⟨Quot.lift (fun x => f x ^^ g x) ?_, funext fun x => ?_⟩
  · rintro x _ (rfl | ⟨c, p, rfl, rfl⟩)
    · simp [hf.1, hg.1]
    · simp [hf.2, hg.2]
  · simp [strand]

end

variable {s : List Bool}

/-- A diagram without directions has directions with a given string of in and out symbols at its
ends exactly when the two ends of each of its strands have different symbols. -/
theorem exists_toTangleDiagram_eq_iff (D : TangleDiagram s.length) :
    (∃ T : OrientedTangleDiagram s, T.toTangleDiagram = D) ↔
      ∀ q q' : Fin s.length, q ≠ q' →
        strand D (Sum.inl q) = strand D (Sum.inl q') → s.get q ≠ s.get q' := by
  constructor
  · rintro ⟨T, rfl⟩ q q' hq h
    rw [← T.start_outer, ← T.start_outer]
    exact IsDirected.ne_of_strand_eq ⟨T.start_pair, T.start_opp⟩ hq h
  · intro h
    obtain ⟨f, hf⟩ := exists_isDirected D
    classical
    have hg := hf.xor fun c => decide (∃ q, strand D (Sum.inl q) = c ∧ f (Sum.inl q) ≠ s.get q)
    refine ⟨{ D with
      start := fun x => f x ^^
        decide (∃ q, strand D (Sum.inl q) = strand D x ∧ f (Sum.inl q) ≠ s.get q)
      start_pair := hg.1
      start_opp := hg.2
      start_outer := fun q => ?_
      left := fun l => (D.sides l).out.1
      left_mem := fun l => Sym2.out_fst_mem _ }, rfl⟩
    by_cases hq : f (Sum.inl q) = s.get q
    · have : ¬ ∃ q', strand D (Sum.inl q') = strand D (Sum.inl q) ∧
          f (Sum.inl q') ≠ s.get q' := by
        rintro ⟨q', hs, hq'⟩
        have hne : q' ≠ q := by
          rintro rfl
          exact hq' hq
        have h1 := hf.ne_of_strand_eq hne hs
        have h2 := h q' q hne hs
        rw [hq] at h1
        revert h1 h2 hq'
        generalize f (Sum.inl q') = x
        generalize s.get q' = y
        generalize s.get q = z
        revert x y z
        decide
      simp only [this, decide_false, Bool.xor_false, hq]
    · have : ∃ q', strand D (Sum.inl q') = strand D (Sum.inl q) ∧
          f (Sum.inl q') ≠ s.get q' := ⟨q, rfl, hq⟩
      simp only [this, decide_true, Bool.xor_true]
      exact (Bool.eq_not_of_ne (Ne.symm hq)).symm

/-- The records over a diagram without directions are the choices of directions of its strands,
with the given symbols at the ends, and of a side of each closed curve without crossings. -/
theorem nonempty_equiv (D : TangleDiagram s.length) :
    Nonempty ({T : OrientedTangleDiagram s // T.toTangleDiagram = D} ≃
      {f : Point D → Bool // IsDirected D f ∧ ∀ q, f (Sum.inl q) = s.get q} ×
        ∀ l : Fin D.arcs.loops, {r : Fin D.regions // r ∈ D.sides l}) := by
  refine ⟨(Equiv.ofBijective (fun p => ⟨{ D with
    start := p.1.1
    start_pair := p.1.2.1.1
    start_opp := p.1.2.1.2
    start_outer := p.1.2.2
    left := fun l => (p.2 l).1
    left_mem := fun l => (p.2 l).2 }, rfl⟩) ⟨?_, ?_⟩).symm⟩
  · intro p p' h
    simp only [Subtype.mk.injEq, OrientedTangleDiagram.mk.injEq, heq_eq_eq, true_and] at h
    exact Prod.ext (Subtype.ext h.1) (funext fun l => Subtype.ext (congrFun h.2 l))
  · rintro ⟨T, rfl⟩
    exact ⟨⟨⟨T.start, ⟨T.start_pair, T.start_opp⟩, T.start_outer⟩,
      fun l => ⟨T.left l, T.left_mem l⟩⟩, rfl⟩

/-- A diagram that has directions with a given string of in and out symbols at its ends has two
choices for each closed component, with or without crossings, and no other choice. -/
theorem card_toTangleDiagram_eq (T₀ : OrientedTangleDiagram s) :
    Nat.card {T : OrientedTangleDiagram s // T.toTangleDiagram = T₀.toTangleDiagram} =
      2 ^ (Nat.card {c : Strand T₀.toTangleDiagram //
        ∀ q, strand T₀.toTangleDiagram (Sum.inl q) ≠ c} + T₀.arcs.loops) := by
  set D := T₀.toTangleDiagram
  obtain ⟨e⟩ := nonempty_equiv D
  have hf : IsDirected D T₀.start := ⟨T₀.start_pair, T₀.start_opp⟩
  have h1 : Nat.card {f : Point D → Bool // IsDirected D f ∧ ∀ q, f (Sum.inl q) = s.get q} =
      2 ^ Nat.card {c : Strand D // ∀ q, strand D (Sum.inl q) ≠ c} := by
    classical
    let w (u : {c : Strand D // ∀ q, strand D (Sum.inl q) ≠ c} → Bool) (c : Strand D) : Bool :=
      if h : ∀ q, strand D (Sum.inl q) ≠ c then u ⟨c, h⟩ else false
    let F : ({c : Strand D // ∀ q, strand D (Sum.inl q) ≠ c} → Bool) →
        {f : Point D → Bool // IsDirected D f ∧ ∀ q, f (Sum.inl q) = s.get q} := fun u =>
      ⟨fun x => T₀.start x ^^ w u (strand D x), hf.xor _, fun q => by
        have : ¬ ∀ q', strand D (Sum.inl q') ≠ strand D (Sum.inl q) := fun h => h q rfl
        simp only [w, dif_neg this, Bool.xor_false, T₀.start_outer]⟩
    have hF : Function.Bijective F := by
      constructor
      · intro u u' h
        refine funext fun ⟨c, hc⟩ => ?_
        obtain ⟨x, rfl⟩ := Quot.exists_rep c
        have h1 : (T₀.start x ^^ w u (strand D x)) = (T₀.start x ^^ w u' (strand D x)) :=
          congrFun (congrArg Subtype.val h) x
        have h2 := Bool.xor_right_inj.1 h1
        have hc' : ∀ q, strand D (Sum.inl q) ≠ strand D x := hc
        simp only [w, dif_pos hc'] at h2
        exact h2
      · rintro ⟨g, hg, hgs⟩
        obtain ⟨v, rfl⟩ := hf.exists_xor hg
        refine ⟨fun c => v c.1, Subtype.ext (funext fun x => ?_)⟩
        show (T₀.start x ^^ w (fun c => v c.1) (strand D x)) = (T₀.start x ^^ v (strand D x))
        congr 1
        by_cases hx : ∀ q, strand D (Sum.inl q) ≠ strand D x
        · simp only [w, dif_pos hx]
        · simp only [w, dif_neg hx]
          push Not at hx
          obtain ⟨q, hq⟩ := hx
          have := hgs q
          simp only [T₀.start_outer, hq] at this
          generalize v (strand D x) = b at this ⊢
          generalize s.get q = c at this
          revert b c
          decide
    rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_fun]
    simp
  have h2 : ∀ l, Nat.card {r : Fin D.regions // r ∈ D.sides l} = 2 := fun l => by
    have h : ¬ (D.sides l).IsDiag := (PlanarArcCode.mk D.arcs D.regions D.region D.base D.sides
      D.isRegions).not_isDiag_sides l
    rw [← Sym2.card_toFinset_of_not_isDiag _ h, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun r => Sym2.mem_toFinset.symm)
  rw [Nat.card_congr e, Nat.card_prod, h1, Nat.card_pi, pow_add]
  simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Checks.TangleDirections
