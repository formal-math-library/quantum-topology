import Canon.KLR.StendhalDiagram
import Canon.KLR.StendhalBlocks.Sanity
import Canon.Lemmas.KLR.StendhalExamples
import Canon.Lemmas.KLR.OneStrand
import Canon.Lemmas.KLR.StendhalDiagramFar
import Canon.KLR.StendhalDiagramAlgebra.Sanity
import Mathlib.Logic.Relation
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for Stendhal diagrams

Two black strands are neighbours exactly when no red strand stands between them, which does not
depend on their labels; the strands on the two sides of a red strand are not neighbours.  The
stacks with one piece are the dots, the crossings of neighbours and the crossings of a red
strand with the black strand next to it, a crossing of black strands exchanges their labels at
the top, and stacks are put on top of each other.

Dots on different strands, and dots and crossings on different strands, may exchange their
heights.  The number of pieces, the labels of the strands that carry the dots, the number of
dots on the left of a red strand and the permutation of the black strands do not change under
isotopy.  So the powers of a dot are different diagrams, a dot does not slide through a crossing
of black strands to the other strand, nor through the crossing of its strand with a red
strand, crossings of three neighbouring strands do not exchange their heights, and a double
crossing is not the diagram with straight strands.  Stacking makes the diagrams the morphisms
of a category.  Without black strands the only diagram is the one with straight red strands.

A diagram is an element of the algebra `T̃̃` of Stendhal diagrams up to isotopy of
`KLR.StendhalDiagramAlgebra`: stacking is the product, the diagram with straight strands is the
idempotent `e(i, κ)`, diagrams that cannot be stacked multiply to zero, and the elements of
the diagrams span each block of the algebra.
-/

namespace KLR.StendhalDiagramSanity

open KLRAlgebra (Seq lo hi)
open StendhalDiagram StendhalBlocksSanity

universe u v

variable {I : Type u}

section General

variable {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-! ### Neighbouring black strands -/

/-- Two black strands are neighbours exactly when both stand in one black block: after its
beginning and before its end. -/
theorem neighbours_iff (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)) :
    Neighbours s a ↔
      ∃ m : Fin (l + 1), s.blockStart m ≤ a ∧ (a : ℕ) + 1 < s.blockStart (m + 1) := by
  constructor
  · rintro ⟨m, j, hj, ha⟩
    rw [length_blackBlock] at hj
    exact ⟨m, by omega, by omega⟩
  · rintro ⟨m, h1, h2⟩
    refine ⟨m, a - s.blockStart m, ?_, by omega⟩
    rw [length_blackBlock]
    omega

/-- The beginnings of the black blocks increase. -/
theorem blockStart_mono (s : StendhalTriple lam ν) : Monotone s.blockStart :=
  monotone_nat_of_le_succ (blockStart_le_succ s)

/-- Two black strands are neighbours exactly when no red strand stands between them: the
neighbours are those of the algebra of Stendhal diagrams. -/
theorem neighbours_iff_adjacent (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)) :
    Neighbours s a ↔ s.Adjacent a := by
  rw [neighbours_iff]
  constructor
  · rintro ⟨m, h1, h2⟩ m' hm'
    have e : s.blockStart (m' + 1) = s.kappa m' := blockStart_succ s m'
    have hhi : ((hi a : Fin (Multiset.card ν)) : ℕ) = a + 1 := rfl
    rw [hhi] at hm'
    rcases Nat.lt_or_ge (m' : ℕ) (m : ℕ) with h | h
    · have h3 : s.blockStart ((m' : ℕ) + 1) ≤ s.blockStart (m : ℕ) :=
        blockStart_mono s (Nat.succ_le_of_lt h)
      rw [e] at h3
      omega
    · have h3 : s.blockStart ((m : ℕ) + 1) ≤ s.blockStart ((m' : ℕ) + 1) :=
        blockStart_mono s (Nat.succ_le_succ h)
      rw [e] at h3
      omega
  · intro h
    have ha := a.isLt
    have hex : ∃ k, (a : ℕ) < s.blockStart (k + 1) := ⟨l, by rw [blockStart_last]; omega⟩
    have hk := Nat.find_spec hex
    have hkl : Nat.find hex ≤ l := Nat.find_min' hex (by rw [blockStart_last]; omega)
    refine ⟨⟨Nat.find hex, Nat.lt_succ_of_le hkl⟩, ?_, ?_⟩
    · change s.blockStart (Nat.find hex) ≤ a
      rcases hk0 : Nat.find hex with _ | k'
      · exact Nat.zero_le _
      · have := Nat.find_min hex (m := k') (by omega)
        omega
    · change (a : ℕ) + 1 < s.blockStart (Nat.find hex + 1)
      have hne : s.blockStart (Nat.find hex + 1) ≠ a + 1 := by
        rcases Nat.lt_or_ge (Nat.find hex) l with hlt | hge
        · have e : s.blockStart (Nat.find hex + 1) = s.kappa ⟨Nat.find hex, hlt⟩ :=
            blockStart_succ s ⟨Nat.find hex, hlt⟩
          rw [e]
          exact h ⟨Nat.find hex, hlt⟩
        · have e : Nat.find hex = l := le_antisymm hkl hge
          rw [e, blockStart_last]
          omega
      omega

/-- Whether two black strands are neighbours does not depend on the labels of the strands. -/
theorem neighbours_swap (s : StendhalTriple lam ν) (a b : Fin (Multiset.card ν - 1)) :
    Neighbours (s.swap b) a ↔ Neighbours s a := by
  rw [neighbours_iff, neighbours_iff]
  exact Iff.rfl

/-! ### Stacks -/

/-- The stack without pieces leads from a triple to itself only. -/
theorem isStack_nil_iff (s t : StendhalTriple lam ν) : IsStack ([] : List (Piece lam ν)) s t ↔
    s = t :=
  Iff.rfl

/-- A dot on any black strand is a stack from a triple to itself. -/
theorem isStack_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    IsStack [dot a s] s s :=
  ⟨trivial, rfl, rfl⟩

/-- A crossing of the black strands `a` and `a + 1` of the triple `s` is a stack exactly when
the strands are neighbours, and then it leads from `s` to the triple with the two labels
exchanged. -/
theorem isStack_cross_iff (a : Fin (Multiset.card ν - 1)) (s t : StendhalTriple lam ν) :
    IsStack [cross a s] s t ↔ Neighbours s a ∧ t = s.swap a :=
  ⟨fun h => ⟨h.1, h.2.1.symm⟩, fun h => ⟨h.1, h.2.symm, rfl⟩⟩

/-- The crossing in which a black strand passes to the left of the `m`-th red strand is a
stack from `s` to `t` exactly when `t` arises from `s` by this move. -/
theorem isStack_left_iff (m : Fin l) (s t : StendhalTriple lam ν) :
    IsStack [left m s t] s t ↔ s.Step m t :=
  ⟨fun h => h.1, fun h => ⟨h, rfl, rfl⟩⟩

/-- The crossing in which a black strand passes to the right of the `m`-th red strand is a
stack from `t` to `s` exactly when `t` arises from `s` by the opposite move. -/
theorem isStack_right_iff (m : Fin l) (s t : StendhalTriple lam ν) :
    IsStack [right m s t] t s ↔ s.Step m t :=
  ⟨fun h => h.1, fun h => ⟨h, rfl, rfl⟩⟩

/-- A list of pieces with a first piece is a stack exactly when the first piece is a local
picture with the top triple at its top, and the other pieces are a stack up to its bottom. -/
theorem isStack_cons_iff (p : Piece lam ν) (w : List (Piece lam ν)) (s t : StendhalTriple lam ν) :
    IsStack (p :: w) s t ↔ p.IsValid ∧ p.top = t ∧ IsStack w s p.bottom :=
  Iff.rfl

/-- A list of pieces is a stack exactly when its upper part and its lower part are stacks that
meet in a triple. -/
theorem isStack_append_iff (w w' : List (Piece lam ν)) (s u : StendhalTriple lam ν) :
    IsStack (w ++ w') s u ↔ ∃ t, IsStack w t u ∧ IsStack w' s t := by
  induction w generalizing u with
  | nil =>
    constructor
    · exact fun h => ⟨u, rfl, h⟩
    · rintro ⟨t, rfl, h⟩
      exact h
  | cons p w ih =>
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨t, h4, h5⟩ := (ih _).1 h3
      exact ⟨t, ⟨h1, h2, h4⟩, h5⟩
    · rintro ⟨t, ⟨h1, h2, h4⟩, h5⟩
      exact ⟨h1, h2, (ih _).2 ⟨t, h4, h5⟩⟩

/-- The pieces of a stack are local pictures of a Stendhal diagram. -/
theorem isValid_of_isStack {w : List (Piece lam ν)} {s t : StendhalTriple lam ν}
    (h : IsStack w s t) : ∀ p ∈ w, p.IsValid := by
  induction w generalizing t with
  | nil => exact fun p hp => absurd hp List.not_mem_nil
  | cons x w ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact ih h.2.2 p hp

/-! ### Isotopic diagrams -/

/-- Stacks that differ by exchanging the heights of two successive pieces on different strands
are the same diagram. -/
theorem mk_eq_of_slide {s t : StendhalTriple lam ν} {w w' : List (Piece lam ν)}
    (hw : IsStack w s t) (hw' : IsStack w' s t) (h : Slide w w') :
    StendhalDiagram.mk w hw = StendhalDiagram.mk w' hw' :=
  Quot.sound h

/-- Two dots on different black strands exchange their heights. -/
theorem mk_dot_dot (a b : Fin (Multiset.card ν)) (hab : a ≠ b) (s : StendhalTriple lam ν) :
    StendhalDiagram.mk [dot a s, dot b s] ⟨trivial, rfl, isStack_dot b s⟩ =
      StendhalDiagram.mk [dot b s, dot a s] ⟨trivial, rfl, isStack_dot a s⟩ :=
  mk_eq_of_slide _ _ ⟨[], [], _, _, Or.inl ⟨a, b, s, hab, rfl, rfl⟩, rfl, rfl⟩

/-- A dot and a crossing of two other black strands exchange their heights. -/
theorem mk_cross_dot (a : Fin (Multiset.card ν - 1)) (b : Fin (Multiset.card ν))
    (h1 : b ≠ lo a) (h2 : b ≠ hi a) (s : StendhalTriple lam ν) (hs : Neighbours s a) :
    StendhalDiagram.mk [cross a s, dot b s] ⟨hs, rfl, isStack_dot b s⟩ =
      StendhalDiagram.mk [dot b (s.swap a), cross a s]
        ⟨trivial, rfl, (isStack_cross_iff a s _).2 ⟨hs, rfl⟩⟩ :=
  mk_eq_of_slide _ _ ⟨[], [], _, _, Or.inr (Or.inl ⟨a, b, s, h1, h2, rfl, rfl⟩), rfl, rfl⟩

/-- A dot on a black strand and the crossing of another black strand with a red strand exchange
their heights. -/
theorem mk_left_dot (b : Fin (Multiset.card ν)) (m : Fin l) (s t : StendhalTriple lam ν)
    (h : s.Step m t) (hb : (b : ℕ) ≠ s.kappa m) :
    StendhalDiagram.mk [left m s t, dot b s] ⟨h, rfl, isStack_dot b s⟩ =
      StendhalDiagram.mk [dot b t, left m s t] ⟨trivial, rfl, (isStack_left_iff m s t).2 h⟩ :=
  mk_eq_of_slide _ _ ⟨[], [], _, _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨b, m, s, t, hb, rfl, rfl⟩))), rfl, rfl⟩

/-! ### Invariants of isotopy -/

/-- A function of lists of pieces that takes the same value on two stacks whenever they differ
by exchanging the heights of two successive pieces on different strands takes the same value
on all the stacks of a diagram. -/
theorem eq_of_mk_eq {X : Type*} (F : List (Piece lam ν) → X) {s t : StendhalTriple lam ν}
    (hF : ∀ w w' : List (Piece lam ν), IsStack w s t → IsStack w' s t → Slide w w' →
      F w = F w')
    {w w' : List (Piece lam ν)} {hw : IsStack w s t} {hw' : IsStack w' s t}
    (h : StendhalDiagram.mk w hw = StendhalDiagram.mk w' hw') : F w = F w' := by
  have key : ∀ x y : {w : List (Piece lam ν) // IsStack w s t},
      Relation.EqvGen (fun a b => Slide a.1 b.1) x y → F x.1 = F y.1 := by
    intro x y hxy
    induction hxy with
    | rel a b hab => exact hF a.1 b.1 a.2 b.2 hab
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  exact key ⟨w, hw⟩ ⟨w', hw'⟩ (Quot.eqvGen_exact h)

/-- Exchanging the heights of two pieces keeps their number. -/
theorem length_eq_of_exchange {p q : List (Piece lam ν)} (h : Exchange p q) :
    p.length = q.length := by
  rcases h with ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ <;> rfl

/-- The stacks of a diagram have the same number of pieces: the number of dots and crossings
of a Stendhal diagram does not change under isotopy. -/
theorem length_eq_of_mk_eq {s t : StendhalTriple lam ν} {w w' : List (Piece lam ν)}
    {hw : IsStack w s t} {hw' : IsStack w' s t}
    (h : StendhalDiagram.mk w hw = StendhalDiagram.mk w' hw') : w.length = w'.length := by
  refine eq_of_mk_eq List.length (fun w w' _ _ hww' => ?_) h
  obtain ⟨u, v, p, q, hpq, rfl, rfl⟩ := hww'
  simp only [List.length_append, length_eq_of_exchange hpq]

/-- A sum over the pieces that does not change when two pieces on different strands exchange
their heights takes the same value on all the stacks of a diagram. -/
theorem sum_map_eq_of_mk_eq {M : Type*} [AddCommMonoid M] (f : Piece lam ν → M)
    (hf : ∀ p q : List (Piece lam ν), Exchange p q → (∀ x ∈ p, x.IsValid) →
      (∀ x ∈ q, x.IsValid) → (p.map f).sum = (q.map f).sum)
    {s t : StendhalTriple lam ν} {w w' : List (Piece lam ν)}
    {hw : IsStack w s t} {hw' : IsStack w' s t}
    (h : StendhalDiagram.mk w hw = StendhalDiagram.mk w' hw') :
    (w.map f).sum = (w'.map f).sum := by
  refine eq_of_mk_eq (fun w => (w.map f).sum) (fun w w' hw hw' hww' => ?_) h
  obtain ⟨u, v, p, q, hpq, rfl, rfl⟩ := hww'
  simp only [List.map_append, List.sum_append]
  rw [hf p q hpq (fun x hx => isValid_of_isStack hw x (by simp [hx]))
    (fun x hx => isValid_of_isStack hw' x (by simp [hx]))]

/-- The label of the black strand that carries the dot of a piece; nothing for a crossing. -/
def dotLabel : Piece lam ν → Multiset I
  | Sum.inl x => {x.2.seq x.1}
  | Sum.inr _ => 0

/-- The labels of the strands that carry the dots of a Stendhal diagram, with multiplicity, do
not change under isotopy. -/
theorem dotLabel_eq_of_mk_eq {s t : StendhalTriple lam ν} {w w' : List (Piece lam ν)}
    {hw : IsStack w s t} {hw' : IsStack w' s t}
    (h : StendhalDiagram.mk w hw = StendhalDiagram.mk w' hw') :
    (w.map dotLabel).sum = (w'.map dotLabel).sum := by
  refine sum_map_eq_of_mk_eq dotLabel (fun p q hpq hp _ => ?_) h
  rcases hpq with ⟨a, b, s, -, rfl, rfl⟩ | ⟨a, b, s, h1, h2, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨b, m, s, t, -, rfl, rfl⟩ | ⟨b, m, s, t, -, rfl, rfl⟩ |
    ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩
  · simp [dotLabel, dot, add_comm]
  · simp [dotLabel, dot, cross, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rfl
  · have hst : s.Step m t := hp (left m s t) (by simp)
    simp [dotLabel, dot, left, hst.1]
  · have hst : s.Step m t := hp (right m s t) (by simp)
    simp [dotLabel, dot, right, hst.1]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- The number of dots of a piece on the left of the `m`-th red strand. -/
def dotsLeft (m : Fin l) : Piece lam ν → ℕ
  | Sum.inl x => if (x.1 : ℕ) < x.2.kappa m then 1 else 0
  | Sum.inr _ => 0

/-- The number of dots of a Stendhal diagram on the left of a red strand does not change under
isotopy: a dot does not pass through a red strand. -/
theorem dotsLeft_eq_of_mk_eq (m₀ : Fin l) {s t : StendhalTriple lam ν}
    {w w' : List (Piece lam ν)} {hw : IsStack w s t} {hw' : IsStack w' s t}
    (h : StendhalDiagram.mk w hw = StendhalDiagram.mk w' hw') :
    (w.map (dotsLeft m₀)).sum = (w'.map (dotsLeft m₀)).sum := by
  refine sum_map_eq_of_mk_eq (dotsLeft m₀) (fun p q hpq hp _ => ?_) h
  have key : ∀ (b : Fin (Multiset.card ν)) (m : Fin l) (s t : StendhalTriple lam ν),
      s.Step m t → (b : ℕ) ≠ s.kappa m →
      ((b : ℕ) < t.kappa m₀ ↔ (b : ℕ) < s.kappa m₀) := by
    intro b m s t hst hb
    by_cases hm : m₀ = m
    · rw [hm, hst.2.1]
      omega
    · rw [hst.2.2 m₀ hm]
  rcases hpq with ⟨a, b, s, -, rfl, rfl⟩ | ⟨a, b, s, h1, h2, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨b, m, s, t, hb, rfl, rfl⟩ | ⟨b, m, s, t, hb, rfl, rfl⟩ |
    ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩
  · simp [dotsLeft, dot, add_comm]
  · simp [dotsLeft, dot, cross]
  · rfl
  · have hst : s.Step m t := hp (left m s t) (by simp)
    simp [dotsLeft, dot, left, key b m s t hst hb]
  · have hst : s.Step m t := hp (right m s t) (by simp)
    simp [dotsLeft, dot, right, key b m s t hst hb]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- The transposition of the two black strands of a crossing; the identity for the other
pieces. -/
def crossPerm : Piece lam ν → Equiv.Perm (Fin (Multiset.card ν))
  | Sum.inr (Sum.inl x) => Equiv.swap (lo x.1) (hi x.1)
  | _ => 1

/-- The permutation of the black strands of a Stendhal diagram, the product of the
transpositions of its crossings, does not change under isotopy. -/
theorem crossPerm_eq_of_mk_eq {s t : StendhalTriple lam ν} {w w' : List (Piece lam ν)}
    {hw : IsStack w s t} {hw' : IsStack w' s t}
    (h : StendhalDiagram.mk w hw = StendhalDiagram.mk w' hw') :
    (w.map crossPerm).prod = (w'.map crossPerm).prod := by
  refine eq_of_mk_eq (fun w => (w.map crossPerm).prod) (fun w w' _ _ hww' => ?_) h
  obtain ⟨u, v, p, q, hpq, rfl, rfl⟩ := hww'
  simp only [List.map_append, List.prod_append]
  congr 2
  rcases hpq with ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ |
    ⟨a, b, s, hab, h1, h2, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩
  · rfl
  · simp [crossPerm, dot, cross]
  · have key : ∀ x y : Fin (Multiset.card ν), (x : ℕ) ≠ y → x ≠ y :=
      fun x y h e => h (congrArg Fin.val e)
    have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
    have h2' : (b : ℕ) + 1 ≠ a := fun h => h2 (Fin.ext h)
    have e1 : lo a ≠ hi a := key _ _ (by change (a : ℕ) ≠ a + 1; omega)
    have e2 : lo a ≠ lo b := key _ _ (by change (a : ℕ) ≠ b; omega)
    have e3 : lo a ≠ hi b := key _ _ (by change (a : ℕ) ≠ b + 1; omega)
    have e5 : hi a ≠ hi b := key _ _ (by change (a : ℕ) + 1 ≠ b + 1; omega)
    have e6 : lo b ≠ hi b := key _ _ (by change (b : ℕ) ≠ b + 1; omega)
    have hnd : [lo a, hi a, lo b, hi b].Nodup := by
      simp [e1, e2, e3, h1, e5, e6]
    have hc := (Equiv.Perm.disjoint_swap_swap hnd).commute.eq
    simpa [crossPerm, cross] using hc
  · simp [crossPerm, dot, left]
  · simp [crossPerm, dot, right]
  · simp [crossPerm, cross, left]
  · simp [crossPerm, cross, right]
  · rfl
  · rfl
  · rfl

/-- A dot on a black strand, stacked any number of times. -/
theorem isStack_replicate_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) (n : ℕ) :
    IsStack (List.replicate n (dot a s)) s s := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨trivial, rfl, ih⟩

/-- The diagrams with `n` dots on one black strand and all strands straight are different for
different `n`: there are infinitely many Stendhal diagrams with the same triples. -/
theorem mk_replicate_dot_injective (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    Function.Injective fun n : ℕ =>
      StendhalDiagram.mk (List.replicate n (dot a s)) (isStack_replicate_dot a s n) := by
  intro n n' h
  have h' := length_eq_of_mk_eq h
  simpa using h'

/-- Two crossings of the same two black strands, one on top of the other, are not the diagram
with straight strands: they are equal only after a local relation. -/
theorem mk_cross_cross_ne_mk_nil (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : IsStack [cross a (s.swap a), cross a s] s s) :
    StendhalDiagram.mk _ h ≠ StendhalDiagram.mk [] ((isStack_nil_iff s s).2 rfl) := fun e => by
  have h' := length_eq_of_mk_eq e
  simp at h'

/-! ### Stacking -/

/-- The diagram with straight strands. -/
def one (s : StendhalTriple lam ν) : StendhalDiagram lam s s :=
  StendhalDiagram.mk [] ((isStack_nil_iff s s).2 rfl)

/-- Exchanging heights in the lower part of a list of pieces. -/
theorem slide_append_left (x : List (Piece lam ν)) {w w' : List (Piece lam ν)}
    (h : Slide w w') : Slide (x ++ w) (x ++ w') := by
  obtain ⟨u, v, p, q, hpq, rfl, rfl⟩ := h
  exact ⟨x ++ u, v, p, q, hpq, by simp only [List.append_assoc],
    by simp only [List.append_assoc]⟩

/-- Exchanging heights in the upper part of a list of pieces. -/
theorem slide_append_right (x : List (Piece lam ν)) {w w' : List (Piece lam ν)}
    (h : Slide w w') : Slide (w ++ x) (w' ++ x) := by
  obtain ⟨u, v, p, q, hpq, rfl, rfl⟩ := h
  exact ⟨u, v ++ x, p, q, hpq, by simp only [List.append_assoc],
    by simp only [List.append_assoc]⟩

/-- The diagram `D` stacked on top of the diagram `E`, when the triple at the bottom of `D` is
the triple at the top of `E`. -/
def comp {s t u : StendhalTriple lam ν} (D : StendhalDiagram lam t u)
    (E : StendhalDiagram lam s t) : StendhalDiagram lam s u :=
  Quot.map₂
    (fun (x : {w : List (Piece lam ν) // IsStack w t u})
      (y : {w : List (Piece lam ν) // IsStack w s t}) =>
      (⟨x.1 ++ y.1, (isStack_append_iff _ _ _ _).2 ⟨t, x.2, y.2⟩⟩ :
        {w : List (Piece lam ν) // IsStack w s u}))
    (fun x _ _ h => slide_append_left x.1 h) (fun _ _ y h => slide_append_right y.1 h) D E

/-- Stacking diagrams is stacking their lists of pieces. -/
theorem comp_mk {s t u : StendhalTriple lam ν} {w w' : List (Piece lam ν)}
    (hw : IsStack w t u) (hw' : IsStack w' s t) :
    comp (StendhalDiagram.mk w hw) (StendhalDiagram.mk w' hw') =
      StendhalDiagram.mk (w ++ w') ((isStack_append_iff _ _ _ _).2 ⟨t, hw, hw'⟩) :=
  rfl

/-- Every Stendhal diagram is the diagram of a stack of generating pieces. -/
theorem exists_mk_eq {s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t) :
    ∃ (w : List (Piece lam ν)) (hw : IsStack w s t), StendhalDiagram.mk w hw = D := by
  have key : ∀ D : Quot fun w w' : {w : List (Piece lam ν) // IsStack w s t} =>
      Slide w.1 w'.1, ∃ (w : List (Piece lam ν)) (hw : IsStack w s t),
        StendhalDiagram.mk w hw = D :=
    fun D => Quot.ind (β := fun D => ∃ (w : List (Piece lam ν)) (hw : IsStack w s t),
      StendhalDiagram.mk w hw = D) (fun x => ⟨x.1, x.2, rfl⟩) D
  exact key D

/-- Equal lists of pieces give the same diagram. -/
theorem mk_congr {s t : StendhalTriple lam ν} {w w' : List (Piece lam ν)} (h : w = w')
    (hw : IsStack w s t) (hw' : IsStack w' s t) :
    StendhalDiagram.mk w hw = StendhalDiagram.mk w' hw' := by
  subst h
  rfl

/-- Stacking the diagram with straight strands on top changes nothing. -/
theorem one_comp {s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t) :
    comp (one t) D = D := by
  obtain ⟨w, hw, rfl⟩ := exists_mk_eq D
  rfl

/-- Stacking on top of the diagram with straight strands changes nothing. -/
theorem comp_one {s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t) :
    comp D (one s) = D := by
  obtain ⟨w, hw, rfl⟩ := exists_mk_eq D
  exact (comp_mk hw _).trans (mk_congr (List.append_nil w) _ _)

/-- Stacking is associative: the Stendhal diagrams are the morphisms of a category whose
objects are the Stendhal triples. -/
theorem comp_assoc {s t u v : StendhalTriple lam ν} (D : StendhalDiagram lam u v)
    (E : StendhalDiagram lam t u) (F : StendhalDiagram lam s t) :
    comp (comp D E) F = comp D (comp E F) := by
  obtain ⟨x, hx, rfl⟩ := exists_mk_eq D
  obtain ⟨y, hy, rfl⟩ := exists_mk_eq E
  obtain ⟨z, hz, rfl⟩ := exists_mk_eq F
  rw [comp_mk, comp_mk, comp_mk, comp_mk]
  exact mk_congr (List.append_assoc x y z) _ _

/-! ### Without black strands -/

/-- Without black strands there is no piece to stack: a stack has no pieces. -/
theorem eq_nil_of_isStack_of_card_eq_zero (hν : Multiset.card ν = 0) {w : List (Piece lam ν)}
    {s t : StendhalTriple lam ν} (h : IsStack w s t) : w = [] := by
  rcases w with _ | ⟨p, w⟩
  · rfl
  · exfalso
    have hp : p.IsValid := h.1
    rcases p with x | x | x | x
    · exact absurd x.1.isLt (by omega)
    · exact absurd x.1.isLt (by omega)
    · have h1 : (x.2.2.kappa x.1 : ℕ) = Nat.succ (x.2.1.kappa x.1) := hp.2.1
      have h2 := (x.2.2.kappa x.1).isLt
      omega
    · have h1 : (x.2.2.kappa x.1 : ℕ) = Nat.succ (x.2.1.kappa x.1) := hp.2.1
      have h2 := (x.2.2.kappa x.1).isLt
      omega

/-- Without black strands the only Stendhal diagram is the one with straight red strands: red
strands never cross. -/
theorem subsingleton_of_card_eq_zero (hν : Multiset.card ν = 0) (s t : StendhalTriple lam ν) :
    Subsingleton (StendhalDiagram lam s t) := by
  refine ⟨fun D E => ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_mk_eq D
  obtain ⟨y, hy, rfl⟩ := exists_mk_eq E
  exact mk_congr ((eq_nil_of_isStack_of_card_eq_zero hν hx).trans
    (eq_nil_of_isStack_of_card_eq_zero hν hy).symm) _ _

end General

/-! ### The algebra of Stendhal diagrams -/

section Algebra

open StendhalAlgebra (Gen dotF crossF upF downF genTop genBottom)
open StendhalDiagramAlgebra (Block idem)

variable (k : Type v) [CommRing k] {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The generator of the algebra of Stendhal diagrams that a local picture is. -/
def pieceGen : (p : Piece lam ν) → p.IsValid → Gen lam ν
  | Sum.inl x, _ => Sum3.in₁ x
  | Sum.inr (Sum.inl x), h => Sum3.in₂ (Sum3.in₀ ⟨x, (neighbours_iff_adjacent x.2 x.1).1 h⟩)
  | Sum.inr (Sum.inr (Sum.inl x)), h => Sum3.in₂ (Sum3.in₁ ⟨x, h⟩)
  | Sum.inr (Sum.inr (Sum.inr x)), h => Sum3.in₂ (Sum3.in₂ ⟨x, h⟩)

/-- The triple along the top of a local picture is the one along the top of its generator. -/
theorem genTop_pieceGen (p : Piece lam ν) (hp : p.IsValid) : genTop (pieceGen p hp) = p.top := by
  rcases p with x | x | x | x <;> rfl

/-- The triple along the bottom of a local picture is the one along the bottom of its
generator. -/
theorem genBottom_pieceGen (p : Piece lam ν) (hp : p.IsValid) :
    genBottom (pieceGen p hp) = p.bottom := by
  rcases p with x | x | x | x <;> rfl

open Classical in
/-- The element of the block of the algebra `T̃̃` of Stendhal diagrams up to isotopy that a
generating piece is: the class of its generator, and zero for a piece that is not a local
picture of a Stendhal diagram. -/
noncomputable def pieceElt (p : Piece lam ν) : Block k lam ν :=
  if h : p.IsValid then StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k (pieceGen p h)) else 0

/-- The element of a local picture is the class of its generator. -/
theorem pieceElt_of_isValid {p : Piece lam ν} (hp : p.IsValid) :
    pieceElt k p = StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k (pieceGen p hp)) :=
  dif_pos hp

/-- The element of a dot is the dot of the algebra. -/
theorem pieceElt_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    pieceElt k (dot a s) = StendhalDiagramAlgebra.mk k lam (dotF a s) :=
  dif_pos trivial

/-- The element of a crossing of two neighbouring black strands is the crossing of the
algebra. -/
theorem pieceElt_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    pieceElt k (cross a s) = StendhalDiagramAlgebra.mk k lam (crossF a s h) :=
  dif_pos ((neighbours_iff_adjacent s a).2 h)

/-- The element of the crossing in which a black strand passes to the left of a red strand. -/
theorem pieceElt_left {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    pieceElt k (left m s t) = StendhalDiagramAlgebra.mk k lam (upF h) :=
  dif_pos h

/-- The element of the crossing in which a black strand passes to the right of a red
strand. -/
theorem pieceElt_right {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    pieceElt k (right m s t) = StendhalDiagramAlgebra.mk k lam (downF h) :=
  dif_pos h

/-- The element of a local picture absorbs the straight diagram of its top triple. -/
theorem idem_top_mul_pieceElt (p : Piece lam ν) (hp : p.IsValid) :
    idem k lam p.top * pieceElt k p = pieceElt k p := by
  rw [pieceElt_of_isValid k hp, ← genTop_pieceGen p hp]
  exact StendhalDiagramAlgebra.idem_genTop_mul_mk k lam _

/-- The element of a local picture absorbs the straight diagram of its bottom triple. -/
theorem pieceElt_mul_idem_bottom (p : Piece lam ν) (hp : p.IsValid) :
    pieceElt k p * idem k lam p.bottom = pieceElt k p := by
  rw [pieceElt_of_isValid k hp, ← genBottom_pieceGen p hp]
  exact StendhalDiagramAlgebra.mk_mul_idem_genBottom k lam _

/-- The product of the elements of a stack, below the straight diagram of its top triple,
absorbs the straight diagram of its bottom triple. -/
theorem idem_mul_prod_mul_idem {w : List (Piece lam ν)} {s t : StendhalTriple lam ν}
    (hw : IsStack w s t) :
    idem k lam t * (w.map (pieceElt k)).prod * idem k lam s =
      idem k lam t * (w.map (pieceElt k)).prod := by
  induction w generalizing t with
  | nil =>
    have hst : s = t := hw
    subst hst
    rw [List.map_nil, List.prod_nil, mul_one, StendhalDiagramAlgebra.idem_mul_idem]
  | cons p w ih =>
    obtain ⟨hp, -, hw'⟩ := hw
    have h1 := pieceElt_mul_idem_bottom k p hp
    have h2 := ih hw'
    rw [List.map_cons, List.prod_cons]
    calc idem k lam t * (pieceElt k p * (w.map (pieceElt k)).prod) * idem k lam s
        = idem k lam t * (pieceElt k p * idem k lam p.bottom * (w.map (pieceElt k)).prod) *
            idem k lam s := by rw [h1]
      _ = idem k lam t * pieceElt k p *
            (idem k lam p.bottom * (w.map (pieceElt k)).prod * idem k lam s) := by
          simp only [mul_assoc]
      _ = idem k lam t * pieceElt k p * (idem k lam p.bottom * (w.map (pieceElt k)).prod) := by
          rw [h2]
      _ = idem k lam t * (pieceElt k p * idem k lam p.bottom * (w.map (pieceElt k)).prod) := by
          simp only [mul_assoc]
      _ = idem k lam t * (pieceElt k p * (w.map (pieceElt k)).prod) := by rw [h1]

/-- Two pieces on different strands commute in the algebra: exchanging their heights does not
change the product of their elements. -/
theorem prod_pieceElt_eq_of_exchange {p q : List (Piece lam ν)} (h : Exchange p q)
    (hp : ∀ x ∈ p, x.IsValid) (hq : ∀ x ∈ q, x.IsValid) :
    (p.map (pieceElt k)).prod = (q.map (pieceElt k)).prod := by
  rcases h with ⟨a, b, s, -, rfl, rfl⟩ | ⟨a, b, s, h1, h2, rfl, rfl⟩ |
    ⟨a, b, s, hab, h1, h2, rfl, rfl⟩ | ⟨b, m, s, t, hb, rfl, rfl⟩ | ⟨b, m, s, t, hb, rfl, rfl⟩ |
    ⟨a, m, s, t, rfl, rfl⟩ | ⟨a, m, s, t, rfl, rfl⟩ | ⟨m, m', s, t, t', u, hm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, hm, rfl, rfl⟩ | ⟨m, m', s, t, t', u, hm, rfl, rfl⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      pieceElt_dot]
    exact StendhalDiagramAlgebra.dot_mul_dot_comm k lam a b s
  · have ha : s.Adjacent a := (neighbours_iff_adjacent s a).1 (hp (cross a s) (by simp))
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      pieceElt_dot, pieceElt_cross k a s ha]
    exact StendhalDiagramAlgebra.cross_mul_dot_far k lam s ha h1 h2
  · have ha : s.Adjacent a := (neighbours_iff_adjacent s a).1 (hq (cross a s) (by simp))
    have hb : s.Adjacent b := (neighbours_iff_adjacent s b).1 (hp (cross b s) (by simp))
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      pieceElt_cross k a s ha, pieceElt_cross k b s hb, pieceElt_cross k a (s.swap b) ha,
      pieceElt_cross k b (s.swap a) hb]
    exact StendhalDiagramAlgebra.cross_mul_cross_far k lam s ha hb hab h1 h2
  · have hst : s.Step m t := hp (left m s t) (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      pieceElt_dot, pieceElt_left k hst]
    exact StendhalDiagramAlgebra.up_mul_dot_far k lam hst fun e => hb (congrArg Fin.val e)
  · have hst : s.Step m t := hp (right m s t) (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      pieceElt_dot, pieceElt_right k hst]
    exact StendhalDiagramAlgebra.down_mul_dot_far k lam hst fun e => hb (congrArg Fin.val e)
  · have hst : s.Step m t := hp (left m s t) (by simp)
    have hst' : (s.swap a).Step m (t.swap a) := hq (left m (s.swap a) (t.swap a)) (by simp)
    have hs : s.Adjacent a := (neighbours_iff_adjacent s a).1 (hq (cross a s) (by simp))
    have ht : t.Adjacent a := (neighbours_iff_adjacent t a).1 (hp (cross a t) (by simp))
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      pieceElt_cross k a s hs, pieceElt_cross k a t ht, pieceElt_left k hst,
      pieceElt_left k hst']
    exact StendhalDiagramAlgebra.cross_mul_up_far k lam hst hst' hs ht
  · have hst : s.Step m t := hp (right m s t) (by simp)
    have hst' : (s.swap a).Step m (t.swap a) := hq (right m (s.swap a) (t.swap a)) (by simp)
    have hs : s.Adjacent a := (neighbours_iff_adjacent s a).1 (hp (cross a s) (by simp))
    have ht : t.Adjacent a := (neighbours_iff_adjacent t a).1 (hq (cross a t) (by simp))
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      pieceElt_cross k a s hs, pieceElt_cross k a t ht, pieceElt_right k hst,
      pieceElt_right k hst']
    exact StendhalDiagramAlgebra.cross_mul_down_far k lam hst hst' hs ht
  · have h1 : s.Step m t := hp (left m s t) (by simp)
    have h2 : t.Step m' u := hp (left m' t u) (by simp)
    have h1' : s.Step m' t' := hq (left m' s t') (by simp)
    have h2' : t'.Step m u := hq (left m t' u) (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      pieceElt_left k h1, pieceElt_left k h2, pieceElt_left k h1', pieceElt_left k h2']
    exact StendhalDiagramAlgebra.up_mul_up_far k lam h1 h2 h1' h2' hm
  · have h1 : s.Step m t := hp (right m s t) (by simp)
    have h2 : t.Step m' u := hp (right m' t u) (by simp)
    have h1' : s.Step m' t' := hq (right m' s t') (by simp)
    have h2' : t'.Step m u := hq (right m t' u) (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      pieceElt_right k h1, pieceElt_right k h2, pieceElt_right k h1', pieceElt_right k h2']
    exact StendhalDiagramAlgebra.down_mul_down_far k lam h1 h2 h1' h2' hm
  · have h1 : s.Step m t := hp (left m s t) (by simp)
    have h2 : u.Step m' t := hp (right m' u t) (by simp)
    have h1' : t'.Step m' s := hq (right m' t' s) (by simp)
    have h2' : t'.Step m u := hq (left m t' u) (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      pieceElt_left k h1, pieceElt_right k h2, pieceElt_right k h1', pieceElt_left k h2']
    exact StendhalDiagramAlgebra.down_mul_up_far k lam h1 h2 h1' h2' hm

/-- The element of the block of the algebra `T̃̃` of Stendhal diagrams up to isotopy that a
Stendhal diagram is: the product of the elements of the pieces of a stack, the upper ones on
the left, below the straight diagram of the triple at the top. -/
noncomputable def toBlock {s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t) :
    Block k lam ν :=
  Quot.lift (fun w : {w : List (Piece lam ν) // IsStack w s t} =>
    idem k lam t * (w.1.map (pieceElt k)).prod)
    (fun w w' h => by
      obtain ⟨u, v, p, q, hpq, hw, hw'⟩ := h
      have e := prod_pieceElt_eq_of_exchange k hpq
        (fun x hx => isValid_of_isStack w.2 x (by rw [hw]; simp [hx]))
        (fun x hx => isValid_of_isStack w'.2 x (by rw [hw']; simp [hx]))
      change idem k lam t * (w.1.map (pieceElt k)).prod =
        idem k lam t * (w'.1.map (pieceElt k)).prod
      rw [hw, hw']
      simp only [List.map_append, List.prod_append, e]) D

/-- The element of the diagram of a stack is the product of the elements of its pieces. -/
theorem toBlock_mk {s t : StendhalTriple lam ν} {w : List (Piece lam ν)}
    (hw : IsStack w s t) :
    toBlock k (StendhalDiagram.mk w hw) = idem k lam t * (w.map (pieceElt k)).prod :=
  rfl

/-- The element of the diagram with straight strands is the idempotent `e(s)` of the
algebra. -/
theorem toBlock_one (s : StendhalTriple lam ν) : toBlock k (one s) = idem k lam s :=
  mul_one _

/-- The element of a diagram absorbs the straight diagram of its bottom triple. -/
theorem toBlock_mul_idem {s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t) :
    toBlock k D * idem k lam s = toBlock k D := by
  obtain ⟨w, hw, rfl⟩ := exists_mk_eq D
  exact idem_mul_prod_mul_idem k hw

/-- The element of a diagram absorbs the straight diagram of its top triple. -/
theorem idem_mul_toBlock {s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t) :
    idem k lam t * toBlock k D = toBlock k D := by
  obtain ⟨w, hw, rfl⟩ := exists_mk_eq D
  rw [toBlock_mk, ← mul_assoc, StendhalDiagramAlgebra.idem_mul_idem]

/-- Stacking diagrams is the product of the algebra `T̃̃`: the element of `D` stacked on `E`
is the product of the elements of `D` and of `E`. -/
theorem toBlock_comp {s t u : StendhalTriple lam ν} (D : StendhalDiagram lam t u)
    (E : StendhalDiagram lam s t) : toBlock k (comp D E) = toBlock k D * toBlock k E := by
  obtain ⟨w, hw, rfl⟩ := exists_mk_eq D
  obtain ⟨w', hw', rfl⟩ := exists_mk_eq E
  rw [comp_mk, toBlock_mk, toBlock_mk, toBlock_mk, List.map_append, List.prod_append,
    ← mul_assoc, ← mul_assoc, idem_mul_prod_mul_idem k hw]

/-- The product in `T̃̃` of the elements of two diagrams is zero when the triple at the bottom
of the first is not the triple at the top of the second. -/
theorem toBlock_mul_toBlock_of_ne {s t t' u : StendhalTriple lam ν}
    (D : StendhalDiagram lam t' u) (E : StendhalDiagram lam s t) (h : t' ≠ t) :
    toBlock k D * toBlock k E = 0 := by
  rw [← toBlock_mul_idem k D, ← idem_mul_toBlock k E, mul_assoc, ← mul_assoc (idem k lam t'),
    StendhalDiagramAlgebra.idem_mul_idem_of_ne k lam h, zero_mul, mul_zero]

/-- The element of the diagram with one dot and straight strands is the dot of the algebra. -/
theorem toBlock_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    toBlock k (StendhalDiagram.mk [dot a s] (isStack_dot a s)) =
      StendhalDiagramAlgebra.mk k lam (dotF a s) := by
  rw [toBlock_mk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    pieceElt_dot]
  exact StendhalDiagramAlgebra.idem_genTop_mul_mk k lam (Sum3.in₁ (a, s))

/-- A local picture on top of a diagram: the element of the piece times the element of the
diagram is the element of the stack with the piece on top. -/
theorem pieceElt_mul_toBlock {s : StendhalTriple lam ν} (p : Piece lam ν) (hp : p.IsValid)
    {w : List (Piece lam ν)} (hw : IsStack w s p.bottom) :
    pieceElt k p * toBlock k (StendhalDiagram.mk w hw) =
      toBlock k (StendhalDiagram.mk (p :: w) ((isStack_cons_iff p w s p.top).2 ⟨hp, rfl, hw⟩)) := by
  rw [toBlock_mk, toBlock_mk, List.map_cons, List.prod_cons, ← mul_assoc, ← mul_assoc,
    pieceElt_mul_idem_bottom k p hp, idem_top_mul_pieceElt k p hp]

/-- A product of generators of a block of `T̃̃`, below a straight diagram, is zero or the
element of a Stendhal diagram. -/
theorem idem_mul_mk_prod (w : List (Gen lam ν)) (t : StendhalTriple lam ν) :
    idem k lam t * StendhalDiagramAlgebra.mk k lam (w.map (FreeAlgebra.ι k)).prod = 0 ∨
      ∃ (s : StendhalTriple lam ν) (D : StendhalDiagram lam s t),
        idem k lam t * StendhalDiagramAlgebra.mk k lam (w.map (FreeAlgebra.ι k)).prod =
          toBlock k D := by
  induction w generalizing t with
  | nil =>
    refine Or.inr ⟨t, one t, ?_⟩
    rw [List.map_nil, List.prod_nil, map_one, mul_one, toBlock_one]
  | cons g w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ← mul_assoc]
    by_cases hg : t = genTop g
    · subst hg
      rw [StendhalDiagramAlgebra.idem_genTop_mul_mk,
        ← StendhalDiagramAlgebra.mk_mul_idem_genBottom k lam g, mul_assoc]
      rcases ih (genBottom g) with h0 | ⟨s, D, hD⟩
      · exact Or.inl (by rw [h0, mul_zero])
      · refine Or.inr ⟨s, ?_⟩
        rw [hD]
        obtain ⟨w', hw', rfl⟩ := exists_mk_eq D
        rcases g with s' | ⟨a, s'⟩ | ⟨⟨a, s'⟩, h⟩ | ⟨⟨m, s', t'⟩, h⟩ | ⟨⟨m, s', t'⟩, h⟩
        · exact ⟨StendhalDiagram.mk w' hw', idem_mul_toBlock k _⟩
        · exact ⟨_, (congrArg (· * _) (pieceElt_dot k a s').symm).trans
            (pieceElt_mul_toBlock k (dot a s') trivial hw')⟩
        · exact ⟨_, (congrArg (· * _) (pieceElt_cross k a s' h).symm).trans
            (pieceElt_mul_toBlock k (cross a s') ((neighbours_iff_adjacent s' a).2 h) hw')⟩
        · exact ⟨_, (congrArg (· * _) (pieceElt_left k h).symm).trans
            (pieceElt_mul_toBlock k (left m s' t') h hw')⟩
        · exact ⟨_, (congrArg (· * _) (pieceElt_right k h).symm).trans
            (pieceElt_mul_toBlock k (right m s' t') h hw')⟩
    · exact Or.inl (by
        rw [StendhalDiagramAlgebraSanity.idem_mul_mk_ι_of_ne k lam g hg, zero_mul])

/-- A block of the algebra `T̃̃` of Stendhal diagrams up to isotopy is spanned by the elements
of the Stendhal diagrams of this file. -/
theorem span_toBlock :
    Submodule.span k {x : Block k lam ν | ∃ (s t : StendhalTriple lam ν)
      (D : StendhalDiagram lam s t), x = toBlock k D} = ⊤ := by
  rw [eq_top_iff, ← StendhalDiagramAlgebraSanity.span_mk_prod k lam ν]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, rfl⟩
  have h1 : StendhalDiagramAlgebra.mk k lam (w.map (FreeAlgebra.ι k)).prod =
      ∑ t : StendhalTriple lam ν,
        idem k lam t * StendhalDiagramAlgebra.mk k lam (w.map (FreeAlgebra.ι k)).prod :=
    ((one_mul _).symm.trans
      (congrArg (· * _) (StendhalDiagramAlgebra.sum_idem k lam).symm)).trans
      (Finset.sum_mul _ _ _)
  change StendhalDiagramAlgebra.mk k lam (w.map (FreeAlgebra.ι k)).prod ∈
    Submodule.span k {x : Block k lam ν | ∃ (s t : StendhalTriple lam ν)
      (D : StendhalDiagram lam s t), x = toBlock k D}
  rw [h1]
  refine Submodule.sum_mem _ fun t _ => ?_
  rcases idem_mul_mk_prod k w t with h0 | ⟨s, D, hD⟩
  · rw [h0]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨s, t, D, hD⟩

end Algebra

/-! ### Examples -/

section Examples

open StendhalTriple

/-- Without red strands all the black strands stand in one block, and any two consecutive ones
are neighbours. -/
theorem neighbours_of_no_red {lam : Fin 0 → I → ℕ} {ν : Multiset I} (s : StendhalTriple lam ν)
    (a : Fin (Multiset.card ν - 1)) : Neighbours s a :=
  (neighbours_iff_adjacent s a).2 fun m => m.elim0

/-- The black strands on the two sides of a red strand are not neighbours. -/
theorem not_neighbours_between (lam : Fin 1 → I → ℕ) (i j : I) :
    ¬ Neighbours (between lam i j) (pos₀ i j) :=
  fun h => (neighbours_iff_adjacent _ _).1 h 0 rfl

/-- The black strands on the two sides of a red strand do not cross: no piece is a crossing of
them. -/
theorem not_isStack_cross_between (lam : Fin 1 → I → ℕ) (i j : I)
    (t : StendhalTriple lam ({i, j} : Multiset I)) :
    ¬ IsStack [cross (pos₀ i j) (between lam i j)] (between lam i j) t :=
  fun h => not_neighbours_between lam i j h.1

/-- The crossing of two black strands with the labels `i` and `j`, without red strands, is a
stack, and at its top the labels are read in the order `j`, `i`. -/
theorem isStack_cross_pair (lam : Fin 0 → I → ℕ) (i j : I) :
    IsStack [cross (pos₀ i j) (pair lam i j)] (pair lam i j)
        ((pair lam i j).swap (pos₀ i j)) ∧
      ∀ x, ((pair lam i j).swap (pos₀ i j)).seq x = ![j, i] x := by
  refine ⟨(isStack_cross_iff _ _ _).2 ⟨neighbours_of_no_red _ _, rfl⟩, fun x => ?_⟩
  have hx : x = ⟨0, Nat.zero_lt_two⟩ ∨ x = ⟨1, Nat.one_lt_two⟩ := by
    rcases x with ⟨_ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hn (by change ¬ n + 2 < 2; omega)
  rcases hx with rfl | rfl <;> rfl

/-- A dot does not slide through a crossing of two black strands with different labels to the
other strand: the dot below the crossing sits on the strand `i`, the dot at the same place
above the crossing on the strand `j`. -/
theorem mk_cross_dot_ne (lam : Fin 0 → I → ℕ) (i j : I) (hij : i ≠ j)
    (h₁ : IsStack [cross (pos₀ i j) (pair lam i j), dot (fst i j) (pair lam i j)]
      (pair lam i j) ((pair lam i j).swap (pos₀ i j)))
    (h₂ : IsStack [dot (fst i j) ((pair lam i j).swap (pos₀ i j)),
      cross (pos₀ i j) (pair lam i j)] (pair lam i j) ((pair lam i j).swap (pos₀ i j))) :
    StendhalDiagram.mk _ h₁ ≠ StendhalDiagram.mk _ h₂ := fun e => by
  have h := dotLabel_eq_of_mk_eq e
  have e2 : Equiv.swap (lo (pos₀ i j)) (hi (pos₀ i j)) (fst i j) = hi (pos₀ i j) :=
    Equiv.swap_apply_left _ _
  simp only [dotLabel, dot, cross, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, zero_add, Multiset.singleton_inj, StendhalTriple.swap, Seq.swap] at h
  exact hij h

/-- The two stacks of `mk_cross_dot_ne` are stacks. -/
theorem isStack_cross_dot_pair (lam : Fin 0 → I → ℕ) (i j : I) :
    IsStack [cross (pos₀ i j) (pair lam i j), dot (fst i j) (pair lam i j)]
        (pair lam i j) ((pair lam i j).swap (pos₀ i j)) ∧
      IsStack [dot (fst i j) ((pair lam i j).swap (pos₀ i j)),
        cross (pos₀ i j) (pair lam i j)] (pair lam i j) ((pair lam i j).swap (pos₀ i j)) :=
  ⟨⟨neighbours_of_no_red _ _, rfl, isStack_dot _ _⟩,
    ⟨trivial, rfl, neighbours_of_no_red _ _, rfl, rfl⟩⟩

/-- Crossings of three neighbouring black strands do not exchange their heights: the first two
strands crossing above the last two is not the last two crossing above the first two. -/
theorem mk_cross_cross_ne (lam : Fin 0 → I → ℕ) (i : I)
    (h₁ : IsStack [cross (tri i 0) (triad lam i), cross (tri i 1) (triad lam i)]
      (triad lam i) (triad lam i))
    (h₂ : IsStack [cross (tri i 1) (triad lam i), cross (tri i 0) (triad lam i)]
      (triad lam i) (triad lam i)) :
    StendhalDiagram.mk _ h₁ ≠ StendhalDiagram.mk _ h₂ := fun e => by
  have h := crossPerm_eq_of_mk_eq e
  have h' := congrArg (fun σ : Equiv.Perm (Fin (Multiset.card ({i, i, i} : Multiset I))) =>
    ((σ (last i) : Fin (Multiset.card ({i, i, i} : Multiset I))) : ℕ)) h
  have hl : ((([cross (tri i 0) (triad lam i), cross (tri i 1) (triad lam i)].map
      crossPerm).prod (last i) : Fin (Multiset.card ({i, i, i} : Multiset I))) : ℕ) = 0 := rfl
  have hr : ((([cross (tri i 1) (triad lam i), cross (tri i 0) (triad lam i)].map
      crossPerm).prod (last i) : Fin (Multiset.card ({i, i, i} : Multiset I))) : ℕ) = 1 := rfl
  exact absurd (hl.symm.trans (h'.trans hr)) (by decide)

/-- The two stacks of `mk_cross_cross_ne` are stacks. -/
theorem isStack_cross_cross_triad (lam : Fin 0 → I → ℕ) (i : I) :
    IsStack [cross (tri i 0) (triad lam i), cross (tri i 1) (triad lam i)]
        (triad lam i) (triad lam i) ∧
      IsStack [cross (tri i 1) (triad lam i), cross (tri i 0) (triad lam i)]
        (triad lam i) (triad lam i) :=
  ⟨⟨neighbours_of_no_red _ _, rfl, neighbours_of_no_red _ _, rfl, rfl⟩,
    ⟨neighbours_of_no_red _ _, rfl, neighbours_of_no_red _ _, rfl, rfl⟩⟩

/-- With one red and one black strand: the dot below the crossing, on the right of the red
strand, and the dot above it, on its left, are stacks between the same triples. -/
theorem isStack_left_dot_one (lam : Fin 1 → I → ℕ) (i : I) :
    IsStack [left 0 (oneRight lam i) (oneLeft lam i), dot (solo i) (oneRight lam i)]
        (oneRight lam i) (oneLeft lam i) ∧
      IsStack [dot (solo i) (oneLeft lam i), left 0 (oneRight lam i) (oneLeft lam i)]
        (oneRight lam i) (oneLeft lam i) :=
  ⟨⟨oneRight_step, rfl, isStack_dot _ _⟩, ⟨trivial, rfl, oneRight_step, rfl, rfl⟩⟩

/-- A dot does not slide through the crossing of its strand with a red strand: the two diagrams
are different, and equal only after a local relation. -/
theorem mk_left_dot_ne (lam : Fin 1 → I → ℕ) (i : I)
    (h₁ : IsStack [left 0 (oneRight lam i) (oneLeft lam i), dot (solo i) (oneRight lam i)]
      (oneRight lam i) (oneLeft lam i))
    (h₂ : IsStack [dot (solo i) (oneLeft lam i), left 0 (oneRight lam i) (oneLeft lam i)]
      (oneRight lam i) (oneLeft lam i)) :
    StendhalDiagram.mk _ h₁ ≠ StendhalDiagram.mk _ h₂ := fun e => by
  have h := dotsLeft_eq_of_mk_eq (0 : Fin 1) e
  have hl : ([left 0 (oneRight lam i) (oneLeft lam i), dot (solo i) (oneRight lam i)].map
      (dotsLeft 0)).sum = 0 := rfl
  have hr : ([dot (solo i) (oneLeft lam i), left 0 (oneRight lam i) (oneLeft lam i)].map
      (dotsLeft 0)).sum = 1 := rfl
  exact absurd (hl.symm.trans (h.trans hr)) (by decide)

/-- With one red and one black strand, the black strand passes to the left of the red strand
and comes back: a stack from the triple with the black strand on the right to itself. -/
theorem isStack_right_left_one (lam : Fin 1 → I → ℕ) (i : I) :
    IsStack [right 0 (oneRight lam i) (oneLeft lam i), left 0 (oneRight lam i) (oneLeft lam i)]
      (oneRight lam i) (oneRight lam i) :=
  ⟨oneRight_step, rfl, oneRight_step, rfl, rfl⟩

/-- A black strand that crosses a red strand and comes back is not the diagram with straight
strands: the two are equal only after a local relation. -/
theorem mk_right_left_ne_one (lam : Fin 1 → I → ℕ) (i : I)
    (h : IsStack [right 0 (oneRight lam i) (oneLeft lam i),
      left 0 (oneRight lam i) (oneLeft lam i)] (oneRight lam i) (oneRight lam i)) :
    StendhalDiagram.mk _ h ≠ one (oneRight lam i) := fun e => by
  have h' := length_eq_of_mk_eq e
  simp at h'

/-- The two diagrams of `mk_left_dot_ne`, with the dot below and above the crossing of its
strand with the red strand, are different elements of the algebra `T̃̃` as well. -/
theorem toBlock_left_dot_ne (k : Type v) [CommRing k] [Nontrivial k] (lam : Fin 1 → I → ℕ)
    (i : I)
    (h₁ : IsStack [left 0 (oneRight lam i) (oneLeft lam i), dot (solo i) (oneRight lam i)]
      (oneRight lam i) (oneLeft lam i))
    (h₂ : IsStack [dot (solo i) (oneLeft lam i), left 0 (oneRight lam i) (oneLeft lam i)]
      (oneRight lam i) (oneLeft lam i)) :
    toBlock k (StendhalDiagram.mk _ h₁) ≠ toBlock k (StendhalDiagram.mk _ h₂) := by
  intro e
  rw [toBlock_mk, toBlock_mk] at e
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pieceElt_dot,
    pieceElt_left k (oneRight_step (lam := lam) (i := i))] at e
  rw [← mul_assoc, ← mul_assoc] at e
  have h1 : StendhalDiagramAlgebra.idem k lam (oneLeft lam i) *
      StendhalDiagramAlgebra.mk k lam
        (StendhalAlgebra.upF (oneRight_step (lam := lam) (i := i))) =
      StendhalDiagramAlgebra.mk k lam (StendhalAlgebra.upF oneRight_step) :=
    StendhalDiagramAlgebra.idem_genTop_mul_mk k lam
      (Sum3.in₂ (Sum3.in₁ ⟨(0, oneRight lam i, oneLeft lam i), oneRight_step⟩))
  have h2 : StendhalDiagramAlgebra.idem k lam (oneLeft lam i) *
      StendhalDiagramAlgebra.mk k lam (StendhalAlgebra.dotF (solo i) (oneLeft lam i)) =
      StendhalDiagramAlgebra.mk k lam (StendhalAlgebra.dotF (solo i) (oneLeft lam i)) :=
    StendhalDiagramAlgebra.idem_genTop_mul_mk k lam (Sum3.in₁ (solo i, oneLeft lam i))
  rw [h1, h2] at e
  exact StendhalDiagramAlgebraSanity.up_mul_dot_ne k lam i (solo i) e

end Examples

end KLR.StendhalDiagramSanity
