/-
Tests of the generating data, generators and slabs of the word category.
-/
import Canon.Autonomous.Signature
import Canon.Lemmas.Autonomous.WordCat.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tests of `Autonomous.WordCat.Sig`, `Autonomous.WordCat.Gen` and `Autonomous.WordCat.Slab`

An autonomous signature gives data whose labels are the object variables with winding numbers and
whose duality is no involution, its object terms being read as words, and all data with such labels
arise in this way; a closed loop through a box `A → A` does not type there, while it does when
winding numbers are kept modulo two.  A box for each crossing and each pair of labels
gives the pieces of braided diagrams, and the crossings of oriented tangle
diagrams give data with eight boxes.  These have twelve elementary pieces, which are the slabs
without passive strands, and forty-eight slabs with one.  In a monoidal category the cup and the cap
of a label are the coevaluation and the evaluation of an exact pairing of an object with its right
dual, and both zig-zags are identities.

Right duals are Mathlib's: the unit of `x` goes to `x ⊗ xᘁ`.  Selinger's survey calls this object
the left dual `*x`, so the duality of labels lowers his winding numbers by one.
-/

namespace Autonomous.WordCat.Tests

/-- One object variable with its winding numbers, and one box from `x x*` to `x**`. -/
@[reducible] def winding : Sig.{0} where
  Label := ℤ
  dual := ⟨fun n => n - 1, fun n => n + 1, fun n => by simp, fun n => by simp⟩
  Box := Unit
  dom _ := [0, 1]
  cod _ := [2]

/-- Iterated duals of a label may differ: the dual of the dual of the variable is another
label. -/
theorem exists_dual_dual_ne : ∃ (S : Sig.{0}) (x : S.Label), S.dual (S.dual x) ≠ x :=
  ⟨winding, (0 : ℤ), by decide⟩

/-- The data of oriented tangle diagrams: two directions, each the dual of the other, and a box
for each crossing, over or under, with the directions of its two strands. -/
@[reducible] def crossings : Sig.{0} where
  Label := Bool
  dual := ⟨not, not, Bool.not_not, Bool.not_not⟩
  Box := Bool × Bool × Bool
  dom g := [g.2.1, g.2.2]
  cod g := [g.2.2, g.2.1]

/-- Oriented tangle diagrams have twelve elementary pieces: eight crossings, two minima and two
maxima. -/
theorem card_gen_crossings : Nat.card (Gen crossings) = 12 := by
  rw [Nat.card_congr (⟨fun g => match g with
      | .box b => .inl b
      | .cup x => .inr (.inl x)
      | .cap x => .inr (.inr x),
    fun s => match s with
      | .inl b => .box b
      | .inr (.inl x) => .cup x
      | .inr (.inr x) => .cap x,
    fun g => by cases g <;> rfl,
    fun s => by rcases s with b | x | x <;> rfl⟩ :
      Gen crossings ≃ (Bool × Bool × Bool) ⊕ Bool ⊕ Bool)]
  simp [Nat.card_eq_fintype_card]

/-- The twelve pieces with no strand beside them are slabs. -/
theorem card_slab_bare :
    Nat.card {s : Slab crossings // s.left = [] ∧ s.right = []} = 12 := by
  rw [← card_gen_crossings]
  refine Nat.card_congr ⟨fun s => s.1.gen, fun g => ⟨⟨[], g, []⟩, rfl, rfl⟩, ?_, fun g => rfl⟩
  rintro ⟨⟨l, g, r⟩, hl, hr⟩
  simp only at hl hr
  subst hl hr
  rfl

/-- Of the sixty-four ordered pairs of crossings sixteen can be put one above the other, the
upper one taking the strands as the lower one leaves them, and four crossings can be repeated:
those whose two strands have the same direction. -/
theorem card_composable_crossings :
    Nat.card {p : crossings.Box × crossings.Box // crossings.cod p.1 = crossings.dom p.2} = 16 ∧
      Nat.card {g : crossings.Box // crossings.cod g = crossings.dom g} = 4 := by
  constructor <;> (rw [Nat.card_eq_fintype_card]; decide)

/-- The box of the winding data cannot follow itself: it takes a label with its dual and leaves
the double dual. -/
theorem winding_not_composable :
    ¬ ∃ g h : winding.Box, winding.cod g = winding.dom h := by
  simp

/-- One strand beside a piece may be on either side and directed either way. -/
theorem card_slab_one_passive :
    Nat.card {s : Slab crossings // s.left.length + s.right.length = 1} = 48 := by
  rw [Nat.card_congr (β := (Bool × Bool) × Gen crossings)
    ⟨fun s => ((decide (s.1.left.length = 1), (s.1.left ++ s.1.right).headD true), s.1.gen),
     fun p => if p.1.1 then ⟨⟨[p.1.2], p.2, []⟩, rfl⟩ else ⟨⟨[], p.2, [p.1.2]⟩, rfl⟩, ?_, ?_⟩,
    Nat.card_prod, card_gen_crossings]
  · simp [Nat.card_eq_fintype_card]
  · rintro ⟨⟨l, g, r⟩, h⟩
    simp only at h
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> rcases r with _ | ⟨u, _ | ⟨v, r⟩⟩ <;>
      simp at h ⊢
    omega
  · rintro ⟨⟨_ | _, x⟩, g⟩ <;> simp

/-- The boundary words of the cup and the cap: the cup of `x^(3)` creates `x^(3)` and then
`x^(2)`, as the unit of `x**` in the survey, which goes to `x*** ⊗ x**`. -/
theorem cup_winding :
    (Gen.cup (S := winding) 3).cod = [3, 2] ∧ (Gen.cup (S := winding) 3).dom = [] :=
  ⟨rfl, rfl⟩

/-- The cap of `x^(3)` takes `x^(2)` before `x^(3)`, so it never closes the pair that a cup
leaves. -/
theorem cup_cap_winding :
    (Gen.cap (S := winding) 3).dom = [2, 3] ∧
      ∀ x y : winding.Label, (Gen.cap (S := winding) y).dom ≠ (Gen.cup (S := winding) x).cod := by
  refine ⟨rfl, fun x y h => ?_⟩
  simp only [Gen.dom, Gen.cod, List.cons.injEq] at h
  obtain ⟨h₁, h₂, -⟩ := h
  simp at h₁ h₂
  omega

/-- In the diagrams of oriented tangles a cup and a cap each join two strands of opposite
directions, on the sides opposite to each other. -/
theorem cup_cap_crossings (b : Bool) :
    (Gen.cup (S := crossings) b).cod = [b, !b] ∧ (Gen.cap (S := crossings) b).dom = [!b, b] ∧
      (Gen.cap (S := crossings) b).cod = [] :=
  ⟨rfl, rfl, rfl⟩

/-- In Selinger's survey the right dual `A*` of `A` has the unit `I → A* ⊗ A` and the counit
`A ⊗ A* → I`.  These are a cup and a cap of the data as well: his right duals are given by the
inverse of the bijection. -/
theorem cup_cap_dual_symm (S : Sig.{0}) (x : S.Label) :
    (Gen.cup (S.dual.symm x)).cod = [S.dual.symm x, x] ∧
      (Gen.cap (S.dual.symm x)).dom = [x, S.dual.symm x] := by
  simp [Gen.cod, Gen.dom]

/-- The middle words of the two zig-zags agree: a strand made by a cup of `x` is straightened by
the cap of the same `x`, on either side. -/
theorem zigzag_middle (S : Sig.{0}) (x : S.Label) :
    (⟨[], .cup x, [x]⟩ : Slab S).tgt = (⟨[x], .cap x, []⟩ : Slab S).src ∧
      (⟨[S.dual x], .cup x, []⟩ : Slab S).tgt = (⟨[], .cap x, [S.dual x]⟩ : Slab S).src :=
  ⟨rfl, rfl⟩

/-- The zig-zags begin and end at one strand: the cup of `x` is put to the left of `x` and the
cap takes away the last two of the three strands, and in the mirrored order for the dual. -/
theorem zigzag_ends (S : Sig.{0}) (x : S.Label) :
    (⟨[], .cup x, [x]⟩ : Slab S).src = [x] ∧ (⟨[x], .cap x, []⟩ : Slab S).tgt = [x] ∧
      (⟨[S.dual x], .cup x, []⟩ : Slab S).src = [S.dual x] ∧
      (⟨[], .cap x, [S.dual x]⟩ : Slab S).tgt = [S.dual x] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Two slabs with apart generators are made in either order: the box between `5` and `7` and a cup
to the right of `7` give the same word after both. -/
theorem slide_winding :
    (⟨[5], .box (), [7]⟩ : Slab winding).tgt = (⟨[5, 2, 7], .cup 3, []⟩ : Slab winding).src ∧
      (⟨[5, 0, 1, 7], .cup 3, []⟩ : Slab winding).tgt =
        (⟨[5], .box (), [7, 3, 2]⟩ : Slab winding).src ∧
      (⟨[5, 2, 7], .cup 3, []⟩ : Slab winding).tgt =
        (⟨[5], .box (), [7, 3, 2]⟩ : Slab winding).tgt :=
  ⟨rfl, rfl, rfl⟩

/-- A piece has a passive strand on each side at both of its ends: a box from `x x*` to `x**`
between two strands. -/
theorem box_between_winding :
    (⟨[5], .box (), [7]⟩ : Slab winding).src = [5, 0, 1, 7] ∧
      (⟨[5], .box (), [7]⟩ : Slab winding).tgt = [5, 2, 7] :=
  ⟨rfl, rfl⟩

/-- The transpose of a box from `x` to `y` is a path from the dual of `y` to the dual of `x`: the
cup of `x` enters to the right of the dual of `y`, the box acts on the middle strand, and the cap
of `y` closes the first two strands. -/
theorem transpose_path (S : Sig.{0}) (g : S.Box) (x y : S.Label) (hd : S.dom g = [x])
    (hc : S.cod g = [y]) :
    ∃ a b c : Slab S, a.gen = .cup x ∧ b.gen = .box g ∧ c.gen = .cap y ∧
      a.src = [S.dual y] ∧ a.tgt = b.src ∧ b.tgt = c.src ∧ c.tgt = [S.dual x] :=
  ⟨⟨[S.dual y], .cup x, []⟩, ⟨[S.dual y], .box g, [S.dual x]⟩, ⟨[], .cap y, [S.dual x]⟩,
    rfl, rfl, rfl, rfl, by simp [Slab.src, Slab.tgt, Gen.dom, Gen.cod, hd],
    by simp [Slab.src, Slab.tgt, Gen.dom, Gen.cod, hc], rfl⟩

/-- The planar language has no exchange of two strands of its own: without boxes every generator
changes the number of strands by two, so no slab keeps it. -/
theorem length_tgt_ne_length_src_of_isEmpty (S : Sig.{0}) [IsEmpty S.Box] (s : Slab S) :
    s.tgt.length ≠ s.src.length := by
  obtain ⟨l, g, r⟩ := s
  cases g with
  | box b => exact isEmptyElim b
  | cup x => simp [Slab.tgt, Slab.src, Gen.dom, Gen.cod]; omega
  | cap x => simp [Slab.tgt, Slab.src, Gen.dom, Gen.cod]; omega

/-- Without boxes the generators are the units and the counits of the adjunctions between the
labels and their right duals, one of each for every label: a generator with its two boundary
words is the cup or the cap of exactly one label, and every label has both. -/
theorem gen_iff_adjunction_of_isEmpty (S : Sig.{0}) [IsEmpty S.Box] :
    (∀ g : Gen S, ∃! x : S.Label,
      (g.dom = [] ∧ g.cod = [x, S.dual x]) ∨ (g.dom = [S.dual x, x] ∧ g.cod = [])) ∧
    ∀ x : S.Label, (∃ g : Gen S, g.dom = [] ∧ g.cod = [x, S.dual x]) ∧
      ∃ g : Gen S, g.dom = [S.dual x, x] ∧ g.cod = [] := by
  refine ⟨fun g => ?_, fun x => ⟨⟨.cup x, rfl, rfl⟩, .cap x, rfl, rfl⟩⟩
  cases g with
  | box b => exact isEmptyElim b
  | cup x =>
    refine ⟨x, .inl ⟨rfl, rfl⟩, fun y hy => ?_⟩
    simp [Gen.dom, Gen.cod] at hy
    exact hy.symm
  | cap x =>
    refine ⟨x, .inr ⟨rfl, rfl⟩, fun y hy => ?_⟩
    simp [Gen.dom, Gen.cod] at hy
    exact hy.symm

/-- Conversely every box is the middle of a slab between any two words. -/
theorem exists_slab_box (S : Sig.{0}) (l r : List S.Label) (b : S.Box) :
    ∃ s : Slab S, s.src = l ++ (S.dom b ++ r) ∧ s.tgt = l ++ (S.cod b ++ r) :=
  ⟨⟨l, .box b, r⟩, rfl, rfl⟩

universe v

/-- The data of an autonomous signature: its object variables with winding numbers are the labels,
its morphism variables the boxes, and the object terms are read as words.  The survey's right dual
`A*` raises the winding number by one; its left dual `*A`, which stands after `A` in the cup, lowers
it. -/
@[reducible] def ofSignature (T : Signature.{v}) : Sig.{v} where
  Label := T.Obj × ℤ
  dual := ⟨fun p => (p.1, p.2 - 1), fun p => (p.1, p.2 + 1), fun p => by simp, fun p => by simp⟩
  Box := T.Mor
  dom f := (T.dom f).wires
  cod f := (T.cod f).wires

/-- The word of a dual term is the word of the term in reverse order with the dual labels: the
bijection for the survey's left dual, its inverse for the right dual. -/
theorem wires_dual (T : Signature.{v}) (t : ObjTerm T.Obj) :
    t.leftDual.wires = t.wires.reverse.map (ofSignature T).dual ∧
      t.rightDual.wires = t.wires.reverse.map (ofSignature T).dual.symm :=
  ⟨rfl, rfl⟩

/-- Every word of object variables with winding numbers is the word of an object term. -/
theorem exists_wires_eq {V : Type v} (l : List (V × ℤ)) : ∃ t : ObjTerm V, t.wires = l := by
  have key (a : V) (n : ℤ) : ∃ t : ObjTerm V, t.wires = [(a, n)] := by
    induction n with
    | zero => exact ⟨.var a, rfl⟩
    | succ k ih => obtain ⟨t, ht⟩ := ih; exact ⟨t.rightDual, by simp [ObjTerm.wires, ht]⟩
    | pred k ih => obtain ⟨t, ht⟩ := ih; exact ⟨t.leftDual, by simp [ObjTerm.wires, ht]⟩
  induction l with
  | nil => exact ⟨.unit, rfl⟩
  | cons x l ih =>
    obtain ⟨s, hs⟩ := key x.1 x.2
    obtain ⟨t, ht⟩ := ih
    exact ⟨s.tensor t, by simp [ObjTerm.wires, hs, ht]⟩

/-- **Autonomous signatures are a case of the data**: data whose labels are variables with winding
numbers, on which the bijection lowers the winding number, are those of an autonomous signature. -/
theorem exists_signature {V : Type v} (S : Sig.{v}) (e : S.Label ≃ V × ℤ)
    (he : ∀ x, e (S.dual x) = ((e x).1, (e x).2 - 1)) :
    ∃ dom cod : S.Box → ObjTerm V,
      (∀ x, e (S.dual x) = (ofSignature ⟨V, S.Box, dom, cod⟩).dual (e x)) ∧
        ∀ g, (ofSignature ⟨V, S.Box, dom, cod⟩).dom g = (S.dom g).map e ∧
          (ofSignature ⟨V, S.Box, dom, cod⟩).cod g = (S.cod g).map e := by
  choose dom hd using fun g => exists_wires_eq ((S.dom g).map e)
  choose cod hc using fun g => exists_wires_eq ((S.cod g).map e)
  exact ⟨dom, cod, he, fun g => ⟨hd g, hc g⟩⟩

/-- The survey's example of a signature: two object variables `x`, each with `η : I → x* ⊗ x` and
`ε : x ⊗ x* → I`. -/
@[reducible] def unitCounit : Signature.{0} where
  Obj := Bool
  Mor := Bool × Bool
  dom f := if f.1 then .unit else .tensor (.var f.2) (.rightDual (.var f.2))
  cod f := if f.1 then .tensor (.rightDual (.var f.2)) (.var f.2) else .unit

/-- The boxes `η` and `ε` of the example have the boundary words of the cup and the cap of `x*`. -/
theorem unitCounit_words (x : Bool) :
    ((Gen.box (S := ofSignature unitCounit) (true, x)).dom = [] ∧
      (Gen.box (S := ofSignature unitCounit) (true, x)).cod = [(x, 1), (x, 0)] ∧
      (Gen.cup (S := ofSignature unitCounit) (x, 1)).cod = [(x, 1), (x, 0)]) ∧
    ((Gen.box (S := ofSignature unitCounit) (false, x)).dom = [(x, 0), (x, 1)] ∧
      (Gen.cap (S := ofSignature unitCounit) (x, 1)).dom = [(x, 0), (x, 1)] ∧
      (Gen.box (S := ofSignature unitCounit) (false, x)).cod = []) :=
  ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- Every label of the data of a signature is, in exactly one way, an iterated left or right dual
of an object variable. -/
theorem existsUnique_iteratedDual (T : Signature.{v}) (x : T.Obj × ℤ) :
    ∃! q : T.Obj × ℤ, ((ofSignature T).dual.symm ^ q.2) (q.1, 0) = x := by
  have key (n : ℤ) (A : T.Obj) (m : ℤ) :
      ((ofSignature T).dual.symm ^ n) (A, m) = (A, m + n) := by
    induction n generalizing m with
    | zero => simp
    | succ k ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      show ((ofSignature T).dual.symm ^ (k : ℤ)) (A, m + 1) = _
      rw [ih (m + 1)]; congr 1; omega
    | pred k ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply]
      show ((ofSignature T).dual.symm ^ (-(k : ℤ))) (A, m - 1) = _
      rw [ih (m - 1)]; congr 1; omega
  exact ⟨x, (key x.2 x.1 0).trans (by simp), fun q hq => by
    have h := (key q.2 q.1 0).symm.trans hq
    simpa using h⟩

/-- A closed loop through the box `g` is a diagram: `g` sits on the first strand of a cup, and a cap
closes its output with the second strand. -/
def LoopTypes (S : Sig.{v}) (g : S.Box) : Prop :=
  ∃ x y : S.Label, (⟨[], .cup x, []⟩ : Slab S).tgt = (⟨[], .box g, [S.dual x]⟩ : Slab S).src ∧
    (⟨[], .box g, [S.dual x]⟩ : Slab S).tgt = (⟨[], .cap y, []⟩ : Slab S).src

/-- A closed loop through a box `A → t` of a signature is a diagram only if `t` is read as `**A`:
the box may be `A → **A`, and neither `A → A` nor `A → A**`. -/
theorem loopTypes_ofSignature (t : ObjTerm Unit) :
    LoopTypes (ofSignature ⟨Unit, Unit, fun _ => .var (), fun _ => t⟩) () ↔
      t.wires = (ObjTerm.leftDual (.leftDual (.var ()))).wires := by
  simp only [LoopTypes, Slab.src, Slab.tgt, Gen.dom, Gen.cod, ObjTerm.wires, List.nil_append,
    List.append_nil]
  constructor
  · rintro ⟨⟨_, a⟩, ⟨_, b⟩, h₁, h₂⟩
    obtain ⟨w, h⟩ : ∃ w, t.wires = [w] := List.length_eq_one_iff.1 (by
      simpa using congrArg List.length h₂)
    rw [h] at h₂ ⊢
    obtain ⟨_, n⟩ := w
    simp at h₁ h₂ ⊢
    omega
  · intro h
    exact ⟨((), 0), ((), -1), rfl, by rw [h]; rfl⟩

/-- The data of a signature with a box for each crossing of two neighbouring labels, the flag
telling which strand is over. -/
@[reducible] def withCrossings (S : Sig.{v}) : Sig.{v} where
  Label := S.Label
  dual := S.dual
  Box := S.Box ⊕ (S.Label × S.Label × Bool)
  dom := Sum.elim S.dom fun c => [c.1, c.2.1]
  cod := Sum.elim S.cod fun c => [c.2.1, c.1]

/-- The pieces of braided diagrams over a signature are the pieces of the planar calculus and the
crossings, and a crossing exchanges its two labels. -/
theorem nonempty_gen_withCrossings (S : Sig.{v}) :
    ∃ e : Gen (withCrossings S) ≃ Gen S ⊕ (S.Label × S.Label × Bool),
      ∀ x y b, ∃ g, e (.box g) = .inr (x, y, b) ∧ (withCrossings S).dom g = [x, y] ∧
        (withCrossings S).cod g = [y, x] :=
  ⟨⟨fun g => match g with
      | .box (.inl g) => .inl (.box g)
      | .box (.inr c) => .inr c
      | .cup x => .inl (.cup x)
      | .cap x => .inl (.cap x),
    fun g => match g with
      | .inl (.box g) => .box (.inl g)
      | .inl (.cup x) => .cup x
      | .inl (.cap x) => .cap x
      | .inr c => .box (.inr c),
    fun g => by rcases g with (_ | _) | _ | _ <;> rfl,
    fun g => by rcases g with (_ | _ | _) | _ <;> rfl⟩,
    fun x y b => ⟨.inr (x, y, b), rfl, rfl, rfl⟩⟩

/-- When winding numbers are kept modulo two, a box from a label to itself can be closed up. -/
theorem loopTypes_modTwo : LoopTypes
    (⟨Bool, ⟨not, not, Bool.not_not, Bool.not_not⟩, Unit, fun _ => [true], fun _ => [true]⟩ :
      Sig.{0}) () :=
  ⟨true, false, rfl, rfl⟩

section Values

open CategoryTheory MonoidalCategory

universe w

variable {C : Type v} [Category.{w} C] [MonoidalCategory C] {S : Sig.{0}} (F : S.Label → C)

/-- The tensor product of the objects given to the labels of a word. -/
def wordObj : List S.Label → C
  | [] => 𝟙_ C
  | x :: l => F x ⊗ wordObj l

variable [IsEmpty S.Box] [∀ x, ExactPairing (F x) (F (S.dual x))]

/-- The morphism of a generator that has a word at its right: a cup is the coevaluation and a cap
the evaluation. -/
def genHom : (g : Gen S) → (r : List S.Label) → (wordObj F (g.dom ++ r) ⟶ wordObj F (g.cod ++ r))
  | .box g, _ => isEmptyElim g
  | .cup x, r => (λ_ (wordObj F r)).inv ≫ η_ (F x) (F (S.dual x)) ▷ wordObj F r ≫ (α_ _ _ _).hom
  | .cap x, r => (α_ _ _ _).inv ≫ ε_ (F x) (F (S.dual x)) ▷ wordObj F r ≫ (λ_ (wordObj F r)).hom

/-- The morphism of a slab: that of its generator between identities. -/
def slabHom (g : Gen S) (r : List S.Label) :
    (l : List S.Label) → (wordObj F (Slab.src ⟨l, g, r⟩) ⟶ wordObj F (Slab.tgt ⟨l, g, r⟩))
  | [] => genHom F g r
  | x :: l => F x ◁ slabHom g r l

/-- **The pieces have their meaning in every monoidal category**: where the object of each label is
paired exactly with that of the dual label, the latter is Mathlib's right dual, and both zig-zags of
slabs are identities. -/
theorem slabHom_zigzag (x : S.Label) [HasRightDual (F x)] :
    Nonempty (F (S.dual x) ≅ (F x)ᘁ) ∧
      slabHom F (.cup x) [x] [] ≫ slabHom F (.cap x) [] [x] = 𝟙 (wordObj F [x]) ∧
      slabHom F (.cup x) [] [S.dual x] ≫ slabHom F (.cap x) [S.dual x] [] =
        𝟙 (wordObj F [S.dual x]) := by
  refine ⟨⟨rightDualIso (X := F x) inferInstance inferInstance⟩, ?_, ?_⟩
  · calc _ = ((λ_ (F x)).inv ≫ (η_ (F x) (F (S.dual x)) ▷ F x ≫ (α_ _ _ _).hom ≫
            F x ◁ ε_ (F x) (F (S.dual x))) ≫ (ρ_ (F x)).hom) ▷ 𝟙_ C := by
          simp only [slabHom, genHom, wordObj, Gen.dom, Gen.cod]
          monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation]; simp [wordObj]
  · calc _ = ((ρ_ (F (S.dual x))).inv ≫ (F (S.dual x) ◁ η_ (F x) (F (S.dual x)) ≫ (α_ _ _ _).inv ≫
            ε_ (F x) (F (S.dual x)) ▷ F (S.dual x)) ≫ (λ_ (F (S.dual x))).hom) ▷ 𝟙_ C := by
          simp only [slabHom, genHom, wordObj, Gen.dom, Gen.cod]
          monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation]; simp [wordObj]

end Values

end Autonomous.WordCat.Tests
