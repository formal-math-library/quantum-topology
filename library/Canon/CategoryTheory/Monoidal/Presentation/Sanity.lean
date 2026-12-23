/-
Tests for presentations of braided monoidal categories.
-/
import Canon.CategoryTheory.Monoidal.Presentation
import Canon.CategoryTheory.Monoidal.Presentation.Witnesses.BPRelations
import Canon.Lemmas.CategoryTheory.PROB.RelationModel
import Canon.Lemmas.Kirby.LinkingColouring
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.Basic

/-!
# Tests for presentations of braided monoidal categories

Without operations a word keeps the number of strands and maps to a Kirby diagram, so a crossing
is neither trivial nor its own inverse.  Crossings satisfy the braid relation, and the empty block
crosses strands without effect.  A strand that has just been created passes its neighbours without
a trace, operations on different strands interchange, a word has at most one inverse, and a relation
holds inside larger words and says no more.

The operations and axioms of a braided Hopf algebra, its inverse antipode included, present words in
which the unit absorbs and the product is not commutative.  These words stay congruent in a BP Hopf
algebra, whose operations and axioms present the words that have equal values in every BP Hopf
algebra; one of these axioms, the formula for the copairing, is a consequence of the others.
-/

namespace CategoryTheory.PROB.PresentedTests

/-- No operations. -/
inductive NoOp : ℕ → ℕ → Type

/-- One operation with one input and one output. -/
inductive Dot : ℕ → ℕ → Type
  | dot : Dot 1 1

/-- No relations. -/
def noRel {G : ℕ → ℕ → Type} : ∀ a b : ℕ, Word G a b → Word G a b → Prop :=
  fun _ _ _ _ => False

/-- Applying the operation twice is the identity. -/
inductive Involution : ∀ a b : ℕ, Word Dot a b → Word Dot a b → Prop
  | dot_dot : Involution 1 1 ((Word.op .dot).comp (.op .dot)) (.id 1)

/-- A word without operations, drawn as a Kirby diagram. -/
def draw : {a b : ℕ} → Word NoOp a b → Kirby.KirbyDiagram a b
  | _, _, .id a => .id a
  | _, _, .comp f g => (draw f).comp (draw g)
  | _, _, .tensor f g => (draw f).tensor (draw g)
  | _, _, .braid a b => .crossing a b
  | _, _, .braidInv a b => .crossingInv a b

/-- Identity words are drawn as parallel strands. -/
theorem draw_cast {a b : ℕ} (h : a = b) :
    draw (Word.cast h) = Kirby.KirbyDiagram.strands h := by
  subst h
  rfl

/-- Congruent words without operations give the same tangle. -/
theorem draw_congr {a b : ℕ} {f g : Word NoOp a b} (h : Congr noRel f g) :
    Kirby.KirbyDiagram.TwoDeformation (draw f) (draw g) := by
  induction h with
  | rel h => exact h.elim
  | refl f => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | comp_congr _ _ ih ih' => exact .comp_congr ih ih'
  | tensor_congr _ _ ih ih' => exact .tensor_congr ih ih'
  | id_comp f => exact .id_comp _
  | comp_id f => exact .comp_id _
  | assoc f g h => exact .assoc _ _ _
  | tensor_id a b => exact .tensor_id a b
  | tensor_comp f g f' g' => exact .tensor_comp _ _ _ _
  | tensor_assoc f g h =>
    simp only [draw, draw_cast]
    exact .tensor_assoc _ _ _
  | zero_tensor f =>
    simp only [draw, draw_cast]
    exact .zero_tensor _
  | tensor_zero f => exact .tensor_zero _
  | braid_inv a b => exact .crossing_inv a b
  | inv_braid a b => exact .inv_crossing a b
  | braid_natural f g => exact .crossing_natural _ _
  | braid_add_right a b c =>
    simp only [draw, draw_cast]
    exact .crossing_add_right a b c
  | braid_add_left a b c =>
    simp only [draw, draw_cast]
    exact .crossing_add_left a b c

/-- The charge `1` modulo two, written multiplicatively. -/
abbrev odd : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd 1

/-- A crossing is not the identity. -/
theorem braid_ne_id : ¬ Congr (noRel (G := NoOp)) (Word.braid 1 1) (Word.id 2) := fun h => by
  obtain ⟨u, v, hu, hv, e, e'⟩ := ((draw_congr h).colours_iff
      [(odd, 1), (1, 1)] [(odd, 1), (1, 1)]).2
    ⟨rfl, rfl⟩
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
  obtain ⟨rfl, rfl⟩ := e
  simp only [Kirby.KirbyDiagram.raise_cons, Kirby.KirbyDiagram.raise_nil, List.cons_append,
    List.nil_append, List.cons.injEq, and_true] at e'
  exact absurd e'.2 (by decide)

/-- The braiding is not symmetric: a crossing is not the inverse crossing. -/
theorem braid_ne_braidInv :
    ¬ Congr (noRel (G := NoOp)) (Word.braid 1 1) (Word.braidInv 1 1) := fun h => by
  obtain ⟨u, v, hu, hv, e, e'⟩ := ((draw_congr h).colours_iff
      [(odd, 1), (1, 1)] [(1, odd), (odd, 1)]).1
    ⟨[(odd, 1)], [(1, 1)], rfl, rfl, rfl, rfl⟩
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
  obtain ⟨rfl, rfl⟩ := e
  simp at e'

/-- A strand that crosses the empty block is a plain strand. -/
theorem braid_one_zero : Congr (noRel (G := NoOp)) (Word.braid 1 0) (Word.id 1) :=
  BPRelations.braid_one_zero

/-- The empty block crosses a strand without effect. -/
theorem braid_zero_one : Congr (noRel (G := NoOp)) (Word.braid 0 1) (Word.id 1) :=
  BPRelations.braid_zero_one

/-- Every crossing can be undone by a word. -/
theorem exists_inverse_crossing :
    ∃ w : Word NoOp 2 2, Congr noRel ((Word.braid 1 1).comp w) (Word.id 2) :=
  ⟨.braidInv 1 1, .braid_inv 1 1⟩

/-- The braid relation for three strands, the equation of Yang and Baxter. -/
theorem yang_baxter :
    Congr (noRel (G := NoOp))
      (((Word.braid 1 1).tensor (.id 1)).comp
        (((Word.id 1).tensor (.braid 1 1)).comp ((Word.braid 1 1).tensor (.id 1))))
      (((Word.id 1).tensor (.braid 1 1)).comp
        (((Word.braid 1 1).tensor (.id 1)).comp ((Word.id 1).tensor (.braid 1 1)))) := by
  have h : Congr (noRel (G := NoOp)) (Word.braid 1 2)
      (((Word.braid 1 1).tensor (.id 1)).comp ((Word.id 1).tensor (.braid 1 1))) :=
    (Congr.braid_add_right 1 1 1).trans ((Congr.id_comp _).trans
      (.comp_congr (.refl _) ((Congr.id_comp _).trans (.comp_id _))))
  refine (Congr.assoc _ _ _).symm.trans ((Congr.comp_congr h.symm (.refl _)).trans ?_)
  exact (Congr.braid_natural (Word.id 1) (Word.braid 1 1)).symm.trans (.comp_congr (.refl _) h)

/-- Without operations a word has as many outputs as inputs. -/
theorem word_noOp_balanced : ∀ {a b : ℕ}, Word NoOp a b → a = b
  | _, _, .id _ => rfl
  | _, _, .comp f g => (word_noOp_balanced f).trans (word_noOp_balanced g)
  | _, _, .tensor f g => by rw [word_noOp_balanced f, word_noOp_balanced g]
  | _, _, .braid a b => Nat.add_comm a b
  | _, _, .braidInv a b => Nat.add_comm b a

/-- One operation with no inputs and one output. -/
inductive Create : ℕ → ℕ → Type
  | create : Create 0 1

/-- An operation without inputs creates: there is a word from no strands to two, and none from
two strands to none. -/
theorem create_inputs_outputs :
    Nonempty (Word Create 0 2) ∧ IsEmpty (Word Create 2 0) := by
  refine ⟨⟨(Word.op Create.create).tensor (Word.op Create.create)⟩, ⟨fun w => ?_⟩⟩
  have h : ∀ {a b}, Word Create a b → a ≤ b := by
    intro a b w
    induction w with
    | op g => cases g; omega
    | _ => omega
  exact absurd (h w) (by decide)

/-- A strand that has just been created passes the strand on its right without a trace: the two may
as well not cross. -/
theorem create_slides :
    Congr (noRel (G := Create)) (((Word.op Create.create).tensor (Word.id 1)).comp (.braid 1 1))
      ((Word.id 1).tensor (Word.op Create.create)) :=
  (Congr.braid_natural _ _).trans
    ((Congr.comp_congr BPRelations.braid_zero_one (.refl _)).trans (.id_comp _))

/-- It also passes the strand on its left without a trace. -/
theorem create_slides_right :
    Congr (noRel (G := Create)) (((Word.id 1).tensor (Word.op Create.create)).comp (.braid 1 1))
      ((Word.op Create.create).tensor (Word.id 1)) :=
  (Congr.braid_natural _ _).trans
    ((Congr.comp_congr BPRelations.braid_one_zero (.refl _)).trans (.id_comp _))

/-- A word has at most one inverse: a left inverse is congruent to any right inverse. -/
theorem inverse_unique {G : ℕ → ℕ → Type} {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop} {a b : ℕ}
    {f : Word G a b} {g g' : Word G b a} (h : Congr R (g.comp f) (.id b))
    (h' : Congr R (f.comp g') (.id a)) : Congr R g g' :=
  (Congr.comp_id g).symm.trans <| (Congr.comp_congr (.refl g) h'.symm).trans <|
    (Congr.assoc _ _ _).symm.trans <| (Congr.comp_congr h (.refl g')).trans (.id_comp g')

/-- A relation also holds inside a larger word. -/
theorem involution_whisker :
    Congr Involution (((Word.op Dot.dot).comp (.op .dot)).tensor (.braid 1 1))
      ((Word.id 1).tensor (.braid 1 1)) :=
  .tensor_congr (.rel .dot_dot) (.refl _)

/-- The relation generates no more than it says: a single dot is not the identity. -/
theorem involution_not_trivial : ¬ Congr Involution (Word.op Dot.dot) (Word.id 1) := fun h => by
  let J : ∀ {a b}, Dot a b → List Bool → List Bool → Prop
    | _, _, .dot => fun X Y => ∃ x, X = [x] ∧ Y = [!x]
  have hJ : ∀ {a b} (g : Dot a b) {X Y}, J g X Y → X.length = a ∧ Y.length = b := by
    rintro a b ⟨⟩ X Y ⟨x, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  have hR : ∀ {a b} {f g : Word Dot a b}, Involution a b f g →
      ∀ X Y, Word.eval J f X Y ↔ Word.eval J g X Y := by
    rintro a b f g ⟨⟩ X Y
    constructor
    · rintro ⟨Z, ⟨x, rfl, rfl⟩, y, e, rfl⟩
      simp only [List.cons.injEq, and_true] at e
      exact ⟨by simp [← e], rfl⟩
    · rintro ⟨rfl, hX⟩
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hX
      exact ⟨[!x], ⟨x, rfl, rfl⟩, !x, rfl, by simp⟩
  obtain ⟨x, e, e'⟩ := (Word.eval_congr hJ hR h [true] [true]).2 ⟨rfl, rfl⟩
  simp only [List.cons.injEq, and_true] at e e'
  simp [← e] at e'

/-- Operations on different strands interchange: one after the other is both at once. -/
theorem dots_interchange :
    Congr (noRel (G := Dot)) (((Word.op Dot.dot).tensor (Word.id 1)).comp
      ((Word.id 1).tensor (Word.op Dot.dot))) ((Word.op Dot.dot).tensor (Word.op Dot.dot)) :=
  (Congr.tensor_comp _ _ _ _).symm.trans (.tensor_congr (.comp_id _) (.id_comp _))

/-- Words do not depend on how strands are grouped: a dot on the first of three strands, the other
two being added one after the other or together. -/
theorem dot_tensor_assoc :
    Congr (noRel (G := Dot)) (((Word.op Dot.dot).tensor (Word.id 1)).tensor (Word.id 1))
      ((Word.op Dot.dot).tensor (Word.id 2)) :=
  (Congr.comp_id _).symm.trans <| (Congr.tensor_assoc _ _ _).trans <| (Congr.id_comp _).trans <|
    .tensor_congr (.refl _) (.tensor_id 1 1)

/-- The structure morphisms of a Hopf algebra, as operations with inputs and outputs. -/
inductive HopfOp : ℕ → ℕ → Type
  | mul : HopfOp 2 1
  | unit : HopfOp 0 1
  | comul : HopfOp 1 2
  | counit : HopfOp 1 0
  | antipode : HopfOp 1 1
  | antipodeInv : HopfOp 1 1

/-- The product. -/
abbrev mulW : Word HopfOp 2 1 := .op .mul

/-- The unit. -/
abbrev oneW : Word HopfOp 0 1 := .op .unit

/-- The coproduct. -/
abbrev comulW : Word HopfOp 1 2 := .op .comul

/-- The counit. -/
abbrev counitW : Word HopfOp 1 0 := .op .counit

/-- The antipode. -/
abbrev antipodeW : Word HopfOp 1 1 := .op .antipode

/-- The inverse antipode. -/
abbrev antipodeInvW : Word HopfOp 1 1 := .op .antipodeInv

/-- One strand. -/
abbrev strand : Word HopfOp 1 1 := .id 1

/-- The axioms of a braided Hopf algebra, which present the category freely generated by one. -/
inductive HopfAxiom : ∀ a b : ℕ, Word HopfOp a b → Word HopfOp a b → Prop
  | mul_assoc : HopfAxiom 3 1 ((mulW.tensor strand).comp mulW) ((strand.tensor mulW).comp mulW)
  | one_mul : HopfAxiom 1 1 ((oneW.tensor strand).comp mulW) strand
  | mul_one : HopfAxiom 1 1 ((strand.tensor oneW).comp mulW) strand
  | comul_assoc :
      HopfAxiom 1 3 (comulW.comp (comulW.tensor strand)) (comulW.comp (strand.tensor comulW))
  | counit_comul : HopfAxiom 1 1 (comulW.comp (counitW.tensor strand)) strand
  | comul_counit : HopfAxiom 1 1 (comulW.comp (strand.tensor counitW)) strand
  | mul_comul : HopfAxiom 2 2 (mulW.comp comulW) ((comulW.tensor comulW).comp
      (((strand.tensor (.braid 1 1)).tensor strand).comp (mulW.tensor mulW)))
  | one_comul : HopfAxiom 0 2 (oneW.comp comulW) (oneW.tensor oneW)
  | mul_counit : HopfAxiom 2 0 (mulW.comp counitW) (counitW.tensor counitW)
  | one_counit : HopfAxiom 0 0 (oneW.comp counitW) (.id 0)
  | antipode_left :
      HopfAxiom 1 1 (comulW.comp ((antipodeW.tensor strand).comp mulW)) (counitW.comp oneW)
  | antipode_right :
      HopfAxiom 1 1 (comulW.comp ((strand.tensor antipodeW).comp mulW)) (counitW.comp oneW)
  | antipode_antipodeInv : HopfAxiom 1 1 (antipodeW.comp antipodeInvW) strand
  | antipodeInv_antipode : HopfAxiom 1 1 (antipodeInvW.comp antipodeW) strand

/-- The operations of a group as relations. -/
def hopfRel {K : Type} [Group K] : {a b : ℕ} → HopfOp a b → List K → List K → Prop
  | _, _, .mul => fun X Y => ∃ a b, X = [a, b] ∧ Y = [a * b]
  | _, _, .unit => fun X Y => X = [] ∧ Y = [1]
  | _, _, .comul => fun X Y => ∃ a, X = [a] ∧ Y = [a, a]
  | _, _, .counit => fun X Y => Y = [] ∧ ∃ a, X = [a]
  | _, _, .antipode => fun X Y => ∃ a, X = [a] ∧ Y = [a⁻¹]
  | _, _, .antipodeInv => fun X Y => ∃ a, X = [a] ∧ Y = [a⁻¹]

theorem hopfRel_length {K : Type} [Group K] {a b : ℕ} (g : HopfOp a b) {X Y : List K}
    (h : hopfRel g X Y) : X.length = a ∧ Y.length = b := by
  cases g <;> simp only [hopfRel] at h <;> aesop

/-- Every group is a model of the axioms of a Hopf algebra. -/
theorem hopfRel_axiom {K : Type} [Group K] {a b : ℕ} {f g : Word HopfOp a b}
    (h : HopfAxiom a b f g) :
    ∀ X Y, Word.eval hopfRel (α := K) f X Y ↔ Word.eval hopfRel g X Y := by
  cases h
  all_goals
    intro X Y
    simp only [Word.eval, hopfRel, List.length_eq_one_iff, List.length_eq_zero_iff]
    constructor <;>
    · intro h
      simp [mul_assoc] at h ⊢
      grind

/-- In the presentation of a braided Hopf algebra the axioms hold inside larger words, and they do
not make the product commutative. -/
theorem hopf_presentation :
    Congr HopfAxiom ((((oneW.tensor strand).comp mulW).tensor antipodeW).comp mulW)
        ((strand.tensor antipodeW).comp mulW) ∧
      ¬ Congr HopfAxiom ((Word.braid 1 1).comp mulW) mulW := by
  refine ⟨.comp_congr (.tensor_congr (.rel .one_mul) (.refl _)) (.refl _), fun h => ?_⟩
  obtain ⟨Z, ⟨u, v, hu, hv, e, rfl⟩, c, d, e', e''⟩ :=
    (Word.eval_congr hopfRel_length hopfRel_axiom h
      [Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2]
      [Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2]).2 ⟨_, _, rfl, rfl⟩
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e' e''
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨rfl, rfl⟩ := e'
  revert e''
  decide

/-- The antipode and its inverse fix the unit, as in every Hopf algebra. -/
theorem hopf_antipode_unit :
    Congr HopfAxiom (oneW.comp antipodeW) oneW ∧ Congr HopfAxiom (oneW.comp antipodeInvW) oneW := by
  have h : Congr HopfAxiom (oneW.comp antipodeW) oneW := by
    have e : Congr HopfAxiom (oneW.comp (comulW.comp ((antipodeW.tensor strand).comp mulW)))
        (oneW.comp antipodeW) := by
      refine (Congr.assoc _ _ _).symm.trans
        ((Congr.comp_congr (.rel .one_comul) (.refl _)).trans ?_)
      refine (Congr.assoc _ _ _).symm.trans ((Congr.comp_congr (g' := mulW)
        (f' := (oneW.comp antipodeW).comp (strand.tensor oneW)) ?_ (.refl _)).trans ?_)
      · refine (Congr.tensor_comp _ _ _ _).symm.trans ?_
        refine (Congr.tensor_congr (Congr.comp_id _).symm
          ((Congr.comp_id _).trans (Congr.id_comp _).symm)).trans ?_
        exact (Congr.tensor_comp _ _ _ _).trans (.comp_congr (.tensor_zero _) (.refl _))
      · exact (Congr.assoc _ _ _).trans
          ((Congr.comp_congr (.refl _) (.rel .mul_one)).trans (.comp_id _))
    exact e.symm.trans ((Congr.comp_congr (.refl _) (.rel .antipode_left)).trans
      ((Congr.assoc _ _ _).symm.trans ((Congr.comp_congr (.rel .one_counit) (.refl _)).trans
        (.id_comp _))))
  exact ⟨h, (Congr.comp_congr h.symm (.refl _)).trans ((Congr.assoc _ _ _).trans
    ((Congr.comp_congr (.refl _) (.rel .antipode_antipodeInv)).trans (.comp_id _)))⟩

open FreeBPHopfCat

/-- A word in the structure morphisms of a Hopf algebra, read in a BP Hopf algebra. -/
def readBP : {a b : ℕ} → Word HopfOp a b → Word Op a b
  | _, _, .op .mul => μw
  | _, _, .op .unit => ηw
  | _, _, .op .comul => Δw
  | _, _, .op .counit => εw
  | _, _, .op .antipode => Sw
  | _, _, .op .antipodeInv => S'w
  | _, _, .id a => .id a
  | _, _, .comp f g => (readBP f).comp (readBP g)
  | _, _, .tensor f g => (readBP f).tensor (readBP g)
  | _, _, .braid a b => .braid a b
  | _, _, .braidInv a b => .braidInv a b

/-- Identity words stay identity words. -/
theorem readBP_cast {a b : ℕ} (h : a = b) : readBP (Word.cast h) = Word.cast h := by
  subst h
  rfl

/-- **The functor from the free category on a Hopf algebra.**  Words that are congruent by the
axioms of a Hopf algebra stay congruent in a BP Hopf algebra. -/
theorem bp_congr_of_hopf {a b : ℕ} {f g : Word HopfOp a b} (h : Congr HopfAxiom f g) :
    Congr FreeBPHopfCat.Relation (readBP f) (readBP g) := by
  induction h with
  | rel h =>
    cases h
    case comul_assoc => exact .symm (.rel .comul_assoc)
    all_goals exact .rel (by constructor)
  | refl f => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp_congr _ _ ih ih' => exact .comp_congr ih ih'
  | tensor_congr _ _ ih ih' => exact .tensor_congr ih ih'
  | id_comp f => exact .id_comp _
  | comp_id f => exact .comp_id _
  | assoc f g h => exact .assoc _ _ _
  | tensor_id a b => exact .tensor_id a b
  | tensor_comp f g f' g' => exact .tensor_comp _ _ _ _
  | tensor_assoc f g h =>
    simp only [readBP, readBP_cast]
    exact .tensor_assoc _ _ _
  | zero_tensor f =>
    simp only [readBP, readBP_cast]
    exact .zero_tensor _
  | tensor_zero f => exact .tensor_zero _
  | braid_inv a b => exact .braid_inv a b
  | inv_braid a b => exact .inv_braid a b
  | braid_natural f g => exact .braid_natural _ _
  | braid_add_right a b c =>
    simp only [readBP, readBP_cast]
    exact .braid_add_right a b c
  | braid_add_left a b c =>
    simp only [readBP, readBP_cast]
    exact .braid_add_left a b c

/-- **The category of the source.**  Modulo the axioms of a BP Hopf algebra, two words in its
structure morphisms and the crossings are congruent exactly if they have equal values in every
BP Hopf algebra of every braided monoidal category. -/
theorem bp_congr_iff {a b : ℕ} (f g : Word Op a b) :
    Congr FreeBPHopfCat.Relation f g ↔
      ∀ (C : Type) [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] (X : C)
        (H : BPHopfObj X), Word.interp X H.opInterp f = Word.interp X H.opInterp g :=
  ⟨fun h _ _ _ _ _ H => Word.interp_congr _ _ (H.interp_relation _ _ _ _) h,
    fun h => BPRelations.congr_of_interp (h _ _ bpHopfObj)⟩

/-- The axioms of a BP Hopf algebra other than the formula `(r6)` for the copairing, the only one
whose left side is a bare operation. -/
def withoutCopairingFormula (a b : ℕ) (f g : Word Op a b) : Prop :=
  FreeBPHopfCat.Relation a b f g ∧ ∀ o, f ≠ .op o

/-- The formula `(r6)` for the copairing follows from `(r8)` and the axioms of a Hopf algebra:
leaving it out changes no congruence. -/
theorem copairing_formula_redundant {a b : ℕ} (f g : Word Op a b) :
    Congr withoutCopairingFormula f g ↔ Congr FreeBPHopfCat.Relation f g := by
  refine ⟨BPRelations.congr_mono fun h => .rel h.1, BPRelations.congr_mono fun h => ?_⟩
  cases h
  case copairing_eq =>
    exact BPRelations.copairing_congr (.rel ⟨.one_mul, nofun⟩) (.rel ⟨.mul_one, nofun⟩)
      (.rel ⟨.one_comul, nofun⟩) (.rel ⟨.ribbonInv_ribbon, nofun⟩)
      (.rel ⟨.ribbonInv_comul, nofun⟩)
  all_goals exact .rel ⟨by constructor, nofun⟩

end CategoryTheory.PROB.PresentedTests
