import Canon.LanglandsStatement.SatakeFunctor.ChainNode
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Part
import Mathlib.Data.Set.Card

/-!
# Tests for the nodes of a chain of modifications

The nodes over convolution and over the exterior product of two inputs with one label each, their
restrictions, and the nodes that lie over the nodes of their parts.

Then the nodes over every operation: a chain of `m` modifications has the bundles `E_0, …, E_m`,
its `i`-th step has `E_{i-1}` and `E_i`, the composite of all steps has `E_0` and `E_m`, and the
order of the nodes is that of restriction of partial functions.
-/

namespace LanglandsStatement.ChainNode.Sanity

universe w

open CategoryTheory InfinityCat FactorisationOperation

/-- Two labels in separate clusters. -/
def apart (s : Bool) : FactorisationColour.{w} where
  size := 1
  cluster := ⊥
  isHecke := s

/-- A pair of single labels. -/
def pair (s t : Bool) : FactorisationOperad.{w} where
  index := FinPtd.of 2
  colour := ![.whole 0 s, .whole 0 t]

/-- One colour. -/
def one (c : FactorisationColour.{w}) : FactorisationOperad.{w} where
  index := FinPtd.of 1
  colour _ := c

/-- The pair has Hecke kind at both positions. -/
theorem pair_isHecke (a : Fin (pair.{w} true true).index.card) :
    ((pair.{w} true true).colour a).isHecke = true := by
  match a with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Convolution: both inputs meet the one cluster, the first before the second. -/
def merge : pair.{w} true true ⟶ one (.whole 1 true) where
  index _ := some (0 : Fin 1)
  label a _ _ _ := a
  reflects a _ _ i i' _ := by
    match a with
    | ⟨0, _⟩ => trivial
    | ⟨1, _⟩ => trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j :=
    ⟨j, congrArg some (Subsingleton.elim (0 : Fin 1) b), ⟨0, Nat.succ_pos _⟩, pair_isHecke j, rfl⟩
  before _ _ a a' := a.val < a'.val
  before_congr _ _ _ _ := rfl
  meets_of_before b j a a' _ := by
    refine ⟨⟨pair_isHecke a, congrArg some (Subsingleton.elim (0 : Fin 1) b),
      ⟨0, Nat.succ_pos _⟩, ?_⟩,
      pair_isHecke a', congrArg some (Subsingleton.elim (0 : Fin 1) b), ⟨0, Nat.succ_pos _⟩, ?_⟩ <;>
      trivial
  acyclic a h := by
    have : ∀ x y, Relation.TransGen (fun a a' => ∃ (_ : Fin 1) (_ : Fin 2), a.val < a'.val) x y →
        (x : Fin 2).val < (y : Fin 2).val := by
      intro x y h
      induction h with
      | single h => obtain ⟨_, _, h⟩ := h; exact h
      | tail _ h ih => obtain ⟨_, _, h⟩ := h; exact ih.trans h
    exact lt_irrefl _ (this a a h)
  before_trans _ _ _ _ _ h h' := lt_trans h h'
  before_total _ _ a a' _ _ h := lt_or_gt_of_ne fun e => h (Fin.ext e)

/-- The exterior product over the locus where the two points differ: no input precedes another. -/
def exterior : pair.{w} true true ⟶ one (apart true) where
  index _ := some (0 : Fin 1)
  label a _ _ _ := a
  reflects a _ _ i i' _ := by
    match a with
    | ⟨0, _⟩ => trivial
    | ⟨1, _⟩ => trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j :=
    ⟨j, congrArg some (Subsingleton.elim (0 : Fin 1) b), ⟨0, Nat.succ_pos _⟩, pair_isHecke j, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total b j a a' := by
    rintro ⟨-, h, i, hi⟩ ⟨-, h', i', hi'⟩ hne
    exact absurd (hi.trans hi'.symm) hne

/-- Convolution of two inputs. -/
def conv : FactorisationOperation.{w} :=
  ⟨pair true true, one (.whole 1 true), merge, (0 : Fin 1)⟩

/-- The exterior product over the locus where the points differ. -/
def outer : FactorisationOperation.{w} :=
  ⟨pair true true, one (apart true), exterior, (0 : Fin 1)⟩

/-- A node over convolution. -/
def convNode (s p : Set (Fin 2)) (hp : p ⊆ s) (U : Set (Fin 2))
    (hU : (1 : Fin 2) ∈ U → (0 : Fin 2) ∈ U) : ChainNode conv.{w} where
  support := s
  punctured := p
  inputs := U
  isHecke := rfl
  punctured_subset := hp
  inputs_subset := fun a _ =>
    ⟨pair_isHecke a, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  mem_of_precedes := fun (a b : Fin 2) ⟨_, h⟩ hb => by
    have h' : a.val < b.val := h
    obtain rfl : a = 0 := Fin.ext (by omega)
    obtain rfl : b = 1 := Fin.ext (by simp at h'; omega)
    exact hU hb

/-- A node over the exterior product. -/
def outerNode (s p : Set (Fin 2)) (hp : p ⊆ s) (U : Set (Fin 2)) : ChainNode outer.{w} where
  support := s
  punctured := p
  inputs := U
  isHecke := rfl
  punctured_subset := hp
  inputs_subset := fun a _ =>
    ⟨pair_isHecke a, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  mem_of_precedes := fun _ _ ⟨_, h⟩ _ => h.elim

/-- Each input reaches the label of the same number. -/
theorem reaches_conv (a : Fin 2) : Reaches conv.{w} a a :=
  ⟨congrArg some (Subsingleton.elim (α := Fin 1) _ _), ⟨0, Nat.succ_pos _⟩, rfl⟩

/-- In convolution the bundles are those before, between and after the two modifications: a set
of inputs occurs when it has the first if it has the second. -/
theorem conv_inputs_iff (U : Set (Fin 2)) :
    (∃ n : ChainNode conv.{w}, n.inputs = U) ↔ ((1 : Fin 2) ∈ U → (0 : Fin 2) ∈ U) := by
  refine ⟨?_, fun h => ⟨convNode Set.univ ∅ (Set.empty_subset _) U h, rfl⟩⟩
  rintro ⟨n, rfl⟩ h
  exact n.mem_of_precedes (0 : Fin 2) (1 : Fin 2) ⟨(0 : Fin 2), (Nat.one_pos : 0 < 1)⟩ h

/-- Nothing is ordered where the points differ, so every set of inputs occurs there. -/
theorem outer_inputs (U : Set (Fin 2)) : ∃ n : ChainNode outer.{w}, n.inputs = U :=
  ⟨outerNode Set.univ ∅ (Set.empty_subset _) U, rfl⟩

/-- On the whole disc the bundles of different sets of inputs are not compared. -/
theorem whole_disc_le_iff (U V : Set (Fin 2)) (hU : (1 : Fin 2) ∈ U → (0 : Fin 2) ∈ U)
    (hV : (1 : Fin 2) ∈ V → (0 : Fin 2) ∈ V) :
    convNode.{w} Set.univ ∅ (Set.empty_subset _) U hU ≤
      convNode Set.univ ∅ (Set.empty_subset _) V hV ↔ U = V := by
  constructor
  · intro h
    ext a
    by_contra ha
    exact (h.2.2 a ha a (reaches_conv a) ⟨a, trivial, trivial⟩ : a ∈ (∅ : Set (Fin 2)))
  · rintro rfl
    exact le_rfl

/-- Every bundle restricts to the punctured disc, where all of them agree, and none comes back. -/
theorem punctured_disc_le (U V : Set (Fin 2)) (hU : (1 : Fin 2) ∈ U → (0 : Fin 2) ∈ U)
    (hV : (1 : Fin 2) ∈ V → (0 : Fin 2) ∈ V) :
    convNode.{w} Set.univ ∅ (Set.empty_subset _) U hU ≤
        convNode Set.univ Set.univ subset_rfl V hV ∧
      convNode.{w} Set.univ Set.univ subset_rfl U hU ≤
        convNode Set.univ Set.univ subset_rfl V hV ∧
      ¬ convNode.{w} Set.univ Set.univ subset_rfl V hV ≤
        convNode Set.univ ∅ (Set.empty_subset _) U hU :=
  ⟨⟨subset_rfl, fun _ h _ => h.elim, fun _ _ _ _ _ => trivial⟩,
    ⟨subset_rfl, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩,
    fun h => (h.2.1 (0 : Fin 2) trivial ⟨(0 : Fin 2), trivial, trivial⟩ :
      (0 : Fin 2) ∈ (∅ : Set (Fin 2)))⟩

/-- The second step is an isomorphism off the second point alone, the first one is not. -/
theorem punctured_at_second_le :
    convNode.{w} Set.univ {1} (Set.subset_univ _) {0} (fun _ => Set.mem_singleton _) ≤
        convNode Set.univ {1} (Set.subset_univ _) Set.univ (fun _ => trivial) ∧
      ¬ convNode.{w} Set.univ {1} (Set.subset_univ _) ∅ (fun h => h.elim) ≤
        convNode Set.univ {1} (Set.subset_univ _) {0} (fun _ => Set.mem_singleton _) := by
  refine ⟨⟨subset_rfl, fun _ h _ => h, fun a ha j hj _ => ?_⟩, fun h => ?_⟩
  · obtain ⟨_, _, rfl⟩ := hj
    match a with
    | ⟨0, _⟩ => exact absurd (iff_of_true rfl trivial) ha
    | ⟨1, _⟩ => rfl
  · exact absurd (h.2.2 (0 : Fin 2) (fun e => (e.2 rfl).elim) (0 : Fin 2) (reaches_conv _)
      ⟨(0 : Fin 2), trivial, trivial⟩ : (0 : Fin 2) = 1) (show (0 : Fin 2) ≠ 1 by decide)

/-- One may look around fewer labels, and cannot go back. -/
theorem fewer_labels_le :
    convNode.{w} Set.univ ∅ (Set.empty_subset _) ∅ id ≤
        convNode {0} ∅ (Set.empty_subset _) ∅ id ∧
      ¬ convNode.{w} {0} ∅ (Set.empty_subset _) ∅ id ≤
        convNode Set.univ ∅ (Set.empty_subset _) ∅ id :=
  ⟨⟨Set.subset_univ _, fun _ h _ => h, fun _ h => absurd Iff.rfl h⟩,
    fun h => absurd (h.1 (Set.mem_univ (1 : Fin 2)) : (1 : Fin 2) = 0)
      (show (1 : Fin 2) ≠ 0 by decide)⟩

/-- Where the points differ a modification at the second is not seen around the first, and one at
the first is. -/
theorem outer_le_near_first :
    outerNode.{w} {0} ∅ (Set.empty_subset _) ∅ ≤ outerNode {0} ∅ (Set.empty_subset _) {1} ∧
      ¬ outerNode.{w} {0} ∅ (Set.empty_subset _) ∅ ≤
        outerNode {0} ∅ (Set.empty_subset _) {0} := by
  refine ⟨⟨subset_rfl, fun _ h _ => h, fun a ha j hj hn => ?_⟩, fun h => ?_⟩
  · obtain ⟨_, _, rfl⟩ := hj
    obtain ⟨i, hi, hc⟩ := hn
    obtain rfl : i = (0 : Fin 2) := hi
    obtain rfl : a = (0 : Fin 2) := hc
    exact absurd (iff_of_false id (fun e : (0 : Fin 2) = 1 => absurd e (by decide))) ha
  · exact (h.2.2 (0 : Fin 2) (fun e => (e.2 rfl).elim) (0 : Fin 2)
      ⟨rfl, ⟨0, Nat.succ_pos _⟩, rfl⟩ ⟨(0 : Fin 2), rfl, rfl⟩ : (0 : Fin 2) ∈ (∅ : Set (Fin 2)))

/-- Where the points differ, the disc around the first alone does not see a puncture at the
second. -/
theorem outer_punctured_le_near_first :
    outerNode.{w} Set.univ {1} (Set.subset_univ _) ∅ ≤
      outerNode {0} ∅ (Set.empty_subset _) ∅ :=
  ⟨Set.subset_univ _, fun (j : Fin 2) hj ⟨i, hi, hc⟩ =>
    absurd (show (1 : Fin 2) = 0 from
      (show j = 1 from hj).symm.trans ((show j = i from hc).trans (show i = (0 : Fin 2) from hi)))
      (show (1 : Fin 2) ≠ 0 by decide),
    fun _ ha => absurd Iff.rfl ha⟩

/-- In one cluster the second modification is seen around the first point. -/
theorem conv_not_le_near_first :
    ¬ convNode.{w} {0} ∅ (Set.empty_subset _) {0} (fun _ => Set.mem_singleton _) ≤
      convNode {0} ∅ (Set.empty_subset _) Set.univ (fun _ => trivial) :=
  fun h => (h.2.2 (1 : Fin 2)
    (fun e => absurd (e.2 trivial : (1 : Fin 2) = 0)
      (show (1 : Fin 2) ≠ 0 by decide))
    (1 : Fin 2) (reaches_conv _) ⟨(0 : Fin 2), rfl, trivial⟩ : (1 : Fin 2) ∈ (∅ : Set (Fin 2)))

/-- A base output has no nodes. -/
theorem isEmpty_of_base_output (ρ : FactorisationOperation.{w})
    (h : (colour ρ).isHecke = false) : IsEmpty (ChainNode ρ) :=
  ⟨fun n => by simp [n.isHecke] at h⟩

/-- An operation with base output. -/
example : IsEmpty (ChainNode
    (⟨one (.whole 0 false), one (.whole 0 false), 𝟙 _, (0 : Fin 1)⟩ :
      FactorisationOperation.{w})) :=
  isEmpty_of_base_output _ rfl

/-- The operation of one of the two inputs. -/
noncomputable def factor (r : Fin 2) : FactorisationOperation.{w} :=
  ⟨pair true true, pair true true, 𝟙 _, r⟩

/-- An input is a part of convolution. -/
noncomputable def toFactor (r : Fin 2) : conv.{w} ⟶ factor r :=
  ⟨𝟙 _, merge, (Category.id_comp _).trans (Category.id_comp merge), rfl⟩

/-- An input is a part of the exterior product. -/
noncomputable def toFactorOuter (r : Fin 2) : outer.{w} ⟶ factor r :=
  ⟨𝟙 _, exterior,
    (Category.id_comp _).trans (Category.id_comp exterior), rfl⟩

/-- A node over the operation of one input, whose bundle is modified or not. -/
noncomputable def factorNode (r : Fin 2) (done : Prop) : ChainNode (factor.{w} r) where
  support := Set.univ
  punctured := ∅
  inputs := {a | a = r ∧ done}
  isHecke := pair_isHecke r
  punctured_subset := Set.empty_subset _
  inputs_subset := fun a ⟨h, _⟩ => ⟨pair_isHecke a, congrArg some h⟩
  mem_of_precedes := fun _ _ ⟨_, h⟩ _ => h.elim

/-- Below an input of an operation of one input is that input. -/
theorem mem_inputsOver_toFactor (r : Fin 2) (U : Set (Fin 2)) (a : Fin 2) :
    a ∈ inputsOver (toFactor.{w} r) U ↔ a = r ∧ r ∈ U := by
  constructor
  · rintro ⟨-, x, hx, hax, hxr⟩
    obtain rfl : a = x := Option.some_injective _ hax
    obtain rfl : a = r := Option.some_injective _ hxr
    exact ⟨rfl, hx⟩
  · rintro ⟨rfl, h⟩
    exact ⟨pair_isHecke a, a, h, rfl, rfl⟩

/-- The first bundle of the second step is the one after the first step, and its second bundle
is the last one. -/
theorem lift_second :
    (lift (toFactor.{w} 1) (factorNode 1 False)).inputs = ({0} : Set (Fin 2)) ∧
      (lift (toFactor.{w} 1) (factorNode 1 True)).inputs = (Set.univ : Set (Fin 2)) := by
  have h0 : (0 : Fin 2) ∈ predecessors conv.{w} (inputsBelow (toFactor 1)) :=
    ⟨fun h => absurd ((mem_inputsOver_toFactor 1 Set.univ _).1 h).1 (by decide), (1 : Fin 2),
      (mem_inputsOver_toFactor 1 Set.univ _).2 ⟨rfl, trivial⟩,
      .single ⟨(0 : Fin 2), (Nat.one_pos : 0 < 1)⟩⟩
  refine ⟨Set.ext fun (a : Fin 2) => ⟨?_, ?_⟩, Set.ext fun (a : Fin 2) => ⟨fun _ => trivial, ?_⟩⟩
  · rintro (h | ⟨h, -⟩)
    · exact ((mem_inputsOver_toFactor 1 _ _).1 h).2.2.elim
    · match a with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => exact absurd ((mem_inputsOver_toFactor 1 Set.univ _).2 ⟨rfl, trivial⟩) h
  · rintro (rfl : a = 0)
    exact Or.inr h0
  · intro
    match a with
    | ⟨0, _⟩ => exact Or.inr h0
    | ⟨1, _⟩ => exact Or.inl ((mem_inputsOver_toFactor 1 _ _).2 ⟨rfl, rfl, trivial⟩)

/-- The first bundle of the first step has no modification. -/
theorem lift_first :
    (lift (toFactor.{w} 0) (factorNode 0 False)).inputs = (∅ : Set (Fin 2)) := by
  refine Set.eq_empty_iff_forall_notMem.2 fun (a : Fin 2) => ?_
  rintro (h | ⟨-, b, hb, hab⟩)
  · exact ((mem_inputsOver_toFactor 0 _ _).1 h).2.2
  · obtain rfl := ((mem_inputsOver_toFactor 0 _ _).1 hb).1
    obtain ⟨c, -, ⟨_, h⟩⟩ := Relation.TransGen.tail'_iff.1 hab
    exact Nat.not_lt_zero _ h

/-- Where the points differ nothing precedes the second step. -/
theorem lift_second_outer :
    (lift (toFactorOuter.{w} 1) (factorNode 1 False)).inputs = (∅ : Set (Fin 2)) := by
  refine Set.eq_empty_iff_forall_notMem.2 fun (a : Fin 2) => ?_
  rintro (⟨-, x, hx, -⟩ | ⟨-, b, -, hab⟩)
  · exact hx.2
  · obtain ⟨c, -, ⟨_, h⟩⟩ := Relation.TransGen.tail'_iff.1 hab
    exact h

/-- The disc around a lifted node is around the label of its input, punctured only there. -/
theorem lift_labels (r : Fin 2) (done : Prop) :
    (lift (toFactor.{w} r) (factorNode r done)).support = ({r} : Set (Fin 2)) ∧
      (lift (toFactor.{w} r) (factorNode r done)).punctured = (∅ : Set (Fin 2)) := by
  refine ⟨Set.ext fun (j : Fin 2) => ⟨?_, ?_⟩, Set.image_empty _⟩
  · rintro ⟨i, -, rfl⟩
    rfl
  · rintro (rfl : j = r)
    exact ⟨⟨0, Nat.succ_pos _⟩, trivial, rfl⟩

/-- When the output is one cluster, the inputs made at two nodes are nested: the nodes carry the
bundles of a single chain, one for each initial segment of the steps. -/
theorem inputs_subset_or_subset {ρ : FactorisationOperation.{w}}
    (hc : ∀ i j, (colour ρ).cluster i j) (n n' : ChainNode ρ) :
    n.inputs ⊆ n'.inputs ∨ n'.inputs ⊆ n.inputs := by
  by_contra h
  obtain ⟨h₁, h₂⟩ := not_or.1 h
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.1 h₁
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.1 h₂
  obtain ⟨hka, hρa⟩ := n.inputs_subset ha
  obtain ⟨hkb, hρb⟩ := n'.inputs_subset hb
  rcases ρ.hom.before_total ρ.root (⟨0, Nat.succ_pos _⟩ : Label ρ) a b
      ⟨hka, hρa, ⟨0, Nat.succ_pos _⟩, hc _ _⟩ ⟨hkb, hρb, ⟨0, Nat.succ_pos _⟩, hc _ _⟩
      (fun e => ha' (e ▸ hb)) with h | h
  · exact ha' (n'.mem_of_precedes a b ⟨_, h⟩ hb)
  · exact hb' (n.mem_of_precedes b a ⟨_, h⟩ ha)

/-- The lift is forced: any node around the labels of the part, with the same inputs below, with
what precedes the part made and what follows it not made, has the same restrictions. -/
theorem lift_equiv_of_between {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ')
    (n : ChainNode ρ') (m : ChainNode ρ) (hs : m.support = labelMap f '' n.support)
    (hp : m.punctured = labelMap f '' n.punctured)
    (hover : ∀ a ∈ inputsBelow f, a ∈ m.inputs ↔ a ∈ inputsOver f n.inputs)
    (hpre : predecessors ρ (inputsBelow f) ⊆ m.inputs)
    (hpost : ∀ a b, a ∉ inputsBelow f → b ∈ inputsBelow f →
      Relation.TransGen (Precedes ρ) b a → a ∉ m.inputs) :
    m ≤ lift f n ∧ lift f n ≤ m := by
  have key : ∀ a j, Reaches ρ a j → Near ρ (labelMap f '' n.support) j →
      (a ∈ m.inputs ↔ a ∈ (lift f n).inputs) := by
    rintro a j hj ⟨_, ⟨l, -, rfl⟩, hl⟩
    by_cases hb : a ∈ inputsBelow f
    · rw [hover a hb]
      exact ⟨Or.inl, fun h => h.elim id fun h => absurd hb h.1⟩
    by_cases hk : a ∈ heckeInputs ρ
    swap
    · exact iff_of_false (fun h => hk (m.inputs_subset h))
        fun h => hk ((lift f n).inputs_subset h)
    obtain ⟨b, -, hbb, -, -, hbj⟩ := exists_mem_inputsBelow_reaches (f := f) n.isHecke l
    obtain ⟨hρb, ib, hib⟩ := hbj
    obtain ⟨hρa, ia, hia⟩ := hj
    rcases ρ.hom.before_total ρ.root j a b ⟨hk.1, hρa, ia, by rw [hia]⟩
        ⟨hbb.1, hρb, ib, by rw [hib]; exact (colour ρ).cluster.symm hl⟩
        (fun e => hb (e ▸ hbb)) with h | h
    · exact iff_of_true (hpre ⟨hb, b, hbb, .single ⟨j, h⟩⟩)
        (Or.inr ⟨hb, b, hbb, .single ⟨j, h⟩⟩)
    · refine iff_of_false (hpost a b hb hbb (.single ⟨j, h⟩)) ?_
      rintro (h' | ⟨-, d, hd, had⟩)
      · exact hb (mem_inputsBelow h')
      · exact hb (mem_inputsBelow_of_between hbb hd (.single ⟨j, h⟩) had)
  refine ⟨⟨hs.symm.subset, fun j hj _ => hp.subset hj, fun a ha j hj hn => ?_⟩,
    ⟨hs.subset, fun j hj _ => hp.symm.subset hj, fun a ha j hj hn => ?_⟩⟩
  · exact absurd (key a j hj hn) ha
  · exact absurd (key a j hj (hs ▸ hn)).symm ha

/-- The lift is a node of that kind: what follows the part is not made at it. -/
theorem notMem_lift_of_follows {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ') (n : ChainNode ρ')
    {a b : Fin ρ.src.index.card} (ha : a ∉ inputsBelow f) (hb : b ∈ inputsBelow f)
    (h : Relation.TransGen (Precedes ρ) b a) : a ∉ (lift f n).inputs := by
  rintro (h' | ⟨-, d, hd, had⟩)
  · exact ha (mem_inputsBelow h')
  · exact ha (mem_inputsBelow_of_between hb hd h had)

/-- The operation of one input made of both. -/
noncomputable def whole : FactorisationOperation.{w} :=
  ⟨one (.whole 1 true), one (.whole 1 true), 𝟙 _, (0 : Fin 1)⟩

/-- The composed modification is a part of convolution. -/
noncomputable def toWhole : conv.{w} ⟶ whole :=
  ⟨merge, 𝟙 _, (congrArg (merge ≫ ·) (Category.id_comp _)).trans (Category.comp_id merge), rfl⟩

/-- Under the composed modification lie the first and the last bundle: the middle one is
forgotten. -/
theorem lift_whole (n : ChainNode whole.{w}) :
    (lift toWhole n).inputs = (∅ : Set (Fin 2)) ∨
      (lift toWhole n).inputs = (Set.univ : Set (Fin 2)) := by
  have hb : ∀ a : Fin 2, a ∈ inputsBelow toWhole.{w} := fun a =>
    ⟨pair_isHecke a, (0 : Fin 1), trivial, rfl, rfl⟩
  by_cases h : (0 : Fin 1) ∈ n.inputs
  · exact Or.inr (Set.eq_univ_of_forall fun a : Fin 2 =>
      Or.inl ⟨pair_isHecke a, (0 : Fin 1), h, rfl, rfl⟩)
  · refine Or.inl (Set.eq_empty_iff_forall_notMem.2 fun a : Fin 2 => ?_)
    rintro (⟨-, x, hx, hax, -⟩ | ⟨ha, -⟩)
    · exact h ((Option.some_injective _ hax) ▸ hx)
    · exact ha (hb a)

/-- Projections compose: lifting along an identity changes nothing, and lifting in two stages and at
once give nodes with the same restrictions. -/
theorem lift_respects_composition {ρ ρ' ρ'' : FactorisationOperation.{w}} (f : ρ ⟶ ρ')
    (g : ρ' ⟶ ρ'') (n : ChainNode ρ'') (m : ChainNode ρ) :
    lift (𝟙 ρ) m = m ∧ lift f (lift g n) ≤ lift (f ≫ g) n ∧ lift (f ≫ g) n ≤ lift f (lift g n) :=
  ⟨lift_id m, (lift_comp_le f g n).2, (lift_comp_le f g n).1⟩

/-- One punctures only where one looks. -/
theorem not_punctured_outside :
    ¬ ∃ n : ChainNode whole.{w}, n.support = (∅ : Set (Fin 2)) ∧ (0 : Fin 2) ∈ n.punctured :=
  fun ⟨n, hs, hp⟩ => Set.eq_empty_iff_forall_notMem.1 hs _ (n.punctured_subset hp)

section Chains

variable {ρ : FactorisationOperation.{w}}

/-- No input comes before itself. -/
theorem not_transGen_self (a : Fin ρ.src.index.card) : ¬ Relation.TransGen (Precedes ρ) a a :=
  fun h => ρ.hom.acyclic a (Relation.TransGen.mono (fun _ _ ⟨j, h⟩ => ⟨ρ.root, j, h⟩) _ _ h)

/-- The node of a set of steps on the whole disc. -/
def wholeDisc (hk : (colour ρ).isHecke = true) (U : Set (Fin ρ.src.index.card))
    (hU : U ⊆ heckeInputs ρ) (hp : ∀ a b, Precedes ρ a b → b ∈ U → a ∈ U) : ChainNode ρ where
  support := Set.univ
  punctured := ∅
  inputs := U
  isHecke := hk
  punctured_subset := Set.empty_subset _
  inputs_subset := hU
  mem_of_precedes := hp

/-- **A chain of `m` modifications has `m + 1` bundles.**  When the points form one cluster, for
every `i` from `0` to the number of steps there is just one set of `i` steps at which there is a
node: the bundles are `E_0, …, E_m`. -/
theorem existsUnique_inputs (hc : ∀ i j, (colour ρ).cluster i j)
    (hk : (colour ρ).isHecke = true) {i : ℕ} (hi : i ≤ (heckeInputs ρ).ncard) :
    ∃! U : Set (Fin ρ.src.index.card), (∃ n : ChainNode ρ, n.inputs = U) ∧ U.ncard = i := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · induction i with
    | zero => exact ⟨∅, ⟨wholeDisc hk ∅ (Set.empty_subset _) fun _ _ _ h => h, rfl⟩,
        Set.ncard_empty _⟩
    | succ i ih =>
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := ih (Nat.le_of_succ_le hi)
      have hne : (heckeInputs ρ \ n.inputs).Nonempty := by
        by_contra h
        have := Set.ncard_le_ncard (Set.sdiff_eq_empty.1 (Set.not_nonempty_iff_eq_empty.1 h))
          (Set.toFinite _)
        omega
      have : IsTrans _ (Relation.TransGen (Precedes ρ)) := ⟨fun _ _ _ => .trans⟩
      have : Std.Irrefl (Relation.TransGen (Precedes ρ)) := ⟨not_transGen_self⟩
      obtain ⟨a, ⟨ha, ha'⟩, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl
        (Relation.TransGen (Precedes ρ))).has_min _ hne
      refine ⟨insert a n.inputs,
        ⟨wholeDisc hk _ (Set.insert_subset ha n.inputs_subset) ?_, rfl⟩, ?_⟩
      · rintro b c hbc (rfl | hc)
        · exact Or.inr (by_contra fun hb =>
            hmin b ⟨(mem_heckeInputs_of_precedes hbc).1, hb⟩ (.single hbc))
        · exact Or.inr (n.mem_of_precedes b c hbc hc)
      · rw [Set.ncard_insert_of_notMem ha' (Set.toFinite _), hn]
  · rintro _ _ ⟨⟨n, rfl⟩, hn⟩ ⟨⟨n', rfl⟩, hn'⟩
    rcases inputs_subset_or_subset hc n n' with h | h
    · exact Set.eq_of_subset_of_ncard_le h (hn'.trans hn.symm).le (Set.toFinite _)
    · exact (Set.eq_of_subset_of_ncard_le h (hn.trans hn'.symm).le (Set.toFinite _)).symm

/-- The operation that consists of one input alone. -/
noncomputable def stepOperation (ρ : FactorisationOperation.{w}) (a : Fin ρ.src.index.card) :
    FactorisationOperation.{w} :=
  ⟨ρ.src, ρ.src, 𝟙 _, a⟩

/-- A Hecke input is a part of the operation, one step of the chain. -/
noncomputable def toStep {a : Fin ρ.src.index.card} (ha : a ∈ heckeInputs ρ) :
    ρ ⟶ stepOperation ρ a :=
  ⟨𝟙 _, ρ.hom, (Category.id_comp _).trans (Category.id_comp _), ha.2⟩

/-- The two bundles of a step are the one where just the earlier steps have been made and the one
where that step has been made too: the projection of a chain to its `i`-th step keeps `E_{i-1}`
and `E_i`. -/
theorem inputs_lift_toStep {a : Fin ρ.src.index.card} (ha : a ∈ heckeInputs ρ)
    (n : ChainNode (stepOperation ρ a)) :
    (lift (toStep ha) n).inputs =
      {b | Relation.TransGen (Precedes ρ) b a ∨ b = a ∧ a ∈ n.inputs} := by
  have hover : ∀ U b, b ∈ inputsOver (toStep ha) U ↔ b = a ∧ a ∈ U := by
    intro U b
    constructor
    · rintro ⟨-, x, hx, hbx, hxa⟩
      obtain rfl : b = x := Option.some_injective _ hbx
      obtain rfl : b = a := Option.some_injective _ hxa
      exact ⟨rfl, hx⟩
    · rintro ⟨rfl, h⟩
      exact ⟨ha.1, b, h, rfl, rfl⟩
  ext b
  constructor
  · rintro (h | ⟨-, c, hc, hbc⟩)
    · exact Or.inr ((hover _ _).1 h)
    · exact Or.inl (((hover _ _).1 hc).1 ▸ hbc)
  · rintro (h | h)
    · refine Or.inr ⟨fun hb => ?_, a, (hover _ _).2 ⟨rfl, trivial⟩, h⟩
      exact not_transGen_self a (((hover _ _).1 hb).1 ▸ h)
    · exact Or.inl ((hover _ _).2 h)

/-- The operation that consists of the output alone. -/
noncomputable def outputOperation (ρ : FactorisationOperation.{w}) : FactorisationOperation.{w} :=
  ⟨ρ.tgt, ρ.tgt, 𝟙 _, ρ.root⟩

/-- The composite of all steps as a part of the operation. -/
noncomputable def toOutput (ρ : FactorisationOperation.{w}) : ρ ⟶ outputOperation ρ :=
  ⟨ρ.hom, 𝟙 _, (congrArg (ρ.hom ≫ ·) (Category.id_comp _)).trans (Category.comp_id ρ.hom), rfl⟩

/-- The two bundles of the composite of all steps are those before and after all of them: the map
that composes a chain keeps `E_0` and `E_n`. -/
theorem inputs_lift_toOutput (n : ChainNode (outputOperation ρ)) :
    (lift (toOutput ρ) n).inputs = {b | b ∈ heckeInputs ρ ∧ ρ.root ∈ n.inputs} := by
  have hover : ∀ U b, b ∈ inputsOver (toOutput ρ) U ↔ b ∈ heckeInputs ρ ∧ ρ.root ∈ U := by
    intro U b
    constructor
    · rintro ⟨hb, x, hx, hbx, hxr⟩
      obtain rfl : x = ρ.root := Option.some_injective _ hxr
      exact ⟨⟨hb, hbx⟩, hx⟩
    · rintro ⟨hb, h⟩
      exact ⟨hb.1, _, h, hb.2, rfl⟩
  ext b
  constructor
  · rintro (h | ⟨hb, c, -, hbc⟩)
    · exact (hover _ _).1 h
    · obtain ⟨d, hd, -⟩ := Relation.TransGen.head'_iff.1 hbc
      exact absurd ((hover Set.univ _).2 ⟨(mem_heckeInputs_of_precedes hd).1, trivial⟩) hb
  · exact fun h => Or.inl ((hover _ _).2 h)

/-- What a node shows near each label that is not punctured: the steps that have been made there. -/
def made (n : ChainNode ρ) (j : Label ρ) : Part (Set (Fin ρ.src.index.card)) :=
  ⟨Near ρ n.support j ∧ j ∉ n.punctured, fun _ => {a ∈ n.inputs | Reaches ρ a j}⟩

/-- One node restricts to another when it looks around more labels and shows the same steps wherever
the other shows any. -/
theorem le_iff_made_le (n n' : ChainNode ρ) :
    n ≤ n' ↔ n'.support ⊆ n.support ∧ made n' ≤ made n := by
  constructor
  · rintro ⟨hs, hp, hi⟩
    refine ⟨hs, fun j s ⟨⟨⟨i, hi', hij⟩, hj⟩, hs'⟩ => ?_⟩
    subst hs'
    refine ⟨⟨⟨i, hs hi', hij⟩, fun h => hj (hp j h ⟨i, hi', hij⟩)⟩, Set.ext fun a => ?_⟩
    refine and_congr_left fun ha => ?_
    by_contra h
    exact hj (hi a h j ha ⟨i, hi', hij⟩)
  · rintro ⟨hs, h⟩
    have key : ∀ j, Near ρ n'.support j → j ∉ n'.punctured →
        ∃ _ : Near ρ n.support j ∧ j ∉ n.punctured,
          {a ∈ n.inputs | Reaches ρ a j} = {a ∈ n'.inputs | Reaches ρ a j} :=
      fun j hn hj => h j _ ⟨⟨hn, hj⟩, rfl⟩
    refine ⟨hs, fun j hj hn => by_contra fun h' => (key j hn h').1.2 hj,
      fun a ha j hj hn => by_contra fun h' => ha ?_⟩
    obtain ⟨-, e⟩ := key j hn h'
    exact ⟨fun h => ((Set.ext_iff.1 e a).1 ⟨h, hj⟩).1, fun h => ((Set.ext_iff.1 e a).2 ⟨h, hj⟩).1⟩

end Chains

end LanglandsStatement.ChainNode.Sanity
