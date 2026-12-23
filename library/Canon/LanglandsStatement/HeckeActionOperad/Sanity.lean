import Canon.LanglandsStatement.HeckeActionOperad
import Canon.Lemmas.LanglandsTheory.HeckeActionOperad.LeftModules
import Canon.Lemmas.LanglandsTheory.HeckeActionOperad.Operators

/-!
# Tests for the operad of Hecke actions

The Hecke functor of a one-label colour, an action composed after another, pullback along a
projection, the action of a scalar and of a base colour, and what is not an operation: a colour
with two clusters acting.  The factorisation part keeps the colours that do not act, with their
labels and order, and restores every operation of the factorisation operad.

A map is a family of operations, one for each colour of its target: this is the category of
operators of a coloured operad, on the tuples with exactly one module colour.  The operations of
modules alone are the maps of their labels.  On colours with one label and a module with one label
it is the part of Lurie's category of left modules with one module point, without nullary
operations.
-/

namespace LanglandsStatement.HeckeActionOperad.Sanity

universe w

open CategoryTheory InfinityCat

/-- Hecke or base colours with one label each, one for each entry of a list. -/
def tuple (n : ℕ) (hecke : Bool) : FactorisationOperad.{w} where
  index := FinPtd.of n
  colour _ := .whole 0 hecke

/-- An object with `n` colours of one label, `s` scalars and a module with `m` labels. -/
def obj (n : ℕ) (hecke : Bool) (s m : ℕ) : HeckeActionOperad.{w} where
  points := tuple n hecke
  scalars := MarkedFin.of s
  size := m

/-- The map of factorisation parts that forgets every position. -/
def forget (n : ℕ) (hecke : Bool) (k : Bool) : tuple.{w} n hecke ⟶ tuple.{w} 0 k where
  index _ := none
  label _ _ h := nomatch h
  reflects _ _ h := nomatch h
  isHecke_eq_false _ _ h := nomatch h
  exists_eq_label b := Fin.elim0 b
  before b := Fin.elim0 b
  before_congr b := Fin.elim0 b
  meets_of_before b := Fin.elim0 b
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => Fin.elim0 hs.1.choose
  before_trans b := Fin.elim0 b
  before_total b := Fin.elim0 b

/-- Forget every scalar by letting it act. -/
def allAct (s : ℕ) : MarkedFin.of.{w} (ι := Unit) s ⟶ MarkedFin.of 0 :=
  fun _ => MarkedPos.marked ()

/-- The Hecke functor of one label: the colour acts on the module without labels. -/
def hecke : obj.{w} 1 true 0 0 ⟶ obj 0 true 0 1 where
  points := forget 1 true true
  scalars := allAct.{w} 0
  act _ := some fun _ => (0 : Fin 1)
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- Two colours act in their order: the iterated Hecke functor. -/
def iterated : obj.{w} 2 true 0 0 ⟶ obj 0 true 0 2 where
  points := forget 2 true true
  scalars := allAct.{w} 0
  act a := some fun _ => a
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before a a' := a.val < a'.val
  acting_of_before _ _ _ := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  before_irrefl _ h := lt_irrefl _ h
  before_trans _ _ _ h h' := lt_trans h h'
  before_total _ _ _ _ h := lt_or_gt_of_ne fun e => h (Fin.ext e)

/-- The module alone, with a map of its labels. -/
def relabel {m n : ℕ} (l : Fin m → Fin n) : obj.{w} 0 true 0 m ⟶ obj 0 true 0 n where
  points := forget 0 true true
  scalars := allAct.{w} 0
  act a := Fin.elim0 a
  index_of_act a := Fin.elim0 a
  cluster_of_act a := Fin.elim0 a
  label := l
  before a := Fin.elim0 a
  acting_of_before a := Fin.elim0 a
  before_irrefl a := Fin.elim0 a
  before_trans a := Fin.elim0 a
  before_total a := Fin.elim0 a

/-- A base colour of one label acts without being ordered. -/
def baseAction : obj.{w} 2 false 0 1 ⟶ obj 0 false 0 1 where
  points := forget 2 false false
  scalars := allAct.{w} 0
  act _ := some fun _ => (0 : Fin 1)
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.2

/-- A scalar acts on the module. -/
def scalarAction : obj.{w} 0 true 1 0 ⟶ obj 0 true 0 0 where
  points := forget 0 true true
  scalars := allAct.{w} 1
  act a := Fin.elim0 a
  index_of_act a := Fin.elim0 a
  cluster_of_act a := Fin.elim0 a
  label := id
  before a := Fin.elim0 a
  acting_of_before a := Fin.elim0 a
  before_irrefl a := Fin.elim0 a
  before_trans a := Fin.elim0 a
  before_total a := Fin.elim0 a

/-- The first colour acts and the second is kept. -/
def firstActs : obj.{w} 2 true 0 0 ⟶ obj 1 true 0 2 where
  points :=
    { index := fun a : Fin 2 => if a = 0 then none else some (0 : Fin 1)
      label := fun _ _ _ _ => (0 : Fin 1)
      reflects := fun _ _ _ _ _ _ => trivial
      isHecke_eq_false := fun _ _ _ h => nomatch h
      exists_eq_label := fun b _ j =>
        ⟨(1 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) 0 b), (0 : Fin 1), rfl,
          Subsingleton.elim (α := Fin 1) _ j⟩
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun a h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun b j a a' ha ha' hne => by
        obtain ⟨-, h, -⟩ := ha
        obtain ⟨-, h', -⟩ := ha'
        refine absurd ?_ hne
        have key : ∀ x : Fin 2, (if x = 0 then none else some (0 : Fin 1)) = some b → x = 1 :=
          Fin.forall_fin_two.2 ⟨fun e => (nomatch (if_pos rfl).symm.trans e), fun _ => rfl⟩
        exact (key a h).trans (key a' h').symm }
  scalars := fun i => Fin.elim0 i
  act (a : Fin 2) := if a = 0 then some fun _ => (0 : Fin 2) else none
  index_of_act (a : Fin 2) h := if_pos (by_contra fun hn => by simp [if_neg hn] at h)
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' h h' hne := by
    refine absurd ?_ hne
    have key : ∀ x : Fin 2, (if x = 0 then some fun _ => (0 : Fin 2) else none :
        Option (Fin 1 → Fin 2)).isSome → x = 0 :=
      Fin.forall_fin_two.2 ⟨fun _ => rfl, fun e => by simp at e⟩
    exact (key a h.1).trans (key a' h'.1).symm

/-- The kept colour acts at the second label. -/
def thenActs : obj.{w} 1 true 0 2 ⟶ obj 0 true 0 2 where
  points := forget 1 true true
  scalars := allAct.{w} 0
  act _ := some fun _ => (1 : Fin 2)
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- In a composite the colour that acts first stays first, as in the iterated Hecke functor. -/
theorem first_before_second :
    Hom.before (firstActs.{w} ≫ thenActs) (0 : Fin 2) (1 : Fin 2) ∧
      ¬ Hom.before (firstActs.{w} ≫ thenActs) (1 : Fin 2) (0 : Fin 2) := by
  have h : Hom.before (firstActs.{w} ≫ thenActs) (0 : Fin 2) (1 : Fin 2) := by
    refine ((firstActs.{w} ≫ thenActs).before_total (0 : Fin 2) (1 : Fin 2) ⟨?_, rfl⟩ ⟨?_, rfl⟩
      (fun e => nomatch congrArg Fin.val e)).resolve_right ?_
    · exact (isSome_compAct firstActs thenActs _).2 (Or.inl (congrArg Option.isSome (if_pos rfl)))
    · exact (isSome_compAct firstActs thenActs _).2
        (Or.inr ⟨(0 : Fin 1), if_neg (fun e : (1 : Fin 2) = 0 => nomatch congrArg Fin.val e), rfl⟩)
    rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', -, h, -⟩⟩
    all_goals simp [firstActs] at h
  exact ⟨h, fun h' => Hom.before_irrefl _ _ (Hom.before_trans _ _ _ _ h h')⟩

/-- Projections, base actions and scalar actions are operations; the scalar goes to the
module. -/
theorem scalar_acts :
    toFinPtd.map scalarAction.{w} (0 : Fin 2) = some (0 : Fin 1) :=
  rfl

/-- A colour that acts goes to the module, and the module to the module. -/
theorem hecke_positions :
    toFinPtd.map hecke.{w} (0 : Fin 2) = some (0 : Fin 1) ∧
      toFinPtd.map hecke.{w} (1 : Fin 2) = some (0 : Fin 1) :=
  ⟨rfl, rfl⟩

/-- What goes to the module is the module itself and what acts on it: Hecke colours, base colours
and scalars. -/
theorem toFinPtd_eq_module_iff {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y) :
    toFinPtd.map f (Fin.last (X.points.index.card + X.scalars.card)) =
        some (Fin.last (Y.points.index.card + Y.scalars.card)) ∧
      (∀ a, toFinPtd.map f (Fin.castAdd (X.scalars.card + 1) a) =
        some (Fin.last (Y.points.index.card + Y.scalars.card)) ↔ (Hom.act f a).isSome) ∧
      ∀ i : Fin X.scalars.card, toFinPtd.map f (Fin.natAdd _ i.castSucc) =
        some (Fin.last (Y.points.index.card + Y.scalars.card)) ↔
          Hom.scalars f i = MarkedPos.marked () := by
  refine ⟨?_, fun a => ?_, fun i => ?_⟩
  · change positionsMap f (Fin.natAdd _ (Fin.last _)) = _
    rw [positionsMap, Fin.addCases_right]
    simp [MarkedPos.keepMap]
  · change positionsMap f _ = _ ↔ _
    rw [positionsMap, Fin.addCases_left]
    by_cases h : (f.act a).isSome
    · rw [if_pos h]
      exact iff_of_true rfl h
    · rw [if_neg h]
      refine iff_of_false ?_ h
      rcases f.points.index a with _ | b
      · exact fun e => nomatch e
      · exact fun e => absurd (congrArg Fin.val (Option.some_injective _ e)) (by simp; omega)
  · change positionsMap f _ = _ ↔ _
    rw [positionsMap, Fin.addCases_right, MarkedPos.keepMap, Fin.lastCases_castSucc]
    rcases f.scalars i with _ | ⟨⟩ | k
    · exact iff_of_false (fun e => nomatch e) fun e => nomatch e
    · exact iff_of_true rfl rfl
    · refine iff_of_false (fun e => ?_) fun e => nomatch e
      exact absurd (congrArg Fin.val (Option.some_injective _ e)) (by simp; omega)

/-- The factorisation part forgets a colour that acts. -/
theorem algebraPart_hecke (a : Fin 1) : (algebraPart.map hecke.{w}).index a = none :=
  rfl

/-- Two distinct acting Hecke colours are comparable. -/
theorem iterated_ordered : Hom.before iterated.{w} (0 : Fin 2) (1 : Fin 2) :=
  Nat.zero_lt_one

/-- Two Hecke colours that act are always compared, in every operation. -/
theorem acting_compared (f : obj.{w} 2 true 0 0 ⟶ obj 0 true 0 2)
    (h : ∀ a : Fin 2, (Hom.act f a).isSome) :
    Hom.before f (0 : Fin 2) (1 : Fin 2) ∨ Hom.before f (1 : Fin 2) (0 : Fin 2) :=
  Hom.before_total f _ _ ⟨h 0, rfl⟩ ⟨h 1, rfl⟩ fun e : (0 : Fin 2) = 1 => nomatch congrArg Fin.val e

/-- Two labels in separate clusters. -/
def apartObj : HeckeActionOperad.{w} where
  points := ⟨FinPtd.of 1, fun _ => ⟨1, ⊥, true⟩⟩
  scalars := MarkedFin.of 0
  size := 0

/-- A colour with two clusters does not act. -/
theorem not_act_two_clusters {Y : HeckeActionOperad.{w}} (f : apartObj.{w} ⟶ Y)
    (a : Fin apartObj.{w}.points.index.card) : Hom.act f a = none := by
  rcases h : Hom.act f a with _ | l
  · rfl
  · exact absurd (Hom.cluster_of_act f a (h ▸ rfl) (0 : Fin 2) (1 : Fin 2))
      (fun e : (0 : Fin 2) = 1 => nomatch congrArg Fin.val e)

/-- One Hecke colour with two labels in one cluster, and the module. -/
def whole : HeckeActionOperad.{w} where
  points := ⟨FinPtd.of 1, fun _ => .whole 1 true⟩
  scalars := MarkedFin.of 0
  size := 0

/-- Convolution of two colours of one label, beside the module. -/
def convolution : obj.{w} 2 true 0 0 ⟶ whole where
  points :=
    { index := fun _ => some (0 : Fin 1)
      label := fun a _ _ _ => a
      reflects := fun _ _ _ i i' _ => Subsingleton.elim (α := Fin 1) i i' ▸ Setoid.refl' _ i
      isHecke_eq_false := fun _ _ _ h => nomatch h
      exists_eq_label := fun b _ j =>
        ⟨j, congrArg some (Subsingleton.elim (α := Fin 1) 0 b), (0 : Fin 1), rfl, rfl⟩
      before := fun _ _ a a' => a.val < a'.val
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun b _ _ _ _ =>
        ⟨⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) 0 b), (0 : Fin 1), trivial⟩,
          rfl, congrArg some (Subsingleton.elim (α := Fin 1) 0 b), (0 : Fin 1), trivial⟩
      acyclic := fun a h => by
        have : ∀ x y : Fin 2, Relation.TransGen (fun a a' : Fin 2 => ∃ (_ : Fin 1) (_ : Fin 2),
            a.val < a'.val) x y → x.val < y.val := fun x y h => by
          induction h with
          | single h => exact h.choose_spec.choose_spec
          | tail _ h ih => exact ih.trans h.choose_spec.choose_spec
        exact lt_irrefl _ (this a a h)
      before_trans := fun _ _ _ _ _ h h' => lt_trans h h'
      before_total := fun _ _ a a' _ _ h => lt_or_gt_of_ne fun e => h (Fin.ext e) }
  scalars := fun i => Fin.elim0 i
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

/-- The colour with two labels acts. -/
def wholeActs : whole.{w} ⟶ obj 0 true 0 2 where
  points :=
    { index := fun _ => none
      label := fun _ _ h => nomatch h
      reflects := fun _ _ h => nomatch h
      isHecke_eq_false := fun _ _ h => nomatch h
      exists_eq_label := fun b => Fin.elim0 b
      before := fun b => Fin.elim0 b
      before_congr := fun b => Fin.elim0 b
      meets_of_before := fun b => Fin.elim0 b
      acyclic := fun _ h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => Fin.elim0 hs.1.choose
      before_trans := fun b => Fin.elim0 b
      before_total := fun b => Fin.elim0 b }
  scalars := allAct.{w} 0
  act _ := some id
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- The iterated Hecke functor is the Hecke functor of the convolution. -/
theorem convolution_then_act : convolution.{w} ≫ wholeActs = iterated := by
  have hc : ∀ a, compAct convolution.{w} wholeActs a = some fun _ => a := fun a => by
    rw [compAct_of_index convolution wholeActs (a := a) (b := (0 : Fin 1)) rfl]
    rfl
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun a => rfl) (fun a b => Fin.elim0 b)
    fun b => Fin.elim0 b) (funext fun i => Fin.elim0 i) hc (funext fun i => Fin.elim0 i)
    fun a a' => ⟨?_, fun h => ?_⟩
  · rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', -, -, h | ⟨-, j, h⟩⟩⟩
    · exact nomatch h
    · exact nomatch h
    · exact h.elim
    · exact h
  · exact ⟨⟨(congrArg Option.isSome (hc a)).trans rfl, rfl⟩,
      ⟨(congrArg Option.isSome (hc a')).trans rfl, rfl⟩,
      Or.inr (Or.inr ⟨(0 : Fin 1), (0 : Fin 1), rfl, rfl, Or.inr ⟨rfl, (0 : Fin 2), h⟩⟩)⟩

/-- Two points of the bundles may become one: pullback along the diagonal. -/
theorem exists_diagonal :
    ∃ (X Y : HeckeActionOperad.{w}) (f : X ⟶ Y), X.points.index.card = 0 ∧ X.size = 2 ∧
      Y.size = 1 ∧ ∀ i j, f.label i = f.label j :=
  ⟨_, _, relabel (m := 2) fun _ => (0 : Fin 1), rfl, rfl, rfl, fun _ _ => rfl⟩

/-- A point may be added to bundles without points: pullback along the projection. -/
theorem exists_projection :
    ∃ (X Y : HeckeActionOperad.{w}) (_ : X ⟶ Y), X.points.index.card = 0 ∧ X.size = 0 ∧
      Y.size = 1 :=
  ⟨_, _, relabel (m := 0) (n := 1) Fin.elim0, rfl, rfl, rfl⟩

/-- The operations of modules alone are all the maps of their labels: points of the bundles may also
be exchanged. -/
theorem bijective_label (m n : ℕ) :
    Function.Bijective fun f : obj.{w} 0 true 0 m ⟶ obj 0 true 0 n => f.label :=
  ⟨fun _ _ h => Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun a => Fin.elim0 a)
    (fun a => Fin.elim0 a) fun b => Fin.elim0 b) (funext fun i => Fin.elim0 i)
    (fun a => Fin.elim0 a) h fun a => Fin.elim0 a, fun l => ⟨relabel l, rfl⟩⟩

/-- Two base colours act on the module at once, neither before the other. -/
theorem exists_unordered_base_action :
    ∃ (X Y : HeckeActionOperad.{w}) (f : X ⟶ Y), X.points.index.card = 2 ∧
      (∀ a, (f.act a).isSome) ∧ ∀ a a', ¬ f.before a a' :=
  ⟨_, _, baseAction, rfl, fun _ => rfl, fun _ _ h => h⟩

/-- A scalar may act on the bundles without points. -/
theorem exists_scalar_action :
    ∃ (X Y : HeckeActionOperad.{w}) (f : X ⟶ Y), X.size = 0 ∧ Y.size = 0 ∧
      X.scalars.card = 1 ∧ ∀ i, f.scalars i = MarkedPos.marked () :=
  ⟨_, _, scalarAction, rfl, rfl, rfl, fun _ => rfl⟩

/-- A map of colours beside the module without labels, none acting. -/
def besideMap {P Q : FactorisationOperad.{w}} (f : P ⟶ Q) :
    (⟨P, MarkedFin.of 0, 0⟩ : HeckeActionOperad.{w}) ⟶ ⟨Q, MarkedFin.of 0, 0⟩ where
  points := f
  scalars := fun i => Fin.elim0 i
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

lemma compAct_besideMap {P Q R : FactorisationOperad.{w}} (f : P ⟶ Q) (g : Q ⟶ R)
    (a : Fin P.index.card) : compAct (besideMap f) (besideMap g) a = none := by
  rcases h : f.index a with _ | b
  · exact compAct_of_none (besideMap f) (besideMap g) h
  · exact compAct_of_index (besideMap f) (besideMap g) h

/-- The factorisation part restores every operation on colours: it has a section. -/
theorem exists_section_algebraPart :
    ∃ s : FactorisationOperad.{w} ⥤ HeckeActionOperad.{w}, s ⋙ algebraPart = 𝟭 _ :=
  ⟨{ obj := fun P => ⟨P, MarkedFin.of 0, 0⟩
     map := besideMap
     map_id := fun _ =>
      Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl fun _ _ => Iff.rfl
     map_comp := fun f g =>
      Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun a => (compAct_besideMap f g a).symm) rfl
        fun a _ => ⟨False.elim, fun h => by
          have := h.1.1
          rw [compAct_besideMap] at this
          exact nomatch this⟩ }, rfl⟩

/-- A colour stays in the factorisation part, at a given position, exactly when its position in
the tuple of all colours goes there. -/
theorem algebraPart_index_eq_some {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y)
    (a : Fin X.points.index.card) (b : Fin Y.points.index.card) :
    (algebraPart.map f).index a = some b ↔
      toFinPtd.map f (Fin.castAdd (X.scalars.card + 1) a) =
        some (Fin.castAdd (Y.scalars.card + 1) b) := by
  change f.points.index a = some b ↔ positionsMap f _ = _
  rw [positionsMap, Fin.addCases_left]
  by_cases h : (f.act a).isSome
  · rw [if_pos h, f.index_of_act a h]
    refine iff_of_false (fun e => nomatch e) fun e => ?_
    have := congrArg Fin.val (Option.some_injective _ e)
    simp at this
    omega
  · rw [if_neg h]
    rcases f.points.index a with _ | c
    · exact iff_of_false (fun e => nomatch e) fun e => nomatch e
    · exact ⟨fun e => congrArg _ e, fun e =>
        congrArg some (Fin.castAdd_injective _ _ (Option.some_injective _ e))⟩

/-- A colour that does not act stays, at its place. -/
theorem algebraPart_firstActs :
    (algebraPart.map firstActs.{w}).index (0 : Fin 2) = none ∧
      (algebraPart.map firstActs.{w}).index (1 : Fin 2) = some (0 : Fin 1) :=
  ⟨rfl, rfl⟩

/-- Convolution takes the label of the first colour to the first label and that of the second to the
second. -/
theorem algebraPart_label_convolution (a : Fin 2) :
    (algebraPart.map convolution.{w}).label a (0 : Fin 1) rfl (0 : Fin 1) = a :=
  rfl

/-- A colour that goes to one which then acts has its labels sent to the module through those of the
factorisation part. -/
theorem act_comp_eq_algebraPart {X Y Z : HeckeActionOperad.{w}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {a : Fin X.points.index.card} {b : Fin Y.points.index.card}
    (h : (algebraPart.map f).index a = some b) :
    (f ≫ g).act a = (g.act b).map fun l i => l ((algebraPart.map f).label a b h i) :=
  compAct_of_index f g h

/-- Colours convolved into one that then acts, act in their order in the factorisation part. -/
theorem before_comp_iff_algebraPart {X Y Z : HeckeActionOperad.{w}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {a a' : Fin X.points.index.card} {b : Fin Y.points.index.card}
    (ha : (algebraPart.map f).index a = some b) (ha' : (algebraPart.map f).index a' = some b)
    (hb : (g.act b).isSome) (j : (Y.points.colour b).Label) :
    (f ≫ g).before a a' ↔ (algebraPart.map f).before b j a a' := by
  have hs : ∀ {x}, f.points.index x = some b → (compAct f g x).isSome := fun hx =>
    (isSome_compAct f g _).2 (Or.inr ⟨b, hx, hb⟩)
  constructor
  · rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨c, c', hc, hc', h⟩⟩
    · exact absurd h (not_isSome_act f ha)
    · exact absurd h (not_isSome_act f ha)
    · obtain rfl := Option.some_injective _ (hc.symm.trans ha)
      obtain rfl := Option.some_injective _ (hc'.symm.trans ha')
      rcases h with h | ⟨-, i, h⟩
      · exact absurd h (g.before_irrefl _)
      · exact before_eq_of_act f g hb i j ▸ h
  · intro h
    obtain ⟨m, m'⟩ := f.points.meets_of_before b j a a' h
    exact ⟨⟨hs ha, m.1⟩, ⟨hs ha', m'.1⟩, Or.inr (Or.inr ⟨b, b, ha, ha', Or.inr ⟨rfl, j, h⟩⟩)⟩

/-! ### The category of operators -/

/-- The inert map that forgets every colour but the module. -/
def toModule (Y : HeckeActionOperad.{w}) :
    Y ⟶ ⟨⟨FinPtd.of 0, Fin.elim0⟩, MarkedFin.of 0, Y.size⟩ where
  points :=
    { index := fun _ => none
      label := fun _ _ h => nomatch h
      reflects := fun _ _ h => nomatch h
      isHecke_eq_false := fun _ _ h => nomatch h
      exists_eq_label := fun b => Fin.elim0 b
      before := fun b => Fin.elim0 b
      before_congr := fun b => Fin.elim0 b
      meets_of_before := fun b => Fin.elim0 b
      acyclic := fun _ h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => Fin.elim0 hs.1.choose
      before_trans := fun b => Fin.elim0 b
      before_total := fun b => Fin.elim0 b }
  scalars := fun _ => MarkedPos.base
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

lemma compAct_toModule {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y) (a : Fin X.points.index.card) :
    compAct f (toModule Y) a = f.act a := by
  rcases h : f.points.index a with _ | b
  · rw [compAct_of_none f (toModule Y) h]
    rcases f.act a with _ | l <;> rfl
  · rw [compAct_of_index f (toModule Y) h]
    rcases hf : f.act a with _ | l
    · rfl
    · exact absurd (hf ▸ rfl) (not_isSome_act f h)

lemma before_comp_toModule {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y)
    (a a' : Fin X.points.index.card) :
    Hom.before (f ≫ toModule Y) a a' ↔ f.before a a' := by
  constructor
  · rintro ⟨-, ⟨h', -⟩, ⟨-, -, h⟩ | ⟨-, n⟩ | ⟨b, b', -, hb', -⟩⟩
    · exact h
    · exact absurd (compAct_toModule f a' ▸ h') n
    · exact absurd (compAct_toModule f a' ▸ h') (not_isSome_act f hb')
  · intro h
    obtain ⟨⟨ha, hk⟩, ⟨ha', hk'⟩⟩ := f.acting_of_before a a' h
    exact ⟨⟨(compAct_toModule f a).symm ▸ ha, hk⟩, ⟨(compAct_toModule f a').symm ▸ ha', hk'⟩,
      Or.inl ⟨ha, ha', h⟩⟩

/-- A map is a family of operations, one for each colour of the output: those to the colours of the
factorisation part, those to the scalars and the one to the module may be chosen freely over given
positions, and determine the map. -/
theorem existsUnique_operations (X Y : HeckeActionOperad.{w}) (p : X.points ⟶ Y.points)
    (s : X.scalars ⟶ Y.scalars) (m : X ⟶ ⟨⟨FinPtd.of 0, Fin.elim0⟩, MarkedFin.of 0, Y.size⟩)
    (hp : ∀ a, (m.act a).isSome → p.index a = none)
    (hs : ∀ i, m.scalars i = MarkedPos.marked () ↔ s i = MarkedPos.marked ()) :
    ∃! f : X ⟶ Y, f.points = p ∧ f.scalars = s ∧ f ≫ toModule Y = m := by
  have hsc : ∀ i, (s ≫ (toModule Y).scalars) i = m.scalars i := fun i => by
    have h := hs i
    change (s i).bind (fun _ => MarkedPos.base) = _
    rcases hm : m.scalars i with _ | ⟨⟩ | z
    · rcases hi : s i with _ | ⟨⟩ | k
      · rfl
      · exact nomatch hm.symm.trans (h.2 hi)
      · rfl
    · rw [h.1 hm]
      rfl
    · exact Fin.elim0 z
  refine ⟨{ m with points := p, scalars := s, index_of_act := hp }, ⟨rfl, rfl, Hom.ext_of
    (FactorisationOperad.Hom.ext_of (funext fun a => ?_) (fun _ b => Fin.elim0 b)
      fun b => Fin.elim0 b) (funext hsc) (compAct_toModule _) rfl (before_comp_toModule _)⟩, ?_⟩
  · rcases m.points.index a with _ | z
    · exact Option.bind_fun_none _
    · exact Fin.elim0 z
  · rintro f ⟨rfl, rfl, rfl⟩
    exact Hom.ext_of rfl rfl (fun a => (compAct_toModule f a).symm) rfl
      fun a a' => (before_comp_toModule f a a').symm

open LanglandsTheory.HeckeActions (colouredOperad oneModule toTensor oneModule_toTensor) in
/-- This is a category of operators in the sense of Lurie, as `LM^⊗` is: over pointed finite sets it
is equivalent to that of a coloured operad, on the tuples with exactly one module colour.  As in LM,
an operation to a module colour has exactly one module among its inputs, and any other operation has
none. -/
theorem exists_coloredOperad :
    ∃ (O : ColoredOperad.{w, 0}) (M : Set O.Color)
      (F : HeckeActionOperad.{w} ⥤
        ObjectProperty.FullSubcategory fun T : ColoredOperad.Tensor O => ∃! i, T.color i ∈ M),
      F.IsEquivalence ∧
      F ⋙ ObjectProperty.ι _ ⋙ ColoredOperad.Tensor.forget = toFinPtd ⋙ FinPtd.toFinPointed ∧
      ∀ (I : Type) [Finite I] (x : I → O.Color) (y : O.Color), Nonempty (O.Mul I x y) →
        (y ∈ M → ∃! i, x i ∈ M) ∧ (y ∉ M → ∀ i, x i ∉ M) :=
  ⟨colouredOperad, {c | c.kind = none}, oneModule.lift toTensor oneModule_toTensor, inferInstance,
    rfl, fun _ _ _ _ ⟨φ⟩ => ⟨φ.existsUnique_module, fun hy _ hi => hy (φ.kind_of_input hi)⟩⟩

/-- Hecke colours with one label each and the module with one label: the Hecke functors at one
point. -/
abbrev atPoint (n : ℕ) : HeckeActionOperad.{w} := obj n true 0 1

open LanglandsTheory.HeckeActions.LeftModules
  (leftModules faithful_leftModules exists_map_eq_iff before_iff_sublist) in
open leftModuleOperad.Pair.Hom (fibre) in
/-- At one point this is the category of left modules.  On Hecke colours with one label and a module
with one label, the maps are those maps of `LM^⊗` between the pairs with a last module point and no
other that have no nullary operation into an algebra point.  The positions are the same, and one
colour acts before another exactly when it is nearer to the module. -/
theorem exists_functor_leftModules :
    ∃ F : InducedCategory HeckeActionOperad.{0} atPoint ⥤ leftModuleOperad.Pair, F.Faithful ∧
      (∀ n : ℕ, F.obj n = .mk (n + 1) {Fin.last n}) ∧
      F ⋙ leftModuleOperad.Pair.forget = inducedFunctor atPoint ⋙ toFinPtd ∧
      (∀ m n (g : F.obj m ⟶ F.obj n), (∃ f, F.map f = g) ↔ ∀ j ∉ (F.obj n).2, fibre g j ≠ []) ∧
      ∀ (m n : InducedCategory HeckeActionOperad atPoint) (f : m ⟶ n) (a a' : Fin m),
        f.hom.before a a' ↔
          ∀ j ∈ (F.obj n).2, [a'.val, a.val].Sublist ((fibre (F.map f) j).map Fin.val) :=
  ⟨leftModules, faithful_leftModules, fun _ => rfl, rfl, fun _ _ => exists_map_eq_iff,
    fun _ _ => before_iff_sublist⟩

end LanglandsStatement.HeckeActionOperad.Sanity
