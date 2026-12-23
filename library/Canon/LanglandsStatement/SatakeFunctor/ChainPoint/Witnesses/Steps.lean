import Canon.LanglandsStatement.SatakeFunctor.ChainNode
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Zigzag
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Fin.Finset

/-!
# The steps of an operation

An operation with a Hecke output consists of steps, each at some of the labels of the output and in
an order at each cluster.  They can be numbered in this order.  For every map of the labels onto
the steps there is an operation with one cluster.

## Main definitions

* `LanglandsStatement.ChainPoint.Steps`: the steps, numbered in their order, with their labels.
* `LanglandsStatement.ChainPoint.convolution`: the operation with given labels for its steps.
-/

noncomputable section

universe w

open AlgebraicGeometry InfinityCat LanglandsStatement.FactorisationOperation

namespace LanglandsStatement.ChainPoint

variable {ρ : FactorisationOperation.{w}} {m : ℕ}

/-- **The steps of an operation with Hecke output**: its Hecke inputs, made in `m` steps in their
order at every cluster, with the labels of the output that come from each step. -/
structure Steps (ρ : FactorisationOperation.{w}) (m : ℕ) where
  /-- The step in which an input is made. -/
  step : heckeInputs ρ → Fin m
  /-- The labels that come from a step. -/
  labels : Fin m → Set (Label ρ)
  isHecke : (colour ρ).isHecke = true
  lt_of_precedes (a b : heckeInputs ρ) : Precedes ρ a b → step a < step b
  mem_labels_iff (i : Fin m) (l : Label ρ) : l ∈ labels i ↔ ∃ a, step a = i ∧ Reaches ρ a l

/-- The part of a node at a cluster. -/
def clusterNode (c : Quotient (colour ρ).cluster) (n : ChainNode ρ) : ChainNode ρ where
  support := {l ∈ n.support | ⟦l⟧ = c}
  punctured := {l ∈ n.punctured | ⟦l⟧ = c}
  inputs := n.inputs
  isHecke := n.isHecke
  punctured_subset _ h := ⟨n.punctured_subset h.1, h.2⟩
  inputs_subset := n.inputs_subset
  mem_of_precedes := n.mem_of_precedes

/-- What is near the part of a node at a cluster lies in the cluster. -/
theorem mk_eq_of_near {c : Quotient (colour ρ).cluster} {n : ChainNode ρ} {l : Label ρ}
    (h : Near ρ (clusterNode c n).support l) : ⟦l⟧ = c :=
  h.elim fun _ h => (Quotient.sound h.2).trans h.1.2

/-- A node restricts to its part at a cluster. -/
theorem le_clusterNode (c : Quotient (colour ρ).cluster) (n : ChainNode ρ) : n ≤ clusterNode c n :=
  ⟨fun _ h => h.1, fun _ hl h => ⟨hl, mk_eq_of_near h⟩, fun _ h => absurd Iff.rfl h⟩

/-- Restriction of nodes restricts their parts. -/
theorem clusterNode_mono (c : Quotient (colour ρ).cluster) {n n' : ChainNode ρ} (h : n ≤ n') :
    clusterNode c n ≤ clusterNode c n' := by
  have hn : ∀ l, Near ρ (clusterNode c n').support l → Near ρ n'.support l :=
    fun l h => h.imp fun _ h => ⟨h.1.1, h.2⟩
  exact ⟨fun _ hl => ⟨h.1 hl.1, hl.2⟩, fun l hl h' => ⟨h.2.1 l hl.1 (hn l h'), hl.2⟩,
    fun a ha l hl h' => ⟨h.2.2 a ha l hl (hn l h'), mk_eq_of_near h'⟩⟩

/-- Different Hecke inputs that reach one cluster are in an order. -/
theorem precedes_or_precedes {a b : heckeInputs ρ} (hne : a ≠ b) {l l' : Label ρ}
    (hl : Reaches ρ a l) (hl' : Reaches ρ b l') (hc : (colour ρ).cluster l l') :
    Precedes ρ a b ∨ Precedes ρ b a := by
  obtain ⟨ha, i, rfl⟩ := hl
  obtain ⟨hb, i', rfl⟩ := hl'
  exact (ρ.hom.before_total ρ.root _ a b ⟨a.2.1, ha, i, hc⟩
    ⟨b.2.1, hb, i', (colour ρ).cluster.refl _⟩ fun e => hne (Subtype.ext e)).imp
      (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩

namespace Steps

variable (s : Steps ρ m)

/-- The disc around all points after the first `j` steps. -/
def stage (j : Fin (m + 1)) : ChainNode ρ where
  support := Set.univ
  punctured := ∅
  inputs := {a | ∃ h, (s.step ⟨a, h⟩).castSucc < j}
  isHecke := s.isHecke
  punctured_subset := Set.empty_subset _
  inputs_subset _ h := h.1
  mem_of_precedes a b h hb := ⟨(mem_heckeInputs_of_precedes h).1,
    (Fin.castSucc_lt_castSucc_iff.2 (s.lt_of_precedes ⟨a, _⟩ ⟨b, hb.1⟩ h)).trans hb.2⟩

/-- The disc less the graphs of the step `i`, before this step. -/
def mid (i : Fin m) : ChainNode ρ where
  support := Set.univ
  punctured := s.labels i
  inputs := (s.stage i.castSucc).inputs
  isHecke := s.isHecke
  punctured_subset := Set.subset_univ _
  inputs_subset := (s.stage i.castSucc).inputs_subset
  mem_of_precedes := (s.stage i.castSucc).mem_of_precedes

theorem mem_stage {a : heckeInputs ρ} {j : Fin (m + 1)} :
    a.1 ∈ (s.stage j).inputs ↔ (s.step a).castSucc < j :=
  ⟨fun h => h.2, fun h => ⟨a.2, h⟩⟩

/-- A stage restricts to a node when the labels of the inputs in between are punctured there. -/
theorem stage_le_iff {j : Fin (m + 1)} {n : ChainNode ρ} :
    s.stage j ≤ n ↔ ∀ a : heckeInputs ρ, ¬ ((s.step a).castSucc < j ↔ a.1 ∈ n.inputs) →
      ∀ l, Reaches ρ a l → Near ρ n.support l → l ∈ n.punctured := by
  refine ⟨fun h a ha => h.2.2 a fun e => ha (s.mem_stage.symm.trans e),
    fun h => ⟨Set.subset_univ _, fun _ hl => hl.elim, fun a ha => ?_⟩⟩
  by_cases h' : a ∈ heckeInputs ρ
  · exact h ⟨a, h'⟩ fun e => ha (s.mem_stage.trans e)
  · exact absurd (iff_of_false (fun e => h' e.1) fun e => h' (n.inputs_subset e)) ha

/-- At a cluster the inputs of a node are those of the first steps. -/
theorem exists_stage_le_clusterNode (c : Quotient (colour ρ).cluster) (n : ChainNode ρ) :
    ∃ j, s.stage j ≤ clusterNode c n := by
  suffices h : ∃ j : Fin (m + 1), ∀ (a : heckeInputs ρ) (l : Label ρ), Reaches ρ a l → ⟦l⟧ = c →
      ((s.step a).castSucc < j ↔ a.1 ∈ n.inputs) from
    h.imp fun j hj => s.stage_le_iff.2 fun a ha l hl hn => absurd (hj a l hl (mk_eq_of_near hn)) ha
  by_cases h : ∃ a : heckeInputs ρ, (∃ l, Reaches ρ a l ∧ ⟦l⟧ = c) ∧ a.1 ∉ n.inputs
  · obtain ⟨a, ⟨⟨l, hl, hlc⟩, ha⟩, hmin⟩ := Set.exists_min_image
      {a : heckeInputs ρ | (∃ l, Reaches ρ a l ∧ ⟦l⟧ = c) ∧ a.1 ∉ n.inputs} s.step
        (Set.toFinite _) h
    refine ⟨(s.step a).castSucc, fun b l' hl' hlc' => ⟨fun hb => by_contra fun hn =>
      absurd (hmin b ⟨⟨l', hl', hlc'⟩, hn⟩) (not_le_of_gt (Fin.castSucc_lt_castSucc_iff.1 hb)),
      fun hb => Fin.castSucc_lt_castSucc_iff.2 ?_⟩⟩
    rcases precedes_or_precedes (fun e : a = b => ha (e ▸ hb)) hl hl'
      (Quotient.exact (hlc.trans hlc'.symm)) with h' | h'
    · exact absurd (n.mem_of_precedes _ _ h' hb) ha
    · exact s.lt_of_precedes b a h'
  · push Not at h
    exact ⟨Fin.last m, fun a l hl hlc => iff_of_true (Fin.castSucc_lt_last _) (h a ⟨l, hl, hlc⟩)⟩

/-- The stages and the discs less the graphs of the steps are a zigzag. -/
def zigzag : SchemeTorsor.Zigzag (ChainNode ρ) m where
  stage := s.stage
  mid := s.mid
  before_le i := s.stage_le_iff.2 fun a h => absurd s.mem_stage.symm h
  after_le i := s.stage_le_iff.2 fun a h l hl _ => (s.mem_labels_iff i l).2 ⟨a, by
    by_contra hne
    refine h (Iff.trans ?_ s.mem_stage.symm)
    rw [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
    exact ⟨fun h' => h'.lt_of_ne hne, le_of_lt⟩, hl⟩
  mid_le {i n} h₀ h₁ := by
    refine ⟨Set.subset_univ _, fun l hl hn => ?_, h₀.2.2⟩
    obtain ⟨a, rfl, ha⟩ := (s.mem_labels_iff i l).1 hl
    by_cases h : a.1 ∈ n.inputs
    · exact s.stage_le_iff.1 h₀ a (fun e => lt_irrefl _ (e.2 h)) l ha hn
    · exact s.stage_le_iff.1 h₁ a (fun e => h (e.1 (s.step a).castSucc_lt_succ)) l ha hn
  stage_le {j l j' n} h h' hj hj' := s.stage_le_iff.2 fun a ha => by
    by_cases hn : a.1 ∈ n.inputs
    · exact s.stage_le_iff.1 hj a fun e => ha (iff_of_true ((e.2 hn).trans_le h) hn)
    · exact s.stage_le_iff.1 hj' a fun e => ha
        (iff_of_false (fun hl => hn (e.1 (hl.trans_le h'))) hn)

end Steps

/-- The elements of a finite type can be numbered along a relation without cycles. -/
theorem exists_enumeration {α : Type*} [Finite α] (r : α → α → Prop)
    (hr : ∀ a, ¬ Relation.TransGen r a a) :
    ∃ (m : ℕ) (e : Fin m ≃ α), ∀ i j, r (e i) (e j) → i < j := by
  classical
  have : IsPartialOrder α (Relation.ReflTransGen r) :=
    { refl := fun _ => .refl
      trans := fun _ _ _ => .trans
      antisymm := fun a b h h' => by
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with e | h
        · exact e.symm
        · exact absurd (h.trans_left h') (hr a) }
  obtain ⟨t, ht, hrt⟩ := extend_partialOrder (Relation.ReflTransGen r)
  let _ : LinearOrder α :=
    { le := t
      le_refl := ht.refl
      le_trans := ht.trans
      le_antisymm := ht.antisymm
      le_total := ht.total
      toDecidableLE := Classical.decRel _ }
  have := Fintype.ofFinite α
  let e := Fintype.orderIsoFinOfCardEq α rfl
  exact ⟨_, e.toEquiv, fun i j h => (e.le_iff_le.1 (hrt _ _ (.single h))).lt_of_ne fun he =>
    hr _ (.single (he ▸ h))⟩

/-- Inputs in different clusters can be made in one step. -/
def oneStep (hk : (colour ρ).isHecke = true) (hρ : ∀ a b, ¬ Precedes ρ a b) : Steps ρ 1 where
  step _ := 0
  labels _ := Set.univ
  isHecke := hk
  lt_of_precedes a b h := absurd h (hρ a b)
  mem_labels_iff i l := iff_of_true trivial (by
    obtain ⟨a, h, i', ha, e⟩ := ρ.hom.exists_eq_label ρ.root hk l
    exact ⟨⟨a, ha, h⟩, Subsingleton.elim _ _, h, i', e⟩)

/-- The labels of a step. -/
abbrev labelsOf {n : ℕ} (φ : Fin (n + 1) → Fin m) (i : Fin m) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (φ · = i)

/-- A step has a label. -/
theorem card_labelsOf {n : ℕ} {φ : Fin (n + 1) → Fin m} (hφ : Function.Surjective φ) (i : Fin m) :
    (labelsOf φ i).card = (labelsOf φ i).card - 1 + 1 := by
  obtain ⟨l, hl⟩ := hφ i
  exact (Nat.sub_add_cancel
    (Finset.card_pos.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩⟩)).symm

/-- The labels of a step are listed in order. -/
theorem exists_eq_label_iff {n : ℕ} {φ : Fin (n + 1) → Fin m} (hφ : Function.Surjective φ)
    {i : Fin m} {j : Fin (n + 1)} :
    (∃ l, (labelsOf φ i).orderEmbOfFin (card_labelsOf hφ i) l = j) ↔ φ j = i :=
  (Set.ext_iff.1 ((labelsOf φ i).range_orderEmbOfFin (card_labelsOf hφ i)) j).trans
    (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j)))

/-- **The convolution for a map of labels onto steps**: one Hecke input for each step, with the
labels that go to it, and their product in the given clusters.  With one cluster nothing is asked
of the points. -/
def convolution {n : ℕ} (φ : Fin (n + 1) → Fin m) (hφ : Function.Surjective φ)
    (r : Setoid (Fin (n + 1))) : FactorisationOperation.{w} where
  src := ⟨FinPtd.of m, fun i => .whole ((labelsOf φ i).card - 1) true⟩
  tgt := ⟨FinPtd.of 1, fun _ => ⟨n, r, true⟩⟩
  root := (0 : Fin 1)
  hom :=
    { index := fun _ => some (0 : Fin 1)
      label := fun i _ _ => (labelsOf φ i).orderEmbOfFin (card_labelsOf hφ i)
      reflects := fun _ _ _ _ _ _ => trivial
      isHecke_eq_false := fun _ _ _ h => nomatch h
      exists_eq_label := fun b _ j => by
        obtain ⟨l, hl⟩ := (exists_eq_label_iff hφ).2 rfl
        exact ⟨φ j, congrArg some (Subsingleton.elim (0 : Fin 1) b), l, rfl, hl⟩
      before := fun _ j a a' => a.val < a'.val ∧ (∃ l, φ l = a ∧ r l j) ∧ ∃ l, φ l = a' ∧ r l j
      before_congr := fun _ j j' h => by
        have : ∀ l, r l j ↔ r l j' := fun l => ⟨fun e => r.trans e h, fun e => r.trans e (r.symm h)⟩
        simp only [this]
      meets_of_before := fun b j a a' h => by
        have hb : some (0 : Fin 1) = some b := congrArg some (Subsingleton.elim (0 : Fin 1) b)
        obtain ⟨-, ⟨l, hl, hlj⟩, l', hl', hlj'⟩ := h
        obtain ⟨i, rfl⟩ := (exists_eq_label_iff hφ).2 hl
        obtain ⟨i', rfl⟩ := (exists_eq_label_iff hφ).2 hl'
        exact ⟨⟨rfl, hb, i, hlj⟩, rfl, hb, i', hlj'⟩
      acyclic := fun a h => by
        have : ∀ x y : Fin m, Relation.TransGen (fun a a' : Fin m =>
            ∃ (_ : Fin 1) (j : Fin (n + 1)), a.val < a'.val ∧ (∃ l, φ l = a ∧ r l j) ∧
              ∃ l, φ l = a' ∧ r l j) x y → x.val < y.val := by
          intro x y h
          induction h with
          | single h => obtain ⟨_, _, h, -⟩ := h; exact h
          | tail _ h ih => obtain ⟨_, _, h, -⟩ := h; exact ih.trans h
        exact lt_irrefl _ (this a a h)
      before_trans := fun _ _ _ _ _ h h' => ⟨h.1.trans h'.1, h.2.1, h'.2.2⟩
      before_total := fun _ j a a' h h' hne => by
        obtain ⟨-, _, i, hi⟩ := h
        obtain ⟨-, _, i', hi'⟩ := h'
        have h : ∃ l, φ l = a ∧ r l j := ⟨_, (exists_eq_label_iff hφ).1 ⟨i, rfl⟩, hi⟩
        have h' : ∃ l, φ l = a' ∧ r l j := ⟨_, (exists_eq_label_iff hφ).1 ⟨i', rfl⟩, hi'⟩
        exact (lt_or_gt_of_ne fun e => hne (Fin.ext e)).imp (fun e => ⟨e, h, h'⟩)
          fun e => ⟨e, h', h⟩ }

/-- Its steps have the given labels. -/
def convolutionSteps {n : ℕ} (φ : Fin (n + 1) → Fin m) (hφ : Function.Surjective φ)
    (r : Setoid (Fin (n + 1))) : Steps (convolution.{w} φ hφ r) m where
  step a := a.1
  labels i := {l | φ l = i}
  isHecke := rfl
  lt_of_precedes _ _ := fun ⟨_, h⟩ => h.1
  mem_labels_iff i l := Iff.trans (exists_eq_label_iff hφ).symm
    ⟨fun h => ⟨⟨i, rfl, rfl⟩, rfl, rfl, h⟩, by
      rintro ⟨a, rfl, _, h⟩
      exact h⟩

end LanglandsStatement.ChainPoint

end
