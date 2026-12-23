import Canon.LanglandsStatement.SatakeFunctor.RootSet
import Canon.Lemmas.LanglandsTheory.ChainSections.RootSplit
import Canon.Lemmas.LanglandsTheory.ChainSections.RootZigzag
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the sets of steps that carry roots

On a chain of steps at one point these are the runs: the non-empty sets that skip no step.  Steps
at disjoint points are not compared, a base input is no step, and over a base output there is none.
A split is into two parts with no common step, the first an initial and the second a final segment;
steps at disjoint points split either way.  Across clusters being between goes by chains of
comparisons, and pull backs along composites are iterated pull backs.
-/

namespace LanglandsStatement.RootSetSanity

universe w

open CategoryTheory InfinityCat FactorisationOperation

/-- Positions of one Hecke label each. -/
def singles (n : ℕ) : FactorisationOperad.{w} where
  index := FinPtd.of (n + 1)
  colour _ := .whole 0 true

/-- One colour. -/
def one (c : FactorisationColour.{w}) : FactorisationOperad.{w} where
  index := FinPtd.of 1
  colour _ := c

/-- The steps `0, …, n` at one point, in this order. -/
def steps (n : ℕ) : singles.{w} n ⟶ one (.whole 0 true) where
  index _ := some (0 : Fin 1)
  label _ _ _ _ := (0 : Fin 1)
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j := ⟨(0 : Fin (n + 1)), congrArg some (Subsingleton.elim (0 : Fin 1) b),
    (0 : Fin 1), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
  before _ _ a a' := a.val < a'.val
  before_congr _ _ _ _ := rfl
  meets_of_before b j a a' _ :=
    ⟨⟨rfl, congrArg some (Subsingleton.elim (0 : Fin 1) b), (0 : Fin 1), trivial⟩,
      rfl, congrArg some (Subsingleton.elim (0 : Fin 1) b), (0 : Fin 1), trivial⟩
  acyclic a h := by
    have : ∀ x y, Relation.TransGen
        (fun a a' => ∃ (_ : Fin 1) (_ : Fin 1), a.val < a'.val) x y →
          (x : Fin (n + 1)).val < (y : Fin (n + 1)).val := by
      intro x y h
      induction h with
      | single h => obtain ⟨_, _, h⟩ := h; exact h
      | tail _ h ih => obtain ⟨_, _, h⟩ := h; exact ih.trans h
    exact lt_irrefl _ (this a a h)
  before_trans _ _ _ _ _ h h' := lt_trans h h'
  before_total _ _ a a' _ _ h := lt_or_gt_of_ne fun e => h (Fin.ext e)

/-- The chain of steps at one point. -/
def chain (n : ℕ) : FactorisationOperation.{w} :=
  ⟨singles n, one (.whole 0 true), steps n, (0 : Fin 1)⟩

/-- A chain of steps is ordered by position. -/
theorem precedes_iff {n : ℕ} {a b : Fin (n + 1)} :
    Precedes (chain.{w} n) a b ↔ a.val < b.val :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩

/-- Every position of a chain is a step. -/
theorem mem_heckeInputs {n : ℕ} (a : Fin (n + 1)) : a ∈ heckeInputs (chain.{w} n) :=
  ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩

/-- A path of steps goes up. -/
theorem lt_of_transGen {n : ℕ} {a b : Fin (n + 1)}
    (h : Relation.TransGen (Precedes (chain.{w} n)) a b) : a.val < b.val := by
  induction h with
  | single h => exact precedes_iff.1 h
  | tail _ h ih => exact ih.trans (precedes_iff.1 h)

/-- On a chain the sets are the runs: non-empty, with whatever lies between two members. -/
theorem chain_iff (n : ℕ) (U : Set (Fin (n + 1))) :
    (∃ D : RootSet (chain.{w} n), D.carrier = U) ↔
      U.Nonempty ∧ ∀ a b c : Fin (n + 1), a ∈ U → b ∈ U → a.val < c.val → c.val < b.val →
        c ∈ U := by
  refine ⟨?_, fun ⟨hne, h⟩ => ⟨⟨U, fun a _ => mem_heckeInputs a, hne,
    fun ha hb h₁ h₂ => h _ _ _ ha hb (lt_of_transGen h₁) (lt_of_transGen h₂)⟩, rfl⟩⟩
  rintro ⟨D, rfl⟩
  exact ⟨D.nonempty, fun a b c ha hb h₁ h₂ =>
    D.mem_of_between ha hb (.single (precedes_iff.2 h₁)) (.single (precedes_iff.2 h₂))⟩

/-- The first and the last of three steps are no run. -/
theorem no_gap : ¬ ∃ D : RootSet (chain.{w} 2), D.carrier = ({0, 2} : Set (Fin 3)) := by
  rintro ⟨D, hD⟩
  have h := ((chain_iff.{w} 2 _).1 ⟨D, hD⟩).2 (0 : Fin 3) (2 : Fin 3) (1 : Fin 3)
    (Or.inl rfl) (Or.inr rfl) Nat.zero_lt_one Nat.one_lt_two
  simp at h

/-- No set is empty. -/
theorem not_empty (n : ℕ) : ¬ ∃ D : RootSet (chain.{w} n), D.carrier = ∅ :=
  fun ⟨D, hD⟩ => D.nonempty.ne_empty hD

/-- The run of one step. -/
def step (n : ℕ) (a : Fin (n + 1)) : RootSet (chain.{w} n) where
  carrier := {a}
  subset_heckeInputs b _ := mem_heckeInputs b
  nonempty := ⟨a, rfl⟩
  mem_of_between := by
    rintro _ _ c rfl rfl h₁ h₂
    exact absurd ((lt_of_transGen h₁).trans (lt_of_transGen h₂)) (lt_irrefl _)

/-- The run of both of two steps. -/
def both : RootSet (chain.{w} 1) where
  carrier := Set.univ
  subset_heckeInputs b _ := mem_heckeInputs b
  nonempty := ⟨(0 : Fin 2), trivial⟩
  mem_of_between _ _ _ _ := trivial

/-- The bundle before the second of two steps has the first made, that after it has both. -/
theorem before_after_second :
    (step.{w} 1 1).before.inputs = ({0} : Set (Fin 2)) ∧
      (step.{w} 1 1).after.inputs = Set.univ := by
  have h : (step.{w} 1 1).before.inputs = ({0} : Set (Fin 2)) := by
    ext a
    constructor
    · rintro ⟨-, b, rfl, hab⟩
      exact Fin.ext (Nat.lt_one_iff.1 (lt_of_transGen hab))
    · rintro rfl
      exact ⟨(show (0 : Fin 2) ≠ 1 by decide), (1 : Fin 2), rfl,
        .single (precedes_iff.2 Nat.zero_lt_one)⟩
  refine ⟨h, Set.eq_univ_of_forall fun (a : Fin 2) => ?_⟩
  match a with
  | ⟨0, _⟩ => exact Or.inl (h.symm.subset rfl)
  | ⟨1, _⟩ => exact Or.inr rfl

/-- Two steps split as first and second, and not the other way round. -/
theorem split_iff :
    RootSet.IsSplit (step.{w} 1 0) (step 1 1) both ∧
      ¬ RootSet.IsSplit (step.{w} 1 1) (step 1 0) both := by
  refine ⟨⟨Set.eq_univ_of_forall fun (a : Fin 2) => ?_, ?_, ?_⟩, fun h => ?_⟩
  · match a with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  · exact Set.disjoint_singleton.2 (show (0 : Fin 2) ≠ 1 by decide)
  · rintro _ _ rfl rfl h
    exact Nat.not_lt_zero 1 (precedes_iff.1 h)
  · exact h.not_precedes rfl rfl (precedes_iff.2 Nat.zero_lt_one)

/-- A run is not split into two overlapping parts, even where neither has a step before the
other's. -/
theorem not_split_overlap :
    ¬ RootSet.IsSplit (step.{w} 0 0) (step 0 0) (step 0 0) :=
  fun h => Set.disjoint_left.1 h.disjoint rfl rfl

/-- In a split the first part is an initial and the second a final segment of the run, and the
second is the rest. -/
theorem split_segments {ρ : FactorisationOperation.{w}} {D₁ D₂ D₃ : RootSet ρ}
    (h : RootSet.IsSplit D₁ D₂ D₃) :
    (∀ a b, a ∈ D₃.carrier → b ∈ D₁.carrier → Relation.TransGen (Precedes ρ) a b →
        a ∈ D₁.carrier) ∧
      (∀ a b, a ∈ D₂.carrier → b ∈ D₃.carrier → Relation.TransGen (Precedes ρ) a b →
        b ∈ D₂.carrier) ∧
      D₂.carrier = D₃.carrier \ D₁.carrier :=
  ⟨fun _ _ => LanglandsTheory.RootSplit.mem_left_of_transGen h,
    fun _ _ => LanglandsTheory.RootSplit.mem_right_of_transGen h,
    LanglandsTheory.RootSplit.right_eq_diff h⟩

/-- Two labels in separate clusters. -/
def apart : FactorisationColour.{w} where
  size := 1
  cluster := ⊥
  isHecke := true

/-- Two steps at disjoint points. -/
def exterior : singles.{w} 1 ⟶ one apart where
  index _ := some (0 : Fin 1)
  label a _ _ _ := a
  reflects _ _ _ i i' _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j :=
    ⟨j, congrArg some (Subsingleton.elim (0 : Fin 1) b), (0 : Fin 1), rfl, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total b j a a' := by
    rintro ⟨-, h, i, hi⟩ ⟨-, h', i', hi'⟩ hne
    exact absurd (hi.trans hi'.symm) hne

/-- Steps at disjoint points are not compared: every non-empty set of them is one. -/
theorem exterior_all (U : Set (Fin 2)) (hU : U.Nonempty) :
    ∃ D : RootSet ⟨singles.{w} 1, one apart, exterior, (0 : Fin 1)⟩, D.carrier = U :=
  ⟨⟨U, fun _ _ => ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩, hU,
    fun _ _ h _ => (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ h => h.elim⟩,
    rfl⟩

/-- A base label and a Hecke label. -/
def baseAndHecke : FactorisationOperad.{w} where
  index := FinPtd.of 2
  colour := ![.whole 0 false, .whole 0 true]

/-- A base input acts on a Hecke input over one point. -/
def act : baseAndHecke.{w} ⟶ one (.whole 0 true) where
  index _ := some (0 : Fin 1)
  label _ _ _ _ := (0 : Fin 1)
  reflects a _ _ _ _ _ := by
    match a with
    | ⟨0, _⟩ => trivial
    | ⟨1, _⟩ => trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j := ⟨⟨1, Nat.one_lt_two⟩, congrArg some (Subsingleton.elim (0 : Fin 1) b),
    ⟨0, Nat.succ_pos _⟩, rfl, Subsingleton.elim (α := Fin 1) _ _⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ a a' h h' hne := by
    obtain ⟨h, -⟩ := h
    obtain ⟨h', -⟩ := h'
    match a, a' with
    | ⟨0, _⟩, _ => cases h
    | ⟨1, _⟩, ⟨0, _⟩ => cases h'
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hne

/-- A base input is no step. -/
theorem base_not_mem (D : RootSet ⟨baseAndHecke.{w}, one (.whole 0 true), act, (0 : Fin 1)⟩) :
    (0 : Fin 2) ∉ D.carrier := fun h => by
  have := (D.subset_heckeInputs h).1
  cases this

/-- Over a base output there is no run. -/
theorem base_output (ρ : FactorisationOperation.{w}) (h : (colour ρ).isHecke = false) :
    IsEmpty (RootSet ρ) :=
  ⟨fun D => Bool.false_ne_true (h.symm.trans D.isHecke)⟩

/-- Across clusters a run holds whole chains of comparisons, not just what is after one member and
before another by single comparisons. -/
theorem zigzag_ends :
    (∀ c : Fin 4, ¬ (Precedes LanglandsTheory.RootSplit.zigzag.{w} (0 : Fin 4) c ∧
        Precedes LanglandsTheory.RootSplit.zigzag.{w} c (3 : Fin 4))) ∧
      ¬ ∃ D : RootSet LanglandsTheory.RootSplit.zigzag.{w}, D.carrier = ({0, 3} : Set (Fin 4)) :=
  LanglandsTheory.RootSplit.not_exists_carrier_zigzag_ends

/-- The node before the last of those steps: the other three made, around that step's label. -/
theorem zigzag_before {D : RootSet LanglandsTheory.RootSplit.zigzag.{w}}
    (hD : D.carrier = ({3} : Set (Fin 4))) :
    D.before.inputs = ({0, 1, 2} : Set (Fin 4)) ∧ D.before.support = ({2} : Set (Fin 3)) :=
  LanglandsTheory.RootSplit.before_zigzag_last hD

/-- Steps at disjoint points split either way, and after one of them only it is made, around its
point alone. -/
theorem exterior_split (a b : Fin 2) (hab : a ≠ b)
    {D₁ D₂ D₃ : RootSet ⟨singles.{w} 1, one apart, exterior, (0 : Fin 1)⟩}
    (h₁ : D₁.carrier = {a}) (h₂ : D₂.carrier = {b}) (h₃ : D₃.carrier = Set.univ) :
    RootSet.IsSplit D₁ D₂ D₃ ∧ D₁.after.inputs = {a} ∧ D₁.after.support = {a} := by
  refine ⟨⟨?_, ?_, fun _ _ h => h.elim fun _ h => h⟩, ?_, ?_⟩
  · rw [h₁, h₂, h₃]
    change ({a} ∪ {b} : Set (Fin 2)) = Set.univ
    exact Set.eq_univ_of_forall fun x => by fin_cases x <;> fin_cases a <;> fin_cases b <;> simp_all
  · rw [h₁, h₂]
    exact Set.disjoint_singleton.2 hab
  · refine Set.ext fun x => ⟨?_, fun h => Or.inr (h₁.symm.subset h)⟩
    rintro (⟨-, y, -, hxy⟩ | h)
    · exact ((Relation.TransGen.head'_iff.1 hxy).elim fun _ hs => hs.1.elim fun _ h => h.elim)
    · exact h₁.subset h
  · refine Set.ext fun j => ⟨?_, fun h => ⟨a, h₁.symm.subset rfl,
      congrArg some (Subsingleton.elim (α := Fin 1) _ _), (0 : Fin (_ + 1)), h.symm⟩⟩
    rintro ⟨x, hx, -, i, rfl⟩
    exact h₁.subset hx

/-- Between the two parts of two steps the first is made. -/
theorem middle_inputs :
    (split_iff.{w}.1).middle.inputs = ({0} : Set (Fin 2)) := by
  refine Set.ext fun (x : Fin 2) => ⟨?_, fun h => Or.inr h⟩
  rintro (⟨h, -⟩ | h)
  exacts [absurd trivial h, h]

/-- The inputs over a run along the identity are the run, and over a composite those over those. -/
theorem comap_functorial {ρ ρ' ρ'' : FactorisationOperation.{w}} (D : RootSet ρ)
    (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'') (D'' : RootSet ρ'') :
    RootSet.comap (𝟙 ρ) D = D ∧
      RootSet.comap (f ≫ g) D'' = RootSet.comap f (RootSet.comap g D'') :=
  ⟨RootSet.isComap_id_iff.1 (RootSet.isComap_comap (𝟙 ρ) D),
    (((RootSet.isComap_comap f (RootSet.comap g D'')).comp
      (RootSet.isComap_comap g D'')).eq_comap).symm⟩

end LanglandsStatement.RootSetSanity
