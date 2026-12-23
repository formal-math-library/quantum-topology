import Canon.Lemmas.LanglandsTheory.Translations.LoopsChain

/-!
# One step and two steps at one label

## Main definitions

* `LanglandsStatement.AutomorphicFamilySanity.oneStep s`: one step at a place of a tuple of colours
  of Hecke kind with one label each.
* `LanglandsStatement.AutomorphicFamilySanity.twoSteps`: two successive steps, with their parts
  `toStep s` and their composite `toComposite`.
* `LanglandsStatement.AutomorphicFamilySanity.stage`: the node on the disc after some steps.
-/

noncomputable section

universe w

open CategoryTheory InfinityCat LanglandsStatement.FactorisationOperation

namespace LanglandsStatement.AutomorphicFamilySanity

/-- `n` colours of Hecke kind with one label each. -/
abbrev heckeTuple (n : ℕ) : FactorisationOperad.{w} :=
  ⟨FinPtd.of n, fun _ => FactorisationColour.whole 0 true⟩

/-- One step, at the place `s` of the tuple. -/
abbrev oneStep {n : ℕ} (s : Fin n) : FactorisationOperation.{w} :=
  ⟨heckeTuple n, heckeTuple n, 𝟙 _, s⟩

/-- Two steps become one, the first before the second. -/
def joinTwo : heckeTuple.{w} 2 ⟶ heckeTuple 1 where
  index := (fun _ => some 0 : Fin 2 → Option (Fin 1))
  label _ _ _ i := i
  before _ _ (a a' : Fin 2) := a < a'
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label (b : Fin 1) _ j :=
    ⟨(0 : Fin 2), congrArg some (Subsingleton.elim 0 b), j, rfl, rfl⟩
  before_congr _ _ _ _ := rfl
  meets_of_before (b : Fin 1) j _ _ _ :=
    have h := congrArg some (Subsingleton.elim 0 b)
    ⟨⟨rfl, h, j, trivial⟩, rfl, h, j, trivial⟩
  acyclic (a : Fin 2) h := by
    suffices ∀ x y : Fin 2, Relation.TransGen
        (fun a a' : Fin 2 => ∃ (_ : Fin 1) (_ : Fin 1), a < a') x y → x < y from
      lt_irrefl a (this a a h)
    intro x y h
    induction h with
    | single h => obtain ⟨_, _, h⟩ := h; exact h
    | tail _ h ih => obtain ⟨_, _, h⟩ := h; exact ih.trans h
  before_trans _ _ (_ _ _ : Fin 2) := lt_trans
  before_total _ _ (_ _ : Fin 2) _ _ := lt_or_gt_of_ne

/-- Two successive steps at one label. -/
abbrev twoSteps : FactorisationOperation.{w} :=
  ⟨heckeTuple 2, heckeTuple 1, joinTwo, (0 : Fin 1)⟩

/-- One of the two steps, as a part. -/
def toStep (s : Fin 2) : twoSteps.{w} ⟶ oneStep s where
  pre := 𝟙 _
  post := joinTwo
  fac := (Category.id_comp _).trans (Category.id_comp _)
  map_root := rfl

/-- The composite of the two steps, as a part. -/
def toComposite : twoSteps.{w} ⟶ oneStep (0 : Fin 1) where
  pre := joinTwo
  post := 𝟙 _
  fac := (congrArg (joinTwo ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)
  map_root := rfl

/-- The disc around the label after the steps in `U`. -/
def stage (ρ : FactorisationOperation.{w}) (hρ : (colour ρ).isHecke = true)
    (U : Set (Fin ρ.src.index.card)) (h : U ⊆ heckeInputs ρ)
    (h' : ∀ a b, Precedes ρ a b → b ∈ U → a ∈ U) : ChainNode ρ :=
  ⟨Set.univ, ∅, U, hρ, Set.empty_subset _, h, h'⟩

section Stages

variable {n : ℕ} (s : Fin n)

instance : Subsingleton (Label (oneStep.{w} s)) :=
  inferInstanceAs (Subsingleton (Fin 1))

instance : Subsingleton (Label twoSteps.{w}) :=
  inferInstanceAs (Subsingleton (Fin 1))

/-- The one step is the Hecke input. -/
theorem heckeInputs_oneStep : heckeInputs (oneStep.{w} s) = {s} :=
  Set.ext fun _ => ⟨fun h => Option.some_injective _ h.2, fun h => ⟨rfl, congrArg some h⟩⟩

/-- The disc before the step. -/
abbrev before : ChainNode (oneStep.{w} s) :=
  stage _ rfl ∅ (Set.empty_subset _) fun _ _ _ h => h.elim

/-- The disc after the step. -/
abbrev after : ChainNode (oneStep.{w} s) :=
  stage _ rfl (heckeInputs _) subset_rfl fun _ _ h _ => (mem_heckeInputs_of_precedes h).1

/-- The disc after the first `i` of the two steps. -/
abbrev twoStage (i : ℕ) : ChainNode twoSteps.{w} :=
  stage _ rfl {a : Fin 2 | a.val < i} (fun _ _ => ⟨rfl, rfl⟩)
    fun _ _ ⟨_, h⟩ h' => lt_trans (Fin.lt_def.1 h) h'

/-- Of the two steps only the first precedes the other. -/
theorem transGen_precedes_iff {a b : Fin 2} :
    Relation.TransGen (Precedes twoSteps.{w}) a b ↔ a < b := by
  refine ⟨fun h => ?_, fun h => .single ⟨(0 : Fin 1), h⟩⟩
  induction h with
  | single h => obtain ⟨_, h⟩ := h; exact h
  | tail _ h ih => obtain ⟨_, h⟩ := h; exact lt_trans ih h

/-- Nodes on the disc around one label with the same steps are equal. -/
theorem eq_of_inputs_eq {ρ : FactorisationOperation.{w}} [Subsingleton (Label ρ)]
    {n m : ChainNode ρ} (hn : n.support.Nonempty) (hm : m.support.Nonempty) (hn' : n.punctured = ∅)
    (hm' : m.punctured = ∅) (h : n.inputs = m.inputs) : n = m :=
  ChainNode.ext ((Subsingleton.eq_univ_of_nonempty hn).trans
    (Subsingleton.eq_univ_of_nonempty hm).symm) (hn'.trans hm'.symm) h

/-- The inputs of one of the two steps. -/
theorem mem_inputsOver_toStep {s a : Fin 2} {U : Set (Fin 2)} :
    a ∈ inputsOver (toStep.{w} s) U ↔ a ∈ U ∧ a = s := by
  constructor
  · rintro ⟨-, b, hb, hab, hbs⟩
    obtain rfl : a = b := Option.some_injective _ hab
    exact ⟨hb, Option.some_injective _ hbs⟩
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, a, h, rfl, rfl⟩

/-- The steps before one of the two. -/
theorem mem_predecessors_toStep {s a : Fin 2} :
    a ∈ predecessors twoSteps (inputsBelow (toStep.{w} s)) ↔ a < s := by
  constructor
  · rintro ⟨-, b, hb, h⟩
    obtain ⟨-, rfl⟩ := mem_inputsOver_toStep.1 hb
    exact transGen_precedes_iff.1 h
  · exact fun h => ⟨fun h' => h.ne (mem_inputsOver_toStep.1 h').2, s,
      mem_inputsOver_toStep.2 ⟨trivial, rfl⟩, transGen_precedes_iff.2 h⟩

/-- All inputs go to the composite. -/
theorem mem_inputsOver_toComposite {a : Fin 2} {U : Set (Fin 1)} :
    a ∈ inputsOver toComposite.{w} U ↔ (0 : Fin 1) ∈ U := by
  constructor
  · rintro ⟨-, b, hb, -⟩
    exact Subsingleton.elim (α := Fin 1) b 0 ▸ hb
  · exact fun h => ⟨rfl, (0 : Fin 1), h, rfl, rfl⟩

/-- No step comes before the composite. -/
theorem notMem_predecessors_toComposite {a : Fin 2} :
    a ∉ predecessors twoSteps (inputsBelow toComposite.{w}) :=
  fun h => h.1 (mem_inputsOver_toComposite.2 trivial)

/-- A step starts after those before it. -/
theorem before_lift_toStep (s : Fin 2) : (before.{w} s).lift (toStep s) = twoStage s.val :=
  eq_of_inputs_eq ⟨_, (0 : Fin 1), trivial, rfl⟩ ⟨(0 : Fin 1), trivial⟩ (Set.image_empty _) rfl
    (Set.ext fun (_ : Fin 2) => (or_congr mem_inputsOver_toStep mem_predecessors_toStep).trans
      ⟨fun h => h.elim (fun h => h.1.elim) id, Or.inr⟩)

/-- And ends with it. -/
theorem after_lift_toStep (s : Fin 2) : (after.{w} s).lift (toStep s) = twoStage (s.val + 1) :=
  eq_of_inputs_eq ⟨_, (0 : Fin 1), trivial, rfl⟩ ⟨(0 : Fin 1), trivial⟩ (Set.image_empty _) rfl
    (Set.ext fun (_ : Fin 2) => (or_congr mem_inputsOver_toStep mem_predecessors_toStep).trans
      ⟨fun h => Nat.lt_succ_iff.2 (h.elim (fun h => h.2.le) le_of_lt), fun h =>
        (Nat.lt_succ_iff_lt_or_eq.1 h).symm.imp
          (fun h => ⟨(heckeInputs_oneStep s).ge (Fin.ext h), Fin.ext h⟩) id⟩)

/-- The composite starts at the start. -/
theorem before_lift_toComposite : (before.{w} (0 : Fin 1)).lift toComposite = twoStage 0 :=
  eq_of_inputs_eq ⟨_, (0 : Fin 1), trivial, rfl⟩ ⟨(0 : Fin 1), trivial⟩ (Set.image_empty _) rfl
    (Set.ext fun (_ : Fin 2) => iff_of_false (fun h => h.elim
      (fun h => (mem_inputsOver_toComposite.1 h).elim) notMem_predecessors_toComposite)
        (Nat.not_lt_zero _))

/-- And ends at the end. -/
theorem after_lift_toComposite : (after.{w} (0 : Fin 1)).lift toComposite = twoStage 2 :=
  eq_of_inputs_eq ⟨_, (0 : Fin 1), trivial, rfl⟩ ⟨(0 : Fin 1), trivial⟩ (Set.image_empty _) rfl
    (Set.ext fun (a : Fin 2) => iff_of_true (Or.inl (mem_inputsOver_toComposite.2
      ((heckeInputs_oneStep _).ge rfl))) a.isLt)

/-- Over one step every node restricts from the disc before it or from that after it. -/
theorem before_le_or_after_le (l : ChainNode (oneStep.{w} s)) : before s ≤ l ∨ after s ≤ l := by
  by_cases h : s ∈ l.inputs
  · refine Or.inr ⟨Set.subset_univ _, fun _ hj => hj.elim, fun a ha => absurd
      ⟨fun h' => ?_, fun h' => l.inputs_subset h'⟩ ha⟩
    have e : a = s := (heckeInputs_oneStep s).le h'
    exact (congrArg (· ∈ l.inputs) e).mpr h
  · refine Or.inl ⟨Set.subset_univ _, fun _ hj => hj.elim, fun a ha => absurd
      ⟨fun h' => h'.elim, fun h' => ?_⟩ ha⟩
    have e : a = s := (heckeInputs_oneStep s).le (l.inputs_subset h')
    exact h ((congrArg (· ∈ l.inputs) e).mp h')

/-- A node that restricts from both is punctured. -/
theorem offNode_le_of_le {l : ChainNode (oneStep.{w} s)} (h : before s ≤ l) (h' : after s ≤ l) :
    LanglandsTheory.Translations.offNode (ρ := oneStep s) rfl ≤ l := by
  refine LanglandsTheory.Translations.offNode_le _ fun j hj => ?_
  have hr : Reaches (oneStep.{w} s) s j := ⟨rfl, j, rfl⟩
  have hn : Near (oneStep.{w} s) l.support j := ⟨j, hj, trivial⟩
  by_cases hs : s ∈ l.inputs
  · exact h.2.2 s (fun e => e.2 hs) j hr hn
  · exact h'.2.2 s (fun e => hs (e.1 ((heckeInputs_oneStep s).ge rfl))) j hr hn

end Stages

end LanglandsStatement.AutomorphicFamilySanity
