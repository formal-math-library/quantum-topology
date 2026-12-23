/-
The reduced Khovanov cube modulo two, one edge at a time.
-/
import Canon.Lemmas.FloerAnalysis.BDC.ExteriorModel
import Canon.Lemmas.Diagram.CrossingDependency
import Canon.Lemmas.Diagram.TreeState
import Canon.Lemmas.Khovanov.EdgeMapCommute
import Canon.Lemmas.Khovanov.CubeDegree
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The reduced cube modulo two

The maps of the reduced Khovanov cube over the field with two elements on functions of labellings,
with what the identification of a graded cube with it uses.  A merge keeps the number of circles
labelled `x` and a split raises it by one.  When merges out of a state connect its circles, their
common kernel is carried by the labelling with `x` on every unmarked circle; when splits into it
do, their images and the labelling with `1` everywhere span everything.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Section 5.

## Main definitions

* `FloerAnalysis.Rigidity.stdMap`: the maps.
* `FloerAnalysis.Rigidity.degree`: the number of circles labelled `x`.

## Main results

* `FloerAnalysis.Rigidity.apply_eq_zero_of_stdMap_eq_zero`: the common kernel of merges.
* `FloerAnalysis.Rigidity.mem_of_splits`: the images of splits.
-/

open Finset Function KhovanovB KhovanovB.CubeCommutes Diagram Diagram.PD

namespace FloerAnalysis.Rigidity

/-! ### A refinement of circles -/

section Refinement

variable {X A B : Type*} [DecidableEq A] {fine : X → A} {coarse : X → B} {p q : X}

/-- The labelling of the finer circles with values `x` and `y` on the two new ones and those of
`ℓ` on the others. -/
noncomputable def lift (hf : Surjective fine) (coarse : X → B) (p q : X) (ℓ : B → Bool)
    (x y : Bool) (a : A) : Bool :=
  if a = fine p then x else if a = fine q then y else ℓ (coarse (surjInv hf a))

variable (hf : Surjective fine) (h : Refines fine coarse p q) (ℓ : B → Bool)

omit h in
theorem lift_left (x y : Bool) : lift hf coarse p q ℓ x y (fine p) = x := by
  simp [lift]

include h in
theorem lift_right (x y : Bool) : lift hf coarse p q ℓ x y (fine q) = y := by
  simp [lift, h.1.symm]

include h in
theorem lift_of_ne (x y : Bool) {z : X} (hp : fine z ≠ fine p) (hq : fine z ≠ fine q) :
    lift hf coarse p q ℓ x y (fine z) = ℓ (coarse z) := by
  simp only [lift, if_neg hp, if_neg hq]
  exact congrArg ℓ (h.of_fine_eq (surjInv_eq hf (fine z)))

include h in
/-- A labelling that agrees with `ℓ` away from the two circles is a lift. -/
theorem eq_lift (ℓf : A → Bool)
    (hag : ∀ z, fine z ≠ fine p → fine z ≠ fine q → ℓ (coarse z) = ℓf (fine z)) :
    ℓf = lift hf coarse p q ℓ (ℓf (fine p)) (ℓf (fine q)) := by
  funext a
  obtain ⟨z, rfl⟩ := hf a
  by_cases hp : fine z = fine p
  · rw [hp, lift_left hf]
  by_cases hq : fine z = fine q
  · rw [hq, lift_right hf h]
  rw [lift_of_ne hf h ℓ _ _ hp hq, hag z hp hq]

variable [Fintype X] [Fintype A] [DecidableEq B]

omit [DecidableEq B] in
include h in
/-- A sum over the labellings that agree with `ℓ` away from the two circles. -/
theorem sum_agree {R : Type*} [AddCommMonoid R] (K : (A → Bool) → R) :
    ∑ ℓf : A → Bool,
        (if ∀ z, fine z ≠ fine p → fine z ≠ fine q → ℓ (coarse z) = ℓf (fine z)
          then K ℓf else 0) =
      ∑ xy : Bool × Bool, K (lift hf coarse p q ℓ xy.1 xy.2) := by
  rw [← sum_filter]
  refine sum_bij' (fun ℓf _ => (ℓf (fine p), ℓf (fine q)))
    (fun xy _ => lift hf coarse p q ℓ xy.1 xy.2) (fun _ _ => mem_univ _) (fun xy _ => ?_)
    (fun ℓf hℓ => (eq_lift hf h ℓ ℓf (mem_filter.1 hℓ).2).symm)
    (fun xy _ => by simp [lift_left hf, lift_right hf h]) fun ℓf hℓ => by
      rw [← eq_lift hf h ℓ ℓf (mem_filter.1 hℓ).2]
  exact mem_filter.2 ⟨mem_univ _, fun z hp hq => (lift_of_ne hf h ℓ _ _ hp hq).symm⟩

omit [DecidableEq B] in
include h in
/-- Into a merge only the lifts of the target contribute. -/
theorem sum_mul_edgeCoeff_merge (K : (A → Bool) → ZMod 2) :
    ∑ ℓf, K ℓf * ((edgeCoeff fine coarse p q CubeCommutes.mulCoeff CubeCommutes.comulCoeff
        ℓf ℓ : ℤ) : ZMod 2) =
      if ℓ (coarse p) = true then
        K (lift hf coarse p q ℓ true false) + K (lift hf coarse p q ℓ false true)
      else K (lift hf coarse p q ℓ false false) := by
  calc _ = ∑ ℓf : A → Bool,
        (if ∀ z, fine z ≠ fine p → fine z ≠ fine q → ℓ (coarse z) = ℓf (fine z) then
          K ℓf * ((CubeCommutes.mulCoeff (ℓf (fine p)) (ℓf (fine q)) (ℓ (coarse p)) : ℤ) : ZMod 2)
        else 0) := by
        refine sum_congr rfl fun ℓf _ => ?_
        simp only [edgeCoeff, if_neg h.1]
        split_ifs <;> simp
    _ = _ := by
        rw [sum_agree hf h ℓ, Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, lift_left hf, lift_right hf h]
        cases ℓ (coarse p) <;> simp [CubeCommutes.mulCoeff]

include h in
/-- Out of a split only the lifts of the source contribute. -/
theorem sum_edgeCoeff_mul_split (K : (A → Bool) → ZMod 2) :
    ∑ ℓf, ((edgeCoeff coarse fine p q CubeCommutes.mulCoeff CubeCommutes.comulCoeff
        ℓ ℓf : ℤ) : ZMod 2) * K ℓf =
      if ℓ (coarse p) = true then K (lift hf coarse p q ℓ true true)
      else K (lift hf coarse p q ℓ true false) + K (lift hf coarse p q ℓ false true) := by
  have hcond : ∀ ℓf : A → Bool,
      (∀ z, coarse z ≠ coarse p → coarse z ≠ coarse q → ℓf (fine z) = ℓ (coarse z)) ↔
        ∀ z, fine z ≠ fine p → fine z ≠ fine q → ℓ (coarse z) = ℓf (fine z) := by
    refine fun ℓf => forall_congr' fun z => ?_
    have e := h.coarse_eq_iff z
    rw [← h.2.1]
    constructor
    · exact fun hh hp hq => (hh (fun hz => (e.1 hz).elim hp hq)
        fun hz => (e.1 hz).elim hp hq).symm
    · exact fun hh hz _ => (hh (fun hp => hz (e.2 (Or.inl hp))) fun hq => hz (e.2 (Or.inr hq))).symm
  calc _ = ∑ ℓf : A → Bool,
        (if ∀ z, fine z ≠ fine p → fine z ≠ fine q → ℓ (coarse z) = ℓf (fine z) then
          ((CubeCommutes.comulCoeff (ℓ (coarse p)) (ℓf (fine p)) (ℓf (fine q)) : ℤ) : ZMod 2) *
            K ℓf
        else 0) := by
        refine sum_congr rfl fun ℓf _ => ?_
        simp only [edgeCoeff, if_pos h.2.1, hcond ℓf]
        split_ifs <;> simp
    _ = _ := by
        rw [sum_agree hf h ℓ, Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, lift_left hf, lift_right hf h]
        cases ℓ (coarse p) <;> simp [CubeCommutes.comulCoeff]

omit [Fintype X] [Fintype A] [DecidableEq A] in
include h in
/-- A labelling of the finer circles gives one of the coarser ones with any value on the circle of
`p`. -/
theorem exists_push (hg : Surjective coarse) (ℓf : A → Bool) (v : Bool) :
    ∃ ℓ : B → Bool, ℓ (coarse p) = v ∧
      (∀ z, coarse z ≠ coarse p → ℓ (coarse z) = ℓf (fine z)) ∧
      ∀ z, fine z ≠ fine p → fine z ≠ fine q → ℓ (coarse z) = ℓf (fine z) := by
  refine ⟨fun b => if b = coarse p then v else ℓf (fine (surjInv hg b)), if_pos rfl, ?_, ?_⟩
  all_goals intro z
  · intro hz
    beta_reduce
    rw [if_neg hz]
    rcases (h.2.2 _ z).1 (surjInv_eq hg (coarse z)) with e | ⟨-, e⟩
    · rw [e]
    · exact absurd ((h.coarse_eq_iff z).2 e) hz
  · intro hp hq
    beta_reduce
    rw [if_neg fun e => ((h.coarse_eq_iff z).1 e).elim hp hq]
    rcases (h.2.2 _ z).1 (surjInv_eq hg (coarse z)) with e | ⟨-, e⟩
    · rw [e]
    · exact absurd e (not_or.2 ⟨hp, hq⟩)

variable [Fintype B]

omit [DecidableEq A] [Fintype X] [DecidableEq B] in
include hf h in
/-- The labels `x` of two labellings that agree away from the two circles. -/
theorem card_marks_add (hg : Surjective coarse) (ℓf : A → Bool)
    (hag : ∀ z, fine z ≠ fine p → fine z ≠ fine q → ℓ (coarse z) = ℓf (fine z)) :
    ((Exterior.marks ℓ).card : ℤ) + (if ℓf (fine p) = true then 1 else 0) +
        (if ℓf (fine q) = true then 1 else 0) =
      (Exterior.marks ℓf).card + if ℓ (coarse p) = true then 1 else 0 := by
  have key := CubeDegree.Refines.sum_label h hf hg (fun a => if ℓf a = true then (1 : ℤ) else 0)
    (fun b => if ℓ b = true then (1 : ℤ) else 0) fun z hp hq => by rw [hag z hp hq]
  simpa only [Finset.sum_boole] using key

end Refinement

/-- No map of an edge leads from a labelling with `x` on the circle of a point to one with the
unit there. -/
theorem edgeCoeff_eq_zero_of_marked {X A B : Type*} [Fintype X] [DecidableEq A] [DecidableEq B]
    {f : X → A} {g : X → B} {p q : X} (h : MergeOrSplit f g p q) (z : X) {ℓ : A → Bool}
    {ℓ' : B → Bool} (hz : ℓ (f z) = true) (hz' : ℓ' (g z) = false) :
    edgeCoeff f g p q CubeCommutes.mulCoeff CubeCommutes.comulCoeff ℓ ℓ' = 0 := by
  unfold edgeCoeff
  split_ifs with hag hpq
  · have hfz : f z = f p := by
      by_contra hne
      have := hag z hne (hpq ▸ hne)
      rw [hz, hz'] at this
      exact Bool.noConfusion this
    have hp : ℓ (f p) = true := hfz ▸ hz
    rcases ((h.split hpq).coarse_eq_iff z).1 hfz with e | e <;>
      simp [CubeCommutes.comulCoeff, hp, ← e, hz']
  · have hon : f z = f p ∨ f z = f q := by
      by_contra hne
      rw [not_or] at hne
      have := hag z hne.1 hne.2
      rw [hz, hz'] at this
      exact Bool.noConfusion this
    have hg : g z = g p := ((h.merge hpq).coarse_eq_iff z).2 hon
    rcases hon with e | e <;> simp [CubeCommutes.mulCoeff, ← e, ← hg, hz, hz']
  · rfl

/-! ### The rules of a common kernel -/

/-- **A function that obeys the rules of merges along a connected relation vanishes** on every
labelling with the unit on some unmarked circle. -/
theorem eq_zero_of_rules {α : Type*} [DecidableEq α] {R : α → α → Prop} (M : α)
    (hconn : ∀ a, Relation.EqvGen R a M) (f : (α → Bool) → ZMod 2)
    (hzero : ∀ a b, R a b → ∀ ℓ, ℓ M = false → ℓ a = false → ℓ b = false → f ℓ = 0)
    (hswap : ∀ a b, R a b → a ≠ M → b ≠ M → ∀ ℓ, ℓ M = false → ℓ a = true → ℓ b = false →
      f ℓ = f (update (update ℓ a false) b true))
    (hswap' : ∀ a b, R a b → a ≠ M → b ≠ M → ∀ ℓ, ℓ M = false → ℓ a = false → ℓ b = true →
      f ℓ = f (update (update ℓ a true) b false))
    {ℓ : α → Bool} (hM : ℓ M = false) {a : α} (ha : a ≠ M) (hℓ : ℓ a = false) : f ℓ = 0 := by
  let S : α → α → Prop := fun a b => R a b ∨ R b a
  have hpath : Relation.ReflTransGen S a M := by
    have hrev : ∀ {a b}, Relation.ReflTransGen S a b → Relation.ReflTransGen S b a := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ h ih => exact .head h.symm ih
    have key : ∀ {a b}, Relation.EqvGen R a b → Relation.ReflTransGen S a b := by
      intro a b hab
      induction hab with
      | rel a b h => exact .single (Or.inl h)
      | refl a => exact .refl
      | symm a b _ ih => exact hrev ih
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    exact key (hconn a)
  revert ℓ ha
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => intro ℓ _ ha; exact absurd rfl ha
  | @head a b hab _ ih =>
    intro ℓ hM ha hℓ
    cases hb : ℓ b
    · rcases hab with h | h
      exacts [hzero a b h ℓ hM hℓ hb, hzero b a h ℓ hM hb hℓ]
    · have hbM : b ≠ M := fun e => by rw [e, hM] at hb; exact Bool.false_ne_true hb
      have hba : b ≠ a := fun e => by rw [e, hℓ] at hb; exact Bool.false_ne_true hb
      rcases hab with h | h
      · rw [hswap' a b h ha hbM ℓ hM hℓ hb]
        exact ih (by simp [hbM.symm, ha.symm, hM]) hbM (update_self ..)
      · rw [hswap b a h hbM ha ℓ hM hb hℓ]
        exact ih (by simp [hbM.symm, ha.symm, hM]) hbM (by simp [hba])

/-! ### The cube -/

variable {E : PD} (p : E.Edge)

/-- The functions of the reduced labellings of a state. -/
abbrev Std (s : E.State) : Type :=
  Exterior.ReducedLabel E p s → ZMod 2

/-- The number of circles labelled `x`. -/
def degree {s : E.State} (ℓ : E.Circle s → Bool) : ℕ :=
  (Exterior.marks ℓ).card

/-- The maps of the reduced cube modulo two. -/
noncomputable def stdMap (s t : E.State) : Std p s →ₗ[ZMod 2] Std p t :=
  Matrix.vecMulLinear (Matrix.of fun ℓ ℓ' =>
    ∑ c, ((edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff E c ⟨s, ℓ.1⟩ ⟨t, ℓ'.1⟩ : ℤ) :
      ZMod 2))

variable {p} {s t : E.State} {c : E.Crossing}

/-- The incidence of an edge is the map of its circles. -/
theorem edgeIncidence_eq_coeff (hc : s c = false) (ht : t = update s c true)
    (ℓ : E.Circle s → Bool) (ℓ' : E.Circle t → Bool) :
    edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff E c ⟨s, ℓ⟩ ⟨t, ℓ'⟩ =
      edgeCoeff (E.circleOf s) (E.circleOf t) (E.edgeOf (c, 0)) (E.edgeOf (c, 2))
        CubeCommutes.mulCoeff CubeCommutes.comulCoeff ℓ ℓ' := by
  subst ht
  exact Exterior.edgeIncidence_eq_edgeCoeff E.isPlanar hc ℓ ℓ'

/-- The map along an edge. -/
theorem stdMap_apply (hc : s c = false) (ht : t = update s c true) (f : Std p s)
    (ℓ' : Exterior.ReducedLabel E p t) :
    stdMap p s t f ℓ' = ∑ ℓ, f ℓ *
      ((edgeCoeff (E.circleOf s) (E.circleOf t) (E.edgeOf (c, 0)) (E.edgeOf (c, 2))
        CubeCommutes.mulCoeff CubeCommutes.comulCoeff ℓ.1 ℓ'.1 : ℤ) : ZMod 2) := by
  refine sum_congr rfl fun ℓ _ => congrArg (f ℓ * ·) ?_
  simp only [Matrix.of_apply]
  rw [sum_eq_single c]
  · rw [edgeIncidence_eq_coeff hc ht]
  · intro k _ hk
    rw [edgeIncidence, if_neg, Int.cast_zero]
    rintro ⟨h, e, -⟩
    have := congrFun (ht.symm.trans e) k
    rw [update_of_ne hk, update_self] at this
    exact Bool.false_ne_true (h.symm.trans this)
  · exact fun h => absurd (mem_univ c) h

/-- A function extended by zero to all labellings. -/
noncomputable def extend (f : Std p s) (ℓ : E.Circle s → Bool) : ZMod 2 :=
  if h : ℓ (E.circleOf s p) = false then f ⟨ℓ, h⟩ else 0

theorem extend_of_eq (f : Std p s) (ℓ : Exterior.ReducedLabel E p s) : extend f ℓ.1 = f ℓ :=
  dif_pos ℓ.2

/-- A sum over reduced labellings is one over all. -/
theorem sum_extend (f : Std p s) (K : (E.Circle s → Bool) → ZMod 2) :
    ∑ ℓ, f ℓ * K ℓ.1 = ∑ ℓ, extend f ℓ * K ℓ := by
  rw [← sum_filter_add_sum_filter_not univ (fun ℓ : E.Circle s → Bool =>
      ℓ (E.circleOf s p) = false) (fun ℓ => extend f ℓ * K ℓ),
    sum_eq_zero (s := univ.filter fun ℓ : E.Circle s → Bool => ¬ ℓ (E.circleOf s p) = false)
      fun ℓ hℓ => by rw [extend, dif_neg (mem_filter.1 hℓ).2, zero_mul],
    add_zero, sum_subtype _ (p := fun ℓ : E.Circle s → Bool => ℓ (E.circleOf s p) = false)
      (fun ℓ => by simp) (fun ℓ => extend f ℓ * K ℓ)]
  exact sum_congr rfl fun ℓ _ => by rw [extend_of_eq]

/-- The two maps of circles of a merge. -/
theorem refines_merge (hc : s c = false) (ht : t = update s c true) (hm : ¬ E.IsSelfMeet s c) :
    Refines (E.circleOf s) (E.circleOf t) (E.edgeOf (c, 0)) (E.edgeOf (c, 2)) := by
  subst ht
  exact ((isMergeSplit_of_isPlanar E.isPlanar) s c hc).merge hm

/-- The two maps of circles of a split. -/
theorem refines_split (hc : s c = false) (ht : t = update s c true) (hm : E.IsSelfMeet s c) :
    Refines (E.circleOf t) (E.circleOf s) (E.edgeOf (c, 0)) (E.edgeOf (c, 2)) := by
  subst ht
  exact ((isMergeSplit_of_isPlanar E.isPlanar) s c hc).split hm

/-- **Into a merge.** -/
theorem stdMap_apply_merge (hc : s c = false) (ht : t = update s c true)
    (hm : ¬ E.IsSelfMeet s c) (f : Std p s) (ℓ' : Exterior.ReducedLabel E p t) :
    stdMap p s t f ℓ' =
      if ℓ'.1 (E.dartCircle t (c, 0)) = true then
        extend f (lift (E.circleOf_surjective s) (E.circleOf t) (E.edgeOf (c, 0)) (E.edgeOf (c, 2))
            ℓ'.1 true false) +
          extend f (lift (E.circleOf_surjective s) (E.circleOf t) (E.edgeOf (c, 0))
            (E.edgeOf (c, 2)) ℓ'.1 false true)
      else extend f (lift (E.circleOf_surjective s) (E.circleOf t) (E.edgeOf (c, 0))
        (E.edgeOf (c, 2)) ℓ'.1 false false) := by
  rw [stdMap_apply hc ht, sum_extend f fun ℓ => ((edgeCoeff _ _ _ _ _ _ ℓ ℓ'.1 : ℤ) : ZMod 2),
    sum_mul_edgeCoeff_merge (E.circleOf_surjective s) (refines_merge hc ht hm) ℓ'.1,
    PD.circleOf_edgeOf]

/-- **Out of a split.** -/
theorem sum_stdMap_split (hc : s c = false) (ht : t = update s c true) (hm : E.IsSelfMeet s c)
    (K : Std p t) (ℓ : Exterior.ReducedLabel E p s) :
    ∑ ℓ', stdMap p s t (Pi.single ℓ 1) ℓ' * K ℓ' =
      if ℓ.1 (E.dartCircle s (c, 0)) = true then
        extend K (lift (E.circleOf_surjective t) (E.circleOf s) (E.edgeOf (c, 0)) (E.edgeOf (c, 2))
          ℓ.1 true true)
      else
        extend K (lift (E.circleOf_surjective t) (E.circleOf s) (E.edgeOf (c, 0)) (E.edgeOf (c, 2))
            ℓ.1 true false) +
          extend K (lift (E.circleOf_surjective t) (E.circleOf s) (E.edgeOf (c, 0))
            (E.edgeOf (c, 2)) ℓ.1 false true) := by
  have key := sum_edgeCoeff_mul_split (E.circleOf_surjective t) (refines_split hc ht hm) ℓ.1
    (extend K)
  rw [PD.circleOf_edgeOf] at key
  rw [← key]
  simp only [mul_comm _ (extend K _), ← sum_extend K fun ℓ' =>
    ((edgeCoeff _ _ _ _ _ _ ℓ.1 ℓ' : ℤ) : ZMod 2)]
  refine sum_congr rfl fun ℓ' _ => ?_
  rw [mul_comm (K ℓ'), stdMap_apply hc ht, sum_eq_single ℓ]
  · rw [Pi.single_eq_same, one_mul]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, zero_mul]
  · exact fun h => absurd (mem_univ ℓ) h

/-- The composites around a square agree. -/
theorem stdMap_comm {a b : E.Crossing} (ha : s a = false) (hb : s b = false) (hne : a ≠ b) :
    stdMap p (toggle s a) (toggle (toggle s a) b) ∘ₗ stdMap p s (toggle s a) =
      stdMap p (toggle s b) (toggle (toggle s a) b) ∘ₗ stdMap p s (toggle s b) := by
  classical
  set u := toggle (toggle s a) b
  -- a composite entry is a sum over all enhanced states
  have key : ∀ {a b : E.Crossing}, s a = false → s b = false → a ≠ b →
      toggle (toggle s a) b = u → ∀ (f : Std p s) (z : Exterior.ReducedLabel E p u),
      stdMap p (toggle s a) u (stdMap p s (toggle s a) f) z = ∑ ℓ, f ℓ *
        ((∑ y, edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff E a ⟨s, ℓ.1⟩ y *
          edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff E b y ⟨u, z.1⟩ : ℤ) : ZMod 2) := by
    intro a b ha hb hne hu f z
    have hb' : toggle s a b = false := by rw [toggle_of_ne s hne.symm, hb]
    rw [stdMap_apply hb' (by rw [← hu, toggle_of_false hb'])]
    simp only [stdMap_apply ha (toggle_of_false ha), sum_mul, mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [← mul_sum]
    refine congrArg (f ℓ * ·) ?_
    have hu' : u = update (toggle s a) b true := by rw [← hu, toggle_of_false hb']
    rw [Int.cast_sum]
    symm
    refine Finset.sum_of_injOn (fun y : Exterior.ReducedLabel E p (toggle s a) =>
        (⟨toggle s a, y.1⟩ : EnhancedState E)) ?_ ?_ ?_ ?_ |>.symm
    · intro y _ y' _ e
      exact Subtype.ext (by simpa using e)
    · exact fun y _ => mem_univ _
    · rintro ⟨w, ℓy⟩ - hy
      rw [Int.cast_mul]
      by_cases h1 : w = toggle s a
      · subst h1
        by_cases h2 : ℓy (E.circleOf _ p) = false
        · exact absurd ⟨⟨ℓy, h2⟩, mem_univ _, rfl⟩ hy
        · refine mul_eq_zero_of_right _ ?_
          rw [edgeIncidence_eq_edgeEntry E.isPlanar, CubeCommutes.edgeEntry, if_pos ⟨hb', hu'⟩]
          refine Eq.trans (congrArg Int.cast ?_) Int.cast_zero
          exact edgeCoeff_eq_zero_of_marked
            ((isMergeSplit_of_isPlanar E.isPlanar).mergeOrSplit _ _ b hb' hu') p
            (Bool.eq_true_of_not_eq_false h2 :) z.2
      · refine mul_eq_zero_of_left ?_ _
        rw [edgeIncidence, if_neg, Int.cast_zero]
        exact fun h => h1 (h.2.1.trans (toggle_of_false ha).symm)
    · intro y _
      rw [Int.cast_mul, edgeIncidence_eq_coeff ha (toggle_of_false ha),
        edgeIncidence_eq_coeff hb' hu']
  refine LinearMap.ext fun f => funext fun z => ?_
  simp only [LinearMap.comp_apply]
  rw [key ha hb hne rfl, key hb ha hne.symm (toggle_comm s b a)]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [sum_edgeIncidence_mul_comm E.isPlanar hne]

/-! ### Degrees -/

/-- The part of a function in one degree. -/
noncomputable def degreeProj (s : E.State) (j : ℤ) : Std p s →ₗ[ZMod 2] Std p s where
  toFun f ℓ := if (degree ℓ.1 : ℤ) = j then f ℓ else 0
  map_add' f f' := funext fun ℓ => by
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a f := funext fun ℓ => by
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- The value of a part. -/
theorem degreeProj_apply (j : ℤ) (f : Std p s) (ℓ : Exterior.ReducedLabel E p s) :
    degreeProj s j f ℓ = if (degree ℓ.1 : ℤ) = j then f ℓ else 0 :=
  rfl

/-- **A merge keeps the degree and a split raises it by one.** -/
theorem stdMap_degreeProj (hc : s c = false) (ht : t = update s c true) {σ : ℤ}
    (hσ : (¬ E.IsSelfMeet s c ∧ σ = 0) ∨ (E.IsSelfMeet s c ∧ σ = 1)) (j : ℤ) (f : Std p s) :
    stdMap p s t (degreeProj s j f) = degreeProj t (j + σ) (stdMap p s t f) := by
  funext ℓ'
  rw [degreeProj_apply, stdMap_apply hc ht, stdMap_apply hc ht]
  have key : ∀ ℓ : Exterior.ReducedLabel E p s,
      edgeCoeff (E.circleOf s) (E.circleOf t) (E.edgeOf (c, 0)) (E.edgeOf (c, 2))
        CubeCommutes.mulCoeff CubeCommutes.comulCoeff ℓ.1 ℓ'.1 ≠ 0 →
      (degree ℓ'.1 : ℤ) = degree ℓ.1 + σ := by
    intro ℓ hne
    unfold edgeCoeff at hne
    split_ifs at hne with hag hpq
    · obtain ⟨hm, rfl⟩ : E.IsSelfMeet s c ∧ σ = 1 := hσ.resolve_left fun h => h.1 hpq
      have h := refines_split hc ht hm
      have := card_marks_add (E.circleOf_surjective t) h ℓ.1 (E.circleOf_surjective s) ℓ'.1
        fun z hp hq => (hag z
          (fun e => ((h.coarse_eq_iff z).1 e).elim hp hq)
          (fun e => ((h.coarse_eq_iff z).1 (e.trans hpq.symm)).elim hp hq)).symm
      revert hne this
      simp only [degree]
      cases ℓ.1 (E.circleOf s (E.edgeOf (c, 0))) <;>
        cases ℓ'.1 (E.circleOf t (E.edgeOf (c, 0))) <;>
        cases ℓ'.1 (E.circleOf t (E.edgeOf (c, 2))) <;>
        simp [CubeCommutes.comulCoeff] <;> omega
    · obtain ⟨hm, rfl⟩ : ¬ E.IsSelfMeet s c ∧ σ = 0 := hσ.resolve_right fun h => hpq h.1
      have := card_marks_add (E.circleOf_surjective s) (refines_merge hc ht hm) ℓ'.1
        (E.circleOf_surjective t) ℓ.1 hag
      revert hne this
      simp only [degree]
      cases ℓ.1 (E.circleOf s (E.edgeOf (c, 0))) <;>
        cases ℓ.1 (E.circleOf s (E.edgeOf (c, 2))) <;>
        cases ℓ'.1 (E.circleOf t (E.edgeOf (c, 0))) <;>
        simp [CubeCommutes.mulCoeff]
    · exact absurd rfl hne
  rw [ite_sum_zero]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [degreeProj_apply]
  rcases eq_or_ne (edgeCoeff (E.circleOf s) (E.circleOf t) (E.edgeOf (c, 0)) (E.edgeOf (c, 2))
      CubeCommutes.mulCoeff CubeCommutes.comulCoeff ℓ.1 ℓ'.1) 0 with e | e
  · simp [e]
  · have := key ℓ e
    split_ifs <;> first | rfl | omega | simp

/-- The labelling with the unit on every circle. -/
def unitLabel (s : E.State) : Exterior.ReducedLabel E p s :=
  ⟨fun _ => false, rfl⟩

/-- The labelling with `x` on every unmarked circle. -/
def topLabel (s : E.State) : Exterior.ReducedLabel E p s :=
  ⟨fun A => decide (A ≠ E.circleOf s p), by simp⟩

/-- The unit labelling has degree zero. -/
theorem degree_unitLabel (s : E.State) : degree (unitLabel (p := p) s).1 = 0 := by
  simp [degree, Exterior.marks, unitLabel]

/-- A reduced labelling has at most one `x` fewer than circles, with equality only on top. -/
theorem degree_lt_of_ne_topLabel (ℓ : Exterior.ReducedLabel E p s) (h : ℓ ≠ topLabel s) :
    degree ℓ.1 + 1 < Fintype.card (E.Circle s) := by
  obtain ⟨A, hA⟩ : ∃ A, ℓ.1 A ≠ (topLabel (p := p) s).1 A :=
    Function.ne_iff.1 fun e => h (Subtype.ext e)
  have hAp : A ≠ E.circleOf s p := by
    rintro rfl
    exact hA (ℓ.2.trans (topLabel s).2.symm)
  have hsub : Exterior.marks ℓ.1 ⊆ (univ.erase A).erase (E.circleOf s p) := by
    intro B hB
    rw [Finset.mem_filter] at hB
    refine mem_erase.2 ⟨fun e => ?_, mem_erase.2 ⟨fun e => hA ?_, mem_univ _⟩⟩
    · rw [e, ℓ.2] at hB
      exact Bool.false_ne_true hB.2
    · subst e
      simp [topLabel, hAp, hB.2]
  have := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.2 ⟨hAp.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
    card_univ] at this
  have h1 : 1 < Fintype.card (E.Circle s) := Fintype.one_lt_card_iff.2 ⟨A, _, hAp⟩
  simp only [degree]
  omega

/-- The top labelling has one `x` fewer than circles. -/
theorem degree_topLabel (s : E.State) :
    degree (topLabel (p := p) s).1 + 1 = Fintype.card (E.Circle s) := by
  have : Exterior.marks (topLabel (p := p) s).1 = univ.erase (E.circleOf s p) := by
    ext A
    simp [topLabel]
  rw [degree, this, card_erase_of_mem (mem_univ _), card_univ]
  have : 0 < Fintype.card (E.Circle s) := Fintype.card_pos_iff.2 ⟨E.circleOf s p⟩
  omega

/-- There are two to the number of unmarked circles reduced labellings. -/
theorem finrank_std (s : E.State) :
    Module.finrank (ZMod 2) (Std p s) = 2 ^ (Fintype.card (E.Circle s) - 1) := by
  let e : Exterior.ReducedLabel E p s ≃ ({A // A ≠ E.circleOf s p} → Bool) :=
    { toFun := fun ℓ A => ℓ.1 A.1
      invFun := fun m => ⟨fun A => if h : A = E.circleOf s p then false else m ⟨A, h⟩, dif_pos rfl⟩
      left_inv := fun ℓ => Subtype.ext <| funext fun A => by
        by_cases h : A = E.circleOf s p
        · subst h
          simp [ℓ.2]
        · simp [h]
      right_inv := fun m => funext fun A => dif_neg A.2 }
  rw [Module.finrank_pi, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-! ### Merges out of a state and splits into it -/

/-- **The common kernel of merges** that connect the circles is carried by the top labelling. -/
theorem apply_eq_zero_of_stdMap_eq_zero (T : Finset E.Crossing) (hT : ∀ k ∈ T, s k = false)
    (hconn : ∀ A B, Relation.EqvGen (E.MeetAlong s T) A B) {f : Std p s}
    (hf : ∀ k ∈ T, ¬ E.IsSelfMeet s k → stdMap p s (toggle s k) f = 0)
    {ℓ : Exterior.ReducedLabel E p s} (hℓ : ℓ ≠ topLabel s) : f ℓ = 0 := by
  obtain ⟨A, hA, hAℓ⟩ : ∃ A, A ≠ E.circleOf s p ∧ ℓ.1 A = false := by
    by_contra hall
    push Not at hall
    refine hℓ (Subtype.ext <| funext fun A => ?_)
    by_cases h : A = E.circleOf s p
    · subst h
      simp [topLabel, ℓ.2]
    · simp [topLabel, h, hall A h]
  rw [← extend_of_eq f ℓ]
  let R : E.Circle s → E.Circle s → Prop := fun A B =>
    ∃ k ∈ T, ¬ E.IsSelfMeet s k ∧ A = E.dartCircle s (k, 0) ∧ B = E.dartCircle s (k, 2)
  have hR : ∀ A B, Relation.EqvGen R A B := fun A B => by
    induction hconn A B with
    | rel A B h =>
      obtain ⟨k, hk, rfl, rfl⟩ := h
      by_cases hm : E.IsSelfMeet s k
      · rw [show E.dartCircle s (k, 0) = E.dartCircle s (k, 2) from hm]
        exact .refl _
      · exact .rel _ _ ⟨k, hk, hm, rfl, rfl⟩
    | refl A => exact .refl _
    | symm A B _ ih => exact .symm _ _ ih
    | trans A B C _ _ ih ih' => exact .trans _ _ _ ih ih'
  -- the value of the image on a labelling of the merged circles
  have himage : ∀ (k : E.Crossing), k ∈ T → ¬ E.IsSelfMeet s k →
      ∀ (m : E.Circle s → Bool) (v : Bool), m (E.circleOf s p) = false →
      (v = true → E.circleOf s p ≠ E.dartCircle s (k, 0) ∧
        E.circleOf s p ≠ E.dartCircle s (k, 2)) →
      ∃ g : Bool → Bool → E.Circle s → Bool,
        (∀ x y, g x y (E.dartCircle s (k, 0)) = x ∧ g x y (E.dartCircle s (k, 2)) = y ∧
          ∀ B, B ≠ E.dartCircle s (k, 0) → B ≠ E.dartCircle s (k, 2) → g x y B = m B) ∧
        if v = true then extend f (g true false) + extend f (g false true) = 0
          else extend f (g false false) = 0 := by
    intro k hk hm m v hmp hv
    have ht := toggle_of_false (hT k hk)
    have h := refines_merge (hT k hk) ht hm
    obtain ⟨ℓ', h1, h2, h3⟩ := exists_push h (E.circleOf_surjective _) m v
    have hred : ℓ' (E.circleOf (toggle s k) p) = false := by
      by_cases e : E.circleOf (toggle s k) p =
          E.circleOf (toggle s k) (E.edgeOf (k, 0))
      · rw [e, h1]
        by_contra hv'
        obtain ⟨a, b⟩ := hv (Bool.eq_true_of_not_eq_false hv')
        rcases (h.coarse_eq_iff p).1 e with e' | e'
        · exact a (by rw [e', PD.circleOf_edgeOf])
        · exact b (by rw [e', PD.circleOf_edgeOf])
      · rw [h2 p e, hmp]
    have he := congrFun (hf k hk hm) ⟨ℓ', hred⟩
    rw [stdMap_apply_merge (hT k hk) ht hm, Pi.zero_apply,
      ← PD.circleOf_edgeOf E (toggle s k) (k, 0)] at he
    simp only [h1] at he
    refine ⟨lift (E.circleOf_surjective s) (E.circleOf _) (E.edgeOf (k, 0)) (E.edgeOf (k, 2)) ℓ',
      fun x y => ⟨?_, ?_, fun B hB hB' => ?_⟩, ?_⟩
    · rw [← PD.circleOf_edgeOf E s (k, 0)]
      exact lift_left _ _ _ _
    · rw [← PD.circleOf_edgeOf E s (k, 2)]
      exact lift_right _ h _ _ _
    · obtain ⟨z, rfl⟩ := E.circleOf_surjective s B
      rw [← PD.circleOf_edgeOf E s (k, 0)] at hB
      rw [← PD.circleOf_edgeOf E s (k, 2)] at hB'
      rw [lift_of_ne _ h _ _ _ hB hB', h3 z hB hB']
    · cases v <;> simpa using he
  refine eq_zero_of_rules (R := R) (E.circleOf s p) (fun a => hR a _) (extend f)
    (fun a b hab m hm ha hb => ?_) (fun a b hab ha' hb' m hm ha hb => ?_)
    (fun a b hab ha' hb' m hm ha hb => ?_) ℓ.2 hA hAℓ
  all_goals obtain ⟨k, hk, hsm, rfl, rfl⟩ := hab
  · obtain ⟨g, hg, he⟩ := himage k hk hsm m false hm (by simp)
    rw [if_neg Bool.false_ne_true] at he
    convert he using 2
    funext B
    by_cases h0 : B = E.dartCircle s (k, 0)
    · rw [h0, (hg _ _).1, ha]
    by_cases h2 : B = E.dartCircle s (k, 2)
    · rw [h2, (hg _ _).2.1, hb]
    rw [(hg _ _).2.2 B h0 h2]
  all_goals
    obtain ⟨g, hg, he⟩ := himage k hk hsm m true hm fun _ => ⟨ha'.symm, hb'.symm⟩
    rw [if_pos rfl, CharTwo.add_eq_zero] at he
  · rw [show m = g true false from ?_, he]
    · congr 1
      funext B
      by_cases h0 : B = E.dartCircle s (k, 0)
      · rw [h0, (hg _ _).1]
        simp [Function.update,
          show ¬ E.dartCircle s (k, 0) = E.dartCircle s (k, 2) from hsm]
      by_cases h2 : B = E.dartCircle s (k, 2)
      · rw [h2, (hg _ _).2.1]
        simp [Function.update]
      rw [(hg _ _).2.2 B h0 h2]
      simp [Function.update, h0, h2, (hg true false).2.2 B h0 h2]
    · funext B
      by_cases h0 : B = E.dartCircle s (k, 0)
      · rw [h0, (hg _ _).1, ha]
      by_cases h2 : B = E.dartCircle s (k, 2)
      · rw [h2, (hg _ _).2.1, hb]
      rw [(hg _ _).2.2 B h0 h2]
  · rw [show m = g false true from ?_, ← he]
    · congr 1
      funext B
      by_cases h0 : B = E.dartCircle s (k, 0)
      · rw [h0, (hg _ _).1]
        simp [Function.update,
          show ¬ E.dartCircle s (k, 0) = E.dartCircle s (k, 2) from hsm]
      by_cases h2 : B = E.dartCircle s (k, 2)
      · rw [h2, (hg _ _).2.1]
        simp [Function.update]
      rw [(hg _ _).2.2 B h0 h2]
      simp [Function.update, h0, h2, (hg false true).2.2 B h0 h2]
    · funext B
      by_cases h0 : B = E.dartCircle s (k, 0)
      · rw [h0, (hg _ _).1, ha]
      by_cases h2 : B = E.dartCircle s (k, 2)
      · rw [h2, (hg _ _).2.1, hb]
      rw [(hg _ _).2.2 B h0 h2]

/-- **The images of splits** that connect the circles span everything with the unit labelling. -/
theorem mem_of_splits (T : Finset E.Crossing) (hT : ∀ k ∈ T, s k = true)
    (hconn : ∀ A B, Relation.EqvGen (E.MeetAlong s T) A B) (W : Submodule (ZMod 2) (Std p s))
    (hunit : Pi.single (unitLabel s) 1 ∈ W)
    (hsplit : ∀ k ∈ T, ¬ E.IsSelfMeet s k →
      ∀ g, stdMap p (toggle s k) s g ∈ W) (f : Std p s) : f ∈ W := by
  by_contra hf
  obtain ⟨φ, hφf, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hf inferInstance
  have hφW' : ∀ w ∈ W, φ w = 0 := fun w hw => by
    have : φ w ∈ W.map φ := Submodule.mem_map_of_mem hw
    rwa [hφW, Submodule.mem_bot] at this
  let K : Std p s := fun ℓ => φ (Pi.single ℓ 1)
  have hφ : ∀ g, φ g = ∑ ℓ, g ℓ * K ℓ := fun g => by
    conv_lhs => rw [pi_eq_sum_univ' g]
    rw [map_sum]
    exact sum_congr rfl fun ℓ _ => by rw [map_smul, smul_eq_mul]
  refine hφf ((hφ f).trans (sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ?_))
  by_cases hℓ : ℓ = unitLabel s
  · subst hℓ
    exact hφW' _ hunit
  obtain ⟨A, hA⟩ : ∃ A, ℓ.1 A = true := by
    by_contra hall
    push Not at hall
    exact hℓ (Subtype.ext <| funext fun A => Bool.eq_false_of_not_eq_true (hall A))
  let flip : (E.Circle s → Bool) → E.Circle s → Bool := fun m B =>
    if B = E.circleOf s p then false else !m B
  let R : E.Circle s → E.Circle s → Prop := fun A B =>
    ∃ k ∈ T, ¬ E.IsSelfMeet s k ∧ A = E.dartCircle s (k, 0) ∧ B = E.dartCircle s (k, 2)
  have hR : ∀ A B, Relation.EqvGen R A B := fun A B => by
    induction hconn A B with
    | rel A B h =>
      obtain ⟨k, hk, rfl, rfl⟩ := h
      by_cases hm : E.IsSelfMeet s k
      · rw [show E.dartCircle s (k, 0) = E.dartCircle s (k, 2) from hm]
        exact .refl _
      · exact .rel _ _ ⟨k, hk, hm, rfl, rfl⟩
    | refl A => exact .refl _
    | symm A B _ ih => exact .symm _ _ ih
    | trans A B C _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hflip : extend K (flip (flip ℓ.1)) = K ℓ := by
    rw [← extend_of_eq K ℓ]
    congr 1
    funext B
    by_cases hB : B = E.circleOf s p
    · simp [flip, hB, ℓ.2]
    · simp [flip, hB]
  have hAp : A ≠ E.circleOf s p := fun e => by
    rw [e, ℓ.2] at hA
    exact Bool.false_ne_true hA
  rw [← hflip]
  -- the value on the image of a labelling below a split
  have himage : ∀ (k : E.Crossing), k ∈ T → ¬ E.IsSelfMeet s k →
      ∀ (m : E.Circle s → Bool) (v : Bool), m (E.circleOf s p) = false →
      (v = true → E.circleOf s p ≠ E.dartCircle s (k, 0) ∧
        E.circleOf s p ≠ E.dartCircle s (k, 2)) →
      ∃ g : Bool → Bool → E.Circle s → Bool,
        (∀ x y, g x y (E.dartCircle s (k, 0)) = x ∧ g x y (E.dartCircle s (k, 2)) = y ∧
          ∀ B, B ≠ E.dartCircle s (k, 0) → B ≠ E.dartCircle s (k, 2) → g x y B = m B) ∧
        if v = true then extend K (g true true) = 0
          else extend K (g true false) + extend K (g false true) = 0 := by
    intro k hk hm m v hmp hv
    have hc : toggle s k k = false := by rw [toggle_self, hT k hk, Bool.not_true]
    have ht : s = update (toggle s k) k true := by rw [← toggle_of_false hc, toggle_toggle]
    have hsm : E.IsSelfMeet (toggle s k) k := (isSelfMeet_toggle_self s k).2 hm
    have h := refines_split hc ht hsm
    obtain ⟨ℓ', h1, h2, h3⟩ := exists_push h (E.circleOf_surjective _) m v
    have hred : ℓ' (E.circleOf (toggle s k) p) = false := by
      by_cases e : E.circleOf (toggle s k) p =
          E.circleOf (toggle s k) (E.edgeOf (k, 0))
      · rw [e, h1]
        by_contra hv'
        obtain ⟨a, b⟩ := hv (Bool.eq_true_of_not_eq_false hv')
        rcases (h.coarse_eq_iff p).1 e with e' | e'
        · exact a (by rw [e', PD.circleOf_edgeOf])
        · exact b (by rw [e', PD.circleOf_edgeOf])
      · rw [h2 p e, hmp]
    have he := hφW' _ (hsplit k hk hm (Pi.single ⟨ℓ', hred⟩ 1))
    rw [hφ, sum_stdMap_split hc ht hsm, ← PD.circleOf_edgeOf E (toggle s k) (k, 0)] at he
    simp only [h1] at he
    refine ⟨lift (E.circleOf_surjective s) (E.circleOf _) (E.edgeOf (k, 0)) (E.edgeOf (k, 2)) ℓ',
      fun x y => ⟨?_, ?_, fun B hB hB' => ?_⟩, ?_⟩
    · rw [← PD.circleOf_edgeOf E s (k, 0)]
      exact lift_left _ _ _ _
    · rw [← PD.circleOf_edgeOf E s (k, 2)]
      exact lift_right _ h _ _ _
    · obtain ⟨z, rfl⟩ := E.circleOf_surjective s B
      rw [← PD.circleOf_edgeOf E s (k, 0)] at hB
      rw [← PD.circleOf_edgeOf E s (k, 2)] at hB'
      rw [lift_of_ne _ h _ _ _ hB hB', h3 z hB hB']
    · cases v <;> simpa using he
  have hagree : ∀ {k : E.Crossing} {g m : E.Circle s → Bool} {x y : Bool},
      g (E.dartCircle s (k, 0)) = x → g (E.dartCircle s (k, 2)) = y →
      (∀ B, B ≠ E.dartCircle s (k, 0) → B ≠ E.dartCircle s (k, 2) → g B = m B) →
      m (E.dartCircle s (k, 0)) = x → m (E.dartCircle s (k, 2)) = y → g = m := by
    intro k g m x y g0 g2 g3 m0 m2
    funext B
    by_cases h0 : B = E.dartCircle s (k, 0)
    · rw [h0, g0, m0]
    by_cases h2 : B = E.dartCircle s (k, 2)
    · rw [h2, g2, m2]
    exact g3 B h0 h2
  refine eq_zero_of_rules (R := R) (E.circleOf s p) (fun a => hR a _)
    (fun m => extend K (flip m)) (fun a b hab m hm ha hb => ?_)
    (fun a b hab ha' hb' m hm ha hb => ?_) (fun a b hab ha' hb' m hm ha hb => ?_)
    (by simp [flip]) hAp (by simp [flip, hAp, hA])
  all_goals obtain ⟨k, hk, hsm, rfl, rfl⟩ := hab
  · by_cases h0 : E.dartCircle s (k, 0) = E.circleOf s p
    · obtain ⟨g, hg, he⟩ := himage k hk hsm (flip m) false (by simp [flip]) (by simp)
      rw [if_neg Bool.false_ne_true,
        show extend K (g true false) = 0 from dif_neg (by rw [← h0, (hg _ _).1]; simp),
        zero_add] at he
      rw [← hagree (hg false true).1 (hg false true).2.1 (hg false true).2.2
        (by simp [flip, h0]) (by simp [flip, ← h0, Ne.symm hsm, hb])]
      exact he
    by_cases h2 : E.dartCircle s (k, 2) = E.circleOf s p
    · obtain ⟨g, hg, he⟩ := himage k hk hsm (flip m) false (by simp [flip]) (by simp)
      rw [if_neg Bool.false_ne_true,
        show extend K (g false true) = 0 from dif_neg (by rw [← h2, (hg _ _).2.1]; simp),
        add_zero] at he
      rw [← hagree (hg true false).1 (hg true false).2.1 (hg true false).2.2
        (by simp [flip, h0, ha]) (by simp [flip, h2])]
      exact he
    obtain ⟨g, hg, he⟩ := himage k hk hsm (flip m) true (by simp [flip])
      fun _ => ⟨Ne.symm h0, Ne.symm h2⟩
    rw [if_pos rfl] at he
    rw [← hagree (hg true true).1 (hg true true).2.1 (hg true true).2.2
      (by simp [flip, h0, ha]) (by simp [flip, h2, hb])]
    exact he
  all_goals
    obtain ⟨g, hg, he⟩ := himage k hk hsm (flip m) false (by simp [flip]) (by simp)
    rw [if_neg Bool.false_ne_true, CharTwo.add_eq_zero] at he
    have hsm' : ¬ E.dartCircle s (k, 0) = E.dartCircle s (k, 2) := hsm
  · rw [← hagree (hg false true).1 (hg false true).2.1 (hg false true).2.2
      (by simp [flip, ha', ha]) (by simp [flip, hb', hb]), ← he]
    refine congrArg _ (hagree (hg true false).1 (hg true false).2.1 (fun B h0 h2 => ?_) ?_ ?_)
    · rw [(hg true false).2.2 B h0 h2]
      simp [flip, h0, h2]
    all_goals simp [flip, ha', hb', hsm', Function.update]
  · rw [← hagree (hg true false).1 (hg true false).2.1 (hg true false).2.2
      (by simp [flip, ha', ha]) (by simp [flip, hb', hb]), he]
    refine congrArg _ (hagree (hg false true).1 (hg false true).2.1 (fun B h0 h2 => ?_) ?_ ?_)
    · rw [(hg false true).2.2 B h0 h2]
      simp [flip, h0, h2]
    all_goals simp [flip, ha', hb', hsm', Function.update]

/-- A merge sends the unit to the unit. -/
theorem stdMap_unit (hc : s c = false) (ht : t = update s c true) (hm : ¬ E.IsSelfMeet s c) :
    stdMap p s t (Pi.single (unitLabel s) 1) (unitLabel t) = 1 := by
  rw [stdMap_apply_merge hc ht hm, if_neg (by simp [unitLabel]), extend, dif_pos]
  · refine (congrArg _ (Subtype.ext ?_)).trans (Pi.single_eq_same (unitLabel s) 1)
    refine (eq_lift (E.circleOf_surjective s) (refines_merge hc ht hm) (unitLabel (p := p) t).1
      (fun _ => false) fun _ _ _ => rfl).symm
  · simp only [lift, unitLabel]
    split_ifs <;> rfl

/-- A split sends the top to the top. -/
theorem stdMap_top (hc : s c = false) (ht : t = update s c true) (hm : E.IsSelfMeet s c) :
    stdMap p s t (Pi.single (topLabel s) 1) (topLabel t) = 1 := by
  have hsum := sum_stdMap_split hc ht hm (Pi.single (topLabel (p := p) t) 1) (topLabel s)
  rw [sum_eq_single (topLabel t) (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero])
    fun h => absurd (mem_univ _) h, Pi.single_eq_same, mul_one] at hsum
  rw [hsum]
  have h := refines_split hc ht hm
  have hag : ∀ z, E.circleOf t z ≠ E.circleOf t (E.edgeOf (c, 0)) →
      E.circleOf t z ≠ E.circleOf t (E.edgeOf (c, 2)) →
      (topLabel (p := p) s).1 (E.circleOf s z) = (topLabel (p := p) t).1 (E.circleOf t z) := by
    intro z h0 h2
    simp only [topLabel, decide_eq_decide, ne_eq, not_iff_not]
    refine ⟨fun e => ?_, h.of_fine_eq⟩
    rcases (h.2.2 z p).1 e with e | ⟨e, -⟩
    · exact e
    · exact absurd e (not_or.2 ⟨h0, h2⟩)
  have hl := (eq_lift (E.circleOf_surjective t) h _ _ hag).symm
  have hval : ∀ x y, (x = (topLabel (p := p) t).1 (E.circleOf t (E.edgeOf (c, 0))) ∧
      y = (topLabel (p := p) t).1 (E.circleOf t (E.edgeOf (c, 2)))) →
      extend (Pi.single (topLabel (p := p) t) (1 : ZMod 2)) (lift (E.circleOf_surjective t)
        (E.circleOf s) (E.edgeOf (c, 0)) (E.edgeOf (c, 2)) (topLabel (p := p) s).1 x y) = 1 := by
    rintro x y ⟨rfl, rfl⟩
    rw [hl, extend_of_eq, Pi.single_eq_same]
  have hzero : ∀ x y, (x ≠ (topLabel (p := p) t).1 (E.circleOf t (E.edgeOf (c, 0))) ∨
      y ≠ (topLabel (p := p) t).1 (E.circleOf t (E.edgeOf (c, 2)))) →
      extend (Pi.single (topLabel (p := p) t) (1 : ZMod 2)) (lift (E.circleOf_surjective t)
        (E.circleOf s) (E.edgeOf (c, 0)) (E.edgeOf (c, 2)) (topLabel (p := p) s).1 x y) = 0 := by
    intro x y hxy
    unfold extend
    split_ifs with hr
    · refine Pi.single_eq_of_ne (fun e => ?_) _
      rcases hxy with hx | hy
      · exact hx ((lift_left (E.circleOf_surjective t) _ _ _).symm.trans
          (congrArg (fun m : Exterior.ReducedLabel E p t =>
            m.1 (E.circleOf t (E.edgeOf (c, 0)))) e))
      · exact hy ((lift_right (E.circleOf_surjective t) h _ _ _).symm.trans
          (congrArg (fun m : Exterior.ReducedLabel E p t =>
            m.1 (E.circleOf t (E.edgeOf (c, 2)))) e))
    · rfl
  have hC : (topLabel (p := p) s).1 (E.dartCircle s (c, 0)) =
      decide (E.circleOf t (E.edgeOf (c, 0)) ≠ E.circleOf t p ∧
        E.circleOf t (E.edgeOf (c, 2)) ≠ E.circleOf t p) := by
    simp only [topLabel, ← PD.circleOf_edgeOf E s (c, 0), decide_eq_decide, ne_eq, ← not_or,
      not_iff_not]
    rw [eq_comm, h.coarse_eq_iff, eq_comm, @eq_comm _ (E.circleOf t p)]
  rw [hC]
  by_cases h0 : E.circleOf t (E.edgeOf (c, 0)) = E.circleOf t p
  · rw [if_neg (by simp [h0]), hzero true false (Or.inl (by simp [topLabel, h0])),
      hval false true ⟨by simp [topLabel, h0], by simp [topLabel, ← h0, h.1.symm]⟩, zero_add]
  by_cases h2 : E.circleOf t (E.edgeOf (c, 2)) = E.circleOf t p
  · rw [if_neg (by simp [h2]), hzero false true (Or.inr (by simp [topLabel, h2])),
      hval true false ⟨by simp [topLabel, h0], by simp [topLabel, h2]⟩, add_zero]
  rw [if_pos (by simp [h0, h2]), hval true true ⟨by simp [topLabel, h0], by simp [topLabel, h2]⟩]

/-- **A split followed by the merge of its two circles vanishes.** -/
theorem stdMap_split_merge {a b : E.Crossing} (ha : s a = false) (hb : s b = false) (hne : a ≠ b)
    (hsa : E.IsSelfMeet s a) (hsb : E.IsSelfMeet s b) (hm : ¬ E.IsSelfMeet (toggle s a) b)
    (f : Std p s) :
    stdMap p (toggle s a) (toggle (toggle s a) b) (stdMap p s (toggle s a) f) = 0 := by
  have hb' : toggle s a b = false := by rw [toggle_of_ne s hne.symm, hb]
  have h := refines_split ha (toggle_of_false ha) hsa
  have h' := refines_merge hb' (toggle_of_false hb') hm
  funext z
  -- the two circles of the second crossing are the two new ones
  have hpair : ∀ w, E.circleOf (toggle s a) w = E.circleOf (toggle s a) (E.edgeOf (b, 0)) ∨
      E.circleOf (toggle s a) w = E.circleOf (toggle s a) (E.edgeOf (b, 2)) ↔
      E.circleOf (toggle s a) w = E.circleOf (toggle s a) (E.edgeOf (a, 0)) ∨
      E.circleOf (toggle s a) w = E.circleOf (toggle s a) (E.edgeOf (a, 2)) := by
    have e := (h.2.2 (E.edgeOf (b, 0)) (E.edgeOf (b, 2))).1 (by
      rw [PD.circleOf_edgeOf, PD.circleOf_edgeOf]; exact hsb)
    obtain ⟨e0, e2⟩ := e.resolve_left h'.1
    intro w
    rcases e0 with e0 | e0 <;> rcases e2 with e2 | e2
    · exact absurd (e0.trans e2.symm) h'.1
    · rw [e0, e2]
    · rw [e0, e2, or_comm]
    · exact absurd (e0.trans e2.symm) h'.1
  rw [stdMap_apply hb' (toggle_of_false hb'), Pi.zero_apply]
  simp only [sum_mul, stdMap_apply ha (toggle_of_false ha), mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero fun ℓ _ => ?_
  rw [← mul_sum]
  refine mul_eq_zero_of_right _ ?_
  let J : Std p (toggle s a) := fun y => ((edgeCoeff (E.circleOf (toggle s a)) (E.circleOf (toggle (toggle s a) b))
    (E.edgeOf (b, 0)) (E.edgeOf (b, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff y.1 z.1 :
      ℤ) : ZMod 2)
  have key := sum_stdMap_split ha (toggle_of_false ha) hsa J ℓ
  simp only [stdMap_apply ha (toggle_of_false ha), Pi.single_apply, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, if_true] at key
  refine key.trans ?_
  -- the entry does not tell the two new circles apart
  have hx : ∀ x, extend J (lift (E.circleOf_surjective _) (E.circleOf s) (E.edgeOf (a, 0))
      (E.edgeOf (a, 2)) ℓ.1 x (!x)) = extend J (lift (E.circleOf_surjective _) (E.circleOf s)
      (E.edgeOf (a, 0)) (E.edgeOf (a, 2)) ℓ.1 (!x) x) ∧
      extend J (lift (E.circleOf_surjective _) (E.circleOf s) (E.edgeOf (a, 0))
        (E.edgeOf (a, 2)) ℓ.1 true true) = 0 := fun x => by
    have val : ∀ x y, extend J (lift (E.circleOf_surjective _) (E.circleOf s) (E.edgeOf (a, 0))
        (E.edgeOf (a, 2)) ℓ.1 x y) =
        if (∀ w, E.circleOf (toggle s a) w ≠ E.circleOf (toggle s a) (E.edgeOf (a, 0)) →
            E.circleOf (toggle s a) w ≠ E.circleOf (toggle s a) (E.edgeOf (a, 2)) →
              z.1 (E.circleOf (toggle (toggle s a) b) w) = ℓ.1 (E.circleOf s w)) then
          ((CubeCommutes.mulCoeff x y (z.1 (E.circleOf (toggle (toggle s a) b) (E.edgeOf (b, 0)))) : ℤ) : ZMod 2)
        else 0 := by
      intro x y
      set m := lift (E.circleOf_surjective (toggle s a)) (E.circleOf s) (E.edgeOf (a, 0))
        (E.edgeOf (a, 2)) ℓ.1 x y with hm'
      have hJ : ((edgeCoeff (E.circleOf (toggle s a)) (E.circleOf (toggle (toggle s a) b)) (E.edgeOf (b, 0))
          (E.edgeOf (b, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff m z.1 : ℤ) : ZMod 2) =
          if (∀ w, E.circleOf (toggle s a) w ≠ E.circleOf (toggle s a) (E.edgeOf (a, 0)) →
              E.circleOf (toggle s a) w ≠ E.circleOf (toggle s a) (E.edgeOf (a, 2)) →
                z.1 (E.circleOf (toggle (toggle s a) b) w) = ℓ.1 (E.circleOf s w)) then
            ((CubeCommutes.mulCoeff x y (z.1 (E.circleOf (toggle (toggle s a) b) (E.edgeOf (b, 0)))) : ℤ) : ZMod 2)
          else 0 := by
        unfold edgeCoeff
        rw [if_neg h'.1]
        have hiff : (∀ w, E.circleOf (toggle s a) w ≠ E.circleOf _ (E.edgeOf (b, 0)) →
            E.circleOf (toggle s a) w ≠ E.circleOf _ (E.edgeOf (b, 2)) →
              z.1 (E.circleOf (toggle (toggle s a) b) w) = m (E.circleOf (toggle s a) w)) ↔
            ∀ w, E.circleOf (toggle s a) w ≠ E.circleOf (toggle s a) (E.edgeOf (a, 0)) →
              E.circleOf (toggle s a) w ≠ E.circleOf (toggle s a) (E.edgeOf (a, 2)) →
                z.1 (E.circleOf (toggle (toggle s a) b) w) = ℓ.1 (E.circleOf s w) := by
          refine forall_congr' fun w => ⟨fun hw h0 h2 => ?_, fun hw h0 h2 => ?_⟩
          · rw [hw (fun e => ((hpair w).1 (Or.inl e)).elim h0 h2)
              (fun e => ((hpair w).1 (Or.inr e)).elim h0 h2), hm', lift_of_ne _ h _ _ _ h0 h2]
          · have h0' : E.circleOf (toggle s a) w ≠ E.circleOf _ (E.edgeOf (a, 0)) := fun e =>
              ((hpair w).2 (Or.inl e)).elim h0 h2
            have h2' : E.circleOf (toggle s a) w ≠ E.circleOf _ (E.edgeOf (a, 2)) := fun e =>
              ((hpair w).2 (Or.inr e)).elim h0 h2
            rw [hw h0' h2', hm', lift_of_ne _ h _ _ _ h0' h2']
        simp only [hiff]
        split_ifs with hh
        · have e0 := (hpair (E.edgeOf (b, 0))).1 (Or.inl rfl)
          have e2 := (hpair (E.edgeOf (b, 2))).1 (Or.inr rfl)
          have hcomm : ∀ x y v, CubeCommutes.mulCoeff x y v = CubeCommutes.mulCoeff y x v := by
            decide
          rcases e0 with e0 | e0 <;> rcases e2 with e2 | e2
          · exact absurd (e0.trans e2.symm) h'.1
          · rw [e0, e2, hm', lift_left, lift_right _ h]
          · rw [e0, e2, hm', lift_left, lift_right _ h, hcomm]
          · exact absurd (e0.trans e2.symm) h'.1
        · simp
      rw [← hJ]
      by_cases hred : m (E.circleOf (toggle s a) p) = false
      · exact dif_pos hred
      · rw [extend, dif_neg hred, edgeCoeff_eq_zero_of_marked
          ((isMergeSplit_of_isPlanar E.isPlanar).mergeOrSplit _ _ b hb' (toggle_of_false hb')) p
          (Bool.eq_true_of_not_eq_false hred) z.2, Int.cast_zero]
    rw [val, val, val]
    constructor
    · cases x <;> simp [CubeCommutes.mulCoeff]
    · simp [CubeCommutes.mulCoeff]
  have h1 := (hx true).1
  simp only [Bool.not_true] at h1
  rw [(hx true).2, h1]
  split_ifs
  · rfl
  · exact CharTwo.add_self_eq_zero _

end FloerAnalysis.Rigidity
