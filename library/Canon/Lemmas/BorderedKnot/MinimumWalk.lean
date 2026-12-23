/-
The operation graph of a leftmost minimum as homological perturbation.
-/
import Canon.BorderedKnot.Minimum
import Canon.Lemmas.BorderedKnot.MinimumQuotient

/-!
# Transferred operations and paths of the operation graph

The operations transferred to the retract of the quotient module of a leftmost minimum act one
input at a time, with the homotopy in between.  The values of an element at the first two points
are a vertex of the operation graph, the action of an input followed by the homotopy is an edge,
and so a list of inputs survives exactly when it spells a path.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.MinimumQuotient.transfer_cons`: one input at a time.
* `BorderedKnot.MinimumQuotient.walk`: the paths.
-/

namespace BorderedKnot.MinimumQuotient

open SlicePure Coefficients MinimumVertex

attribute [local simp] up_ne_dn dn_ne_up

/-- The doubled weights at the downward and the upward leg and the exterior generator of a
vertex. -/
def values : MinimumVertex → ℕ × ℕ × Bool
  | .boundaryR => (0, 1, false)
  | .boundaryLC => (1, 0, true)
  | .innerC => (0, 0, true)
  | .power t => (2 * t, 0, false)
  | .leftPower t => (2 * t + 1, 0, false)

/-- The vertex reached from given values, if there is one. -/
def stepVertex (P Q : ℕ) (C : Bool) : Option MinimumVertex :=
  if C then
    if Q ≠ 0 ∨ P = 0 then none
    else if P = 1 then some .boundaryLC
    else if P % 2 = 0 then some (.power (P / 2 - 1)) else some (.leftPower (P / 2 - 1))
  else if P = 0 ∧ Q = 1 then some .boundaryR else if P = 0 ∧ Q = 2 then some .innerC else none

/-- An element has the values of a vertex. -/
def HasState (r : Bool) (q : SlicePure) (u : MinimumVertex) : Prop :=
  q.weight (dn r) = (values u).1 ∧ q.weight (up r) = (values u).2.1 ∧
    decide (up r ∈ q.gens) = (values u).2.2

/-- The vertex reached by an element. -/
def vertexOf (r : Bool) (p : SlicePure) : Option MinimumVertex :=
  stepVertex (p.weight (dn r)) (p.weight (up r)) (decide (up r ∈ p.gens))

/-- The element to which the homotopy takes an element. -/
def traded (r : Bool) (p : SlicePure) : SlicePure :=
  if up r ∈ p.gens then ⟨p.left, p.right, lower (dn r) p.weight, p.gens.erase (up r)⟩
  else ⟨p.left, p.right, lower (up r) p.weight, insert (up r) p.gens⟩

variable {r : Bool} {n : ℕ} {p q : SlicePure}

/-- The retained elements are those that reach a boundary vertex. -/
theorem core_iff : Core r p ↔ ∃ u, vertexOf r p = some u ∧ u.IsBoundary := by
  unfold Core vertexOf stepVertex
  by_cases hc : up r ∈ p.gens <;> simp [hc] <;> split_ifs <;>
    simp_all [MinimumVertex.IsBoundary]

/-- The homotopy vanishes or leads to an element that reaches nothing unless the element reaches
an inner vertex, and then it leads to that vertex. -/
theorem hom_cases (hp : Adm r n p) (hl : LeftLifted p) :
    (∃ u, vertexOf r p = some u ∧ ¬ u.IsBoundary ∧ hom r n p = cls r n (traded r p) ∧
        Adm r n (traded r p) ∧ HasState r (traded r p) u) ∨
      ((∀ u, vertexOf r p = some u → u.IsBoundary) ∧ (hom r n p = 0 ∨
        (hom r n p = cls r n (traded r p) ∧ Adm r n (traded r p) ∧
          up r ∈ (traded r p).gens ∧ 1 ≤ (traded r p).weight (up r)))) := by
  by_cases hc : up r ∈ p.gens
  · by_cases hA : p.weight (up r) = 0 ∧ 2 ≤ p.weight (dn r)
    · refine Or.inl ?_
      have hadm : Adm r n (traded r p) := by
        rw [traded, if_pos hc]
        exact adm_lower hp hl (dn_cases r).1 hA.2 (by rw [(dn_cases r).2]; exact hA.1)
          (by simp [hp.notMem])
      obtain ⟨e, he⟩ : ∃ u, vertexOf r p = some u := by
        simp only [vertexOf, stepVertex, hc, decide_true, if_true, hA.1]
        split_ifs <;> first | exact ⟨_, rfl⟩ | omega
      refine ⟨e, he, ?_, by simp [hom, traded, hc, hA.1, hA.2], hadm, ?_⟩ <;>
        simp only [vertexOf, stepVertex, hc, decide_true, if_true, hA.1] at he <;>
        split_ifs at he <;> first
          | omega
          | (simp only [Option.some.injEq] at he; subst he
             simp [HasState, traded, hc, lower, values, MinimumVertex.IsBoundary, hA.1] <;> omega)
    · refine Or.inr ⟨fun u hu => ?_, Or.inl (by simp [hom, hc]; omega)⟩
      simp only [vertexOf, stepVertex, hc, decide_true, if_true] at hu
      split_ifs at hu <;> first | omega | (simp only [Option.some.injEq] at hu; subst hu; trivial)
  · by_cases hB : p.weight (dn r) = 0 ∧ 2 ≤ p.weight (up r)
    · have hadm : Adm r n (traded r p) := by
        rw [traded, if_neg hc]
        exact adm_lower hp hl (up_cases r).1 hB.2 (by rw [(up_cases r).2]; exact hB.1)
          (by simp [hp.notMem])
      have hh : hom r n p = cls r n (traded r p) := by simp [hom, traded, hc, hB.1, hB.2]
      by_cases h2 : p.weight (up r) = 2
      · refine Or.inl ⟨.innerC, by simp [vertexOf, stepVertex, hc, hB.1, h2],
          by simp [MinimumVertex.IsBoundary], hh, hadm, ?_⟩
        simp [HasState, traded, hc, lower, values, hB.1, h2]
      · refine Or.inr ⟨fun u hu => ?_, Or.inr ⟨hh, hadm, by simp [traded, hc],
          by simp [traded, hc, lower]; omega⟩⟩
        simp [vertexOf, stepVertex, hc, hB.1, h2] at hu
        omega
    · refine Or.inr ⟨fun u hu => ?_, Or.inl (by simp [hom, hc]; omega)⟩
      simp only [vertexOf, stepVertex, hc, decide_false, Bool.false_eq_true, if_false] at hu
      split_ifs at hu <;> first | omega | (simp only [Option.some.injEq] at hu; subst hu; trivial)

variable {m k : ℕ} {S : Finset ℕ}

/-- An input moves the values of a vertex to those of the next one, or is a loop at a boundary
vertex. -/
def Next (r : Bool) (u : MinimumVertex) (a : PureElement m k S) (v : MinimumVertex) : Prop :=
  edgeOf r a u = some v ∨ (u.IsBoundary ∧ v = u ∧ a.weight 1 = 0 ∧ a.weight 2 = 0 ∧ up r ∉ a.gens)

/-- An edge of the graph is read off from the sum of the values. -/
theorem edge_eq_stepVertex (P Q : ℕ) (C : Bool) (u v : MinimumVertex) :
    edge P Q C u = some v ∨ (u.IsBoundary ∧ v = u ∧ P = 0 ∧ Q = 0 ∧ C = false) ↔
      ¬ ((values u).2.2 = true ∧ C = true) ∧
        stepVertex ((values u).1 + P) ((values u).2.1 + Q) ((values u).2.2 || C) = some v := by
  cases u <;> cases C <;>
    simp [edge, values, stepVertex, MinimumVertex.IsBoundary] <;>
    split_ifs <;> simp_all <;> grind

/-- The values at the two legs decide the next vertex. -/
theorem next_iff {u v : MinimumVertex} (hu : HasState r q u) (a : PureElement m k S) :
    Next r u a v ↔ ¬ (up r ∈ q.gens ∧ up r ∈ a.gens) ∧
      vertexOf r (comp q a.toPure) = some v := by
  obtain ⟨h1, h2, h3⟩ := hu
  have e : edgeOf r a u = edge (a.weight (dn r)) (a.weight (up r)) (decide (up r ∈ a.gens)) u := by
    cases r <;> simp [edgeOf, up, dn]
  have ew : (a.weight 1 = 0 ∧ a.weight 2 = 0) ↔ (a.weight (dn r) = 0 ∧ a.weight (up r) = 0) := by
    cases r <;> simp [up, dn, and_comm]
  have := edge_eq_stepVertex (a.weight (dn r)) (a.weight (up r)) (decide (up r ∈ a.gens)) u v
  rw [← e, ← h1, ← h2, ← h3] at this
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at this
  unfold Next
  rw [show (a.weight 1 = 0 ∧ a.weight 2 = 0 ∧ up r ∉ a.gens) ↔
    (a.weight (dn r) = 0 ∧ a.weight (up r) = 0 ∧ up r ∉ a.gens) by rw [← and_assoc, ew, and_assoc],
    this]
  simp [vertexOf, comp, PureElement.toPure]

variable (r n)

/-- The transferred operations, one input at a time. -/
theorem transfer_cons (a : PureElement m k S) (as : List (PureElement m k S))
    (v : Retained r n →₀ ZMod 2) :
    transfer (moduleOp r n PureElement.toPure) (incl r n) (proj r n) (homMap r n) (coreDiff r n)
        (a :: as) v =
      blocks (moduleOp r n PureElement.toPure) (proj r n) (homMap r n) as
        (moduleOp r n PureElement.toPure [a] (incl r n v)) := by
  have h : ∀ bs : List (PureElement m k S),
      splitSum (fun u w => blocks (moduleOp r n PureElement.toPure) (proj r n) (homMap r n) w ∘ₗ
        moduleOp r n PureElement.toPure (a :: u) ∘ₗ incl r n) bs =
      blocks (moduleOp r n PureElement.toPure) (proj r n) (homMap r n) bs ∘ₗ
        moduleOp r n PureElement.toPure [a] ∘ₗ incl r n := fun bs => by
    cases bs <;> simp [splitSum, moduleOp]
  unfold transfer
  rw [if_neg (List.cons_ne_nil a as)]
  simp only [splitSum, reduceCtorEq, ↓reduceIte, zero_add, h, LinearMap.comp_apply]

/-- The sum over cuts, one input at a time. -/
theorem blocks_cons (a : PureElement m k S) (as : List (PureElement m k S))
    (v : Kept r n →₀ ZMod 2) :
    blocks (moduleOp r n PureElement.toPure) (proj r n) (homMap r n) (a :: as) v =
      blocks (moduleOp r n PureElement.toPure) (proj r n) (homMap r n) as
        (moduleOp r n PureElement.toPure [a] (homMap r n v)) := by
  have h : ∀ bs : List (PureElement m k S),
      splitSum (fun u w => blocks (moduleOp r n PureElement.toPure) (proj r n) (homMap r n) w ∘ₗ
        moduleOp r n PureElement.toPure (a :: u) ∘ₗ homMap r n) bs =
      blocks (moduleOp r n PureElement.toPure) (proj r n) (homMap r n) bs ∘ₗ
        moduleOp r n PureElement.toPure [a] ∘ₗ homMap r n := fun bs => by
    cases bs <;> simp [splitSum, moduleOp]
  rw [blocks_eq _ _ _ _ (List.cons_ne_nil a as)]
  simp only [splitSum, reduceCtorEq, ↓reduceIte, zero_add, h, LinearMap.comp_apply]

variable {r}

/-- An element that reaches nothing is taken to zero. -/
theorem blocks_of_vertexOf_eq_none (hS : dn r ∉ S) (as : List (PureElement m k S))
    {p : SlicePure} (hp : Adm r m p) (hl : LeftLifted p) (h : vertexOf r p = none) :
    blocks (moduleOp r m PureElement.toPure) (proj r m) (homMap r m) as (cls r m p) = 0 := by
  induction as generalizing p with
  | nil =>
    exact proj_cls_of_not_core r m fun hc => by
      obtain ⟨u, hu, -⟩ := core_iff.1 hc
      rw [h] at hu; cases hu
  | cons a as ih =>
    rw [blocks_cons, homMap, spread_hom hp hl]
    rcases hom_cases hp hl with ⟨u, hu, -⟩ | ⟨-, e | ⟨e, hq, hg, hw⟩⟩
    · rw [h] at hu; cases hu
    · simp [e, blocks]
    · have hl' : LeftLifted (traded r p) := by unfold traded; split <;> exact hl
      rw [e, show moduleOp r m PureElement.toPure [a] (cls r m (traded r p)) =
        act r m (traded r p) a.toPure from spread_act hq hl' a.isPure, act]
      split_ifs with hd
      · refine ih (hq.comp ⟨a.isPure, a.parity, fun hm => hS (Finset.mem_inter.1
          (a.gens_subset hm)).1⟩ hd.1) hl' ?_
        simp [vertexOf, stepVertex, comp, hg]
        omega
      · exact map_zero _

/-- The state at which a list of inputs ends. -/
def lastRight (a : PureElement m k S) : List (PureElement m k S) → IdemState m k
  | [] => a.right
  | b :: as => lastRight b as

/-- Inputs that follow on a state and whose exterior generators away from the first two points do
not repeat. -/
def Fits (J : Finset ℕ) (x : IdemState m k) (a : PureElement m k S)
    (as : List (PureElement m k S)) : Prop :=
  DAOperations.Composable x (a :: as) (lastRight a as) ∧
    ((a :: as).Pairwise fun (a b : PureElement m k S) => ∀ j ∈ a.gens, 2 < j → j ∉ b.gens) ∧
    ∀ b ∈ a :: as, ∀ j ∈ J, 2 < j → j ∉ b.gens

/-- Inputs that spell a path or a loop from a vertex. -/
def Spells (r : Bool) (u : MinimumVertex) (as : List (PureElement m k S)) : Prop :=
  ∃ w, MinimumVertex.IsLoop r u as w ∧ u.IsBoundary ∨ MinimumVertex.IsPath r u as w

/-- The element of the kind of a preferred state `y`, with given left state, weight and exterior
generators at the later points. -/
def coreElem (r : Bool) (x y : Finset ℕ) (W : ℕ → ℕ) (J : Finset ℕ) : SlicePure :=
  ⟨x, y, fun t => if t = dn r then (values (ofState r y)).1 else if t = up r then
      (values (ofState r y)).2.1 else W t,
    J.erase (up r) ∪ if (values (ofState r y)).2.2 then {up r} else ∅⟩

/-- A retained element is of the kind of its right state. -/
theorem hasState_of_core (hp : Adm r n p) (hl : LeftLifted p) (hc : Core r p) :
    HasState r p (ofState r p.right) ∧ 1 ∉ p.right := by
  obtain ⟨g1, g2⟩ := hl.gap_eq hp.pure
  have p1 := hp.parity 1
  have p2 := hp.parity 2
  rw [g1, Int.even_iff] at p1
  rw [g2, Int.even_iff] at p2
  have b1 := abs_le.1 (hp.pure.min_le 1)
  have b2 := abs_le.1 (hp.pure.min_le 2)
  rw [g1] at b1
  rw [g2] at b2
  cases r <;> rcases hc with ⟨hg, e1, e2⟩ | ⟨hg, e1, e2⟩ <;>
    simp only [up, dn, Bool.cond_true, Bool.cond_false] at hg e1 e2 <;>
    simp only [e1, e2] at p1 p2 b1 b2 <;>
    by_cases h0 : 0 ∈ p.right <;> by_cases h1 : 1 ∈ p.right <;>
    simp [SliceState.ind, h0, h1] at p1 p2 b1 b2 <;>
    simp [HasState, ofState, values, up, dn, hg, e1, e2, h0, h1]

/-- A retained element is the element of its kind. -/
theorem eq_coreElem (hp : Adm r n p) (hl : LeftLifted p) (hc : Core r p) :
    p = coreElem r p.left p.right p.weight p.gens := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := hasState_of_core n hp hl hc
  refine pure_ext rfl rfl (fun t => ?_) ?_
  · simp only [coreElem]
    split_ifs with e e' <;> simp [*]
  · ext j
    simp only [coreElem, Finset.mem_union, Finset.mem_erase]
    rw [← h3]
    by_cases hj : j = up r
    · subst hj
      by_cases hu : up r ∈ p.gens <;> simp [hu]
    · by_cases hu : up r ∈ p.gens <;> simp [hu, hj]

/-- One input spells a path or a loop when it leads to a boundary vertex. -/
theorem spells_single (u : MinimumVertex) (a : PureElement m k S) :
    Spells r u [a] ↔ ∃ v, Next r u a v ∧ v.IsBoundary := by
  have e : (if r = true then 2 else 1) = up r := by cases r <;> rfl
  constructor
  · rintro ⟨w, ⟨⟨b, hb, rfl, h1, h2, h3⟩, hu⟩ | ⟨he, hw⟩⟩
    · obtain rfl : a = b := by simpa using hb
      exact ⟨u, Or.inr ⟨hu, rfl, h1, h2, e ▸ h3⟩, hu⟩
    · exact ⟨w, Or.inl he, hw⟩
  · rintro ⟨v, he | ⟨hu, rfl, h1, h2, h3⟩, hv⟩
    · exact ⟨v, Or.inr ⟨he, hv⟩⟩
    · exact ⟨v, Or.inl ⟨⟨a, rfl, rfl, h1, h2, e.symm ▸ h3⟩, hu⟩⟩

/-- Further inputs spell a path when the first leads to an inner vertex from which the rest
does. -/
theorem spells_cons (u : MinimumVertex) (a b : PureElement m k S)
    (as : List (PureElement m k S)) :
    Spells r u (a :: b :: as) ↔
      ∃ v, Next r u a v ∧ ¬ v.IsBoundary ∧ Spells r v (b :: as) := by
  constructor
  · rintro ⟨w, ⟨⟨c, hc, -⟩, -⟩ | ⟨v, he, hv, hp⟩⟩
    · simp at hc
    · exact ⟨v, Or.inl he, hv, w, Or.inr hp⟩
  · rintro ⟨v, he | ⟨hu, rfl, -⟩, hv, w, ⟨-, hb⟩ | hp⟩
    · exact absurd hb hv
    · exact ⟨w, Or.inr ⟨v, he, hv, hp⟩⟩
    · exact absurd hb hv
    · exact absurd hu hv

/-- Exterior generators of an input avoid those of an element when they do at the upward leg and
away from the first two points. -/
theorem disjoint_gens_iff (hS : dn r ∉ S) {J : Finset ℕ} (a : PureElement m k S) :
    Disjoint J a.gens ↔ ¬ (up r ∈ J ∧ up r ∈ a.gens) ∧ ∀ j ∈ J, 2 < j → j ∉ a.gens := by
  constructor
  · exact fun h => ⟨fun hh => Finset.disjoint_left.1 h hh.1 hh.2,
      fun j hj _ => Finset.disjoint_left.1 h hj⟩
  · rintro ⟨h1, h2⟩
    refine Finset.disjoint_left.2 fun j hj hja => ?_
    have hm := a.gens_subset hja
    simp only [Finset.mem_inter, Finset.mem_Icc] at hm
    by_cases hj2 : 2 < j
    · exact h2 j hj hj2 hja
    · have hne : j ≠ dn r := fun e => hS (e ▸ hm.1)
      obtain rfl : j = up r := by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
      exact h1 ⟨hj, hja⟩

/-- Inputs starting at a retained or traded element survive exactly when they fit and spell a
path, and then they lead to the element of the kind of the last state. -/
theorem walk (hS : dn r ∉ S) (as : List (PureElement m k S)) (a : PureElement m k S) {q : SlicePure}
    (hq : Adm r m q) (hl : LeftLifted q) {x : IdemState m k} (hx : q.right = x.1)
    {u : MinimumVertex} (hu : HasState r q u) :
    blocks (moduleOp r m PureElement.toPure) (proj r m) (homMap r m) as (act r m q a.toPure) =
      open Classical in if Fits q.gens x a as ∧ Spells r u (a :: as) then
        proj r m (cls r m (coreElem r q.left (lastRight a as).1
          (fun t => q.weight t + ((a :: as).map fun b => b.weight t).sum)
          (q.gens ∪ (((a :: as).map fun b => b.gens).foldr (· ∪ ·) ∅))))
      else 0 := by
  classical
  induction as generalizing a q x u with
  | nil =>
    have hne := fun v => next_iff (u := u) (v := v) (q := q) (a := a) hu
    by_cases hd : q.right = a.toPure.left ∧ Disjoint q.gens a.gens
    · rw [act, if_pos (show q.right = a.toPure.left ∧ Disjoint q.gens a.toPure.gens from hd)]
      have hP : Adm r m (comp q a.toPure) := hq.comp ⟨a.isPure, a.parity, fun hm => hS
        (Finset.mem_inter.1 (a.gens_subset hm)).1⟩ hd.1
      have hPl : LeftLifted (comp q a.toPure) := hl
      obtain ⟨d1, d2⟩ := (disjoint_gens_iff hS a).1 hd.2
      have hF : Fits q.gens x a [] := ⟨⟨Subtype.ext (hd.1.symm.trans hx), rfl⟩,
        List.pairwise_singleton _ _, fun b hb j hj hj2 => by
          rw [List.mem_singleton] at hb; subst hb; exact d2 j hj hj2⟩
      by_cases hc : Core r (comp q a.toPure)
      · obtain ⟨v, hv, hvb⟩ := core_iff.1 hc
        rw [if_pos ⟨hF, (spells_single u a).2 ⟨v, (hne v).2 ⟨d1, hv⟩, hvb⟩⟩]
        show proj r m _ = _
        conv_lhs => rw [eq_coreElem m hP hPl hc]
        simp [comp, lastRight, PureElement.toPure]
      · rw [if_neg fun hh => ?_]
        · exact proj_cls_of_not_core r m hc
        · obtain ⟨v, hn, hvb⟩ := (spells_single u a).1 hh.2
          exact hc (core_iff.2 ⟨v, ((hne v).1 hn).2, hvb⟩)
    · rw [act, if_neg (show ¬ (q.right = a.toPure.left ∧ Disjoint q.gens a.toPure.gens) from hd),
        map_zero, if_neg fun hh => ?_]
      obtain ⟨⟨hl', -⟩, -, hj⟩ := hh.1
      obtain ⟨v, hn, -⟩ := (spells_single u a).1 hh.2
      exact hd ⟨hx.trans (congrArg Subtype.val hl'.symm), (disjoint_gens_iff hS a).2
        ⟨((hne v).1 hn).1, fun j hj' hj2 => hj a (by simp) j hj' hj2⟩⟩
  | cons b as ih =>
    have hne := fun v => next_iff (u := u) (v := v) (q := q) (a := a) hu
    by_cases hd : q.right = a.toPure.left ∧ Disjoint q.gens a.gens
    swap
    · rw [act, if_neg (show ¬ (q.right = a.toPure.left ∧ Disjoint q.gens a.toPure.gens) from hd),
        map_zero, if_neg fun hh => ?_]
      obtain ⟨⟨hl', -⟩, -, hj⟩ := hh.1
      obtain ⟨v, hn, -⟩ := (spells_cons u a b as).1 hh.2
      exact hd ⟨hx.trans (congrArg Subtype.val hl'.symm), (disjoint_gens_iff hS a).2
        ⟨((hne v).1 hn).1, fun j hj' hj2 => hj a (by simp) j hj' hj2⟩⟩
    rw [act, if_pos (show q.right = a.toPure.left ∧ Disjoint q.gens a.toPure.gens from hd)]
    set P := comp q a.toPure with hPdef
    have hP : Adm r m P := hq.comp ⟨a.isPure, a.parity, fun hm => hS
      (Finset.mem_inter.1 (a.gens_subset hm)).1⟩ hd.1
    have hPl : LeftLifted P := hl
    obtain ⟨d1, d2⟩ := (disjoint_gens_iff hS a).1 hd.2
    have hlt : LeftLifted (traded r P) := by unfold traded; split <;> exact hl
    rw [blocks_cons, show homMap r m (cls r m P) = hom r m P from spread_hom hP hPl]
    rcases hom_cases hP hPl with ⟨v, hv, hvb, e, hadm, hst⟩ | ⟨hnone, h'⟩
    · rw [e, show moduleOp r m PureElement.toPure [b] (cls r m (traded r P)) =
        act r m (traded r P) b.toPure from spread_act hadm hlt b.isPure,
        ih b (x := a.right) hadm hlt (by unfold traded; split <;> rfl) hst]
      have hg : ∀ j, 2 < j → (j ∈ (traded r P).gens ↔ j ∈ q.gens ∨ j ∈ a.gens) := fun j hj => by
        have : j ≠ up r := by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
        unfold traded
        split <;> simp [this, hPdef, comp, PureElement.toPure]
      have hiff : (Fits (traded r P).gens a.right b as ∧ Spells r v (b :: as)) ↔
          (Fits q.gens x a (b :: as) ∧ Spells r u (a :: b :: as)) := by
        constructor
        · rintro ⟨⟨f1, f2, f3⟩, hs⟩
          refine ⟨⟨⟨Subtype.ext (hd.1.symm.trans hx), f1⟩, List.pairwise_cons.2
            ⟨fun c hc j hj hj2 => f3 c hc j ((hg j hj2).2 (Or.inr hj)) hj2, f2⟩, fun c hc j hj hj2 => ?_⟩,
            (spells_cons u a b as).2 ⟨v, (hne v).2 ⟨d1, hv⟩, hvb, hs⟩⟩
          rcases List.mem_cons.1 hc with rfl | hc
          · exact d2 j hj hj2
          · exact f3 c hc j ((hg j hj2).2 (Or.inl hj)) hj2
        · rintro ⟨⟨⟨-, f1⟩, f2, f3⟩, hs⟩
          obtain ⟨f2a, f2b⟩ := List.pairwise_cons.1 f2
          obtain ⟨v', hn, -, hs'⟩ := (spells_cons u a b as).1 hs
          obtain rfl : v' = v := Option.some.inj (((hne v').1 hn).2.symm.trans hv)
          refine ⟨⟨f1, f2b, fun c hc j hj hj2 => ?_⟩, hs'⟩
          rcases (hg j hj2).1 hj with h | h
          · exact f3 c (List.mem_cons_of_mem a hc) j h hj2
          · exact f2a c hc j h hj2
      rw [if_congr hiff rfl rfl]
      refine ite_congr rfl (fun _ => congrArg (proj r m ∘ cls r m) ?_) fun _ => rfl
      refine pure_ext (by unfold traded; split <;> rfl) rfl (fun t => ?_) ?_
      · simp only [coreElem]
        split_ifs with e1 e2 <;> try rfl
        simp only [List.map_cons, List.sum_cons]
        unfold traded
        split <;> simp [lower, e1, e2, hPdef, comp, PureElement.toPure] <;> omega
      · simp only [coreElem, lastRight, List.map_cons, List.foldr_cons]
        congr 1
        ext j
        simp only [Finset.mem_erase, Finset.mem_union]
        by_cases hj : j = up r
        · simp [hj]
        · unfold traded
          split <;> simp [hj, hPdef, comp, PureElement.toPure, or_assoc]
    · rw [if_neg fun hh => ?_]
      · rcases h' with e | ⟨e, hadm, hg, hw⟩
        · simp [e]
        · rw [e, show moduleOp r m PureElement.toPure [b] (cls r m (traded r P)) =
            act r m (traded r P) b.toPure from spread_act hadm hlt b.isPure, act]
          split_ifs with hd'
          · refine blocks_of_vertexOf_eq_none hS as (hadm.comp ⟨b.isPure, b.parity, fun hm => hS
              (Finset.mem_inter.1 (b.gens_subset hm)).1⟩ hd'.1) hlt ?_
            simp [vertexOf, stepVertex, comp, hg]
            omega
          · exact map_zero _
      · obtain ⟨v, hn, hvb, -⟩ := (spells_cons u a b as).1 hh.2
        exact hvb (hnone v ((hne v).1 hn).2)

end BorderedKnot.MinimumQuotient
