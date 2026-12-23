import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Orbits of permutations given by tables

A permutation of the numbers below `n` is given by its table, the list of its values.  This file
computes, for a list of such tables, the least number of the orbit of every number under the
group that the permutations generate, by `n` rounds of one loop: in each round every number takes
the least of its own label and of the labels of its images.

* `Complexity.orbitStep`, `Complexity.orbitLabels`: one round, and the labels after `n` rounds.
* `Complexity.cycleCount`: the number of orbits, counted by the numbers that are their own label.
* `Complexity.cycleCount_eq_natCard_quotient`: it is the number of orbits.
-/

namespace Complexity

/-- One round of the search for the least number of every orbit: the number `i` takes the least
of its label `lab[i]` and of the labels `lab[t[i]]` of its images under the tables `t` of the
list `ts`.  Places outside a list read as `0`. -/
def orbitStep (ts : List (List ℕ)) (lab : List ℕ) : List ℕ :=
  (List.range lab.length).map fun i =>
    ts.foldl (fun m t => min m (lab.getD (t.getD i 0) 0)) (lab.getD i 0)

/-- The labels of the numbers below `n` after `n` rounds of `Complexity.orbitStep`, starting from
each number as its own label.  When the tables are those of permutations of the numbers below
`n`, the label of a number is the least number of its orbit under the group they generate
(`Complexity.isLeast_orbitLabels`). -/
def orbitLabels (ts : List (List ℕ)) (n : ℕ) : List ℕ :=
  (orbitStep ts)^[n] (List.range n)

/-- The number of the numbers below `n` that are their own label: for tables of permutations,
the number of orbits of the group they generate. -/
def cycleCount (ts : List (List ℕ)) (n : ℕ) : ℕ :=
  ((List.range n).filter fun i => (orbitLabels ts n).getD i 0 == i).length

/-- A left fold that takes minima does not exceed its first value. -/
theorem foldl_min_le {ι : Type*} (g : ι → ℕ) (l : List ι) (a : ℕ) :
    l.foldl (fun m t => min m (g t)) a ≤ a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons t l ih => exact (ih _).trans (min_le_left _ _)

/-- A round keeps the number of labels. -/
@[simp]
theorem length_orbitStep (ts : List (List ℕ)) (lab : List ℕ) :
    (orbitStep ts lab).length = lab.length := by
  simp [orbitStep]

/-- A round does not raise the labels above a bound. -/
theorem le_of_mem_orbitStep {ts : List (List ℕ)} {lab : List ℕ} {B : ℕ}
    (h : ∀ x ∈ lab, x ≤ B) : ∀ x ∈ orbitStep ts lab, x ≤ B := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  refine (foldl_min_le _ _ _).trans ?_
  rw [List.getD_eq_getElem _ _ (List.mem_range.1 hi)]
  exact h _ (List.getElem_mem _)

/-- The labels after any number of rounds: as many as at the start, none above the bound. -/
theorem iterate_orbitStep_bound (ts : List (List ℕ)) (n i : ℕ) :
    ((orbitStep ts)^[i] (List.range n)).length = n ∧
      ∀ x ∈ (orbitStep ts)^[i] (List.range n), x ≤ n := by
  induction i with
  | zero => exact ⟨List.length_range, fun x hx => (List.mem_range.1 hx).le⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(length_orbitStep _ _).trans ih.1, le_of_mem_orbitStep ih.2⟩

/-- There are `n` labels. -/
@[simp]
theorem length_orbitLabels (ts : List (List ℕ)) (n : ℕ) : (orbitLabels ts n).length = n :=
  (iterate_orbitStep_bound ts n n).1

variable {α : Type*} {n : ℕ}

/-- The table of a permutation `σ` of a type whose points are numbered by `e`: the list of the
numbers of the images of the points, in the order of their numbers. -/
def permTable (e : α ≃ Fin n) (σ : Equiv.Perm α) : List ℕ :=
  List.ofFn fun k : Fin n => ((e (σ (e.symm k)) : Fin n) : ℕ)

/-- The member of a list of values of a function on the numbers below `n`. -/
theorem getD_ofFn (g : Fin n → ℕ) (j : Fin n) : (List.ofFn g).getD j 0 = g j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- A left fold that takes minima does not exceed the value at any member of the list. -/
theorem foldl_min_le_of_mem {ι : Type*} (g : ι → ℕ) {l : List ι} {t : ι} (ht : t ∈ l)
    (a : ℕ) : l.foldl (fun m t => min m (g t)) a ≤ g t := by
  induction l generalizing a with
  | nil => cases ht
  | cons s l ih =>
    rcases List.mem_cons.1 ht with rfl | ht
    · exact (foldl_min_le g l _).trans (min_le_right _ _)
    · exact ih ht _

/-- A left fold that takes minima is its first value or the value at a member of the list. -/
theorem foldl_min_eq {ι : Type*} (g : ι → ℕ) (l : List ι) (a : ℕ) :
    l.foldl (fun m t => min m (g t)) a = a ∨
      ∃ t ∈ l, l.foldl (fun m t => min m (g t)) a = g t := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons s l ih =>
    rw [List.foldl_cons]
    rcases ih (min a (g s)) with h | ⟨t, ht, h⟩
    · rcases min_choice a (g s) with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr ⟨s, List.mem_cons_self, h.trans h'⟩
    · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, h⟩

/-- One round of the search on the labels of the points of a numbered type, for the tables of a
list of permutations: every point takes the least of its label and the labels of its images. -/
theorem orbitStep_ofFn (e : α ≃ Fin n) (σs : List (Equiv.Perm α)) (f : α → ℕ) :
    orbitStep (σs.map (permTable e)) (List.ofFn fun j => f (e.symm j)) =
      List.ofFn fun j => σs.foldl (fun m σ => min m (f (σ (e.symm j)))) (f (e.symm j)) := by
  have key : ∀ (j : Fin n) (σ : Equiv.Perm α),
      (List.ofFn fun j => f (e.symm j)).getD ((permTable e σ).getD j 0) 0 =
        f (σ (e.symm j)) := by
    intro j σ
    rw [permTable, getD_ofFn, getD_ofFn, Equiv.symm_apply_apply]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hi : i < n := by simpa using h₂
    simp only [orbitStep, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.foldl_map]
    have h₃ := getD_ofFn (fun j => f (e.symm j)) ⟨i, hi⟩
    have h₄ := fun σ => key ⟨i, hi⟩ σ
    simp only at h₃ h₄
    simp only [h₃, h₄]

/-- The label of a point of a numbered type after `k` rounds of the search, for a list of
permutations. -/
def labelFn (e : α ≃ Fin n) (σs : List (Equiv.Perm α)) : ℕ → α → ℕ
  | 0, a => e a
  | k + 1, a => σs.foldl (fun m σ => min m (labelFn e σs k (σ a))) (labelFn e σs k a)

/-- The labels after `k` rounds of the search, for the tables of a list of permutations. -/
theorem iterate_orbitStep_permTable (e : α ≃ Fin n) (σs : List (Equiv.Perm α)) (k : ℕ) :
    (orbitStep (σs.map (permTable e)))^[k] (List.range n) =
      List.ofFn fun j => labelFn e σs k (e.symm j) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, labelFn, Equiv.apply_symm_apply]
    rw [List.ofFn_eq_map, List.map_coe_finRange_eq_range]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, orbitStep_ofFn]
    rfl

/-- The label of a point in the list of labels. -/
theorem getD_orbitLabels (e : α ≃ Fin n) (σs : List (Equiv.Perm α)) (a : α) :
    (orbitLabels (σs.map (permTable e)) n).getD (e a) 0 = labelFn e σs n a := by
  rw [orbitLabels, iterate_orbitStep_permTable, getD_ofFn, Equiv.symm_apply_apply]

/-- The point `b` is reached from the point `a` by at most `k` steps, each along one of the
permutations of the list. -/
def ReachWithin (σs : List (Equiv.Perm α)) : ℕ → α → α → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ReachWithin σs k a b ∨ ∃ σ ∈ σs, ReachWithin σs k (σ a) b

/-- After `k` rounds the label of a point is the least number of the points reached from it by
at most `k` steps. -/
theorem isLeast_labelFn (e : α ≃ Fin n) (σs : List (Equiv.Perm α)) (k : ℕ) (a : α) :
    IsLeast {m : ℕ | ∃ b, ReachWithin σs k a b ∧ (e b : ℕ) = m} (labelFn e σs k a) := by
  induction k generalizing a with
  | zero =>
    refine ⟨⟨a, rfl, rfl⟩, ?_⟩
    rintro m ⟨b, rfl, rfl⟩
    exact le_rfl
  | succ k ih =>
    constructor
    · rcases foldl_min_eq (fun σ : Equiv.Perm α => labelFn e σs k (σ a)) σs
        (labelFn e σs k a) with h | ⟨σ, hσ, h⟩
      · obtain ⟨b, hb, hm⟩ := (ih a).1
        exact ⟨b, Or.inl hb, hm.trans h.symm⟩
      · obtain ⟨b, hb, hm⟩ := (ih (σ a)).1
        exact ⟨b, Or.inr ⟨σ, hσ, hb⟩, hm.trans h.symm⟩
    · rintro m ⟨b, hb | ⟨σ, hσ, hb⟩, rfl⟩
      · exact (foldl_min_le _ _ _).trans ((ih a).2 ⟨b, hb, rfl⟩)
      · exact (foldl_min_le_of_mem (fun σ : Equiv.Perm α => labelFn e σs k (σ a)) hσ _).trans
          ((ih (σ a)).2 ⟨b, hb, rfl⟩)

/-- A point reached by at most `k` steps is reached by steps along the permutations. -/
theorem ReachWithin.reflTransGen {σs : List (Equiv.Perm α)} {k : ℕ} {a b : α}
    (h : ReachWithin σs k a b) :
    Relation.ReflTransGen (fun x y => ∃ σ ∈ σs, σ x = y) a b := by
  induction k generalizing a with
  | zero => exact h ▸ Relation.ReflTransGen.refl
  | succ k ih =>
    rcases h with h | ⟨σ, hσ, h⟩
    · exact ih h
    · exact Relation.ReflTransGen.head ⟨σ, hσ, rfl⟩ (ih h)

/-- More steps reach more points. -/
theorem ReachWithin.mono {σs : List (Equiv.Perm α)} {k m : ℕ} {a b : α}
    (h : ReachWithin σs k a b) (hkm : k ≤ m) : ReachWithin σs m a b := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact Or.inl ih

/-- One more step at the end reaches the image of a point reached. -/
theorem ReachWithin.apply {σs : List (Equiv.Perm α)} {k : ℕ} {a b : α}
    (h : ReachWithin σs k a b) {σ : Equiv.Perm α} (hσ : σ ∈ σs) :
    ReachWithin σs (k + 1) a (σ b) := by
  induction k generalizing a with
  | zero => exact Or.inr ⟨σ, hσ, congrArg σ h⟩
  | succ k ih =>
    rcases h with h | ⟨τ, hτ, h⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨τ, hτ, ih h⟩

/-- If one more step from `a` reaches nothing new, then `k` steps reach everything that can be
reached from `a`. -/
theorem reachWithin_of_stable {σs : List (Equiv.Perm α)} {k : ℕ} {a : α}
    (hst : ∀ b, ReachWithin σs (k + 1) a b → ReachWithin σs k a b) {b : α}
    (h : Relation.ReflTransGen (fun x y => ∃ σ ∈ σs, σ x = y) a b) :
    ReachWithin σs k a b := by
  induction h with
  | refl => exact ReachWithin.mono (k := 0) rfl (Nat.zero_le k)
  | tail _ hbc ih =>
    obtain ⟨σ, hσ, rfl⟩ := hbc
    exact hst _ (ih.apply hσ)

/-- In a finite type, every point that can be reached from `a` by steps along the permutations
is reached by at most as many steps as the type has points. -/
theorem reachWithin_card [Fintype α] {σs : List (Equiv.Perm α)} {a b : α}
    (h : Relation.ReflTransGen (fun x y => ∃ σ ∈ σs, σ x = y) a b) :
    ReachWithin σs (Fintype.card α) a b := by
  classical
  by_contra hab
  have hgrow : ∀ k ≤ Fintype.card α,
      k + 1 ≤ (Finset.univ.filter fun c => ReachWithin σs k a c).card := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    | succ k ih =>
      intro hk
      have hnew : ∃ c, ReachWithin σs (k + 1) a c ∧ ¬ ReachWithin σs k a c := by
        by_contra hno
        exact hab ((reachWithin_of_stable
          (fun c hc => by_contra fun hc' => hno ⟨c, hc, hc'⟩) h).mono (by omega))
      obtain ⟨c, hc, hc'⟩ := hnew
      have hss : (Finset.univ.filter fun c => ReachWithin σs k a c) ⊂
          Finset.univ.filter fun c => ReachWithin σs (k + 1) a c := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, Or.inl hx.2⟩
        · have : c ∈ Finset.univ.filter fun c => ReachWithin σs k a c := by
            rw [heq, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hc⟩
          exact hc' (Finset.mem_filter.1 this).2
      have := Finset.card_lt_card hss
      have := ih (by omega)
      omega
  have h₁ := hgrow (Fintype.card α) le_rfl
  have h₂ := Finset.card_le_univ
    (Finset.univ.filter fun c => ReachWithin σs (Fintype.card α) a c)
  omega

/-- **The least number of every orbit.**  For the tables of a list of permutations of a finite
type whose points are numbered by `e`, the label of a point is the least number of the points
that can be reached from it by steps along the permutations. -/
theorem isLeast_orbitLabels [Fintype α] (e : α ≃ Fin n) (σs : List (Equiv.Perm α)) (a : α) :
    IsLeast {m : ℕ | ∃ b, Relation.ReflTransGen (fun x y => ∃ σ ∈ σs, σ x = y) a b ∧
      (e b : ℕ) = m} ((orbitLabels (σs.map (permTable e)) n).getD (e a) 0) := by
  have hcard : Fintype.card α = n := (Fintype.card_congr e).trans (Fintype.card_fin n)
  rw [getD_orbitLabels]
  obtain ⟨⟨b, hb, hm⟩, hle⟩ := isLeast_labelFn e σs n a
  refine ⟨⟨b, hb.reflTransGen, hm⟩, ?_⟩
  rintro m ⟨c, hc, rfl⟩
  exact hle ⟨c, hcard ▸ reachWithin_card hc, rfl⟩

/-- In a finite type, steps along permutations are undone by further steps. -/
theorem reflTransGen_perm_symm [Finite α] {σs : List (Equiv.Perm α)} {a b : α}
    (h : Relation.ReflTransGen (fun x y => ∃ σ ∈ σs, σ x = y) a b) :
    Relation.ReflTransGen (fun x y => ∃ σ ∈ σs, σ x = y) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hbc ih =>
    obtain ⟨σ, hσ, rfl⟩ := hbc
    have hpow : ∀ k : ℕ,
        Relation.ReflTransGen (fun x y => ∃ σ ∈ σs, σ x = y) (σ c) ((σ ^ k) (σ c)) := by
      intro k
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ihk => exact ihk.tail ⟨σ, hσ, by rw [pow_succ']; rfl⟩
    have hback := hpow (orderOf σ - 1)
    rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ),
      pow_orderOf_eq_one, Equiv.Perm.one_apply] at hback
    exact hback.trans ih

/-- Two points of a finite type have the same label exactly when one is reached from the other
by steps along the permutations, that is, when they lie in one orbit of the group that the
permutations generate. -/
theorem getD_orbitLabels_eq_iff [Fintype α] (e : α ≃ Fin n) (σs : List (Equiv.Perm α))
    (a b : α) :
    (orbitLabels (σs.map (permTable e)) n).getD (e a) 0 =
        (orbitLabels (σs.map (permTable e)) n).getD (e b) 0 ↔
      Relation.ReflTransGen (fun x y => ∃ σ ∈ σs, σ x = y) a b := by
  constructor
  · intro hab
    obtain ⟨c, hc, hm⟩ := (isLeast_orbitLabels e σs a).1
    obtain ⟨c', hc', hm'⟩ := (isLeast_orbitLabels e σs b).1
    obtain rfl : c = c' := e.injective (Fin.ext (hm.trans (hab.trans hm'.symm)))
    exact hc.trans (reflTransGen_perm_symm hc')
  · intro hab
    have hset : {m : ℕ | ∃ c, Relation.ReflTransGen (fun x y => ∃ σ ∈ σs, σ x = y) a c ∧
        (e c : ℕ) = m} = {m : ℕ | ∃ c, Relation.ReflTransGen
          (fun x y => ∃ σ ∈ σs, σ x = y) b c ∧ (e c : ℕ) = m} := by
      ext m
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c, (reflTransGen_perm_symm hab).trans hc, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c, hab.trans hc, rfl⟩
    exact (isLeast_orbitLabels e σs a).unique (hset ▸ isLeast_orbitLabels e σs b)

/-- In a finite type, the equivalence relation generated by the steps along permutations is
being reached by such steps. -/
theorem eqvGen_perm_iff [Finite α] (σs : List (Equiv.Perm α)) (a b : α) :
    Relation.EqvGen (fun x y => ∃ σ ∈ σs, σ x = y) a b ↔
      Relation.ReflTransGen (fun x y => ∃ σ ∈ σs, σ x = y) a b := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact Relation.ReflTransGen.single h
    | refl _ => exact Relation.ReflTransGen.refl
    | symm _ _ _ ih => exact reflTransGen_perm_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hbc ih => exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ hbc)

/-- Two points of a finite type have the same label exactly when they are related by the
equivalence relation that the steps along the permutations generate. -/
theorem getD_orbitLabels_eq_iff_eqvGen [Fintype α] (e : α ≃ Fin n) (σs : List (Equiv.Perm α))
    (a b : α) :
    (orbitLabels (σs.map (permTable e)) n).getD (e a) 0 =
        (orbitLabels (σs.map (permTable e)) n).getD (e b) 0 ↔
      Relation.EqvGen (fun x y => ∃ σ ∈ σs, σ x = y) a b :=
  (getD_orbitLabels_eq_iff e σs a b).trans (eqvGen_perm_iff σs a b).symm

/-- The label of a point of a finite type is the number of a point related to it by the
equivalence relation that the steps along the permutations generate. -/
theorem exists_getD_orbitLabels_eq [Fintype α] (e : α ≃ Fin n) (σs : List (Equiv.Perm α))
    (a : α) :
    ∃ b, (orbitLabels (σs.map (permTable e)) n).getD (e a) 0 = (e b : ℕ) ∧
      Relation.EqvGen (fun x y => ∃ σ ∈ σs, σ x = y) a b := by
  obtain ⟨b, hb, hm⟩ := (isLeast_orbitLabels e σs a).1
  exact ⟨b, hm.symm, (eqvGen_perm_iff σs a b).2 hb⟩

/-- For one permutation of a finite type, the points reached by steps along it are the points
of the same cycle. -/
theorem reflTransGen_singleton_iff [Finite α] (σ : Equiv.Perm α) (a b : α) :
    Relation.ReflTransGen (fun x y => ∃ τ ∈ [σ], τ x = y) a b ↔ σ.SameCycle a b := by
  constructor
  · intro h
    induction h with
    | refl => exact Equiv.Perm.SameCycle.refl _ _
    | tail _ hbc ih =>
      obtain ⟨τ, hτ, rfl⟩ := hbc
      obtain rfl := List.mem_singleton.1 hτ
      exact Equiv.Perm.sameCycle_apply_right.2 ih
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    induction i with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih =>
      exact (ih ⟨i, rfl⟩).tail ⟨σ, List.mem_singleton_self _, by rw [pow_succ']; rfl⟩

/-- The numbers below `n` that are their own label, counted as a finite set. -/
theorem cycleCount_eq_card (ts : List (List ℕ)) (n : ℕ) :
    cycleCount ts n =
      ((Finset.range n).filter fun i => (orbitLabels ts n).getD i 0 = i).card := by
  rw [cycleCount, Finset.card_def, Finset.filter_val, Finset.range_val, ← Multiset.coe_range,
    Multiset.filter_coe, Multiset.coe_card]
  congr 2

/-- **The number of orbits.**  For the tables of a list of permutations of a finite type, the
number of the numbers that are their own label is the number of classes of any equivalence
relation whose classes are the orbits of the group that the permutations generate. -/
theorem cycleCount_eq_natCard_quotient [Fintype α] (e : α ≃ Fin n)
    (σs : List (Equiv.Perm α)) (s : Setoid α)
    (hs : ∀ a b, s a b ↔ Relation.ReflTransGen (fun x y => ∃ σ ∈ σs, σ x = y) a b) :
    cycleCount (σs.map (permTable e)) n = Nat.card (Quotient s) := by
  classical
  set lab := orbitLabels (σs.map (permTable e)) n with hlab
  have h₁ : cycleCount (σs.map (permTable e)) n =
      (Finset.univ.filter fun a : α => lab.getD (e a) 0 = (e a : ℕ)).card := by
    rw [cycleCount_eq_card]
    symm
    refine Finset.card_bij (fun a _ => (e a : ℕ)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_range.2 (e a).isLt, ha.2⟩
    · intro a _ a' _ h
      exact e.injective (Fin.ext h)
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨e.symm ⟨i, hi.1⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa using hi.2
  rw [h₁, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  let f : {a : α // lab.getD (e a) 0 = (e a : ℕ)} → Quotient s := fun a => Quotient.mk s a.1
  refine Nat.card_eq_of_bijective f ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨a', ha'⟩ h
    have hr := (hs a a').1 (Quotient.exact h)
    have hl := (getD_orbitLabels_eq_iff e σs a a').2 hr
    exact Subtype.ext (e.injective (Fin.ext (ha.symm.trans (hl.trans ha'))))
  · intro q
    induction q using Quotient.inductionOn with
    | _ b =>
      obtain ⟨c, hc, hm⟩ := (isLeast_orbitLabels e σs b).1
      refine ⟨⟨c, ?_⟩, Quotient.sound ((hs c b).2 (reflTransGen_perm_symm hc))⟩
      exact ((getD_orbitLabels_eq_iff e σs c b).2 (reflTransGen_perm_symm hc)).trans hm.symm

/-- A list of `n` numbers that holds, at the number of every point, the number of its image
under a permutation is the table of the permutation. -/
theorem eq_permTable_of_getD (e : α ≃ Fin n) (σ : Equiv.Perm α) {t : List ℕ}
    (hlen : t.length = n) (h : ∀ a, t.getD (e a) 0 = (e (σ a) : ℕ)) : t = permTable e σ := by
  apply List.ext_getElem
  · rw [hlen, permTable, List.length_ofFn]
  · intro i h₁ h₂
    have hi : i < n := hlen ▸ h₁
    have h₃ := h (e.symm ⟨i, hi⟩)
    rw [Equiv.apply_symm_apply, List.getD_eq_getElem _ _ h₁] at h₃
    simp only [h₃, permTable, List.getElem_ofFn]

end Complexity
