import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Hom.Basic

/-!
# Lists of crossings

An open one-dimensional bordism over `k + 1` cut levels is recorded, component by component, by
the list of its crossings of the levels along the framing.  A crossing has a level and a sign.
The levels bound `k + 2` slabs, numbered from `0` below the first level to `k + 1` above the
last; a crossing leads from one slab into an adjacent one, so a component is a walk between the
two outer slabs which does not meet them in between.  A monotone map of levels acts on the slabs,
hence on walks, and a walk that then meets an outer slab is cut there.

## Main definitions

* `CobordismLow.DimensionOne.Lists.Mark k`, `Crossing k α`: crossings without and with names.
* `Lists.Walk a l b`: consecutive crossings share their slab, from `a` to `b`.
* `Lists.IsList`: the walk of one component.
* `Lists.slabMap θ`: the map of slabs of a map `θ` of levels.
* `Lists.pullSeq θ`, `Lists.pieces θ`: the walk seen by new levels, and its components.
-/

namespace CobordismLow.DimensionOne.Lists

variable {α β : Type*} {k k' k'' : ℕ}

/-! ### Cutting a list after marked entries -/

/-- Cut a list after each entry satisfying `P`. -/
def cutAfter (P : α → Bool) : List α → List (List α)
  | [] => []
  | x :: l =>
    if P x then [x] :: cutAfter P l
    else match cutAfter P l with
      | [] => [[x]]
      | h :: t => (x :: h) :: t

/-- The parts of a cut list make up the list. -/
theorem flatten_cutAfter (P : α → Bool) (l : List α) : (cutAfter P l).flatten = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [cutAfter]
    split_ifs with h
    · simp [ih]
    · split
      · next e => simp [e] at ih; simp [← ih]
      · next h t e => simp [e] at ih; simp [← ih]

/-- A part of a cut list is not empty. -/
theorem ne_nil_of_mem_cutAfter {P : α → Bool} {l : List α} {c : List α}
    (h : c ∈ cutAfter P l) : c ≠ [] := by
  induction l generalizing c with
  | nil => simp [cutAfter] at h
  | cons x l ih =>
    simp only [cutAfter] at h
    split_ifs at h with hx
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · exact ih h
    · split at h
      · simp at h; simp [h]
      · next _ _ _ e =>
        rcases List.mem_cons.1 h with rfl | h
        · simp
        · exact ih (e ▸ List.mem_cons_of_mem _ h)

/-- The entries of a part are entries of the list. -/
theorem mem_of_mem_cutAfter {P : α → Bool} {l c : List α} (h : c ∈ cutAfter P l) {x : α}
    (hx : x ∈ c) : x ∈ l := by
  rw [← flatten_cutAfter P l]
  exact List.mem_flatten.2 ⟨c, h, hx⟩

/-- A list whose last entry is marked is cut independently of what follows. -/
theorem cutAfter_append {P : α → Bool} {x : α} (hx : P x = true) (l m : List α) :
    cutAfter P (l ++ [x] ++ m) = cutAfter P (l ++ [x]) ++ cutAfter P m := by
  induction l with
  | nil => simp [cutAfter, hx]
  | cons y l ih =>
    simp only [List.cons_append, cutAfter]
    split_ifs with hy
    · rw [ih]; rfl
    · rw [ih]
      cases e : cutAfter P (l ++ [x]) with
      | nil =>
        have := flatten_cutAfter P (l ++ [x])
        rw [e] at this
        simp at this
      | cons h t => simp

/-- Cutting commutes with renaming the entries. -/
theorem cutAfter_map (P : β → Bool) (f : α → β) (l : List α) :
    cutAfter P (l.map f) = (cutAfter (P ∘ f) l).map (List.map f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, cutAfter, ih, Function.comp_apply]
    split_ifs
    · simp
    · cases cutAfter (P ∘ f) l <;> simp

/-! ### Crossings and walks -/

/-- A crossing: a level and a sign, `true` for crossing upwards. -/
abbrev Mark (k : ℕ) : Type := Fin (k + 1) × Bool

/-- The slab from which a crossing comes. -/
def Mark.inn (p : Mark k) : ℕ := if p.2 then p.1 else p.1 + 1

/-- The slab into which a crossing leads. -/
def Mark.out (p : Mark k) : ℕ := if p.2 then p.1 + 1 else p.1

/-- A crossing starts in one of the slabs. -/
theorem Mark.inn_le (p : Mark k) : p.inn ≤ k + 1 := by
  obtain ⟨⟨ℓ, hℓ⟩, _ | _⟩ := p <;> simp only [Mark.inn, if_true, if_false, Bool.false_eq_true] <;>
    omega

/-- A crossing ends in one of the slabs. -/
theorem Mark.out_le (p : Mark k) : p.out ≤ k + 1 := by
  obtain ⟨⟨ℓ, hℓ⟩, _ | _⟩ := p <;> simp only [Mark.out, if_true, if_false, Bool.false_eq_true] <;>
    omega

/-- The two outer slabs. -/
def IsEnd (k s : ℕ) : Prop := s = 0 ∨ s = k + 1

instance (k s : ℕ) : Decidable (IsEnd k s) := inferInstanceAs (Decidable (_ ∨ _))

/-- A crossing decorated by a name. -/
abbrev Crossing (k : ℕ) (α : Type*) : Type _ := Mark k × α

/-- Consecutive crossings share a slab; the walk goes from the slab `a` to the slab `b`. -/
def Walk : ℕ → List (Crossing k α) → ℕ → Prop
  | a, [], b => a = b
  | a, p :: l, b => p.1.inn = a ∧ Walk p.1.out l b

@[simp] theorem walk_nil {a b : ℕ} : Walk (k := k) (α := α) a [] b ↔ a = b := Iff.rfl

@[simp] theorem walk_cons {a b : ℕ} {p : Crossing k α} {l : List (Crossing k α)} :
    Walk a (p :: l) b ↔ p.1.inn = a ∧ Walk p.1.out l b := Iff.rfl

/-- Walks compose. -/
theorem walk_append {a c : ℕ} {l m : List (Crossing k α)} :
    Walk a (l ++ m) c ↔ ∃ b, Walk a l b ∧ Walk b m c := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih => simp [ih, and_assoc]

/-- A non-empty walk ends in the slab into which its last crossing leads. -/
theorem Walk.out_getLast {a b : ℕ} {l : List (Crossing k α)} (h : Walk a l b) (hl : l ≠ []) :
    (l.getLast hl).1.out = b := by
  obtain ⟨q, x, rfl⟩ : ∃ q x, l = q ++ [x] := ⟨_, _, (List.dropLast_append_getLast hl).symm⟩
  obtain ⟨c, -, hc⟩ := walk_append.1 h
  simpa using hc.2

/-- Cut a walk at the outer slabs. -/
def split (l : List (Crossing k α)) : List (List (Crossing k α)) :=
  cutAfter (fun p => decide (IsEnd k p.1.out)) l

/-- Cutting at the outer slabs commutes with renaming. -/
theorem split_map (f : α → β) (l : List (Crossing k α)) :
    split (l.map (Prod.map id f)) = (split l).map (List.map (Prod.map id f)) :=
  cutAfter_map _ _ _

/-- A walk that ends in an outer slab is cut independently of what follows. -/
theorem split_append {a b : ℕ} {l : List (Crossing k α)} (h : Walk a l b) (hb : IsEnd k b)
    (m : List (Crossing k α)) : split (l ++ m) = split l ++ split m := by
  by_cases hl : l = []
  · subst hl
    simp [split, cutAfter]
  · rw [← List.dropLast_append_getLast hl]
    exact cutAfter_append (by simpa [h.out_getLast hl] using hb) _ _

/-- The crossings of one component: a walk from an outer slab to an outer slab which does not
meet an outer slab in between. -/
def IsList (l : List (Crossing k α)) : Prop :=
  (∃ a b, IsEnd k a ∧ IsEnd k b ∧ Walk a l b) ∧ split l = [l]

/-- A component has a crossing. -/
theorem IsList.ne_nil {l : List (Crossing k α)} (h : IsList l) : l ≠ [] := by
  rintro rfl
  simp [IsList, split, cutAfter] at h

/-- The parts of a walk between outer slabs are components. -/
theorem isList_of_mem_split {a b : ℕ} {l : List (Crossing k α)} (ha : IsEnd k a)
    (hb : IsEnd k b) (h : Walk a l b) {c : List (Crossing k α)} (hc : c ∈ split l) :
    IsList c := by
  suffices key : ∀ (l : List (Crossing k α)) (a : ℕ), Walk a l b → ∀ c ∈ split l,
      ((∃ a' b', IsEnd k b' ∧ Walk a' c b' ∧
        (a' = a ∨ IsEnd k a')) ∧ split c = [c]) ∧
      (∀ h t, split l = h :: t → ∃ b', Walk a h b' ∧ IsEnd k b' ∧
        ∀ c ∈ t, ∃ a' b', IsEnd k a' ∧ IsEnd k b' ∧ Walk a' c b') by
    obtain ⟨⟨a', b', hb', hw, ha'⟩, hs⟩ := (key l a h c hc).1
    exact ⟨⟨a', b', ha'.elim (fun e => e ▸ ha) id, hb', hw⟩, hs⟩
  intro l
  induction l with
  | nil => intro a _ c hc; simp [split, cutAfter] at hc
  | cons p l ih =>
    rintro a ⟨rfl, hw⟩ c hc
    by_cases hp : IsEnd k p.1.out
    · have hsplit : split (p :: l) = [p] :: split l := by simp [split, cutAfter, hp]
      rw [hsplit] at hc ⊢
      refine ⟨?_, fun h t e => ?_⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨⟨_, _, hp, ⟨rfl, rfl⟩, Or.inl rfl⟩, by simp [split, cutAfter, hp]⟩
        · obtain ⟨⟨a', b', hb', hw', ha'⟩, hs⟩ := (ih _ hw c hc).1
          exact ⟨⟨a', b', hb', hw', Or.inr (ha'.elim (fun e => e ▸ hp) id)⟩, hs⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj e
        refine ⟨_, ⟨rfl, rfl⟩, hp, fun c hc => ?_⟩
        obtain ⟨⟨a', b', hb', hw', ha'⟩, -⟩ := (ih _ hw c hc).1
        exact ⟨a', b', ha'.elim (fun e => e ▸ hp) id, hb', hw'⟩
    · cases e : split l with
      | nil =>
        have hl : l = [] := by
          rw [← flatten_cutAfter (fun p : Crossing k α => decide (IsEnd k p.1.out)) l]
          exact congrArg List.flatten e
        subst hl
        exact absurd (walk_nil.1 hw ▸ hb) hp
      | cons h t =>
        have hsplit : split (p :: l) = (p :: h) :: t := by
          simp only [split, cutAfter] at e ⊢
          simp [hp, e]
        obtain ⟨hh, hfirst⟩ := ih _ hw h (e ▸ List.mem_cons_self ..)
        obtain ⟨b', hb', hbend, ht⟩ := hfirst h t e
        rw [hsplit] at hc ⊢
        refine ⟨?_, fun h' t' e' => ?_⟩
        · rcases List.mem_cons.1 hc with rfl | hc
          · refine ⟨⟨_, _, hbend, ⟨rfl, hb'⟩, Or.inl rfl⟩, ?_⟩
            have hs := hh.2
            simp only [split, cutAfter] at hs ⊢
            simp [hp, hs]
          · obtain ⟨a', b'', ha', hb'', hw'⟩ := ht c hc
            exact ⟨⟨a', b'', hb'', hw', Or.inr ha'⟩,
              (ih _ hw c (e ▸ List.mem_cons_of_mem _ hc)).1.2⟩
        · obtain ⟨rfl, rfl⟩ := List.cons.inj e'
          exact ⟨b', ⟨rfl, hb'⟩, hbend, ht⟩

/-! ### Straight walks and maps of levels -/

/-- The crossings of a straight walk from the slab `u` to the slab `v`. -/
def straight (k u v : ℕ) : List (Mark k) :=
  if u ≤ v then (List.range' u (v - u)).map fun i => (Fin.ofNat (k + 1) i, true)
  else ((List.range' v (u - v)).map fun i => (Fin.ofNat (k + 1) i, false)).reverse

/-- A straight walk from a slab to itself has no crossing. -/
@[simp] theorem straight_self (u : ℕ) : straight k u u = [] := by simp [straight]

/-- One step upwards at the start of a straight walk. -/
theorem straight_cons_up {u v : ℕ} (h : u < v) (hv : v ≤ k + 1) :
    straight k u v = (⟨u, by omega⟩, true) :: straight k (u + 1) v := by
  rw [straight, straight, if_pos h.le, if_pos (Nat.succ_le_of_lt h),
    show v - u = v - (u + 1) + 1 by omega, List.range'_succ, List.map_cons]
  simp [Fin.ofNat, Nat.mod_eq_of_lt (show u < k + 1 by omega)]

/-- One step downwards at the start of a straight walk. -/
theorem straight_cons_down {u v : ℕ} (h : v < u) (hu : u ≤ k + 1) :
    straight k u v = (⟨u - 1, by omega⟩, false) :: straight k (u - 1) v := by
  rw [straight, if_neg (not_le.2 h), show u - v = u - 1 - v + 1 by omega, List.range'_concat,
    List.map_append, List.reverse_append]
  rcases eq_or_lt_of_le (show v ≤ u - 1 by omega) with e | e
  · simp [straight, ← e, Fin.ofNat, Nat.mod_eq_of_lt (show v < k + 1 by omega)]
  · rw [straight, if_neg (not_le.2 e)]
    simp [Fin.ofNat, Nat.mod_eq_of_lt (show u - 1 < k + 1 by omega),
      show v + (u - 1 - v) = u - 1 by omega]

/-- A straight walk is a walk. -/
theorem walk_straight (x : α) {u v : ℕ} (hu : u ≤ k + 1) (hv : v ≤ k + 1) :
    Walk u ((straight k u v).map (·, x)) v := by
  rcases le_total u v with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h hu
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      rw [straight_cons_up (by omega) hv]
      refine ⟨rfl, ?_⟩
      have := ih (u := u + 1) (by omega)
      simpa [Mark.out, show u + 1 + n = u + (n + 1) by omega] using this
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [straight_cons_down (by omega) hu]
      refine ⟨?_, ?_⟩
      · simp [Mark.inn]; omega
      · simpa [Mark.out] using ih (by omega)

/-- The map of slabs of a map of levels: the number of new levels below a slab. -/
def slabMap (θ : Fin (k' + 1) →o Fin (k + 1)) (s : ℕ) : ℕ :=
  (Finset.univ.filter fun j => (θ j : ℕ) < s).card

/-- A new level is below the image of a slab exactly when its image is below the slab. -/
theorem lt_slabMap_iff (θ : Fin (k' + 1) →o Fin (k + 1)) (s : ℕ) (j : Fin (k' + 1)) :
    (j : ℕ) < slabMap θ s ↔ (θ j : ℕ) < s := by
  constructor
  · intro h
    by_contra hj
    have : slabMap θ s ≤ (Finset.Iio j).card := Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hij
      exact hj (lt_of_le_of_lt (θ.monotone (not_lt.1 (by simpa using hij))) hi)
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have : (Finset.Iic j).card ≤ slabMap θ s := Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_lt (θ.monotone (Finset.mem_Iic.1 hi)) h
    rw [Fin.card_Iic] at this
    omega

/-- The image of a slab is a slab. -/
theorem slabMap_le (θ : Fin (k' + 1) →o Fin (k + 1)) (s : ℕ) : slabMap θ s ≤ k' + 1 :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- The map of slabs is monotone. -/
theorem slabMap_mono (θ : Fin (k' + 1) →o Fin (k + 1)) : Monotone (slabMap θ) := fun _ _ h =>
  Finset.card_le_card fun _ hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega

/-- The lowest slab goes to the lowest. -/
@[simp] theorem slabMap_zero (θ : Fin (k' + 1) →o Fin (k + 1)) : slabMap θ 0 = 0 := by
  simp [slabMap]

/-- The highest slab goes to the highest. -/
@[simp] theorem slabMap_top (θ : Fin (k' + 1) →o Fin (k + 1)) : slabMap θ (k + 1) = k' + 1 := by
  simp [slabMap]

/-- The outer slabs go to the outer slabs. -/
theorem isEnd_slabMap (θ : Fin (k' + 1) →o Fin (k + 1)) {s : ℕ} (h : IsEnd k s) :
    IsEnd k' (slabMap θ s) := by
  rcases h with rfl | rfl <;> simp [IsEnd]

/-- The map of slabs of the identity. -/
theorem slabMap_id {s : ℕ} (h : s ≤ k + 1) :
    slabMap (OrderHom.id : Fin (k + 1) →o Fin (k + 1)) s = s := by
  have e := lt_slabMap_iff (OrderHom.id : Fin (k + 1) →o Fin (k + 1)) s
  have hle := slabMap_le (OrderHom.id : Fin (k + 1) →o Fin (k + 1)) s
  rcases lt_trichotomy (slabMap (OrderHom.id : Fin (k + 1) →o Fin (k + 1)) s) s with hlt | heq | hgt
  · exact absurd ((e ⟨_, lt_of_lt_of_le hlt h⟩).2 hlt) (lt_irrefl _)
  · exact heq
  · exact absurd ((e ⟨s, lt_of_lt_of_le hgt hle⟩).1 hgt) (lt_irrefl _)

/-- The map of slabs of a composite. -/
theorem slabMap_comp (θ : Fin (k' + 1) →o Fin (k + 1)) (ψ : Fin (k'' + 1) →o Fin (k' + 1))
    (s : ℕ) : slabMap (θ.comp ψ) s = slabMap ψ (slabMap θ s) :=
  congrArg Finset.card (Finset.filter_congr fun j _ => (lt_slabMap_iff θ s (ψ j)).symm)

/-- The crossings of new levels made by a crossing. -/
def run (θ : Fin (k' + 1) →o Fin (k + 1)) (p : Mark k) : List (Mark k') :=
  straight k' (slabMap θ p.inn) (slabMap θ p.out)

/-- Straight walks in one direction compose. -/
theorem straight_append {u v w : ℕ} (huw : u ≤ k + 1) (hw : w ≤ k + 1)
    (h : (u ≤ v ∧ v ≤ w) ∨ (w ≤ v ∧ v ≤ u)) :
    straight k u v ++ straight k v w = straight k u w := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h₁
    clear h₁
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      rw [straight_cons_up (u := u) (v := u + (n + 1)) (by omega) (by omega),
        straight_cons_up (u := u) (v := w) (by omega) hw, List.cons_append]
      have := ih (u := u + 1) (by omega) (by omega)
      rw [show u + 1 + n = u + (n + 1) by omega] at this
      rw [this]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h₂
    clear h₂
    induction n with
    | zero => simp
    | succ n ih =>
      rw [straight_cons_down (u := v + (n + 1)) (v := v) (by omega) huw,
        straight_cons_down (u := v + (n + 1)) (v := w) (by omega) huw, List.cons_append]
      simp only [show v + (n + 1) - 1 = v + n by omega]
      rw [ih (by omega)]

/-- The crossings made by a straight walk are those of the straight walk between the images. -/
theorem flatMap_run_straight (θ : Fin (k' + 1) →o Fin (k + 1)) {u v : ℕ} (hu : u ≤ k + 1)
    (hv : v ≤ k + 1) :
    (straight k u v).flatMap (run θ) = straight k' (slabMap θ u) (slabMap θ v) := by
  rcases le_total u v with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h hu
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      rw [straight_cons_up (u := u) (v := u + (n + 1)) (by omega) hv, List.flatMap_cons]
      have := ih (u := u + 1) (by omega)
      rw [show u + 1 + n = u + (n + 1) by omega] at this
      rw [this]
      simp only [run, Mark.inn, Mark.out, if_true]
      exact straight_append (slabMap_le θ _) (slabMap_le θ _)
        (Or.inl ⟨slabMap_mono θ (by omega), slabMap_mono θ (by omega)⟩)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [straight_cons_down (u := v + (n + 1)) (v := v) (by omega) hu, List.flatMap_cons]
      simp only [show v + (n + 1) - 1 = v + n by omega, run, Mark.inn, Mark.out, if_false,
        Bool.false_eq_true]
      rw [show v + (n + 1) = v + n + 1 by omega]
      rw [ih (by omega)]
      exact straight_append (slabMap_le θ _) (slabMap_le θ _)
        (Or.inr ⟨slabMap_mono θ (by omega), slabMap_mono θ (by omega)⟩)

/-- A crossing seen by new levels, with its name. -/
def runCrossing (θ : Fin (k' + 1) →o Fin (k + 1)) (p : Crossing k α) : List (Crossing k' α) :=
  (run θ p.1).map (·, p.2)

/-- A sequence of crossings seen by new levels. -/
def pullSeq (θ : Fin (k' + 1) →o Fin (k + 1)) (l : List (Crossing k α)) :
    List (Crossing k' α) :=
  l.flatMap (runCrossing θ)

/-- The components of a sequence of crossings seen by new levels. -/
def pieces (θ : Fin (k' + 1) →o Fin (k + 1)) (l : List (Crossing k α)) :
    List (List (Crossing k' α)) :=
  split (pullSeq θ l)

/-- A walk seen by new levels is a walk. -/
theorem Walk.pullSeq {a b : ℕ} {l : List (Crossing k α)} (h : Walk a l b)
    (θ : Fin (k' + 1) →o Fin (k + 1)) :
    Walk (slabMap θ a) (Lists.pullSeq θ l) (slabMap θ b) := by
  induction l generalizing a with
  | nil => simp [Lists.pullSeq, walk_nil.1 h]
  | cons p l ih =>
    obtain ⟨rfl, h⟩ := h
    exact walk_append.2 ⟨_, walk_straight p.2 (slabMap_le θ _) (slabMap_le θ _), ih h⟩

/-- The components seen by new levels are components. -/
theorem isList_of_mem_pieces {θ : Fin (k' + 1) →o Fin (k + 1)} {l : List (Crossing k α)}
    (hl : IsList l) {c : List (Crossing k' α)} (hc : c ∈ pieces θ l) : IsList c :=
  let ⟨_, _, ha, hb, h⟩ := hl.1
  isList_of_mem_split (isEnd_slabMap θ ha) (isEnd_slabMap θ hb) (h.pullSeq θ) hc

/-- Changes of levels compose on sequences of crossings. -/
theorem pullSeq_comp (θ : Fin (k' + 1) →o Fin (k + 1)) (ψ : Fin (k'' + 1) →o Fin (k' + 1))
    (l : List (Crossing k α)) : pullSeq ψ (pullSeq θ l) = pullSeq (θ.comp ψ) l := by
  simp only [pullSeq, List.flatMap_assoc]
  refine List.flatMap_congr fun p _ => ?_
  simp only [runCrossing, List.flatMap_map, ← List.map_flatMap]
  rw [run, flatMap_run_straight ψ (slabMap_le θ _) (slabMap_le θ _)]
  simp [run, slabMap_comp]

/-- The identity of levels changes nothing. -/
theorem pullSeq_id (l : List (Crossing k α)) :
    pullSeq (OrderHom.id : Fin (k + 1) →o Fin (k + 1)) l = l := by
  conv_rhs => rw [← List.flatMap_singleton' l]
  refine List.flatMap_congr fun p _ => ?_
  obtain ⟨⟨j, _ | _⟩, x⟩ := p
  · rw [runCrossing, run, slabMap_id (Mark.inn_le _), slabMap_id (Mark.out_le _)]
    have hj : (j : ℕ) + 1 ≤ k + 1 := by omega
    simp [Mark.inn, Mark.out, straight_cons_down (Nat.lt_succ_self (j : ℕ)) hj]
  · rw [runCrossing, run, slabMap_id (Mark.inn_le _), slabMap_id (Mark.out_le _)]
    have hj : (j : ℕ) + 1 ≤ k + 1 := by omega
    simp [Mark.inn, Mark.out, straight_cons_up (Nat.lt_succ_self (j : ℕ)) hj]

/-- A component is its only piece over the same levels. -/
theorem pieces_id {l : List (Crossing k α)} (h : IsList l) :
    pieces (OrderHom.id : Fin (k + 1) →o Fin (k + 1)) l = [l] := by
  rw [pieces, pullSeq_id, h.2]

/-- Changes of levels compose on components. -/
theorem flatMap_pieces (θ : Fin (k' + 1) →o Fin (k + 1)) (ψ : Fin (k'' + 1) →o Fin (k' + 1))
    {l : List (Crossing k α)} (hl : IsList l) :
    (pieces θ l).flatMap (pieces ψ) = pieces (θ.comp ψ) l := by
  have hpieces : ∀ c ∈ pieces θ l, IsList c := fun c hc => isList_of_mem_pieces hl hc
  conv_rhs =>
    rw [pieces, ← pullSeq_comp,
      ← flatten_cutAfter (fun p : Crossing k' α => decide (IsEnd k' p.1.out)) (pullSeq θ l)]
  change _ = split (pullSeq ψ (pieces θ l).flatten)
  generalize pieces θ l = cs at hpieces ⊢
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨⟨_, b, _, hb, hw⟩, -⟩ := hpieces c (List.mem_cons_self ..)
    have happ : pullSeq ψ (c :: cs).flatten = pullSeq ψ c ++ pullSeq ψ cs.flatten := by
      simp [pullSeq]
    rw [List.flatMap_cons, happ, split_append (Walk.pullSeq hw ψ) (isEnd_slabMap ψ hb),
      ih fun d hd => hpieces d (List.mem_cons_of_mem _ hd)]
    rfl

/-- Changing levels commutes with renaming. -/
theorem pieces_map (θ : Fin (k' + 1) →o Fin (k + 1)) (f : α → β) (l : List (Crossing k α)) :
    pieces θ (l.map (Prod.map id f)) = (pieces θ l).map (List.map (Prod.map id f)) := by
  rw [pieces, pieces, ← split_map]
  simp [pullSeq, runCrossing, List.flatMap_map, List.map_flatMap, Function.comp_def]

end CobordismLow.DimensionOne.Lists
