import Canon.Lemmas.Complexity.Tableau.Basic

/-!
# The form of the assignments of a tableau

The assignments `Complexity.Tableau.Layout.assigns` of a tableau form a layered list
(`Quantum.Wire.IsLayered`): the targets are distinct wires, every control wire of an assignment
is less than its target, and no assignment reads a wire that a later assignment writes. Moreover
every term has at most two control wires, which are distinct.

* `Complexity.Tableau.IsStage`: a layered list whose terms have at most two distinct control
  wires, none before a given first wire.
* `Complexity.Tableau.Layout.isStage_assigns`: the assignments of a tableau are a stage between
  the end of the state and the cells of the first row and the end of the state and the cells of
  the last row.
-/

namespace Complexity

namespace Tableau

open Quantum.Wire

/-- A list of assignments is a stage between `lo` and `hi`, over the first wire `b`, when it is
layered between `lo` and `hi` and every term has at most two control wires, which are distinct
and not less than `b`. -/
def IsStage (b lo hi : ℕ) (A : List (ℕ × List (List ℕ))) : Prop :=
  IsLayered lo hi A ∧ ∀ a ∈ A, ∀ ctl ∈ a.2, ctl.Nodup ∧ ctl.length ≤ 2 ∧ ∀ i ∈ ctl, b ≤ i

/-- A stage between `lo` and `mid` followed by a stage between `mid` and `hi` is a stage between
`lo` and `hi`. -/
theorem IsStage.append {b lo mid hi : ℕ} {A B : List (ℕ × List (List ℕ))}
    (h : IsStage b lo mid A) (h' : IsStage b mid hi B) (hlm : lo ≤ mid) (hmh : mid ≤ hi) :
    IsStage b lo hi (A ++ B) :=
  ⟨h.1.append h'.1 hlm hmh, fun a ha => (List.mem_append.1 ha).elim (h.2 a) (h'.2 a)⟩

/-- Stages in consecutive intervals, put one after the other, form a stage. -/
theorem isStage_flatMap_range {b lo₀ hi₀ : ℕ} {f : ℕ → List (ℕ × List (List ℕ))} (lo : ℕ → ℕ)
    (n : ℕ) (h0 : lo 0 = lo₀) (hn : lo n = hi₀) (hlo : ∀ t < n, lo t ≤ lo (t + 1))
    (h : ∀ t < n, IsStage b (lo t) (lo (t + 1)) (f t)) :
    IsStage b lo₀ hi₀ ((List.range n).flatMap f) := by
  subst h0 hn
  induction n with
  | zero => exact ⟨⟨List.Pairwise.nil, by simp⟩, by simp⟩
  | succ n ih =>
    have hmono : ∀ m ≤ n, lo 0 ≤ lo m := by
      intro m hm
      induction m with
      | zero => exact le_rfl
      | succ m ihm => exact (ihm (by omega)).trans (hlo m (by omega))
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (ih (fun t ht => hlo t (Nat.lt_succ_of_lt ht))
      fun t ht => h t (Nat.lt_succ_of_lt ht)).append (h n (Nat.lt_succ_self n))
      (hmono n le_rfl) (hlo n (Nat.lt_succ_self n))

/-- Assignments to `n` consecutive wires from `lo` on, whose terms have at most two control
wires, distinct, less than `lo` and not less than `b`, form a stage. -/
theorem isStage_map_range {b lo n hi : ℕ} (g : ℕ → List (List ℕ)) (hhi : lo + n = hi)
    (h : ∀ u < n, ∀ ctl ∈ g u, ctl.Nodup ∧ ctl.length ≤ 2 ∧ ∀ i ∈ ctl, b ≤ i ∧ i < lo) :
    IsStage b lo hi ((List.range n).map fun u => (lo + u, g u)) := by
  subst hhi
  have hb : IsBlock lo (lo + n) ((List.range n).map fun u => (lo + u, g u)) := by
    refine ⟨?_, fun a ha => ?_⟩
    · rw [List.map_map]
      exact List.Nodup.map (fun u u' e => Nat.add_left_cancel e) List.nodup_range
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
      rw [List.mem_range] at hu
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hu _, fun ctl hctl =>
        ⟨fun i hi => ((h u hu ctl hctl).2.2 i hi).2, (h u hu ctl hctl).1,
          (h u hu ctl hctl).2.1⟩⟩
  refine ⟨hb.isLayered, fun a ha ctl hctl => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range] at hu
  exact ⟨(h u hu ctl hctl).1, (h u hu ctl hctl).2.1, fun i hi => ((h u hu ctl hctl).2.2 i hi).1⟩

namespace Layout

variable (L : Layout)

/-- The first wire of the next row. -/
theorem rowStart_succ (t : ℕ) :
    L.rowStart (t + 1) =
      L.rowStart t + L.mainSize + L.κ * L.B + L.levelStart (L.κ * L.B + 1) := by
  simp only [rowStart, rowSize]
  ring

/-- The rows begin at or after the first wire. -/
theorem base_le_rowStart (t : ℕ) : L.base ≤ L.rowStart t :=
  Nat.le_add_right _ _

/-- The level `0` of the chain has one wire for each state. -/
theorem levelSize_zero : L.levelSize 0 = L.nS := by
  simp [levelSize]

/-- The level `q + 1` of the chain has `A + 1` wires for each wire of the level `q`. -/
theorem levelSize_succ (q : ℕ) : L.levelSize (q + 1) = L.levelSize q * (L.A + 1) := by
  simp only [levelSize]
  ring

/-- The levels of the chain follow one another. -/
theorem levelStart_mono : Monotone L.levelStart :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

/-- The wires of the cells of a row lie among the wires of the state and the cells. -/
theorem cellWire_lt {t k i a : ℕ} (hk : k < L.κ) (hi : i < L.H) (ha : a < L.A) :
    L.cellWire t k i a < L.rowStart t + L.mainSize := by
  have h1 : (k * L.H + i + 1) * L.A ≤ L.κ * L.H * L.A := by
    refine Nat.mul_le_mul_right _ ?_
    calc k * L.H + i + 1 ≤ k * L.H + L.H := by omega
      _ = (k + 1) * L.H := by ring
      _ ≤ L.κ * L.H := Nat.mul_le_mul_right _ hk
  have h2 : (k * L.H + i + 1) * L.A = (k * L.H + i) * L.A + L.A := by ring
  simp only [cellWire, mainSize]
  omega

/-- The quotient of the number of a top cell by the depth of the windows is the number of a
stack. -/
theorem div_lt_of_lt {p : ℕ} (hp : p < L.κ * L.B) : p / L.B < L.κ :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

/-- The remainder of the number of a top cell by the depth of the windows is the number of a
cell, when the stacks have at least as many cells as the windows. -/
theorem mod_lt_of_lt (hBH : L.κ = 0 ∨ L.B ≤ L.H) {p : ℕ} (hp : p < L.κ * L.B) :
    p % L.B < L.H := by
  have hκ : L.κ ≠ 0 := fun h => by simp [h] at hp
  have hB : 0 < L.B := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  exact lt_of_lt_of_le (Nat.mod_lt _ hB) (hBH.resolve_left hκ)

/-- The wire of a content of a top cell lies before the chain of its row. -/
theorem digitWire_lt (hBH : L.κ = 0 ∨ L.B ≤ L.H) {t p d : ℕ} (hp : p < L.κ * L.B)
    (hd : d < L.A + 1) : L.digitWire t p d < L.rowStart t + L.mainSize + L.κ * L.B := by
  unfold digitWire
  split_ifs with h
  · simp only [flagWire]
    omega
  · exact lt_of_lt_of_le
      (L.cellWire_lt (L.div_lt_of_lt hp) (L.mod_lt_of_lt hBH hp) (by omega))
      (Nat.le_add_right _ _)

/-- The wire of a content of a top cell is a wire of the tableau. -/
theorem base_le_digitWire (t p d : ℕ) : L.base ≤ L.digitWire t p d := by
  unfold digitWire
  split_ifs with h
  · simp only [flagWire, rowStart]
    omega
  · simp only [cellWire, rowStart]
    omega

/-- The assignments of the flags of a row form a stage. -/
theorem isStage_flagAssign (hBH : L.κ = 0 ∨ L.B ≤ L.H) (t : ℕ) :
    IsStage L.base (L.rowStart t + L.mainSize) (L.rowStart t + L.mainSize + L.κ * L.B)
      (L.flagAssign t) := by
  refine isStage_map_range _ rfl fun p hp ctl hctl => ?_
  rcases List.mem_cons.1 hctl with rfl | hctl
  · simp
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hctl
    rw [List.mem_range] at ha
    refine ⟨List.nodup_singleton _, by simp, fun i hi => ?_⟩
    rw [List.mem_singleton] at hi
    subst hi
    refine ⟨?_, L.cellWire_lt (L.div_lt_of_lt hp) (L.mod_lt_of_lt hBH hp) ha⟩
    simp only [cellWire, rowStart]
    omega

/-- The assignments of the chain of a row form a stage. -/
theorem isStage_chainAssign (hBH : L.κ = 0 ∨ L.B ≤ L.H) (t : ℕ) :
    IsStage L.base (L.rowStart t + L.mainSize + L.κ * L.B) (L.rowStart (t + 1))
      (L.chainAssign t) := by
  have hc : ∀ q u, L.chainWire t q u =
      L.rowStart t + L.mainSize + L.κ * L.B + L.levelStart q + u := fun q u => rfl
  have hS : ∀ q, L.levelStart (q + 1) = L.levelStart q + L.levelSize q := fun q => rfl
  have hb := L.base_le_rowStart t
  refine IsStage.append (mid := L.rowStart t + L.mainSize + L.κ * L.B + L.levelStart 1)
    ?_ ?_ (Nat.le_add_right _ _) ?_
  · refine isStage_map_range (lo := L.rowStart t + L.mainSize + L.κ * L.B + L.levelStart 0)
      _ ?_ fun u hu ctl hctl => ?_
    · rw [hS, L.levelSize_zero]
      simp [levelStart]
    · rw [List.mem_singleton] at hctl
      subst hctl
      refine ⟨List.nodup_singleton _, by simp, fun i hi => ?_⟩
      rw [List.mem_singleton] at hi
      subst hi
      simp only [stateWire, mainSize]
      omega
  · refine isStage_flatMap_range
      (fun q => L.rowStart t + L.mainSize + L.κ * L.B + L.levelStart (q + 1)) _ rfl
      (L.rowStart_succ t).symm (fun q _ => ?_) fun q hq => ?_
    · rw [hS (q + 1)]
      omega
    · refine isStage_map_range _ ?_ fun u hu ctl hctl => ?_
      · rw [hS (q + 1)]
        omega
      · rw [List.mem_singleton] at hctl
        subst hctl
        have hn : 0 < L.levelSize q := by
          rw [L.levelSize_succ] at hu
          exact Nat.pos_of_ne_zero fun h => by simp [h] at hu
        have h1 : u % L.levelSize q < L.levelSize q := Nat.mod_lt _ hn
        have h2 : u / L.levelSize q < L.A + 1 :=
          Nat.div_lt_of_lt_mul (by rwa [← L.levelSize_succ])
        have h3 := L.digitWire_lt hBH (t := t) hq h2
        have h4 := L.base_le_digitWire t q (u / L.levelSize q)
        have h5 := hc q (u % L.levelSize q)
        refine ⟨?_, by simp, fun i hi => ?_⟩
        · rw [List.nodup_cons, List.mem_singleton]
          exact ⟨by omega, List.nodup_singleton _⟩
        · rw [List.mem_cons, List.mem_singleton] at hi
          rw [hS q]
          rcases hi with rfl | rfl <;> omega
  · rw [L.rowStart_succ]
    exact Nat.add_le_add_left (L.levelStart_mono (Nat.le_add_left 1 _)) _

/-- The wire of a window lies before the next row. -/
theorem winWire_lt {t w : ℕ} (hw : w < L.nW) : L.winWire t w < L.rowStart (t + 1) := by
  have hS : L.levelStart (L.κ * L.B + 1) = L.levelStart (L.κ * L.B) + L.levelSize (L.κ * L.B) :=
    rfl
  rw [L.rowStart_succ, hS]
  simp only [winWire, chainWire]
  unfold nW at hw
  omega

/-- The wire of a window lies behind the state and the cells of its row. -/
theorem le_winWire (t w : ℕ) : L.rowStart t + L.mainSize ≤ L.winWire t w := by
  simp only [winWire, chainWire]
  omega

/-- The assignments of the state of the next row form a stage. -/
theorem isStage_stateAssign (ns : ℕ → ℕ) (t : ℕ) :
    IsStage L.base (L.rowStart (t + 1)) (L.rowStart (t + 1) + L.nS) (L.stateAssign ns t) := by
  refine isStage_map_range _ rfl fun σ _ ctl hctl => ?_
  obtain ⟨w, hw, hctl⟩ := List.mem_flatMap.1 hctl
  rw [List.mem_range] at hw
  split_ifs at hctl
  · rw [List.mem_singleton] at hctl
    subst hctl
    refine ⟨List.nodup_singleton _, by simp, fun i hi => ?_⟩
    rw [List.mem_singleton] at hi
    subst hi
    have h1 := L.le_winWire t w
    have h2 := L.base_le_rowStart t
    exact ⟨by omega, L.winWire_lt hw⟩
  · simp at hctl

/-- The assignments of the cells of the next row form a stage. -/
theorem isStage_cellAssign (rep : ℕ → ℕ → List ℕ) (t : ℕ) :
    IsStage L.base (L.rowStart (t + 1) + L.nS) (L.rowStart (t + 1) + L.mainSize)
      (L.cellAssign rep t) := by
  refine isStage_flatMap_range (fun k => L.rowStart (t + 1) + L.nS + k * L.H * L.A) _
    (by simp) (by simp only [mainSize]; omega)
    (fun k _ => Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) _)
    fun k hk => ?_
  refine isStage_flatMap_range (fun i => L.rowStart (t + 1) + L.nS + (k * L.H + i) * L.A) _
    (by simp) (by ring)
    (fun i _ => Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) fun i hi => ?_
  refine isStage_map_range _ (by ring) fun a ha ctl hctl => ?_
  obtain ⟨w, hw, hctl⟩ := List.mem_flatMap.1 hctl
  rw [List.mem_range] at hw
  split_ifs at hctl with hcond
  swap
  · simp at hctl
  rw [List.mem_singleton] at hctl
  subst hctl
  have h1 := L.le_winWire t w
  have h2 := L.base_le_rowStart t
  have h3 := L.winWire_lt (t := t) hw
  unfold cellCond at hcond
  unfold cellCtl
  split_ifs with hlen
  · refine ⟨List.nodup_singleton _, by simp, fun j hj => ?_⟩
    rw [List.mem_singleton] at hj
    subst hj
    exact ⟨by omega, by omega⟩
  · rw [if_neg hlen] at hcond
    have h4 := L.cellWire_lt (t := t) hk hcond ha
    have h5 : L.base ≤ L.cellWire t k (i + L.B - (rep w k).length) a := by
      simp only [cellWire, rowStart]
      omega
    refine ⟨?_, by simp, fun j hj => ?_⟩
    · rw [List.nodup_cons, List.mem_singleton]
      exact ⟨by omega, List.nodup_singleton _⟩
    · rw [List.mem_cons, List.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact ⟨by omega, by omega⟩

/-- The assignments of one step form a stage between the ends of the state and the cells of two
consecutive rows. -/
theorem isStage_stepAssign (hBH : L.κ = 0 ∨ L.B ≤ L.H) (ns : ℕ → ℕ) (rep : ℕ → ℕ → List ℕ)
    (t : ℕ) :
    IsStage L.base (L.rowStart t + L.mainSize) (L.rowStart (t + 1) + L.mainSize)
      (L.stepAssign ns rep t) := by
  have h := L.rowStart_succ t
  have hm : L.nS ≤ L.mainSize := Nat.le_add_right _ _
  exact (((L.isStage_flagAssign hBH t).append (L.isStage_chainAssign hBH t) (by omega)
    (by omega)).append (L.isStage_stateAssign ns t) (by omega) (by omega)).append
    (L.isStage_cellAssign rep t) (by omega) (by omega)

/-- The assignments of a tableau whose stacks have at least as many cells as the windows form a
stage between the end of the state and the cells of the first row and the end of the state and
the cells of the last row: they are layered, and their terms have at most two control wires,
which are distinct wires of the tableau. -/
theorem isStage_assigns (hBH : L.κ = 0 ∨ L.B ≤ L.H) (ns : ℕ → ℕ) (rep : ℕ → ℕ → List ℕ)
    (T : ℕ) :
    IsStage L.base (L.base + L.mainSize) (L.rowStart T + L.mainSize) (L.assigns ns rep T) :=
  isStage_flatMap_range (fun t => L.rowStart t + L.mainSize) T (by simp [rowStart]) rfl
    (fun t _ => by have := L.rowStart_succ t; omega) fun t _ => L.isStage_stepAssign hBH ns rep t

end Layout

end Tableau

end Complexity
