import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.CrossingWords
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellGlue
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Fibre sizes of maps of words

A map of words of the walking monad is determined by the sizes of its fibres, listed along the
target. Side by side the lists are appended; for a composite the list of the first map splits
into groups whose lengths are the list of the second, and the sums of the groups are the list of
the composite.

## Main definitions

* `HigherFusion.differences f m`: the successive differences of a sequence.
* `HigherFusion.MonadModulesCell.fibreSizes`: the fibre sizes between two rows over a segment.

## Main results

* `HigherFusion.MonadModulesCell.fibreSizes_append`, `fibreSizes_self`
* `HigherFusion.MonadModulesCell.exists_fibreSizes_groups`
-/

noncomputable section

namespace HigherFusion

/-- The successive differences of a sequence up to `m`. -/
def differences (f : ℕ → ℕ) (m : ℕ) : List ℕ :=
  (List.range m).map fun j => f (j + 1) - f j

/-- Differences depend only on the values up to the bound. -/
theorem differences_congr {f g : ℕ → ℕ} {m : ℕ} (h : ∀ j ≤ m, f j = g j) :
    differences f m = differences g m :=
  List.map_inj_left.2 fun j hj => by
    rw [List.mem_range] at hj
    rw [h j (by omega), h (j + 1) (by omega)]

/-- One more difference. -/
theorem differences_succ (f : ℕ → ℕ) (m : ℕ) :
    differences f (m + 1) = differences f m ++ [f (m + 1) - f m] := by
  simp [differences, List.range_succ]

/-- Differences up to a sum split in two. -/
theorem differences_add (f : ℕ → ℕ) (m k : ℕ) :
    differences f (m + k) = differences f m ++ differences (fun j => f (m + j)) k := by
  induction k with
  | zero => simp [differences]
  | succ k ih => rw [← Nat.add_assoc, differences_succ, ih, differences_succ, List.append_assoc,
      Nat.add_assoc]

/-- A shift does not change the differences. -/
theorem differences_const_add (c : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    differences (fun j => c + f j) m = differences f m :=
  List.map_inj_left.2 fun _ _ => Nat.add_sub_add_left ..

/-- The number of differences. -/
theorem length_differences (f : ℕ → ℕ) (m : ℕ) : (differences f m).length = m := by
  simp [differences]

/-- The differences of a monotone sequence telescope. -/
theorem sum_differences {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    (differences f m).sum = f m - f 0 := by
  induction m with
  | zero => simp [differences]
  | succ m ih =>
    rw [differences_succ, List.sum_append, ih, List.sum_singleton]
    have := hf (Nat.zero_le m)
    have : f m ≤ f (m + 1) := hf (Nat.le_succ m)
    omega

/-- The differences of a composite sequence are the sums of groups of the differences of the
outer one, with lengths the differences of the inner one. -/
theorem exists_differences_groups {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g)
    (hg₀ : g 0 = 0) (m : ℕ) :
    ∃ L : List (List ℕ), L.flatten = differences f (g m) ∧
      L.map List.length = differences g m ∧ L.map List.sum = differences (f ∘ g) m := by
  induction m with
  | zero => exact ⟨[], by simp [differences, hg₀]⟩
  | succ m ih =>
    obtain ⟨L, h₁, h₂, h₃⟩ := ih
    have hm := hg (Nat.le_succ m)
    refine ⟨L ++ [differences (fun j => f (g m + j)) (g (m + 1) - g m)], ?_, ?_, ?_⟩
    · rw [List.flatten_append, h₁, List.flatten_singleton, ← differences_add,
        Nat.add_sub_cancel' hm]
    · rw [List.map_append, h₂, List.map_singleton, length_differences, differences_succ]
    · rw [List.map_append, h₃, List.map_singleton, differences_succ,
        sum_differences (fun i j h => hf (Nat.add_le_add_left h _)), Nat.add_zero,
        Nat.add_sub_cancel' hm]
      rfl

/-- The letters sent before a position increase with it. -/
theorem cutCount_monotone {M N : ℕ} (f : Fin M →o Fin N) : Monotone (cutCount f) :=
  fun _ _ => cutCount_mono f

/-- No letter is sent before the first position. -/
theorem cutCount_zero {M N : ℕ} (f : Fin M →o Fin N) : cutCount f 0 = 0 :=
  cutCount_eq f (Nat.zero_le _) fun _ => iff_of_false (Nat.not_lt_zero _) (Nat.not_lt_zero _)

/-- All letters are sent before the end. -/
theorem cutCount_self {M N : ℕ} (f : Fin M →o Fin N) : cutCount f N = M :=
  cutCount_eq f le_rfl fun x => iff_of_true x.isLt (f x).isLt

namespace MonadModulesCell

variable {a b : ℕ} (w : MonadModulesCell a b)

/-- The fibre sizes of the map of words between two rows over a segment. -/
def fibreSizes (i j : Fin (a + 1)) (hij : i ≤ j) (r s : Fin (b + 1)) (hrs : r ≤ s) : List ℕ :=
  differences (cutCount (w.map r s hrs i j hij)) (w.len s i j hij)

/-- There is one fibre for each letter of the later row. -/
theorem length_fibreSizes {i j : Fin (a + 1)} (hij : i ≤ j) {r s : Fin (b + 1)} (hrs : r ≤ s) :
    (w.fibreSizes i j hij r s hrs).length = w.len s i j hij :=
  length_differences _ _

/-- The fibres exhaust the letters of the earlier row. -/
theorem sum_fibreSizes {i j : Fin (a + 1)} (hij : i ≤ j) {r s : Fin (b + 1)} (hrs : r ≤ s) :
    (w.fibreSizes i j hij r s hrs).sum = w.len r i j hij := by
  rw [fibreSizes, sum_differences (cutCount_monotone _), cutCount_self, cutCount_zero,
    Nat.sub_zero]

/-- Over a segment of an identity there are no fibres. -/
theorem fibreSizes_refl (i : Fin (a + 1)) {r s : Fin (b + 1)} (hrs : r ≤ s) :
    w.fibreSizes i i le_rfl r s hrs = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_fibreSizes, w.len_self])

/-- The fibres of an identity have one letter each. -/
theorem fibreSizes_self {i j : Fin (a + 1)} (hij : i ≤ j) (r : Fin (b + 1)) :
    w.fibreSizes i j hij r r le_rfl = List.replicate (w.len r i j hij) 1 := by
  refine List.eq_replicate_iff.2 ⟨w.length_fibreSizes hij le_rfl, fun c hc => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
  rw [List.mem_range] at hk
  have e : ∀ c ≤ w.len r i j hij, cutCount (w.map r r le_rfl i j hij) c = c := fun c hc =>
    cutCount_eq _ hc fun x => by rw [w.map_refl]
  rw [e k (by omega), e (k + 1) (by omega), Nat.add_sub_cancel_left]

/-- Over two segments the lists of fibre sizes are appended. -/
theorem fibreSizes_append {i j k : Fin (a + 1)} (hij : i ≤ j) (hjk : j ≤ k) {r s : Fin (b + 1)}
    (hrs : r ≤ s) : w.fibreSizes i k (hij.trans hjk) r s hrs =
      w.fibreSizes i j hij r s hrs ++ w.fibreSizes j k hjk r s hrs := by
  have hn := w.len_add r _ _ _ hij hjk
  have hm := w.len_add s _ _ _ hij hjk
  have fst : ∀ (x : Fin (w.len r i k (hij.trans hjk))) (hx : (x : ℕ) < w.len r i j hij),
      (w.map r s hrs i k (hij.trans hjk) x : ℕ) = w.map r s hrs i j hij ⟨x, hx⟩ := fun x hx =>
    (w.map_fst r s hrs i j k hij hjk ⟨x, hx⟩ x rfl).symm
  have snd : ∀ (x : Fin (w.len r i k (hij.trans hjk))) (hx : w.len r i j hij ≤ x),
      (w.map r s hrs i k (hij.trans hjk) x : ℕ) = w.len s i j hij +
        w.map r s hrs j k hjk ⟨(x : ℕ) - w.len r i j hij, by have := x.isLt; omega⟩ :=
    fun x hx => by
      have e := w.map_snd r s hrs i j k hij hjk
        ⟨(x : ℕ) - w.len r i j hij, by have := x.isLt; omega⟩ x (by simp; omega)
      simpa using e
  refine (congrArg (differences _) hm.symm).trans ?_
  rw [differences_add]
  congr 1
  · refine differences_congr fun c hc => cutCount_eq _ ?_ fun x => ?_
    · exact (cutCount_le _ c).trans (by omega)
    · rcases Nat.lt_or_ge (x : ℕ) (w.len r i j hij) with hx | hx
      · rw [fst x hx]
        exact lt_cutCount_iff (w.map r s hrs i j hij) (x := ⟨x, hx⟩)
      · rw [snd x hx]
        have := cutCount_le (w.map r s hrs i j hij) c
        omega
  · refine (differences_congr fun c hc => ?_).trans (differences_const_add (w.len r i j hij) _ _)
    refine cutCount_eq _ ?_ fun x => ?_
    · have := cutCount_le (w.map r s hrs j k hjk) c
      omega
    · rcases Nat.lt_or_ge (x : ℕ) (w.len r i j hij) with hx | hx
      · rw [fst x hx]
        have := (w.map r s hrs i j hij ⟨x, hx⟩).isLt
        omega
      · rw [snd x hx]
        have e := lt_cutCount_iff (w.map r s hrs j k hjk) (c := c)
          (x := ⟨(x : ℕ) - w.len r i j hij, by have := x.isLt; omega⟩)
        simp only at e
        omega

/-- The fibre sizes of a composite are the sums of groups. -/
theorem exists_fibreSizes_groups {i j : Fin (a + 1)} (hij : i ≤ j) {r s t : Fin (b + 1)}
    (hrs : r ≤ s) (hst : s ≤ t) :
    ∃ L : List (List ℕ), L.flatten = w.fibreSizes i j hij r s hrs ∧
      L.map List.length = w.fibreSizes i j hij s t hst ∧
      L.map List.sum = w.fibreSizes i j hij r t (hrs.trans hst) := by
  obtain ⟨L, h₁, h₂, h₃⟩ := exists_differences_groups
    (cutCount_monotone (w.map r s hrs i j hij)) (cutCount_monotone (w.map s t hst i j hij))
    (cutCount_zero _) (w.len t i j hij)
  refine ⟨L, h₁.trans (by rw [cutCount_self]; rfl), h₂, h₃.trans ?_⟩
  refine differences_congr fun c _ => (cutCount_eq _ (cutCount_le _ _) fun x => ?_).symm
  rw [w.map_trans r s t hrs hst i j hij x]
  exact (lt_cutCount_iff _).trans (lt_cutCount_iff _)

/-- Over one step, objects, lengths and fibre sizes determine the grid. -/
theorem eq_of_fibreSizes {v v' : MonadModulesCell 1 1} (ho : v.obj = v'.obj)
    (hl : ∀ r, v.len r 0 1 (Fin.zero_le _) = v'.len r 0 1 (Fin.zero_le _))
    (hs : v.fibreSizes 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) =
      v'.fibreSizes 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _)) : v = v' := by
  refine ext_of_successive ho (fun r i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hl r) fun r i x y e => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : r = 0 := Subsingleton.elim _ _
  let f := v.map 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _)
  let f' := v'.map 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _)
  simp only [fibreSizes] at hs
  replace hs := hs.trans (congrArg (differences _) (hl 1).symm)
  have hc : ∀ c ≤ v.len 1 0 1 (Fin.zero_le _), cutCount f c = cutCount f' c := fun c hc => by
    induction c with
    | zero => rw [cutCount_zero, cutCount_zero]
    | succ c ih =>
      have := List.map_inj_left.1 hs c (List.mem_range.2 hc)
      have := ih (by omega)
      have := cutCount_mono f (Nat.le_succ c)
      have := cutCount_mono f' (Nat.le_succ c)
      simp only [f, f', Nat.succ_eq_add_one] at *
      omega
  have hx : (f x : ℕ) < v.len 1 0 1 (Fin.zero_le _) := (f x).isLt
  have hy : (f' y : ℕ) < v.len 1 0 1 (Fin.zero_le _) := (f' y).isLt.trans_eq (hl 1).symm
  have key : ∀ c ≤ v.len 1 0 1 (Fin.zero_le _), ((f x : ℕ) < c ↔ (f' y : ℕ) < c) := fun c hcl =>
    (lt_cutCount_iff f (x := x)).symm.trans
      (Iff.trans (by rw [hc c hcl, e]) (lt_cutCount_iff f' (x := y)))
  have h₁ := key _ (Nat.succ_le_of_lt hx)
  have h₂ := key _ (Nat.succ_le_of_lt hy)
  change (f x : ℕ) = f' y
  omega

end MonadModulesCell

end HigherFusion
