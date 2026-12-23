import Canon.Lemmas.Fishburn.Matrices
import Mathlib.Data.List.Sort

/-!
# Regular linearised chord diagrams and Fishburn matrices

A perfect matching of `0, …, 2 n - 1` is regular when no two nested chords have neighbouring
left ends or neighbouring right ends. Its left ends fall into maximal runs, each followed by a
run of right ends, and the matrix that counts the chords between the runs is a Fishburn matrix
which determines the matching. With the count of these matrices this bounds the number of
regular matchings by a constant times `n! √n (6 / π ^ 2) ^ n`.

* `Fishburn.IsRegularMatching`: the regular matchings.
* `Fishburn.exists_card_regularMatchings_le`: the bound.
-/

namespace Fishburn

open Finset

variable {n : ℕ}

/-- A fixed-point-free involution of the points `0, …, 2 n - 1` in which no two nested chords
have neighbouring left ends or neighbouring right ends. -/
def IsRegularMatching (f : Fin (2 * n) → Fin (2 * n)) : Prop :=
  Function.Involutive f ∧ (∀ i, f i ≠ i) ∧ ∀ i j, j.val = i.val + 1 →
    ¬(i < f i ∧ j < f j ∧ f j < f i) ∧ ¬(f i < i ∧ f j < j ∧ f j < f i)

/-- Whether the point `x` is a left end. -/
def isOpener (f : Fin (2 * n) → Fin (2 * n)) (x : ℕ) : Bool :=
  if h : x < 2 * n then decide (⟨x, h⟩ < f ⟨x, h⟩) else false

/-- The index of the run of the point `x`: the number of right ends before it that are followed
by a left end. -/
def runIndex (f : Fin (2 * n) → Fin (2 * n)) : ℕ → ℕ
  | 0 => 0
  | x + 1 => runIndex f x + if !isOpener f x && isOpener f (x + 1) then 1 else 0

/-- The place of a point in the order of its run, its kind and the run of its partner. -/
def sortKey (f : Fin (2 * n) → Fin (2 * n)) (i : Fin (2 * n)) : ℕ :=
  (2 * runIndex f i + if isOpener f i then 0 else 1) * (2 * n + 1) + runIndex f (f i)

/-- The left ends. -/
def openers (f : Fin (2 * n) → Fin (2 * n)) : Finset (Fin (2 * n)) :=
  univ.filter fun i => i < f i

/-- The chords, counted by the runs of their ends. -/
noncomputable def runCode (f : Fin (2 * n) → Fin (2 * n)) : ℕ × ℕ →₀ ℕ :=
  ∑ i ∈ openers f, Finsupp.single (runIndex f i, runIndex f (f i)) 1

/-- The index of the run does not decrease. -/
theorem runIndex_mono (f : Fin (2 * n) → Fin (2 * n)) : Monotone (runIndex f) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

/-- The index of the run of a point is at most its place. -/
theorem runIndex_le_self (f : Fin (2 * n) → Fin (2 * n)) : ∀ x, runIndex f x ≤ x
  | 0 => le_rfl
  | x + 1 => by
    have := runIndex_le_self f x
    simp only [runIndex]
    split_ifs <;> omega

/-- The index of the run rises by at most one, exactly from a right end to a left end. -/
theorem runIndex_succ_cases (f : Fin (2 * n) → Fin (2 * n)) (x : ℕ) :
    (runIndex f (x + 1) = runIndex f x + 1 ∧ isOpener f x = false ∧ isOpener f (x + 1) = true) ∨
      (runIndex f (x + 1) = runIndex f x ∧ (isOpener f x = true ∨ isOpener f (x + 1) = false)) := by
  simp only [runIndex]
  cases isOpener f x <;> cases isOpener f (x + 1) <;> simp

/-- Whether a point is a left end. -/
theorem isOpener_val (f : Fin (2 * n) → Fin (2 * n)) (i : Fin (2 * n)) :
    isOpener f i = decide (i < f i) :=
  dif_pos i.isLt

/-- The data of a key are read off from it. -/
theorem sortKey_eq_iff {f g : Fin (2 * n) → Fin (2 * n)} {i j : Fin (2 * n)} :
    sortKey f i = sortKey g j ↔ runIndex f i = runIndex g j ∧ isOpener f i = isOpener g j ∧
      runIndex f (f i) = runIndex g (g j) := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => by simp only [sortKey, h1, h2, h3]⟩
  have hb : runIndex f (f i) < 2 * n + 1 :=
    (runIndex_le_self f _).trans_lt (Nat.lt_succ_of_le (f i).isLt.le)
  have hb' : runIndex g (g j) < 2 * n + 1 :=
    (runIndex_le_self g _).trans_lt (Nat.lt_succ_of_le (g j).isLt.le)
  have h3 := congrArg (· % (2 * n + 1)) h
  have h4 := congrArg (· / (2 * n + 1)) h
  simp only [sortKey, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb']
    at h3
  simp only [sortKey, add_comm _ (runIndex f (f i)), add_comm _ (runIndex g (g j)),
    Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hb',
    zero_add] at h4
  refine ⟨?_, ?_, h3⟩ <;> cases hi : isOpener f i <;> cases hj : isOpener g j <;>
    simp_all <;> omega

variable {f g : Fin (2 * n) → Fin (2 * n)}

/-- A left end is followed by a left end with a later partner, a right end by a right end with a
later partner. -/
theorem IsRegularMatching.apply_lt (hf : IsRegularMatching f) {i j : Fin (2 * n)}
    (hij : j.val = i.val + 1) (h : isOpener f i = isOpener f j) : f i < f j := by
  rw [isOpener_val, isOpener_val, decide_eq_decide] at h
  have hne : f i ≠ f j := fun he => by
    have := congrArg Fin.val (hf.1.injective he)
    omega
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact h'
  · by_cases ho : i < f i
    · exact absurd ⟨ho, h.1 ho, h'⟩ (hf.2.2 i j hij).1
    · have hj : ¬j < f j := fun hh => ho (h.2 hh)
      exact absurd ⟨lt_of_le_of_ne (not_lt.1 ho) (hf.2.1 i),
        lt_of_le_of_ne (not_lt.1 hj) (hf.2.1 j), h'⟩ (hf.2.2 i j hij).2

/-- The keys increase along the points. -/
theorem IsRegularMatching.sortKey_mono (hf : IsRegularMatching f) : Monotone (sortKey f) := by
  intro i j hij
  obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by have := Fin.le_def.1 hij; omega⟩
  clear hij
  induction d generalizing j with
  | zero => rw [Fin.ext (show j.val = i.val by omega)]
  | succ d ih =>
    set j' : Fin (2 * n) := ⟨i.val + d, by omega⟩ with hj'
    refine (ih (j := j') rfl).trans ?_
    have hb : runIndex f (f j') < 2 * n + 1 :=
      (runIndex_le_self f _).trans_lt (Nat.lt_succ_of_le (f j').isLt.le)
    have hstep : j.val = j'.val + 1 := by rw [hj']; simp only; omega
    have hr := runIndex_succ_cases f j'.val
    rw [← hstep] at hr
    by_cases he : isOpener f j' = isOpener f j
    · have h1 : runIndex f j.val = runIndex f j'.val := by
        rcases hr with ⟨-, h2, h3⟩ | ⟨h2, -⟩
        · rw [he, h3] at h2
          cases h2
        · exact h2
      simp only [sortKey, h1, he]
      exact Nat.add_le_add_left (runIndex_mono f (Fin.le_def.1 (hf.apply_lt hstep he).le)) _
    · simp only [sortKey]
      refine le_trans ?_ (Nat.le_add_right _ _)
      have hlt : (2 * runIndex f j'.val + if isOpener f j' then 0 else 1) + 1 ≤
          2 * runIndex f j.val + if isOpener f j then 0 else 1 := by
        rcases hr with ⟨h2, h3, h4⟩ | ⟨h2, h3⟩
        · rw [h3, h4, h2]
          simp
          omega
        · rw [h2]
          cases hi : isOpener f j'.val <;> cases hj : isOpener f j.val <;> simp_all
      refine le_trans ?_ (Nat.mul_le_mul_right _ hlt)
      simp only [Nat.add_mul, one_mul]
      omega

/-- On the points with one key the partners increase. -/
theorem IsRegularMatching.apply_lt_of_sortKey_eq (hf : IsRegularMatching f) {i j : Fin (2 * n)}
    (hij : i < j) (h : sortKey f i = sortKey f j) : f i < f j := by
  obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + (d + 1) :=
    ⟨j.val - i.val - 1, by have := Fin.lt_def.1 hij; omega⟩
  clear hij
  induction d generalizing j with
  | zero => exact hf.apply_lt hd (sortKey_eq_iff.1 h).2.1
  | succ d ih =>
    set j' : Fin (2 * n) := ⟨i.val + (d + 1), by omega⟩ with hj'
    have hj'v : j'.val = i.val + (d + 1) := rfl
    have h' : sortKey f i = sortKey f j' := le_antisymm
      (hf.sortKey_mono (Fin.le_def.2 (by omega)))
      ((hf.sortKey_mono (Fin.le_def.2 (by omega : j'.val ≤ j.val))).trans h.ge)
    exact (ih h' rfl).trans (hf.apply_lt (by omega) (sortKey_eq_iff.1 (h'.symm.trans h)).2.1)

/-- The right ends are the partners of the left ends. -/
theorem IsRegularMatching.compl_openers (hf : IsRegularMatching f) :
    (univ \ openers f) = (openers f).image f := by
  ext i
  simp only [mem_sdiff, mem_univ, true_and, openers, mem_filter, mem_image, not_lt]
  constructor
  · intro hi
    exact ⟨f i, by rw [hf.1]; exact lt_of_le_of_ne hi (hf.2.1 i), hf.1 i⟩
  · rintro ⟨a, ha, rfl⟩
    rw [hf.1]
    exact ha.le

/-- The key of a point whose run, kind and partner's run are given. -/
def keyOf (n : ℕ) (a : ℕ) (b : ℕ) (c : ℕ) : ℕ := (2 * a + b) * (2 * n + 1) + c

/-- The keys of all points are read off from the code. -/
theorem IsRegularMatching.map_sortKey (hf : IsRegularMatching f) :
    (univ : Finset (Fin (2 * n))).val.map (sortKey f) =
      ((runCode f).toMultiset.map fun p => keyOf n p.1 0 p.2) +
        (runCode f).toMultiset.map fun p => keyOf n p.2 1 p.1 := by
  have hcode : (runCode f).toMultiset =
      (openers f).val.map fun i : Fin (2 * n) => (runIndex f i, runIndex f (f i)) := by
    rw [runCode, map_sum]
    simp only [Finsupp.toMultiset_single, one_smul]
    rw [Finset.sum_eq_multiset_sum]
    exact ((Multiset.bind_singleton _ _).symm.trans (by rw [Multiset.bind, Multiset.join])).symm
  rw [hcode, Multiset.map_map, Multiset.map_map]
  have hsplit : (univ : Finset (Fin (2 * n))).val =
      (openers f).val + ((openers f).image f).val := by
    rw [← hf.compl_openers, ← disjUnion_val _ _ disjoint_sdiff, disjUnion_eq_union,
      union_sdiff_of_subset (subset_univ _)]
  rw [hsplit, Multiset.map_add, image_val_of_injOn hf.1.injective.injOn, Multiset.map_map]
  congr 1
  · refine Multiset.map_congr rfl fun i hi => ?_
    have : i < f i := (mem_filter.1 (show i ∈ openers f from hi)).2
    simp [sortKey, keyOf, isOpener_val, this]
  · refine Multiset.map_congr rfl fun i hi => ?_
    have : i < f i := (mem_filter.1 (show i ∈ openers f from hi)).2
    simp [sortKey, keyOf, isOpener_val, hf.1 i, this.not_gt]

/-- The code determines a regular matching. -/
theorem IsRegularMatching.eq_of_runCode_eq (hf : IsRegularMatching f) (hg : IsRegularMatching g)
    (h : runCode f = runCode g) : f = g := by
  have hk : sortKey f = sortKey g := by
    refine List.ofFn_injective (List.Perm.eq_of_pairwise (le := (· ≤ ·))
      (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) ?_ ?_ ?_)
    · exact List.pairwise_ofFn.2 fun _ _ hij => hf.sortKey_mono hij.le
    · exact List.pairwise_ofFn.2 fun _ _ hij => hg.sortKey_mono hij.le
    · rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← Fin.univ_val_map, hf.map_sortKey,
        hg.map_sortKey, h]
  have hlab : ∀ i : Fin (2 * n), runIndex f i = runIndex g i ∧ isOpener f i = isOpener g i ∧
      runIndex f (f i) = runIndex g (g i) := fun i => sortKey_eq_iff.1 (congrFun hk i)
  funext i
  set S := univ.filter fun j => sortKey f j = sortKey f i
  set T := univ.filter fun j => sortKey f j = sortKey f (f i)
  have himage : ∀ {h : Fin (2 * n) → Fin (2 * n)}, IsRegularMatching h → sortKey h = sortKey f →
      (h i ∈ T) ∧ T.filter (· < h i) = (S.filter (· < i)).image h := by
    intro h hh hkey
    have hm : ∀ j, j ∈ S ↔ h j ∈ T := by
      intro j
      simp only [S, T, mem_filter, mem_univ, true_and]
      rw [← hkey, sortKey_eq_iff]
      have e1 := sortKey_eq_iff.1 (congrFun hkey (h i))
      have e2 := sortKey_eq_iff.1 (congrFun hkey i)
      have e3 : sortKey h (f i) = sortKey h (h i) := by
        rw [hkey]
        refine sortKey_eq_iff.2 ?_
        rw [hf.1] at *
        refine ⟨?_, ?_, ?_⟩
        · rw [← e2.2.2, e1.1]
        · rw [← e1.2.1, isOpener_val, isOpener_val, hh.1, hf.1, decide_eq_decide]
          have h2 := e2.2.1
          rw [isOpener_val, isOpener_val, decide_eq_decide] at h2
          constructor
          · intro h5
            refine lt_of_le_of_ne (not_lt.1 fun h6 => ?_) (hh.2.1 i)
            exact lt_asymm h5 (h2.1 h6)
          · intro h5
            refine lt_of_le_of_ne (not_lt.1 fun h6 => ?_) (hf.2.1 i)
            exact lt_asymm h5 (h2.2 h6)
        · rw [← e2.1]
          have h7 := e1.2.2
          rw [hh.1] at h7
          omega
      rw [e3, sortKey_eq_iff, hh.1, hh.1, isOpener_val, isOpener_val, isOpener_val, isOpener_val,
        hh.1, hh.1, decide_eq_decide, decide_eq_decide]
      have hj := hh.2.1 j
      have hi := hh.2.1 i
      constructor
      · rintro ⟨a, b, c⟩
        refine ⟨c, ⟨fun h5 => ?_, fun h5 => ?_⟩, a⟩
        · exact lt_of_le_of_ne (not_lt.1 fun h6 => lt_asymm h5 (b.2 h6)) hi
        · exact lt_of_le_of_ne (not_lt.1 fun h6 => lt_asymm h5 (b.1 h6)) hj
      · rintro ⟨c, b, a⟩
        refine ⟨a, ⟨fun h5 => ?_, fun h5 => ?_⟩, c⟩
        · exact lt_of_le_of_ne (not_lt.1 fun h6 => lt_asymm h5 (b.2 h6)) hi.symm
        · exact lt_of_le_of_ne (not_lt.1 fun h6 => lt_asymm h5 (b.1 h6)) hj.symm
    have hmono : ∀ a b, a ∈ S → b ∈ S → a < b → h a < h b := by
      intro a b ha hb hab
      refine hh.apply_lt_of_sortKey_eq hab ?_
      simp only [S, mem_filter, mem_univ, true_and] at ha hb
      rw [hkey, ha, hb]
    have hi : i ∈ S := by simp [S]
    refine ⟨(hm i).1 hi, ?_⟩
    ext t
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨ht, hlt⟩
      refine ⟨h t, ⟨(hm _).2 (by rwa [hh.1]), ?_⟩, hh.1 t⟩
      rcases lt_trichotomy (h t) i with h' | h' | h'
      · exact h'
      · rw [← h', hh.1] at hlt
        exact absurd hlt (lt_irrefl _)
      · have := hmono i (h t) hi ((hm _).2 (by rwa [hh.1])) h'
        rw [hh.1] at this
        exact absurd hlt (lt_asymm this)
    · rintro ⟨s, ⟨hs, hsi⟩, rfl⟩
      exact ⟨(hm s).1 hs, hmono s i hs hi hsi⟩
  obtain ⟨hfT, hfF⟩ := himage hf rfl
  obtain ⟨hgT, hgF⟩ := himage hg hk.symm
  have hc : (T.filter (· < f i)).card = (T.filter (· < g i)).card := by
    rw [hfF, hgF, card_image_of_injective _ hf.1.injective,
      card_image_of_injective _ hg.1.injective]
  rcases lt_trichotomy (f i) (g i) with h' | h' | h'
  · refine absurd hc (ne_of_lt (card_lt_card ?_))
    exact (ssubset_iff_of_subset (monotone_filter_right _ fun _ _ hx => lt_trans hx h')).2
      ⟨f i, mem_filter.2 ⟨hfT, h'⟩, by simp⟩
  · exact h'
  · refine absurd hc (ne_of_gt (card_lt_card ?_))
    exact (ssubset_iff_of_subset (monotone_filter_right _ fun _ _ hx => lt_trans hx h')).2
      ⟨g i, mem_filter.2 ⟨hgT, h'⟩, by simp⟩

/-- The code of a regular matching is a Fishburn matrix. -/
theorem IsRegularMatching.runCode_mem (hf : IsRegularMatching f) (hn : 0 < n) :
    ∃ k ∈ range (n + 1), ∃ M ∈ fishburnMatrices k n,
      Finsupp.mapDomain (fun p : Fin k × Fin k => (p.1.val, p.2.val)) M = runCode f := by
  set K := runIndex f (2 * n - 1)
  have hcard : (openers f).card = n := by
    have h1 : (univ \ openers f).card = (openers f).card := by
      rw [hf.compl_openers, card_image_of_injective _ hf.1.injective]
    have h2 : (univ \ openers f).card + (openers f).card = 2 * n := by
      rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have hfirst : isOpener f 0 = true := by
    have h := hf.2.1 ⟨0, by omega⟩
    rw [show (0 : ℕ) = (⟨0, by omega⟩ : Fin (2 * n)).val from rfl, isOpener_val]
    simp only [decide_eq_true_eq, Fin.lt_def]
    have h' := Fin.val_ne_of_ne h
    simp only at h'
    omega
  have hlast : isOpener f (2 * n - 1) = false := by
    rw [show 2 * n - 1 = (⟨2 * n - 1, by omega⟩ : Fin (2 * n)).val from rfl, isOpener_val]
    simp only [decide_eq_false_iff_not, Fin.lt_def]
    have := (f ⟨2 * n - 1, by omega⟩).isLt
    omega
  have hends : ∀ a ≤ K, (∃ i ∈ openers f, runIndex f (i : Fin (2 * n)).val = a) ∧
      ∃ i ∈ openers f, runIndex f (f i).val = a := by
    intro a ha
    have hop : ∀ x (hx : x < 2 * n), isOpener f x = true → (⟨x, hx⟩ : Fin (2 * n)) ∈ openers f := by
      intro x hx h
      rw [show x = (⟨x, hx⟩ : Fin (2 * n)).val from rfl, isOpener_val] at h
      simpa [openers] using h
    constructor
    · have hex : ∃ x, a ≤ runIndex f x := ⟨_, ha⟩
      have hx1 := Nat.find_spec hex
      have hx2 : Nat.find hex ≤ 2 * n - 1 := Nat.find_min' hex ha
      rcases hx : Nat.find hex with _ | y
      · rw [hx] at hx1
        exact ⟨⟨0, by omega⟩, hop 0 (by omega) hfirst, by simp [runIndex] at hx1 ⊢; omega⟩
      · rw [hx] at hx1 hx2
        have hlt : runIndex f y < a := not_le.1 (Nat.find_min hex (by omega))
        rcases runIndex_succ_cases f y with ⟨h1, -, h3⟩ | ⟨h1, -⟩
        · exact ⟨⟨y + 1, by omega⟩, hop _ (by omega) h3, by simp only; omega⟩
        · omega
    · have hclose : ∃ x, x < 2 * n ∧ isOpener f x = false ∧ runIndex f x = a := by
        rcases Nat.lt_or_ge a K with h | h
        · have hex : ∃ x, a < runIndex f x := ⟨_, h⟩
          have hx1 := Nat.find_spec hex
          have hx2 : Nat.find hex ≤ 2 * n - 1 := Nat.find_min' hex h
          rcases hx : Nat.find hex with _ | y
          · rw [hx] at hx1
            simp [runIndex] at hx1
          · rw [hx] at hx1 hx2
            have hle : runIndex f y ≤ a := not_lt.1 (Nat.find_min hex (by omega))
            rcases runIndex_succ_cases f y with ⟨h1, h2, -⟩ | ⟨h1, -⟩
            · exact ⟨y, by omega, h2, by omega⟩
            · omega
        · exact ⟨2 * n - 1, by omega, hlast, le_antisymm h ha⟩
      obtain ⟨x, hx, hxo, rfl⟩ := hclose
      have hm : (⟨x, hx⟩ : Fin (2 * n)) ∈ univ \ openers f := by
        rw [show x = (⟨x, hx⟩ : Fin (2 * n)).val from rfl, isOpener_val] at hxo
        simpa [openers] using hxo
      rw [hf.compl_openers, mem_image] at hm
      obtain ⟨i, hi, hie⟩ := hm
      exact ⟨i, hi, by rw [hie]⟩
  have hKn : K + 1 ≤ n := by
    have hc : (Finset.range (K + 1)).card ≤
        ((openers f).image fun i : Fin (2 * n) => runIndex f i).card := by
      refine card_le_card fun a ha => ?_
      obtain ⟨i, hi, hia⟩ := (hends a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))).1
      exact mem_image.2 ⟨i, hi, hia⟩
    rw [card_range] at hc
    exact hc.trans (card_image_le.trans hcard.le)
  have hle : ∀ i : Fin (2 * n), runIndex f i < K + 1 := fun i =>
    Nat.lt_succ_of_le (runIndex_mono f (by have := i.isLt; omega))
  refine ⟨K + 1, Finset.mem_range.2 (by omega), ∑ i ∈ openers f,
    Finsupp.single (⟨_, hle i⟩, ⟨_, hle (f i)⟩) 1, ?_, ?_⟩
  · rw [fishburnMatrices, mem_filter, mem_finsuppAntidiag]
    refine ⟨⟨?_, ?_⟩, fun a => ?_, fun b => ?_⟩
    · simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [sum_comm]
      refine ((sum_congr rfl fun i hi => ?_).trans
        (Finset.card_eq_sum_ones (openers f)).symm).trans hcard
      rw [sum_eq_single_of_mem (⟨_, hle i⟩, ⟨_, hle (f i)⟩)]
      · simp
      · simp only [upperCells, mem_filter, mem_univ, true_and, Fin.le_def]
        exact runIndex_mono f (Fin.le_def.1 (mem_filter.1 hi).2.le)
      · intro p _ hp
        simp [Finsupp.single_eq_of_ne hp]
    · intro p hp
      obtain ⟨i, hi, hip⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hp)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hip)]
      simp only [upperCells, mem_filter, mem_univ, true_and, Fin.le_def]
      exact runIndex_mono f (Fin.le_def.1 (mem_filter.1 hi).2.le)
    · obtain ⟨i, hi, hia⟩ := (hends a.val (Nat.lt_succ_iff.1 a.isLt)).1
      refine ⟨⟨_, hle (f i)⟩, ?_⟩
      rw [Finsupp.finsetSum_apply]
      intro h0
      have := (sum_eq_zero_iff.1 h0) i hi
      rw [show a = ⟨_, hle i⟩ from Fin.ext hia.symm, Finsupp.single_eq_same] at this
      exact one_ne_zero this
    · obtain ⟨i, hi, hib⟩ := (hends b.val (Nat.lt_succ_iff.1 b.isLt)).2
      refine ⟨⟨_, hle i⟩, ?_⟩
      rw [Finsupp.finsetSum_apply]
      intro h0
      have := (sum_eq_zero_iff.1 h0) i hi
      rw [show b = ⟨_, hle (f i)⟩ from Fin.ext hib.symm, Finsupp.single_eq_same] at this
      exact one_ne_zero this
  · rw [Finsupp.mapDomain_finsetSum, runCode]
    exact sum_congr rfl fun i _ => Finsupp.mapDomain_single

open Classical in
/-- **The number of regular linearised chord diagrams** of degree `n` is at most
`C n! √n (6 / π ^ 2) ^ n`. -/
theorem exists_card_regularMatchings_le : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ((univ.filter (IsRegularMatching (n := n))).card : ℝ) ≤
      C * n.factorial * Real.sqrt n * (6 / Real.pi ^ 2) ^ n := by
  obtain ⟨C, hC, hb⟩ := exists_coeff_sum_fishburnProd_le
  refine ⟨C, hC, fun n hn => le_trans ?_ (hb n hn)⟩
  rw [← sum_card_fishburnMatrices, Int.cast_natCast, Nat.cast_le]
  calc (univ.filter (IsRegularMatching (n := n))).card
      = ((univ.filter (IsRegularMatching (n := n))).image runCode).card :=
        (card_image_of_injOn fun a ha b hb h =>
          (mem_filter.1 ha).2.eq_of_runCode_eq (mem_filter.1 hb).2 h).symm
    _ ≤ ((range (n + 1)).biUnion fun k => (fishburnMatrices k n).image
          (Finsupp.mapDomain fun p : Fin k × Fin k => (p.1.val, p.2.val))).card := by
        refine card_le_card fun c hc => ?_
        obtain ⟨f, hf, rfl⟩ := mem_image.1 hc
        obtain ⟨k, hk, M, hM, hMc⟩ := (mem_filter.1 hf).2.runCode_mem hn
        exact mem_biUnion.2 ⟨k, hk, mem_image.2 ⟨M, hM, hMc⟩⟩
    _ ≤ _ := card_biUnion_le.trans (sum_le_sum fun k _ => card_image_le)

end Fishburn
