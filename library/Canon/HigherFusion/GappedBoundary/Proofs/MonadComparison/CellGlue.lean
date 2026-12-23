import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.GlueModules

/-!
# Cells of the walking right module from their steps

A cell of the walking monad and right module is determined by its objects, the words over its
successive segments and the maps of these words between successive rows, and every compatible
family of such data occurs.

## Main definitions

* `HigherFusion.StepData a b`: the data over successive segments and rows.
* `HigherFusion.StepData.cell`: the cell of the data.

## Main results

* `HigherFusion.MonadModulesCell.ext_of_successive`: a cell is determined by the data.
-/

noncomputable section

namespace HigherFusion

/-- Data for a cell of the walking right module at successive segments and rows: objects, word
lengths, and maps of words given on the natural numbers. -/
structure StepData (a b : ℕ) where
  /-- The objects. -/
  obj : ℕ → Fin 3
  /-- The object `0` does not occur. -/
  obj_ne_zero : ∀ i ≤ a, obj i ≠ 0
  /-- The objects increase. -/
  obj_le : ∀ i < a, obj i ≤ obj (i + 1)
  /-- The length of the word over a segment in a row. -/
  len : ℕ → ℕ → ℕ
  /-- The map of words from a row to the next. -/
  map : ℕ → ℕ → ℕ → ℕ
  /-- The maps land in the next word. -/
  map_lt : ∀ i < a, ∀ r < b, ∀ x < len i r, map i r x < len i (r + 1)
  /-- The maps are monotone. -/
  map_mono : ∀ i < a, ∀ r < b, ∀ x y, x ≤ y → y < len i r → map i r x ≤ map i r y
  /-- A segment into the module object has a last letter. -/
  len_pos : ∀ i < a, ∀ r ≤ b, obj i = 1 → obj (i + 1) = 2 → 0 < len i r
  /-- The maps keep this letter last. -/
  map_last : ∀ i < a, ∀ r < b, obj i = 1 → obj (i + 1) = 2 →
    map i r (len i r - 1) + 1 = len i (r + 1)
  /-- There are only identities at the module object. -/
  len_idle : ∀ i < a, ∀ r ≤ b, obj i = 2 → len i r = 0

namespace StepData

variable {a b : ℕ} (S : StepData a b)

/-- The composite of `d` successive maps of a segment. -/
def chain (i r : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | d + 1, x => S.map i (r + d) (chain i r d x)

/-- The position of a vertex in the word of a row. -/
def cut (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => cut r j + S.len j r

/-- The composite maps on the word of the first `j` segments. -/
def glob (r d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x =>
    if x < S.cut r j then glob r d j x else S.cut (r + d) j + S.chain j r d (x - S.cut r j)

/-- The objects increase. -/
theorem obj_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ a) : S.obj i ≤ S.obj j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (S.obj_le j (by omega))

/-- Every object is `1` or `2`. -/
theorem obj_eq_one_or {i : ℕ} (hi : i ≤ a) : S.obj i = 1 ∨ S.obj i = 2 := by
  have := S.obj_ne_zero i hi
  revert this
  generalize S.obj i = o
  revert o
  decide

/-- After the module object every object is the module object. -/
theorem obj_eq_two {i j : ℕ} (hij : i ≤ j) (hj : j ≤ a) (h : S.obj i = 2) : S.obj j = 2 := by
  rcases S.obj_eq_one_or hj with h' | h'
  · exact absurd (h ▸ h' ▸ S.obj_mono hij hj) (by decide)
  · exact h'

/-- A composite of successive maps lands in the word of its last row. -/
theorem chain_lt {i r d x : ℕ} (hi : i < a) (hd : r + d ≤ b) (hx : x < S.len i r) :
    S.chain i r d x < S.len i (r + d) := by
  induction d with
  | zero => exact hx
  | succ d ih => exact S.map_lt i hi _ (by omega) _ (ih (by omega))

/-- A composite of successive maps is monotone. -/
theorem chain_mono {i r d x y : ℕ} (hi : i < a) (hd : r + d ≤ b) (hxy : x ≤ y)
    (hy : y < S.len i r) : S.chain i r d x ≤ S.chain i r d y := by
  induction d with
  | zero => exact hxy
  | succ d ih =>
    exact S.map_mono i hi _ (by omega) _ _ (ih (by omega)) (S.chain_lt hi (by omega) hy)

/-- Composites of successive maps compose. -/
theorem chain_add (i r d e x : ℕ) :
    S.chain i r (d + e) x = S.chain i (r + d) e (S.chain i r d x) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change S.map i (r + (d + e)) (S.chain i r (d + e) x) = S.map i (r + d + e) _
    rw [ih, Nat.add_assoc]

/-- A composite of successive maps keeps the marked letter last. -/
theorem chain_last {i r d : ℕ} (hi : i < a) (hd : r + d ≤ b) (h₁ : S.obj i = 1)
    (h₂ : S.obj (i + 1) = 2) : S.chain i r d (S.len i r - 1) + 1 = S.len i (r + d) := by
  induction d with
  | zero =>
    have := S.len_pos i hi r (by omega) h₁ h₂
    simp only [chain, Nat.add_zero]
    omega
  | succ d ih =>
    have e := ih (by omega)
    change S.map i (r + d) _ + 1 = _
    rw [show S.chain i r d (S.len i r - 1) = S.len i (r + d) - 1 by omega]
    exact S.map_last i hi _ (by omega) h₁ h₂

/-- The positions of the vertices increase. -/
theorem cut_mono (r : ℕ) {i j : ℕ} (hij : i ≤ j) : S.cut r i ≤ S.cut r j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (Nat.le_add_right _ _)

/-- The composite map of the first segments lands in their word. -/
theorem glob_lt {r d j x : ℕ} (hj : j ≤ a) (hd : r + d ≤ b) (hx : x < S.cut r j) :
    S.glob r d j x < S.cut (r + d) j := by
  induction j with
  | zero => exact absurd hx (Nat.not_lt_zero _)
  | succ j ih =>
    by_cases h : x < S.cut r j
    · rw [glob, if_pos h]
      exact (ih (by omega) h).trans_le (S.cut_mono _ (Nat.le_succ j))
    · rw [glob, if_neg h]
      exact Nat.add_lt_add_left (S.chain_lt (by omega) hd (by
        simp only [cut] at hx
        omega)) _

/-- The composite map on a first part does not depend on later segments. -/
theorem glob_eq {r d i j x : ℕ} (hij : i ≤ j) (hx : x < S.cut r i) :
    S.glob r d j x = S.glob r d i x := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih => rw [glob, if_pos (hx.trans_le (S.cut_mono r hij)), ih]

/-- On one segment the composite map is that of the segment, shifted. -/
theorem glob_block {r d i j y : ℕ} (hij : i < j) (hy : y < S.len i r) :
    S.glob r d j (S.cut r i + y) = S.cut (r + d) i + S.chain i r d y := by
  rw [S.glob_eq (Nat.succ_le_of_lt hij) (by simp only [cut]; omega), glob,
    if_neg (by omega), Nat.add_sub_cancel_left]

/-- A letter after a vertex goes after that vertex. -/
theorem le_glob {r d i j x : ℕ} (hj : j ≤ a) (hij : i ≤ j)
    (hi : S.cut r i ≤ x) (hx : x < S.cut r j) : S.cut (r + d) i ≤ S.glob r d j x := by
  induction j with
  | zero => exact absurd hx (Nat.not_lt_zero _)
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · by_cases h : x < S.cut r j
      · rw [glob, if_pos h]
        exact ih (by omega) (by omega) h
      · rw [glob, if_neg h]
        exact (S.cut_mono _ (Nat.le_of_lt_succ hlt)).trans (Nat.le_add_right _ _)
    · obtain rfl : i = j + 1 := by omega
      omega

/-- The composite map of the first segments is monotone. -/
theorem glob_mono {r d j x y : ℕ} (hj : j ≤ a) (hd : r + d ≤ b) (hxy : x ≤ y)
    (hy : y < S.cut r j) : S.glob r d j x ≤ S.glob r d j y := by
  induction j with
  | zero => exact absurd hy (Nat.not_lt_zero _)
  | succ j ih =>
    rw [glob, glob]
    split_ifs with h h'
    · exact ih (by omega) h'
    · exact (S.glob_lt (by omega) hd h).le.trans (Nat.le_add_right _ _)
    · omega
    · exact Nat.add_le_add_left (S.chain_mono (by omega) hd (by omega) (by
        simp only [cut] at hy
        omega)) _

/-- The composite of no maps is the identity. -/
theorem glob_zero (r j x : ℕ) : S.glob r 0 j x = x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [glob]
    split_ifs with h
    · exact ih
    · simp only [chain, Nat.add_zero]
      omega

/-- The composite maps of the first segments compose. -/
theorem glob_add {r d e j x : ℕ} (hj : j ≤ a) (hd : r + d ≤ b) (hx : x < S.cut r j) :
    S.glob r (d + e) j x = S.glob (r + d) e j (S.glob r d j x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : x < S.cut r j
    · rw [glob, if_pos h, ih (by omega) h, S.glob_eq (j := j + 1) (Nat.le_succ j) h,
        S.glob_eq (j := j + 1) (Nat.le_succ j) (S.glob_lt (by omega) hd h)]
    · have hlt : x - S.cut r j < S.len j r := by simp only [cut] at hx; omega
      have hx' : x = S.cut r j + (x - S.cut r j) := by omega
      rw [hx', S.glob_block (Nat.lt_succ_self j) hlt, S.glob_block (Nat.lt_succ_self j) hlt,
        S.glob_block (Nat.lt_succ_self j) (S.chain_lt (by omega) hd hlt), S.chain_add,
        Nat.add_assoc]

/-- No letters follow the module object. -/
theorem cut_eq_of_two {r i j : ℕ} (hij : i ≤ j) (hj : j ≤ a) (hr : r ≤ b) (h : S.obj i = 2) :
    S.cut r j = S.cut r i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [cut, ih (by omega), S.len_idle j (by omega) r hr (S.obj_eq_two hij (by omega) h),
      Nat.add_zero]

/-- A segment into the module object has a letter. -/
theorem cut_lt_of_crossing {r i j : ℕ} (hij : i ≤ j) (hj : j ≤ a) (hr : r ≤ b)
    (h₁ : S.obj i = 1) (h₂ : S.obj j = 2) : S.cut r i < S.cut r j := by
  induction j, hij using Nat.le_induction with
  | base => exact absurd (h₁.symm.trans h₂) (by decide)
  | succ j hij ih =>
    rcases S.obj_eq_one_or (i := j) (by omega) with h | h
    · have := S.len_pos j (by omega) r hr h h₂
      have := S.cut_mono r hij
      simp only [cut]
      omega
    · exact (ih (by omega) h).trans_le (S.cut_mono r (Nat.le_succ j))

/-- The composite map keeps the marked letter last. -/
theorem glob_last {r d i j : ℕ} (hij : i ≤ j) (hj : j ≤ a) (hd : r + d ≤ b)
    (h₁ : S.obj i = 1) (h₂ : S.obj j = 2) :
    S.glob r d j (S.cut r j - 1) + 1 = S.cut (r + d) j := by
  induction j, hij using Nat.le_induction with
  | base => exact absurd (h₁.symm.trans h₂) (by decide)
  | succ j hij ih =>
    rcases S.obj_eq_one_or (i := j) (by omega) with h | h
    · have hp := S.len_pos j (by omega) r (by omega) h h₂
      have e := S.chain_last (r := r) (d := d) (by omega : j < a) hd h h₂
      simp only [cut]
      rw [show S.cut r j + S.len j r - 1 = S.cut r j + (S.len j r - 1) by omega,
        S.glob_block (Nat.lt_succ_self j) (by omega)]
      omega
    · have e := ih (by omega) h
      have hp := S.cut_lt_of_crossing (r := r) hij (by omega) (by omega) h₁ h
      rw [S.cut_eq_of_two (i := j) (Nat.le_succ j) hj (by omega) h,
        S.cut_eq_of_two (i := j) (Nat.le_succ j) hj hd h,
        S.glob_eq (Nat.le_succ j) (by omega)]
      exact e

/-- The letter of a row at a distance from a vertex. -/
theorem glob_letter {r s i j : ℕ} (hrs : r ≤ s) (hs : s ≤ b) (hij : i ≤ j) (hj : j ≤ a) {x : ℕ}
    (hx : x < S.cut r j - S.cut r i) :
    S.cut s i ≤ S.glob r (s - r) j (S.cut r i + x) ∧
      S.glob r (s - r) j (S.cut r i + x) < S.cut s j := by
  have e : r + (s - r) = s := by omega
  have h₁ := S.le_glob (r := r) (d := s - r) (x := S.cut r i + x) hj hij (by omega) (by omega)
  have h₂ := S.glob_lt (r := r) (d := s - r) (x := S.cut r i + x) hj (by omega) (by omega)
  rw [e] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The cell of the data. -/
def cell : MonadModulesCell a b where
  obj i := S.obj i
  obj_monotone i j h := S.obj_mono h (Nat.le_of_lt_succ j.isLt)
  len r i j _ := S.cut r j - S.cut r i
  map r s h i j h' :=
    ⟨fun x => ⟨S.glob r (s - r) j (S.cut r i + x) - S.cut s i, by
      have := S.glob_letter h (Nat.le_of_lt_succ s.isLt) h' (Nat.le_of_lt_succ j.isLt) x.isLt
      omega⟩,
    fun x y hxy => Fin.le_def.2 (Nat.sub_le_sub_right (S.glob_mono (Nat.le_of_lt_succ j.isLt)
      (by have := Fin.le_def.1 h; omega)
      (Nat.add_le_add_left (Fin.le_def.1 hxy) _) (by have := y.isLt; omega)) _)⟩
  len_add r i j k h h' := by
    have := S.cut_mono r (Fin.le_def.1 h)
    have := S.cut_mono r (Fin.le_def.1 h')
    omega
  map_refl r i j h x := Fin.ext (by
    change S.glob _ ((r : ℕ) - r) _ _ - _ = _
    rw [Nat.sub_self, glob_zero, Nat.add_sub_cancel_left])
  map_trans r s t h h' i j hij x := Fin.ext (by
    have hl := S.glob_letter h (Nat.le_of_lt_succ s.isLt) hij (Nat.le_of_lt_succ j.isLt) x.isLt
    have hr := Fin.le_def.1 h
    have hs := Fin.le_def.1 h'
    change S.glob r ((t : ℕ) - r) j (S.cut r i + x) - S.cut t i =
      S.glob s ((t : ℕ) - s) j (S.cut s i +
        (S.glob r ((s : ℕ) - r) j (S.cut r i + x) - S.cut s i)) - S.cut t i
    rw [Nat.add_sub_cancel' hl.1, show (t : ℕ) - r = ((s : ℕ) - r) + (t - s) by omega,
      S.glob_add (Nat.le_of_lt_succ j.isLt) (by omega) (by have := x.isLt; omega)]
    rw [show (r : ℕ) + (s - r) = s by omega])
  map_fst r s h i j k hij hjk x y e := by
    change S.glob r _ j (S.cut r i + x) - S.cut s i = S.glob r _ k (S.cut r i + y) - S.cut s i
    rw [← e, S.glob_eq (Fin.le_def.1 hjk) (by have := x.isLt; omega)]
  map_snd r s h i j k hij hjk x y e := by
    have hl := S.glob_letter h (Nat.le_of_lt_succ s.isLt) hjk (Nat.le_of_lt_succ k.isLt) x.isLt
    have h₁ := S.cut_mono r (Fin.le_def.1 hij)
    have h₂ := S.cut_mono s (Fin.le_def.1 hij)
    change S.glob r _ k (S.cut r i + y) - S.cut s i = S.cut s j - S.cut s i +
      (S.glob r _ k (S.cut r j + x) - S.cut s j)
    rw [show S.cut r i + y = S.cut r j + x by omega]
    omega
  first_pos r i j h hi := absurd hi (S.obj_ne_zero i (Nat.le_of_lt_succ i.isLt))
  map_first r s h i j hij x hi := absurd hi (S.obj_ne_zero i (Nat.le_of_lt_succ i.isLt))
  last_pos r i j h hi hj := by
    have h1 := (S.obj_eq_one_or (Nat.le_of_lt_succ i.isLt)).resolve_right hi
    exact Nat.sub_pos_of_lt
      (S.cut_lt_of_crossing h (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ r.isLt) h1 hj)
  map_last r s h i j hij x hi hj hx := by
    have hja := Nat.le_of_lt_succ j.isLt
    have h1 := (S.obj_eq_one_or (Nat.le_of_lt_succ i.isLt)).resolve_right hi
    have hl := S.glob_letter h (Nat.le_of_lt_succ s.isLt) hij hja x.isLt
    have hr := Fin.le_def.1 h
    have e := S.glob_last (r := r) (d := (s : ℕ) - r) hij hja (by omega) h1 hj
    rw [show (r : ℕ) + (s - r) = s by omega] at e
    change S.glob r _ j (S.cut r i + x) - S.cut s i + 1 = S.cut s j - S.cut s i
    rw [show S.cut r i + (x : ℕ) = S.cut r j - 1 by omega] at hl ⊢
    omega
  two_le r i j h hi := absurd hi (S.obj_ne_zero i (Nat.le_of_lt_succ i.isLt))
  len_idle r i j h hi _ := by
    have h2 := (S.obj_eq_one_or (Nat.le_of_lt_succ i.isLt)).resolve_left hi
    simp [S.cut_eq_of_two (Fin.le_def.1 h) (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ r.isLt) h2]

/-- The words of the cell over a segment. -/
theorem cell_len (r : Fin (b + 1)) (i : Fin a) (h : i.castSucc ≤ i.succ) :
    S.cell.len r i.castSucc i.succ h = S.len i r := by
  change S.cut r (i + 1 : ℕ) - S.cut r i = _
  simp only [cut]
  omega

/-- The maps of the cell over a segment between successive rows. -/
theorem cell_map (r : Fin b) (i : Fin a) (h : r.castSucc ≤ r.succ) (h' : i.castSucc ≤ i.succ)
    (x : Fin (S.cell.len r.castSucc i.castSucc i.succ h')) :
    (S.cell.map r.castSucc r.succ h i.castSucc i.succ h' x : ℕ) = S.map i r x := by
  have hx : (x : ℕ) < S.len i r := x.isLt.trans_eq (S.cell_len _ i h')
  change S.glob r ((r + 1 : ℕ) - r) (i + 1) (S.cut r i + x) - S.cut (r + 1) i = _
  rw [Nat.add_sub_cancel_left, S.glob_block (Nat.lt_succ_self i) hx, Nat.add_sub_cancel_left]
  rfl

end StepData

namespace MonadModulesCell

variable {a b : ℕ}

/-- **A cell is determined by its successive segments and rows.** -/
theorem ext_of_successive {w w' : MonadModulesCell a b} (ho : w.obj = w'.obj)
    (hl : ∀ r (i : Fin a), w.len r i.castSucc i.succ (Fin.castSucc_le_succ i) =
      w'.len r i.castSucc i.succ (Fin.castSucc_le_succ i))
    (hm : ∀ (r : Fin b) (i : Fin a)
      (x : Fin (w.len r.castSucc i.castSucc i.succ (Fin.castSucc_le_succ i)))
      (y : Fin (w'.len r.castSucc i.castSucc i.succ (Fin.castSucc_le_succ i))), (x : ℕ) = y →
      (w.map r.castSucc r.succ (Fin.castSucc_le_succ r) i.castSucc i.succ
          (Fin.castSucc_le_succ i) x : ℕ) =
        w'.map r.castSucc r.succ (Fin.castSucc_le_succ r) i.castSucc i.succ
          (Fin.castSucc_le_succ i) y) :
    w = w' := by
  have hl' : ∀ r i j (h : i ≤ j), w.len r i j h = w'.len r i j h := by
    intro r i j
    induction j using Fin.induction with
    | zero =>
      intro h
      obtain rfl : i = 0 := le_antisymm h (Fin.zero_le _)
      rw [w.len_self, w'.len_self]
    | succ j ih =>
      intro h
      rcases eq_or_lt_of_le h with rfl | hlt
      · rw [w.len_self, w'.len_self]
      · have hi : i ≤ j.castSucc := Fin.le_castSucc_iff.2 hlt
        rw [← w.len_add r _ _ _ hi (Fin.castSucc_le_succ j),
          ← w'.len_add r _ _ _ hi (Fin.castSucc_le_succ j), ih hi, hl]
  have hm' : ∀ (i : Fin a) r s (h : r ≤ s)
      (x : Fin (w.len r i.castSucc i.succ (Fin.castSucc_le_succ i)))
      (y : Fin (w'.len r i.castSucc i.succ (Fin.castSucc_le_succ i))), (x : ℕ) = y →
      (w.map r s h i.castSucc i.succ (Fin.castSucc_le_succ i) x : ℕ) =
        w'.map r s h i.castSucc i.succ (Fin.castSucc_le_succ i) y := by
    intro i r s
    induction s using Fin.induction with
    | zero =>
      intro h x y e
      obtain rfl : r = 0 := le_antisymm h (Fin.zero_le _)
      rw [w.map_refl, w'.map_refl, e]
    | succ s ih =>
      intro h x y e
      rcases eq_or_lt_of_le h with rfl | hlt
      · rw [w.map_refl, w'.map_refl, e]
      · have hr : r ≤ s.castSucc := Fin.le_castSucc_iff.2 hlt
        rw [w.map_trans r s.castSucc s.succ hr (Fin.castSucc_le_succ s),
          w'.map_trans r s.castSucc s.succ hr (Fin.castSucc_le_succ s)]
        exact hm _ i _ _ (ih hr x y e)
  refine ext_of_val ho (by funext r i j h; exact hl' r i j h) fun r s h i j h' x y e => ?_
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := le_antisymm h' (Fin.zero_le _)
    exact absurd (x.isLt.trans_eq (w.len_self r _)) (Nat.not_lt_zero _)
  | succ j ih =>
    rcases eq_or_lt_of_le h' with rfl | hlt
    · exact absurd (x.isLt.trans_eq (w.len_self r _)) (Nat.not_lt_zero _)
    · have hi : i ≤ j.castSucc := Fin.le_castSucc_iff.2 hlt
      have l₁ := w.len_add r _ _ _ hi (Fin.castSucc_le_succ j)
      have l₂ := w'.len_add r _ _ _ hi (Fin.castSucc_le_succ j)
      have el := hl' r i j.castSucc hi
      have es := hl' s i j.castSucc hi
      by_cases hx : (x : ℕ) < w.len r i j.castSucc hi
      · rw [← w.map_fst r s h i j.castSucc j.succ hi (Fin.castSucc_le_succ j) ⟨x, hx⟩ x rfl,
          ← w'.map_fst r s h i j.castSucc j.succ hi (Fin.castSucc_le_succ j) ⟨y, by omega⟩ y rfl]
        exact ih hi _ _ e
      · have hx' := x.isLt
        have hy' := y.isLt
        let x' : Fin (w.len r j.castSucc j.succ (Fin.castSucc_le_succ j)) :=
          ⟨(x : ℕ) - w.len r i j.castSucc hi, by omega⟩
        let y' : Fin (w'.len r j.castSucc j.succ (Fin.castSucc_le_succ j)) :=
          ⟨(y : ℕ) - w'.len r i j.castSucc hi, by omega⟩
        have e₁ := w.map_snd r s h i j.castSucc j.succ hi (Fin.castSucc_le_succ j) x' x
          (by simp [x']; omega)
        have e₂ := w'.map_snd r s h i j.castSucc j.succ hi (Fin.castSucc_le_succ j) y' y
          (by simp [y']; omega)
        rw [e₁, e₂, es, hm' j r s h x' y' (by simp only [x', y']; omega)]

end MonadModulesCell

end HigherFusion
