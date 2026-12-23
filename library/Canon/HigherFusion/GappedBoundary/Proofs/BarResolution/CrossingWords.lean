import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.GlueModules
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Order.Interval.Finset.Fin

/-!
# Crossing words

A cell of the walking monad with two modules that starts at `0` and ends at `2` is a chain of
words from `0` to `2`, that is of the bar index category, together with the positions of its
vertices in the last word: the cut of a word determines the cuts of all earlier ones. Conversely
a chain has a cell with one vertex at every position, and every crossing cell is a restriction
of the cell of its chain.

## Main definitions

* `HigherFusion.BarIndex.cutCell σ`: the cell of a chain with all positions as vertices.
* `HigherFusion.MonadModulesCell.crossingChain`: the chain of a crossing cell.

## Main results

* `HigherFusion.MonadModulesCell.crossingChain_restrict`
* `HigherFusion.MonadModulesCell.eq_cutCell_restrict`
-/

noncomputable section

namespace HigherFusion

open CategoryTheory Simplicial Opposite HigherCat

/-- The number of letters sent before a position. -/
def cutCount {M N : ℕ} (f : Fin M →o Fin N) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun x => (f x : ℕ) < c).card

theorem lt_cutCount_iff {M N : ℕ} (f : Fin M →o Fin N) {c : ℕ} {x : Fin M} :
    (x : ℕ) < cutCount f c ↔ (f x : ℕ) < c := by
  constructor
  · intro h
    by_contra hx
    have hsub : Finset.univ.filter (fun y => (f y : ℕ) < c) ⊆ Finset.Iio x := fun y hy => by
      rw [Finset.mem_filter] at hy
      exact Finset.mem_Iio.2 (lt_of_not_ge fun hyx =>
        hx (lt_of_le_of_lt (Fin.le_def.1 (f.monotone hyx)) hy.2))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    exact absurd h (not_lt.2 this)
  · intro h
    have hsub : Finset.Iic x ⊆ Finset.univ.filter (fun y => (f y : ℕ) < c) := fun y hy =>
      Finset.mem_filter.2 ⟨Finset.mem_univ y,
        lt_of_le_of_lt (Fin.le_def.1 (f.monotone (Finset.mem_Iic.1 hy))) h⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    exact this

theorem cutCount_le {M N : ℕ} (f : Fin M →o Fin N) (c : ℕ) : cutCount f c ≤ M :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin M)

theorem cutCount_eq {M N : ℕ} (f : Fin M →o Fin N) {c k : ℕ} (hk : k ≤ M)
    (h : ∀ x : Fin M, (x : ℕ) < k ↔ (f x : ℕ) < c) : cutCount f c = k := by
  refine le_antisymm ?_ ?_
  · by_contra hc
    have hkM : k < M := lt_of_lt_of_le (not_le.1 hc) (cutCount_le f c)
    exact lt_irrefl k ((h ⟨k, hkM⟩).2 ((lt_cutCount_iff f).1 (not_le.1 hc)))
  · by_contra hc
    have hcM : cutCount f c < M := lt_of_lt_of_le (not_le.1 hc) hk
    exact lt_irrefl _ ((lt_cutCount_iff f (x := ⟨_, hcM⟩)).2 ((h _).1 (not_le.1 hc)))

theorem cutCount_mono {M N : ℕ} (f : Fin M →o Fin N) {c c' : ℕ} (h : c ≤ c') :
    cutCount f c ≤ cutCount f c' :=
  Finset.card_le_card fun x hx => by
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans_le h⟩

namespace BarIndex

variable {b : ℕ} (σ : ComposableArrows BarIndex b)

/-- The letters of the last word of a chain. -/
abbrev lastLength : ℕ :=
  (σ.obj (Fin.last b)).n + 2

/-- The map of words of a chain between two rows. -/
abbrev rowMap (r s : Fin (b + 1)) (h : r ≤ s) :
    Fin ((σ.obj r).n + 2) →o Fin ((σ.obj s).n + 2) :=
  (σ.map (homOfLE h)).toOrderHom

theorem rowMap_trans (r s t : Fin (b + 1)) (h : r ≤ s) (h' : s ≤ t)
    (x : Fin ((σ.obj r).n + 2)) :
    rowMap σ r t (h.trans h') x = rowMap σ s t h' (rowMap σ r s h x) := by
  simp only [rowMap]
  rw [← homOfLE_comp h h', σ.map_comp]
  rfl

theorem rowMap_refl (r : Fin (b + 1)) (x : Fin ((σ.obj r).n + 2)) : rowMap σ r r le_rfl x = x := by
  simp only [rowMap, homOfLE_refl, σ.map_id]
  rfl

/-- The cut of the row `r` pulled back from the position `c` of the last row. -/
def pulledCut (r : Fin (b + 1)) (c : ℕ) : ℕ :=
  cutCount (rowMap σ r (Fin.last b) (Fin.le_last r)) c

theorem lt_pulledCut_iff {r s : Fin (b + 1)} (h : r ≤ s) {c : ℕ} (x : Fin ((σ.obj r).n + 2)) :
    (x : ℕ) < pulledCut σ r c ↔ (rowMap σ r s h x : ℕ) < pulledCut σ s c := by
  rw [pulledCut, pulledCut, lt_cutCount_iff, lt_cutCount_iff,
    ← rowMap_trans σ r s (Fin.last b) h]

theorem pulledCut_le (r : Fin (b + 1)) (c : ℕ) : pulledCut σ r c ≤ (σ.obj r).n + 2 :=
  cutCount_le _ c

theorem pulledCut_zero (r : Fin (b + 1)) : pulledCut σ r 0 = 0 :=
  cutCount_eq _ (Nat.zero_le _) fun _ => iff_of_false (Nat.not_lt_zero _) (Nat.not_lt_zero _)

theorem pulledCut_lastLength (r : Fin (b + 1)) :
    pulledCut σ r (lastLength σ) = (σ.obj r).n + 2 :=
  cutCount_eq _ le_rfl fun x => iff_of_true x.isLt (Fin.isLt _)

theorem pulledCut_last {c : ℕ} (h : c ≤ lastLength σ) : pulledCut σ (Fin.last b) c = c :=
  cutCount_eq _ h fun x => by rw [rowMap_refl]

theorem pulledCut_pos (r : Fin (b + 1)) {c : ℕ} (h : 0 < c) : 0 < pulledCut σ r c := by
  refine (lt_cutCount_iff _ (x := (0 : Fin ((σ.obj r).n + 2)))).2 ?_
  rw [(σ.map _).map_first]
  simpa using h

theorem pulledCut_lt (r : Fin (b + 1)) {c : ℕ} (h : c < lastLength σ) :
    pulledCut σ r c < (σ.obj r).n + 2 := by
  refine lt_of_le_of_ne (cutCount_le _ c) fun e => ?_
  have := (lt_cutCount_iff (rowMap σ r (Fin.last b) (Fin.le_last r)) (c := c)
    (x := Fin.last _)).1 (by rw [show cutCount _ c = (σ.obj r).n + 2 from e]; simp)
  rw [(σ.map _).map_last] at this
  simp only [Fin.val_last] at this
  simp only [lastLength] at h
  omega

/-- The objects of the cell of a chain: `0`, then `1` at every inner position, then `2`. -/
def cutObj (i : Fin (lastLength σ + 1)) : Fin 3 :=
  if (i : ℕ) = 0 then 0 else if (i : ℕ) = lastLength σ then 2 else 1

theorem cutObj_eq_zero {i : Fin (lastLength σ + 1)} : cutObj σ i = 0 ↔ (i : ℕ) = 0 := by
  unfold cutObj
  split_ifs with h h' <;> simp [h]

theorem cutObj_eq_two {i : Fin (lastLength σ + 1)} :
    cutObj σ i = 2 ↔ (i : ℕ) = lastLength σ := by
  unfold cutObj
  split_ifs with h h'
  · simp [h, lastLength]
  · simp [h']
  · simp [h']

theorem cutObj_ne_one {i : Fin (lastLength σ + 1)} (h : cutObj σ i ≠ 1) :
    (i : ℕ) = 0 ∨ (i : ℕ) = lastLength σ := by
  unfold cutObj at h
  split_ifs at h with h₁ h₂
  exacts [.inl h₁, .inr h₂, absurd rfl h]

theorem cutObj_monotone : Monotone (cutObj σ) := fun i j hij => by
  have hL : lastLength σ ≠ 0 := Nat.succ_ne_zero _
  have := Fin.le_def.1 hij
  have := i.isLt
  have := j.isLt
  unfold cutObj
  split_ifs <;> first | rfl | (exfalso; omega) | decide

/-- The letter of a row at a distance from the cut of a position. -/
abbrev cutLetter {r : Fin (b + 1)} {i j : ℕ}
    (x : Fin (pulledCut σ r j - pulledCut σ r i)) : Fin ((σ.obj r).n + 2) :=
  ⟨pulledCut σ r i + x, by
    have := pulledCut_le σ r j
    have := x.isLt
    omega⟩

/-- The maps of words of a chain between two cuts. -/
def cutMap {r s : Fin (b + 1)} (h : r ≤ s) (i j : ℕ) :
    Fin (pulledCut σ r j - pulledCut σ r i) →o Fin (pulledCut σ s j - pulledCut σ s i) where
  toFun x := ⟨(rowMap σ r s h (cutLetter σ x) : ℕ) - pulledCut σ s i, by
    have hx := x.isLt
    have h₁ := (lt_pulledCut_iff σ h (c := j) (cutLetter σ x)).1
      (show pulledCut σ r i + (x : ℕ) < _ by omega)
    have h₂ := (not_congr (lt_pulledCut_iff σ h (c := i) (cutLetter σ x))).1
      (show ¬ pulledCut σ r i + (x : ℕ) < _ by omega)
    omega⟩
  monotone' x y hxy := Fin.le_def.2 (Nat.sub_le_sub_right
    (Fin.le_def.1 ((rowMap σ r s h).monotone (Fin.le_def.2
      (Nat.add_le_add_left (Fin.le_def.1 hxy) _)))) _)

theorem cutMap_val {r s : Fin (b + 1)} (h : r ≤ s) {i j : ℕ}
    (x : Fin (pulledCut σ r j - pulledCut σ r i)) :
    (cutMap σ h i j x : ℕ) = (rowMap σ r s h (cutLetter σ x) : ℕ) - pulledCut σ s i :=
  rfl

theorem pulledCut_le_rowMap {r s : Fin (b + 1)} (h : r ≤ s) {i j : ℕ}
    (x : Fin (pulledCut σ r j - pulledCut σ r i)) :
    pulledCut σ s i ≤ rowMap σ r s h (cutLetter σ x) :=
  not_lt.1 ((not_congr (lt_pulledCut_iff σ h (c := i) (cutLetter σ x))).1
    (show ¬ pulledCut σ r i + (x : ℕ) < _ by omega))

/-- The cell of a chain with a vertex at every position of the last word. -/
def cutCell : MonadModulesCell (lastLength σ) b where
  obj := cutObj σ
  obj_monotone := cutObj_monotone σ
  len r i j _ := pulledCut σ r j - pulledCut σ r i
  map r s h i j hij := cutMap σ h i j
  len_add r i j k h h' := by
    have h₁ : pulledCut σ r i ≤ pulledCut σ r j := cutCount_mono _ (Fin.le_def.1 h)
    have h₂ : pulledCut σ r j ≤ pulledCut σ r k := cutCount_mono _ (Fin.le_def.1 h')
    omega
  map_refl r i j h x := Fin.ext (by simp [cutMap_val, cutLetter, rowMap_refl])
  map_trans r s t h h' i j hij x := Fin.ext (by
    rw [cutMap_val, cutMap_val, rowMap_trans σ r s t h h']
    have := pulledCut_le_rowMap σ h x
    congr 3
    refine Fin.ext ?_
    simp only [cutMap_val]
    omega)
  map_fst r s h i j k hij hjk x y e := by
    rw [cutMap_val, cutMap_val]
    congr 3
    exact Fin.ext (by simp only; omega)
  map_snd r s h i j k hij hjk x y e := by
    have h₁ : pulledCut σ r i ≤ pulledCut σ r j := cutCount_mono _ (Fin.le_def.1 hij)
    have h₂ : pulledCut σ s i ≤ pulledCut σ s j := cutCount_mono _ (Fin.le_def.1 hij)
    rw [cutMap_val, cutMap_val]
    have := pulledCut_le_rowMap σ h x
    rw [show cutLetter σ y = cutLetter σ x from Fin.ext (by simp only; omega)]
    omega
  first_pos r i j h hi hj := by
    rw [(cutObj_eq_zero σ).1 hi, pulledCut_zero, Nat.sub_zero]
    exact pulledCut_pos σ r (Nat.pos_of_ne_zero fun e => hj ((cutObj_eq_zero σ).2 e))
  map_first r s h i j hij x hi _ hx := by
    have hi' : (i : ℕ) = 0 := (cutObj_eq_zero σ).1 hi
    rw [cutMap_val, show cutLetter σ x = 0 from Fin.ext (by
      simp only [hx, hi', pulledCut_zero, Fin.val_zero]), (σ.map _).map_first]
    simp
  last_pos r i j h hi hj := by
    have hj' : (j : ℕ) = lastLength σ := (cutObj_eq_two σ).1 hj
    rw [hj', pulledCut_lastLength]
    have := pulledCut_lt σ r (c := i) (lt_of_le_of_ne ((Fin.le_def.1 h).trans_eq hj')
      fun e => hi ((cutObj_eq_two σ).2 e))
    omega
  map_last r s h i j hij x hi hj hx := by
    have hj' : (j : ℕ) = lastLength σ := (cutObj_eq_two σ).1 hj
    have hlt := pulledCut_lt σ s (c := i) (lt_of_le_of_ne ((Fin.le_def.1 hij).trans_eq hj')
      fun e => hi ((cutObj_eq_two σ).2 e))
    have hc := pulledCut_lt σ r (c := i) (lt_of_le_of_ne ((Fin.le_def.1 hij).trans_eq hj')
      fun e => hi ((cutObj_eq_two σ).2 e))
    rw [cutMap_val, show cutLetter σ x = Fin.last _ from Fin.ext (by
      simp only [hj', pulledCut_lastLength] at hx
      simp only [Fin.val_last]
      omega), (σ.map _).map_last]
    simp only [hj', pulledCut_lastLength, Fin.val_last]
    omega
  two_le r i j h hi hj := by
    rw [(cutObj_eq_zero σ).1 hi, (cutObj_eq_two σ).1 hj, pulledCut_zero, pulledCut_lastLength]
    omega
  len_idle r i j h hi e := by
    rcases cutObj_ne_one σ hi with hi' | hi'
    · have h₀ : cutObj σ j = 0 := e.symm.trans ((cutObj_eq_zero σ).2 hi')
      rw [hi', (cutObj_eq_zero σ).1 h₀, pulledCut_zero]
    · have h₂ : cutObj σ j = 2 := e.symm.trans ((cutObj_eq_two σ).2 hi')
      rw [hi', (cutObj_eq_two σ).1 h₂, Nat.sub_self]

/-- Chains are equal when their words and the values of their maps are. -/
theorem chain_ext {σ τ : ComposableArrows BarIndex b} (hn : ∀ r, (σ.obj r).n = (τ.obj r).n)
    (hm : ∀ (r s : Fin (b + 1)) (h : r ≤ s) (x : Fin ((σ.obj r).n + 2))
      (y : Fin ((τ.obj r).n + 2)),
      (x : ℕ) = y → (rowMap σ r s h x : ℕ) = rowMap τ r s h y) : σ = τ := by
  obtain ⟨o, m, _, _⟩ := σ
  obtain ⟨o', m', _, _⟩ := τ
  obtain rfl : o = o' := funext hn
  have : @m = @m' := by
    funext r s h
    refine BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
    exact hm r s (leOfHom h) x x rfl
  subst this
  rfl

end BarIndex

namespace MonadModulesCell

open BarIndex

variable {a b : ℕ} (w : MonadModulesCell a b) (h₀ : w.obj 0 = 0) (h₂ : w.obj (Fin.last a) = 2)

/-- The chain of words from `0` to `2` of a crossing cell. -/
def crossingChain : ComposableArrows BarIndex b where
  obj r := (w.len r 0 (Fin.last a) (Fin.zero_le _) - 2 :)
  map {r s} h :=
    let hr := Nat.sub_add_cancel (w.two_le r 0 (Fin.last a) (Fin.zero_le _) h₀ h₂)
    let hs := Nat.sub_add_cancel (w.two_le s 0 (Fin.last a) (Fin.zero_le _) h₀ h₂)
    { toOrderHom :=
        ⟨fun x => Fin.cast hs.symm
            (w.map r s (leOfHom h) 0 (Fin.last a) (Fin.zero_le _) (Fin.cast hr x)),
          fun _ _ hxy => (w.map r s (leOfHom h) 0 (Fin.last a) (Fin.zero_le _)).monotone hxy⟩
      map_first := Fin.ext (w.map_first r s _ 0 _ _ (Fin.cast hr 0) h₀
        (by rw [h₂]; decide) rfl)
      map_last := Fin.ext (Nat.succ.inj (Eq.trans
        (w.map_last r s _ 0 _ _ (Fin.cast hr (Fin.last _)) (by rw [h₀]; decide)
          h₂ hr) hs.symm)) }
  map_id r := BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun x => Fin.ext (by
    change (w.map r r _ 0 _ _ _ : ℕ) = x
    rw [w.map_refl]
    rfl)))
  map_comp {r s t} h h' := BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun x => Fin.ext (by
    change (w.map r t _ 0 _ _ _ : ℕ) = _
    rw [w.map_trans r s t (leOfHom h) (leOfHom h')]
    rfl)))

theorem crossingChain_n (r : Fin (b + 1)) :
    ((crossingChain w h₀ h₂).obj r).n + 2 = w.len r 0 (Fin.last a) (Fin.zero_le _) :=
  Nat.sub_add_cancel (w.two_le r 0 (Fin.last a) (Fin.zero_le _) h₀ h₂)

theorem crossingChain_rowMap {r s : Fin (b + 1)} (h : r ≤ s)
    (x : Fin (((crossingChain w h₀ h₂).obj r).n + 2))
    (y : Fin (w.len r 0 (Fin.last a) (Fin.zero_le _))) (e : (x : ℕ) = y) :
    (rowMap (crossingChain w h₀ h₂) r s h x : ℕ) =
      w.map r s h 0 (Fin.last a) (Fin.zero_le _) y :=
  congrArg (fun z => (w.map r s h 0 (Fin.last a) (Fin.zero_le _) z : ℕ)) (Fin.ext e)

variable {w} in
include h₀ h₂ in
/-- The words over a segment of a crossing cell from the ends at the module objects. -/
theorem len_ends {i j : Fin (a + 1)} (h : i ≤ j) (hi : w.obj i = 0) (hj : w.obj j = 2)
    (r : Fin (b + 1)) :
    w.len r i j h = w.len r 0 (Fin.last a) (Fin.zero_le _) ∧ w.len r 0 i (Fin.zero_le _) = 0 := by
  have e₁ := w.len_idle r 0 i (Fin.zero_le _) (by rw [h₀]; decide) (h₀.trans hi.symm)
  have e₂ := w.len_idle r j (Fin.last a) (Fin.le_last _) (by rw [hj]; decide)
    (hj.trans h₂.symm)
  have a₁ := w.len_add r 0 i j (Fin.zero_le _) h
  have a₂ := w.len_add r 0 j (Fin.last a) (Fin.zero_le _) (Fin.le_last _)
  exact ⟨by omega, e₁⟩

/-- A map of words on a segment, through the words of the whole string. -/
theorem map_whole {r s : Fin (b + 1)} (h : r ≤ s) {i j : Fin (a + 1)} (hij : i ≤ j)
    (x : Fin (w.len r i j hij)) (y : Fin (w.len r 0 (Fin.last a) (Fin.zero_le _)))
    (e : (y : ℕ) = w.len r 0 i (Fin.zero_le _) + x) :
    w.len s 0 i (Fin.zero_le _) + (w.map r s h i j hij x : ℕ) =
      w.map r s h 0 (Fin.last a) (Fin.zero_le _) y := by
  have a₁ := w.len_add r 0 i j (Fin.zero_le _) hij
  let z : Fin (w.len r 0 j (Fin.zero_le _)) := ⟨y, by have := x.isLt; omega⟩
  have h₁ := w.map_snd r s h 0 i j (Fin.zero_le _) hij x z (by simp [z, e])
  rw [← h₁]
  exact w.map_fst r s h 0 j (Fin.last a) (Fin.zero_le _) (Fin.le_last _) z y rfl

/-- The cuts of a crossing cell are pulled back from those of its last word. -/
theorem pulledCut_crossingChain (r : Fin (b + 1)) (i : Fin (a + 1)) :
    pulledCut (crossingChain w h₀ h₂) r (w.len (Fin.last b) 0 i (Fin.zero_le _)) =
      w.len r 0 i (Fin.zero_le _) := by
  have a₁ := w.len_add r 0 i (Fin.last a) (Fin.zero_le _) (Fin.le_last _)
  refine cutCount_eq _ (by rw [crossingChain_n]; omega) fun x => ?_
  have hn := crossingChain_n w h₀ h₂ r
  rw [crossingChain_rowMap w h₀ h₂ _ x (Fin.cast hn x) rfl]
  constructor
  · intro hx
    rw [← w.map_fst r (Fin.last b) _ 0 i (Fin.last a) (Fin.zero_le _) (Fin.le_last _)
      ⟨x, hx⟩ _ rfl]
    exact Fin.isLt _
  · intro hlt
    by_contra hx
    have := map_whole w (Fin.le_last r) (Fin.le_last i)
      ⟨(x : ℕ) - w.len r 0 i (Fin.zero_le _), by have := x.isLt; omega⟩ (Fin.cast hn x)
      (by simp only [Fin.val_cast]; omega)
    omega

variable {a' b' : ℕ}

/-- The chain of a restriction is the restricted chain. -/
theorem crossingChain_restrict (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (φ : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (h₀' : (w.restrict θ φ).obj 0 = 0) (h₂' : (w.restrict θ φ).obj (Fin.last a') = 2) :
    crossingChain (w.restrict θ φ) h₀' h₂' =
      (nerve BarIndex).map φ.op (crossingChain w h₀ h₂) := by
  have hle : θ.toOrderHom 0 ≤ θ.toOrderHom (Fin.last a') := θ.toOrderHom.monotone (Fin.zero_le _)
  have hl := fun r => len_ends h₀ h₂ hle h₀' h₂' r
  refine chain_ext (fun r => congrArg (· - 2) (hl (φ.toOrderHom r)).1) fun r s h x y e => ?_
  let x' := Fin.cast (crossingChain_n (w.restrict θ φ) h₀' h₂' r) x
  let y' := Fin.cast (crossingChain_n w h₀ h₂ (φ.toOrderHom r)) y
  have := map_whole w (φ.toOrderHom.monotone h) hle x' y'
    (by
      simp only [x', y', Fin.val_cast, e]
      rw [(hl (φ.toOrderHom r)).2]
      exact (zero_add _).symm)
  rw [(hl (φ.toOrderHom s)).2, zero_add] at this
  exact (crossingChain_rowMap _ h₀' h₂' h x x' rfl).trans
    (this.trans (crossingChain_rowMap w h₀ h₂ (φ.toOrderHom.monotone h) y y' rfl).symm)

/-- **A crossing cell is the restriction of the cell of a chain** which restricts to its chain
along a map keeping the last row, at the positions of its vertices in the last word. -/
theorem eq_cutCell_restrict {k : ℕ} (σ : ComposableArrows BarIndex k)
    (φ : (⦋b⦌ : SimplexCategory) ⟶ ⦋k⦌)
    (hφ : φ.toOrderHom (Fin.last b) = Fin.last k)
    (hσ : crossingChain w h₀ h₂ = (nerve BarIndex).map φ.op σ)
    (θ : (⦋a⦌ : SimplexCategory) ⟶ ⦋lastLength σ⦌)
    (hθ : ∀ i, ((θ.toOrderHom i : Fin (lastLength σ + 1)) : ℕ) =
      w.len (Fin.last b) 0 i (Fin.zero_le _)) :
    w = (cutCell σ).restrict θ φ := by
  have hn : ∀ r, (σ.obj (φ.toOrderHom r)).n + 2 = w.len r 0 (Fin.last a) (Fin.zero_le _) :=
    fun r => by
      have h := crossingChain_n w h₀ h₂ r
      rw [hσ] at h
      exact h
  have hrow : ∀ (r s : Fin (b + 1)) (h : r ≤ s) (x : Fin ((σ.obj (φ.toOrderHom r)).n + 2))
      (y : Fin (w.len r 0 (Fin.last a) (Fin.zero_le _))), (x : ℕ) = y →
      (rowMap σ _ _ (φ.toOrderHom.monotone h) x : ℕ) =
        w.map r s h 0 (Fin.last a) (Fin.zero_le _) y := fun r s h x y e => by
    have h₁ : ∀ τ, τ = crossingChain w h₀ h₂ → ∀ z : Fin ((τ.obj r).n + 2), (z : ℕ) = y →
        (rowMap τ r s h z : ℕ) = w.map r s h 0 (Fin.last a) (Fin.zero_le _) y := by
      rintro _ rfl z hz
      exact crossingChain_rowMap w h₀ h₂ h z y hz
    exact h₁ _ hσ.symm x e
  have hcut : ∀ r i, pulledCut σ (φ.toOrderHom r) (θ.toOrderHom i : Fin (lastLength σ + 1)) =
      w.len r 0 i (Fin.zero_le _) := fun r i => by
    rw [hθ i, ← pulledCut_crossingChain w h₀ h₂ r i]
    refine cutCount_eq _ ((cutCount_le _ _).trans_eq
      ((crossingChain_n w h₀ h₂ r).trans (hn r).symm)) fun x => ?_
    have key : ∀ (t : Fin (k + 1)) (ht : φ.toOrderHom r ≤ t), φ.toOrderHom (Fin.last b) = t →
        (rowMap σ (φ.toOrderHom r) t ht x : ℕ) =
          rowMap (crossingChain w h₀ h₂) r (Fin.last b) (Fin.le_last r)
            (Fin.cast ((hn r).trans (crossingChain_n w h₀ h₂ r).symm) x) := by
      rintro t ht rfl
      rw [hrow r (Fin.last b) (Fin.le_last r) x (Fin.cast (hn r) x) rfl]
      exact (crossingChain_rowMap w h₀ h₂ _ _ (Fin.cast (hn r) x) rfl).symm
    rw [key _ _ hφ, pulledCut, ← lt_cutCount_iff]
    rfl
  have hlen : ∀ r i j h, w.len r i j h =
      pulledCut σ (φ.toOrderHom r) (θ.toOrderHom j : Fin (lastLength σ + 1)) -
        pulledCut σ (φ.toOrderHom r) (θ.toOrderHom i : Fin (lastLength σ + 1)) := fun r i j h => by
    have := w.len_add r 0 i j (Fin.zero_le _) h
    rw [hcut r i, hcut r j]
    omega
  refine ext_of_val (funext fun i => ?_) (funext fun r => funext fun i => funext fun j =>
    funext fun h => hlen r i j h) fun r s h i j hij x y e => ?_
  · have hθi := hθ i
    have a₁ := w.len_add (Fin.last b) 0 i (Fin.last a) (Fin.zero_le _) (Fin.le_last _)
    have hL : lastLength σ = w.len (Fin.last b) 0 (Fin.last a) (Fin.zero_le _) := by
      rw [← hn (Fin.last b), hφ]
    change w.obj i = cutObj σ (θ.toOrderHom i)
    have hc : w.obj i = 0 ∨ w.obj i = 1 ∨ w.obj i = 2 := by
      generalize w.obj i = o
      fin_cases o <;> simp
    rcases hc with hi | hi | hi
    · rw [hi]
      refine ((cutObj_eq_zero σ).2 ?_).symm
      rw [hθi]
      exact w.len_idle _ 0 i _ (by rw [h₀]; decide) (h₀.trans hi.symm)
    · have hp := w.first_pos (Fin.last b) 0 i (Fin.zero_le _) h₀ (by rw [hi]; decide)
      have hq := w.last_pos (Fin.last b) i (Fin.last a) (Fin.le_last _) (by rw [hi]; decide) h₂
      rw [hi, cutObj, if_neg (by omega), if_neg (by omega)]
    · rw [hi]
      refine ((cutObj_eq_two σ).2 ?_).symm
      have := w.len_idle (Fin.last b) i (Fin.last a) (Fin.le_last _) (by rw [hi]; decide)
        (hi.trans h₂.symm)
      omega
  · let y₀ : Fin ((σ.obj (φ.toOrderHom r)).n + 2) :=
      ⟨pulledCut σ (φ.toOrderHom r) (θ.toOrderHom i : Fin (lastLength σ + 1)) + (y : ℕ), by
        have h₁ := x.isLt
        have := hlen r i j hij
        have := pulledCut_le σ (φ.toOrderHom r) (θ.toOrderHom j : Fin (lastLength σ + 1))
        omega⟩
    have hw := map_whole w h hij x (Fin.cast (hn r) y₀)
      (by simp only [y₀, Fin.val_cast, hcut r i, e])
    change (w.map r s h i j hij x : ℕ) = (rowMap σ _ _ (φ.toOrderHom.monotone h) y₀ : ℕ) -
      pulledCut σ (φ.toOrderHom s) (θ.toOrderHom i : Fin (lastLength σ + 1))
    rw [hrow r s h y₀ (Fin.cast (hn r) y₀) rfl, ← hw, hcut s i]
    omega

end MonadModulesCell

end HigherFusion
