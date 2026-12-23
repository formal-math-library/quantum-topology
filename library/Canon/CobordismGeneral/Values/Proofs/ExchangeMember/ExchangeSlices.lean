import Canon.CobordismGeneral.Generation.Proofs.Exports.ExchangeModels
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.VertexSlices

/-!
# The slices of the exchange slide to two objects

On a choice of vertices of the grid of the exchange with one vertex across the first direction,
the values avoid the window strictly: they are above it at the left end and at the second cut,
below it at the right end and at the first cut.  So each slice slides to one of two models over a
point, with the values `1` and `-1` and the strip of the last time on the other side of zero.

## Main definitions

* `CobordismGeneral.Exchange.exchangeAbove`: the side of a vertex.
* `CobordismGeneral.Exchange.exchangeWindow`: the window on that side.
* `CobordismGeneral.Exchange.exchangeObjectGrid`: the intervals of the two objects.

## Main results

* `CobordismGeneral.Exchange.exchangeSlice_side`: the values.
* `CobordismGeneral.Exchange.isSlidable_exchangeSlice`, `isSlidable_exchangeVertex`: the slides.
* `CobordismGeneral.Exchange.isPlanarModel_exchangeObject`: the models of the objects.
-/

open CategoryTheory Simplicial Set Canon Canon.Bordism CobordismLow
open CobordismGeneral.Generation CobordismGeneral.Sites CobordismGeneral.Sites.ExchangePlane

noncomputable section

namespace CobordismGeneral.Exchange

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {k k' k'' : Fin (j + 3) → ℕ} {σ : C(P, ℝ)}
  {hσ : ∀ p, |σ p| ≤ 1}

/-- Whether the values at a vertex across the first direction lie above the window. -/
def exchangeAbove (n : ℕ) : Bool :=
  n == 0 || n == 2

open Classical in
/-- The window on one side: it starts at the lowest strip of the last time that is used, or ends
at the highest. -/
def exchangeWindow (above : Bool) (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1)) : ℝ × ℝ :=
  if above then
    (-(1 / 10000), if ∀ y, (θ (Fin.last (j + 2)) y : ℕ) = 0 then -(1 / 20000) else 1 / 10000)
  else
    (if ∀ y, 1 ≤ (θ (Fin.last (j + 2)) y : ℕ) then 1 / 20000 else -(1 / 10000), 1 / 10000)

/-- A cut which may be used on a choice of vertices may be used on a part of it. -/
theorem isCutAt_comp {s : ℝ} {n : ℕ} {θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1)}
    (h : IsCutAt s n θ) (φ : ∀ r, Fin (k'' r + 1) →o Fin (k' r + 1)) :
    IsCutAt s n fun r ↦ (θ r).comp (φ r) := by
  rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl fun _ ↦ h _
  · exact Or.inr (Or.inl ⟨h₁, fun _ ↦ h₂ _⟩)
  · refine Or.inr (Or.inr ⟨h₁, ?_⟩)
    rcases h₂ with h₂ | h₂ | ⟨h₂, h₃⟩
    · exact Or.inl fun _ ↦ h₂ _
    · exact Or.inr (Or.inl fun _ ↦ h₂ _)
    · exact Or.inr (Or.inr ⟨fun _ ↦ h₂ _,
        h₃.imp (fun h ↦ ⟨h.1, fun _ ↦ h.2 _⟩) fun h ↦ ⟨h.1, fun _ ↦ h.2 _⟩⟩)

variable (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1))

/-- The strips of the last time lie in the windows. -/
theorem exchangeWindow_strips (above : Bool) (y : Fin (k' (Fin.last (j + 2)) + 1)) :
    ((exchangeWindow above θ).1 ≤ lastStrips.lo (θ (Fin.last (j + 2)) y) ∧
      lastStrips.hi (θ (Fin.last (j + 2)) y) ≤ (exchangeWindow above θ).2) ∧
    (exchangeWindow above θ).1 ≤ lastStrips.lo (if above then 0 else 1) ∧
      lastStrips.hi (if above then 0 else 1) ≤ (exchangeWindow above θ).2 := by
  obtain ⟨h₁, h₂, -, h₄, h₅⟩ := lastStrips_bounds (θ (Fin.last (j + 2)) y : ℕ)
  obtain ⟨e₁, -, -, -, e₅⟩ := lastStrips_bounds 0
  obtain ⟨-, f₂, -, f₄, -⟩ := lastStrips_bounds 1
  have f := f₄ le_rfl
  have e := e₅ rfl
  cases above <;> simp only [exchangeWindow, Bool.false_eq_true, if_false, if_true]
  · split_ifs with h
    · exact ⟨⟨h₄ (h y), h₂⟩, f, f₂⟩
    · exact ⟨⟨h₁, h₂⟩, le_trans (by norm_num) f, f₂⟩
  · split_ifs with h
    · exact ⟨⟨h₁, h₅ (h y)⟩, e₁, e⟩
    · exact ⟨⟨h₁, h₂⟩, e₁, e.trans (by norm_num)⟩

/-- The windows lie near zero. -/
theorem exchangeWindow_bounds (above : Bool) :
    -(1 / 10000) ≤ (exchangeWindow above θ).1 ∧ (exchangeWindow above θ).2 ≤ 1 / 10000 := by
  cases above <;> simp only [exchangeWindow, Bool.false_eq_true, if_false, if_true] <;>
    split_ifs <;> norm_num

/-- The ends lie at distance at least `7 / 2`. -/
theorem exchangeGrid_ends {y : Fin (k (planeDir j 0).castSucc + 1)} (p : P) :
    ((y : ℕ) = 0 → (exchangeGrid k σ hσ).hi _ y p ≤ -(7 / 2)) ∧
      (3 ≤ (y : ℕ) → 7 / 2 ≤ (exchangeGrid k σ hσ).lo _ y p) := by
  constructor <;> intro h <;>
    simp only [exchangeGrid, stripGrid, ContinuousMap.coe_mk, directionStrips_planeDir_zero,
      leftCuts, rightCuts, Strips.four]
  · simp only [h]
    norm_num
    linarith
  · simp only [min_eq_right h]
    norm_num
    linarith

/-- A point in the strip of one of the two middle cuts lies in the interval of that cut. -/
theorem exchangeGrid_middle {n : ℕ} {p : P} {y : Fin (k (planeDir j 0).castSucc + 1)}
    (hy0 : (y : ℕ) = n) (hmem : n ∈ Icc 1 2) {z : Coord 2}
    (h0 : z 0 ∈ Ioo ((exchangeGrid k σ hσ).lo (planeDir j 0).castSucc y p)
      ((exchangeGrid k σ hσ).hi (planeDir j 0).castSucc y p)) :
    n = 1 ∧ z 0 ∈ Icc ((1 - σ p) / 2 * (-(7 / 16)) + (1 + σ p) / 2 * (-(1 / 1024)))
        ((1 - σ p) / 2 * (-(13 / 32)) + (1 + σ p) / 2 * (1 / 1024)) ∨
      n = 2 ∧ z 0 ∈ Icc ((1 - σ p) / 2 * (-(1 / 1024)) + (1 + σ p) / 2 * (13 / 32))
        ((1 - σ p) / 2 * (1 / 1024) + (1 + σ p) / 2 * (7 / 16)) := by
  rcases mem_exchangeGrid_first (hσ := hσ) (x := z 0) ⟨h0.1.le, h0.2.le⟩ with h | h | h
  · exfalso
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hσ p)
    simp only [exchangeGrid, stripGrid, ContinuousMap.coe_mk, directionStrips_planeDir_zero,
      leftCuts, rightCuts, Strips.four, hy0] at h0
    rcases hmem.1.eq_or_lt with rfl | hlt
    · norm_num at h0
      rcases le_abs.1 h with h | h <;> nlinarith [h0.1, h0.2]
    · obtain rfl : n = 2 := le_antisymm hmem.2 hlt
      norm_num at h0
      rcases le_abs.1 h with h | h <;> nlinarith [h0.1, h0.2]
  · exact Or.inl ⟨hy0.symm.trans h.1, h.2⟩
  · exact Or.inr ⟨hy0.symm.trans h.1, h.2⟩

/-- **The side of the values at a vertex.** -/
theorem exchangeSlice_side {n : ℕ} (hn : ∀ y, (θ (planeDir j 0).castSucc y : ℕ) = n)
    (hcut : n ∈ Icc 1 2 → ∀ p, IsCutAt (σ p) n θ) (p : P) {z : Coord 2}
    (hz : z ∈ planeSpan ((exchangeGrid k σ hσ).reindex θ) p) :
    if exchangeAbove n then (exchangeWindow true θ).2 < exchangeProfile σ (z, p)
    else exchangeProfile σ (z, p) < (exchangeWindow false θ).1 := by
  obtain ⟨-, -, -, hspan⟩ := exchangeFace_bounds (σ := σ) (hσ := hσ) θ
  obtain ⟨hz₀, hz₁⟩ := hspan p z hz
  obtain ⟨hle1, hge1, hle2, hge2, hge3⟩ := exchangeFace_second θ hz
  have hb := (abs_le.1 hz₁).2
  have hup := (exchangeWindow_bounds θ true).2
  have hlow := (exchangeWindow_bounds θ false).1
  have h0 := hz 0
  simp only [MovingGrid.reindex] at h0
  change if exchangeAbove n then _ < sheared (σ p) (z 0) (z 1) else sheared (σ p) (z 0) (z 1) < _
  have hy0 : ((θ (planeDir j 0).castSucc 0 : Fin _) : ℕ) = n := hn 0
  have hlast : θ (planeDir j 0).castSucc (Fin.last _) = θ (planeDir j 0).castSucc 0 :=
    Fin.ext ((hn _).trans hy0.symm)
  rw [hlast] at h0
  rcases (show n = 0 ∨ n ∈ Icc 1 2 ∨ 3 ≤ n by simp; omega) with rfl | hmem | h3
  · rw [if_pos (show exchangeAbove 0 = true from rfl)]
    linarith [one_le_sheared_of_le (hσ p) hz₁
      (show z 0 ≤ -(7 / 2) by linarith [h0.2, (exchangeGrid_ends (σ := σ) (hσ := hσ) p).1 hy0])]
  swap
  · simp only [exchangeAbove, show (n == 0) = false by simp; omega,
      show (n == 2) = false by simp; omega, Bool.or_self, Bool.false_eq_true, if_false]
    linarith [sheared_le_neg_one_of_le (hσ p) hz₁ (show 7 / 2 ≤ z 0 by
      linarith [h0.1, (exchangeGrid_ends (σ := σ) (hσ := hσ) (y := θ _ 0) p).2 (hy0 ▸ h3)])]
  have hx := exchangeGrid_middle hy0 hmem h0
  rcases hcut hmem p with h3 | ⟨hs, h1⟩ | ⟨hs, hrest⟩
  · obtain ⟨hneg, hpos⟩ := sheared_moving (a := z 0) (hσ p) ⟨hge3 h3, hb⟩
    rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> simp only [exchangeAbove]
    · have := hneg hx
      norm_num at hlow this ⊢
      linarith
    · exact lt_of_le_of_lt hup (hpos hx)
  · rcases hs with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rcases hx with ⟨h', hx⟩ | ⟨h', hx⟩ <;>
      (try omega) <;> rw [e] at hx ⊢ <;> simp only [exchangeAbove]
    · exact lt_of_le_of_lt hup (lt_sheared_right ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (by linarith [hge1 h1]) hb)
    · have h := lt_sheared_right (a := -z 0) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (by linarith [hge1 h1]) hb
      rw [show sheared (-1) (z 0) (z 1) = -sheared 1 (-z 0) (z 1) by
        simpa using sheared_neg_neg 1 (-z 0) (z 1)]
      norm_num at hlow ⊢
      linarith
  -- the cut at the origin
  have hcentre : |z 0| ≤ 1 / 1024 := by
    rw [abs_le]
    rcases hs with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rcases hx with ⟨h', hx⟩ | ⟨h', hx⟩ <;>
      (try omega) <;> rw [e] at hx <;> constructor <;> linarith [hx.1, hx.2]
  have key : ∀ a : ℝ, (|a| : ℝ) ≤ 1 / 1024 → sheared 1 a (z 1) < -1 / 10000 ∨
      sheared 1 a (z 1) ≤ 1 / 25000 ∧
        ((σ p = 1 ∧ ∀ y, 1 ≤ (θ (Fin.last (j + 2)) y : ℕ)) ∨
          σ p = -1 ∧ ∀ y, (θ (Fin.last (j + 2)) y : ℕ) = 0) := fun a ha ↦ by
    rcases hrest with h' | h' | ⟨hmid, hF⟩
    · exact Or.inl (sheared_centre_lt ha (le_abs.2 (Or.inr (by linarith [hle1 h']))) hz₁)
    · exact Or.inl (sheared_centre_lt ha (le_abs.2 (Or.inl (hge2 h'))) hz₁)
    · exact Or.inr ⟨sheared_centre_le ha
        (abs_le.2 ⟨hge1 fun y ↦ (hmid y).1, hle2 fun y ↦ (hmid y).2⟩), hF⟩
  rcases hs with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rw [e] at key ⊢ <;> simp only [exchangeAbove]
  · rcases key _ hcentre with h | ⟨h, ⟨-, hF⟩ | ⟨hne, -⟩⟩
    · norm_num at hlow ⊢
      linarith
    · simp only [exchangeWindow, Bool.false_eq_true, if_false, if_pos hF]
      norm_num
      linarith
    · norm_num at hne
  · rw [show sheared (-1) (z 0) (z 1) = -sheared 1 (-z 0) (z 1) by
      simpa using sheared_neg_neg 1 (-z 0) (z 1)]
    rcases key (-z 0) (by rwa [abs_neg]) with h | ⟨h, ⟨hne, -⟩ | ⟨-, hF⟩⟩
    · norm_num at hup ⊢
      linarith
    · norm_num at hne
    · simp only [exchangeWindow, if_true, if_pos hF]
      norm_num
      linarith

/-! ### The two objects -/

/-- The vertices of an object: the first strips, and in the last direction the one off its side. -/
def exchangeObjectVertex (j : ℕ) (above : Bool) (r : Fin (j + 3)) :
    Fin (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌ r + 1) →o Fin (1 + 1) where
  toFun x := if (r : ℕ) < j then ⟨min (x : ℕ) 1, by omega⟩
    else if (r : ℕ) = j + 2 ∧ above = false then 1 else 0
  monotone' x x' h := by
    split_ifs
    exacts [Fin.le_def.2 (min_le_min_right 1 h), le_rfl, le_rfl]

/-- **The intervals of the objects of the exchange.** -/
def exchangeObjectGrid (j : ℕ) (above : Bool) :
    MovingGrid PUnit.{1} (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌) :=
  (exchangeGrid (fun _ ↦ 1) (ContinuousMap.const PUnit.{1} (0 : ℝ)) fun _ ↦ by simp).reindex
    (exchangeObjectVertex j above)

/-- Faces of levels keep the vertices of the lower directions. -/
theorem val_levelFace_of_lt {a a' b b' e e' : SimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b)
    (h : e' ⟶ e) : ∀ {j : ℕ} {r : Fin (j + 3)}, (r : ℕ) < j →
      ∀ x : Fin (levelLens j a' b' e' r + 1),
      (levelFace j f g h r x : ℕ) = x := fun {j} ↦ by
  induction j with
  | zero => exact fun h ↦ absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro r hr x
    cases r using Fin.cases with
    | zero => rfl
    | succ r => exact ih (by simpa using hr) x

/-- The repeated intervals of an object in the lower and the last directions. -/
theorem repeatedGrid_exchangeObject (above : Bool) (b e : SimplexCategory) (r : Fin (j + 3))
    (x : Fin (levelLens j ⦋0⦌ b e r + 1)) :
    ((r : ℕ) < j →
      (repeatedGrid (exchangeObjectGrid j above) b e).lo r x PUnit.unit = farStrips.lo x ∧
        (repeatedGrid (exchangeObjectGrid j above) b e).hi r x PUnit.unit = farStrips.hi x) ∧
    ((r : ℕ) = j + 2 →
      (repeatedGrid (exchangeObjectGrid j above) b e).lo r x PUnit.unit =
          lastStrips.lo (if above then 0 else 1) ∧
        (repeatedGrid (exchangeObjectGrid j above) b e).hi r x PUnit.unit =
          lastStrips.hi (if above then 0 else 1)) := by
  constructor <;> intro hr <;>
    simp only [repeatedGrid, exchangeObjectGrid, MovingGrid.reindex, exchangeGrid]
  · obtain ⟨e₁, e₂⟩ := And.intro (stripGrid_eq_of_ne (P := PUnit.{1}) (A := leftCuts)
      (A' := rightCuts) (Bs := exchangeRows) (k := fun _ : Fin (j + 3) ↦ 1)
      (σ := ContinuousMap.const PUnit.{1} (0 : ℝ)) (hσ := fun _ ↦ by simp) (r := r)
      (show (r : ℕ) ≠ j by omega)) (directionStrips_of_lt (A := leftCuts) (Bs := exchangeRows) hr)
    have hx : (x : ℕ) ≤ 1 := by
      have := levelVector_len j ⦋0⦌ b e r
      simp [hr] at this
      have := x.2
      simp only [levelLens] at this
      omega
    rw [(e₁ _ _).1, (e₁ _ _).2, e₂]
    simp only [exchangeObjectVertex, OrderHom.coe_mk, hr, if_true, val_levelFace_of_lt _ _ _ hr,
      min_eq_left hx, and_self]
  · obtain rfl : r = Fin.last (j + 2) := Fin.ext (by simpa using hr)
    rw [(stripGrid_last _ _).1, (stripGrid_last _ _).2]
    simp only [exchangeObjectVertex, OrderHom.coe_mk, show ¬ j + 2 < j by omega, if_false,
      Fin.val_last, true_and]
    cases above <;> simp

/-- **The slices of the exchange slide to the objects.** -/
theorem isSlidable_exchangeSlice {b e : SimplexCategory} (hc : c ≤ j + 1)
    (θ : ∀ r, Fin (levelLens j ⦋0⦌ b e r + 1) →o Fin (k r + 1))
    (hlower : ∀ r : Fin (j + 3), (r : ℕ) < j → ∀ x, (θ r x : ℕ) = x)
    {n : ℕ} (hn : ∀ y, (θ (planeDir j 0).castSucc y : ℕ) = n)
    (hcut : n ∈ Icc 1 2 → ∀ p, IsCutAt (σ p) n θ) :
    IsSlidable ((exchangeGrid k σ hσ).reindex θ)
      (targetGrid P (exchangeObjectGrid j (exchangeAbove n)) b e) (exchangeProfile σ) c
      (if exchangeAbove n then 1 else -1) (exchangeWindow (exchangeAbove n) θ).1
      (exchangeWindow (exchangeAbove n) θ).2 := by
  obtain ⟨hfar, -, -, hspan⟩ := exchangeFace_bounds (σ := σ) (hσ := hσ) θ
  obtain ⟨hm, hM⟩ := exchangeWindow_bounds θ (exchangeAbove n)
  refine ⟨isSmoothAlongFibres_exchangeProfile σ, hc, fun p y ↦ ?_, fun p z hz ↦ ?_, ?_,
    fun p r hr y ↦ ?_, fun r hr y p h0 ↦ ?_, fun r hr _ y p x hx ↦ ?_⟩
  · obtain ⟨e₁, e₂⟩ := (repeatedGrid_exchangeObject (exchangeAbove n) b e (Fin.last (j + 2)) y).2
      (by simp)
    obtain ⟨h₁, h₂⟩ := exchangeWindow_strips θ (exchangeAbove n) y
    simp only [MovingGrid.comap, ContinuousMap.comp_apply, ContinuousMap.const_apply, e₁, e₂]
    simp only [MovingGrid.reindex, exchangeGrid, (stripGrid_last _ p).1, (stripGrid_last _ p).2]
    exact ⟨h₁, h₂⟩
  · have h := exchangeSlice_side θ hn hcut p hz
    cases hab : exchangeAbove n <;> rw [hab] at h hm hM <;>
      simp only [Bool.false_eq_true, if_false, if_true] at h ⊢
    · refine Or.inr ⟨h, ?_⟩
      linarith
    · refine Or.inl ⟨h, ?_⟩
      linarith
  · cases hab : exchangeAbove n <;> rw [hab] at hm hM <;>
      simp only [Bool.false_eq_true, if_false, if_true]
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · obtain ⟨e₁, e₂⟩ := (repeatedGrid_exchangeObject (exchangeAbove n) b e r.castSucc y).1
      (by simpa using hr)
    obtain ⟨g₁, g₂⟩ := stripGrid_eq_of_ne (A := leftCuts) (A' := rightCuts) (Bs := exchangeRows)
      (σ := σ) (hσ := hσ) (k := k) (show (r.castSucc : ℕ) ≠ j by simp; omega)
      (θ r.castSucc y) p
    simp only [MovingGrid.comap, ContinuousMap.comp_apply, ContinuousMap.const_apply, e₁, e₂]
    simp only [MovingGrid.reindex, exchangeGrid]
    rw [g₁, g₂, directionStrips_of_lt (by simpa using hr), hlower _ (by simpa using hr) y]
    exact ⟨rfl, rfl⟩
  · rcases hfar r (by omega) y p with e | e <;> linarith [h0.1, h0.2]
  · have hx2 : 400 ≤ x ^ 2 := by
      rcases hfar r hr y p with e | e <;> nlinarith [hx.1, hx.2]
    refine ⟨fun z hz ↦ ?_, by split_ifs <;> linarith⟩
    have h := (abs_le.1 (abs_sheared_le (hσ p) (hspan p z hz).1 (hspan p z hz).2)).2
    change sheared (σ p) (z 0) (z 1) - x ^ 2 ≤ _
    linarith

/-- The faces of a vertex of the first direction have that vertex there. -/
theorem val_levelFace_const {a b e : SimplexCategory} (v : Fin (a.len + 1)) :
    ∀ {j : ℕ} {r : Fin (j + 3)}, (r : ℕ) = j → ∀ x : Fin (levelLens j ⦋0⦌ b e r + 1),
      (levelFace j (SimplexCategory.const ⦋0⦌ a v) (𝟙 b) (𝟙 e) r x : ℕ) = v := fun {j} ↦ by
  induction j with
  | zero =>
    intro r hr x
    obtain rfl : r = 0 := Fin.ext hr
    rfl
  | succ j ih =>
    intro r hr x
    cases r using Fin.cases with
    | zero => simp at hr
    | succ r => exact ih (by simpa using hr) x

/-- The vertex of the grid of the exchange at a vertex of the first direction of a choice. -/
def exchangeVertex {n : ℕ} {b e : SimplexCategory}
    (θ : ∀ r, Fin (levelLens j ⦋n⦌ b e r + 1) →o Fin (k r + 1)) (v : Fin (n + 1)) : ℕ :=
  θ (planeDir j 0).castSucc
    (levelFace j (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) (𝟙 b) (𝟙 e) (planeDir j 0).castSucc 0)

/-- **The slices of a choice of vertices slide to the objects.** -/
theorem isSlidable_exchangeVertex {n : ℕ} {b e : SimplexCategory} (hc : c ≤ j + 1)
    (θ : ∀ r, Fin (levelLens j ⦋n⦌ b e r + 1) →o Fin (k r + 1))
    (hlower : ∀ r : Fin (j + 3), (r : ℕ) < j → ∀ x, (θ r x : ℕ) = x) (v : Fin (n + 1))
    (hcut : exchangeVertex θ v ∈ Icc 1 2 → ∀ p, IsCutAt (σ p) (exchangeVertex θ v) θ) :
    IsSlidable (((exchangeGrid k σ hσ).reindex θ).reindex
        (levelFace j (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) (𝟙 b) (𝟙 e)))
      (targetGrid P (exchangeObjectGrid j (exchangeAbove (exchangeVertex θ v))) b e)
      (exchangeProfile σ) c (if exchangeAbove (exchangeVertex θ v) then 1 else -1)
      (exchangeWindow (exchangeAbove (exchangeVertex θ v))
        fun r ↦ (θ r).comp (levelFace j (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) (𝟙 b) (𝟙 e) r)).1
      (exchangeWindow (exchangeAbove (exchangeVertex θ v))
        fun r ↦ (θ r).comp (levelFace j (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) (𝟙 b) (𝟙 e) r)).2 :=
  isSlidable_exchangeSlice (σ := σ) (hσ := hσ) hc
    (fun r ↦ (θ r).comp (levelFace j (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) (𝟙 b) (𝟙 e) r))
    (fun r hr x ↦ (hlower r hr _).trans (val_levelFace_of_lt _ _ _ hr x))
    (fun x ↦ congrArg (fun i ↦ (θ (planeDir j 0).castSucc i : ℕ))
      (Fin.ext ((val_levelFace_const v (by simp) x).trans
        (val_levelFace_const v (by simp) 0).symm)))
    fun h p ↦ isCutAt_comp (hcut h p) _

/-- **The models of the objects.** -/
theorem isPlanarModel_exchangeObject (hc : c ≤ j + 1) (above : Bool)
    (B₀ : C(PUnit.{1}, FramingSpace (c + 2) (j + 3))) :
    IsPlanarModel (exchangeObjectGrid j above) (fun _ ↦ if above then 1 else -1) B₀ := by
  obtain ⟨hfar, hwindow, hzero, -⟩ := exchangeFace_bounds
    (σ := ContinuousMap.const PUnit.{1} (0 : ℝ)) (hσ := fun _ ↦ by simp)
    (exchangeObjectVertex j above)
  have hav : ∀ p, (if above then 1 else -1 : ℝ) ∉ lastSpan (exchangeObjectGrid j above) p :=
    fun p h ↦ by
      obtain ⟨h₁, h₂⟩ := hwindow p
      have h₃ : _ < (if above then 1 else -1 : ℝ) := h.1
      have h₄ : (if above then 1 else -1 : ℝ) < _ := h.2
      simp only [exchangeObjectGrid] at h₃ h₄
      cases above <;> simp only [Bool.false_eq_true, if_false, if_true] at h₃ h₄ <;> linarith
  exact
    { smooth := (IsSmoothAlongFibres.of_contDiff (g := fun _ : Coord 2 ↦
        (if above then 1 else -1 : ℝ)) contDiff_const).mono fun _ _ ↦ trivial
      le := hc
      untimed := fun i hi y p h ↦ by
        rcases hfar i (by omega) y p with e | e <;>
          simp only [exchangeObjectGrid] at h <;> linarith [h.1, h.2]
      timed := fun i hi _ y p z _ x hx ↦ by
        have hx2 : 400 ≤ x ^ 2 := by
          simp only [exchangeObjectGrid] at hx
          rcases hfar i hi y p with e | e <;> nlinarith [hx.1, hx.2]
        have := (hwindow p).1
        simp only [exchangeObjectGrid]
        split_ifs <;> linarith
      first_plane := fun _ p _ _ _ ↦ hav p
      second_plane := fun _ p _ _ _ _ ↦ hav p
      critical := fun y p z _ _ h ↦ by
        obtain ⟨h₁, h₂⟩ := hwindow p
        have h₃ := ((exchangeObjectGrid j above).monotone_lo (Fin.last (j + 2)) p
          (Fin.zero_le y)).trans h.1
        have h₄ := h.2.trans ((exchangeObjectGrid j above).monotone_hi (Fin.last (j + 2)) p
          (Fin.le_last y))
        simp only [exchangeObjectGrid] at h₃ h₄
        cases above <;> simp only [Bool.false_eq_true, if_false, if_true] at h₃ h₄ <;> linarith }

/-- The models of the objects have no critical points. -/
theorem hasPlanarCriticalPoints_exchangeObject (hc : c ≤ j + 1) (above : Bool)
    (B₀ : C(PUnit.{1}, FramingSpace (c + 2) (j + 3))) (Q : CriticalData (j + 2 + 1) → Prop) :
    HasPlanarCriticalPoints (isPlanarModel_exchangeObject hc above B₀) 0 Q := fun g ↦
  (isPlanarModel_exchangeObject hc above B₀).hasCriticalPointsIn continuous_zero.continuousOn g
    fun _ p _ _ _ _ hl _ _ _ _ _ ↦ by
      obtain ⟨h₁, h₂⟩ := hl
      obtain ⟨-, hwindow, -, -⟩ := exchangeFace_bounds
        (σ := ContinuousMap.const PUnit.{1} (0 : ℝ)) (hσ := fun _ ↦ by simp)
        (exchangeObjectVertex j above)
      obtain ⟨w₁, w₂⟩ := hwindow p
      simp only [exchangeObjectGrid] at h₁ h₂
      cases above <;> simp only [Bool.false_eq_true, if_false, if_true] at h₁ h₂ <;> linarith

end CobordismGeneral.Exchange
