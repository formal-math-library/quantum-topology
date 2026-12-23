/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.CellTables
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Chains
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.OneFourRows

/-!
# The values of the drawings of the plan of `{1, 4}`

The slabs between the rows of the two drawings of the plan of `{1, 4}` hold one coupon or one
crossing each.  So an identity of the composites of five coupons and a braiding passes to the
values of the two drawings.

## Main definitions

* `DefectTQFT.MoveBall.oneFourTwoLevels`, `DefectTQFT.MoveBall.oneFourThreeLevels`: the levels.

## Main results

* `DefectTQFT.MoveBall.isLevelled_oneFourTwo`, `DefectTQFT.MoveBall.isLevelled_oneFourThree`:
  windows and levels.
* `DefectTQFT.MoveBall.presentedVal_oneFourPlan`: the values.
-/

open Set CategoryTheory MonoidalCategory RibbonGraphB Autonomous
open DefectTQFT.MoveBall (Bands EndTurns)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace DefectTQFT.MoveBall

open DefectTQFT.SurgeryHQFT (couponSlab crossSlab)

/-- The column of the plan stands plumb under its legs when the ends fit their spots. -/
theorem isPlumbed_oneFour {E : EndTurns}
    (hend : ∀ top, Function.Injective ((PatternPlan.bands isTurning_oneFourPlan).endPort top) ∧
      E.ratio top ≠ 0 ∧ ∀ n, E.root top n =
        1 / 2 + E.ratio top * (PatternPlan.bands isTurning_oneFourPlan).endPort top n)
    (i : Bool) (cut : Fin (oneFourCells.system false i).card × Fin 4 → ℝ) :
    (oneFourCells.system false i).IsPlumbed (PatternPlan.bands isTurning_oneFourPlan) E cut
      (fun t => bandPos.symm (oneFourPlan.places.symm (missed {1, 4} i t)))
      (fun c => oneFourPlan.faceSpot (missed {1, 4} i c.1) c.2) := by
  refine PatternPlan.isPlumbed isTurning_oneFourPlan isCoreTilt_oneFourPlan
    isFanned_oneFourPlan oneFour_places_mem false i E hend (fun k j hz => ?_) (fun k j hz => ?_) cut
  all_goals
    rw [hasSlots_oneFourPlan.faceSlot_eq, faceLevel_eq_table] at hz
    simp only [faceSpot_oneFourPlan, Fin.exists_fin_succ, Fin.exists_fin_zero]
    revert hz
    fin_cases k <;> fin_cases j <;>
      simp [oneFourPlan, oneFourSlots, shadowLevel, oneFourSpot, freeSpot] <;> norm_num

/-- The legs rise with their directions. -/
theorem isRising_oneFour (E : EndTurns) (i : Bool)
    (cut : Fin (oneFourCells.system false i).card × Fin 4 → ℝ) :
    (oneFourCells.system false i).IsRising
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut :=
  PatternPlan.isRising isTurning_oneFourPlan isCoreTilt_oneFourPlan isFanned_oneFourPlan
    oneFour_places_mem false i E (outgoing_oneFourPlan i) cut

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C} {E : EndTurns} {i : Bool}
  {cut : Fin (oneFourCells.system false i).card × Fin 4 → ℝ}
  {d : (oneFourCells.system false i).DualData C}
  {hp : (oneFourCells.system false i).IsPlumbed (PatternPlan.bands isTurning_oneFourPlan) E cut
    (fun t => bandPos.symm (oneFourPlan.places.symm (missed {1, 4} i t)))
    (fun c => oneFourPlan.faceSpot (missed {1, 4} i c.1) c.2)}
  {h : (oneFourCells.system false i).IsDrawnBy
    ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut d X Y}
  {hr : (oneFourCells.system false i).IsRising
    ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut}
  {col : Fin 5 → Fin 4 → C}

/-- The word of a row of named legs. -/
theorem row_word_oneFour {z : ℝ} {keys : Fin 3 → Fin 5 × Fin 4}
    {hk : ∀ a, (keys a).1 ∈ sideSet ({1, 4} : Finset (Fin 5)) i}
    (hR : h.drawing.IsRowOf z (h.risingBranch hr ∘ oneFourLegs i keys hk))
    (hcol : ∀ c, d.obj c = col (missed {1, 4} i c.1) c.2) :
    hR.row.word = [(col (keys 0).1 (keys 0).2, true), (col (keys 1).1 (keys 1).2, true),
      (col (keys 2).1 (keys 2).2, true)] := by
  have key : ∀ a, (h.drawing.colouring.ribbon
        ((h.risingBranch hr ∘ oneFourLegs i keys hk) a).ribbon,
      ((h.risingBranch hr ∘ oneFourLegs i keys hk) a).sign) =
        (col (keys a).1 (keys a).2, true) := fun a => by
    refine Prod.ext ((h.colour_risingBranch hr _).trans ((hcol _).trans ?_))
      (h.sign_risingBranch hr _)
    rw [missed_oneFourLegs hk a]
    rfl
  simp only [hR.row_word, key, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- The port of a cell, by its number. -/
theorem port_oneFour {k : Fin 5} (hk : k ∈ sideSet ({1, 4} : Finset (Fin 5)) i) (top : Bool)
    (n : Fin 2) : (oneFourCells.system false i).port (slot hk) top n =
      if (cellSign false i k == top) = true then ![1, 3] n else ![2, 0] n := by
  show (if (cellSign false i (missed {1, 4} i (slot hk)) == top) = true then _ else _) = _
  rw [missed_slot hk]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ}

include hp in
/-- **A slab with a coupon**, by the names of the legs below it. -/
theorem hasSlabValue_oneFour_coupon {z z' : ℝ} {keys keys' : Fin 3 → Fin 5 × Fin 4}
    {hk : ∀ a, (keys a).1 ∈ sideSet ({1, 4} : Finset (Fin 5)) i}
    {hk' : ∀ a, (keys' a).1 ∈ sideSet ({1, 4} : Finset (Fin 5)) i}
    (hP : h.drawing.IsRowOf (columnLevel z) (h.risingBranch hr ∘ oneFourLegs i keys hk))
    (hQ : h.drawing.IsRowOf (columnLevel z') (h.risingBranch hr ∘ oneFourLegs i keys' hk'))
    (hcol : ∀ c, d.obj c = col (missed {1, 4} i c.1) c.2)
    (k : Fin 5) (hks : k ∈ sideSet ({1, 4} : Finset (Fin 5)) i)
    (hlow : z ≤ middleLevel k - 1 / 50) (hhigh : middleLevel k + 1 / 50 ≤ z')
    (honly : ∀ k' ∈ sideSet ({1, 4} : Finset (Fin 5)) i, k' ≠ k →
      middleLevel k' + 1 / 50 ≤ z ∨ z' ≤ middleLevel k' - 1 / 50)
    (hW : ∀ w ∈ W, w.2 < columnLevel z ∨ columnLevel z' < w.1)
    (p : Bool) (hsign : cellSign false i k = p)
    {Lc Rc : List (C × Bool)} {a₀ a₁ b₀ b₁ : C} (g : a₀ ⊗ a₁ ⟶ b₀ ⊗ b₁)
    (hg : Arrow.mk g = Arrow.mk (d.coupon (slot hks)))
    (ha₀ : col k (if p then 2 else 1) = a₀) (ha₁ : col k (if p then 0 else 3) = a₁)
    (hb₀ : col k (if p then 1 else 2) = b₀) (hb₁ : col k (if p then 3 else 0) = b₁)
    {word word' : List (C × Bool)} (hwp : hP.row.word = word) (hwq : hQ.row.word = word')
    (ew : word = Lc ++ ([(a₀, true), (a₁, true)] ++ Rc))
    (ew' : word' = Lc ++ ([(b₀, true), (b₁, true)] ++ Rc))
    (hend : ∀ a : Fin 3, a.1 = Lc.length ∨ a.1 = Lc.length + 1 → ∃ n : Fin 2,
      let j : Fin 4 := if p then ![2, 0] n else ![1, 3] n
      keys a = (k, j) ∨ ((keys a).1 = k.succAbove j ∧
        (keys a).2 = TetraSystem.place (keys a).1 k ∧
        oneFourEnd (keys a).1 (keys a).2 ∈ Icc z z')) :
    Diagram.HasSlabValue hθ h.drawing W L hP.row hQ.row
      ((castIso signedObj (hwp.trans ew)).hom ≫
        couponSlab Lc [(a₀, true), (a₁, true)] [(b₀, true), (b₁, true)] Rc g ≫
          (castIso signedObj (hwq.trans ew')).inv) := by
  have hcol' : ∀ j, d.obj (slot hks, j) = col k j := fun j => by
    rw [hcol, missed_slot hks]
  refine PatternPlan.hasSlabValue_coupon_plan isTurning_oneFourPlan isCoreTilt_oneFourPlan
    isFanned_oneFourPlan oneFour_places_mem false E (outgoing_oneFourPlan i) hp h hr
    (isApart_oneFourPlan i) hP hQ (slot hks) (by rw [missed_slot]; exact hlow)
    (by rw [missed_slot]; exact hhigh) (fun t ht => ?_) hW g hg ?_ ?_ ?_ ?_
    (hwp.trans ew) (hwq.trans ew') fun a ha => ?_
  · refine honly _ (missed_mem _ i t) fun e => ht ?_
    exact (missed {1, 4} i).injective (e.trans (missed_slot hks).symm)
  · rw [hcol', port_oneFour, hsign, ← ha₀]
    cases p <;> rfl
  · rw [hcol', port_oneFour, hsign, ← ha₁]
    cases p <;> rfl
  · rw [hcol', port_oneFour, hsign, ← hb₀]
    cases p <;> rfl
  · rw [hcol', port_oneFour, hsign, ← hb₁]
    cases p <;> rfl
  · obtain ⟨n, hn⟩ := hend a ha
    refine ⟨n, ?_⟩
    have hport : (oneFourCells.system false i).port (slot hks) false n =
        if p then ![2, 0] n else ![1, 3] n := by
      rw [port_oneFour, hsign]
      cases p <;> rfl
    rcases hn with hn | ⟨hn₁, hn₂, hn₃⟩
    · refine Or.inl (Prod.ext ((missed {1, 4} i).injective ?_) ?_)
      · exact ((missed_oneFourLegs hk a).trans (congrArg Prod.fst hn)).trans
          (missed_slot hks).symm
      · exact (congrArg Prod.snd hn :).trans hport.symm
    · refine Or.inr ⟨?_, ?_⟩
      · refine FiveCells.partner_eq_some_iff.2 ⟨?_, ?_⟩
        · rw [missed_oneFourLegs hk a, missed_slot hks]
          exact hn₁.trans (congrArg k.succAbove hport.symm)
        · rw [missed_oneFourLegs hk a, missed_slot hks]
          exact hn₂
      · rw [missed_oneFourLegs hk a, endLevel_oneFourPlan (hk a)]
        exact hn₃

end DefectTQFT.MoveBall

namespace DefectTQFT.MoveBall

open DefectTQFT.SurgeryHQFT (couponSlab crossSlab)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ} {X Y : Boundary C} {E : EndTurns}
  {cut : Fin (oneFourCells.system false false).card × Fin 4 → ℝ}
  {d : (oneFourCells.system false false).DualData C}
  {hp : (oneFourCells.system false false).IsPlumbed (PatternPlan.bands isTurning_oneFourPlan) E
    cut (fun t => bandPos.symm (oneFourPlan.places.symm (missed {1, 4} false t)))
    (fun c => oneFourPlan.faceSpot (missed {1, 4} false c.1) c.2)}
  {h : (oneFourCells.system false false).IsDrawnBy
    ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut d X Y}
  {hr : (oneFourCells.system false false).IsRising
    ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] in
/-- The bands of the two cells are off the slabs of the crossings. -/
theorem bands_crossing_oneFourTwo (q : Fin 3) {k : Fin 5}
    (hk : k ∈ sideSet ({1, 4} : Finset (Fin 5)) false) :
    middleLevel k + 1 / 50 ≤ oneFourTwoHeight (![1, 2, 4] q) ∨
      oneFourTwoHeight (![2, 3, 5] q) ≤ middleLevel k - 1 / 50 := by
  obtain ⟨⟨h₀, h₁⟩, -⟩ := oneFourMiddle_spec
  fin_cases k <;> first
    | exact absurd hk (by decide)
    | (fin_cases q <;> simp [oneFourTwoHeight, middleLevel] <;> first
        | (norm_num; done)
        | (left; norm_num; linarith)
        | (right; norm_num; linarith))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] in
/-- The legs of the two rows around a crossing are the same, two neighbours exchanged. -/
theorem swap_oneFourTwo (q : Fin 3) {a b : Fin 3}
    (e : b.1 = Equiv.swap (![1, 0, 0] q : ℕ) (![1, 0, 0] q + 1) a.1) :
    oneFourTwoLegs (![2, 3, 5] q) b = oneFourTwoLegs (![1, 2, 4] q) a := by
  have key : ∀ (q : Fin 3) (a b : Fin 3),
      b.1 = Equiv.swap (![1, 0, 0] q : ℕ) (![1, 0, 0] q + 1) a.1 →
        oneFourTwoKeys (![2, 3, 5] q) b = oneFourTwoKeys (![1, 2, 4] q) a := by decide
  have hk := key q a b e
  exact Prod.ext ((missed {1, 4} false).injective ((missed_oneFourLegs _ b).trans
    ((congrArg Prod.fst hk).trans (missed_oneFourLegs _ a).symm)))
    (congrArg (fun x => x.2) hk :)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] in
/-- The pairings of the legs at the crossings tell which is in front. -/
theorem pair_oneFourTwo (q : Fin 3) (a a' : Fin 3) (hne : a ≠ a') (x : ℝ)
    (hx : x ∈ Icc (oneFourTwoHeight (![1, 2, 4] q)) (oneFourTwoHeight (![2, 3, 5] q)))
    (he : (PatternPlan.bands isTurning_oneFourPlan).along x
      (oneFourPlan.faceSpot (missed {1, 4} false (oneFourTwoLegs (![1, 2, 4] q) a).1)
          (oneFourTwoLegs (![1, 2, 4] q) a).2 -
        oneFourPlan.faceSpot (missed {1, 4} false (oneFourTwoLegs (![1, 2, 4] q) a').1)
          (oneFourTwoLegs (![1, 2, 4] q) a').2) = 0) :
    x ∈ Icc (17 / 40 : ℝ) (143 / 40) ∧
      ((PatternPlan.bands isTurning_oneFourPlan).aside x
        (oneFourPlan.faceSpot (missed {1, 4} false (oneFourTwoLegs (![1, 2, 4] q) a).1)
            (oneFourTwoLegs (![1, 2, 4] q) a).2 -
          oneFourPlan.faceSpot (missed {1, 4} false (oneFourTwoLegs (![1, 2, 4] q) a').1)
            (oneFourTwoLegs (![1, 2, 4] q) a').2) < 0 →
        a = ![1, 0, 1] q ∧ a' = ![2, 1, 0] q) := by
  rw [along_oneFourPlan, missed_oneFourLegs, missed_oneFourLegs, faceSpot_oneFourPlan,
    faceSpot_oneFourPlan] at he
  rw [aside_oneFourPlan, missed_oneFourLegs, missed_oneFourLegs, faceSpot_oneFourPlan,
    faceSpot_oneFourPlan]
  exact front_oneFourTwo q a a' hne hx he

include hp in
/-- **A slab with a crossing** over the two cells. -/
theorem hasSlabValue_oneFour_crossing (q : Fin 3)
    (hP : h.drawing.IsRowOf (columnLevel (oneFourTwoHeight (![1, 2, 4] q)))
      (h.risingBranch hr ∘ oneFourTwoLegs (![1, 2, 4] q)))
    (hQ : h.drawing.IsRowOf (columnLevel (oneFourTwoHeight (![2, 3, 5] q)))
      (h.risingBranch hr ∘ oneFourTwoLegs (![2, 3, 5] q)))
    {Lc Rc : List (C × Bool)} {y t : C × Bool} (p : Bool)
    {word word' : List (C × Bool)} (hwp : hP.row.word = word) (hwq : hQ.row.word = word')
    (ew : word = Lc ++ y :: t :: Rc) (ew' : word' = Lc ++ t :: y :: Rc)
    (hleft : Lc.length = ![1, 0, 0] q) (hfront : p = ![false, false, true] q) :
    Diagram.HasSlabValue hθ h.drawing W L hP.row hQ.row ((castIso signedObj (hwp.trans ew)).hom ≫
      crossSlab Lc p y t Rc ≫ (castIso signedObj (hwq.trans ew')).inv) := by
  have hlt : oneFourTwoHeight (![1, 2, 4] q) < oneFourTwoHeight (![2, 3, 5] q) := by
    obtain ⟨⟨h₀, h₁⟩, -⟩ := oneFourMiddle_spec
    fin_cases q <;> simp [oneFourTwoHeight] <;> linarith
  refine PatternPlan.hasSlabValue_crossing_plan isTurning_oneFourPlan isCoreTilt_oneFourPlan
    isFanned_oneFourPlan oneFour_places_mem false E hp h hr (isApart_oneFourPlan false) hlt hP hQ
    (fun t => bands_crossing_oneFourTwo q (missed_mem _ false t)) p (hwp.trans ew) (hwq.trans ew')
    (fun a b e => ?_)
    fun a a' hne x hx he => ?_
  · rw [hleft] at e
    exact swap_oneFourTwo q e
  · obtain ⟨hx', hlast⟩ := pair_oneFourTwo q a a' hne x hx he
    refine ⟨hx', fun hneg => ?_⟩
    obtain ⟨rfl, rfl⟩ := hlast hneg
    have key : ∀ q : Fin 3, ((![1, 0, 1] q : Fin 3) : ℕ) =
          (if ![false, false, true] q = true then ![1, 0, 0] q + 1 else ![1, 0, 0] q) ∧
        ((![2, 1, 0] q : Fin 3) : ℕ) =
          if ![false, false, true] q = true then ![1, 0, 0] q else ![1, 0, 0] q + 1 := by decide
    rw [hleft, hfront]
    exact key q

/-- The heights of the rows over the two cells increase. -/
theorem strictMono_oneFourTwoHeight : StrictMono oneFourTwoHeight := by
  obtain ⟨⟨h₀, h₁⟩, -⟩ := oneFourMiddle_spec
  refine Fin.strictMono_iff_lt_succ.2 fun a => ?_
  fin_cases a <;> simp [oneFourTwoHeight] <;> linarith

/-- The heights of the rows over the three cells increase. -/
theorem strictMono_oneFourThreeHeight : StrictMono oneFourThreeHeight := by
  refine Fin.strictMono_iff_lt_succ.2 fun a => ?_
  fin_cases a <;> simp [oneFourThreeHeight] <;> norm_num

/-- The inner rows over the two cells are outside the windows. -/
theorem notMem_oneFourWindows {r : Fin 6} (h₀ : r ≠ 0) (h₅ : r ≠ 5) :
    ∀ w ∈ oneFourWindows, columnLevel (oneFourTwoHeight r) ∉ Icc w.1 w.2 := by
  obtain ⟨⟨m₀, m₁⟩, hm⟩ := oneFourMiddle_spec
  have h₁ : shareHeight 1 (1 / 5) (by norm_num) < oneFourMiddle :=
    shareHeight_lt (by norm_num) (by rw [hm]; norm_num)
  have h₂ : oneFourMiddle < shareHeight 1 (2 / 5) (by norm_num) :=
    lt_shareHeight (by norm_num) (by rw [hm]; norm_num)
  intro w hw
  simp only [oneFourWindows, Finset.mem_insert, Finset.mem_singleton] at hw
  rintro ⟨a, b⟩
  rcases hw with rfl | rfl | rfl <;>
    (rw [PatternPlan.strictMono_columnLevel.le_iff_le] at a b
     fin_cases r <;> simp [oneFourTwoHeight] at a b h₀ h₅ ⊢ <;> linarith)

/-- A slab is free of the windows off it. -/
theorem window_lt_or_lt {r : Fin 6} {r' : Fin 6} (hr : r = 0 ∧ r' = 1 ∨ r = 3 ∧ r' = 4) :
    ∀ w ∈ oneFourWindows,
      w.2 < columnLevel (oneFourTwoHeight r) ∨ columnLevel (oneFourTwoHeight r') < w.1 := by
  obtain ⟨⟨m₀, m₁⟩, hm⟩ := oneFourMiddle_spec
  have s₁ := (shareHeight_spec 1 (1 / 5) (by norm_num)).1
  have s₂ := (shareHeight_spec 1 (2 / 5) (by norm_num)).1
  simp [gapLow, gapHigh] at s₁ s₂
  intro w hw
  simp only [oneFourWindows, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with rfl | rfl | rfl <;>
    simp only [PatternPlan.strictMono_columnLevel.lt_iff_lt] <;>
    simp [oneFourTwoHeight] <;>
    first | (norm_num; done) | (left; linarith) | (right; linarith)

/-- The levels of the drawing of the two cells: the heights of its inner rows. -/
def oneFourTwoLevels : Finset ℝ :=
  (Finset.univ.filter fun r : Fin 6 => r ≠ 0 ∧ r ≠ 5).image
    fun r => columnLevel (oneFourTwoHeight r)

/-- The levels of the drawing of the three cells: the heights of its inner rows. -/
def oneFourThreeLevels : Finset ℝ :=
  (Finset.univ.filter fun r : Fin 4 => r ≠ 0 ∧ r ≠ 3).image
    fun r => columnLevel (oneFourThreeHeight r)

/-- A height strictly between the ends of the column is in the open interval. -/
theorem columnLevel_mem_Ioo {z : ℝ} (h₀ : 1 / 4 < z) (h₁ : z < 15 / 4) :
    columnLevel z ∈ Ioo (0 : ℝ) 1 :=
  ⟨PatternPlan.columnLevel_floor.symm.trans_lt (PatternPlan.strictMono_columnLevel h₀),
    (PatternPlan.strictMono_columnLevel h₁).trans_eq PatternPlan.columnLevel_roof⟩

theorem oneFourTwoLevels_subset : ↑oneFourTwoLevels ⊆ Ioo (0 : ℝ) 1 := by
  intro x hx
  simp only [oneFourTwoLevels, Finset.coe_image, Finset.coe_filter, mem_image] at hx
  obtain ⟨r, ⟨-, h₀, h₁⟩, rfl⟩ := hx
  have e₀ : oneFourTwoHeight 0 = 1 / 4 := by simp [oneFourTwoHeight]
  have e₁ : oneFourTwoHeight 5 = 15 / 4 := by simp [oneFourTwoHeight]
  exact columnLevel_mem_Ioo
    (e₀.symm.trans_lt (strictMono_oneFourTwoHeight (Fin.pos_iff_ne_zero.2 h₀)))
    ((strictMono_oneFourTwoHeight (lt_of_le_of_ne (Fin.le_last r) h₁)).trans_eq e₁)

theorem oneFourThreeLevels_subset : ↑oneFourThreeLevels ⊆ Ioo (0 : ℝ) 1 := by
  intro x hx
  simp only [oneFourThreeLevels, Finset.coe_image, Finset.coe_filter, mem_image] at hx
  obtain ⟨r, ⟨-, h₀, h₁⟩, rfl⟩ := hx
  have e₀ : oneFourThreeHeight 0 = 1 / 4 := by simp [oneFourThreeHeight]
  have e₁ : oneFourThreeHeight 3 = 15 / 4 := by simp [oneFourThreeHeight]
  exact columnLevel_mem_Ioo
    (e₀.symm.trans_lt (strictMono_oneFourThreeHeight (Fin.pos_iff_ne_zero.2 h₀)))
    ((strictMono_oneFourThreeHeight (lt_of_le_of_ne (Fin.le_last r) h₁)).trans_eq e₁)

/-- The bands of the coupons over the two cells, between the rows around each. -/
theorem bands_oneFourTwo {k : Fin 5} {r r' : Fin 6}
    (h : (k, r, r') = (4, 0, 1) ∨ (k, r, r') = (1, 3, 4)) :
    oneFourTwoHeight r ≤ middleLevel k - 1 / 50 ∧ middleLevel k + 1 / 50 ≤ oneFourTwoHeight r' ∧
      ∀ k' ∈ sideSet ({1, 4} : Finset (Fin 5)) false, k' ≠ k →
        middleLevel k' + 1 / 50 ≤ oneFourTwoHeight r ∨
          oneFourTwoHeight r' ≤ middleLevel k' - 1 / 50 := by
  rcases h with e | e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e <;>
    refine ⟨?_, ?_, fun k' hk' hne => ?_⟩ <;> first
      | (fin_cases k' <;> first
          | exact absurd hk' (by decide)
          | exact absurd rfl hne
          | (simp [oneFourTwoHeight, middleLevel]; norm_num))
      | (simp [oneFourTwoHeight, middleLevel]; norm_num)

/-- The bands of the coupons over the three cells, between the rows around each. -/
theorem bands_oneFourThree {k : Fin 5} {r r' : Fin 4}
    (h : (k, r, r') = (2, 0, 1) ∨ (k, r, r') = (0, 1, 2) ∨ (k, r, r') = (3, 2, 3)) :
    oneFourThreeHeight r ≤ middleLevel k - 1 / 50 ∧
      middleLevel k + 1 / 50 ≤ oneFourThreeHeight r' ∧
      ∀ k' ∈ sideSet ({1, 4} : Finset (Fin 5)) true, k' ≠ k →
        middleLevel k' + 1 / 50 ≤ oneFourThreeHeight r ∨
          oneFourThreeHeight r' ≤ middleLevel k' - 1 / 50 := by
  rcases h with e | e | e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e <;>
    refine ⟨?_, ?_, fun k' hk' hne => ?_⟩ <;> first
      | (fin_cases k' <;> first
          | exact absurd hk' (by decide)
          | exact absurd rfl hne
          | (simp [oneFourThreeHeight, middleLevel]; norm_num))
      | (simp [oneFourThreeHeight, middleLevel]; norm_num)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
include hp in
/-- **The drawing of the two cells has its windows and levels.** -/
theorem isLevelled_oneFourTwo (h : (oneFourCells.system false false).IsDrawnBy
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut d X Y)
    (hr : (oneFourCells.system false false).IsRising
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut) :
    h.drawing.IsLevelled oneFourWindows ↑oneFourTwoLevels := by
  refine Diagram.isLevelled_of_rows h.isFrontPicture_drawing h.isFramedToViewer_drawing
    (fun r r' s hs s' hs' e hne => exists_window_oneFour hp h r r' s hs s' hs' e hne hr)
    oneFourTwoLevels_subset (fun x hx => ?_) (fun x hx => ?_) fun c p hq hmem => ?_
  · simp only [oneFourTwoLevels, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨r, ⟨-, h₀, h₅⟩, rfl⟩ := hx
    exact notMem_oneFourWindows h₀ h₅
  · simp only [oneFourTwoLevels, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨r, -, rfl⟩ := hx
    exact ⟨_, _, isRowOf_oneFourTwo hp h hr r⟩
  · simp only [oneFourTwoLevels, Finset.mem_image, Finset.mem_filter] at hmem
    obtain ⟨r, ⟨-, h₀, h₅⟩, er⟩ := hmem
    refine PatternPlan.plaque_notMem isTurning_oneFourPlan isCoreTilt_oneFourPlan
      isFanned_oneFourPlan oneFour_places_mem false E h c
      (a := oneFourTwoHeight r) (b := oneFourTwoHeight r)
      ?_ hq (er ▸ ⟨le_rfl, le_rfl⟩)
    show middleLevel (missed {1, 4} false c) + 1 / 50 ≤ _ ∨ _
    obtain ⟨⟨m₀, m₁⟩, -⟩ := oneFourMiddle_spec
    have hk := missed_mem ({1, 4} : Finset (Fin 5)) false c
    generalize missed ({1, 4} : Finset (Fin 5)) false c = k at hk ⊢
    fin_cases k <;> first
      | exact absurd hk (by decide)
      | (fin_cases r <;> simp [oneFourPlan, oneFourTwoHeight, middleLevel] at h₀ h₅ ⊢ <;>
          first | (norm_num; done) | (left; linarith) | (right; linarith))

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- **The drawing of the three cells has its levels, and no windows.** -/
theorem isLevelled_oneFourThree {cut' : Fin (oneFourCells.system false true).card × Fin 4 → ℝ}
    {d' : (oneFourCells.system false true).DualData C}
    (hp' : (oneFourCells.system false true).IsPlumbed (PatternPlan.bands isTurning_oneFourPlan) E
      cut' (fun t => bandPos.symm (oneFourPlan.places.symm (missed {1, 4} true t)))
      (fun c => oneFourPlan.faceSpot (missed {1, 4} true c.1) c.2))
    (h' : (oneFourCells.system false true).IsDrawnBy
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut' d' X Y)
    (hr' : (oneFourCells.system false true).IsRising
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut') :
    h'.drawing.IsLevelled ∅ ↑oneFourThreeLevels := by
  refine Diagram.isLevelled_of_rows h'.isFrontPicture_drawing h'.isFramedToViewer_drawing
    (fun r r' s hs s' hs' e hne => exists_window_oneFour hp' h' r r' s hs s' hs' e hne hr')
    oneFourThreeLevels_subset (fun x _ w hw => absurd hw (Finset.notMem_empty w)) (fun x hx => ?_)
    fun c p hq hmem => ?_
  · simp only [oneFourThreeLevels, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨r, -, rfl⟩ := hx
    exact ⟨_, _, isRowOf_oneFourThree hp' h' hr' r⟩
  · simp only [oneFourThreeLevels, Finset.mem_image, Finset.mem_filter] at hmem
    obtain ⟨r, ⟨-, h₀, h₅⟩, er⟩ := hmem
    refine PatternPlan.plaque_notMem isTurning_oneFourPlan isCoreTilt_oneFourPlan
      isFanned_oneFourPlan oneFour_places_mem false E h' c
      (a := oneFourThreeHeight r) (b := oneFourThreeHeight r)
      ?_ hq (er ▸ ⟨le_rfl, le_rfl⟩)
    show middleLevel (missed {1, 4} true c) + 1 / 50 ≤ _ ∨ _
    have hk := missed_mem ({1, 4} : Finset (Fin 5)) true c
    generalize missed ({1, 4} : Finset (Fin 5)) true c = k at hk ⊢
    fin_cases k <;> first
      | exact absurd hk (by decide)
      | (fin_cases r <;> simp [oneFourPlan, oneFourThreeHeight, middleLevel] at h₀ h₅ ⊢ <;>
          norm_num)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- **The rows of the drawing of the two cells are a chain.** -/
theorem isRowChain_oneFourTwo (h : (oneFourCells.system false false).IsDrawnBy
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut d X Y)
    (hr : (oneFourCells.system false false).IsRising
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut)
    (R : ∀ r, h.drawing.IsRowOf (columnLevel (oneFourTwoHeight r))
      (h.risingBranch hr ∘ oneFourTwoLegs r)) :
    h.drawing.IsRowChain (↑oneFourTwoLevels) fun r => (R r).row where
  bottom := (congrArg columnLevel (by simp [oneFourTwoHeight])).trans PatternPlan.columnLevel_floor
  top := (congrArg columnLevel (by simp [oneFourTwoHeight])).trans PatternPlan.columnLevel_roof
  levels r h₀ h₁ := Finset.mem_coe.2 (Finset.mem_image.2
    ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀, h₁⟩, rfl⟩)
  strictMono _ _ hrr := PatternPlan.strictMono_columnLevel (strictMono_oneFourTwoHeight hrr)
  subset := oneFourTwoLevels_subset

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- **The rows of the drawing of the three cells are a chain.** -/
theorem isRowChain_oneFourThree {cut' : Fin (oneFourCells.system false true).card × Fin 4 → ℝ}
    {d' : (oneFourCells.system false true).DualData C}
    (h' : (oneFourCells.system false true).IsDrawnBy
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut' d' X Y)
    (hr' : (oneFourCells.system false true).IsRising
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut')
    (R : ∀ r, h'.drawing.IsRowOf (columnLevel (oneFourThreeHeight r))
      (h'.risingBranch hr' ∘ oneFourThreeLegs r)) :
    h'.drawing.IsRowChain (↑oneFourThreeLevels) fun r => (R r).row where
  bottom :=
    (congrArg columnLevel (by simp [oneFourThreeHeight])).trans PatternPlan.columnLevel_floor
  top := (congrArg columnLevel (by simp [oneFourThreeHeight])).trans PatternPlan.columnLevel_roof
  levels r h₀ h₁ := Finset.mem_coe.2 (Finset.mem_image.2
    ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀, h₁⟩, rfl⟩)
  strictMono _ _ hrr := PatternPlan.strictMono_columnLevel (strictMono_oneFourThreeHeight hrr)
  subset := oneFourThreeLevels_subset

variable {k : Type w} [Semiring k] [Linear k C]

/-- **The values of the drawings of the plan of `{1, 4}`**: they differ by the scalar by which the
composites of the coupons differ. -/
theorem presentedVal_oneFourPlan (hX : X.IsCentred) (hY : Y.IsCentred)
    (hend : ∀ top, Function.Injective ((PatternPlan.bands isTurning_oneFourPlan).endPort top) ∧
      E.ratio top ≠ 0 ∧ ∀ n, E.root top n =
        1 / 2 + E.ratio top * (PatternPlan.bands isTurning_oneFourPlan).endPort top n)
    {cut' : Fin (oneFourCells.system false true).card × Fin 4 → ℝ}
    {d' : (oneFourCells.system false true).DualData C}
    (h : (oneFourCells.system false false).IsDrawnBy
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut d X Y)
    (h' : (oneFourCells.system false true).IsDrawnBy
      ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut' d' X Y)
    {a b e f g q s t v z : C}
    (hcol : ∀ c, d.obj c = triangleColours a b e f g q s t v z (missed {1, 4} false c.1) c.2)
    (hcol' : ∀ c, d'.obj c = triangleColours a b e f g q s t v z (missed {1, 4} true c.1) c.2)
    {u₁ : f ⊗ q ⟶ b ⊗ z} {u₂ : a ⊗ b ⟶ e ⊗ v} {t₁ : a ⊗ f ⟶ g ⊗ s} {t₂ : s ⊗ q ⟶ t ⊗ v}
    {t₃ : g ⊗ t ⟶ e ⊗ z}
    (hu₁ : ∀ hk : (4 : Fin 5) ∈ sideSet ({1, 4} : Finset (Fin 5)) false,
      Arrow.mk u₁ = Arrow.mk (d.coupon (slot hk)))
    (hu₂ : ∀ hk : (1 : Fin 5) ∈ sideSet ({1, 4} : Finset (Fin 5)) false,
      Arrow.mk u₂ = Arrow.mk (d.coupon (slot hk)))
    (ht₁ : ∀ hk : (2 : Fin 5) ∈ sideSet ({1, 4} : Finset (Fin 5)) true,
      Arrow.mk t₁ = Arrow.mk (d'.coupon (slot hk)))
    (ht₂ : ∀ hk : (0 : Fin 5) ∈ sideSet ({1, 4} : Finset (Fin 5)) true,
      Arrow.mk t₂ = Arrow.mk (d'.coupon (slot hk)))
    (ht₃ : ∀ hk : (3 : Fin 5) ∈ sideSet ({1, 4} : Finset (Fin 5)) true,
      Arrow.mk t₃ = Arrow.mk (d'.coupon (slot hk)))
    {δ : k} (hrel : (α_ a f q).inv ≫ t₁ ▷ q ≫ (α_ _ _ _).hom ≫ g ◁ t₂ ≫ (α_ _ _ _).inv ≫
        t₃ ▷ v ≫ (α_ _ _ _).hom =
      δ • (a ◁ u₁ ≫ (α_ _ _ _).inv ≫ u₂ ▷ z ≫ (α_ _ _ _).hom ≫ e ◁ (β_ z v).inv)) :
    h'.drawing.presentedVal hθ hX hY = δ • h.drawing.presentedVal hθ hX hY := by
  have hp := isPlumbed_oneFour hend false cut
  have hp' := isPlumbed_oneFour hend true cut'
  have hr := isRising_oneFour E false cut
  have hr' := isRising_oneFour E true cut'
  have R := fun r => isRowOf_oneFourTwo hp h hr r
  have R' := fun r => isRowOf_oneFourThree hp' h' hr' r
  have hD := isLevelled_oneFourTwo (hp := hp) h hr
  have hD' := isLevelled_oneFourThree hp' h' hr'
  have hchain := isRowChain_oneFourTwo h hr R
  have hchain' := isRowChain_oneFourThree h' hr' R'
  have w := fun r => row_word_oneFour (R r) hcol
  have w' := fun r => row_word_oneFour (R' r) hcol'
  have hb4 := bands_oneFourTwo (k := 4) (r := 0) (r' := 1) (Or.inl rfl)
  have hb1 := bands_oneFourTwo (k := 1) (r := 3) (r' := 4) (Or.inr rfl)
  have hb2 := bands_oneFourThree (k := 2) (r := 0) (r' := 1) (Or.inl rfl)
  have hb0 := bands_oneFourThree (k := 0) (r := 1) (r' := 2) (Or.inr (Or.inl rfl))
  have hb3 := bands_oneFourThree (k := 3) (r := 2) (r' := 3) (Or.inr (Or.inr rfl))
  refine SurgeryHQFT.oneFour_presentedVal hθ hX hY hD hD' hchain hchain'
    (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) ?_ ?_ ?_ ?_ ?_ (w' 0) (w' 1) (w' 2) (w' 3) ?_ ?_ ?_ hrel
  · refine hasSlabValue_oneFour_coupon (hp := hp) (Lc := [(a, true)]) (Rc := [])
      (R 0) (R 1) hcol 4 (by decide) hb4.1 hb4.2.1 hb4.2.2
      (window_lt_or_lt (Or.inl ⟨rfl, rfl⟩)) true (by decide) u₁ (hu₁ _) rfl rfl rfl rfl (w 0)
      (w 1) rfl rfl ?_
    intro x hx
    fin_cases x <;>
      simp [oneFourTwoKeys, oneFourTwoHeight, oneFourEnd, Fin.exists_fin_two] at hx ⊢
  · exact hasSlabValue_oneFour_crossing (hp := hp) (Lc := [(a, true)]) (Rc := [])
      0 (R 1) (R 2) false (w 1) (w 2) rfl rfl rfl rfl
  · exact hasSlabValue_oneFour_crossing (hp := hp) (Lc := []) (Rc := [(b, true)])
      1 (R 2) (R 3) false (w 2) (w 3) rfl rfl rfl rfl
  · refine hasSlabValue_oneFour_coupon (hp := hp) (Lc := [(z, true)]) (Rc := [])
      (R 3) (R 4) hcol 1 (by decide) hb1.1 hb1.2.1 hb1.2.2
      (window_lt_or_lt (Or.inr ⟨rfl, rfl⟩)) false (by decide) u₂ (hu₂ _) rfl rfl rfl rfl (w 3)
      (w 4) rfl rfl ?_
    intro x hx
    fin_cases x <;>
      simp [oneFourTwoKeys, oneFourTwoHeight, oneFourEnd, Fin.exists_fin_two] at hx ⊢ <;>
      first | decide | exact ⟨by decide, by decide, by norm_num⟩
  · exact hasSlabValue_oneFour_crossing (hp := hp) (Lc := []) (Rc := [(v, true)])
      2 (R 4) (R 5) true (w 4) (w 5) rfl rfl rfl rfl
  · refine hasSlabValue_oneFour_coupon (hp := hp') (Lc := []) (Rc := [(q, true)])
      (R' 0) (R' 1) hcol' 2 (by decide) hb2.1 hb2.2.1 hb2.2.2
      (fun w hw => absurd hw (Finset.notMem_empty w)) false (by decide) t₁ (ht₁ _) rfl rfl rfl rfl
      (w' 0) (w' 1) rfl rfl ?_
    intro x hx
    fin_cases x <;>
      simp [oneFourThreeKeys, oneFourThreeHeight, oneFourEnd, Fin.exists_fin_two] at hx ⊢
  · refine hasSlabValue_oneFour_coupon (hp := hp') (Lc := [(g, true)]) (Rc := [])
      (R' 1) (R' 2) hcol' 0 (by decide) hb0.1 hb0.2.1 hb0.2.2
      (fun w hw => absurd hw (Finset.notMem_empty w)) false (by decide) t₂ (ht₂ _) rfl rfl rfl rfl
      (w' 1) (w' 2) rfl rfl ?_
    intro x hx
    fin_cases x <;>
      simp [oneFourThreeKeys, oneFourThreeHeight, oneFourEnd, Fin.exists_fin_two] at hx ⊢
  · refine hasSlabValue_oneFour_coupon (hp := hp') (Lc := []) (Rc := [(v, true)])
      (R' 2) (R' 3) hcol' 3 (by decide) hb3.1 hb3.2.1 hb3.2.2
      (fun w hw => absurd hw (Finset.notMem_empty w)) true (by decide) t₃ (ht₃ _) rfl rfl rfl rfl
      (w' 2) (w' 3) rfl rfl ?_
    intro x hx
    fin_cases x <;>
      simp [oneFourThreeKeys, oneFourThreeHeight, oneFourEnd, Fin.exists_fin_two] at hx ⊢

end DefectTQFT.MoveBall

end
