/-
Operators on a row with marked slots, realised by one graph beside straight slots.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.SlotExpression
import Canon.Lemmas.RibbonGraph.MovingIso
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value

/-!
# Families of operators realised beside straight slots

Let the centred boundaries `B col` consist of fixed points and of one point for each slot,
coloured by simple objects that depend on `col`.  Every family of operators on their objects is a
combination, with coefficients independent of `col`, of values of diagrams that consist of a
figure independent of `col` and of straight ribbons at the slots.

The boundaries are moved to rows with the fixed points first, there the family is a combination
of insertions, and the ribbons of the slots are straightened at the end.

## Main definitions

* `FieldTheoryResults.Orbifold.slotSpot`: the places in the row of the slots.

## Main results

* `FieldTheoryResults.Orbifold.exists_slotDiagrams`: the realisation.
-/

open CategoryTheory MonoidalCategory TensorCat Set RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} {n : ℕ}

/-- The place of an entry of the row of the slots. -/
def slotSpot : ∀ {m : ℕ}, Fin m → ℝ × ℝ
  | 0, i => i.elim0
  | _ + 1, i => Fin.cases (Block.lHalf.app (1 / 2, 1 / 2))
      (fun j => Block.rHalf.app (slotSpot j)) i

/-- The places are in the square, on the middle line. -/
theorem slotSpot_mem : ∀ {m : ℕ} (i : Fin m), slotSpot i ∈ openSquare ∧ (slotSpot i).1 = 1 / 2
  | 0, i => i.elim0
  | m + 1, i => by
    induction i using Fin.cases with
    | zero =>
      norm_num [slotSpot, Block.lHalf, Block.app_rect, openSquare]
    | succ j =>
      obtain ⟨h, e⟩ := slotSpot_mem j
      refine ⟨Block.isRect_rHalf.app_mem h, ?_⟩
      simp only [slotSpot, Fin.cases_succ, Block.rHalf, Block.app_rect, e]
      norm_num

/-- The places stand in the order of the row. -/
theorem slotSpot_lt : ∀ {m : ℕ} {i j : Fin m}, i < j → (slotSpot i).2 < (slotSpot j).2
  | 0, i, _, _ => i.elim0
  | m + 1, i, j, h => by
    induction j using Fin.cases with
    | zero => exact absurd h (Fin.not_lt_zero i)
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        simp only [slotSpot, Fin.cases_succ, Fin.cases_zero, Block.lHalf, Block.rHalf,
          Block.app_rect]
        linarith [(slotSpot_mem j).1.2.1]
      | succ i =>
        simp only [slotSpot, Fin.cases_succ, Block.rHalf, Block.app_rect]
        linarith [slotSpot_lt (Fin.succ_lt_succ_iff.1 h)]

/-- Different entries have different places. -/
theorem slotSpot_injective {m : ℕ} : Function.Injective (slotSpot : Fin m → ℝ × ℝ) := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd (congrArg Prod.snd h) (slotSpot_lt hij).ne
  · exact hij
  · exact absurd (congrArg Prod.snd h) (slotSpot_lt hij).ne'

/-- The points of the row of the slots. -/
theorem pts_boundary_slotRow : ∀ {m : ℕ} (v : Fin m → C × Bool),
    (boundary (slotRow v)).pts = range fun i => (slotSpot i, ((1 : ℝ), (0 : ℝ)), v i)
  | 0, v => by
    show (Boundary.empty : Boundary C).pts = _
    simp [Boundary.empty]
  | m + 1, v => by
    show Boundary.movePt Block.lHalf '' (point (v 0)).pts ∪
      Boundary.movePt Block.rHalf '' (boundary (slotRow fun i => v i.succ)).pts = _
    rw [pts_boundary_slotRow, ← range_comp]
    ext z
    simp only [mem_union, mem_range, Fin.exists_fin_succ, point, image_singleton,
      mem_singleton_iff, Function.comp_apply, slotSpot, Fin.cases_zero, Fin.cases_succ,
      Boundary.movePt, Block.lHalf, Block.rHalf, Block.lin_rect, mul_one, mul_zero]
    exact or_congr ⟨fun h => h.symm, fun h => h.symm⟩ Iff.rfl

/-- The places of the slots in their marked row. -/
theorem place_slotsMarked (d : Bool) : ∀ {m : ℕ} (e : Fin m → Fin n), StrictMono e →
    ∀ i, (slotsMarked d e : MarkedRow C n).place (e i) = slotSpot i
  | 0, _, _, i => i.elim0
  | m + 1, e, he, i => by
    show ((MarkedRow.slot (C := C) d (e 0)).tensor
      (slotsMarked d fun j => e j.succ)).place (e i) = _
    induction i using Fin.cases with
    | zero =>
      rw [MarkedRow.place_tensor_of_mem (show e 0 ∈ ({e 0} : Set (Fin n)) from rfl)]
      rfl
    | succ i =>
      rw [MarkedRow.place_tensor_of_notMem (show e i.succ ∉ ({e 0} : Set (Fin n)) from
          fun h => Fin.succ_ne_zero i (he.injective h)),
        place_slotsMarked d (fun j => e j.succ) (fun a b h => he (Fin.succ_lt_succ_iff.2 h)) i]
      rfl

variable [Category.{v} C]

/-- The figure of points that move, the last `n` of them slots framed by the first coordinate
direction, has slot lines. -/
theorem hasSlotLines_movingPoints {κ : Type*} {p : ℕ} {d : Bool} (colour : κ → Fin n → C)
    (W : κ → MovingPoints (Fin (p + n)) C) (pos : Fin (p + n) → ℝ → ℝ × ℝ)
    (v : Fin p → C × Bool) (hpos : ∀ x i, (W x).pos i = pos i)
    (hframe : ∀ x i t, (W x).frame i t = (1, 0))
    (hcol : ∀ x i, ((W x).colour i, (W x).dir i) = Fin.append v (fun j => (colour x j, d)) i)
    (hsmooth : ∀ i, ContDiff ℝ ∞ (pos i)) (hmem : ∀ i t, pos i t ∈ openSquare)
    (hord : ∀ i j : Fin n, i < j → ∀ t, (pos (Fin.natAdd p i) t).2 < (pos (Fin.natAdd p j) t).2)
    (hrest : ∃ η > 0, ∀ i t, (t ≤ η → pos i t = pos i 0) ∧ (1 - η ≤ t → pos i t = pos i 1)) :
    HasSlotLines d colour univ (fun j => pos (Fin.natAdd p j) 0)
      (fun j => pos (Fin.natAdd p j) 1) fun x => (W x).figure := by
  obtain ⟨η, hη, hr⟩ := hrest
  refine ⟨⨆ i : Fin p, lineFigure (pos (Fin.castAdd n i)) (outward (v i).2) (v i).1,
    fun j => pos (Fin.natAdd p j), fun j _ => ⟨hsmooth _, hmem _, η, hη, fun z hz => (hr _ z).1 hz,
      fun z hz => (hr _ z).2 hz⟩, fun i _ j _ h => hord i j h, fun x => ?_⟩
  have hline : ∀ i, curveFigure ((W x).curve i) ((W x).normal i) (outward ((W x).dir i))
      ((W x).colour i) = lineFigure (pos i) (outward ((W x).dir i)) ((W x).colour i) := by
    intro i
    rw [lineFigure]
    congr 1
    · funext s
      simp [MovingPoints.curve, hpos]
    · funext s
      simp [MovingPoints.normal, hframe]
  have hl : ∀ i : Fin p, ((W x).colour (Fin.castAdd n i), (W x).dir (Fin.castAdd n i)) = v i :=
    fun i => (hcol x _).trans (Fin.append_left _ _ i)
  have hr' : ∀ j : Fin n,
      ((W x).colour (Fin.natAdd p j), (W x).dir (Fin.natAdd p j)) = (colour x j, d) :=
    fun j => (hcol x _).trans (Fin.append_right _ _ j)
  show (W x).figure = _
  rw [MovingPoints.figure_eq_iSup_curveFigure]
  simp only [hline]
  refine le_antisymm (iSup_le fun i => ?_) (sup_le (iSup_le fun i => ?_)
    (iSup₂_le fun j _ => ?_))
  · induction i using Fin.addCases with
    | left i =>
      refine le_sup_of_le_left (le_iSup_of_le i (le_of_eq ?_))
      rw [← hl i]
    | right j =>
      refine le_sup_of_le_right (le_iSup₂_of_le j (mem_univ _) (le_of_eq ?_))
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hr' j)
      simp only at e₁ e₂
      rw [e₁, e₂]
  · refine le_iSup_of_le (Fin.castAdd n i) (le_of_eq ?_)
    rw [← hl i]
  · refine le_iSup_of_le (Fin.natAdd p j) (le_of_eq ?_)
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hr' j)
    simp only at e₁ e₂
    rw [e₁, e₂]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- A diagram of moving points between boundaries with the points of its ends. -/
theorem exists_movingDiagram {k : ℕ} (W : MovingPoints (Fin k) C) {X Y : Boundary C}
    (hX : X.pts = (W.boundary 0).pts) (hY : Y.pts = (W.boundary 1).pts) :
    ∃ E : Diagram X Y, E.figure = W.figure := by
  obtain rfl : X = W.boundary 0 := Boundary.eq_of_pts_eq hX
  obtain rfl : Y = W.boundary 1 := Boundary.eq_of_pts_eq hY
  exact ⟨W.diagram, MovingPoints.figure_diagram W⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The positions of fixed points that pass the slots, each at a depth of its own. -/
theorem exists_passingPaths {p : ℕ} (x y : Fin p → ℝ × ℝ) (a b : Fin n → ℝ × ℝ)
    (hx : ∀ i, x i ∈ openSquare ∧ (x i).1 = 1 / 2) (hy : ∀ i, y i ∈ openSquare ∧ (y i).1 = 1 / 2)
    (ha : ∀ j, a j ∈ openSquare ∧ (a j).1 = 1 / 2) (hb : ∀ j, b j ∈ openSquare ∧ (b j).1 = 1 / 2)
    (hxa : Function.Injective (Fin.append x a)) (hyb : Function.Injective (Fin.append y b))
    (hao : ∀ i j, i < j → (a i).2 < (a j).2) (hbo : ∀ i j, i < j → (b i).2 < (b j).2) :
    ∃ pos : Fin (p + n) → ℝ → ℝ × ℝ, (∀ i, ContDiff ℝ ∞ (pos i)) ∧
      (∀ i t, pos i t ∈ openSquare) ∧ (∀ i j t, pos i t = pos j t → i = j) ∧
      (∀ i j : Fin n, i < j → ∀ t, (pos (Fin.natAdd p i) t).2 < (pos (Fin.natAdd p j) t).2) ∧
      (∀ i, pos i 0 = Fin.append x a i ∧ pos i 1 = Fin.append y b i) ∧
      ∃ η > 0, ∀ i t, (t ≤ η → pos i t = pos i 0) ∧ (1 - η ≤ t → pos i t = pos i 1) := by
  let s : ℝ → ℝ := smoothStep (1 / 3) (2 / 3)
  let β : ℝ → ℝ := fun t => smoothStep (1 / 6) (1 / 3) t - smoothStep (2 / 3) (5 / 6) t
  let h : Fin (p + n) → ℝ := Fin.append (fun i => ((i : ℕ) + 1 : ℝ) / (4 * ((p : ℝ) + 1))) 0
  let X : Fin (p + n) → ℝ × ℝ := Fin.append x a
  let Y : Fin (p + n) → ℝ × ℝ := Fin.append y b
  let pos : Fin (p + n) → ℝ → ℝ × ℝ := fun i t =>
    (1 / 2 + h i * β t, (1 - s t) * (X i).2 + s t * (Y i).2)
  have hX : ∀ i, X i ∈ openSquare ∧ (X i).1 = 1 / 2 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa [X] using hx i
    | right j => simpa [X] using ha j
  have hY : ∀ i, Y i ∈ openSquare ∧ (Y i).1 = 1 / 2 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa [Y] using hy i
    | right j => simpa [Y] using hb j
  have hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1 / 4 := fun i => by
    induction i using Fin.addCases with
    | left i =>
      simp only [h, Fin.append_left]
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have : ((i : ℕ) : ℝ) ≤ p := by exact_mod_cast i.2.le
      linarith
    | right j => simp [h]
  have hβ : ∀ t, 0 ≤ β t ∧ β t ≤ 1 := fun t => by
    refine ⟨?_, by
      simp only [β]
      linarith [smoothStep_le_one (1 / 6) (1 / 3) t, smoothStep_nonneg (2 / 3) (5 / 6) t]⟩
    simp only [β]
    rcases le_total t (2 / 3) with ht | ht
    · rw [smoothStep_of_le (by norm_num) ht, sub_zero]
      exact smoothStep_nonneg _ _ _
    · rw [smoothStep_of_ge (by norm_num) (by linarith : (1 : ℝ) / 3 ≤ t)]
      linarith [smoothStep_le_one (2 / 3) (5 / 6) t]
  have hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1 := fun t => ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hends : ∀ t, β t = 1 ∨ s t = 0 ∨ s t = 1 := fun t => by
    rcases le_total t (1 / 3) with ht | ht
    · exact Or.inr (Or.inl (smoothStep_of_le (by norm_num) ht))
    · rcases le_total t (2 / 3) with ht' | ht'
      · refine Or.inl ?_
        show smoothStep (1 / 6) (1 / 3) t - smoothStep (2 / 3) (5 / 6) t = 1
        rw [smoothStep_of_ge (by norm_num) ht, smoothStep_of_le (by norm_num) ht', sub_zero]
      · exact Or.inr (Or.inr (smoothStep_of_ge (by norm_num) ht'))
  have h0 : ∀ t ≤ 1 / 6, ∀ i, pos i t = X i := fun t ht i => by
    have e₁ : s t = 0 := smoothStep_of_le (by norm_num) (by linarith)
    have e₂ : β t = 0 := by
      show smoothStep (1 / 6) (1 / 3) t - smoothStep (2 / 3) (5 / 6) t = 0
      rw [smoothStep_of_le (by norm_num) ht, smoothStep_of_le (by norm_num) (by linarith),
        sub_zero]
    refine Prod.ext ?_ ?_ <;> simp [pos, e₁, e₂, (hX i).2]
  have h1 : ∀ t, 5 / 6 ≤ t → ∀ i, pos i t = Y i := fun t ht i => by
    have e₁ : s t = 1 := smoothStep_of_ge (by norm_num) (by linarith)
    have e₂ : β t = 0 := by
      show smoothStep (1 / 6) (1 / 3) t - smoothStep (2 / 3) (5 / 6) t = 0
      rw [smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) ht,
        sub_self]
    refine Prod.ext ?_ ?_ <;> simp [pos, e₁, e₂, (hY i).2]
  have hpos : ∀ i j : Fin n, i < j → ∀ t,
      (pos (Fin.natAdd p i) t).2 < (pos (Fin.natAdd p j) t).2 := fun i j hij t => by
    simp only [pos, X, Y, Fin.append_right]
    rcases eq_or_lt_of_le (hs t).1 with e | e
    · rw [← e]; linarith [hao i j hij]
    · nlinarith [mul_pos e (sub_pos.2 (hbo i j hij)),
        mul_nonneg (sub_nonneg.2 (hs t).2) (sub_pos.2 (hao i j hij)).le]
  refine ⟨pos, fun i => ?_, fun i t => ?_, fun i j t hij => ?_, hpos,
    fun i => ⟨h0 0 (by norm_num) i, h1 1 (by norm_num) i⟩, 1 / 6, by norm_num, fun i t => ⟨
      fun ht => (h0 t ht i).trans (h0 0 (by norm_num) i).symm,
      fun ht => (h1 t (by linarith) i).trans (h1 1 (by norm_num) i).symm⟩⟩
  · exact (contDiff_const.add (contDiff_const.mul
      ((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)))).prodMk
      (((contDiff_const.sub (contDiff_smoothStep _ _)).mul contDiff_const).add
        ((contDiff_smoothStep _ _).mul contDiff_const))
  · have h₁ := mul_nonneg (hh i).1 (hβ t).1
    have h₂ := mul_le_mul (hh i).2 (hβ t).2 (hβ t).1 (by norm_num)
    exact ⟨⟨show 0 < 1 / 2 + h i * β t by linarith, show 1 / 2 + h i * β t < 1 by linarith⟩,
      MovingPoints.combo_mem_Ioo (hX i).1.2 (hY i).1.2 (hs t).1 (hs t).2⟩
  · simp only [pos, Prod.mk.injEq, add_right_inj] at hij
    rcases hends t with e | e | e
    · have hij' := hij.1
      rw [e, mul_one, mul_one] at hij'
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [h, Fin.append_left] at hij'
          rw [div_left_inj' (by positivity), add_left_inj, Nat.cast_inj] at hij'
          rw [Fin.ext hij']
        | right j =>
          simp only [h, Fin.append_left, Fin.append_right, Pi.zero_apply] at hij'
          exact absurd hij' (by positivity)
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [h, Fin.append_left, Fin.append_right, Pi.zero_apply] at hij'
          exact absurd hij'.symm (by positivity)
        | right j =>
          rcases lt_trichotomy i j with hlt | rfl | hlt
          · exact absurd hij.2 (hpos i j hlt t).ne
          · rfl
          · exact absurd hij.2.symm (hpos j i hlt t).ne
    · rw [e] at hij
      exact hxa (Prod.ext ((hX i).2.trans (hX j).2.symm) (by simpa using hij.2))
    · rw [e] at hij
      exact hyb (Prod.ext ((hY i).2.trans (hY j).2.symm) (by simpa using hij.2))

/-- **The slots are carried to other places** by diagrams with slot lines, each followed by its
reverse being the identity in value. -/
theorem exists_carry (hθ : IsRibbon θ) {κ : Type*} {p : ℕ} {d : Bool} (colour : κ → Fin n → C)
    (v : Fin p → C × Bool) (x y : Fin p → ℝ × ℝ) (a b : Fin n → ℝ × ℝ)
    (hx : ∀ i, x i ∈ openSquare ∧ (x i).1 = 1 / 2) (hy : ∀ i, y i ∈ openSquare ∧ (y i).1 = 1 / 2)
    (ha : ∀ j, a j ∈ openSquare ∧ (a j).1 = 1 / 2) (hb : ∀ j, b j ∈ openSquare ∧ (b j).1 = 1 / 2)
    (hxa : Function.Injective (Fin.append x a)) (hyb : Function.Injective (Fin.append y b))
    (hao : ∀ i j, i < j → (a i).2 < (a j).2) (hbo : ∀ i j, i < j → (b i).2 < (b j).2)
    {X Y : κ → Boundary C} (hXc : ∀ z, (X z).IsCentred) (hYc : ∀ z, (Y z).IsCentred)
    (hX : ∀ z, (X z).pts = range fun i => (Fin.append x a i, ((1 : ℝ), (0 : ℝ)),
      Fin.append v (fun j => (colour z j, d)) i))
    (hY : ∀ z, (Y z).pts = range fun i => (Fin.append y b i, ((1 : ℝ), (0 : ℝ)),
      Fin.append v (fun j => (colour z j, d)) i)) :
    ∃ (E : ∀ z, Diagram (X z) (Y z)) (E' : ∀ z, Diagram (Y z) (X z)),
      HasSlotLines d colour univ a b (fun z => (E z).figure) ∧
      HasSlotLines d colour univ b a (fun z => (E' z).figure) ∧
      ∀ z, (E z).presentedVal hθ (hXc z) (hYc z) ≫ (E' z).presentedVal hθ (hYc z) (hXc z) =
        𝟙 _ := by
  obtain ⟨pos, hsm, hmem, hinj, hord, hend, η, hη, hrest⟩ :=
    exists_passingPaths x y a b hx hy ha hb hxa hyb hao hbo
  let W : κ → MovingPoints (Fin (p + n)) C := fun z =>
    { pos := pos
      frame := fun _ _ => (1, 0)
      colour := fun i => (Fin.append v (fun j => (colour z j, d)) i).1
      dir := fun i => (Fin.append v (fun j => (colour z j, d)) i).2
      pos_contDiff := hsm
      frame_contDiff := fun _ => contDiff_const
      pos_mem := hmem
      frame_ne_zero := fun _ _ => by simp
      pos_injective := hinj
      const_near := ⟨η, hη, fun i t =>
        ⟨fun h => ⟨(hrest i t).1 h, rfl⟩, fun h => ⟨(hrest i t).2 h, rfl⟩⟩⟩ }
  have h0 : ∀ z, (X z).pts = ((W z).boundary 0).pts := fun z => by
    rw [hX z]
    simp only [MovingPoints.boundary, W, (hend _).1]
  have h1 : ∀ z, (Y z).pts = ((W z).boundary 1).pts := fun z => by
    rw [hY z]
    simp only [MovingPoints.boundary, W, (hend _).2]
  choose E hE using fun z => exists_movingDiagram (W z) (h0 z) (h1 z)
  choose E' hE' using fun z => exists_movingDiagram (W z).rev (X := Y z) (Y := X z)
    ((h1 z).trans (by simp [MovingPoints.boundary, MovingPoints.rev]))
    ((h0 z).trans (by simp [MovingPoints.boundary, MovingPoints.rev]))
  refine ⟨E, E', ?_, ?_, fun z => ?_⟩
  · have h := hasSlotLines_movingPoints colour W pos v (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) hsm hmem hord ⟨η, hη, hrest⟩
    simp only [(hend _).1, (hend _).2, Fin.append_right] at h
    simpa only [hE] using h
  · have h := hasSlotLines_movingPoints colour (fun z => (W z).rev) (fun i t => pos i (1 - t)) v
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun i => (hsm i).comp (contDiff_const.sub contDiff_id)) (fun i t => hmem i _)
      (fun i j hij t => hord i j hij _) ⟨η, hη, fun i t =>
        ⟨fun ht => by simpa using (hrest i (1 - t)).2 (by linarith),
          fun ht => by simpa using (hrest i (1 - t)).1 (by linarith)⟩⟩
    simp only [sub_zero, sub_self, (hend _).1, (hend _).2, Fin.append_right] at h
    simpa only [hE'] using h
  · have : MonoidalLinear ℤ C :=
      ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
    have hev := isCentredEvaluation_presentedVal hθ
    have h := congrArg (hev.evalHom ℤ (hXc z) (hXc z))
      (MovingPoints.stackHom_toHom_rev ℤ (W z) (h0 z) (hE z) (hE' z))
    rwa [hev.evalHom_stackHom ℤ (hXc z) (hYc z) (hXc z), hev.evalHom_toHom, hev.evalHom_toHom,
      hev.evalHom_idHom] at h

/-- **Straightening slot lines**: figures with slot lines from points to themselves are carried
by one motion to figures with straight slot lines, and the values are kept. -/
theorem HasSlotLines.exists_straight (hθ : IsRibbon θ) {κ : Type*} {d : Bool}
    {colour : κ → Fin n → C} {a : Fin n → ℝ × ℝ} {B : κ → Boundary C} (hB : ∀ z, (B z).IsCentred)
    {D : ∀ z, Diagram (B z) (B z)}
    (h : HasSlotLines d colour univ a a fun z => (D z).figure) :
    ∃ (G : Figure C) (E : ∀ z, Diagram (B z) (B z)), ∀ z,
      (E z).figure = G ⊔ ⨆ j, lineFigure (fun _ => a j) (outward d) (colour z j) ∧
        (E z).presentedVal hθ (hB z) (hB z) = (D z).presentedVal hθ (hB z) (hB z) := by
  obtain ⟨G, c, hc, hord, hfig⟩ := h
  have hev : ∀ j, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ z, (z ≤ η ∨ 1 - η ≤ z) → c j z = a j := fun j => by
    obtain ⟨-, -, η, hη, h0, h1⟩ := hc j (mem_univ j)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη)] with e he z hz
    rcases hz with hz | hz
    · exact h0 z (hz.trans (le_of_lt he))
    · exact h1 z (by linarith [show e < η from he])
  obtain ⟨η, hη, hη0⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  obtain ⟨Θ, -, -, -, hline, hval⟩ := exists_straighten (C := C) (c := c) (pt := a) hθ
    (fun j => (hc j (mem_univ j)).1) ⟨η, hη0, fun j z hz => hη j z hz⟩
    (fun j => (hc j (mem_univ j)).2.1) fun i j => hord i (mem_univ i) j (mem_univ j)
  choose E hE hEv using fun z => hval (hB z) (hB z) (D z)
  refine ⟨G.map Θ, E, fun z => ⟨?_, hEv z⟩⟩
  rw [hE z]
  show Figure.map Θ (D z).figure = _
  rw [show (D z).figure = _ from hfig z, Figure.map_sup, map_iSup_mem]
  simp only [mem_univ, iSup_pos, hline]

section Modular

variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C] [IsAlgClosed k]
  [Fintype (SimpleClass C)]

/-- **Every family of operators is realised beside straight slots.**  For centred boundaries
`B col` with fixed points and slot points `a j` coloured `S (col j)`, with pairwise non-isomorphic
simple objects at the slots, every family `F col` is a combination of the values of diagrams made
of figures `G r` independent of `col` and of straight ribbons at the slots. -/
theorem exists_slotDiagrams (hθ : IsModular k θ) {ι : Type*} [Fintype ι] (S : ι → C) (d : Bool)
    [∀ i, Simple (signedObj (S i, d))]
    (hS : ∀ i j, i ≠ j → IsEmpty (signedObj (S i, d) ≅ signedObj (S j, d)))
    (a : Fin n → ℝ × ℝ) (hao : ∀ i j, i < j → (a i).2 < (a j).2)
    {P₀ : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)} (hP₀ : ∀ z ∈ P₀, ∀ j, z.1 ≠ a j)
    {B : (Fin n → ι) → Boundary C} (hB : ∀ col, (B col).IsCentred)
    (hpts : ∀ col, (B col).pts =
      P₀ ∪ range fun j => (a j, ((1 : ℝ), (0 : ℝ)), S (col j), d))
    (F : ∀ col, (B col).evalObj ⟶ (B col).evalObj) :
    ∃ (N : ℕ) (c : Fin N → k) (G : Fin N → Figure C)
      (D : Fin N → ∀ col, Diagram (B col) (B col)),
      (∀ r col, (D r col).figure =
        G r ⊔ ⨆ j, lineFigure (fun _ => a j) (outward d) (S (col j))) ∧
      ∀ col, F col = ∑ r, c r • (D r col).presentedVal hθ.1.2 (hB col) (hB col) := by
  classical
  rcases isEmpty_or_nonempty (Fin n → ι) with he | ⟨⟨col₀⟩⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, fun r => r.elim0, fun r => r.elim0, fun col => he.elim col⟩
  -- the fixed points
  have hsub : P₀ ⊆ (B col₀).pts := fun z hz => by
    rw [hpts]
    exact Or.inl hz
  have := ((B col₀).finite.subset hsub).fintype
  let p := Fintype.card P₀
  let e : Fin p ≃ P₀ := (Fintype.equivFin P₀).symm
  let x : Fin p → ℝ × ℝ := fun i => (e i).1.1
  let v : Fin p → C × Bool := fun i => (e i).1.2.2
  have hxc : ∀ i, x i ∈ openSquare ∧ (x i).1 = 1 / 2 := fun i =>
    ⟨(B col₀).mem_openSquare _ (hsub (e i).2), ((hB col₀) _ (hsub (e i).2)).1⟩
  have hac : ∀ j, a j ∈ openSquare ∧ (a j).1 = 1 / 2 := fun j => by
    have hm : (a j, ((1 : ℝ), (0 : ℝ)), S (col₀ j), d) ∈ (B col₀).pts := by
      rw [hpts]
      exact Or.inr ⟨j, rfl⟩
    exact ⟨(B col₀).mem_openSquare _ hm, (hB col₀ _ hm).1⟩
  have hxa : Function.Injective (Fin.append x a) := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at hij
        rw [e.injective (Subtype.ext ((B col₀).position_injective _ (hsub (e i).2) _
          (hsub (e j).2) hij))]
      | right j =>
        simp only [Fin.append_left, Fin.append_right] at hij
        exact absurd hij (hP₀ _ (e i).2 j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at hij
        exact absurd hij.symm (hP₀ _ (e j).2 i)
      | right j =>
        simp only [Fin.append_right] at hij
        rcases lt_trichotomy i j with h | rfl | h
        · exact absurd (congrArg Prod.snd hij) (hao i j h).ne
        · rfl
        · exact absurd (congrArg Prod.snd hij) (hao j i h).ne'
  -- the rows with the fixed points first
  let L : FreeMonoidalCategory (C × Bool) := slotRow v
  let col' : (Fin n → ι) → Fin n → C := fun col j => S (col j)
  let y : Fin p → ℝ × ℝ := fun i => Block.lHalf.app (slotSpot i)
  let b : Fin n → ℝ × ℝ := fun j => Block.rHalf.app (slotSpot j)
  let R : (Fin n → ι) → FreeMonoidalCategory (C × Bool) := fun col =>
    L.tensor (slotRow fun j => (col' col j, d))
  have hyc : ∀ i, y i ∈ openSquare ∧ (y i).1 = 1 / 2 := fun i =>
    ⟨Block.isRect_lHalf.app_mem (slotSpot_mem i).1, by
      simp [y, Block.lHalf, Block.app_rect, (slotSpot_mem i).2]⟩
  have hbc : ∀ j, b j ∈ openSquare ∧ (b j).1 = 1 / 2 := fun j =>
    ⟨Block.isRect_rHalf.app_mem (slotSpot_mem j).1, by
      simp [b, Block.rHalf, Block.app_rect, (slotSpot_mem j).2]⟩
  have hyb : Function.Injective (Fin.append y b) := by
    have key : ∀ i j, y i ≠ b j := fun i j h => by
      have := congrArg Prod.snd h
      simp only [y, b, Block.lHalf, Block.rHalf, Block.app_rect] at this
      linarith [(slotSpot_mem i).1.2.2, (slotSpot_mem j).1.2.1]
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, y, Block.lHalf, Block.app_rect, Prod.mk.injEq] at hij
        exact congrArg (Fin.castAdd n)
          (slotSpot_injective (Prod.ext (by linarith [hij.1]) (by linarith [hij.2])))
      | right j =>
        simp only [Fin.append_left, Fin.append_right] at hij
        exact absurd hij (key i j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at hij
        exact absurd hij.symm (key j i)
      | right j =>
        simp only [Fin.append_right, b, Block.rHalf, Block.app_rect, Prod.mk.injEq] at hij
        exact congrArg (Fin.natAdd p)
          (slotSpot_injective (Prod.ext (by linarith [hij.1]) (by linarith [hij.2])))
  have hbo : ∀ i j, i < j → (b i).2 < (b j).2 := fun i j h => by
    simp only [b, Block.rHalf, Block.app_rect]
    linarith [slotSpot_lt h]
  have hXp : ∀ col, (B col).pts = range fun i => (Fin.append x a i, ((1 : ℝ), (0 : ℝ)),
      Fin.append v (fun j => (col' col j, d)) i) := fun col => by
    rw [hpts col]
    ext z
    simp only [mem_union, mem_range]
    constructor
    · rintro (hz | ⟨j, rfl⟩)
      · refine ⟨Fin.castAdd n (e.symm ⟨z, hz⟩), ?_⟩
        simp [x, v, Prod.ext_iff, ((hB col₀) z (hsub hz)).2]
      · exact ⟨Fin.natAdd p j, by simp [col']⟩
    · rintro ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i =>
        refine Or.inl ?_
        convert (e i).2 using 1
        simp [x, v, Prod.ext_iff, ((hB col₀) _ (hsub (e i).2)).2]
      | right j => exact Or.inr ⟨j, by simp [col']⟩
  have hYp : ∀ col, (boundary (R col)).pts = range fun i => (Fin.append y b i,
      ((1 : ℝ), (0 : ℝ)), Fin.append v (fun j => (col' col j, d)) i) := fun col => by
    show Boundary.movePt Block.lHalf '' (boundary (slotRow v)).pts ∪
      Boundary.movePt Block.rHalf '' (boundary (slotRow fun j => (col' col j, d))).pts = _
    rw [pts_boundary_slotRow, pts_boundary_slotRow, ← range_comp, ← range_comp]
    ext z
    simp only [mem_union, mem_range, Function.comp_apply, Boundary.movePt]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Fin.castAdd n i, by simp [y, Block.lHalf, Block.lin_rect]⟩
      · exact ⟨Fin.natAdd p j, by simp [b, Block.rHalf, Block.lin_rect]⟩
    · rintro ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i, by simp [y, Block.lHalf, Block.lin_rect]⟩
      | right j => exact Or.inr ⟨j, by simp [b, Block.rHalf, Block.lin_rect]⟩
  have hYc : ∀ col, (boundary (R col)).IsCentred := fun col => isCentred_boundary _
  obtain ⟨E, E', hEl, hE'l, hEE'⟩ := exists_carry hθ.1.2 col' v x y a b hxc hyc hac hbc hxa hyb
    hao hbo hB hYc hXp hYp
  -- the operators on these rows
  let T : ι → C := fun i => signedObj (S i, d)
  let J : ∀ col, (boundary (R col)).evalObj ≅ obj L ⊗ slotsObj (T ∘ col) := fun col =>
    rowEval (R col) ≪≫
      whiskerLeftIso (obj L) (eqToIso (obj_slotRow fun j => (col' col j, d)))
  let F' : ∀ col, obj L ⊗ slotsObj (T ∘ col) ⟶ obj L ⊗ slotsObj (T ∘ col) := fun col =>
    (J col).inv ≫ (E' col).presentedVal hθ.1.2 (hYc col) (hB col) ≫ F col ≫
      (E col).presentedVal hθ.1.2 (hB col) (hYc col) ≫ (J col).hom
  let κ := (Fin n → ι) × (Fin n → SimpleClass C)
  let e' : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let coef : κ → k := fun r => (∏ j, ribbonScalarDim k θ (T (r.1 j)) / premodularDim k θ) *
    ∏ j, ribbonScalarDim k θ (r.2 j).out
  -- the diagrams
  have hthread : ∀ r : κ, HasSlotLines d col' univ b b fun col =>
      (insertExpr θ L (fun j => (col' col j, d)) (fun j => (r.2 j).out) (T ∘ r.1)
        (F' r.1)).figure := by
    intro r
    obtain ⟨-, G, c, hc, hord, hfig⟩ := isThreaded_insertExpr (n := n) (d := d) θ L
      (fun j => (r.2 j).out) (T ∘ r.1) (F' r.1) id strictMono_id
    have hs : ((MarkedRow.fixed L).tensor (slotsMarked d (id : Fin n → Fin n)) :
        MarkedRow C n).slots = univ := by
      show ∅ ∪ (slotsMarked (C := C) d (id : Fin n → Fin n)).slots = univ
      rw [slots_slotsMarked, range_id, union_univ]
    have hp : ∀ j, ((MarkedRow.fixed L).tensor (slotsMarked d (id : Fin n → Fin n)) :
        MarkedRow C n).place j = b j := fun j => by
      rw [MarkedRow.place_tensor_of_notMem (by simp [MarkedRow.fixed]),
        show (slotsMarked (C := C) d (id : Fin n → Fin n)).place j = slotSpot j from
          place_slotsMarked d id strictMono_id j]
    rw [hs] at hc hord
    refine ⟨G, c, fun j hj => hp j ▸ hc j hj, hord, fun col => ?_⟩
    have := hfig (col' col)
    simp only [id_eq, hs] at this
    exact this
  choose T₀ hT₀ using fun (r : κ) col => isDrawn (insertExpr θ L (fun j => (col' col j, d))
    (fun j => (r.2 j).out) (T ∘ r.1) (F' r.1))
  have hstack : ∀ (r : κ) col, ∃ D : Diagram (B col) (B col),
      D.figure = ((E col).figure.map (squeeze false) ⊔
          (T₀ r col).figure.map (squeeze true)).map (squeeze false) ⊔
        (E' col).figure.map (squeeze true) ∧
      D.presentedVal hθ.1.2 (hB col) (hB col) =
        ((E col).presentedVal hθ.1.2 (hB col) (hYc col) ≫
          (T₀ r col).presentedVal hθ.1.2 (hYc col) (hYc col)) ≫
        (E' col).presentedVal hθ.1.2 (hYc col) (hB col) := by
    intro r col
    obtain ⟨S₁, hS₁⟩ := (E col).exists_isStack (T₀ r col)
    obtain ⟨S₂, hS₂⟩ := S₁.exists_isStack (E' col)
    refine ⟨S₂, ?_, ?_⟩
    · have e₁ : S₁.figure = (E col).figure.map (squeeze false) ⊔
          (T₀ r col).figure.map (squeeze true) := Prod.ext hS₁.1 hS₁.2
      rw [show S₂.figure = S₁.figure.map (squeeze false) ⊔ (E' col).figure.map (squeeze true) from
        Prod.ext hS₂.1 hS₂.2, e₁]
    · rw [hS₂.presentedVal_eq hθ.1.2 (hB col) (hYc col) (hB col),
        hS₁.presentedVal_eq hθ.1.2 (hB col) (hYc col) (hYc col)]
  choose D hD hDv using hstack
  have hlines : ∀ r, HasSlotLines d col' univ a a fun col => (D r col).figure := fun r => by
    simp only [hD, hT₀]
    exact (hEl.stack (hthread r)).stack hE'l
  choose G D' hD' using fun r => (hlines r).exists_straight hθ.1.2 hB
  refine ⟨Fintype.card κ, coef ∘ e', fun r => G (e' r), fun r => D' (e' r),
    fun r col => (hD' (e' r) col).1, fun col => ?_⟩
  have hval : ∀ r : κ, (D' r col).presentedVal hθ.1.2 (hB col) (hB col) =
      (E col).presentedVal hθ.1.2 (hB col) (hYc col) ≫ (J col).hom ≫
        insertSlots θ (fun j => (r.2 j).out) (T ∘ col) (T ∘ r.1) (F' r.1) ≫ (J col).inv ≫
          (E' col).presentedVal hθ.1.2 (hYc col) (hB col) := fun r => by
    have hv : (T₀ r col).presentedVal hθ.1.2 (hYc col) (hYc col) = _ :=
      hasValue_presentedVal hθ.1.2 _ (T₀ r col) (hT₀ r col)
    have assoc₇ : ∀ {P Q A A' : C} (f : P ⟶ Q) (g : Q ⟶ A) (h : A ⟶ A') (m : A' ⟶ A')
        (h' : A' ⟶ A) (g' : A ⟶ Q) (f' : Q ⟶ P),
        (f ≫ g ≫ (h ≫ m ≫ h') ≫ g') ≫ f' = f ≫ (g ≫ h) ≫ m ≫ (h' ≫ g') ≫ f' := by
      intros
      simp only [Category.assoc]
    rw [(hD' r col).2, hDv, hv, eval_insertExpr]
    exact assoc₇ _ _ _ _ _ _ _
  have hdist : ∀ {P Q : C} (f : P ⟶ Q) (m : κ → (Q ⟶ Q)) (f' : Q ⟶ P),
      f ≫ (∑ r, coef r • m r) ≫ f' = ∑ r, coef r • (f ≫ m r ≫ f') := by
    intros
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
  have hF : ∑ r : κ, coef r • insertSlots θ (fun j => (r.2 j).out) (T ∘ col) (T ∘ r.1) (F' r.1) =
      F' col := by
    rw [Fintype.sum_prod_type, ← eq_sum_insertSlots hθ T hS F' col]
  show F col = ∑ r, coef (e' r) • (D' (e' r) col).presentedVal hθ.1.2 (hB col) (hB col)
  rw [e'.sum_comp fun r => coef r • (D' r col).presentedVal hθ.1.2 (hB col) (hB col)]
  calc F col = ((E col).presentedVal hθ.1.2 (hB col) (hYc col) ≫ (J col).hom) ≫ F' col ≫
        (J col).inv ≫ (E' col).presentedVal hθ.1.2 (hYc col) (hB col) := by
        simp [F', reassoc_of% (hEE' col), hEE' col]
    _ = _ := by
        rw [← hF, hdist]
        exact Finset.sum_congr rfl fun r _ =>
          congrArg (coef r • ·) ((Category.assoc _ _ _).trans (hval r).symm)

end Modular

end FieldTheoryResults.Orbifold

end
