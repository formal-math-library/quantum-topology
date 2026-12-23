/-
The crossings in the sketch of the sphere with two bulk insertions.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Cuts
import Canon.Lemmas.DefectTQFT.FRS.Sketch.LanedExpression

/-!
# The crossings of the two-point sphere

At the bottom the upper column of the south pole passes in front of the lower column of the north
pole.  At each pole the second ribbon of the pair passes in front of the lower column.  These
three windows read as braidings.

## Main results

* `DefectTQFT.FRS.SphereSketch.readsAs_sorting`: the crossing of the columns.
* `DefectTQFT.FRS.SphereSketch.readsAs_legSouth`, `DefectTQFT.FRS.SphereSketch.readsAs_legNorth`:
  the crossings of the second ribbons of the pairs.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open TangleB.RibbonCat (signedObj)
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

/-- Where a list is sorted by two functions, they order its members alike. -/
theorem lt_of_sorted {ι : Type*} {f g : ι → ℝ} {m : List ι}
    (hf : m.Pairwise fun i j => f i < f j) (hg : m.Pairwise fun i j => g i < g j) {i j : ι}
    (hi : i ∈ m) (hj : j ∈ m) (h : f i < f j) : g i < g j := by
  induction m with
  | nil => simp at hi
  | cons x m ih =>
    obtain ⟨hf₁, hf₂⟩ := List.pairwise_cons.1 hf
    obtain ⟨hg₁, hg₂⟩ := List.pairwise_cons.1 hg
    rcases List.mem_cons.1 hi with ei | hi <;> rcases List.mem_cons.1 hj with ej | hj
    · exact absurd (ej ▸ ei ▸ h) (lt_irrefl _)
    · exact ei ▸ hg₁ j hj
    · exact absurd (ej ▸ h) (hf₁ i hi).not_gt
    · exact ih hf₂ hg₂ hi hj

/-- Of two ribbons at one place the higher is the deeper. -/
theorem Ribbon.depth_lt_depth {s s' : Ribbon} {Z : ℝ} (hp : s.place Z = s'.place Z)
    (he : s.elevation Z < s'.elevation Z) : s.depth Z < s'.depth Z := by
  simp only [Ribbon.depth, drawDepth, hp]
  linarith

theorem columnPlace_north_true (Z : ℝ) (h : Z ≤ 4 / 5) : columnPlace true true Z = -8 := by
  rw [columnPlace, standPlace_of_le true true (segment_le_iff.2 (by
    simp only [poleLevel, scale, if_true]; linarith))]
  simp [bottomPlace, stand]
  ring

theorem columnPlace_south_false (Z : ℝ) (h : Z ≤ -(6 / 5)) :
    columnPlace false false Z = -5 + 2 * scale := by
  rw [columnPlace, standPlace_of_le false false (segment_le_iff.2 (by
    simp only [poleLevel, scale, Bool.false_eq_true, if_false]; linarith))]
  simp [bottomPlace, stand]
  ring

/-- The two columns which cross at the bottom, where they stand. -/
theorem sortedPlace_mem (Z : ℝ) (h : Z ≤ -2) :
    columnPlace true false Z ∈ Icc (-8 + 2 * scale) (-6) ∧
      columnPlace false true Z ∈ Icc (-7 : ℝ) (-5) := by
  have h0 : 0 ≤ sorted Z := Real.smoothTransition.nonneg _
  have h1 : sorted Z ≤ 1 := Real.smoothTransition.le_one _
  rw [columnPlace, columnPlace, standPlace_of_le true false (segment_le_iff.2 (by
      simp only [poleLevel, scale, if_true]; linarith)),
    standPlace_of_le false true (segment_le_iff.2 (by
      simp only [poleLevel, scale, Bool.false_eq_true, if_false]; linarith))]
  simp only [bottomPlace, stand, scale, Bool.false_eq_true, if_false, if_true, mem_Icc]
  constructor <;> constructor <;> nlinarith

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (A : C) [FrobeniusObj A] {l r : Bool → C}
  (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (a : 𝟙_ C ⟶ l true ⊗ l false)
  (c : 𝟙_ C ⟶ r true ⊗ r false) (e : ℝ ≃o ℝ) (he : ContDiff ℝ ∞ e)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The comparisons of the two products of four letters. -/
theorem tensorListIso_four (X Y Z W : C) :
    (tensorListIso signedObj [(X, true), (Y, true), (Z, true), (W, true)]).inv =
      (X ◁ Y ◁ Z ◁ (ρ_ W).hom : X ⊗ (Y ⊗ (Z ⊗ (W ⊗ 𝟙_ C))) ⟶ X ⊗ (Y ⊗ (Z ⊗ W))) ∧
    (tensorListIso signedObj [(X, true), (Y, true), (Z, true), (W, true)]).hom =
      (X ◁ Y ◁ Z ◁ (ρ_ W).inv : X ⊗ (Y ⊗ (Z ⊗ W)) ⟶ X ⊗ (Y ⊗ (Z ⊗ (W ⊗ 𝟙_ C)))) := by
  have h : (tensorListIso signedObj [(X, true), (Y, true), (Z, true), (W, true)]).hom =
      (X ◁ Y ◁ Z ◁ (ρ_ W).inv : X ⊗ (Y ⊗ (Z ⊗ W)) ⟶ X ⊗ (Y ⊗ (Z ⊗ (W ⊗ 𝟙_ C)))) := by
    show 𝟙 _ ≫ X ◁ (𝟙 _ ≫ Y ◁ (𝟙 _ ≫ Z ◁ ((ρ_ W).inv ≫ W ◁ 𝟙 (𝟙_ C)))) = _
    simp
  refine ⟨Iso.inv_ext ?_, h⟩
  rw [h]
  show X ◁ Y ◁ Z ◁ (ρ_ W).inv ≫ X ◁ Y ◁ Z ◁ (ρ_ W).hom = 𝟙 (X ⊗ (Y ⊗ (Z ⊗ W)))
  simp only [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The comparisons of the two products of six letters. -/
theorem tensorListIso_six (X₁ X₂ X₃ X₄ X₅ X₆ : C) :
    (tensorListIso signedObj
        [(X₁, true), (X₂, true), (X₃, true), (X₄, true), (X₅, true), (X₆, true)]).inv =
      (X₁ ◁ X₂ ◁ X₃ ◁ X₄ ◁ X₅ ◁ (ρ_ X₆).hom :
        X₁ ⊗ (X₂ ⊗ (X₃ ⊗ (X₄ ⊗ (X₅ ⊗ (X₆ ⊗ 𝟙_ C))))) ⟶
          X₁ ⊗ (X₂ ⊗ (X₃ ⊗ (X₄ ⊗ (X₅ ⊗ X₆))))) ∧
    (tensorListIso signedObj
        [(X₁, true), (X₂, true), (X₃, true), (X₄, true), (X₅, true), (X₆, true)]).hom =
      (X₁ ◁ X₂ ◁ X₃ ◁ X₄ ◁ X₅ ◁ (ρ_ X₆).inv :
        X₁ ⊗ (X₂ ⊗ (X₃ ⊗ (X₄ ⊗ (X₅ ⊗ X₆)))) ⟶
          X₁ ⊗ (X₂ ⊗ (X₃ ⊗ (X₄ ⊗ (X₅ ⊗ (X₆ ⊗ 𝟙_ C)))))) := by
  have h : (tensorListIso signedObj
        [(X₁, true), (X₂, true), (X₃, true), (X₄, true), (X₅, true), (X₆, true)]).hom =
      (X₁ ◁ X₂ ◁ X₃ ◁ X₄ ◁ X₅ ◁ (ρ_ X₆).inv :
        X₁ ⊗ (X₂ ⊗ (X₃ ⊗ (X₄ ⊗ (X₅ ⊗ X₆)))) ⟶
          X₁ ⊗ (X₂ ⊗ (X₃ ⊗ (X₄ ⊗ (X₅ ⊗ (X₆ ⊗ 𝟙_ C)))))) := by
    show 𝟙 _ ≫ X₁ ◁ (𝟙 _ ≫ X₂ ◁ (𝟙 _ ≫ X₃ ◁ (𝟙 _ ≫ X₄ ◁ (𝟙 _ ≫ X₅ ◁
      ((ρ_ X₆).inv ≫ X₆ ◁ 𝟙 (𝟙_ C)))))) = _
    simp
  refine ⟨Iso.inv_ext ?_, h⟩
  rw [h]
  show X₁ ◁ X₂ ◁ X₃ ◁ X₄ ◁ X₅ ◁ (ρ_ X₆).inv ≫ X₁ ◁ X₂ ◁ X₃ ◁ X₄ ◁ X₅ ◁ (ρ_ X₆).hom =
    𝟙 (X₁ ⊗ (X₂ ⊗ (X₃ ⊗ (X₄ ⊗ (X₅ ⊗ X₆)))))
  simp only [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]

/-- The lanes of the crossing of the columns. -/
def sortingLanes : Lanes 4 :=
  centreLane.juxtapose (Lanes.crossLanes.juxtapose centreLane)

/-- **The crossing of the columns at the bottom.** -/
theorem readsAs_sorting {t t' : ℝ} (ht : e t = -(16 / 5)) (ht' : e t' = -2) :
    ((sketch A φ a c).precomp e he).ReadsAs hθ t t'
      (w := [(l true, true), (l false, true), (r true, true), (r false, true)])
      (w' := [(l true, true), (r true, true), (l false, true), (r false, true)])
      (l true ◁ ((α_ (l false) (r true) (r false ⊗ 𝟙_ C)).inv ≫
        (β_ (l false) (r true)).hom ▷ (r false ⊗ 𝟙_ C) ≫
        (α_ (r true) (l false) (r false ⊗ 𝟙_ C)).hom) :
          l true ⊗ (l false ⊗ (r true ⊗ (r false ⊗ 𝟙_ C))) ⟶
            l true ⊗ (r true ⊗ (l false ⊗ (r false ⊗ 𝟙_ C)))) := by
  have hε : scale = 1 / 100 := rfl
  set S := (sketch A φ a c).precomp e he
  have hwin : S.IsWindow t t' := (sketch A φ a c).isWindow_precomp (by
    rw [ht, ht']
    exact isWindow_sketch A φ a c (by simp [levels]) (by simp [levels]) (by norm_num))
  let ρ : Fin 4 → Ribbon :=
    ![.column true true, .column false true, .column true false, .column false false]
  have hall : ∀ s, S.start s < t' → t < S.finish s → ∃ i, ρ i = s := by
    intro s h₁ h₂
    replace h₁ : (s : Ribbon).ends.1 < -2 := ht' ▸ e.symm_apply_lt.1 h₁
    rcases s with ⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      simp only [Ribbon.ends, poleLevel, hε, Bool.false_eq_true, if_false, if_true] at h₁ <;>
      first
        | exact ⟨0, rfl⟩
        | exact ⟨1, rfl⟩
        | exact ⟨2, rfl⟩
        | exact ⟨3, rfl⟩
        | (exfalso; linarith)
  have hspan : ∀ i, S.start (ρ i) < t ∧ t' < S.finish (ρ i) := fun i => by
    refine ⟨e.symm_apply_lt.2 ?_, e.lt_symm_apply.2 ?_⟩
    · show (ρ i).ends.1 < e t
      rw [ht]
      fin_cases i <;> norm_num [ρ, Ribbon.ends]
    · show e t' < (ρ i).ends.2
      rw [ht']
      fin_cases i <;> norm_num [ρ, Ribbon.ends, poleLevel, hε]
  obtain ⟨r0, r1, r2, r3⟩ : ρ 0 = .column true true ∧ ρ 1 = .column false true ∧
      ρ 2 = .column true false ∧ ρ 3 = .column false false := ⟨rfl, rfl, rfl, rfl⟩
  have hrange : ∀ y ∈ Icc t t', -(16 / 5) ≤ e y ∧ e y ≤ -2 := fun y hy =>
    ⟨ht ▸ e.monotone hy.1, ht' ▸ e.monotone hy.2⟩
  have hsort : ([0, 1, 2, 3] : List (Fin 4)).Pairwise (fun i j =>
      S.path (ρ i) t < S.path (ρ j) t) := by
    show List.Pairwise (fun i j => screen ((ρ i).place (e t)) <
      screen ((ρ j).place (e t))) _
    rw [ht]
    norm_num [r0, r1, r2, r3, Ribbon.place, screen_lt, columnPlace_of_le, bottomPlace, hε]
  have hsort' : ([0, 2, 1, 3] : List (Fin 4)).Pairwise (fun i j =>
      S.path (ρ i) t' < S.path (ρ j) t') := by
    show List.Pairwise (fun i j => screen ((ρ i).place (e t')) <
      screen ((ρ j).place (e t'))) _
    rw [ht']
    norm_num [r0, r1, r2, r3, Ribbon.place, screen_lt, Rect.column_stand, poleLevel, stand, hε]
  have hends : (([0, 1, 2, 3] : List (Fin 4)).Pairwise fun i j =>
        (sortingLanes.pos i 0).2 < (sortingLanes.pos j 0).2) ∧
      ([0, 2, 1, 3] : List (Fin 4)).Pairwise fun i j =>
        (sortingLanes.pos i 1).2 < (sortingLanes.pos j 1).2 := by
    simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, IsEmpty.forall_iff, implies_true, and_true]
    rw [show (0 : Fin 4) = Fin.castAdd 3 (0 : Fin 1) from rfl,
      show (1 : Fin 4) = Fin.natAdd 1 (Fin.castAdd 1 (0 : Fin 2)) from rfl,
      show (2 : Fin 4) = Fin.natAdd 1 (Fin.castAdd 1 (1 : Fin 2)) from rfl,
      show (3 : Fin 4) = Fin.natAdd 1 (Fin.natAdd 2 (0 : Fin 1)) from rfl]
    simp only [sortingLanes, Lanes.juxtapose, Fin.addCases_left, Fin.addCases_right,
      centreLane_pos, Block.lHalf, Block.rHalf, Block.app_rect, IsLaned.crossLanes_ends]
    norm_num
  have hT : IsLaned ((RibbonDiagramB.id (.of (l true, true))).tensor
      ((RibbonDiagramB.crossing (.of (l false, true)) (.of (r true, true))).tensor
        (RibbonDiagramB.id (.of (r false, true))))) sortingLanes _ :=
    (IsLaned.id_of (l true)).tensor
      ((IsLaned.crossing (l false) (r true)).tensor (IsLaned.id_of (r false)))
  have hall' : ∀ i : Fin 4, i ∈ [0, 1, 2, 3] ∧ i ∈ [0, 2, 1, 3] := by decide
  refine cast (congrArg (fun ψ => S.ReadsAs hθ t t' ψ) ?_)
    (GraphSketch.readsAs_of_laned hθ hwin ?_ ρ ?_ hall hspan hT ?_ (rank := ![3, 2, 1, 0]) ?_ ?_
      ?_ (fun i j h => lt_of_sorted hsort hends.1 (hall' i).1 (hall' j).1 h)
      (fun i j h => lt_of_sorted hsort' hends.2 (hall' i).2 (hall' j).2 h) _ _ hsort hsort' hall'
      (w := [(l true, true), (l false, true), (r true, true), (r false, true)])
      (w' := [(l true, true), (r true, true), (l false, true), (r false, true)]) rfl rfl rfl rfl)
  · rw [(tensorListIso_four _ _ _ _).1, (tensorListIso_four _ _ _ _).2]
    show (l true ◁ l false ◁ r true ◁ (ρ_ (r false)).hom :
        l true ⊗ (l false ⊗ (r true ⊗ (r false ⊗ 𝟙_ C))) ⟶
          l true ⊗ (l false ⊗ (r true ⊗ r false))) ≫ 𝟙 _ ≫
      (𝟙 _ ≫ (𝟙 (l true) ⊗ₘ ((l false ◁ 𝟙 _ ≫ (α_ (l false) (r true) (r false)).inv) ≫
        ((𝟙 _ ≫ (𝟙 (l false) ⊗ₘ 𝟙 (r true))) ⊗ₘ 𝟙 (r false))))) ≫
      (𝟙 (l true) ⊗ₘ ((β_ (l false) (r true)).hom ⊗ₘ 𝟙 (r false))) ≫
      ((𝟙 (l true) ⊗ₘ ((((𝟙 (r true) ⊗ₘ 𝟙 (l false)) ≫ 𝟙 _) ⊗ₘ 𝟙 (r false)) ≫
        ((α_ (r true) (l false) (r false)).hom ≫ r true ◁ 𝟙 _))) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      (l true ◁ r true ◁ l false ◁ (ρ_ (r false)).inv) = _
    monoidal
  · rintro k ⟨h₁, h₂⟩
    replace h₁ : -(16 / 5) < (k : Rect).sides.2.1 := ht ▸ e.lt_symm_apply.1 h₁
    replace h₂ : (k : Rect).sides.2.2 < -2 := ht' ▸ e.symm_apply_lt.1 h₂
    rcases k with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      simp only [Rect.sides, poleLevel, hε, Bool.false_eq_true, if_false, if_true] at h₁ h₂ <;>
      linarith
  · exact (by decide : Function.Injective
      (![.column true true, .column false true, .column true false, .column false false] :
        Fin 4 → Ribbon))
  · intro i
    fin_cases i <;> rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  · exact Lanes.layered_juxtapose (Lanes.layered_one _ _) (Lanes.layered_juxtapose
      (Lanes.layered_crossLanes (by simp [Fin.natAdd, Fin.castAdd, Fin.castLE]))
      (Lanes.layered_one _ _))
  · intro y hy i j hp hr
    obtain ⟨y₁, y₂⟩ := hrange y hy
    change screen ((ρ i).place (e y)) = screen ((ρ j).place (e y)) at hp
    show (ρ i).depth (e y) < (ρ j).depth (e y)
    have hp' := screen_inj.1 hp
    refine Ribbon.depth_lt_depth hp' ?_
    have hNT := columnPlace_north_true (e y) (by linarith)
    have hSF := columnPlace_south_false (e y) (by linarith)
    obtain ⟨⟨m₁, m₂⟩, m₃, m₄⟩ := sortedPlace_mem (e y) y₂
    have hg : ∀ b, segment b (e y) ≤ -1 := fun b => segment_le_iff.2 (by
      cases b <;> norm_num [poleLevel, hε] <;> linarith)
    fin_cases i <;> fin_cases j <;>
      simp [r0, r1, r2, r3, Ribbon.place, hNT, hSF, hε] at hp' hr <;>
      first
        | (exfalso; linarith)
        | simp [r1, r2, Ribbon.elevation, level_of_le _ (hg _), side]

/-- The lanes of the crossing of the second ribbon of the pair at the south pole. -/
def southLanes : Lanes 6 :=
  centreLane.juxtapose (centreLane.juxtapose (centreLane.juxtapose
    (centreLane.juxtapose Lanes.crossLanes)))

/-- **The second ribbon of the pair at the south pole passes over its lower column.** -/
theorem readsAs_legSouth {t t' : ℝ} (ht : e t = -(3 / 2)) (ht' : e t' = -(13 / 10)) :
    ((sketch A φ a c).precomp e he).ReadsAs hθ t t'
      (w := [(l true, true), (r true, true), (l false, true), (A, true), (A, true),
        (r false, true)])
      (w' := [(l true, true), (r true, true), (l false, true), (A, true), (r false, true),
        (A, true)])
      (l true ◁ r true ◁ l false ◁ A ◁ ((α_ A (r false) (𝟙_ C)).inv ≫
        (β_ A (r false)).hom ▷ 𝟙_ C ≫ (α_ (r false) A (𝟙_ C)).hom) :
          l true ⊗ (r true ⊗ (l false ⊗ (A ⊗ (A ⊗ (r false ⊗ 𝟙_ C))))) ⟶
            l true ⊗ (r true ⊗ (l false ⊗ (A ⊗ (r false ⊗ (A ⊗ 𝟙_ C)))))) := by
  have hε : scale = 1 / 100 := rfl
  set S := (sketch A φ a c).precomp e he
  have hwin : S.IsWindow t t' := (sketch A φ a c).isWindow_precomp (by
    rw [ht, ht']
    exact isWindow_sketch A φ a c (by simp [levels]) (by simp [levels]) (by norm_num))
  let ρ : Fin 6 → Ribbon :=
    ![.column true true, .column true false, .column false true, .middle false, .leg false,
      .column false false]
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ : ρ 0 = .column true true ∧ ρ 1 = .column true false ∧
      ρ 2 = .column false true ∧ ρ 3 = .middle false ∧ ρ 4 = .leg false ∧
      ρ 5 = .column false false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hall : ∀ s, S.start s < t' → t < S.finish s → ∃ i, ρ i = s := by
    intro s h₁ h₂
    replace h₁ : (s : Ribbon).ends.1 < -(13 / 10) := ht' ▸ e.symm_apply_lt.1 h₁
    rcases s with ⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      simp only [Ribbon.ends, poleLevel, hε, Bool.false_eq_true, if_false, if_true] at h₁ <;>
      first
        | exact ⟨0, rfl⟩
        | exact ⟨1, rfl⟩
        | exact ⟨2, rfl⟩
        | exact ⟨3, rfl⟩
        | exact ⟨4, rfl⟩
        | exact ⟨5, rfl⟩
        | (exfalso; linarith)
  have hspan : ∀ i, S.start (ρ i) < t ∧ t' < S.finish (ρ i) := fun i => by
    refine ⟨e.symm_apply_lt.2 ?_, e.lt_symm_apply.2 ?_⟩
    · show (ρ i).ends.1 < e t
      rw [ht]
      fin_cases i <;> norm_num [ρ, Ribbon.ends, poleLevel, hε]
    · show e t' < (ρ i).ends.2
      rw [ht']
      fin_cases i <;> norm_num [ρ, Ribbon.ends, poleLevel, hε]
  have hN : ∀ above Z, -(3 / 2) ≤ Z → Z ≤ -(13 / 10) →
      columnPlace true above Z = -8 + if above then 0 else 2 * scale := fun above Z h1 h2 =>
    (Rect.column_stand true above (by linarith) (by norm_num [poleLevel]; linarith)).trans rfl
  have hS : ∀ above Z, -(3 / 2) ≤ Z → Z ≤ -(13 / 10) →
      columnPlace false above Z = -5 + if above then 0 else 2 * scale := fun above Z h1 h2 =>
    (Rect.column_stand false above (by linarith) (by norm_num [poleLevel]; linarith)).trans rfl
  have hM : ∀ Z, Z ≤ -(13 / 10) → middlePlace false Z = -5 + 3 / 4 * scale := fun Z h =>
    (middlePlace_of_le false (by norm_num [poleLevel]; linarith)).trans rfl
  have hsort : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).Pairwise (fun i j =>
      S.path (ρ i) t < S.path (ρ j) t) := by
    show List.Pairwise (fun i j => screen ((ρ i).place (e t)) < screen ((ρ j).place (e t))) _
    rw [ht]
    norm_num [r0, r1, r2, r3, r4, r5, Ribbon.place, screen_lt, hN, hS, hM, legPlace_of_le,
      poleLevel, stand, hε]
  have hsort' : ([0, 1, 2, 3, 5, 4] : List (Fin 6)).Pairwise (fun i j =>
      S.path (ρ i) t' < S.path (ρ j) t') := by
    show List.Pairwise (fun i j => screen ((ρ i).place (e t')) < screen ((ρ j).place (e t'))) _
    rw [ht']
    norm_num [r0, r1, r2, r3, r4, r5, Ribbon.place, screen_lt, hN, hS, hM, legPlace_of_ge,
      poleLevel, legTarget, hε]
  have hends : (([0, 1, 2, 3, 4, 5] : List (Fin 6)).Pairwise fun i j =>
        (southLanes.pos i 0).2 < (southLanes.pos j 0).2) ∧
      ([0, 1, 2, 3, 5, 4] : List (Fin 6)).Pairwise fun i j =>
        (southLanes.pos i 1).2 < (southLanes.pos j 1).2 := by
    simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, IsEmpty.forall_iff, implies_true, and_true]
    rw [show (0 : Fin 6) = Fin.castAdd 5 (0 : Fin 1) from rfl,
      show (1 : Fin 6) = Fin.natAdd 1 (Fin.castAdd 4 (0 : Fin 1)) from rfl,
      show (2 : Fin 6) = Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd 3 (0 : Fin 1))) from rfl,
      show (3 : Fin 6) = Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd 2 (0 : Fin 1))))
        from rfl,
      show (4 : Fin 6) = Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (0 : Fin 2))))
        from rfl,
      show (5 : Fin 6) = Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (1 : Fin 2))))
        from rfl]
    simp only [southLanes, Lanes.juxtapose, Fin.addCases_left, Fin.addCases_right,
      centreLane_pos, Block.lHalf, Block.rHalf, Block.app_rect, IsLaned.crossLanes_ends]
    norm_num
  have hT : IsLaned ((RibbonDiagramB.id (.of (l true, true))).tensor
      ((RibbonDiagramB.id (.of (r true, true))).tensor
        ((RibbonDiagramB.id (.of (l false, true))).tensor
          ((RibbonDiagramB.id (.of (A, true))).tensor
            (RibbonDiagramB.crossing (.of (A, true)) (.of (r false, true))))))) southLanes _ :=
    (IsLaned.id_of (l true)).tensor ((IsLaned.id_of (r true)).tensor
      ((IsLaned.id_of (l false)).tensor ((IsLaned.id_of A).tensor
        (IsLaned.crossing A (r false)))))
  have hall' : ∀ i : Fin 6, i ∈ [0, 1, 2, 3, 4, 5] ∧ i ∈ [0, 1, 2, 3, 5, 4] := by decide
  refine cast (congrArg (fun ψ => S.ReadsAs hθ t t' ψ) ?_)
    (GraphSketch.readsAs_of_laned hθ hwin ?_ ρ ?_ hall hspan hT ?_
      (rank := ![5, 4, 3, 2, 1, 0]) ?_ ?_ ?_
      (fun i j h => lt_of_sorted hsort hends.1 (hall' i).1 (hall' j).1 h)
      (fun i j h => lt_of_sorted hsort' hends.2 (hall' i).2 (hall' j).2 h) _ _ hsort hsort' hall'
      (w := [(l true, true), (r true, true), (l false, true), (A, true), (A, true),
        (r false, true)])
      (w' := [(l true, true), (r true, true), (l false, true), (A, true), (r false, true),
        (A, true)]) rfl rfl rfl rfl)
  · rw [(tensorListIso_six _ _ _ _ _ _).1, (tensorListIso_six _ _ _ _ _ _).2]
    show (l true ◁ r true ◁ l false ◁ A ◁ A ◁ (ρ_ (r false)).hom :
        l true ⊗ (r true ⊗ (l false ⊗ (A ⊗ (A ⊗ (r false ⊗ 𝟙_ C))))) ⟶
          l true ⊗ (r true ⊗ (l false ⊗ (A ⊗ (A ⊗ r false))))) ≫ 𝟙 _ ≫
      (𝟙 _ ≫ (𝟙 (l true) ⊗ₘ (𝟙 _ ≫ (𝟙 (r true) ⊗ₘ (𝟙 _ ≫ (𝟙 (l false) ⊗ₘ
        (𝟙 _ ≫ (𝟙 A ⊗ₘ (𝟙 _ ≫ (𝟙 A ⊗ₘ 𝟙 (r false))))))))))) ≫
      (𝟙 (l true) ⊗ₘ (𝟙 (r true) ⊗ₘ (𝟙 (l false) ⊗ₘ (𝟙 A ⊗ₘ (β_ A (r false)).hom)))) ≫
      ((𝟙 (l true) ⊗ₘ ((𝟙 (r true) ⊗ₘ ((𝟙 (l false) ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 (r false) ⊗ₘ 𝟙 A) ≫
        𝟙 _)) ≫ 𝟙 _)) ≫ 𝟙 _)) ≫ 𝟙 _)) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      (l true ◁ r true ◁ l false ◁ A ◁ r false ◁ (ρ_ A).inv) = _
    monoidal
  · rintro k ⟨h₁, h₂⟩
    replace h₁ : -(3 / 2) < (k : Rect).sides.2.1 := ht ▸ e.lt_symm_apply.1 h₁
    replace h₂ : (k : Rect).sides.2.2 < -(13 / 10) := ht' ▸ e.symm_apply_lt.1 h₂
    rcases k with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      simp only [Rect.sides, poleLevel, hε, Bool.false_eq_true, if_false, if_true] at h₁ h₂ <;>
      linarith
  · exact (by decide : Function.Injective
      (![.column true true, .column true false, .column false true, .middle false, .leg false,
        .column false false] : Fin 6 → Ribbon))
  · intro i
    fin_cases i <;> rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  · exact Lanes.layered_juxtapose (Lanes.layered_one _ _) (Lanes.layered_juxtapose
      (Lanes.layered_one _ _) (Lanes.layered_juxtapose (Lanes.layered_one _ _)
        (Lanes.layered_juxtapose (Lanes.layered_one _ _)
          (Lanes.layered_crossLanes (by simp [Fin.natAdd])))))
  · intro y hy i j hp hr
    have y₁ : -(3 / 2) ≤ e y := ht ▸ e.monotone hy.1
    have y₂ : e y ≤ -(13 / 10) := ht' ▸ e.monotone hy.2
    change screen ((ρ i).place (e y)) = screen ((ρ j).place (e y)) at hp
    show (ρ i).depth (e y) < (ρ j).depth (e y)
    have hp' := screen_inj.1 hp
    refine Ribbon.depth_lt_depth hp' ?_
    obtain ⟨m₁, m₂⟩ := legPlace_mem false (e y)
    have hg : segment false (e y) ≤ -1 := segment_le_iff.2 (by
      norm_num [poleLevel, hε]
      linarith)
    simp only [stand, legTarget, hε, Bool.false_eq_true, if_false] at m₁ m₂
    fin_cases i <;> fin_cases j <;>
      simp [r0, r1, r2, r3, r4, r5, Ribbon.place, hN _ _ y₁ y₂, hS _ _ y₁ y₂, hM _ y₂, hε]
        at hp' hr <;>
      first
        | (exfalso; linarith)
        | simp [r4, r5, Ribbon.elevation, level_of_le _ hg, side]

/-- The lanes of the crossing of the second ribbon of the pair at the north pole. -/
def northLanes : Lanes 6 :=
  centreLane.juxtapose (centreLane.juxtapose
    (Lanes.crossLanes.juxtapose (centreLane.juxtapose centreLane)))

/-- **The second ribbon of the pair at the north pole passes over its lower column.** -/
theorem readsAs_legNorth {t t' : ℝ} (ht : e t = 19 / 40) (ht' : e t' = 7 / 10) :
    ((sketch A φ a c).precomp e he).ReadsAs hθ t t'
      (w := [(l true, true), (A, true), (A, true), (r true, true), (A, true), (A, true)])
      (w' := [(l true, true), (A, true), (r true, true), (A, true), (A, true), (A, true)])
      (l true ◁ A ◁ ((α_ A (r true) (A ⊗ (A ⊗ 𝟙_ C))).inv ≫
        (β_ A (r true)).hom ▷ (A ⊗ (A ⊗ 𝟙_ C)) ≫ (α_ (r true) A (A ⊗ (A ⊗ 𝟙_ C))).hom) :
          l true ⊗ (A ⊗ (A ⊗ (r true ⊗ (A ⊗ (A ⊗ 𝟙_ C))))) ⟶
            l true ⊗ (A ⊗ (r true ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))))) := by
  have hε : scale = 1 / 100 := rfl
  set S := (sketch A φ a c).precomp e he
  have hwin : S.IsWindow t t' := (sketch A φ a c).isWindow_precomp (by
    rw [ht, ht']
    exact isWindow_sketch A φ a c (by simp [levels]) (by simp [levels]) (by norm_num))
  let ρ : Fin 6 → Ribbon :=
    ![.column true true, .middle true, .leg true, .column true false, .out false, .leg false]
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ : ρ 0 = .column true true ∧ ρ 1 = .middle true ∧
      ρ 2 = .leg true ∧ ρ 3 = .column true false ∧ ρ 4 = .out false ∧
      ρ 5 = .leg false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hall : ∀ s, S.start s < t' → t < S.finish s → ∃ i, ρ i = s := by
    intro s h₁ h₂
    replace h₁ : (s : Ribbon).ends.1 < 7 / 10 := ht' ▸ e.symm_apply_lt.1 h₁
    replace h₂ : 19 / 40 < (s : Ribbon).ends.2 := ht ▸ e.lt_symm_apply.1 h₂
    rcases s with ⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      simp only [Ribbon.ends, poleLevel, hε, Bool.false_eq_true, if_false, if_true] at h₁ h₂ <;>
      first
        | exact ⟨0, rfl⟩
        | exact ⟨1, rfl⟩
        | exact ⟨2, rfl⟩
        | exact ⟨3, rfl⟩
        | exact ⟨4, rfl⟩
        | exact ⟨5, rfl⟩
        | (exfalso; linarith)
  have hspan : ∀ i, S.start (ρ i) < t ∧ t' < S.finish (ρ i) := fun i => by
    refine ⟨e.symm_apply_lt.2 ?_, e.lt_symm_apply.2 ?_⟩
    · show (ρ i).ends.1 < e t
      rw [ht]
      fin_cases i <;> norm_num [ρ, Ribbon.ends, poleLevel, hε]
    · show e t' < (ρ i).ends.2
      rw [ht']
      fin_cases i <;> norm_num [ρ, Ribbon.ends, poleLevel, hε]
  have hN : ∀ above Z, 19 / 40 ≤ Z → Z ≤ 7 / 10 →
      columnPlace true above Z = -8 + if above then 0 else 2 * scale := fun above Z h1 h2 =>
    (Rect.column_stand true above (by linarith) (by norm_num [poleLevel]; linarith)).trans rfl
  have hM : ∀ Z, Z ≤ 7 / 10 → middlePlace true Z = -8 + 3 / 4 * scale := fun Z h =>
    (middlePlace_of_le true (by norm_num [poleLevel]; linarith)).trans rfl
  have hO : ∀ Z, 19 / 40 ≤ Z → outPlace false Z = 1 := fun Z h =>
    outPlace_south_of_ge (by linarith)
  have hL : ∀ Z, 19 / 40 ≤ Z → legPlace false Z = 2 := fun Z h =>
    (legPlace_of_ge false (by norm_num [poleLevel]; linarith)).trans rfl
  have hsort : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).Pairwise (fun i j =>
      S.path (ρ i) t < S.path (ρ j) t) := by
    show List.Pairwise (fun i j => screen ((ρ i).place (e t)) < screen ((ρ j).place (e t))) _
    rw [ht]
    norm_num [r0, r1, r2, r3, r4, r5, Ribbon.place, screen_lt, hN, hM, hO, hL, legPlace_of_le,
      poleLevel, stand, hε]
  have hsort' : ([0, 1, 3, 2, 4, 5] : List (Fin 6)).Pairwise (fun i j =>
      S.path (ρ i) t' < S.path (ρ j) t') := by
    show List.Pairwise (fun i j => screen ((ρ i).place (e t')) < screen ((ρ j).place (e t'))) _
    rw [ht']
    norm_num [r0, r1, r2, r3, r4, r5, Ribbon.place, screen_lt, hN, hM, hO, hL, legPlace_of_ge,
      poleLevel, legTarget, hε]
  have hends : (([0, 1, 2, 3, 4, 5] : List (Fin 6)).Pairwise fun i j =>
        (northLanes.pos i 0).2 < (northLanes.pos j 0).2) ∧
      ([0, 1, 3, 2, 4, 5] : List (Fin 6)).Pairwise fun i j =>
        (northLanes.pos i 1).2 < (northLanes.pos j 1).2 := by
    simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, IsEmpty.forall_iff, implies_true, and_true]
    rw [show (0 : Fin 6) = Fin.castAdd 5 (0 : Fin 1) from rfl,
      show (1 : Fin 6) = Fin.natAdd 1 (Fin.castAdd 4 (0 : Fin 1)) from rfl,
      show (2 : Fin 6) = Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd 2 (0 : Fin 2))) from rfl,
      show (3 : Fin 6) = Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd 2 (1 : Fin 2))) from rfl,
      show (4 : Fin 6) = Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 2 (Fin.castAdd 1 (0 : Fin 1))))
        from rfl,
      show (5 : Fin 6) = Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 2 (Fin.natAdd 1 (0 : Fin 1))))
        from rfl]
    simp only [northLanes, Lanes.juxtapose, Fin.addCases_left, Fin.addCases_right,
      centreLane_pos, Block.lHalf, Block.rHalf, Block.app_rect, IsLaned.crossLanes_ends]
    norm_num
  have hT : IsLaned ((RibbonDiagramB.id (.of (l true, true))).tensor
      ((RibbonDiagramB.id (.of (A, true))).tensor
        ((RibbonDiagramB.crossing (.of (A, true)) (.of (r true, true))).tensor
          ((RibbonDiagramB.id (.of (A, true))).tensor
            (RibbonDiagramB.id (.of (A, true))))))) northLanes _ :=
    (IsLaned.id_of (l true)).tensor ((IsLaned.id_of A).tensor
      ((IsLaned.crossing A (r true)).tensor ((IsLaned.id_of A).tensor (IsLaned.id_of A))))
  have hall' : ∀ i : Fin 6, i ∈ [0, 1, 2, 3, 4, 5] ∧ i ∈ [0, 1, 3, 2, 4, 5] := by decide
  refine cast (congrArg (fun ψ => S.ReadsAs hθ t t' ψ) ?_)
    (GraphSketch.readsAs_of_laned hθ hwin ?_ ρ ?_ hall hspan hT ?_
      (rank := ![5, 4, 3, 2, 1, 0]) ?_ ?_ ?_
      (fun i j h => lt_of_sorted hsort hends.1 (hall' i).1 (hall' j).1 h)
      (fun i j h => lt_of_sorted hsort' hends.2 (hall' i).2 (hall' j).2 h) _ _ hsort hsort' hall'
      (w := [(l true, true), (A, true), (A, true), (r true, true), (A, true), (A, true)])
      (w' := [(l true, true), (A, true), (r true, true), (A, true), (A, true), (A, true)])
      rfl rfl rfl rfl)
  · rw [(tensorListIso_six _ _ _ _ _ _).1, (tensorListIso_six _ _ _ _ _ _).2]
    show (l true ◁ A ◁ A ◁ r true ◁ A ◁ (ρ_ A).hom :
        l true ⊗ (A ⊗ (A ⊗ (r true ⊗ (A ⊗ (A ⊗ 𝟙_ C))))) ⟶
          l true ⊗ (A ⊗ (A ⊗ (r true ⊗ (A ⊗ A))))) ≫ 𝟙 _ ≫
      (𝟙 _ ≫ (𝟙 (l true) ⊗ₘ (𝟙 _ ≫ (𝟙 A ⊗ₘ ((A ◁ 𝟙 _ ≫ (α_ A (r true) (A ⊗ A)).inv) ≫
        ((𝟙 _ ≫ (𝟙 A ⊗ₘ 𝟙 (r true))) ⊗ₘ (𝟙 _ ≫ (𝟙 A ⊗ₘ 𝟙 A)))))))) ≫
      (𝟙 (l true) ⊗ₘ (𝟙 A ⊗ₘ ((β_ A (r true)).hom ⊗ₘ (𝟙 A ⊗ₘ 𝟙 A)))) ≫
      ((𝟙 (l true) ⊗ₘ ((𝟙 A ⊗ₘ ((((𝟙 (r true) ⊗ₘ 𝟙 A) ≫ 𝟙 _) ⊗ₘ ((𝟙 A ⊗ₘ 𝟙 A) ≫ 𝟙 _)) ≫
        ((α_ (r true) A (A ⊗ A)).hom ≫ r true ◁ 𝟙 _))) ≫ 𝟙 _)) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      (l true ◁ A ◁ r true ◁ A ◁ A ◁ (ρ_ A).inv) = _
    monoidal
  · rintro k ⟨h₁, h₂⟩
    replace h₁ : 19 / 40 < (k : Rect).sides.2.1 := ht ▸ e.lt_symm_apply.1 h₁
    replace h₂ : (k : Rect).sides.2.2 < 7 / 10 := ht' ▸ e.symm_apply_lt.1 h₂
    rcases k with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      simp only [Rect.sides, poleLevel, hε, Bool.false_eq_true, if_false, if_true] at h₁ h₂ <;>
      linarith
  · exact (by decide : Function.Injective
      (![.column true true, .middle true, .leg true, .column true false, .out false,
        .leg false] : Fin 6 → Ribbon))
  · intro i
    fin_cases i <;> rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  · exact Lanes.layered_juxtapose (Lanes.layered_one _ _) (Lanes.layered_juxtapose
      (Lanes.layered_one _ _) (Lanes.layered_juxtapose
        (Lanes.layered_crossLanes (by norm_num [Fin.natAdd, Fin.castAdd, Fin.castLE]))
        (Lanes.layered_juxtapose (Lanes.layered_one _ _) (Lanes.layered_one _ _))))
  · intro y hy i j hp hr
    have y₁ : 19 / 40 ≤ e y := ht ▸ e.monotone hy.1
    have y₂ : e y ≤ 7 / 10 := ht' ▸ e.monotone hy.2
    change screen ((ρ i).place (e y)) = screen ((ρ j).place (e y)) at hp
    show (ρ i).depth (e y) < (ρ j).depth (e y)
    have hp' := screen_inj.1 hp
    refine Ribbon.depth_lt_depth hp' ?_
    obtain ⟨m₁, m₂⟩ := legPlace_mem true (e y)
    have hg : segment true (e y) ≤ -1 := segment_le_iff.2 (by
      norm_num [poleLevel, hε]
      linarith)
    simp only [stand, legTarget, hε, if_true] at m₁ m₂
    fin_cases i <;> fin_cases j <;>
      simp [r0, r1, r2, r3, r4, r5, Ribbon.place, hN _ _ y₁ y₂, hM _ y₂, hO _ y₁, hL _ y₁, hε]
        at hp' hr <;>
      first
        | (exfalso; linarith)
        | simp [r2, r3, Ribbon.elevation, level_of_le _ hg, side]

end DefectTQFT.FRS.SphereSketch

end
