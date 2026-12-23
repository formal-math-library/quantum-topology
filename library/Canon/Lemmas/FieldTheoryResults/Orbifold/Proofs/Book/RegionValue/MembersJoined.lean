/-
Several members at the slots of the seam.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.MemberWindow

/-!
# Several members at the seam

Members at separated windows of the slots are shown together at the seam, and their value is the
composite of their operators on the windows.

## Main definitions

* `FieldTheoryResults.Orbifold.windowsOp`: the composite of operators on windows.

## Main results

* `FieldTheoryResults.Orbifold.windowsOp_natural`: naturality.
* `FieldTheoryResults.Orbifold.exists_membersJoined`: the value on the page.
* `FieldTheoryResults.Orbifold.exists_membersSeam`: the value on the screen of the seam.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB RibbonGraphB.Diagram
open LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint
  straightDomain)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPlace straightScale straightScale_pos)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (mid)
open scoped ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Operators on several windows of slots**, one after the other. -/
def windowsOp : ∀ {r : ℕ} (a g m : Fin r → ℕ) {n : ℕ} (h : ∀ i, m i + g i + a i = n)
    (W : Fin n → C),
    (∀ i, slotsObj (fun j : Fin (g i) => W ⟨j + a i, by have := h i; omega⟩) ⟶
      slotsObj (fun j : Fin (g i) => W ⟨j + a i, by have := h i; omega⟩)) →
    (slotsObj W ⟶ slotsObj W)
  | 0, _, _, _, _, _, W, _ => 𝟙 (slotsObj W)
  | _ + 1, a, g, m, _, h, W, f =>
    windowOp (a 0) (g 0) (m 0) (h 0) W (f 0) ≫
      windowsOp (fun i => a i.succ) (fun i => g i.succ) (fun i => m i.succ) (fun i => h i.succ) W
        fun i => f i.succ

/-- **Natural operators on windows give natural operators.** -/
theorem windowsOp_natural : ∀ {r : ℕ} (a g m : Fin r → ℕ) {n : ℕ}
    (h : ∀ i, m i + g i + a i = n) {W W' : Fin n → C} (u : ∀ s, W s ⟶ W' s)
    (f : ∀ i, slotsObj (fun j : Fin (g i) => W ⟨j + a i, by have := h i; omega⟩) ⟶
      slotsObj (fun j : Fin (g i) => W ⟨j + a i, by have := h i; omega⟩))
    (f' : ∀ i, slotsObj (fun j : Fin (g i) => W' ⟨j + a i, by have := h i; omega⟩) ⟶
      slotsObj (fun j : Fin (g i) => W' ⟨j + a i, by have := h i; omega⟩)),
    (∀ i, f i ≫ slotsMap (fun j : Fin (g i) => u ⟨j + a i, by have := h i; omega⟩) =
      slotsMap (fun j : Fin (g i) => u ⟨j + a i, by have := h i; omega⟩) ≫ f' i) →
    windowsOp a g m h W f ≫ slotsMap u = slotsMap u ≫ windowsOp a g m h W' f'
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by simp [windowsOp]
  | _ + 1, a, g, m, _, h, W, W', u, f, f', hf => by
    change (windowOp (a 0) (g 0) (m 0) (h 0) W (f 0) ≫ _) ≫ _ = _
    rw [Category.assoc, windowsOp_natural _ _ _ (fun i => h i.succ) u _ (fun i => f' i.succ)
      fun i => hf i.succ, ← Category.assoc,
      windowOp_natural (a 0) (g 0) (m 0) (h 0) u (f 0) (f' 0) (hf 0), Category.assoc]
    rfl

omit [MonoidalCategory C] in
/-- Figures in sets lie together in their union. -/
theorem LiesIn.iSup {ι : Sort*} {T : ι → Figure C} {K : ι → Set (ℝ × ℝ × ℝ)}
    (h : ∀ i, LiesIn (T i) (K i)) : LiesIn (⨆ i, T i) (⋃ i, K i) := by
  refine ⟨fun z hz => ?_, fun w hw q => ?_⟩
  · rw [Prod.fst_iSup, iSup_eq_iUnion] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨i, (h i).1 z hi⟩
  · rw [Prod.snd_iSup, iSup_eq_iUnion] at hw
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    exact mem_iUnion.2 ⟨i, (h i).2 w hi q⟩

variable {n g a : ℕ} {α β : ℝ}

/-- The box at a window lies in the cube. -/
theorem windowBox_mem_openCube (h : g + a ≤ n) (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β ≤ 1)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) : windowBox n g a α β p ∈ openCube := by
  obtain ⟨hxy, h0, h1⟩ := hp
  have := mul_pos hβ h0
  have := mul_lt_mul_of_pos_left h1 hβ
  exact ⟨pagePlace_windowPoint_mem h hxy, by simp only [windowBox]; linarith,
    by simp only [windowBox]; linarith⟩

/-- The box is smooth. -/
theorem continuous_windowBox : Continuous (windowBox n g a α β) := by
  have e : windowBox n g a α β = fun p =>
      (((straightScale n / straightScale g) • ((p.1, p.2.1) : ℝ × ℝ) + _).1,
        ((straightScale n / straightScale g) • ((p.1, p.2.1) : ℝ × ℝ) + _).2, β * p.2.2 + α) :=
    funext fun p => by simp only [windowBox, pagePlace_windowPoint (n := n) (a := a)]; rfl
  rw [e]
  fun_prop

/-- The strip of a window: the second coordinate of the box. -/
theorem windowBox_snd (p : ℝ × ℝ × ℝ) : (windowBox n g a α β p).2.1 =
    4 / 3 * (straightScale n * ((pageInv g (p.1, p.2.1)).1 + a - mid n)) + 1 / 2 :=
  rfl

omit [Category.{v} C] [MonoidalCategory C] in
/-- A point off the slots of a member, between its ends, is off the slots at its window. -/
theorem windowBox_notMem_slots {X₀ X₁ : ℝ} (hX₀ : -1 < X₀) (hX₁ : X₁ < g) {p : ℝ × ℝ × ℝ}
    (hoff : (p.1, p.2.1) ∉ range fun j : Fin g => seamPlace g (.inr j))
    (hp : (pageInv g (p.1, p.2.1)).1 ∈ Ioo X₀ X₁) (col : Fin n → C) :
    ((windowBox n g a α β p).1, (windowBox n g a α β p).2.1) ∉
      Prod.fst '' (slotBoundary col).pts := by
  rintro ⟨_, ⟨k, rfl⟩, e⟩
  have e' : windowPoint g a (p.1, p.2.1) = (k.val : ℂ) :=
    pagePlace_injective (n := n) (e.symm.trans (seamPlace_slot k))
  obtain ⟨hre, him⟩ := Complex.ext_iff.1 e'
  simp only [windowPoint, Complex.natCast_re, Complex.natCast_im] at hre him
  have h₀ : a ≤ k.val := by
    by_contra hlt
    have : (k.val : ℝ) + 1 ≤ a := by exact_mod_cast not_le.1 hlt
    linarith [hp.1]
  have h₁ : k.val < a + g := by
    by_contra hle
    have : (a : ℝ) + g ≤ k.val := by exact_mod_cast not_lt.1 hle
    linarith [hp.2]
  refine hoff ⟨⟨k.val - a, by omega⟩, ?_⟩
  show seamPlace g (.inr _) = _
  rw [seamPlace_slot, ← pagePlace_pageInv (n := g) (p.1, p.2.1)]
  refine congrArg _ (Complex.ext ?_ ?_)
  · simp only [Nat.cast_sub h₀, Complex.sub_re, Complex.natCast_re]
    linarith
  · simpa using him.symm

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

include hθ in
/-- **Members at separated windows, on the page**: their value is the composite of their
operators on the windows. -/
theorem exists_membersJoined : ∀ {r : ℕ} (a g m : Fin r → ℕ) {n : ℕ}
    (h : ∀ i, m i + g i + a i = n) (col : Fin n → C) {X₀ X₁ : Fin r → ℝ},
    (∀ i, -1 < X₀ i ∧ X₁ i < g i ∧ X₀ i < X₁ i) →
    (∀ i, ∀ j : Fin (g i), (j : ℝ) ∈ Ioo (X₀ i) (X₁ i)) →
    (∀ i j, i < j → a i + X₁ i ≤ a j + X₀ j) →
    ∀ {α β : Fin r → ℝ}, (∀ i, 0 ≤ α i ∧ 0 < β i ∧ α i + β i ≤ 1) →
    ∀ {T : Fin r → Figure C} {K : Fin r → Set (ℝ × ℝ × ℝ)},
    (∀ i, IsCompact (K i) ∧ K i ⊆ openCube ∧ LiesIn (T i) (K i) ∧ ∀ p ∈ K i,
      (pageInv (g i) (p.1, p.2.1)).1 ∈ Ioo (X₀ i) (X₁ i) ∧
        (p.1, p.2.1) ∉ range fun j : Fin (g i) => seamPlace (g i) (.inr j)) →
    ∀ (E : ∀ i, Diagram (slotBoundary fun j : Fin (g i) => col ⟨j + a i, by have := h i; omega⟩)
      (slotBoundary fun j : Fin (g i) => col ⟨j + a i, by have := h i; omega⟩)),
    (∀ i, (E i).figure = T i ⊔
      (slotBoundary fun j : Fin (g i) => col ⟨j + a i, by have := h i; omega⟩).cylinder) →
    ∃ D : Diagram (slotBoundary col) (slotBoundary col),
      D.figure = (⨆ i, (T i).map (windowBox n (g i) (a i) (α i) (β i))) ⊔
        (slotBoundary col).cylinder ∧
      (slotBoundaryIso col).inv ≫
          D.presentedVal hθ (slotBoundary_isCentred _) (slotBoundary_isCentred _) ≫
          (slotBoundaryIso col).hom =
        windowsOp a g m h (fun k => ((col k)ᘁ : C)) fun i =>
          (slotBoundaryIso fun j : Fin (g i) => col ⟨j + a i, by have := h i; omega⟩).inv ≫
            (E i).presentedVal hθ (slotBoundary_isCentred _) (slotBoundary_isCentred _) ≫
            (slotBoundaryIso fun j : Fin (g i) => col ⟨j + a i, by have := h i; omega⟩).hom
  | 0, a, g, m, n, h, col, X₀, X₁, _, _, _, α, β, _, T, K, _, E, _ => by
    refine ⟨(slotBoundary col).cylinderDiagram, ?_, ?_⟩
    · rw [(slotBoundary col).figure_cylinderDiagram, iSup_of_empty, bot_sup_eq]
    · rw [(isCentredEvaluation_presentedVal hθ).vertical (slotBoundary_isCentred col)
        (slotBoundary col).isVertical_cylinderDiagram]
      simp [windowsOp]
  | r + 1, a, g, m, n, h, col, X₀, X₁, hX, hslot, hsep, α, β, hαβ, T, K, hK, E, hE => by
    obtain ⟨hKc, hKo, hT, hKp⟩ := hK 0
    obtain ⟨D₁, hD₁, hv₁⟩ := exists_slotWindow hθ (a 0) (g 0) (m 0) (h 0) col (hX 0).1 (hX 0).2.1
      (hX 0).2.2 (hslot 0) (hαβ 0).1 (hαβ 0).2.1 (hαβ 0).2.2 hKc hKo (fun p hp => (hKp p hp).2)
      (fun p hp => (hKp p hp).1) hT (E 0) (hE 0)
    obtain ⟨D₂, hD₂, hv₂⟩ := exists_membersJoined (fun i => a i.succ) (fun i => g i.succ)
      (fun i => m i.succ) (fun i => h i.succ) col (fun i => hX i.succ) (fun i => hslot i.succ)
      (fun i j hij => hsep _ _ (Fin.succ_lt_succ_iff.2 hij)) (fun i => hαβ i.succ)
      (fun i => hK i.succ) (fun i => E i.succ) fun i => hE i.succ
    -- the plane after the first window
    let Y : ℝ → ℝ := fun x => 4 / 3 * (straightScale n * (x - mid n)) + 1 / 2
    have hY : StrictMono Y := fun x y hxy => by
      have := mul_lt_mul_of_pos_left hxy (straightScale_pos n)
      simp only [Y, mul_sub]
      linarith
    have hga : ∀ i, g i + a i ≤ n := fun i => by have := h i; omega
    let c := Y (a 0 + X₁ 0)
    have ha : (0 : ℝ) ≤ a 0 := Nat.cast_nonneg _
    have hna : (g 0 : ℝ) + a 0 ≤ n := by exact_mod_cast hga 0
    have hc : 0 < c ∧ c < 1 := by
      have := straightScale_mul n
      have := mul_lt_mul_of_pos_left (show -1 < (a 0 : ℝ) + X₁ 0 by
        linarith [(hX 0).1, (hX 0).2.2]) (straightScale_pos n)
      have := mul_lt_mul_of_pos_left (show (a 0 : ℝ) + X₁ 0 < n by
        linarith [(hX 0).2.1]) (straightScale_pos n)
      simp only [c, Y, mid]
      constructor <;> linarith
    obtain ⟨D, hD, hv⟩ := exists_joinedBeside hθ (slotBoundary_isCentred col) hc.1 hc.2
      (by
        rintro _ ⟨k, rfl⟩ e
        replace e : (k.val : ℝ) = a 0 + X₁ 0 := hY.injective <| by
          simpa [seamPlace_slot, pagePlace, Y, c] using e
        rcases lt_or_ge k.val (a 0 + g 0) with hk | hk
        · rcases le_or_gt (a 0) k.val with hk' | hk'
          · have := (hslot 0 ⟨k.val - a 0, by omega⟩).2
            simp only [Nat.cast_sub hk'] at this
            linarith
          · have : (k.val : ℝ) + 1 ≤ a 0 := by exact_mod_cast hk'
            linarith [(hX 0).1, (hX 0).2.2]
        · have : (a 0 : ℝ) + g 0 ≤ k.val := by exact_mod_cast hk
          linarith [(hX 0).2.1])
      (hKc.image (continuous_windowBox (n := n) (a := a 0) (α := α 0) (β := β 0)))
      (isCompact_iUnion fun i => (hK i.succ).1.image
        (continuous_windowBox (n := n) (a := a i.succ) (α := α i.succ) (β := β i.succ)))
      (image_subset_iff.2 fun p hp =>
        windowBox_mem_openCube (hga 0) (hαβ 0).1 (hαβ 0).2.1 (hαβ 0).2.2 (hKo hp))
      (by
        intro q hq
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
        exact windowBox_mem_openCube (hga i.succ) (hαβ i.succ).1 (hαβ i.succ).2.1 (hαβ i.succ).2.2
          ((hK i.succ).2.1 hp))
      (by
        rintro _ ⟨p, hp, rfl⟩
        rw [windowBox_snd]
        exact hY (by linarith [(hKp p hp).1.2]))
      (by
        intro q hq
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
        rw [windowBox_snd]
        exact hY (by linarith [((hK i.succ).2.2.2 p hp).1.1, hsep 0 i.succ (Fin.succ_pos i)]))
      (by
        rintro _ ⟨p, hp, rfl⟩
        exact windowBox_notMem_slots (hX 0).1 (hX 0).2.1 (hKp p hp).2 (hKp p hp).1 col)
      (by
        intro q hq
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
        exact windowBox_notMem_slots (hX _).1 (hX _).2.1 ((hK i.succ).2.2.2 p hp).2
          ((hK i.succ).2.2.2 p hp).1 col)
      (hT.map _) (LiesIn.iSup fun i : Fin r => (hK i.succ).2.2.1.map _) D₁ D₂ hD₁ hD₂
    refine ⟨D, ?_, ?_⟩
    · rw [hD]
      congr 1
      let F := fun i => (T i).map (windowBox n (g i) (a i) (α i) (β i))
      refine le_antisymm (sup_le (le_iSup F 0) (iSup_le fun i => le_iSup F i.succ))
        (iSup_le fun i => ?_)
      obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
      · exact le_sup_left
      · exact le_sup_of_le_right (le_iSup_of_le i le_rfl)
    · rw [hv]
      change _ = windowOp (a 0) (g 0) (m 0) (h 0) _ _ ≫ windowsOp _ _ _ _ _ _
      rw [← hv₁, ← hv₂]
      simp

include hθ in
/-- **Members at separated windows, on the screen of the seam.** -/
theorem exists_membersSeam {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w}
    {slack : ℝ} {Ch : BookChoices s slack} (S : BookScene Ch) {t₂ : ℝ} (ht₂ : t₂ < S.margin)
    {r : ℕ} (a g m : Fin r → ℕ) (h : ∀ i, m i + g i + a i = n) (col : Fin n → C)
    {X₀ X₁ : Fin r → ℝ} (hX : ∀ i, -1 < X₀ i ∧ X₁ i < g i ∧ X₀ i < X₁ i)
    (hslot : ∀ i, ∀ j : Fin (g i), (j : ℝ) ∈ Ioo (X₀ i) (X₁ i))
    (hsep : ∀ i j, i < j → a i + X₁ i ≤ a j + X₀ j)
    {t₀ l : Fin r → ℝ} (ht : ∀ i, 0 < l i ∧ t₂ ≤ t₀ i - l i ∧ t₀ i ≤ S.margin)
    {Z : Set ℂ} (hZ : IsCompact Z) (hZd : Z ⊆ straightDomain (slots n))
    {T : Fin r → Figure C} {K : Fin r → Set (ℝ × ℝ × ℝ)}
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ openCube ∧ LiesIn (T i) (K i) ∧ ∀ p ∈ K i,
      (pageInv (g i) (p.1, p.2.1)).1 ∈ Ioo (X₀ i) (X₁ i) ∧
        (p.1, p.2.1) ∉ range fun j : Fin (g i) => seamPlace (g i) (.inr j))
    (hKZ : ∀ i, ∀ p ∈ K i, windowPoint (g i) (a i) (p.1, p.2.1) ∈ Z)
    (E : ∀ i, Diagram (slotBoundary fun j : Fin (g i) => col ⟨j + a i, by have := h i; omega⟩)
      (slotBoundary fun j : Fin (g i) => col ⟨j + a i, by have := h i; omega⟩))
    (hE : ∀ i, (E i).figure = T i ⊔
      (slotBoundary fun j : Fin (g i) => col ⟨j + a i, by have := h i; omega⟩).cylinder) :
    ∃ D : Diagram (slotBoundary col) (slotBoundary col),
      D.figure = (⨆ i, (T i).map (windowSlab (g i) (a i) (t₀ i) (l i))).map (seamBox S t₂) ⊔
        (slotBoundary col).cylinder ∧
      (slotBoundaryIso col).inv ≫
          D.presentedVal hθ (slotBoundary_isCentred _) (slotBoundary_isCentred _) ≫
          (slotBoundaryIso col).hom =
        windowsOp a g m h (fun k => ((col k)ᘁ : C)) fun i =>
          (slotBoundaryIso fun j : Fin (g i) => col ⟨j + a i, by have := h i; omega⟩).inv ≫
            (E i).presentedVal hθ (slotBoundary_isCentred _) (slotBoundary_isCentred _) ≫
            (slotBoundaryIso fun j : Fin (g i) => col ⟨j + a i, by have := h i; omega⟩).hom := by
  have hd : 0 < S.margin - t₂ := sub_pos.2 ht₂
  obtain ⟨D, hD, hv⟩ := exists_membersJoined hθ a g m h col hX hslot hsep
    (α := fun i => (S.margin - t₀ i) / (S.margin - t₂)) (β := fun i => l i / (S.margin - t₂))
    (fun i => ⟨div_nonneg (by linarith [(ht i).2.2]) hd.le, div_pos (ht i).1 hd,
      by rw [← add_div, div_le_one hd]; linarith [(ht i).2.1]⟩) hK E hE
  let F₀ : Figure C := ⨆ i, (T i).map (windowSlab (g i) (a i) (t₀ i) (l i))
  have hF₀ : LiesIn F₀ (⋃ i, windowSlab (g i) (a i) (t₀ i) (l i) '' K i) :=
    LiesIn.iSup fun i => (hK i).2.2.1.map _
  have hslab : ∀ q ∈ ⋃ i, windowSlab (g i) (a i) (t₀ i) (l i) '' K i,
      q.2.2 ∈ Icc t₂ S.margin ∧ straightPoint q ∈ Z := fun q hq => by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨-, h0, h1⟩ := (hK i).2.1 hp
    obtain ⟨hl, hlo, hhi⟩ := ht i
    have := mul_pos hl h0
    have := mul_lt_mul_of_pos_left h1 hl
    refine ⟨⟨by simp only [windowSlab]; linarith, by simp only [windowSlab]; linarith⟩, ?_⟩
    simpa [windowSlab, straightPoint] using hKZ i p hp
  have hbox : F₀.map (pageBox n t₂ S.margin) =
      ⨆ i, (T i).map (windowBox n (g i) (a i) ((S.margin - t₀ i) / (S.margin - t₂))
        (l i / (S.margin - t₂))) := by
    rw [Figure.map_iSup]
    refine iSup_congr fun i => ?_
    rw [Figure.map_map ?_ ((contDiff_pageBox n t₂ S.margin).differentiable (by simp)),
      pageBox_comp_windowSlab]
    have hp : Differentiable ℝ (pageInv (g i)) :=
      contDiff_pageInv.differentiable (by simp)
    have h' : Differentiable ℝ fun p : ℝ × ℝ × ℝ => pageInv (g i) (p.1, p.2.1) :=
      hp.comp (by fun_prop)
    exact ((h'.fst.add_const _).prodMk (h'.snd.prodMk (by fun_prop)))
  obtain ⟨D', hD', hv'⟩ := exists_seamMoved S hθ t₂ col hZ hZd (F₀ := F₀) (by
      rintro q (⟨z, hz, rfl⟩ | ⟨u, hu, x, rfl⟩)
      exacts [hslab _ (hF₀.1 z hz), hslab _ (hF₀.2 u hu x)]) D (by rw [hbox]; exact hD)
  exact ⟨D', hD', by rw [hv', hv]⟩

end FieldTheoryResults.Orbifold

end
