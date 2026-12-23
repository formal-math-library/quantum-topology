/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookScreen
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterPage
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Rows

/-!
# The row at the seam

At the seam the strands of an open book are those of the row at rest: the triangles at the bottom
in the order of their fan, the slots, and the triangles at the top, with distinct places across
the screen.  The flattening puts them in the middle depth and stands the framings of the triangles
towards the viewer.  So they are the points of a centred boundary of the cube, whose list is the
row of every letter before its first flip.

## Main definitions

* `Stages.seamRow`: the strands of the row from left to right.
* `Coordinates.seamPoint`, `Coordinates.seamSlope`, `Coordinates.viewerScale`: where a strand
  crosses the seam, the turning of its framing and the scale that brings it to length one.
* `Coordinates.seamBoundary`: the boundary.

## Main results

* `Stages.seamRow_eq_pageRow`: the row of a letter.
* `Coordinates.exists_seamRoom`: the room between the places across.
* `Coordinates.flatScreen_seam`: the flattened screen at the seam.
* `Coordinates.seamBoundary_pointList`, `Coordinates.word_eq_seamRow`: the list and the word.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Coordinates (slant)
open Model (position mid halfWide peak)

variable {n : ℕ}

/-! ### The row -/

/-- The triangles at an extremity, from left to right. -/
def rowFan (n : ℕ) (top : Bool) : List (Index n) :=
  (bif top then [] else [.inr (.inr false)]) ++
    ((List.finRange n).flatMap fun k => [.inr (.inl (k.castSucc, top)), .inl (k, top)]) ++
    .inr (.inl (Fin.last n, top)) :: bif top then [.inr (.inr true)] else []

/-- **The strands of the row at rest**, from left to right. -/
def seamRow (n : ℕ) : List (PageStrand n) :=
  (rowFan n false).map (.inl ∘ number n) ++ (List.finRange n).map .inr ++
    (rowFan n true).map (.inl ∘ number n)

theorem mem_rowFan {top : Bool} {x : Index n} : x ∈ rowFan n top ↔ isUpperIndex x = top := by
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b
  · cases top <;> cases b <;> simp [rowFan, isUpperIndex]
  · cases g using Fin.lastCases <;> cases top <;> cases b <;> simp [rowFan, isUpperIndex]
  · cases top <;> cases b <;> simp [rowFan, isUpperIndex]

theorem pairwise_rowFan (top : Bool) :
    (rowFan n top).Pairwise fun x y => fanPlace x < fanPlace y := by
  cases top <;>
    simp [rowFan, List.pairwise_append, List.pairwise_flatMap, fanPlace, column] <;>
    (repeat' apply And.intro) <;>
    first
    | exact (List.pairwise_lt_finRange _).imp fun h => by omega
    | (intros; omega)

theorem mem_seamRow (x : PageStrand n) : x ∈ seamRow n := by
  rcases x with x | k
  · obtain ⟨y, rfl⟩ := (number n).surjective x
    cases h : isUpperIndex y <;> simp [seamRow, mem_rowFan, h]
  · simp [seamRow]

/-- A triangle of the row at rest in its block. -/
theorem restPath_block (y : Index n) :
    bif isUpperIndex y then mid n + 15 * (n + 1) ≤ (slant (restPath n (.inl (number n y)))).re
      else (slant (restPath n (.inl (number n y)))).re ≤ mid n - 15 * (n + 1) := by
  obtain ⟨⟨m, hm⟩, hne⟩ := rowTable_corners y
  have hi := (isStage_rowTable n).injective_corners (number n y)
  cases h : isUpperIndex y <;> simp only [h, cond_true, cond_false] at hm hne ⊢
  · exact (isCentres_slots.centroid_bottom hi hm hne).1.2
  · exact (isCentres_slots.centroid_top hi hm hne).1.1

/-- **The row runs from left to right.** -/
theorem pairwise_seamRow (n : ℕ) : (seamRow n).Pairwise fun x y =>
    (slant (restPath n x)).re < (slant (restPath n y)).re := by
  have hfan : ∀ top, ((rowFan n top).map (Sum.inl ∘ number n) : List (PageStrand n)).Pairwise
      fun x y => (slant (restPath n x)).re < (slant (restPath n y)).re := fun top => by
    rw [List.pairwise_map]
    refine (pairwise_rowFan top).imp_of_mem fun {x y} hx hy h => ?_
    exact across_row_lt (c := slots n) (fun _ => rfl) (fun _ => rfl)
      ((mem_rowFan.1 hx).trans (mem_rowFan.1 hy).symm) h
  have hslot : ∀ k : Fin n, (slant (restPath n (.inr k))).re = k.val := fun k => by
    simp [restPath, slots, Coordinates.slant_re]
  have hmid : ∀ k : Fin n, |(k.val : ℝ) - mid n| ≤ n + 1 := fun k => by
    have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    rw [abs_le]
    constructor <;> simp only [mid] <;> linarith [(k.val.cast_nonneg : (0 : ℝ) ≤ k.val)]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hblock : ∀ {top : Bool} {x : PageStrand n}, x ∈ (rowFan n top).map (Sum.inl ∘ number n) →
      bif top then mid n + 15 * (n + 1) ≤ (slant (restPath n x)).re
        else (slant (restPath n x)).re ≤ mid n - 15 * (n + 1) := fun {top x} hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain rfl := mem_rowFan.1 hy
    exact restPath_block y
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hfan false, List.pairwise_map.2 ?_,
    fun x hx z hz => ?_⟩, hfan true, fun x hx z hz => ?_⟩
  · refine (List.pairwise_lt_finRange n).imp fun {j k} h => ?_
    rw [hslot, hslot]
    exact_mod_cast h
  · have h₁ := hblock hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz
    rw [hslot]
    obtain ⟨h₂, -⟩ := abs_le.1 (hmid k)
    simp only [cond_false] at h₁
    linarith
  · have h₂ := hblock hz
    simp only [cond_true] at h₂
    rcases List.mem_append.1 hx with hx | hx
    · have h₁ := hblock hx
      simp only [cond_false] at h₁
      linarith
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      rw [hslot]
      obtain ⟨-, h₁⟩ := abs_le.1 (hmid k)
      linarith

/-- The strands of the row stand at distinct places across. -/
theorem injective_slant_restPath (n : ℕ) :
    Function.Injective fun x : PageStrand n => (slant (restPath n x)).re := by
  intro x y h
  by_contra hne
  have hsymm : Std.Symm fun u v : PageStrand n =>
      (slant (restPath n u)).re ≠ (slant (restPath n v)).re := ⟨fun _ _ h => h.symm⟩
  exact ((pairwise_seamRow n).imp (S := fun u v : PageStrand n =>
    (slant (restPath n u)).re ≠ (slant (restPath n v)).re) fun h => ne_of_lt h).forall
      (mem_seamRow x) (mem_seamRow y) hne h

/-- **The row is that of every letter before its first flip.** -/
theorem seamRow_eq_pageRow (a : Fin (n - 1) × Bool) :
    seamRow n = pageRow a 0 (pictureRow (windowStep a.2 0)) := by
  have hstep : ∀ b, windowStep b 0 ≠ 4 := by decide
  have h₀ : (0 : ℝ) ∈ Set.Icc (turnTime a.2 (0 : Fin 10)) (turnTime a.2 ((0 : Fin 10) + 1 : ℕ)) :=
    ⟨le_of_eq (by simp [turnTime]), by
      have := turnTime_le_succ a.2 0; simpa [turnTime] using this⟩
  have p₀ := pairwise_pageRow a 0 h₀ fun h => absurd h (hstep _)
  rw [pagePath_zero] at p₀
  have nodup : ∀ {L : List (PageStrand n)}, L.Pairwise (fun x y =>
      (slant (restPath n x)).re < (slant (restPath n y)).re) → L.Nodup := fun h =>
    List.nodup_iff_pairwise_ne.2 (h.imp fun h e => h.ne (by rw [e]))
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => absurd h' h.not_gt) (pairwise_seamRow n) p₀
    ((List.perm_ext_iff_of_nodup (nodup (pairwise_seamRow n)) (nodup p₀)).2 fun x =>
      iff_of_true (mem_seamRow x) (mem_pageRow a 0 (List.Perm.refl _) x))

/-- **The framings of the row point out of the screen backwards**, from the last corner to the
first. -/
theorem laneFraming_rowTable_im_neg (i : Fin (4 * (n + 1))) :
    (Cell.laneFraming (slots n) (rowTable n i)).im < 0 := by
  obtain ⟨y, rfl⟩ := (number n).surjective i
  have hp := Model.one_lt_peak n
  have hband : ∀ v : Model.Vertex n, v ≠ .bottom → v ≠ .top →
      |(position (slots n) v).im| ≤ 1 := fun v hb ht => (isCentres_slots.band hb ht).2
  have hgl : ∀ g : Fin (n + 1), |(position (slots n) (gapLeft g)).im| ≤ 1 := fun g => by
    unfold gapLeft
    split_ifs <;> exact hband _ (by simp) (by simp)
  have hgr : ∀ g : Fin (n + 1), |(position (slots n) (gapRight g)).im| ≤ 1 := fun g => by
    unfold gapRight
    split_ifs <;> exact hband _ (by simp) (by simp)
  have hb : (position (slots n) Model.Vertex.bottom).im = -peak n := by simp [position]
  have ht : (position (slots n) Model.Vertex.top).im = peak n := by simp [position]
  rcases y with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases b <;>
    simp [Cell.laneFraming, rowTable, rowStage, rowClockwise, turnover, row,
      Equiv.swap_apply_def, hb, ht]
  all_goals first
    | linarith [(abs_le.1 (hgl g)).1, (abs_le.1 (hgr g)).2, (abs_le.1 (hgl g)).2,
        (abs_le.1 (hgr g)).1]
    | linarith [(abs_le.1 (hband (.leftEnd k) (by simp) (by simp))).1,
        (abs_le.1 (hband (.leftEnd k) (by simp) (by simp))).2,
        (abs_le.1 (hband (.rightEnd k) (by simp) (by simp))).1,
        (abs_le.1 (hband (.rightEnd k) (by simp) (by simp))).2]
    | linarith [(abs_le.1 (hband .leftUp (by simp) (by simp))).1,
        (abs_le.1 (hband .leftUp (by simp) (by simp))).2,
        (abs_le.1 (hband .rightDown (by simp) (by simp))).1,
        (abs_le.1 (hband .rightDown (by simp) (by simp))).2]

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

open Model (mid centres)
open Cell (straightPoint)
open Stages (PageStrand restPath seamRow rowTable slots)

variable {n : ℕ}

/-! ### The seam data -/

theorem slant_straightPos_re (z : ℂ) :
    (slant (straightPos n z)).re = mid n + straightScale n * ((slant z).re - mid n) := by
  simp [straightPos_eq, slant_re, Complex.real_smul]
  ring

/-- **The point of the slanted page at which a strand of the row crosses the seam.** -/
def seamPoint (n : ℕ) (x : PageStrand n) : ℂ :=
  slant (straightPos n (restPath n x))

/-- The slope that stands the framing of a triangle of the row towards the viewer. -/
def seamSlope (n : ℕ) (i : Fin (4 * (n + 1))) : ℝ :=
  (slant (Cell.laneFraming (slots n) (rowTable n i))).re /
    (Cell.laneFraming (slots n) (rowTable n i)).im

/-- The scale that brings a framing to length one towards the viewer. -/
def viewerScale (n : ℕ) (F : ℂ) : ℝ :=
  -1 / (straightScale n * F.im)

theorem viewerScale_pos (i : Fin (4 * (n + 1))) :
    0 < viewerScale n (Cell.laneFraming (slots n) (rowTable n i)) :=
  div_pos_of_neg_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg (straightScale_pos n) (Stages.laneFraming_rowTable_im_neg i))

/-- **The room between the places across.** -/
theorem exists_seamRoom (n : ℕ) : ∃ ρ' > 0,
    Pairwise fun x y : PageStrand n => 3 * ρ' ≤ |(seamPoint n x).re - (seamPoint n y).re| := by
  have h : ∀ᶠ r : ℝ in 𝓝 0, ∀ x y : PageStrand n, x ≠ y →
      3 * r < |(seamPoint n x).re - (seamPoint n y).re| := by
    refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
    by_cases hxy : x = y
    · exact .of_forall fun r h => absurd hxy h
    have hgap : 0 < |(seamPoint n x).re - (seamPoint n y).re| / 3 := by
      refine div_pos (abs_pos.2 (sub_ne_zero.2 fun e => hxy ?_)) three_pos
      simp only [seamPoint, slant_straightPos_re] at e
      exact Stages.injective_slant_restPath n (by simpa [(straightScale_pos n).ne'] using e)
    filter_upwards [Iio_mem_nhds hgap] with r hr _
    linarith [show r < |(seamPoint n x).re - (seamPoint n y).re| / 3 from hr]
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨d / 2, half_pos hd, fun x y hxy => (h (y := d / 2)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hd)]; linarith) x y hxy).le⟩

/-- A strand of the row is inside the hexagon. -/
theorem restPath_mem_openHexagon (x : PageStrand n) : restPath n x ∈ openHexagon n := by
  rcases x with i | k
  · exact (offSlits_of_mem_straightDomain
      (Cell.centroid_mem_straightDomain (Stages.isStage_rowTable n) i)).2
  · exact mem_openHexagon_of_near Stages.isCentres_slots (k := k) (by simp [restPath])

theorem abs_seamPoint_im_le (x : PageStrand n) : |(seamPoint n x).im| ≤ 1 / 4 := by
  have h := (abs_slanted_le (restPath_mem_openHexagon x) (r := 0) ⟨le_rfl, zero_le_one⟩).2
  simpa [seamPoint, slant] using h

/-- The point of the square of a strand of the row. -/
def seamPlace (n : ℕ) (x : PageStrand n) : ℝ × ℝ :=
  (1 / 2, 4 / 3 * ((seamPoint n x).re - mid n) + 1 / 2)

theorem seamPlace_mem (x : PageStrand n) : seamPlace n x ∈ openSquare := by
  obtain ⟨h₀, h₁⟩ := abs_le.1 (abs_slanted_le (restPath_mem_openHexagon x) (r := 1)
    ⟨zero_le_one, le_rfl⟩).1
  have e : (seamPoint n x).re = (straightPos n (restPath n x)).re +
      1 / 20 * (straightPos n (restPath n x)).im := by
    rw [seamPoint, slant_re]
    ring
  refine ⟨⟨by norm_num [seamPlace], by norm_num [seamPlace]⟩, ?_, ?_⟩ <;>
    simp only [seamPlace, e] <;> linarith

/-! ### The flattened screen at the seam -/

section Screen

variable {κ : Type*} [Fintype κ] {ε ε' ρ' η : ℝ} {qc : κ → ℂ} {t₀ : κ → ℝ} {a : κ → ℝ × ℝ}
  {ρ v : ℝ}

/-- **At the seam the flattened screen** puts a strand of the row at its point of the middle
depth and brings the framing of a triangle to the direction of the viewer. -/
theorem flatScreen_seam (hε'₀ : 0 < ε') (hε' : ε' ≤ 1 / 4) (hρ' : 0 < ρ') (hη : 0 < η)
    (hv₀ : 0 < v) (hv : v < 1 / 4)
    (hq : Pairwise fun x y : PageStrand n => 3 * ρ' ≤ |(seamPoint n x).re - (seamPoint n y).re|)
    (hε : 1 - 2 * ε ≠ 0) {i : Fin (4 * (n + 1))} {p : ℝ × ℝ × ℝ}
    (hp : straightPoint p = restPath n (.inl i)) {j : ℤ} (ht : |p.2.2 - j| < ε' / 2)
    (hcol : ∀ x, columnDepth qc t₀ a ρ v p.2.2 x = 0) :
    let G := fun z => flatScreen n ε (fun i => seamPoint n (.inl i)) (seamSlope n) ε' ρ' η qc t₀ a
      ρ v (screen n ε z)
    G p = ((seamPlace n (.inl i)).1, (seamPlace n (.inl i)).2,
        (1 - ε - p.2.2) / (1 - 2 * ε)) ∧
      fderiv ℝ G p (viewerScale n (Cell.laneFraming (slots n) (rowTable n i)) •
        Cell.toSpace (Cell.laneFraming (slots n) (rowTable n i)) 0) = (1, 0, 0) := by
  intro G
  set F := Cell.laneFraming (slots n) (rowTable n i) with hF
  set e := viewerScale n F
  set q : Fin (4 * (n + 1)) → ℂ := fun i => seamPoint n (.inl i)
  have hq' : Pairwise fun i i' => 3 * ρ' ≤ |(q i).re - (q i').re| :=
    fun i i' h => hq (Sum.inl_injective.ne h)
  have hbump : ∀ w, ε' / 2 ≤ w → w ≤ 1 / 4 → seamBump w p.2.2 = 1 := fun w hw hw' => by
    rw [show p.2.2 = (p.2.2 - j) + j by ring, seamBump_add_int]
    exact seamBump_eq_one (by linarith) hw' (ht.le.trans hw)
  have hseam : ∀ y : ℂ, |y.re - (q i).re| ≤ ρ' → |y.im - (q i).im| ≤ η →
      flatPage q (seamSlope n) ε' ρ' η qc t₀ a ρ v p.2.2 y =
        ⟨y.re - seamSlope n i * (y.im - (q i).im), y.im - (q i).im⟩ := fun y hre him => by
    rw [flatPage, seamShift_near _ hε'₀ hε' hρ' hη hq' _ hre him,
      hbump _ le_rfl (by linarith), hbump _ (by linarith) hε']
    simp [columnShift, hcol]
  have hG : ∀ z : ℝ × ℝ × ℝ, z.2.2 = p.2.2 →
      |(slant (straightPos n (straightPoint z))).re - (q i).re| ≤ ρ' →
      |(slant (straightPos n (straightPoint z))).im - (q i).im| ≤ η →
      G z = (1 / 2 - ((slant (straightPos n (straightPoint z))).im - (q i).im),
        4 / 3 * ((slant (straightPos n (straightPoint z))).re -
          seamSlope n i * ((slant (straightPos n (straightPoint z))).im - (q i).im) - mid n) +
            1 / 2, (1 - ε - p.2.2) / (1 - 2 * ε)) := fun z hz hre him => by
    have h := screenPage_flatScreen n ε q (seamSlope n) ε' ρ' η qc t₀ a ρ v (screen n ε z)
    rw [screenTime_screen n hε, screenPage_screen, hz, hseam _ hre him] at h
    obtain ⟨h₁, h₂⟩ := Complex.ext_iff.1 h
    simp only [screenPage] at h₁ h₂
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (flatScreen n ε q _ ε' ρ' η qc t₀ a ρ v (screen n ε z)).1 = _
      dsimp only
      linarith
    · show (flatScreen n ε q _ ε' ρ' η qc t₀ a ρ v (screen n ε z)).2.1 = _
      dsimp only
      linarith
    · show (screen n ε z).2.2 = _
      simp [screen, hz]
  have hpq : slant (straightPos n (straightPoint p)) = q i := by rw [hp]; rfl
  refine ⟨?_, ?_⟩
  · rw [hG p rfl (by simp [hpq, hρ'.le]) (by simp [hpq, hη.le]), hpq]
    simp [seamPlace, q]
  -- along the framing
  set u : ℂ := (straightScale n * e) • F
  have hline : ∀ s : ℝ, slant (straightPos n (straightPoint (p + s • (e • Cell.toSpace F 0)))) =
      q i + s • slant u := fun s => by
    rw [← hpq]
    apply Complex.ext <;>
      simp [slant, straightPos_eq, straightPoint, Cell.toSpace, u, Complex.real_smul] <;> ring
  have hu : (slant u).im = -1 ∧ (slant u).re = seamSlope n i * -1 := by
    have hF0 : F.im ≠ 0 := (Stages.laneFraming_rowTable_im_neg i).ne
    have hs := (straightScale_pos n).ne'
    have he : straightScale n * e * F.im = -1 := by
      simp only [e, viewerScale]
      field_simp
    simp only [u, seamSlope, ← hF, slant, Complex.add_im, Complex.ofReal_im, add_zero,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.add_re, Complex.ofReal_re]
    refine ⟨he, ?_⟩
    field_simp
    linear_combination (20 * F.re + F.im) * he
  have hd : Differentiable ℝ G :=
    ((contDiff_flatScreen n ε q (seamSlope n) ε' ρ' η qc t₀ a ρ v hv₀ hv).comp
      (contDiff_screen n ε)).differentiable (by simp)
  refine ((hd p).hasFDerivAt.hasLineDerivAt _).unique ?_
  show HasDerivAt (fun s : ℝ => G (p + s • (e • Cell.toSpace F 0))) (1, 0, 0) 0
  refine HasDerivAt.congr_of_eventuallyEq (f := fun s : ℝ =>
    ((1 / 2 : ℝ) + s, 4 / 3 * ((q i).re - mid n) + 1 / 2, (1 - ε - p.2.2) / (1 - 2 * ε)))
    (((hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)).prodMk
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))) ?_
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, |(q i + s • slant u).re - (q i).re| < ρ' ∧
      |(q i + s • slant u).im - (q i).im| < η :=
    (((continuous_abs.comp ((Complex.continuous_re.comp (continuous_const.add
      (continuous_id.smul continuous_const))).sub continuous_const)).continuousAt).eventually_lt
        continuousAt_const (by simpa [q] using hρ')).and
      (((continuous_abs.comp ((Complex.continuous_im.comp (continuous_const.add
        (continuous_id.smul continuous_const))).sub continuous_const)).continuousAt).eventually_lt
          continuousAt_const (by simpa [q] using hη))
  filter_upwards [hnear] with s hs
  rw [hG _ (by simp [Cell.toSpace]) (by rw [hline]; exact hs.1.le) (by rw [hline]; exact hs.2.le),
    hline]
  simp [Complex.real_smul, hu.1, hu.2]
  ring

end Screen

/-! ### The boundary -/

variable {C : Type u} (col : PageStrand n → C)

/-- The end at the seam of a strand of the row: a triangle directed against its order, a slot
downwards. -/
def seamEnd (x : PageStrand n) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  (seamPlace n x, (1, 0), col x, Sum.elim (fun i => !(rowTable n i).2) (fun _ => false) x)

theorem seamPlace_lt_iff {x y : PageStrand n} :
    (seamPlace n x).2 < (seamPlace n y).2 ↔
      (slant (restPath n x)).re < (slant (restPath n y)).re := by
  simp [seamPlace, seamPoint, slant_straightPos_re, straightScale_pos n]

/-- **The boundary at the seam.** -/
def seamBoundary : Boundary C where
  pts := range (seamEnd col)
  finite := finite_range _
  mem_openSquare := by rintro _ ⟨x, rfl⟩; exact seamPlace_mem x
  framing_ne_zero := by rintro _ ⟨x, rfl⟩; simp [seamEnd]
  position_injective := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    refine congrArg _ (Stages.injective_slant_restPath n ?_)
    have e : (seamPlace n x).2 = (seamPlace n y).2 := congrArg Prod.snd h
    exact le_antisymm (not_lt.1 fun h' => (seamPlace_lt_iff.2 h').ne' e)
      (not_lt.1 fun h' => (seamPlace_lt_iff.2 h').ne e)

theorem seamBoundary_isCentred : (seamBoundary col).IsCentred := by
  rintro _ ⟨x, rfl⟩
  exact ⟨rfl, rfl⟩

/-- **The list of the boundary is the row.** -/
theorem seamBoundary_pointList :
    (seamBoundary col).pointList = (seamRow n).map (seamEnd col) := by
  refine (Boundary.eq_pointList _ ?_ fun a => ?_).symm
  · exact List.pairwise_map.2 ((Stages.pairwise_seamRow n).imp fun h =>
      Or.inl (seamPlace_lt_iff.2 h))
  · rw [List.mem_map]
    exact ⟨fun ⟨x, _, e⟩ => ⟨x, e⟩, fun ⟨x, e⟩ => ⟨x, Stages.mem_seamRow x, e⟩⟩

/-- **A row at the bottom or at the top reads the word of the row.** -/
theorem word_eq_seamRow [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {D : Diagram (seamBoundary col) (seamBoundary col)} (P : D.Row) {top : Bool}
    (hP : P.height = RibbonGraphB.level top) :
    P.word = (seamRow n).map fun x => (seamEnd col x).2.2 := by
  have h := P.pointList_of_level hP (by cases top <;> exact seamBoundary_isCentred col)
  rw [show (if top then seamBoundary col else seamBoundary col) = seamBoundary col from ite_self _,
    seamBoundary_pointList] at h
  simpa [List.map_ofFn, Diagram.rowWord, Function.comp_def] using
    (congrArg (List.map fun p => p.2.2) h).symm

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end
