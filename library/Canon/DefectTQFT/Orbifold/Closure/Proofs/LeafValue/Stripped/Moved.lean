/-
The picture of the stairs moved by a map of space that keeps the heights.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.FrontMotion

/-!
# Stairs moved at their heights

A map of space that keeps the heights, moves the lines of each layer across in an increasing way
and rests near the strands outside the middle carries a picture of the stairs to one with the same
levels, places and width.

## Main definitions

* `FurtherProofs.Orbifold.StairPicture.layerMarks`: the lines of a layer.
* `FurtherProofs.Orbifold.StairPicture.IsKeptBy`: the maps above.
* `FurtherProofs.Orbifold.StairPicture.moved`: the picture of the image.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] {g : ℕ}
  {E : Figure C} {T : C} {sl : Fin g → C} {coupon : RegionIndex g → Bool → Arrow C}

/-! ### Ribbons along paths in an image -/

/-- The identity keeps the side of the viewer. -/
theorem keepsViewer_id : KeepsViewer (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) :=
  ⟨rfl, one_pos, Function.injective_id⟩

/-- A linear map that keeps the viewer carries a vector that is seen to one that is seen. -/
theorem snd_ne_zero_map {M : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} (hM : KeepsViewer M) {v : ℝ × ℝ × ℝ}
    (hv : v.2 ≠ 0) : (M v).2 ≠ 0 := fun h => by
  have e : M v = M (((M v).1 / (M (1, 0, 0)).1) • (1, 0, 0)) := by
    rw [map_smul]
    exact Prod.ext (by simp [hM.pos.ne']) (by simp [h, hM.axis])
  exact hv (by rw [hM.injective e]; simp)

/-- **The image of a path of a ribbon shows the ribbon**, where the side of the viewer is kept. -/
theorem ShowsPath.map {F : Figure C} {X : C} {d : Bool} {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : ShowsPath F X d γ I) {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : ContDiff ℝ ∞ G)
    (hM : ∀ t ∈ I, KeepsViewer (fderiv ℝ G (γ t))) : ShowsPath (F.map G) X d (G ∘ γ) I := by
  intro t ht
  obtain ⟨hγ, hne, ν, hν, hmem⟩ := h t ht
  have hd : deriv (G ∘ γ) t = fderiv ℝ G (γ t) (deriv γ t) :=
    fderiv_comp_deriv t ((hG.differentiable (by simp)) _) (hγ.differentiableAt (by simp))
  refine ⟨hG.contDiffAt.comp t hγ, ?_, fderiv ℝ G (γ t) ν, ?_, _, hmem, ?_⟩
  · rw [hd]
    exact snd_ne_zero_map (hM t ht) hne
  · rw [hd]
    exact viewerPart_pos_map (hM t ht) hν
  · simp [hd]

/-- The image of a thread shows it, the heights being kept. -/
theorem ShowsThread.map {F : Figure C} {c : C × Bool} {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : ShowsThread F c γ I) {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : ContDiff ℝ ∞ G)
    (hh : ∀ y, (G y).2.2 = y.2.2) (hM : ∀ t ∈ I, KeepsViewer (fderiv ℝ G (γ t))) :
    ShowsThread (F.map G) c (G ∘ γ) I :=
  ⟨h.1.map hG hM, fun z hz => (hh _).trans (h.2 z hz)⟩

/-- A map that keeps the heights keeps those of vectors. -/
theorem fderiv_height {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : ContDiff ℝ ∞ G)
    (hh : ∀ y, (G y).2.2 = y.2.2) (y v : ℝ × ℝ × ℝ) : (fderiv ℝ G y v).2.2 = v.2.2 :=
  DFunLike.congr_fun (((hG.differentiable (by simp) y).hasFDerivAt.snd.snd).unique
    (((hasFDerivAt_id (𝕜 := ℝ) y).snd.snd).congr_of_eventuallyEq (Eventually.of_forall hh))) v

/-! ### The levels -/

namespace StairPicture

variable (P : StairPicture E T sl coupon)

/-- The levels of a run move away from the middle. -/
theorem step_mono (h : Bool) (i : Fin 2) {m n : ℕ} (hmn : m ≤ n)
    (hn : n ≤ (regionOrder g).length) :
    outward h * P.step h i m ≤ outward h * P.step h i n := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    exact (ih (Nat.le_of_succ_le hn)).trans (P.step_lt h i n (Nat.lt_of_succ_le hn)).le

/-- Between two levels of a run are times outside the middle, in the span of the right side. -/
theorem band_mem (h : Bool) (i : Fin 2) {m : ℕ} (hm : m < (regionOrder g).length) {z : ℝ}
    (hz : z ∈ Icc (min (P.step h i m) (P.step h i (m + 1)))
      (max (P.step h i m) (P.step h i (m + 1)))) :
    z ∈ sideSpan P.step g i true ∧ z ∉ Ioo (P.cut 1) (P.cut 2) := by
  have l₁ := P.step_mono h i (Nat.zero_le m) hm.le
  have l₂ := P.step_lt h i m hm
  have l₃ := P.step_mono h i (Nat.succ_le_of_lt hm) le_rfl
  have c01 : P.cut 0 < P.cut 1 := P.cut_mono (by decide)
  have c12 : P.cut 1 < P.cut 2 := P.cut_mono (by decide)
  have c23 : P.cut 2 < P.cut 3 := P.cut_mono (by decide)
  have eF := P.step_mono false i (Nat.zero_le (regionOrder g).length) le_rfl
  have eT := P.step_mono true i (Nat.zero_le (regionOrder g).length) le_rfl
  have z₀ : P.step false i 0 ≤ P.cut 1 := by
    rw [P.step_zero]
    fin_cases i <;> simp [c01.le]
  have z₁ : P.cut 2 ≤ P.step true i 0 := by
    rw [P.step_zero]
    fin_cases i <;> simp [c23.le]
  have s₀ : sideSpan P.step g i true =
      Icc (P.step false i (regionOrder g).length) (P.step true i (regionOrder g).length) := rfl
  rw [s₀]
  simp only [mem_Icc, mem_Ioo, not_and, not_lt, min_le_iff, le_max_iff] at hz ⊢
  cases h <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at l₁ l₂ l₃ eF eT <;>
    rcases hz with ⟨h₁ | h₁, h₂ | h₂⟩ <;>
      refine ⟨⟨by linarith, by linarith⟩, fun h₃ => ?_⟩ <;> linarith

/-- The times of a band as a run reads them. -/
theorem runTime_subset (h : Bool) (a b : ℝ) : runTime h a b ⊆ Icc (min a b) (max a b) := by
  cases h <;> exact Icc_subset_Icc (by simp) (by simp)

/-- The strands are shown outside the middle only. -/
theorem threadSpan_outside {s : RegionStrand g} {h : Bool} {z : ℝ}
    (hz : z ∈ threadSpan P.cut P.step s h) : z ∉ Ioo (P.cut 1) (P.cut 2) := by
  have h₁ := hz.1.1
  cases h <;> simp [runTime] at h₁ <;> simp only [mem_Ioo, not_and, not_lt] <;> intro <;> linarith

/-- **The lines of a layer**: its sides, the runners, the legs at its coupons and its turns. -/
def layerMarks (i : Fin 2) : Set (ℝ × ℝ × ℝ) :=
  ((⋃ right, P.side i right '' sideSpan P.step g i right) ∪
    ⋃ (h : Bool) (m : Fin (regionOrder g).length)
      (_ : ∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i),
      P.runner h i m '' runTime h (P.step h i m) (P.step h i (m + 1))) ∪
  ((⋃ (h : Bool) (x : RegionIndex g) (_ : layerOf x = i) (k : Bool × Bool),
      P.corner h x k '' Icc 0 1) ∪
    ⋃ h, P.apex h i '' Icc 0 1)

variable {P}

theorem side_mem_layerMarks {i : Fin 2} {right : Bool} {z : ℝ}
    (hz : z ∈ sideSpan P.step g i right) : P.side i right z ∈ P.layerMarks i :=
  .inl (.inl (mem_iUnion.2 ⟨right, mem_image_of_mem _ hz⟩))

theorem runner_mem_layerMarks {h : Bool} {i : Fin 2} {m : Fin (regionOrder g).length}
    (hm : ∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) {z : ℝ}
    (hz : z ∈ runTime h (P.step h i m) (P.step h i (m + 1))) :
    P.runner h i m z ∈ P.layerMarks i :=
  .inl (.inr (mem_iUnion.2 ⟨h, mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨hm, mem_image_of_mem _ hz⟩⟩⟩))

theorem corner_mem_layerMarks {h : Bool} {x : RegionIndex g} {k : Bool × Bool} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : P.corner h x k t ∈ P.layerMarks (layerOf x) :=
  .inr (.inl (mem_iUnion.2 ⟨h, mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨rfl, mem_iUnion.2
    ⟨k, mem_image_of_mem _ ht⟩⟩⟩⟩))

theorem apex_mem_layerMarks {h : Bool} {i : Fin 2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.apex h i t ∈ P.layerMarks i :=
  .inr (.inr (mem_iUnion.2 ⟨h, mem_image_of_mem _ ht⟩))

/-- **The maps that move a picture of the stairs**: they keep the heights and, on the lines of a
layer, the depths; there they act across by increasing functions `F` that rest between `lo` and
`hi`; outside the middle they rest near the points between `lo` and `hi`. -/
structure IsKeptBy (P : StairPicture E T sl coupon) (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (F : Fin 2 → ℝ → ℝ → ℝ) (lo hi : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ G
  height : ∀ y, (G y).2.2 = y.2.2
  mark : ∀ i, ∀ y ∈ P.layerMarks i, (G y).1 = y.1 ∧ (G y).2.1 = F i y.2.2 y.2.1 ∧
    KeepsViewer (fderiv ℝ G y)
  mono : ∀ i z, StrictMono (F i z)
  rests : ∀ i z, ∀ w ∈ Icc lo hi, F i z w = w
  range : ∀ s, lo ≤ P.place s - P.gap ∧ P.place s + P.gap ≤ hi
  fixed : ∀ y : ℝ × ℝ × ℝ, y.2.2 ∉ Ioo (P.cut 1) (P.cut 2) → y.2.1 ∈ Ioo lo hi → G =ᶠ[𝓝 y] id
  apex : ∀ h i, ∀ t ∈ Icc (0 : ℝ) 1,
    0 < (fderiv ℝ G (P.apex h i t) (deriv (P.apex h i) t)).2.1

namespace IsKeptBy

variable {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F : Fin 2 → ℝ → ℝ → ℝ} {lo hi : ℝ}
  (hG : P.IsKeptBy G F lo hi)
include hG

/-- Outside the middle nothing within the width of a strand moves. -/
theorem near {s : RegionStrand g} {y : ℝ × ℝ × ℝ} (hy : y.2.2 ∉ Ioo (P.cut 1) (P.cut 2))
    (hs : |y.2.1 - P.place s| < P.gap) :
    G y = y ∧ KeepsViewer (fderiv ℝ G y) := by
  obtain ⟨h₁, h₂⟩ := hG.range s
  obtain ⟨h₃, h₄⟩ := abs_lt.1 hs
  have he := hG.fixed y hy ⟨by linarith, by linarith⟩
  exact ⟨he.eq_of_nhds, by rw [he.fderiv_eq, fderiv_id]; exact keepsViewer_id⟩

theorem place_add_lt {i : Fin 2} {z w : ℝ} {s : RegionStrand g} (h : P.place s + P.gap < w) :
    P.place s + P.gap < F i z w := by
  have := hG.mono i z h
  rwa [hG.rests i z _ ⟨by linarith [(hG.range s).1, P.gap_pos], (hG.range s).2⟩] at this

theorem add_lt_place {i : Fin 2} {z w : ℝ} {s : RegionStrand g} (h : w + P.gap < P.place s) :
    F i z w + P.gap < P.place s := by
  have := hG.mono i z (show w < P.place s - P.gap by linarith)
  rw [hG.rests i z _ ⟨(hG.range s).1, by linarith [(hG.range s).2, P.gap_pos]⟩] at this
  linarith

theorem deriv_height {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    (deriv (G ∘ γ) t).2.2 = (deriv γ t).2.2 := by
  rw [fderiv_comp_deriv t (hG.smooth.differentiable (by simp) _) hγ]
  exact fderiv_height hG.smooth hG.height _ _

end IsKeptBy

variable {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F : Fin 2 → ℝ → ℝ → ℝ} {lo hi : ℝ}

/-- **The picture of the image** of a map that keeps the picture. -/
def moved (P : StairPicture E T sl coupon) (hG : P.IsKeptBy G F lo hi) :
    StairPicture (E.map G) T sl coupon where
  cut := P.cut
  cut_mono := P.cut_mono
  cut_mem := P.cut_mem
  cut_middle := P.cut_middle
  step := P.step
  step_zero := P.step_zero
  step_lt := P.step_lt
  step_last := P.step_last
  place := P.place
  gap := P.gap
  gap_pos := P.gap_pos
  place_apart := P.place_apart
  thread s h := G ∘ P.thread s h
  thread_shows s h := (P.thread_shows s h).map hG.smooth hG.height fun z hz =>
    (hG.near (by rw [(P.thread_shows s h).2 z hz]; exact P.threadSpan_outside hz)
      (P.thread_place s h z hz)).2
  thread_place s h z hz := by
    rw [Function.comp_apply, (hG.near
      (by rw [(P.thread_shows s h).2 z hz]; exact P.threadSpan_outside hz)
      (P.thread_place s h z hz)).1]
    exact P.thread_place s h z hz
  thread_depth s h z hz := by
    rw [Function.comp_apply, (hG.near
      (by rw [(P.thread_shows s h).2 z hz]; exact P.threadSpan_outside hz)
      (P.thread_place s h z hz)).1]
    exact P.thread_depth s h z hz
  side i right := G ∘ P.side i right
  side_shows i right := (P.side_shows i right).map hG.smooth hG.height fun z hz =>
    (hG.mark i _ (side_mem_layerMarks hz)).2.2
  side_beyond i right z hz s := by
    have h := P.side_beyond i right z hz s
    rw [Function.comp_apply, (hG.mark i _ (side_mem_layerMarks hz)).2.1]
    cases right
    · simp only [outward, Bool.false_eq_true, if_false] at h ⊢
      linarith [hG.add_lt_place (i := i) (z := (P.side i false z).2.2) (s := s)
        (show (P.side i false z).2.1 + P.gap < P.place s by linarith)]
    · simp only [outward, if_true] at h ⊢
      linarith [hG.place_add_lt (i := i) (z := (P.side i true z).2.2) (s := s)
        (show P.place s + P.gap < (P.side i true z).2.1 by linarith)]
  side_depth i right z hz := by
    rw [Function.comp_apply, (hG.mark i _ (side_mem_layerMarks hz)).1]
    exact P.side_depth i right z hz
  point h i m := G (P.point h i m)
  side_ends h i := congrArg G (P.side_ends h i)
  runner h i m := G ∘ P.runner h i m
  runner_shows h i m hm := (P.runner_shows h i m hm).map hG.smooth hG.height fun z hz =>
    (hG.mark i _ (runner_mem_layerMarks hm hz)).2.2
  runner_crosses h i m hm := by
    obtain ⟨⟨e₁, e₂⟩, hall⟩ := P.runner_crosses h i m hm
    have hlt : P.step h i m ∈ runTime h (P.step h i m) (P.step h i (m + 1)) ∧
        P.step h i (m + 1) ∈ runTime h (P.step h i m) (P.step h i (m + 1)) := by
      have := P.step_lt h i m m.2
      cases h <;> simp only [runTime, outward, Bool.false_eq_true, if_false, if_true, cond_false,
        cond_true, mem_Icc] at this ⊢ <;> constructor <;> constructor <;> linarith
    refine ⟨⟨?_, ?_⟩, fun z hz => ?_⟩
    · rw [Function.comp_apply, (hG.mark i _ (runner_mem_layerMarks hm hlt.1)).2.1]
      exact hG.add_lt_place e₁
    · rw [Function.comp_apply, (hG.mark i _ (runner_mem_layerMarks hm hlt.2)).2.1]
      exact hG.place_add_lt e₂
    · obtain ⟨hd, hs, hb, ha⟩ := hall z hz
      have hzT := (P.band_mem h i m.2 (runTime_subset h _ _ hz)).1
      obtain ⟨k₁, k₂, -⟩ := hG.mark i _ (runner_mem_layerMarks hm hz)
      rw [(P.runner_shows h i m hm).2 z hz] at k₂
      simp only [Function.comp_apply, k₁, k₂]
      refine ⟨hd, ?_, fun m' hm' => hG.place_add_lt (hb m' hm'),
        fun m' hm' => hG.add_lt_place (ha m' hm')⟩
      rw [(hG.mark i _ (side_mem_layerMarks hzT)).2.1, (P.side_shows i true).2 z hzT]
      exact hG.mono i z hs
  runner_ends h i m hm := by
    obtain ⟨e₁, e₂⟩ := P.runner_ends h i m hm
    exact ⟨congrArg G e₁, congrArg G e₂⟩
  corner h x k := G ∘ P.corner h x k
  box_mem h x m hm := by
    obtain ⟨l, r, b, t, hlr, hbt, hin, hband, hmem, huniq, hcor⟩ := P.box_mem h x m hm
    have hrest : ∀ v ∈ Icc b t, ∀ w ∈ Icc l r, G (1 / 2, w, v) = (1 / 2, w, v) :=
      fun v hv w hw => (hG.near (s := .inl x)
        (P.band_mem h (layerOf x) m.2 (Ioo_subset_Icc_self (hband hv))).2
        (abs_lt.2 ⟨by linarith [(hin hw).1], by linarith [(hin hw).2]⟩)).1
    have hbox : ∀ a : unitSquare, G (1 / 2, l + (r - l) * a.1.1, b + (t - b) * a.1.2) =
        (1 / 2, l + (r - l) * a.1.1, b + (t - b) * a.1.2) := fun a => by
      obtain ⟨⟨a₀, a₁⟩, a₂, a₃⟩ := a.2
      exact hrest _ ⟨by nlinarith, by nlinarith⟩ _ ⟨by nlinarith, by nlinarith⟩
    refine ⟨l, r, b, t, hlr, hbt, hin, hband, ⟨_, hmem, Prod.ext (funext hbox) rfl⟩, ?_,
      fun k => ⟨?_, fun v hv hmemv => ?_⟩⟩
    · rintro _ ⟨w, hw, rfl⟩ ⟨a, ha⟩
      simp only [Function.comp_apply, hG.height] at ha
      rw [huniq w hw ⟨a, ha⟩]
      exact Prod.ext (funext hbox) rfl
    · obtain ⟨u, hu, e⟩ := (hcor k).1
      refine ⟨u, hu, ?_⟩
      rw [Function.comp_apply, e]
      exact hrest _ (by cases k.1 <;> simp [hbt.le]) _ (Ioo_subset_Icc_self hu)
    · have hv' : v ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hv
      obtain ⟨⟨h₁, h₂⟩, hvz⟩ := hmemv
      simp only [Function.comp_apply, hG.height] at hvz h₁ h₂
      rw [(hG.mark _ _ (corner_mem_layerMarks hv')).2.1] at h₁ h₂
      obtain ⟨g₁, g₂⟩ := hG.range (.inl x)
      have hfix : ∀ w ∈ Icc l r, F (layerOf x) (P.corner h x k v).2.2 w = w := fun w hw =>
        hG.rests _ _ w ⟨by linarith [(hin hw).1], by linarith [(hin hw).2]⟩
      rw [← hfix l ⟨le_rfl, hlr.le⟩] at h₁
      rw [← hfix r ⟨hlr.le, le_rfl⟩] at h₂
      exact (hcor k).2 v hv
        ⟨⟨(hG.mono _ _).le_iff_le.1 h₁, (hG.mono _ _).le_iff_le.1 h₂⟩, hvz⟩
  corner_shows h x k := (P.corner_shows h x k).map hG.smooth fun t ht =>
    (hG.mark _ _ (corner_mem_layerMarks ht)).2.2
  corner_shape h x m hm := by
    obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := P.corner_shape h x m hm
    have hd : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
        (deriv (G ∘ P.corner h x k) t).2.2 = (deriv (P.corner h x k) t).2.2 := fun k t ht =>
      hG.deriv_height (((P.corner_shows h x k) t ht).1.differentiableAt (by simp))
    have hu : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ((G ∘ P.corner h x k) t).2.1 =
        F (layerOf x) (P.corner h x k t).2.2 (P.corner h x k t).2.1 := fun k t ht =>
      (hG.mark _ _ (corner_mem_layerMarks ht)).2.1
    refine ⟨fun k => ?_, fun k hk t ht => ?_, fun k hk => ?_, ?_, fun k t ht => ?_⟩
    · simpa only [Function.comp_apply, hG.height] using s₁ k
    · rw [hd k t ht]
      exact s₂ k hk t ht
    · obtain ⟨t₀, ht₀, r₁, r₂, r₃, r₄⟩ := s₃ k hk
      refine ⟨t₀, ht₀, fun t ht => ?_, fun t ht => ?_, ?_, fun k' hk' t ht t' ht' he => ?_⟩
      · rw [hd k t ⟨ht.1, (ht.2.trans ht₀.2).le⟩]
        exact r₁ t ht
      · rw [hd k t ⟨(ht₀.1.trans ht.1).le, ht.2⟩]
        exact r₂ t ht
      · simpa only [Function.comp_apply, hG.height] using r₃
      · simp only [Function.comp_apply, hG.height] at he
        have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨(ht₀.1.trans ht.1).le, ht.2⟩
        have ht1' : t' ∈ Icc (0 : ℝ) 1 :=
          ⟨ht'.1, ht'.2.trans (by split <;> simp [ht₀.2.le])⟩
        rw [hu k' t' ht1', hu k t ht1, he]
        have := r₄ k' hk' t ht t' ht' he
        cases hk2 : k.2 <;> simp only [hk2, outward, Bool.false_eq_true, if_false, if_true,
          neg_mul, one_mul, neg_lt_neg_iff] at this ⊢ <;> exact hG.mono _ _ this
    · intro k k' hk hk' t ht t' ht' he
      simp only [Function.comp_apply, hG.height] at he
      rw [hu k t ht, hu k' t' ht', he]
      exact hG.mono _ _ (s₄ k k' hk hk' t ht t' ht' he)
    · obtain ⟨q₁, q₀, q₂, q₃, q₄, q₅⟩ := s₅ k t ht
      obtain ⟨k₁, k₂, -⟩ := hG.mark _ _ (corner_mem_layerMarks (h := h) (k := k) (x := x) ht)
      have hzT := (P.band_mem h (layerOf x) m.2 q₁).1
      simp only [Function.comp_apply, hG.height, k₁, k₂]
      refine ⟨q₁, q₀, ?_, fun hg => q₃ ?_, fun m' hm' => hG.place_add_lt (q₄ m' hm'),
        fun m' hm' => hG.add_lt_place (q₅ m' hm')⟩
      · rw [(hG.mark _ _ (side_mem_layerMarks hzT)).2.1, (P.side_shows _ true).2 _ hzT]
        exact hG.mono _ _ q₂
      · by_contra hlt
        have hn := (hG.near (P.band_mem h (layerOf x) m.2 q₁).2 (not_le.1 hlt)).1
        rw [← k₂, hn] at hg
        exact hlt hg
  corner_ends h x m hm out := by
    obtain ⟨k, hk, hk', hk'', e⟩ := P.corner_ends h x m hm out
    exact ⟨k, hk, hk', hk'', congrArg G e⟩
  corner_line h x k hk :=
    (P.corner_line h x k (by simpa only [Function.comp_apply, hG.height] using hk)).imp
      (congrArg G) (congrArg G)
  apex h i := G ∘ P.apex h i
  apex_shows h i := (P.apex_shows h i).map hG.smooth fun t ht =>
    (hG.mark i _ (apex_mem_layerMarks ht)).2.2
  apex_shape h i := by
    obtain ⟨e₀, e₁, hall, t₀, ht₀, r₀, r₁, r₂⟩ := P.apex_shape h i
    refine ⟨congrArg G e₀, congrArg G e₁, fun t ht => ?_, t₀, ht₀, ?_, fun t ht => ?_,
      fun t ht => ?_⟩
    · obtain ⟨-, hp, hd, hT⟩ := hall t ht
      obtain ⟨k₁, k₂, -⟩ := hG.mark i _ (apex_mem_layerMarks (h := h) ht)
      refine ⟨?_, fun s => ?_, ?_, ?_⟩
      · rw [fderiv_comp_deriv t (hG.smooth.differentiable (by simp) _)
          ((P.apex_shows h i t ht).1.differentiableAt (by simp))]
        exact hG.apex h i t ht
      · rw [Function.comp_apply, k₂]
        exact hG.place_add_lt (hp s)
      · rwa [Function.comp_apply, k₁]
      · rwa [Function.comp_apply, hG.height]
    · simpa only [Function.comp_apply, hG.height] using r₀
    · rw [hG.deriv_height ((P.apex_shows h i t ⟨ht.1, (ht.2.trans ht₀.2).le⟩).1.differentiableAt
        (by simp))]
      exact r₁ t ht
    · rw [hG.deriv_height ((P.apex_shows h i t ⟨(ht₀.1.trans ht.1).le, ht.2⟩).1.differentiableAt
        (by simp))]
      exact r₂ t ht
  covered := by
    rintro _ ⟨z, hz, rfl⟩ hT
    simp only [hG.height] at hT ⊢
    rcases P.covered z hz hT with ⟨s, h, h₁, h₂⟩ | ⟨i, r, h₁, h₂⟩ | ⟨h, i, m, hm, h₁, h₂⟩ |
      ⟨h, x, k, t, ht, h₂⟩ | ⟨h, i, t, ht, h₂⟩
    · exact .inl ⟨s, h, h₁, congrArg G h₂⟩
    · exact .inr (.inl ⟨i, r, h₁, congrArg G h₂⟩)
    · exact .inr (.inr (.inl ⟨h, i, m, hm, h₁, congrArg G h₂⟩))
    · exact .inr (.inr (.inr (.inl ⟨h, x, k, t, ht, congrArg G h₂⟩)))
    · exact .inr (.inr (.inr (.inr ⟨h, i, t, ht, congrArg G h₂⟩)))
  boxes := by
    rintro _ ⟨w, hw, rfl⟩
    rcases P.boxes w hw with hmid | ⟨h, x, m, hm, hc, ha⟩
    · exact .inl fun a => by simpa only [Function.comp_apply, hG.height] using hmid a
    · refine .inr ⟨h, x, m, hm, hc, fun a => ?_⟩
      simp only [Function.comp_apply, (hG.near (P.band_mem h (layerOf x) m.2
        (Ioo_subset_Icc_self (ha a).2.2)).2 (ha a).2.1).1]
      exact ha a

end StairPicture

end FurtherProofs.Orbifold

end
