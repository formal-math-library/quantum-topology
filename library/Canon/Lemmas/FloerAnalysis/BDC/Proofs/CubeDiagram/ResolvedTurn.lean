/-
The strips along the new lower arc of a resolved code.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedSquare

/-!
# The strips along the arc through the crosscut

The new lower arc runs along the first arc to the crosscut, along it and on along the last arc.
On either side its strip follows the old strip outside the square, enters the square across the
deleted half of the side and turns inside it to the far corner.

## Main results

* `FloerAnalysis.BDC.IsResolution.exists_run_turn`: the strip.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode codeMap endColour)

variable {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → Y} {c χ : Fin m → OpenPartialHomeomorph S ℂ}
  {arc : Fin m × ZMod 4 → ℝ → Y} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {γ : ℝ → Y} {t₀ t₁ : ℝ} {u u' : Fin m × ZMod 4} {Q : ℝ × ℝ → Y} {α β : ℝ → ℝ}

/-- The line at the distance `s` beside the turn: along the strip `h`, into the square across its
deleted half side, along the crosscut and on to the far corner. -/
def turnMap (h : ℝ → ℝ → Y) (Q : ℝ × ℝ → Y) (α : ℝ → ℝ) : ℝ → ℝ → Y :=
  squareConcat
    (squareConcat (fun t s => h (α (-1 + (1 + s / 2) * t)) (s / 2))
      (fun t s => h (α (s / 2)) (s / 2 * (1 - t))))
    (squareConcat (fun t s => Q (s / 2, -1 + (2 - s / 2) * t))
      (fun t s => Q (s / 2 + (1 - s) * t, 1 - s / 2)))

omit [TopologicalSpace Y] in
/-- The first quarter of the line. -/
theorem turnMap_first {h : ℝ → ℝ → Y} {Q : ℝ × ℝ → Y} {α : ℝ → ℝ} {t : ℝ} (ht : t ≤ 1 / 4)
    (s : ℝ) : turnMap h Q α t s = h (α (-1 + (1 + s / 2) * (4 * t))) (s / 2) := by
  rw [turnMap, squareConcat_left (by linarith), squareConcat_left (by linarith)]
  ring_nf

omit [TopologicalSpace Y] in
/-- The last quarter of the line. -/
theorem turnMap_last {h : ℝ → ℝ → Y} {Q : ℝ × ℝ → Y} {α : ℝ → ℝ} {t : ℝ} (ht : 3 / 4 < t)
    (s : ℝ) : turnMap h Q α t s = Q (s / 2 + (1 - s) * (4 * t - 3), 1 - s / 2) := by
  rw [turnMap, squareConcat_right (by linarith), squareConcat_right (by linarith)]
  ring_nf

namespace IsSquareMap

variable (H : IsSquareMap a b pt c arc hc o k γ t₀ t₁ u u' Q α β)
include H

/-- An inner point of the square is off the crosscut unless it is on the middle line. -/
theorem notMem_crosscut {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hne : x ≠ 0) : Q (x, y) ∉ γ '' Icc 0 1 := by
  rw [← H.middle]
  rintro ⟨y', hy', e⟩
  exact hne (congrArg Prod.fst (H.injOn ⟨by simp, hy'⟩ ⟨hx, hy⟩ e)).symm

/-- The times of the sides. -/
theorem time_mem_Icc {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    α x ∈ Icc (0 : ℝ) 1 ∧ β x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨-, h, h0, h1⟩ := H.bottomTime
  obtain ⟨-, h', h0', h1'⟩ := H.topTime
  exact ⟨⟨h0 ▸ h.monotoneOn (by simp) hx hx.1, h1 ▸ h.monotoneOn hx (by simp) hx.2⟩,
    ⟨h0' ▸ h'.monotoneOn (by simp) hx hx.1, h1' ▸ h'.monotoneOn hx (by simp) hx.2⟩⟩

/-- The times of the inner points of the sides. -/
theorem time_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    α x ∈ Ioo (0 : ℝ) 1 ∧ β x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨-, h, h0, h1⟩ := H.bottomTime
  obtain ⟨-, h', h0', h1'⟩ := H.topTime
  have hx' := Ioo_subset_Icc_self hx
  exact ⟨⟨h0 ▸ h (by simp) hx' hx.1, h1 ▸ h hx' (by simp) hx.2⟩,
    ⟨h0' ▸ h' (by simp) hx' hx.1, h1' ▸ h' hx' (by simp) hx.2⟩⟩

/-- The turn is continuous. -/
theorem continuousOn_turnMap {h : ℝ → ℝ → Y}
    (hh : ContinuousOn (uncurry h) (Icc 0 1 ×ˢ Icc 0 1))
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, h t 0 = arc u t) :
    ContinuousOn (uncurry (turnMap h Q α)) (Icc 0 1 ×ˢ Icc 0 1) := by
  obtain ⟨hαc, -⟩ := H.bottomTime
  let P₁ : ℝ → ℝ → Y := fun t s => h (α (-1 + (1 + s / 2) * t)) (s / 2)
  let P₂ : ℝ → ℝ → Y := fun t s => h (α (s / 2)) (s / 2 * (1 - t))
  let P₃ : ℝ → ℝ → Y := fun t s => Q (s / 2, -1 + (2 - s / 2) * t)
  let P₄ : ℝ → ℝ → Y := fun t s => Q (s / 2 + (1 - s) * t, 1 - s / 2)
  have hx₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      -1 + (1 + s / 2) * t ∈ Icc (-1 : ℝ) 1 := fun t ht s hs =>
    ⟨by nlinarith [ht.1, hs.1], by nlinarith [ht.2, hs.2, ht.1, hs.1]⟩
  have hx₂ : ∀ s ∈ Icc (0 : ℝ) 1, s / 2 ∈ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hy₃ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      -1 + (2 - s / 2) * t ∈ Icc (-1 : ℝ) 1 := fun t ht s hs =>
    ⟨by nlinarith [ht.1, hs.2], by nlinarith [ht.2, hs.1, hs.2, ht.1]⟩
  have hx₄ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      s / 2 + (1 - s) * t ∈ Icc (-1 : ℝ) 1 := fun t ht s hs =>
    ⟨by nlinarith [ht.1, hs.1, hs.2], by nlinarith [ht.2, hs.1, hs.2]⟩
  have hP₁ : ContinuousOn (uncurry P₁) (Icc 0 1 ×ˢ Icc 0 1) :=
    hh.comp (f := fun q : ℝ × ℝ => (α (-1 + (1 + q.2 / 2) * q.1), q.2 / 2))
      ((hαc.comp (by fun_prop) fun q hq => hx₁ _ hq.1 _ hq.2).prodMk (by fun_prop))
      fun q hq => ⟨(H.time_mem_Icc (hx₁ _ hq.1 _ hq.2)).1,
        ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have hP₂ : ContinuousOn (uncurry P₂) (Icc 0 1 ×ˢ Icc 0 1) :=
    hh.comp (f := fun q : ℝ × ℝ => (α (q.2 / 2), q.2 / 2 * (1 - q.1)))
      ((hαc.comp (by fun_prop) fun q hq => hx₂ _ hq.2).prodMk (by fun_prop))
      fun q hq => ⟨(H.time_mem_Icc (hx₂ _ hq.2)).1,
        ⟨mul_nonneg (by linarith [hq.2.1]) (by linarith [hq.1.2]),
          by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]⟩⟩
  have hP₃ : ContinuousOn (uncurry P₃) (Icc 0 1 ×ˢ Icc 0 1) :=
    H.continuousOn.comp (f := fun q : ℝ × ℝ => (q.2 / 2, -1 + (2 - q.2 / 2) * q.1)) (by fun_prop)
      fun q hq => ⟨hx₂ _ hq.2, hy₃ _ hq.1 _ hq.2⟩
  have hP₄ : ContinuousOn (uncurry P₄) (Icc 0 1 ×ˢ Icc 0 1) :=
    H.continuousOn.comp (f := fun q : ℝ × ℝ => (q.2 / 2 + (1 - q.2) * q.1, 1 - q.2 / 2))
      (by fun_prop) fun q hq => ⟨hx₄ _ hq.1 _ hq.2,
        ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩⟩
  have h12 : ∀ s ∈ Icc (0 : ℝ) 1, P₁ 1 s = P₂ 0 s := fun s _ => by
    simp only [P₁, P₂]; ring_nf
  have h23 : ∀ s ∈ Icc (0 : ℝ) 1, P₂ 1 s = P₃ 0 s := fun s hs => by
    simp only [P₂, P₃, sub_self, mul_zero, add_zero]
    rw [hbot _ (H.time_mem_Icc (hx₂ _ hs)).1, H.bottom _ (hx₂ _ hs)]
  have h34 : ∀ s ∈ Icc (0 : ℝ) 1, P₃ 1 s = P₄ 0 s := fun s _ => by
    simp only [P₃, P₄]; ring_nf
  have hmid : ∀ s ∈ Icc (0 : ℝ) 1, squareConcat P₁ P₂ 1 s = squareConcat P₃ P₄ 0 s := by
    intro s hs
    rw [squareConcat_right (by norm_num), squareConcat_left (by norm_num)]
    norm_num
    exact h23 s hs
  exact continuousOn_squareConcat (continuousOn_squareConcat hP₁ hP₂ h12)
    (continuousOn_squareConcat hP₃ hP₄ h34) hmid

end IsSquareMap

namespace IsResolution

variable (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁)
  (hχ : IsSmallCharts a b (outsideArc hc o k) (resolvedLower hc o a arc k γ t₀ t₁)
    (γ '' Icc 0 1) c χ)

include R hχ

omit hχ in
/-- The lines of the turn are off the new circles. -/
theorem turnMap_mem_off (H : IsSquareMap a b pt c arc hc o k γ t₀ t₁ u u' Q α β) {h : ℝ → ℝ → Y}
    (hh : ContinuousOn (uncurry h) (Icc 0 1 ×ˢ Icc 0 1))
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, h t 0 = arc u t)
    (hside : ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ cornerSet (c u.1) u.2 ∧
      h 1 s ∈ cornerSet (c (faceNext edge u).1) (faceNext edge u).2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ S \ (range a ∪ range b))
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    turnMap h Q α t s ∈ S \ newCircles hc o a b arc k γ t₀ t₁ := by
  have C := R.cells
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let P₁ : ℝ → ℝ → Y := fun t s => h (α (-1 + (1 + s / 2) * t)) (s / 2)
  let P₂ : ℝ → ℝ → Y := fun t s => h (α (s / 2)) (s / 2 * (1 - t))
  let P₃ : ℝ → ℝ → Y := fun t s => Q (s / 2, -1 + (2 - s / 2) * t)
  let P₄ : ℝ → ℝ → Y := fun t s => Q (s / 2 + (1 - s) * t, 1 - s / 2)
  have hx₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      -1 + (1 + s / 2) * t ∈ Icc (-1 : ℝ) 1 := fun t ht s hs =>
    ⟨by nlinarith [ht.1, hs.1], by nlinarith [ht.2, hs.2, ht.1, hs.1]⟩
  have hx₂ : ∀ s ∈ Icc (0 : ℝ) 1, s / 2 ∈ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hy₃ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      -1 + (2 - s / 2) * t ∈ Icc (-1 : ℝ) 1 := fun t ht s hs =>
    ⟨by nlinarith [ht.1, hs.2], by nlinarith [ht.2, hs.1, hs.2, ht.1]⟩
  have hx₄ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      s / 2 + (1 - s) * t ∈ Icc (-1 : ℝ) 1 := fun t ht s hs =>
    ⟨by nlinarith [ht.1, hs.1, hs.2], by nlinarith [ht.2, hs.1, hs.2]⟩
  have h23 : ∀ s ∈ Icc (0 : ℝ) 1, P₂ 1 s = P₃ 0 s := fun s hs => by
    simp only [P₂, P₃, sub_self, mul_zero, add_zero]
    rw [hbot _ (H.time_mem_Icc (hx₂ _ hs)).1, H.bottom _ (hx₂ _ hs)]
  have hhalf : ∀ s ∈ Ioc (0 : ℝ) 1, s / 2 ∈ Ioc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hstrip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1,
      h t s ∈ S \ newCircles hc o a b arc k γ t₀ t₁ := by
    intro t ht s hs
    have hC := (hside s hs).2.2 t ht
    refine ⟨hC.1, fun hm => ?_⟩
    rcases resolvedLower_union_subset hm with e | e
    · exact hC.2 e
    rcases R.crosscut_cases e with e' | e' | ⟨e', -⟩
    · have := C.arc_mem (pos hc o 0) t₀ (Ioo_subset_Icc_self R.mem₀)
      rw [(colour_pos hc o 0).trans R.strip.colour, ← e'] at this
      exact hC.2 (Or.inl this)
    · have := C.arc_mem (pos hc o k) t₁ (Ioo_subset_Icc_self R.mem₁)
      rw [(colour_pos hc o k).trans R.strip.colour, ← e'] at this
      exact hC.2 (Or.inl this)
    · have hmem := C.strip_mem hh (fun s hs => ⟨(hside s hs).1, (hside s hs).2.2⟩) ht hs
      exact H.outer ((connectedComponentIn_eq hmem).trans (connectedComponentIn_eq e').symm)
  have hQint : ∀ x ∈ Ioo (-1 : ℝ) 1, x ≠ 0 → ∀ y ∈ Ioo (-1 : ℝ) 1, Q (x,
      y) ∈ S \ newCircles hc o a b arc k γ t₀ t₁ := by
    intro x hx hne y hy
    have hmem : Q (x, y) ∈ cornerRegion (range a ∪ range b) c (corner hc o k 0) :=
      H.image ▸ mem_image_of_mem Q (mk_mem_prod hx hy)
    have hC := connectedComponentIn_subset _ _ hmem
    refine ⟨hC.1, fun hm => ?_⟩
    rcases resolvedLower_union_subset hm with e | e
    · exact hC.2 e
    · exact H.notMem_crosscut (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hne e
  have hQdel : ∀ x ∈ Ioo (0 : ℝ) 1, Q (x, -1) ∈ S \ newCircles hc o a b arc k γ t₀ t₁ := by
    intro x hx
    have hxI : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have ht := (H.time_mem_Ioo hxI).1
    have hb : Q (x, -1) ∉ range b := by
      rw [H.bottom x (Ioo_subset_Icc_self hxI)]
      have := C.arc_notMem_other (d := u) ht
      rwa [H.colour] at this
    have hS : Q (x, -1) ∈ S := by
      rw [H.bottom x (Ioo_subset_Icc_self hxI)]
      have := C.arc_mem u _ (Ioo_subset_Icc_self ht)
      rw [H.colour] at this
      exact C.subset (Or.inl this)
    refine ⟨hS, fun hm => ?_⟩
    rcases hm with (⟨-, e⟩ | e) | e
    · exact e (H.bottom_deleted x hx)
    · exact H.notMem_crosscut (Ioo_subset_Icc_self hxI) (by simp) hx.1.ne' e
    · exact hb e
  have hoff₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1,
      P₁ t s ∈ S \ newCircles hc o a b arc k γ t₀ t₁ := fun t ht s hs =>
    hstrip _ (H.time_mem_Icc (hx₁ t ht s (Ioc_subset_Icc_self hs))).1 _ (hhalf s hs)
  have hoff₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1,
      P₂ t s ∈ S \ newCircles hc o a b arc k γ t₀ t₁ := by
    intro t ht s hs
    have hα := (H.time_mem_Icc (hx₂ s (Ioc_subset_Icc_self hs))).1
    rcases ht.2.eq_or_lt with rfl | ht1
    · simp only [P₂, sub_self, mul_zero]
      rw [hbot _ hα, ← H.bottom _ (hx₂ s (Ioc_subset_Icc_self hs))]
      exact hQdel _ ⟨(hhalf s hs).1, by linarith [hs.2]⟩
    · exact hstrip _ hα _ ⟨mul_pos (hhalf s hs).1 (by linarith),
        by nlinarith [(hhalf s hs).2, ht.1, (hhalf s hs).1]⟩
  have hoff₃ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1,
      P₃ t s ∈ S \ newCircles hc o a b arc k γ t₀ t₁ := by
    intro t ht s hs
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [← h23 s (Ioc_subset_Icc_self hs)]
      exact hoff₂ 1 hI1 s hs
    · exact hQint _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ (hhalf s hs).1.ne' _
        ⟨by nlinarith [hs.2], by nlinarith [hs.1, hs.2, ht.2, ht0]⟩
  have hoff₄ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1,
      P₄ t s ∈ S \ newCircles hc o a b arc k γ t₀ t₁ := by
    intro t ht s hs
    have h1 : 0 ≤ (1 - s) * t := mul_nonneg (by linarith [hs.2]) ht.1
    exact hQint _ ⟨by linarith [hs.1], by nlinarith [hs.1, hs.2, ht.2]⟩
      (by linarith [hs.1]) _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [turnMap]
  rcases le_or_gt t (1 / 2) with h2 | h2
  · rw [squareConcat_left h2]
    rcases le_or_gt (2 * t) (1 / 2) with h4 | h4
    · rw [squareConcat_left h4]
      exact hoff₁ _ ⟨by linarith [ht.1], by linarith⟩ _ hs
    · rw [squareConcat_right h4]
      exact hoff₂ _ ⟨by linarith, by linarith⟩ _ hs
  · rw [squareConcat_right h2]
    rcases le_or_gt (2 * t - 1) (1 / 2) with h4 | h4
    · rw [squareConcat_left h4]
      exact hoff₃ _ ⟨by linarith, by linarith⟩ _ hs
    · rw [squareConcat_right h4]
      exact hoff₄ _ ⟨by linarith, by linarith [ht.2]⟩ _ hs

omit hχ in
/-- The bottom of the turn stays. -/
theorem turnMap_bottom (H : IsSquareMap a b pt c arc hc o k γ t₀ t₁ u u' Q α β) {h : ℝ → ℝ → Y}
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, h t 0 = arc u t) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    turnMap h Q α t 0 ∈ newInner hc o a b arc k γ t₀ t₁ pt := by
  let P₁ : ℝ → ℝ → Y := fun t s => h (α (-1 + (1 + s / 2) * t)) (s / 2)
  let P₂ : ℝ → ℝ → Y := fun t s => h (α (s / 2)) (s / 2 * (1 - t))
  let P₃ : ℝ → ℝ → Y := fun t s => Q (s / 2, -1 + (2 - s / 2) * t)
  let P₄ : ℝ → ℝ → Y := fun t s => Q (s / 2 + (1 - s) * t, 1 - s / 2)
  have hbot₁ : ∀ t ∈ Ioc (0 : ℝ) 1, P₁ t 0 ∈ newInner hc o a b arc k γ t₀ t₁ pt := by
    intro t ht
    have hx : -1 + t ∈ Ioc (-1 : ℝ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hxI : -1 + t ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le, by linarith [hx.2]⟩
    simp only [P₁, zero_div, add_zero, one_mul]
    rw [hbot _ (H.time_mem_Icc hxI).1, ← H.bottom _ hxI]
    exact H.bottom_kept _ hx
  have hbot₃ : ∀ y ∈ Icc (-1 : ℝ) 1, Q (0, y) ∈ newInner hc o a b arc k γ t₀ t₁ pt := by
    intro y hy
    have hmem : Q (0, y) ∈ γ '' Icc 0 1 := H.middle ▸ mem_image_of_mem (fun y => Q (0, y)) hy
    exact ⟨Or.inl (Or.inr hmem), fun ⟨p, _, e⟩ => R.pt_notMem_crosscut p (e ▸ hmem)⟩
  have hbot₂ : ∀ t, P₂ t 0 ∈ newInner hc o a b arc k γ t₀ t₁ pt := fun t => by
    simp only [P₂, zero_div, zero_mul]
    rw [hbot _ (H.time_mem_Icc (by simp)).1, ← H.bottom _ (by simp)]
    exact hbot₃ _ (by simp)
  refine squareConcat_mem (fun x hx => ?_) (fun x hx => ?_) ht
  · rcases hx.2.eq_or_lt with rfl | hlt
    · rw [squareConcat_right (by norm_num)]
      exact hbot₂ _
    · exact squareConcat_mem hbot₁ (fun t _ => hbot₂ t) ⟨hx.1, hlt⟩
  · refine squareConcat_mem (fun t ht => ?_) (fun t ht => ?_) hx
    · simp only [zero_div, sub_zero]
      exact hbot₃ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · simp only [zero_div, sub_zero, zero_add, one_mul]
      exact H.top_kept _ ⟨ht.1.le, ht.2⟩

/-- **The strip along the new lower arc**, on either side. -/
theorem exists_run_turn (H : IsSquareMap a b pt c arc hc o k γ t₀ t₁ u u' Q α β) :
    ∃ h, IsRun hc o a b arc k γ t₀ t₁ pt χ u (edge u') h := by
  have C := R.cells
  have hR := C.readOff
  obtain ⟨h, hh, hbot, hside⟩ := C.strip u
  obtain ⟨hαc, hαm, hα0, hα1⟩ := H.bottomTime
  obtain ⟨hβc, hβm, hβ0, hβ1⟩ := H.topTime
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hhalf : ∀ s ∈ Ioc (0 : ℝ) 1, s / 2 ∈ Ioc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨F, hF⟩ : ∃ F, F = turnMap h Q α := ⟨_, rfl⟩
  have hFc : ContinuousOn (uncurry F) (Icc 0 1 ×ˢ Icc 0 1) := hF ▸ H.continuousOn_turnMap hh hbot
  -- the ends
  have hp : pt u.1 = F 0 0 := by
    rw [hF, turnMap_first (by norm_num)]
    simp [hα0, hbot 0 hI0, C.arc_zero]
  have hp' : pt (edge u').1 = F 1 0 := by
    rw [hF, turnMap_last (by norm_num)]
    norm_num
    rw [H.top 1 (by simp), hβ1, C.arc_one]
  have hleft : ∀ s ∈ Ioc (0 : ℝ) 1, F 0 s ∈ cornerSet (c u.1) u.2 := fun s hs => by
    rw [hF, turnMap_first (by norm_num)]
    simp only [mul_zero, add_zero, hα0]
    exact (hside _ (hhalf s hs)).1
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun s => F t s) (Icc 0 1) := fun t ht =>
    hFc.comp (f := fun s : ℝ => (t, s)) (by fun_prop) fun s hs => ⟨ht, hs⟩
  obtain ⟨δ, hδ, hδl⟩ := hχ.exists_mem_cornerSet hR (hline 0 hI0) hp.symm hleft
  obtain ⟨hface, -, -, hinj⟩ := R.faceOf_square
  have hnext : faceNext edge u' ∈ square hc o k 1 := by
    rw [R.strip.mem_square_faceNext le_rfl R.strip.one_le, ← hface]
    exact H.mem_face
  have hev : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0,
      F 1 s ∉ range a ∪ range b → ∃ j, F 1 s ∈ cornerSet (c (edge u').1) j := by
    have hS : MapsTo (fun s => F 1 s) (Icc 0 1) S := fun s hs => by
      rcases hs.1.eq_or_lt with rfl | h0
      · show F 1 0 ∈ S
        rw [← hp']
        exact C.subset (Or.inl ((hR.crossings.2 _).1 ⟨_, rfl⟩).1)
      · show F 1 s ∈ S
        rw [hF]
        exact (R.turnMap_mem_off H hh hbot hside hI1 ⟨h0, hs.2⟩).1
    exact ((hline 1 hI1 0 hI0).tendsto_nhdsWithin hS).eventually
      (hp' ▸ hR.eventually_mem_cornerSet _)
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set δ₁ := min (ρ / 2) 1
  have hδ₁ : δ₁ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩
  have hmul : ∀ s ∈ Ioc (0 : ℝ) 1, δ₁ * s ∈ Ioc (0 : ℝ) δ₁ := fun s hs =>
    ⟨mul_pos hδ₁.1 hs.1, mul_le_of_le_one_right hδ₁.1.le hs.2⟩
  have hright : ∀ s ∈ Ioc (0 : ℝ) 1,
      F 1 (δ₁ * s) ∈ cornerSet (c (edge u').1) ((edge u').2 - 1) := by
    intro s hs
    obtain ⟨h0, h1⟩ := hmul s hs
    have hs1 : δ₁ * s ≤ 1 := h1.trans hδ₁.2
    have hlt : δ₁ * s < ρ := by
      linarith [h1.trans (min_le_left _ _)]
    have hreg : F 1 (δ₁ * s) ∈ cornerRegion (range a ∪ range b) c (corner hc o k 0) := by
      rw [hF, turnMap_last (by norm_num)]
      norm_num
      exact H.image ▸ mem_image_of_mem Q (mk_mem_prod
        (show δ₁ * s / 2 + (1 - δ₁ * s) ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
        (show 1 - δ₁ * s / 2 ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩))
    obtain ⟨j, hj⟩ := hρs ⟨by rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0],
      h0.le, hs1⟩ (connectedComponentIn_subset _ _ hreg).2
    have e : cornerRegion (range a ∪ range b) c ((edge u').1, j) =
        cornerRegion (range a ∪ range b) c (corner hc o k 0) :=
      ((hR.region_eq_of_mem (d := ((edge u').1, j)) hj).symm).trans
        (connectedComponentIn_eq hreg).symm
    have e' := hinj (R.mem_square_of_region e) hnext rfl
    have : j = (edge u').2 - 1 := congrArg Prod.snd e'
    exact this ▸ hj
  obtain ⟨δ₂, hδ₂, hδr⟩ := hχ.exists_mem_cornerSet hR (d := ((edge u').1, (edge u').2 - 1))
    (q := fun s => F 1 (δ₁ * s))
    ((hline 1 hI1).comp (by fun_prop) fun s hs =>
      ⟨mul_nonneg hδ₁.1.le hs.1, mul_le_one₀ hδ₁.2 hs.1 hs.2⟩)
    (by simp [hp']) hright
  set κ := min δ (δ₁ * δ₂)
  have hκ : κ ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min hδ.1 (mul_pos hδ₁.1 hδ₂.1), (min_le_left _ _).trans hδ.2⟩
  have hκs : ∀ s ∈ Ioc (0 : ℝ) 1, κ * s ∈ Ioc (0 : ℝ) κ := fun s hs =>
    ⟨mul_pos hκ.1 hs.1, mul_le_of_le_one_right hκ.1.le hs.2⟩
  obtain ⟨ε, hε, hst⟩ := hχ.exists_mem_ray hR (C.continuous_arc u) (C.arc_zero u) (C.start u)
  obtain ⟨ε', hε', hfi⟩ := hχ.exists_mem_ray hR (C.continuous_arc (edge u')) (C.arc_zero _)
    (C.start (edge u'))
  obtain ⟨η, hη, hηs⟩ := Metric.mem_nhdsWithin_iff.1 ((hαc (-1) (by simp)).preimage_mem_nhdsWithin
    (Iio_mem_nhds (show α (-1) < ε by rw [hα0]; exact hε)))
  obtain ⟨η', hη', hη's⟩ := Metric.mem_nhdsWithin_iff.1 ((hβc 1 (by simp)).preimage_mem_nhdsWithin
    (Ioi_mem_nhds (show 1 - ε' < β 1 by rw [hβ1]; linarith)))
  refine ⟨fun t s => F t (κ * s), ⟨?_, ?_, ?_, fun t ht => ?_,
    ⟨min (η / 4) (1 / 4), by positivity, fun t ht => ?_⟩,
    ⟨min (η' / 4) (1 / 4), by positivity, fun t ht => ?_⟩, fun s hs => ?_, fun s hs => ?_,
    fun s hs t ht => ?_⟩⟩
  · exact hFc.comp (f := fun q : ℝ × ℝ => (q.1, κ * q.2)) (by fun_prop) fun q hq =>
      ⟨hq.1, mul_nonneg hκ.1.le hq.2.1, mul_le_one₀ hκ.2 hq.2.1 hq.2.2⟩
  · simp [hp]
  · simp [hp']
  · simp only [mul_zero]
    rw [hF]
    exact R.turnMap_bottom H hbot ht
  · have h1 : t ≤ 1 / 4 := ht.2.le.trans (min_le_right _ _)
    have hx : -1 + 4 * t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    simp only [mul_zero]
    rw [hF, turnMap_first h1]
    simp only [zero_div, add_zero, one_mul]
    rw [hbot _ (H.time_mem_Icc (Ioo_subset_Icc_self hx)).1]
    refine hst _ ⟨(H.time_mem_Ioo hx).1.1, hηs ⟨?_, Ioo_subset_Icc_self hx⟩⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    have := min_le_left (η / 4) (1 / 4)
    constructor <;> linarith [ht.1, ht.2]
  · have h1 : 3 / 4 < t := by linarith [ht.1, min_le_right (η' / 4) (1 / 4)]
    have hx : 4 * t - 3 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    obtain ⟨hβ₁, hβ₂⟩ := (H.time_mem_Ioo hx).2
    simp only [mul_zero]
    rw [hF, turnMap_last h1]
    simp only [zero_div, sub_zero, zero_add, one_mul]
    rw [H.top _ (Ioo_subset_Icc_self hx)]
    obtain ⟨r, hr, e⟩ := hfi (1 - β (4 * t - 3)) ⟨by linarith, by
      have hb := hη's ⟨by
        rw [mem_ball, Real.dist_eq, abs_lt]
        have := min_le_left (η' / 4) (1 / 4)
        constructor <;> linarith [ht.1, ht.2], Ioo_subset_Icc_self hx⟩
      simp only [mem_preimage, mem_Ioi] at hb
      linarith⟩
    refine ⟨r, hr, ?_⟩
    rw [← e, C.arc_edge u' _ ⟨by linarith, by linarith⟩, sub_sub_cancel]
  · exact hδl _ ⟨(hκs s hs).1, (hκs s hs).2.trans (min_le_left _ _)⟩
  · have h0 := (hκs s hs).1
    have h1 : κ * s ≤ δ₁ * δ₂ := (hκs s hs).2.trans (min_le_right _ _)
    have := hδr (κ * s / δ₁) ⟨div_pos h0 hδ₁.1, by
      rw [div_le_iff₀ hδ₁.1]; linarith⟩
    rwa [show δ₁ * (κ * s / δ₁) = κ * s from mul_div_cancel₀ _ hδ₁.1.ne'] at this
  · simp only [hF]
    exact R.turnMap_mem_off H hh hbot hside ht
      ⟨(hκs s hs).1, (hκs s hs).2.trans hκ.2⟩

end IsResolution

end FloerAnalysis.BDC
