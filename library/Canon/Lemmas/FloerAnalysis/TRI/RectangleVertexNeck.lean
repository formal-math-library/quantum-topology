/-
A rectangle spliced with a disc, and the glued chart family near the splice.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedClose
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TurnedSections
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandNear
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartUniform
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexEndSet
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexGlue
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSingleBreak

/-!
# The splice of a rectangle and a disc in the frame of the rectangle

With the end of the disc above, a rectangle and a disc are spliced at the times `0` and `2 T`.  In
the strip of the rectangle this map is the rectangle up to the middle of the neck and the moved
disc beyond.  There the glued chart family carries values near those of the two pieces to points
near this map, and a point near it is read as a value near those of the two pieces.

## Main definitions

* `FloerAnalysis.frameMove`: the half turn of the strip for the end `-i`.
* `FloerAnalysis.vertexSplice`: the spliced map in the frame of the rectangle.

## Main results

* `FloerAnalysis.forall_dist_splice_le_iff`: closeness to the splice, in either reading.
* `FloerAnalysis.IsJoinedRectangleVertex.exists_dist_glueVertex_le`,
  `FloerAnalysis.IsJoinedRectangleVertex.exists_dist_inverse_le`: the glued family near the
  splice.
* `FloerAnalysis.exists_dist_band_le`: nearby translations of one rectangle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric
open HeegaardFloer (strip)

noncomputable section

namespace FloerAnalysis

open GLUB (stripPointIn)

/-- The half turn of the strip when the disc is at the end `-i`, else none. -/
def frameMove (j : Bool) (q : ℝ × ℝ) : ℝ × ℝ :=
  bif j then StripTurn.turn q else q

/-- Moving twice is the identity. -/
theorem frameMove_frameMove (j : Bool) (q : ℝ × ℝ) : frameMove j (frameMove j q) = q := by
  cases j <;> simp [frameMove, StripTurn.turn_turn]

/-- The strip is kept. -/
theorem frameMove_mem_strip_iff {j : Bool} {q : ℝ × ℝ} : frameMove j q ∈ strip ↔ q ∈ strip := by
  cases j <;> simp [frameMove, StripTurn.turn_mem_strip_iff]

/-- The map read with the end above, on the strip of the rectangle. -/
theorem stripForm_frameTurn {X : Type*} [MetricSpace X] (j : Bool)
    (u : C(closedBall (0 : ℂ) 1, X)) {q : ℝ × ℝ} (hq : q ∈ strip) :
    stripForm (frameTurn j u) q = stripForm u (frameMove j q) := by
  cases j
  · rfl
  · rw [show q = (((⟨q.1, hq.1⟩ : Icc (0 : ℝ) 1) : ℝ), q.2) from rfl,
      ← GLUB.apply_stripPointIn (frameTurn true u) ⟨q.1, hq.1⟩ q.2]
    show Duality.halfTurn u (stripPointIn ⟨q.1, hq.1⟩ q.2) = _
    rw [halfTurn_stripPointIn, GLUB.apply_stripPointIn]
    simp [frameMove, StripTurn.turn_apply, unitInterval.coe_symm_eq]

open Classical in
/-- The map `U` up to the middle of the neck and the moved `D` beyond, in the frame of the
rectangle. -/
def vertexSplice {Y : Type*} (j : Bool) (T : ℝ) (U D : ℝ × ℝ → Y) : ℝ × ℝ → Y :=
  (Prod.snd ⁻¹' (bif j then Ici (-T) else Iic T)).piecewise U (D ∘ discMove j T)

section Splice

variable {Y : Type*} {j : Bool} {T R : ℝ} {U D : ℝ × ℝ → Y} {q : ℝ × ℝ}

/-- Up to the middle of the neck the splice is the rectangle. -/
theorem vertexSplice_of_mem (hq : q.2 ∈ bif j then Ici (-T) else Iic T) :
    vertexSplice j T U D q = U q := by
  classical exact piecewise_eq_of_mem _ _ _ hq

/-- Beyond it the splice is the moved disc. -/
theorem vertexSplice_of_notMem (hq : q.2 ∉ bif j then Ici (-T) else Iic T) :
    vertexSplice j T U D q = D (discMove j T q) := by
  classical exact piecewise_eq_of_notMem _ _ _ hq

/-- The half up to the middle lies on the side of the rectangle. -/
theorem isRectangleSide_of_mem (hR : R < T) (hq : q.2 ∈ bif j then Ici (-T) else Iic T) :
    IsRectangleSide j T R q.2 := by
  cases j <;> simp [IsRectangleSide] at hq ⊢ <;> linarith

/-- The half beyond it lies on the side of the disc. -/
theorem isDiscSide_of_notMem (hR : R < T) (hq : q.2 ∉ bif j then Ici (-T) else Iic T) :
    IsDiscSide j R q.2 := by
  cases j <;> simp [IsDiscSide] at hq ⊢ <;> linarith

/-- Near the middle of the strip the splice is the rectangle. -/
theorem vertexSplice_of_abs_le (h : |q.2| ≤ T) : vertexSplice j T U D q = U q := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  exact vertexSplice_of_mem (by cases j <;> assumption)

/-- Reading through the translation in the band reads the rectangle through it. -/
theorem vertexSplice_bandPoint {h δ : ℝ} (hh : 0 < h) (hδ : |δ| < bandRadius h)
    (hT : 4 * h ≤ T) (q : ℝ × ℝ) :
    vertexSplice j T U D (bandPoint h δ q) =
      vertexSplice j T (fun x => U (bandPoint h δ x)) D q := by
  by_cases hb : q.2 ≤ h / 4 ∨ 3 * h ≤ q.2
  · have e : bandPoint h δ q = q := by simp [bandPoint, bandWeight_eq_zero hh hb]
    rw [e]
    by_cases hq : q.2 ∈ bif j then Ici (-T) else Iic T
    · rw [vertexSplice_of_mem hq, vertexSplice_of_mem hq, e]
    · rw [vertexSplice_of_notMem hq, vertexSplice_of_notMem hq]
  · simp only [not_or, not_le] at hb
    obtain ⟨hw₀, hw₁⟩ := bandWeight_mem_Icc h q.2
    have hm : |δ * rectangleBandWeight h q.2| ≤ h / 4 := by
      rw [abs_mul, abs_of_nonneg hw₀]
      exact (mul_le_of_le_one_right (abs_nonneg _) hw₁).trans (hδ.le.trans (bandRadius_le h))
    rw [abs_le] at hm
    have e₁ : |(bandPoint h δ q).2| ≤ T := abs_le.2
      ⟨show -T ≤ q.2 + δ * rectangleBandWeight h q.2 by linarith,
        show q.2 + δ * rectangleBandWeight h q.2 ≤ T by linarith⟩
    rw [vertexSplice_of_abs_le e₁,
      vertexSplice_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]

/-- The splice in the reading with the end above. -/
theorem splice_eq_vertexSplice {X : Type*} [MetricSpace X] (U D : C(closedBall (0 : ℂ) 1, X))
    (s : Icc (0 : ℝ) 1) (t : ℝ) :
    GLUB.splice (fun s t => frameTurn j U (stripPointIn s t))
        (fun s t => frameTurn j D (stripPointIn s t)) 0 (2 * T) s t =
      vertexSplice j T (stripForm U) (stripForm D) (frameMove j ((s : ℝ), t)) := by
  have hs : ∀ t : ℝ, (((s : ℝ), t) : ℝ × ℝ) ∈ strip := fun t => ⟨s.2, mem_univ _⟩
  simp only [GLUB.splice, GLUB.apply_stripPointIn, stripForm_frameTurn j _ (hs _), zero_add,
    sub_zero, mul_div_cancel_left₀ T (two_ne_zero' ℝ)]
  split_ifs with h
  · refine (vertexSplice_of_mem ?_).symm
    cases j <;> simp [frameMove, StripTurn.turn_apply] <;> linarith
  · refine ((vertexSplice_of_notMem ?_).trans (congrArg (stripForm D) ?_)).symm
    · cases j <;> simp [frameMove, StripTurn.turn_apply] <;> linarith
    · cases j <;> simp [frameMove, discMove, GLUA.pieceShift, StripTurn.turn_apply] <;> ring

/-- A map is near the splice in the reading with the end above exactly when it is near the
spliced map in the strip of the rectangle. -/
theorem forall_dist_splice_le_iff {X : Type*} [MetricSpace X]
    (U D u : C(closedBall (0 : ℂ) 1, X)) {e : ℝ} :
    (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (frameTurn j u (stripPointIn s t))
      (GLUB.splice (fun s t => frameTurn j U (stripPointIn s t))
        (fun s t => frameTurn j D (stripPointIn s t)) 0 (2 * T) s t) ≤ e) ↔
      ∀ q ∈ strip,
        dist (stripForm u q) (vertexSplice j T (stripForm U) (stripForm D) q) ≤ e := by
  constructor
  · intro h q hq
    have hm : frameMove j q ∈ strip := frameMove_mem_strip_iff.2 hq
    have h' := h ⟨(frameMove j q).1, hm.1⟩ (frameMove j q).2
    rw [splice_eq_vertexSplice, GLUB.apply_stripPointIn, Prod.mk.eta,
      stripForm_frameTurn j u hm, frameMove_frameMove] at h'
    exact h'
  · intro h s t
    have hs : (((s : ℝ), t) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
    rw [splice_eq_vertexSplice, GLUB.apply_stripPointIn, stripForm_frameTurn j u hs]
    exact h _ (frameMove_mem_strip_iff.2 hs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ξ : Bool → ℝ × ℝ → E}

/-- The spliced section is, up to its size, the section of the piece on whose side it is. -/
theorem norm_preSection_le_vertexSplice (q : ℝ × ℝ) :
    ‖GLUA.preSection T (ξ false) (ξ true) (q + (0, -GLUA.pieceShift T j))‖ ≤
      ‖vertexSplice j T (ξ j) (ξ !j) q‖ := by
  have key := GLUA.norm_preSection_sub_le (ξ₁ := ξ false) (ξ₂ := ξ true) T
    (q + (0, -GLUA.pieceShift T j))
  have e₀ : q + (0, -GLUA.pieceShift T j) + (0, GLUA.pieceShift T j) = q := by ext <;> simp
  have e₁ : q + (0, -GLUA.pieceShift T j) + (0, -GLUA.pieceShift T j) = discMove j T q := by
    ext <;> simp [discMove]; ring
  by_cases h : q.2 ∈ bif j then Ici (-T) else Iic T
  · rw [vertexSplice_of_mem h]
    cases j <;> simp [GLUA.pieceShift] at h e₀ e₁ key ⊢
    · simpa only [e₀] using (key.1 (by linarith)).1
    · simpa only [e₀] using (key.2 (by linarith)).1
  · rw [vertexSplice_of_notMem h]
    cases j <;> simp [GLUA.pieceShift] at h e₀ e₁ key ⊢
    · simpa only [e₁] using (key.2 (by linarith)).1
    · simpa only [e₁] using (key.1 (by linarith)).1

/-- When both sections tend to zero at the joined ends, the spliced section is for long necks
uniformly near them. -/
theorem exists_norm_preSection_sub_vertexSplice_le
    (hf : ∀ δ > 0, ∃ R', ∀ q ∈ strip, R' ≤ q.2 → ‖ξ false q‖ ≤ δ)
    (ht : ∀ δ > 0, ∃ R', ∀ q ∈ strip, q.2 ≤ -R' → ‖ξ true q‖ ≤ δ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀, ∀ T > T₀, ∀ q ∈ strip,
      ‖GLUA.preSection T (ξ false) (ξ true) (q + (0, -GLUA.pieceShift T j)) -
        vertexSplice j T (ξ j) (ξ !j) q‖ ≤ δ := by
  obtain ⟨T₀, hT₀⟩ := GLUA.exists_norm_preSection_sub_le hf ht hδ
  refine ⟨T₀, fun T hT q hq => ?_⟩
  have key := hT₀ T hT (q + (0, -GLUA.pieceShift T j)) ⟨by simpa using hq.1, mem_univ _⟩
  have e₀ : q + (0, -GLUA.pieceShift T j) + (0, GLUA.pieceShift T j) = q := by ext <;> simp
  have e₁ : q + (0, -GLUA.pieceShift T j) + (0, -GLUA.pieceShift T j) = discMove j T q := by
    ext <;> simp [discMove]; ring
  by_cases h : q.2 ∈ bif j then Ici (-T) else Iic T
  · rw [vertexSplice_of_mem h]
    cases j <;> simp [GLUA.pieceShift] at h e₀ e₁ key ⊢
    · simpa only [e₀] using key.1 (by linarith)
    · simpa only [e₀] using key.2 (by linarith)
  · rw [vertexSplice_of_notMem h]
    cases j <;> simp [GLUA.pieceShift] at h e₀ e₁ key ⊢
    · simpa only [e₁] using key.2 (by linarith)
    · simpa only [e₁] using key.1 (by linarith)

/-- A map near the spliced map at the moved points of the strip without the punctures is near it
on the whole strip. -/
theorem forall_dist_le_of_bandPoint {X : Type*} [MetricSpace X] {h δ e : ℝ} (hh : 0 < h)
    (hδ : |δ| < bandRadius h) (hT : 4 * h ≤ T) {U D u : C(closedBall (0 : ℂ) 1, X)}
    (hd : ∀ q ∈ rectangleStrip h, dist (stripForm u (bandPoint h δ q))
      (vertexSplice j T (stripForm U) (stripForm D) (bandPoint h δ q)) ≤ e) :
    ∀ q ∈ strip, dist (stripForm u q) (vertexSplice j T (stripForm U) (stripForm D) q) ≤ e := by
  intro p hp
  obtain ⟨q₀, -, hq₀⟩ := exists_bandPoint_eq hh δ (q := ((1 / 2 : ℝ), p.2))
    ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩
  set c := q₀.2
  have hc : c + δ * rectangleBandWeight h c = p.2 := congrArg Prod.snd hq₀
  have hpt : ∀ s, bandPoint h δ (s, c) = (s, p.2) := fun s => Prod.ext rfl hc
  by_cases hpc : p.1 = 0 ∧ (c = 0 ∨ c = h)
  · -- a puncture is a limit along its horizontal segment, on the side of the rectangle
    obtain ⟨hp1, hc'⟩ := hpc
    have hc'' : |p.2| ≤ T := by
      obtain ⟨hw₀, hw₁⟩ := bandWeight_mem_Icc h c
      have : |δ * rectangleBandWeight h c| ≤ h / 4 := by
        rw [abs_mul, abs_of_nonneg hw₀]
        exact (mul_le_of_le_one_right (abs_nonneg _) hw₁).trans (hδ.le.trans (bandRadius_le h))
      rw [abs_le] at this ⊢
      rcases hc' with e | e <;> constructor <;> linarith
    rw [vertexSplice_of_abs_le hc'']
    have hcont : ∀ f : C(closedBall (0 : ℂ) 1, X),
        ContinuousOn (fun s => stripForm f (s, p.2)) (Icc (0 : ℝ) 1) := fun f =>
      (StripDisc.continuousOn_stripForm f).comp (by fun_prop) fun s hs => ⟨hs, mem_univ _⟩
    have h₀ : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (zero_ne_one (α := ℝ))]; exact left_mem_Icc.2 zero_le_one
    have hle : ∀ s ∈ Ioo (0 : ℝ) 1, dist (stripForm u (s, p.2)) (stripForm U (s, p.2)) ≤ e := by
      intro s hs
      have h' := hd (s, c) ⟨⟨Ioo_subset_Icc_self hs, mem_univ _⟩, by simp [hs.1.ne']⟩
      rwa [hpt, vertexSplice_of_abs_le (q := (s, p.2)) hc''] at h'
    have := le_on_closure (s := Ioo (0 : ℝ) 1) (f := fun s =>
      dist (stripForm u (s, p.2)) (stripForm U (s, p.2))) (g := fun _ => e) hle
      (by
        rw [closure_Ioo (zero_ne_one (α := ℝ))]
        exact continuous_dist.comp_continuousOn ((hcont u).prodMk (hcont U))) continuousOn_const h₀
    rwa [← hp1, Prod.mk.eta] at this
  · have h' := hd (p.1, c) ⟨⟨hp.1, mem_univ _⟩, by
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, Prod.mk_eq_zero, not_or,
        not_and]
      exact ⟨fun a b => hpc ⟨a, Or.inl b⟩, fun a b => hpc ⟨a, Or.inr b⟩⟩⟩
    rwa [hpt, Prod.mk.eta] at h'

end Splice

/-- **Nearby translations of one rectangle are uniformly near.** -/
theorem exists_dist_band_le {X : Type*} [MetricSpace X] {h c₀ : ℝ} (hh : 0 < h)
    (hc : |c₀| < bandRadius h) (U : C(closedBall (0 : ℂ) 1, X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∀ δ : ℝ, |δ - c₀| ≤ m → |δ| < bandRadius h ∧ ∀ q ∈ strip,
      dist (stripForm U (bandPoint h δ q)) (stripForm U (bandPoint h c₀ q)) ≤ ε := by
  set B : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-h) (5 * h)
  obtain ⟨κ, hκ, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      ((StripDisc.continuousOn_stripForm U).mono (fun q (hq : q ∈ B) => ⟨hq.1, mem_univ _⟩)))
    ε hε
  refine ⟨min (κ / 2) ((bandRadius h - |c₀|) / 2), lt_min (half_pos hκ) (by linarith),
    fun δ hδ => ?_⟩
  have hδ₁ := hδ.trans (min_le_left _ _)
  have hδ₂ := hδ.trans (min_le_right _ _)
  have hδr : |δ| < bandRadius h := by linarith [abs_sub_abs_le_abs_sub δ c₀]
  refine ⟨hδr, fun q hq => ?_⟩
  by_cases hb : rectangleBandWeight h q.2 = 0
  · simp only [bandPoint, hb, mul_zero, add_zero, dist_self]; linarith
  have hband : q.2 ∈ Icc (h / 4) (3 * h) := by
    by_contra hc'
    rw [mem_Icc, not_and_or, not_le, not_le] at hc'
    exact hb (bandWeight_eq_zero hh (hc'.imp le_of_lt le_of_lt))
  obtain ⟨hw0, hw1⟩ := bandWeight_mem_Icc h q.2
  have hmem : ∀ a, |a| < bandRadius h → bandPoint h a q ∈ B := fun a ha => by
    have h3 : |a * rectangleBandWeight h q.2| ≤ h / 4 := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact (mul_le_of_le_one_right (abs_nonneg _) hw1).trans (ha.le.trans (bandRadius_le h))
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    exact ⟨hq.1, show -h ≤ q.2 + a * rectangleBandWeight h q.2 by linarith [hband.1],
      show q.2 + a * rectangleBandWeight h q.2 ≤ 5 * h by linarith [hband.2]⟩
  refine (huc _ (hmem δ hδr) _ (hmem c₀ hc) ?_).le
  simp only [bandPoint, Prod.dist_eq, dist_self, Real.dist_eq]
  rw [show q.2 + δ * rectangleBandWeight h q.2 - (q.2 + c₀ * rectangleBandWeight h q.2) =
    (δ - c₀) * rectangleBandWeight h q.2 by ring, abs_mul, abs_of_nonneg hw0]
  exact max_lt hκ ((mul_le_of_le_one_right (abs_nonneg _) hw1).trans_lt (by linarith))

namespace IsJoinedRectangleVertex

variable {j : Bool} {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Ta Tb Tc Td : Set X} {h ρ R r : ℝ} {x y z v w : X}
  {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Bool → Set ((ℝ × ℝ) × X)}
  (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R) (hr : r < ρ)
include H hr

/-- **Values near those of the pieces give points near the spliced points.** -/
theorem exists_dist_glueVertex_le {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∀ T > R, ∀ q ∈ rectangleStrip h, ∀ (ξ ζ : ℝ × ℝ → Fin d → ℂ) (a : Fin d → ℂ),
      ‖a‖ ≤ r → ‖vertexSplice j T ξ ζ q‖ ≤ r → ‖a - vertexSplice j T ξ ζ q‖ ≤ m →
      dist (glueVertex j T Φ (q, a))
        (vertexSplice j T (fun q => Φ j (q, ξ q)) (fun q => Φ (!j) (q, ζ q)) q) ≤ ε := by
  obtain ⟨m₁, hm₁, h₁⟩ := H.rectangle.exists_dist_chart_le hr hε
  obtain ⟨m₂, hm₂, h₂⟩ := GLUA.exists_dist_chart_le H.disc hr hε
  refine ⟨min m₁ m₂ / 2, half_pos (lt_min hm₁ hm₂), fun T hT q hq ξ ζ a ha hb hab => ?_⟩
  have ha' : a ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 (ha.trans_lt hr)
  rw [← dist_eq_norm] at hab
  have hab' : ∀ {m}, min m₁ m₂ ≤ m → dist a (vertexSplice j T ξ ζ q) < m := fun hle =>
    (hab.trans_lt (half_lt_self (lt_min hm₁ hm₂))).trans_le hle
  by_cases hs : q.2 ∈ bif j then Ici (-T) else Iic T
  · rw [vertexSplice_of_mem hs, glueVertex_rectangle (q := (q, a)) H.agree
      (isRectangleSide_of_mem hT hs) (H.rectangle.subset_source ⟨hq, ha'⟩)]
    rw [vertexSplice_of_mem hs] at hb hab'
    exact h₁ q hq a (mem_closedBall_zero_iff.2 ha) _ (mem_closedBall_zero_iff.2 hb)
      (hab' (min_le_left _ _))
  · have hd := discMove_mem_strip (j := j) (T := T) hq.1
    rw [vertexSplice_of_notMem hs, glueVertex_disc (q := (q, a)) H.agree
      (isDiscSide_of_notMem hT hs) (H.disc.subset_source ⟨hd, ha'⟩)]
    rw [vertexSplice_of_notMem hs] at hb hab'
    exact h₂ _ hd a (mem_closedBall_zero_iff.2 ha) _ (mem_closedBall_zero_iff.2 hb)
      (hab' (min_le_right _ _))

/-- **Points near the spliced points are read near the values of the pieces.** -/
theorem exists_dist_inverse_le {m : ℝ} (hm : 0 < m) :
    ∃ ε > 0, ∀ T > R, ∀ q ∈ rectangleStrip h, ∀ (ξ ζ : ℝ × ℝ → Fin d → ℂ) (c : X),
      ‖vertexSplice j T ξ ζ q‖ ≤ r →
      dist c (vertexSplice j T (fun q => Φ j (q, ξ q)) (fun q => Φ (!j) (q, ζ q)) q) ≤ ε →
      (q, c) ∈ glueVertexSet j T R W ∧
        ‖glueVertex j T Ψ (q, c) - vertexSplice j T ξ ζ q‖ ≤ m := by
  obtain ⟨e₁, he₁, h₁⟩ := H.rectangle.exists_dist_inverse_le hr hm
  obtain ⟨e₂, he₂, h₂⟩ := GLUA.exists_dist_inverse_le H.disc hr hm
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun T hT q hq ξ ζ c hb hd => ?_⟩
  by_cases hs : q.2 ∈ bif j then Ici (-T) else Iic T
  · rw [vertexSplice_of_mem hs] at hb hd ⊢
    have hs' := isRectangleSide_of_mem hT hs
    obtain ⟨hW, hle⟩ := h₁ q hq _ (mem_closedBall_zero_iff.2 hb) c (hd.trans (min_le_left _ _))
    rw [dist_eq_norm] at hle
    exact ⟨mem_glueVertexSet_iff.2 (Or.inl ⟨hs', hW⟩),
      by rwa [glueVertex_rectangle (q := (q, c)) H.agree_inverse hs' hW]⟩
  · rw [vertexSplice_of_notMem hs] at hb hd ⊢
    have hs' := isDiscSide_of_notMem hT hs
    obtain ⟨hW, hle⟩ := h₂ _ (discMove_mem_strip hq.1) _ (mem_closedBall_zero_iff.2 hb) c
      (hd.trans (min_le_right _ _))
    rw [dist_eq_norm] at hle
    exact ⟨mem_glueVertexSet_iff.2 (Or.inr ⟨hs', hW⟩),
      by rwa [glueVertex_disc (q := (q, c)) H.agree_inverse hs' hW]⟩

end IsJoinedRectangleVertex

end FloerAnalysis
