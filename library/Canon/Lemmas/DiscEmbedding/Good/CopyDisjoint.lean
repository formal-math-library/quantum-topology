/-
The copies of the static construction are disjoint from their translates.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyLayout

/-!
# Copies are disjoint from their translates

The union of the pieces of a valid layout of copies misses all its translates by elements other
than `1`: two pieces meet only when their numbers coincide, so that they have one position, at a
plumbing where neither of two sheets covers the other, or at a hole and its own slide.

## Main results

* `DiscEmbedding.CopyLayout.disjoint_smul_support`.
-/

open Set Complex
open scoped Pointwise

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

/-- The point at depth `ρ ≤ 1` of a ray has norm `1 - ρ`. -/
theorem norm_collarPoint (s : ℝ) {ρ : ℝ} (hρ : ρ ≤ 1) : ‖collarPoint s ρ‖ = 1 - ρ := by
  rw [collarPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), mul_one]

namespace CopyLayout

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}
  {L : CopyLayout A}

theorem alongCoord_mem {h : Bool} {z : ℂ} (hz : z ∈ torusSquare) :
    alongCoord h z ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
  cases h
  exacts [hz.1, hz.2]

theorem mem_nearCurves {h : Bool} {z : ℂ} {δ : ℝ}
    (hz : |acrossCoord h z| < δ ∨ |alongCoord h z| < δ) : z ∈ nearCurves δ := by
  cases h <;> simp only [acrossCoord, alongCoord, Bool.false_eq_true, if_true, if_false] at hz
  exacts [hz.symm, hz]

theorem squareNorm_lt_of_mem_capChartPart (hL : L.IsValid) {g : G} {k} {u : ℂ × ℂ}
    (hu : u ∈ L.capChartPart g k) : ‖u.1‖ ≤ 1 ∧ squareNorm u.2 < A.δ := by
  rcases hu with ⟨i, -, -, hx, hv⟩ | ⟨m, -, -, -, hx, hv⟩
  · exact ⟨by linarith [hx.1, (hL.capVal_mem i).1],
      by rw [hv, squareNorm_diagPoint (hL.capVal_mem i).1.le]; exact (hL.capVal_mem i).2⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := hL.move_mem m
    exact ⟨hx, by rw [hv]; linarith⟩

theorem squareNorm_lt_of_mem_childChartPart (hL : L.IsValid) {g : G} {c} {u : A.Ω₁ c × ℂ}
    (hu : u ∈ L.childChartPart g c) : squareNorm u.2 < A.δ := by
  rcases hu with ⟨i, -, -, -, hv⟩ | ⟨m, -, -, z, -, -, hz⟩ | ⟨m, -, -, -, hv⟩
  · rw [hv, squareNorm_diagPoint (hL.stageVal_mem i).1.le]; exact (hL.stageVal_mem i).2
  · obtain ⟨-, -, h2, h3, -⟩ := hL.move_mem m
    rw [hz.2.1]; linarith
  · obtain ⟨-, -, h2, h3, -⟩ := hL.move_mem m
    rw [hv]; linarith

theorem squareNorm_lt_of_mem_rootChartPart (hL : L.IsValid) {g : G} {u : A.Ω₀ × ℂ}
    (hu : u ∈ L.rootChartPart g) : squareNorm u.2 < A.δ := by
  rcases hu with ⟨-, hv | ⟨-, z, -, -, -, him, hre⟩⟩ | ⟨m, -, z, -, -, hz⟩
  · rw [hv, squareNorm_diagPoint hL.a₀_mem.1.le]; exact hL.a₀_mem.2
  · rw [squareNorm, show u.2.im = L.a₀ from him, abs_of_pos hL.a₀_mem.1]
    exact max_lt (hre.trans_lt hL.a₀_mem.2) hL.a₀_mem.2
  · rw [hz.2.1]; exact (hL.move_mem m).2.2.2.1

/-- Near its curve what hangs in the chart of a cap is a strip or a slide. -/
theorem torus_of_mem_capChartPart (hL : L.IsValid) {g : G} {k} {u : ℂ × ℂ} {z w : ℂ}
    (hu : u ∈ L.capChartPart g k) (hz : z ∈ torusSquare) (h₀ : 0 ≤ (sideFlip k.2.2 w).re)
    (hwδ : (sideFlip k.2.2 w).re < A.δ)
    (h₁ : u.1 = collarPoint (alongCoord k.2.2 z) (sideFlip k.2.2 w).re)
    (h₂ : u.2 = ⟨acrossCoord k.2.2 z, w.im⟩) :
    (∃ i, L.capPos i = g ∧ L.cap i = k ∧ (z, w) ∈ capStrip k.2.2 (L.capVal i)) ∨
      ∃ m, L.movePos m = g ∧ L.target m = k ∧ (z, w) ∈ holeSlide k.2.2 (L.r m) (L.p m) := by
  have hρ : (sideFlip k.2.2 w).re ≤ 1 := by linarith [A.δ_pos.2]
  rcases hu with ⟨i, hi, hk, hx, hv⟩ | ⟨m, hm, hk, hx, -, hv⟩
  · refine Or.inl ⟨i, hi, hk, ?_⟩
    have hv' := h₂.symm.trans hv
    simp only [diagPoint, Complex.ext_iff] at hv'
    refine ⟨hv'.1, hv'.2, ?_⟩
    have := hx.1
    rw [h₁, norm_collarPoint _ hρ] at this
    linarith
  · refine Or.inr ⟨m, hm, hk, ?_⟩
    rw [h₁] at hx
    rw [h₂] at hv
    obtain ⟨hs, hρ'⟩ := hL.arc_collar m _ (alongCoord_mem hz) _ ⟨h₀, hwδ⟩ hx
    exact ⟨hs, hv, hρ'⟩

/-- Near its curve what hangs in the chart of a child is a strip or a slide. -/
theorem torus_of_mem_childChartPart (hL : L.IsValid) {g : G} {c} {u : A.Ω₁ c × ℂ} {z w : ℂ}
    (hu : u ∈ L.childChartPart g c) (hz : z ∈ torusSquare) (h₀ : 0 ≤ (sideFlip c.2 w).re)
    (hwδ : (sideFlip c.2 w).re < A.δ)
    (h₁ : u.1 = A.rim c (alongCoord c.2 z) (sideFlip c.2 w).re)
    (h₂ : u.2 = ⟨acrossCoord c.2 z, w.im⟩) :
    (∃ i, L.stagePos i = g ∧ L.stage i = c ∧ (z, w) ∈ capStrip c.2 (L.stageVal i)) ∨
      ∃ m, L.movePos m = g ∧ (L.target m).1 = c ∧ (z, w) ∈ holeSlide c.2 (L.p m) (L.q m) := by
  rcases hu with ⟨i, rfl, hi, hx, hv⟩ | ⟨m, rfl, -, z', hz', hω, hb⟩ | ⟨m, rfl, hm, hx, hv⟩
  · refine Or.inl ⟨i, hi, rfl, ?_⟩
    have hv' := h₂.symm.trans hv
    simp only [diagPoint, Complex.ext_iff] at hv'
    exact ⟨hv'.1, hv'.2, hx _ (alongCoord_mem hz) _ ⟨h₀, hwδ⟩ h₁⟩
  · obtain ⟨hr, hrp, hpq, hq, -⟩ := hL.move_mem m
    have hnear : z' ∈ nearCurves A.δ := mem_nearCurves (h := (L.target m).2.2)
      (Or.inr (by rw [hb.1, abs_of_pos (hr.trans hrp)]; linarith))
    exact absurd (h₁.symm.trans hω) (A.rim_ne_τ _ _ _ _ _ hz' hnear ⟨h₀, hwδ⟩)
  · refine Or.inr ⟨m, hm, rfl, ?_⟩
    rw [h₁] at hx
    rw [h₂] at hv
    obtain ⟨hs, hρ⟩ := hL.path_collar m _ (alongCoord_mem hz) _ ⟨h₀, hwδ⟩ hx
    exact ⟨hs, hv, hρ⟩

/-- No piece in the chart of a cap reaches the curve of the cap. -/
theorem depth_ne_zero_capChartPart (hL : L.IsValid) {g : G} {k} {u : ℂ × ℂ} {z : ℂ} {t : ℝ}
    (hu : u ∈ L.capChartPart g k) (hz : z ∈ torusSquare)
    (h₁ : u.1 = collarPoint (alongCoord k.2.2 z) 0) (h₂ : u.2 = ⟨acrossCoord k.2.2 z, t⟩) :
    False := by
  have hside : (sideFlip k.2.2 (⟨0, t⟩ : ℂ)).re = 0 := by cases k.2.2 <;> simp [sideFlip]
  rcases torus_of_mem_capChartPart (z := z) (w := ⟨0, t⟩) hL hu hz hside.ge
      (by rw [hside]; exact A.δ_pos.1) (by rw [hside]; exact h₁) h₂ with
    ⟨i, -, -, -, -, hle⟩ | ⟨m, -, -, -, -, hle⟩
  · rw [hside] at hle; linarith [(hL.capVal_mem i).1]
  · rw [hside] at hle; linarith [(hL.move_mem m).1, (hL.move_mem m).2.1]

/-- No piece in the chart of a child reaches the curve of the child. -/
theorem depth_ne_zero_childChartPart (hL : L.IsValid) {g : G} {c} {u : A.Ω₁ c × ℂ} {z : ℂ}
    {t : ℝ} (hu : u ∈ L.childChartPart g c) (hz : z ∈ torusSquare)
    (h₁ : u.1 = A.rim c (alongCoord c.2 z) 0) (h₂ : u.2 = ⟨acrossCoord c.2 z, t⟩) : False := by
  have hside : (sideFlip c.2 (⟨0, t⟩ : ℂ)).re = 0 := by cases c.2 <;> simp [sideFlip]
  rcases torus_of_mem_childChartPart (z := z) (w := ⟨0, t⟩) hL hu hz hside.ge
      (by rw [hside]; exact A.δ_pos.1) (by rw [hside]; exact h₁) h₂ with
    ⟨i, -, -, -, -, hle⟩ | ⟨m, -, -, -, -, hle⟩
  · rw [hside] at hle; linarith [(hL.stageVal_mem i).1]
  · rw [hside] at hle
    linarith [(hL.move_mem m).1, (hL.move_mem m).2.1, (hL.move_mem m).2.2.1]

/-- Pieces in the charts of children meet only at one position. -/
theorem child_child (hL : L.IsValid) {g g' : G} {c} {u : A.Ω₁ c × ℂ}
    (hu : u ∈ L.childChartPart g c) (hu' : u ∈ L.childChartPart g' c) : g = g' := by
  rcases hu with ⟨i, -, hi, -, hv⟩ | ⟨m, -, hm, z, -, -, hb⟩ | ⟨m, -, hm, -, hv⟩ <;>
    rcases hu' with ⟨i', -, hi', -, hv'⟩ | ⟨m', -, hm', z', -, -, hb'⟩ | ⟨m', -, hm', -, hv'⟩
  · rw [← hi, ← hi']
    exact hL.stage_stage _ _ (congrArg Complex.re (hv.symm.trans hv'))
  all_goals
    first
      | (rw [← hm, ← hm']
         refine hL.move_move _ _ (Or.inr (Or.inl ?_))
         first
           | exact hb.2.1.symm.trans hb'.2.1
           | exact hb.2.1.symm.trans hv'
           | exact hv.symm.trans hb'.2.1
           | exact hv.symm.trans hv')
      | (have h := congrArg squareNorm hv
         rw [squareNorm_diagPoint (hL.stageVal_mem _).1.le] at h
         first
           | exact absurd (h.symm.trans hb'.2.1) ((hL.ne_of_kind m').2.2.2 i)
           | exact absurd (h.symm.trans hv') ((hL.ne_of_kind m').2.2.2 i))
      | (have h := congrArg squareNorm hv'
         rw [squareNorm_diagPoint (hL.stageVal_mem _).1.le] at h
         first
           | exact absurd (h.symm.trans hb.2.1) ((hL.ne_of_kind m).2.2.2 i')
           | exact absurd (h.symm.trans hv) ((hL.ne_of_kind m).2.2.2 i'))

/-- Pieces in a chart of a cap and of its child meet only at one position. -/
theorem cap_child (hL : L.IsValid) {g g' : G} {k} {u : ℂ × ℂ} {u' : A.Ω₁ k.1 × ℂ} {z : ℂ}
    (hu : u ∈ L.capChartPart g k) (hu' : u' ∈ L.childChartPart g' k.1) (hz : z ∈ torusSquare)
    (hacross : |acrossCoord k.2.2 z| < A.δ) (h₀ : 0 ≤ (sideFlip k.2.2 u'.2).re)
    (hω : u'.1 = A.τ k.1 k.2.1 z)
    (h₁ : u.1 = collarPoint (alongCoord k.2.2 z) (sideFlip k.2.2 u'.2).re)
    (h₂ : u.2 = ⟨acrossCoord k.2.2 z, u'.2.im⟩) : g = g' := by
  have hnear := mem_nearCurves (h := k.2.2) (Or.inl hacross)
  have hwδ : (sideFlip k.2.2 u'.2).re < A.δ := ((le_abs_self _).trans_eq
    (abs_sideFlip_re _ _)).trans_lt (lt_of_le_of_lt (le_max_left _ _)
      (squareNorm_lt_of_mem_childChartPart hL hu'))
  obtain ⟨c, j, h⟩ := k
  dsimp only at *
  rcases hu' with ⟨i', rfl, hi', -, hv'⟩ | ⟨m', rfl, hm', z', hz', hω', hb'⟩ |
    ⟨m', rfl, hm', hp', hv'⟩
  · have hst : (z, u'.2) ∈ stagePlane (L.stageVal i') := hv'
    rcases torus_of_mem_capChartPart hL hu hz h₀ hwδ h₁ h₂ with ⟨i, hi, -, hs⟩ | ⟨m, -, -, hs⟩
    · rw [← hi, ← hi']; exact hL.cap_stage i i' (capStrip_stagePlane hs hst)
    · exact (holeSlide_stagePlane (hL.move_mem m).2.1 hs hst).elim
  · obtain ⟨rfl, rfl⟩ := A.τ_inj _ _ _ _ _ hz hz' hnear (hω.symm.trans hω')
    rcases torus_of_mem_capChartPart hL hu hz h₀ hwδ h₁ h₂ with ⟨i, hi, hk, hs⟩ | ⟨m, hm, -, hs⟩
    · rw [← hi, ← hm']
      rcases bandTorus_capStrip (hL.capVal_mem i).1 hb' hs with he | ⟨rfl, hle⟩
      · exact hL.cap_p i m' he
      · exact absurd hle (hL.not_between m' i hk)
    · rw [← hm, ← hm']
      exact hL.move_move m m'
        (Or.inr (Or.inl (bandTorus_holeSlide (hL.move_mem m).2.1 hb' hs).symm))
  · rw [hω] at hp'
    obtain ⟨rfl, hy, hal⟩ := hL.path_near m' j z hz hnear hp'
    have hms : (z, u'.2) ∈ meridianSlide (L.target m').2.2 (L.p m') (L.y₀ m') := ⟨hy, hal, hv'⟩
    obtain ⟨-, -, hpq', hq', hy₀, -⟩ := hL.move_mem m'
    rcases torus_of_mem_capChartPart hL hu hz h₀ hwδ h₁ h₂ with ⟨i, hi, -, hs⟩ | ⟨m, -, -, hs⟩
    · rw [← hi, ← hm']
      rcases meridianSlide_capStrip hms hs with he | he
      · exact absurd he (ne_of_lt ((hL.capVal_mem i).2.trans_le hy₀))
      · exact hL.cap_p i m' he
    · obtain ⟨hr, hrp, hpq, hq, -⟩ := hL.move_mem m
      refine (meridianSlide_holeSlide ?_ ?_ hms hs).elim
      · rw [abs_of_nonneg (A.δ_pos.1.le.trans hy₀)]; linarith
      · exact ne_of_lt (by linarith)

/-- Pieces in the charts of a child and of the root meet only at one position. -/
theorem child_root (hL : L.IsValid) {g g' : G} {c} {u : A.Ω₁ c × ℂ} {u' : A.Ω₀ × ℂ} {z : ℂ}
    (hu : u ∈ L.childChartPart g c) (hu' : u' ∈ L.rootChartPart g') (hz : z ∈ torusSquare)
    (hacross : |acrossCoord c.2 z| < A.δ) (h₀ : 0 ≤ (sideFlip c.2 u'.2).re)
    (hω : u'.1 = A.σ c.1 z) (h₁ : u.1 = A.rim c (alongCoord c.2 z) (sideFlip c.2 u'.2).re)
    (h₂ : u.2 = ⟨acrossCoord c.2 z, u'.2.im⟩) : g = g' := by
  have hnear := mem_nearCurves (h := c.2) (Or.inl hacross)
  have hwδ : (sideFlip c.2 u'.2).re < A.δ := ((le_abs_self _).trans_eq
    (abs_sideFlip_re _ _)).trans_lt (lt_of_le_of_lt (le_max_left _ _)
      (squareNorm_lt_of_mem_rootChartPart hL hu'))
  rcases hu' with ⟨rfl, hv' | ⟨i', z', hz', hω', hb'⟩⟩ | ⟨m', hm', z', hz', hω', hb'⟩
  · have hst : (z, u'.2) ∈ stagePlane L.a₀ := hv'
    rcases torus_of_mem_childChartPart hL hu hz h₀ hwδ h₁ h₂ with ⟨i, hi, -, hs⟩ | ⟨m, -, -, hs⟩
    · rw [← hi]; exact hL.stage_root i (capStrip_stagePlane hs hst)
    · exact (holeSlide_stagePlane (hL.move_mem m).2.2.1 hs hst).elim
  · obtain ⟨-, rfl⟩ := A.σ_inj _ _ _ _ hz hz' hnear (hω.symm.trans hω')
    rcases torus_of_mem_childChartPart hL hu hz h₀ hwδ h₁ h₂ with ⟨i, hi, -, hs⟩ | ⟨m, -, -, hs⟩
    · rw [← hi]; exact hL.stage_root i (capStrip_rootBand hs hb')
    · rcases holeSlide_rootBand hL.a₀_mem.1 hs hb' with he | he
      exacts [absurd he (hL.ne_of_kind m).2.1, absurd he (hL.ne_of_kind m).1]
  · rcases c with ⟨i₀, h⟩
    obtain ⟨hi₀, rfl⟩ := A.σ_inj _ _ _ _ hz hz' hnear (hω.symm.trans hω')
    rcases torus_of_mem_childChartPart hL hu hz h₀ hwδ h₁ h₂ with ⟨i, hi, hc, hs⟩ | ⟨m, hm, -, hs⟩
    · rw [← hi, ← hm']
      rcases bandTorus_capStrip (hL.stageVal_mem i).1 hb' hs with he | ⟨heq, hle⟩
      · exact hL.stage_q i m' he
      · exact absurd hle (hL.not_between_stage m' i (hc.trans (Prod.ext hi₀ heq)))
    · rw [← hm, ← hm']
      exact hL.move_move m m'
        (Or.inr (Or.inr (bandTorus_holeSlide (hL.move_mem m).2.2.1 hb' hs).symm))

/-- Pieces in the chart of the root meet only at one position. -/
theorem root_root (hL : L.IsValid) {g g' : G} {u : A.Ω₀ × ℂ}
    (hu : u ∈ L.rootChartPart g) (hu' : u ∈ L.rootChartPart g') : g = g' := by
  have key : ∀ {v : ℂ} {m : L.Move}, squareNorm v = L.q m →
      (v = diagPoint L.a₀ ∨ ∃ i, ∃ z ∈ torusSquare, u.1 = A.σ i z ∧ (z, v) ∈ rootBand L.a₀) →
      False := by
    intro v m hm hv
    refine (hL.ne_of_kind m).1 ?_
    rcases hv with rfl | ⟨i, z, -, -, -, him, hre⟩
    · rwa [squareNorm_diagPoint hL.a₀_mem.1.le] at hm
    · rw [← hm, squareNorm, show v.im = L.a₀ from him, abs_of_pos hL.a₀_mem.1]
      exact (max_eq_right hre).symm
  rcases hu with ⟨rfl, hv⟩ | ⟨m, hm, z, -, -, hb⟩ <;>
    rcases hu' with ⟨rfl, hv'⟩ | ⟨m', hm', z', -, -, hb'⟩
  · rfl
  · exact (key hb'.2.1 hv).elim
  · exact (key hb.2.1 hv').elim
  · rw [← hm, ← hm']
    exact hL.move_move m m' (Or.inr (Or.inr (hb.2.1.symm.trans hb'.2.1)))

/-- Pieces in one point of the chart of a cap have one position. -/
theorem cap_cap_self (hL : L.IsValid) {g g' : G} {k} {u : ℂ × ℂ}
    (hu : u ∈ L.capChartPart g k) (hu' : u ∈ L.capChartPart g' k) : g = g' := by
  rcases hu with ⟨i, hi, -, -, hv⟩ | ⟨m, hm, -, -, -, hv⟩ <;>
    rcases hu' with ⟨i', hi', -, -, hv'⟩ | ⟨m', hm', -, -, -, hv'⟩
  · rw [← hi, ← hi']
    exact hL.cap_cap i i' (congrArg Complex.re (hv.symm.trans hv'))
  · refine absurd ?_ ((hL.ne_of_kind m').2.2.1 i)
    rw [← squareNorm_diagPoint (hL.capVal_mem i).1.le, ← hv]
    exact hv'
  · refine absurd ?_ ((hL.ne_of_kind m).2.2.1 i')
    rw [← squareNorm_diagPoint (hL.capVal_mem i').1.le, ← hv']
    exact hv
  · rw [← hm, ← hm']
    exact hL.move_move m m' (Or.inl (hv.symm.trans hv'))

theorem revSite_revSite {κ : Type*} (s : κ × ℂ × κ × ℂ × G × Bool) : revSite (revSite s) = s := by
  obtain ⟨k, x, k', y, g, b⟩ := s
  simp [revSite]

/-- A covered sheet is not met. -/
theorem not_covers (hL : L.IsValid) {i j : L.CapCopy} {x : ℂ} {x₀ : ℂ} {k k'} {y : ℂ} {γ : G}
    {b : Bool} (hx : x ∈ L.sheetDomain i) (hu : x - x₀ = sheetFlip b (diagPoint (L.capVal j))) :
    ¬L.Covers i (k, x₀, k', y, γ, b) j := by
  rintro (hs | ⟨m, hm, hsite, hlt⟩)
  · have h := hx.2.2 _ j hs
    rw [hu, sub_self] at h
    simp only [squareNorm, Complex.zero_re, Complex.zero_im, abs_zero, max_self] at h
    exact absurd hL.ε_pos (not_lt.2 h)
  · have h := hx.2.1 m hm
    rw [hsite, hu, squareNorm_sheetFlip, squareNorm_diagPoint (hL.capVal_mem j).1.le] at h
    linarith

/-- A copy met over a plumbing by a slide is the copy in which the hole lies. -/
theorem plumb_copy_slide (hL : L.IsValid) {g g' γ : G} {k k'} {x₀ y₀ : ℂ} {b : Bool}
    {u u' : ℂ × ℂ} {i : L.CapCopy} {m : L.Move}
    (hs : (k, x₀, k', y₀, γ, b) ∈ A.pairs)
    (hnear' : squareNorm u.2 < A.δ)
    (he : (u'.1 - y₀, u'.2) = plumbSwap b (u.1 - x₀, u.2))
    (hi : L.capPos i = g) (hv : u.2 = diagPoint (L.capVal i))
    (hm : L.movePos m = g') (hk' : L.target m = k') (hx' : u'.1 ∈ L.arc m) :
    g' = g * γ := by
  have hrev := A.rev_mem _ _ _ _ _ _ hs
  have he1 : u'.1 - y₀ = sheetFlip b u.2 := congrArg Prod.fst he
  obtain ⟨hsite, him, -⟩ := hL.arc_box m _ hrev u'.1 hx' hk'.symm
    (by show squareNorm (u'.1 - y₀) < _; rw [he1, squareNorm_sheetFlip]; exact hnear')
  change (sheetFlip b (u'.1 - y₀)).im = _ at him
  rw [he1, sheetFlip_sheetFlip, hv] at him
  have hsite' : L.site m = (k, x₀, k', y₀, γ, b) := by
    rw [← revSite_revSite (L.site m), ← hsite]
    simp [revSite]
  rw [← hm, ← hi, hL.cap_cap i _ him, movePos, hsite']

/-- Pieces meeting over a plumbing differ in position by its element. -/
theorem cap_cap_plumb (hL : L.IsValid) {g g' γ : G} {k k'} {x₀ y₀ : ℂ} {b : Bool}
    {u u' : ℂ × ℂ} (hu : u ∈ L.capChartPart g k) (hu' : u' ∈ L.capChartPart g' k')
    (hs : (k, x₀, k', y₀, γ, b) ∈ A.pairs) (hnear : squareNorm (u.1 - x₀) < A.δ)
    (he : (u'.1 - y₀, u'.2) = plumbSwap b (u.1 - x₀, u.2)) : g' = g * γ := by
  have h1 := (squareNorm_lt_of_mem_capChartPart hL hu).2
  have h2 := (squareNorm_lt_of_mem_capChartPart hL hu').2
  have hrev := A.rev_mem _ _ _ _ _ _ hs
  have he1 : u'.1 - y₀ = sheetFlip b u.2 := congrArg Prod.fst he
  have he2 : u'.2 = sheetFlip b (u.1 - x₀) := congrArg Prod.snd he
  have he' : (u.1 - x₀, u.2) = plumbSwap b (u'.1 - y₀, u'.2) := by
    simp [plumbSwap, he1, he2, sheetFlip_sheetFlip]
  rcases hu with ⟨i, hi, hk, hx, hv⟩ | ⟨m, hm, hk, hx, -, hv⟩ <;>
    rcases hu' with ⟨j, hj, hk', hx', hv'⟩ | ⟨m', hm', hk', hx', -, hv'⟩
  · by_contra hne
    have hxi : u.1 - x₀ = sheetFlip b (diagPoint (L.capVal j)) := by
      rw [← hv', he2, sheetFlip_sheetFlip]
    have hxj : u'.1 - y₀ = sheetFlip b (diagPoint (L.capVal i)) := by rw [he1, hv]
    rcases hL.covers _ hs i j hk hk' (by rw [hi, hj]; exact hne) with hc | hc
    · exact not_covers hL hx hxi hc
    · exact not_covers hL hx' hxj hc
  · exact plumb_copy_slide hL hs h1 he hi hv hm' hk' hx'
  · have h := plumb_copy_slide hL hrev h2 he' hj hv' hm hk hx
    rw [h, mul_assoc, inv_mul_cancel, mul_one]
  · exfalso
    obtain ⟨hsite, him, hre⟩ := hL.arc_box m _ hs u.1 hx hk.symm hnear
    obtain ⟨hsite', him', hre'⟩ := hL.arc_box m' _ hrev u'.1 hx' hk'.symm
      (by show squareNorm (u'.1 - y₀) < _; rw [he1, squareNorm_sheetFlip]; exact h1)
    have hboth : L.site m' = revSite (L.site m) := by
      rw [← hsite, ← revSite_revSite (L.site m'), ← hsite']
      simp [revSite]
    refine hL.not_both m m' hboth ?_
    refine holeCollar_holeCollar (u := (sheetFlip b u.2, sheetFlip b (u.1 - x₀))) (b := b)
      ⟨?_, him, hre⟩ ⟨?_, ?_, ?_⟩
    · show squareNorm (sheetFlip b u.2) = L.r m
      rw [squareNorm_sheetFlip]; exact hv
    · show squareNorm (sheetFlip b (sheetFlip b (u.1 - x₀))) = L.r m'
      rw [squareNorm_sheetFlip, ← he2]; exact hv'
    · show (sheetFlip b (sheetFlip b u.2)).im = _
      rw [← he1]; exact him'
    · show _ ≤ (sheetFlip b (sheetFlip b u.2)).re
      rw [← he1]; exact hre'

omit [TopologicalSpace E] in
/-- A point common to a translate of one piece and to another forces the translation to be `1`. -/
theorem eq_one_of_smul_eq {x g g' : G} {a b : E} (h : g • a = x • g' • b)
    (hab : ∀ y : G, a = y • b → g' = g * y) : x = 1 := by
  have h1 : a = (g⁻¹ * x * g') • b := by rw [mul_smul, mul_smul, ← h, inv_smul_smul]
  have h2 := hab _ h1
  rw [mul_assoc, mul_inv_cancel_left] at h2
  exact mul_right_cancel (h2.symm.trans (one_mul g').symm)

/-- **Disjointness from the translates.** -/
theorem disjoint_smul_support (hL : L.IsValid) {x : G} (hx : x ≠ 1) :
    Disjoint L.support (x • L.support) := by
  have capChild : ∀ (g g' y : G) k c (u : ℂ × ℂ) (u' : A.Ω₁ c × ℂ), u ∈ L.capChartPart g k →
      u' ∈ L.childChartPart g' c → A.φ₂ k u = y • A.φ₁ c u' → y = 1 ∧ g = g' := by
    intro g g' y k c u u' hu hu' he
    obtain ⟨h₁, h₂⟩ := squareNorm_lt_of_mem_capChartPart hL hu
    obtain ⟨hy, rfl, z, hz, hac, h₀, hω, hx₁, hx₂⟩ := A.eq_cap_child y k c u u' h₁ h₂
      (squareNorm_lt_of_mem_childChartPart hL hu') he
    exact ⟨hy, cap_child hL hu hu' hz hac h₀ hω hx₁ hx₂⟩
  have childRoot : ∀ (g g' y : G) c (u : A.Ω₁ c × ℂ) (u' : A.Ω₀ × ℂ), u ∈ L.childChartPart g c →
      u' ∈ L.rootChartPart g' → A.φ₁ c u = y • A.φ₀ u' → y = 1 ∧ g = g' := by
    intro g g' y c u u' hu hu' he
    obtain ⟨hy, z, hz, hac, h₀, hω, hx₁, hx₂⟩ := A.eq_child_root y c u u'
      (squareNorm_lt_of_mem_childChartPart hL hu) (squareNorm_lt_of_mem_rootChartPart hL hu') he
    exact ⟨hy, child_root hL hu hu' hz hac h₀ hω hx₁ hx₂⟩
  have capRoot : ∀ (g g' y : G) k (u : ℂ × ℂ) (u' : A.Ω₀ × ℂ), u ∈ L.capChartPart g k →
      u' ∈ L.rootChartPart g' → A.φ₂ k u ≠ y • A.φ₀ u' := by
    intro g g' y k u u' hu hu'
    obtain ⟨h₁, h₂⟩ := squareNorm_lt_of_mem_capChartPart hL hu
    exact A.eq_cap_root y k u u' h₁ h₂ (squareNorm_lt_of_mem_rootChartPart hL hu')
  have one : ∀ {g g' y : G}, y = 1 ∧ g = g' → g' = g * y := fun h => by rw [h.1, h.2, mul_one]
  have rev : ∀ {g g' : G} {a b : E}, g • a = x • g' • b → g' • b = x⁻¹ • g • a :=
    fun h => by rw [h, inv_smul_smul]
  refine disjoint_left.2 fun e he he' => ?_
  obtain ⟨e', he', hee⟩ := he'
  simp only [support, mem_union, mem_iUnion, mem_image] at he he'
  rcases he with (⟨g, k, u, hu, rfl⟩ | ⟨g, c, u, hu, rfl⟩) | ⟨g, u, hu, rfl⟩ <;>
    rcases he' with (⟨g', k', u', hu', rfl⟩ | ⟨g', c', u', hu', rfl⟩) | ⟨g', u', hu', rfl⟩
  · obtain ⟨h₁, h₂⟩ := squareNorm_lt_of_mem_capChartPart hL hu
    obtain ⟨h₁', h₂'⟩ := squareNorm_lt_of_mem_capChartPart hL hu'
    refine hx (eq_one_of_smul_eq hee.symm fun y hy => ?_)
    rcases A.eq_cap_cap y k k' u u' h₁ h₂ h₁' h₂' hy with ⟨hy1, rfl, rfl⟩ |
      ⟨x₀, y₀, b, hs, hnear, heq⟩ | ⟨-, -, z, hz, t, -, -, hu₁, hu₂, -⟩
    · exact one ⟨hy1, cap_cap_self hL hu hu'⟩
    · exact cap_cap_plumb hL hu hu' hs hnear heq
    · exact (depth_ne_zero_capChartPart hL hu hz hu₁ hu₂).elim
  · exact hx (eq_one_of_smul_eq hee.symm fun y hy => one (capChild _ _ y _ _ _ _ hu hu' hy))
  · exact hx (eq_one_of_smul_eq hee.symm fun y hy => absurd hy (capRoot _ _ y _ _ _ hu hu'))
  · exact hx (inv_eq_one.1 (eq_one_of_smul_eq (rev hee.symm) fun y hy =>
      one (capChild _ _ y _ _ _ _ hu' hu hy)))
  · refine hx (eq_one_of_smul_eq hee.symm fun y hy => ?_)
    obtain ⟨hy1, ⟨rfl, rfl⟩ | ⟨-, z, hz, t, -, -, hu₁, hu₂, -⟩⟩ := A.eq_child_child y c c' u u'
      (squareNorm_lt_of_mem_childChartPart hL hu) (squareNorm_lt_of_mem_childChartPart hL hu') hy
    · exact one ⟨hy1, child_child hL hu hu'⟩
    · exact (depth_ne_zero_childChartPart hL hu hz hu₁ hu₂).elim
  · exact hx (eq_one_of_smul_eq hee.symm fun y hy => one (childRoot _ _ y _ _ _ hu hu' hy))
  · exact hx (inv_eq_one.1 (eq_one_of_smul_eq (rev hee.symm) fun y hy =>
      absurd hy (capRoot _ _ y _ _ _ hu' hu)))
  · exact hx (inv_eq_one.1 (eq_one_of_smul_eq (rev hee.symm) fun y hy =>
      one (childRoot _ _ y _ _ _ hu' hu hy)))
  · refine hx (eq_one_of_smul_eq hee.symm fun y hy => ?_)
    obtain ⟨hy1, rfl⟩ := A.eq_root_root y u u' (squareNorm_lt_of_mem_rootChartPart hL hu)
      (squareNorm_lt_of_mem_rootChartPart hL hu') hy
    exact one ⟨hy1, root_root hL hu hu'⟩

end CopyLayout

end DiscEmbedding
