/-
Additivity of the index when a disk is spliced to a triangle at a vertex.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiscIndex
import Canon.Lemmas.FloerAnalysis.TRI.ShiftArcs
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex

/-!
# Disks spliced at the vertices of a triangle

Along a pinch of the disc by translations of varying length a Whitney disk and a Whitney triangle
are spliced at one of the three vertices.  Each arc between two vertices or nodes of the spliced
map is carried onto an edge of one of the two pieces, so the index of the splice is the sum of
the two indices.

## Main results

* `FloerAnalysis.Polygon.hasTriangleIndex_splice_incoming`: at the vertex `-i`.
* `FloerAnalysis.Polygon.hasTriangleIndex_splice_outgoing`: at the vertex `i`.
* `FloerAnalysis.Polygon.hasTriangleIndex_splice_side`: at the vertex `-1`.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov
open Complex Metric Set Filter
open HeegaardFloer.CurveFamily
open scoped Manifold Topology Real

theorem bigonTimes_lengths : ∀ i < 2, bigonTimes i ≤ bigonTimes (i + 1) ∧
    bigonTimes (i + 1) < bigonTimes i + 2 * π := fun i hi => ⟨bigonTimes_le i hi, by
  have := Real.pi_pos
  match i, hi with
  | 0, _ => simp only [bigonTimes]; linarith
  | 1, _ => simp only [bigonTimes]; linarith⟩

theorem triangleTimes_lengths : ∀ i < 3, triangleTimes i ≤ triangleTimes (i + 1) ∧
    triangleTimes (i + 1) < triangleTimes i + 2 * π := fun i hi => ⟨triangleTimes_le i hi, by
  have := Real.pi_pos
  match i, hi with
  | 0, _ => simp only [triangleTimes]; linarith
  | 1, _ => simp only [triangleTimes]; linarith
  | 2, _ => simp only [triangleTimes]; linarith⟩

/-- The arcs of the two halves of the circle on either side of a height. -/
theorem sin_arcs {α : ℝ} (hα : α ∈ Icc (-1 : ℝ) 1) :
    (∀ s ∈ Icc (-(π / 2)) (Real.arcsin α), Real.sin s ≤ α) ∧
      (∀ s ∈ Icc (Real.arcsin α) (π / 2), α ≤ Real.sin s) ∧
      (∀ s ∈ Icc (π / 2) (π - Real.arcsin α), α ≤ Real.sin s) ∧
      ∀ s ∈ Icc (π - Real.arcsin α) (3 * π / 2), Real.sin s ≤ α := by
  have he := Real.sin_arcsin hα.1 hα.2
  have hl := Real.neg_pi_div_two_le_arcsin α
  have hu := Real.arcsin_le_pi_div_two α
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact (Real.sin_le_sin_of_le_of_le_pi_div_two hs.1 hu hs.2).trans he.le
  · exact he.ge.trans (Real.sin_le_sin_of_le_of_le_pi_div_two hl hs.2 hs.1)
  · rw [← Real.sin_pi_sub s]
    exact he.ge.trans (Real.sin_le_sin_of_le_of_le_pi_div_two hl (by linarith [hs.1])
      (by linarith [hs.2]))
  · rw [← Real.sin_pi_sub s]
    exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.2]) hu
      (by linarith [hs.1])).trans he.le

theorem exp_pi_div_two : Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I := by
  apply Complex.ext <;> simp

theorem exp_neg_pi_div_two : Complex.exp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
  apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]

theorem exp_three_pi_div_two : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * I) = -I := by
  rw [show (3 * π / 2 : ℝ) = -(π / 2) + 2 * π by ring, exp_add_two_pi, exp_neg_pi_div_two]

/-- An arc may be read one turn earlier. -/
theorem CarriesArc.of_sub_two_pi {p : ShiftProfile} {s₀ s₁ r₀ r₁ : ℝ}
    (h : CarriesArc p (s₀ - 2 * π) (s₁ - 2 * π) r₀ r₁) : CarriesArc p s₀ s₁ r₀ r₁ := by
  have e : ∀ s : ℝ, Complex.exp (((s - 2 * π : ℝ) : ℂ) * I) = Complex.exp ((s : ℂ) * I) :=
    fun s => by rw [← exp_add_two_pi (s - 2 * π), sub_add_cancel]
  refine ⟨fun s hs => ?_, e s₀ ▸ h.2.1, e s₁ ▸ h.2.2⟩
  obtain ⟨r, hr, he⟩ := h.1 (s - 2 * π) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact ⟨r, hr, e s ▸ he⟩

/-- At and above the height a first length gives `i`. -/
theorem discShiftFun_exp_I {α s : ℝ} {f : ShiftProfile}
    (hf : ∀ t ∈ Icc α 1, f.toFun t = -1) (hs : α ≤ Real.sin s) :
    discShiftFun f 1 (Complex.exp (s * I)) = I :=
  discShiftFun_eq_I f (norm_exp_ofReal_mul_I s).le
    (hf _ ⟨(discHeight_exp s).symm ▸ hs, (discHeight_exp s).symm ▸ Real.sin_le_one s⟩)

/-- At and below the height a second length gives `-i`. -/
theorem discShiftFun_exp_neg_I {α s : ℝ} {g : ShiftProfile}
    (hg : ∀ t ∈ Icc (-1) α, g.toFun t = 1) (hs : Real.sin s ≤ α) :
    discShiftFun g 1 (Complex.exp (s * I)) = -I :=
  discShiftFun_eq_neg_I g (norm_exp_ofReal_mul_I s).le
    (hg _ ⟨(discHeight_exp s).symm ▸ Real.neg_one_le_sin s, (discHeight_exp s).symm ▸ hs⟩)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X] {q : (Fin d → S) → X}
  {a b c : Fin d → Circle → S} {x y v w : X} {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

include hq hfib in
omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- Both ends of a Whitney disk have a corner angle. -/
theorem exists_diskAngles (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) x y u₁) :
    ∃ Θx Θy : ℝ, IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx ∧
      IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) y Θy := by
  obtain ⟨hvert, hedge⟩ := isPolygonMap_of_isWhitneyDisk hu
  have hl : ∀ i < 2, bigonVertices x y i ∈
      torus.model q fun k => range (bigonFamilies a b i k) := fun i hi =>
    hvert i hi.le ▸ hedge i hi _ (left_mem_Icc.2 (bigonTimes_le i hi))
  have hr : ∀ i < 2, bigonVertices x y (i + 1) ∈
      torus.model q fun k => range (bigonFamilies a b i k) := fun i hi =>
    hvert (i + 1) hi ▸ hedge i hi _ (right_mem_Icc.2 (bigonTimes_le i hi))
  obtain ⟨Θx, hx, -, -⟩ := exists_cornerAngle_turn hq hfib ha hb (hl 0 (by omega))
    (hr 1 (by omega))
  obtain ⟨Θy, hy, -, -⟩ := exists_cornerAngle_turn hq hfib ha hb (hr 0 (by omega))
    (hl 1 (by omega))
  exact ⟨Θx, Θy, hx, hy⟩

include hq hfib hbij in
/-- A disk from `w` to `x` spliced at the vertex `-i` to a triangle adds its index. -/
theorem hasTriangleIndex_splice_incoming (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hu₁ : IsWhitneyDisk (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) w x u₁)
    (hu₂ : IsWhitneyTriangle (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v u₂)
    {μ₁ μ₂ : ℤ}
    (h₁ : HasMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) w x u₁ μ₁)
    (h₂ : HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      x y v u₂ μ₂)
    {α : ℝ} (hα : α ∈ Icc (-1 : ℝ) 0) {f g : ShiftProfile}
    (hf : ∀ t ∈ Icc α 1, f.toFun t = -1) (hg : ∀ t ∈ Icc (-1) α, g.toFun t = 1)
    (hg₀ : ∀ t ∈ Icc α 0, 0 ≤ g.toFun t) (hg₁ : ∀ t ∈ Icc (0 : ℝ) 1, g.toFun t ≤ 0)
    (h : u₁ (shiftPinch 1 1 1 α f g hf hg).node₁ = u₂ (shiftPinch 1 1 1 α f g hf hg).node₂) :
    HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      w y v ((shiftPinch 1 1 1 α f g hf hg).splice u₁ u₂ h) (μ₁ + μ₂) := by
  revert h
  rw [← Circle.exp_zero]
  intro h
  obtain ⟨Θx, Θy, Θv, hΘx, hΘy, hΘv, -⟩ := exists_triangleAngles hq hfib ha hb hc hu₂
  obtain ⟨Θw, -, hΘw, -⟩ := exists_diskAngles hq hfib ha hb hu₁
  obtain ⟨Ψ, δ₁, δ₂, hΨ, hμ₁, hμ₂, hA, hB⟩ := exists_shiftPinch_turns h bigonTimes_lengths
    triangleTimes_lengths
    (hasPolygonIndex_of_hasMaslovIndex hq hfib hbij ha hb hab hu₁ hΘw hΘx h₁)
    (hasPolygonIndex_of_hasTriangleIndex hq hfib hbij ha hb hc hab hbc hac hu₂ hΘx hΘy hΘv h₂)
  obtain ⟨s1, s2, s3, s4⟩ := sin_arcs (α := α) ⟨hα.1, by linarith [hα.2]⟩
  have he : Real.sin (Real.arcsin α) = α := Real.sin_arcsin hα.1 (by linarith [hα.2])
  have he' : Real.sin (π - Real.arcsin α) = α := (Real.sin_pi_sub _).trans he
  set β := Real.arcsin α with hβ
  have hβl : -(π / 2) ≤ β := Real.neg_pi_div_two_le_arcsin α
  have hβ0 : β ≤ 0 := Real.arcsin_nonpos.2 hα.2
  have hπ := Real.pi_pos
  have hg00 : g.toFun (Real.sin π) = 0 := by
    rw [Real.sin_pi]
    exact le_antisymm (hg₁ 0 ⟨le_rfl, zero_le_one⟩) (hg₀ 0 ⟨hα.2, le_rfl⟩)
  have hmark : |g.toFun (Real.sin π)| < 1 := by rw [hg00, abs_zero]; exact one_pos
  have A1 := hA 0 (by omega) (-(π / 2)) β hβl (by simpa using s1) (by
    simpa [bigonTimes] using carriesArc_right_whole le_rfl (by linarith : β ≤ π / 2)
      (by rw [exp_neg_pi_div_two]; exact discShiftFun_neg_I f)
      (discShiftFun_exp_I hf he.ge))
  have A2 := hB 0 (by omega) β (π / 2) (by linarith) (by simpa using s2) (by
    simpa [triangleTimes] using carriesArc_right_whole hβl le_rfl
      (discShiftFun_exp_neg_I hg he.le)
      (by rw [exp_pi_div_two]; exact discShiftFun_I g))
  have C1 := hB 1 (by omega) (π / 2) π (by linarith)
    (by simpa using fun s h1 h2 => s3 s ⟨h1, by linarith⟩) (by
    simpa [triangleTimes] using carriesArc_left_above le_rfl (by linarith)
      ⟨by linarith, by linarith⟩ (by rw [exp_pi_div_two]; exact discShiftFun_I g)
      (discShiftFun_exp_self hg00) hmark
      (fun t ht => by
        rw [hg00]
        rw [Real.sin_pi, Real.sin_pi_div_two] at ht
        exact hg₁ t ht))
  have B2 := hB 2 (by omega) π (π - β) (by linarith)
    (by simpa using fun s h1 h2 => s3 s ⟨by linarith, h2⟩) (by
    simpa [triangleTimes] using carriesArc_left_below (by linarith) (by linarith)
      ⟨by linarith, by linarith⟩ (discShiftFun_exp_self hg00)
      (discShiftFun_exp_neg_I hg he'.le) hmark
      (fun t ht => by
        rw [hg00]
        rw [Real.sin_pi, he'] at ht
        exact hg₀ t ht))
  have B1 := hA 1 (by omega) (π - β) (3 * π / 2) (by linarith) (by simpa using s4) (by
    simpa [bigonTimes] using carriesArc_left_whole (by linarith) le_rfl
      (discShiftFun_exp_I hf he'.ge)
      (by rw [exp_three_pi_div_two]; exact discShiftFun_neg_I f))
  refine hasTriangleIndex_of_hasPolygonIndex ha hb hc hΘw hΘy hΘv
    ⟨Ψ, fun i => match i with
      | 0 => δ₁ 0 + δ₂ 0
      | 1 => δ₂ 1
      | _ => δ₂ 2 + δ₁ 1, hΨ, fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, _ =>
      simp only [triangleTimes]
      exact A1.trans A2 hβl (by linarith) (isClosedEmbedding_torus hq hfib ha).injective
    | 1, _ => exact C1
    | 2, _ =>
      simp only [triangleTimes]
      exact B2.trans B1 (by linarith) (by linarith) (isClosedEmbedding_torus hq hfib hb).injective
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, bigonAngles, triangleAngles]
      at hμ₁ hμ₂ ⊢
    push_cast
    linarith

include hq hfib hbij in
/-- A disk from `v` to `w` spliced at the vertex `i` to a triangle adds its index. -/
theorem hasTriangleIndex_splice_outgoing (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hu₁ : IsWhitneyTriangle (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v u₁)
    (hu₂ : IsWhitneyDisk (torus.model q fun k => range (a k))
      (torus.model q fun k => range (c k)) v w u₂)
    {μ₁ μ₂ : ℤ}
    (h₁ : HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      x y v u₁ μ₁)
    (h₂ : HasMaslovIndex q (fun k => range (a k)) (fun k => range (c k)) v w u₂ μ₂)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) {f g : ShiftProfile}
    (hf : ∀ t ∈ Icc α 1, f.toFun t = -1) (hg : ∀ t ∈ Icc (-1) α, g.toFun t = 1)
    (hf₀ : ∀ t ∈ Icc (-1 : ℝ) 0, 0 ≤ f.toFun t) (hf₁ : ∀ t ∈ Icc (0 : ℝ) α, f.toFun t ≤ 0)
    (h : u₁ (shiftPinch 1 1 1 α f g hf hg).node₁ = u₂ (shiftPinch 1 1 1 α f g hf hg).node₂) :
    HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      x y w ((shiftPinch 1 1 1 α f g hf hg).splice u₁ u₂ h) (μ₁ + μ₂) := by
  revert h
  rw [← Circle.exp_zero]
  intro h
  obtain ⟨Θx, Θy, Θv, hΘx, hΘy, hΘv, -⟩ := exists_triangleAngles hq hfib ha hb hc hu₁
  obtain ⟨-, Θw, -, hΘw⟩ := exists_diskAngles hq hfib ha hc hu₂
  obtain ⟨Ψ, δ₁, δ₂, hΨ, hμ₁, hμ₂, hA, hB⟩ := exists_shiftPinch_turns h triangleTimes_lengths
    bigonTimes_lengths
    (hasPolygonIndex_of_hasTriangleIndex hq hfib hbij ha hb hc hab hbc hac hu₁ hΘx hΘy hΘv h₁)
    (hasPolygonIndex_of_hasMaslovIndex hq hfib hbij ha hc hac hu₂ hΘv hΘw h₂)
  obtain ⟨s1, s2, s3, s4⟩ := sin_arcs (α := α) ⟨by linarith [hα.1], hα.2⟩
  have he : Real.sin (Real.arcsin α) = α := Real.sin_arcsin (by linarith [hα.1]) hα.2
  have he' : Real.sin (π - Real.arcsin α) = α := (Real.sin_pi_sub _).trans he
  set β := Real.arcsin α with hβ
  have hβu : β ≤ π / 2 := Real.arcsin_le_pi_div_two α
  have hβ0 : 0 ≤ β := Real.arcsin_nonneg.2 hα.1
  have hπ := Real.pi_pos
  have hf00 : f.toFun (Real.sin π) = 0 := by
    rw [Real.sin_pi]
    exact le_antisymm (hf₁ 0 ⟨le_rfl, hα.1⟩) (hf₀ 0 ⟨by norm_num, le_rfl⟩)
  have hmark : |f.toFun (Real.sin π)| < 1 := by rw [hf00, abs_zero]; exact one_pos
  have A1 := hA 0 (by omega) (-(π / 2)) β (by linarith) (by simpa using s1) (by
    simpa [triangleTimes] using carriesArc_right_whole le_rfl hβu
      (by rw [exp_neg_pi_div_two]; exact discShiftFun_neg_I f)
      (discShiftFun_exp_I hf he.ge))
  have A2 := hB 0 (by omega) β (π / 2) hβu (by simpa using s2) (by
    simpa [bigonTimes] using carriesArc_right_whole (by linarith : -(π / 2) ≤ β) le_rfl
      (discShiftFun_exp_neg_I hg he.le)
      (by rw [exp_pi_div_two]; exact discShiftFun_I g))
  have C2 := hB 1 (by omega) (π / 2) (π - β) (by linarith) (by simpa using s3) (by
    simpa [bigonTimes] using carriesArc_left_whole le_rfl (by linarith : π - β ≤ 3 * π / 2)
      (by rw [exp_pi_div_two]; exact discShiftFun_I g)
      (discShiftFun_exp_neg_I hg he'.le))
  have C1 := hA 1 (by omega) (π - β) π (by linarith)
    (by simpa using fun s h1 h2 => s4 s ⟨h1, by linarith⟩) (by
    simpa [triangleTimes] using carriesArc_left_above (by linarith) (by linarith)
      ⟨by linarith, by linarith⟩ (discShiftFun_exp_I hf he'.ge)
      (discShiftFun_exp_self hf00) hmark
      (fun t ht => by
        rw [hf00]
        rw [Real.sin_pi, he'] at ht
        exact hf₁ t ht))
  have B1 := hA 2 (by omega) π (3 * π / 2) (by linarith)
    (by simpa using fun s h1 h2 => s4 s ⟨by linarith, h2⟩) (by
    simpa [triangleTimes] using carriesArc_left_below (by linarith) le_rfl
      ⟨by linarith, by linarith⟩ (discShiftFun_exp_self hf00)
      (by rw [exp_three_pi_div_two]; exact discShiftFun_neg_I f) hmark
      (fun t ht => by
        rw [hf00]
        rw [Real.sin_pi, show (3 * π / 2) = π / 2 + π by ring, Real.sin_add_pi,
          Real.sin_pi_div_two] at ht
        exact hf₀ t ht))
  refine hasTriangleIndex_of_hasPolygonIndex ha hb hc hΘx hΘy hΘw
    ⟨Ψ, fun i => match i with
      | 0 => δ₁ 0 + δ₂ 0
      | 1 => δ₂ 1 + δ₁ 1
      | _ => δ₁ 2, hΨ, fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, _ =>
      simp only [triangleTimes]
      exact A1.trans A2 (by linarith) hβu (isClosedEmbedding_torus hq hfib ha).injective
    | 1, _ =>
      simp only [triangleTimes]
      exact C2.trans C1 (by linarith) (by linarith) (isClosedEmbedding_torus hq hfib hc).injective
    | 2, _ => exact B1
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, bigonAngles, triangleAngles]
      at hμ₁ hμ₂ ⊢
    push_cast
    linarith

include hq hfib hbij in
/-- A disk from `w` to `y` spliced at the vertex `-1` to a triangle adds its index; the pinch is
read in the coordinate `i z`, in which this vertex is `-i`. -/
theorem hasTriangleIndex_splice_side (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hu₁ : IsWhitneyDisk (torus.model q fun k => range (b k))
      (torus.model q fun k => range (c k)) w y u₁)
    (hu₂ : IsWhitneyTriangle (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v u₂)
    {μ₁ μ₂ : ℤ}
    (h₁ : HasMaslovIndex q (fun k => range (b k)) (fun k => range (c k)) w y u₁ μ₁)
    (h₂ : HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      x y v u₂ μ₂)
    {α : ℝ} (hα : α ∈ Icc (-1 : ℝ) 0) {f g : ShiftProfile}
    (hf : ∀ t ∈ Icc α 1, f.toFun t = -1) (hg : ∀ t ∈ Icc (-1) α, g.toFun t = 1)
    (hg₀ : ∀ t ∈ Icc α 0, 0 ≤ g.toFun t) (hg₁ : ∀ t ∈ Icc (0 : ℝ) 1, g.toFun t ≤ 0)
    (h : u₁ (shiftPinch (Circle.exp (π / 2)) 1 (Circle.exp (-(π / 2))) α f g hf hg).node₁ =
      u₂ (shiftPinch (Circle.exp (π / 2)) 1 (Circle.exp (-(π / 2))) α f g hf hg).node₂) :
    HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      x w v
      ((shiftPinch (Circle.exp (π / 2)) 1 (Circle.exp (-(π / 2))) α f g hf hg).splice u₁ u₂ h)
      (μ₁ + μ₂) := by
  revert h
  rw [← Circle.exp_zero]
  intro h
  obtain ⟨Θx, Θy, Θv, hΘx, hΘy, hΘv, -⟩ := exists_triangleAngles hq hfib ha hb hc hu₂
  obtain ⟨Θw, -, hΘw, -⟩ := exists_diskAngles hq hfib hb hc hu₁
  obtain ⟨Ψ, δ₁, δ₂, hΨ, hμ₁, hμ₂, hA, hB⟩ := exists_shiftPinch_turns h bigonTimes_lengths
    triangleTimes_lengths
    (hasPolygonIndex_of_hasMaslovIndex hq hfib hbij hb hc hbc hu₁ hΘw hΘy h₁)
    (hasPolygonIndex_of_hasTriangleIndex hq hfib hbij ha hb hc hab hbc hac hu₂ hΘx hΘy hΘv h₂)
  obtain ⟨s1, s2, s3, s4⟩ := sin_arcs (α := α) ⟨hα.1, by linarith [hα.2]⟩
  have he : Real.sin (Real.arcsin α) = α := Real.sin_arcsin hα.1 (by linarith [hα.2])
  have he' : Real.sin (π - Real.arcsin α) = α := (Real.sin_pi_sub _).trans he
  set β := Real.arcsin α with hβ
  have hβl : -(π / 2) ≤ β := Real.neg_pi_div_two_le_arcsin α
  have hβ0 : β ≤ 0 := Real.arcsin_nonpos.2 hα.2
  have hπ := Real.pi_pos
  have hg0 : g.toFun 0 = 0 :=
    le_antisymm (hg₁ 0 ⟨le_rfl, zero_le_one⟩) (hg₀ 0 ⟨hα.2, le_rfl⟩)
  have hgπ : g.toFun (Real.sin π) = 0 := by rw [Real.sin_pi, hg0]
  have hgz : g.toFun (Real.sin 0) = 0 := by rw [Real.sin_zero, hg0]
  have hmark : |g.toFun (Real.sin π)| < 1 := by rw [hgπ, abs_zero]; exact one_pos
  have hmark' : |g.toFun (Real.sin 0)| < 1 := by rw [hgz, abs_zero]; exact one_pos
  -- the edge of `a` is the upper half of the circle
  have hup : ∀ s ∈ Icc 0 π, α ≤ Real.sin s := fun s hs =>
    hα.2.trans (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2)
  have A := hB 0 (by omega) (-(π / 2)) (π / 2) (by linarith)
    (by
      rw [show -(π / 2) + π / 2 = 0 by ring, show π / 2 + π / 2 = π by ring]
      exact hup) (by
    rw [show -(π / 2) + π / 2 = 0 by ring, show π / 2 + π / 2 = π by ring,
      show triangleTimes 0 - -(π / 2) = 0 by simp [triangleTimes],
      show triangleTimes (0 + 1) - -(π / 2) = π by simp only [triangleTimes]; ring]
    exact (carriesArc_right_above (by linarith) le_rfl ⟨by linarith, by linarith⟩
      (discShiftFun_exp_self hgz) (by rw [exp_pi_div_two]; exact discShiftFun_I g) hmark'
      (fun t ht => by
        rw [hgz]
        rw [Real.sin_zero, Real.sin_pi_div_two] at ht
        exact hg₁ t ht)).trans
      (carriesArc_left_above le_rfl (by linarith) ⟨by linarith, by linarith⟩
        (by rw [exp_pi_div_two]; exact discShiftFun_I g) (discShiftFun_exp_self hgπ) hmark
        (fun t ht => by
          rw [hgπ]
          rw [Real.sin_pi, Real.sin_pi_div_two] at ht
          exact hg₁ t ht)) (by linarith) (by linarith))
  -- the edge of `c`
  have C2 := hB 1 (by omega) (π / 2) (π / 2 - β) (by linarith)
    (by
      rw [show π / 2 + π / 2 = π by ring, show π / 2 - β + π / 2 = π - β by ring]
      exact fun s hs => s3 s ⟨by linarith [hs.1], hs.2⟩) (by
    rw [show π / 2 + π / 2 = π by ring, show π / 2 - β + π / 2 = π - β by ring,
      show triangleTimes 1 - -(π / 2) = π by simp only [triangleTimes]; ring,
      show triangleTimes (1 + 1) - -(π / 2) = 3 * π / 2 by simp only [triangleTimes]; ring]
    exact carriesArc_left_below (by linarith) (by linarith) ⟨by linarith, by linarith⟩
      (discShiftFun_exp_self hgπ) (discShiftFun_exp_neg_I hg he'.le) hmark
      (fun t ht => by
        rw [hgπ]
        rw [Real.sin_pi, he'] at ht
        exact hg₀ t ht))
  have C1 := hA 1 (by omega) (π / 2 - β) π (by linarith)
    (by
      rw [show π / 2 - β + π / 2 = π - β by ring, show π + π / 2 = 3 * π / 2 by ring]
      exact s4) (by
    rw [show π / 2 - β + π / 2 = π - β by ring, show π + π / 2 = 3 * π / 2 by ring,
      show bigonTimes 1 - 0 = π / 2 by simp [bigonTimes],
      show bigonTimes (1 + 1) - 0 = 3 * π / 2 by simp [bigonTimes]]
    exact carriesArc_left_whole (by linarith) le_rfl (discShiftFun_exp_I hf he'.ge)
      (by rw [exp_three_pi_div_two]; exact discShiftFun_neg_I f))
  -- the edge of `b`
  have B1 := hA 0 (by omega) π (β + 3 * π / 2) (by linarith)
    (by
      intro s hs
      rw [show Real.sin s = Real.sin (s - 2 * π) from (Real.sin_sub_two_pi s).symm]
      exact s1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by
    rw [show bigonTimes 0 - 0 = -(π / 2) by simp [bigonTimes],
      show bigonTimes (0 + 1) - 0 = π / 2 by simp [bigonTimes]]
    refine CarriesArc.of_sub_two_pi ?_
    rw [show π + π / 2 - 2 * π = -(π / 2) by ring,
      show β + 3 * π / 2 + π / 2 - 2 * π = β by ring]
    exact carriesArc_right_whole le_rfl (by linarith)
      (by rw [exp_neg_pi_div_two]; exact discShiftFun_neg_I f) (discShiftFun_exp_I hf he.ge))
  have B2 := hB 2 (by omega) (β + 3 * π / 2) (3 * π / 2) (by linarith)
    (by
      intro s hs
      rw [show Real.sin s = Real.sin (s - 2 * π) from (Real.sin_sub_two_pi s).symm]
      exact s2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by
    rw [show β + 3 * π / 2 + π / 2 = β + 2 * π by ring,
      show 3 * π / 2 + π / 2 = 0 + 2 * π by ring,
      show triangleTimes 2 - -(π / 2) = -(π / 2) + 2 * π by simp only [triangleTimes]; ring,
      show triangleTimes (2 + 1) - -(π / 2) = 0 + 2 * π by simp only [triangleTimes]; ring]
    exact (carriesArc_right_below hβl (by linarith) ⟨by linarith, by linarith⟩
      (discShiftFun_exp_neg_I hg he.le) (discShiftFun_exp_self hgz) hmark'
      (fun t ht => by
        rw [hgz]
        rw [Real.sin_zero, he] at ht
        exact hg₀ t ht)).add_two_pi)
  refine hasTriangleIndex_of_hasPolygonIndex ha hb hc hΘx hΘw hΘv
    ⟨Ψ, fun i => match i with
      | 0 => δ₂ 0
      | 1 => δ₂ 1 + δ₁ 1
      | _ => δ₁ 0 + δ₂ 2, hΨ, fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, _ => exact A
    | 1, _ =>
      simp only [triangleTimes]
      exact C2.trans C1 (by linarith) (by linarith) (isClosedEmbedding_torus hq hfib hc).injective
    | 2, _ =>
      simp only [triangleTimes]
      exact B1.trans B2 (by linarith) (by linarith) (isClosedEmbedding_torus hq hfib hb).injective
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, bigonAngles, triangleAngles]
      at hμ₁ hμ₂ ⊢
    push_cast
    linarith

end FloerAnalysis.Polygon
