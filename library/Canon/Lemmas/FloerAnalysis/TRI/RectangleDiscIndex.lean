/-
The index of a class of discs spliced at a vertex of a class of rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDiscs
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex

/-!
# The index of a disc at a vertex of a rectangle

A pinch at a vertex is the identity near the three other vertices and carries each of the two
adjacent edges onto one edge of the disc and one of the rectangle.  So the index of a rectangle
with a disc at any vertex is the sum of the two indices, which is what the ends of a space of
rectangles with a disc breaking off need (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.Polygon.hasRectangleIndex_splice_first`, `…_second`, `…_third`, `…_last`.
* `FloerAnalysis.Polygon.isRectangleClassIndex_spliceRectangleFirst`, `…Second`, `…Third`,
  `…Last`.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov
open Complex Metric Set Filter
open HeegaardFloer.CurveFamily
open scoped Manifold Topology Real ContDiff

/-- Where the length vanishes an arc is carried onto itself. -/
theorem carriesArc_self {p : ShiftProfile} {s₀ s₁ : ℝ} (h01 : s₀ ≤ s₁)
    (hp : ∀ s ∈ Icc s₀ s₁, p.toFun (Real.sin s) = 0) : CarriesArc p s₀ s₁ s₀ s₁ :=
  ⟨fun s hs => ⟨s, hs, discShiftFun_exp_self (hp s hs)⟩,
    discShiftFun_exp_self (hp _ (left_mem_Icc.2 h01)),
    discShiftFun_exp_self (hp _ (right_mem_Icc.2 h01))⟩

/-- With the complementary height the angle of a side vertex is `arcsin m - π / 2`. -/
theorem sin_arcsin_sub_pi_div_two {n m : ℝ} (hn : 0 ≤ n) (hnm : n ^ 2 + m ^ 2 = 1) :
    Real.sin (Real.arcsin m - π / 2) = -n := by
  rw [Real.sin_sub_pi_div_two, Real.cos_arcsin, show 1 - m ^ 2 = n ^ 2 by linarith,
    Real.sqrt_sq hn]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X] {q : (Fin d → S) → X}
  {a b c e : Fin d → Circle → S} {x x' y y' z z' v v' : X}
  {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))
  {α l m n : ℝ} {f g : ShiftProfile} {μ₁ μ₂ : ℤ}

include hq hfib hbij in
/-- A disc from `x` to `x'` spliced at the first vertex of a rectangle adds its index. -/
theorem hasRectangleIndex_splice_first (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b)
    (hu₁ : IsWhitneyDisk (torus.model q fun i => range (a i))
      (torus.model q fun i => range (b i)) x x' u₁)
    (h₁ : HasMaslovIndex q (fun i => range (a i)) (fun i => range (b i)) x x' u₁ μ₁)
    (h₂ : HasRectangleIndex q a b c e x' y z v l m u₂ μ₂)
    (N : IsIncomingNeck α f g) (hlm : -1 < l ∧ l < m ∧ m < 1)
    (hl : ∀ t ∈ Icc l 1, g.toFun t = 0)
    (h : u₁ (N.pinch 1 1).node₁ = u₂ (N.pinch 1 1).node₂) :
    HasRectangleIndex q a b c e x y z v l m ((N.pinch 1 1).splice u₁ u₂ h) (μ₁ + μ₂) := by
  revert h
  unfold IsIncomingNeck.pinch
  rw [← Circle.exp_zero]
  intro h
  obtain ⟨Θx', Θy, Θz, Θv, hΘx', hΘy, hΘz, hΘv, hP⟩ := h₂
  obtain ⟨Θx, -, hΘx, -⟩ := exists_diskAngles hq hfib ha hb hu₁
  obtain ⟨Ψ, δ₁, δ₂, hΨ, hμ₁, hμ₂, hA, hB⟩ := exists_shiftPinch_turns h bigonTimes_lengths
    (rectangleTimes_lengths hlm.2.1.le)
    (hasPolygonIndex_of_hasMaslovIndex hq hfib hbij ha hb hab hu₁ hΘx hΘx' h₁) hP
  obtain ⟨hα1, hα0⟩ := N.mem_Ioo
  have hαl := N.lt_of_eq_zero hl
  have hf := N.fst_eq
  have hg := N.snd_eq
  obtain ⟨s1, s2, s3, s4⟩ := sin_arcs (α := α) ⟨hα1.le, by linarith⟩
  have he₁ : Real.sin (Real.arcsin α) = α := Real.sin_arcsin hα1.le (by linarith)
  have he₁' : Real.sin (π - Real.arcsin α) = α := (Real.sin_pi_sub _).trans he₁
  have hβl' := Real.monotone_arcsin hαl.le
  have hlm' := Real.monotone_arcsin hlm.2.1.le
  have hmu := Real.arcsin_le_pi_div_two m
  set β := Real.arcsin α with hβ
  have hβl : -(π / 2) ≤ β := Real.neg_pi_div_two_le_arcsin α
  have hπ := Real.pi_pos
  have hl' : Real.sin (π - Real.arcsin l) = l := by
    rw [Real.sin_pi_sub, Real.sin_arcsin hlm.1.le (by linarith)]
  have hid : ∀ s ∈ Icc (π / 2) (π - Real.arcsin l), g.toFun (Real.sin s) = 0 := fun s hs =>
    hl _ (sin_mem_of_mem_left ⟨hlm.1.le, by linarith⟩ ⟨by norm_num, le_rfl⟩
      ⟨by rw [Real.arcsin_one]; linarith [hs.1], hs.2⟩)
  have hmark : |g.toFun (Real.sin (π - Real.arcsin l))| < 1 := by
    rw [hl', hl l ⟨le_rfl, by linarith⟩, abs_zero]
    exact one_pos
  have A1 := hA 0 (by omega) (-(π / 2)) β hβl (by simpa using s1) (by
    simpa [bigonTimes] using carriesArc_right_whole le_rfl (by linarith : β ≤ π / 2)
      (by rw [exp_neg_pi_div_two]; exact discShiftFun_neg_I f)
      (discShiftFun_exp_I hf he₁.ge))
  have A2 := hB 0 (by omega) β (π / 2) (by linarith) (by simpa using s2) (by
    simpa [rectangleTimes] using carriesArc_right_whole hβl le_rfl
      (discShiftFun_exp_neg_I hg he₁.le)
      (by rw [exp_pi_div_two]; exact discShiftFun_I g))
  have E := hB 1 (by omega) (π / 2) (π - Real.arcsin m) (by linarith)
    (by simpa using fun s h1 h2 => s3 s ⟨h1, by linarith⟩) (by
    simpa [rectangleTimes] using carriesArc_self (p := g) (s₀ := π / 2)
      (s₁ := π - Real.arcsin m) (by linarith) fun s hs => hid s ⟨hs.1, by linarith [hs.2]⟩)
  have C := hB 2 (by omega) (π - Real.arcsin m) (π - Real.arcsin l) (by linarith)
    (by simpa using fun s h1 h2 => s3 s ⟨by linarith, by linarith⟩) (by
    simpa [rectangleTimes] using carriesArc_self (p := g) (s₀ := π - Real.arcsin m)
      (s₁ := π - Real.arcsin l) (by linarith) fun s hs => hid s ⟨by linarith [hs.1], hs.2⟩)
  have B2 := hB 3 (by omega) (π - Real.arcsin l) (π - β) (by linarith)
    (by simpa using fun s h1 h2 => s3 s ⟨by linarith, h2⟩) (by
    simpa [rectangleTimes] using carriesArc_left_below (by linarith) (by linarith)
      ⟨by linarith, by linarith⟩ (discShiftFun_exp_self (hid _ ⟨by linarith, le_rfl⟩))
      (discShiftFun_exp_neg_I hg he₁'.le) hmark
      (fun t _ => by rw [hl', hl l ⟨le_rfl, by linarith⟩]; exact N.nonneg t))
  have B1 := hA 1 (by omega) (π - β) (3 * π / 2) (by linarith) (by simpa using s4) (by
    simpa [bigonTimes] using carriesArc_left_whole (by linarith) le_rfl
      (discShiftFun_exp_I hf he₁'.ge)
      (by rw [exp_three_pi_div_two]; exact discShiftFun_neg_I f))
  refine ⟨Θx, Θy, Θz, Θv, hΘx, hΘy, hΘz, hΘv, Ψ, fun i => match i with
    | 0 => δ₁ 0 + δ₂ 0
    | 1 => δ₂ 1
    | 2 => δ₂ 2
    | _ => δ₂ 3 + δ₁ 1, hΨ, fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, _ =>
      simp only [rectangleTimes]
      exact A1.trans A2 hβl (by linarith) (isClosedEmbedding_torus hq hfib ha).injective
    | 1, _ => exact E
    | 2, _ => exact C
    | 3, _ =>
      simp only [rectangleTimes]
      exact B2.trans B1 (by linarith) (by linarith) (isClosedEmbedding_torus hq hfib hb).injective
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, bigonAngles, rectangleAngles]
      at hμ₁ hμ₂ ⊢
    push_cast
    linarith

include hq hfib hbij in
/-- A disc from `v'` to `v` spliced at the last vertex of a rectangle adds its index. -/
theorem hasRectangleIndex_splice_last (ha : IsCurveFamily a) (he : IsCurveFamily e)
    (hae : Crosses a e)
    (h₁ : HasRectangleIndex q a b c e x y z v' l m u₁ μ₁)
    (hu₂ : IsWhitneyDisk (torus.model q fun i => range (a i))
      (torus.model q fun i => range (e i)) v' v u₂)
    (h₂ : HasMaslovIndex q (fun i => range (a i)) (fun i => range (e i)) v' v u₂ μ₂)
    (N : IsOutgoingNeck α f g) (hlm : -1 < l ∧ l < m ∧ m < 1)
    (hm : ∀ t ∈ Icc (-1) m, f.toFun t = 0)
    (h : u₁ N.pinch.node₁ = u₂ N.pinch.node₂) :
    HasRectangleIndex q a b c e x y z v l m (N.pinch.splice u₁ u₂ h) (μ₁ + μ₂) := by
  revert h
  unfold IsOutgoingNeck.pinch
  rw [← Circle.exp_zero]
  intro h
  obtain ⟨Θx, Θy, Θz, Θv', hΘx, hΘy, hΘz, hΘv', hP⟩ := h₁
  obtain ⟨-, Θv, -, hΘv⟩ := exists_diskAngles hq hfib ha he hu₂
  obtain ⟨Ψ, δ₁, δ₂, hΨ, hμ₁, hμ₂, hA, hB⟩ := exists_shiftPinch_turns h
    (rectangleTimes_lengths hlm.2.1.le) bigonTimes_lengths hP
    (hasPolygonIndex_of_hasMaslovIndex hq hfib hbij ha he hae hu₂ hΘv' hΘv h₂)
  obtain ⟨hα0, hα1⟩ := N.mem_Ioo
  have hmα := N.lt_of_eq_zero hm
  have hf := N.fst_eq
  have hg := N.snd_eq
  obtain ⟨s1, s2, s3, s4⟩ := sin_arcs (α := α) ⟨by linarith, hα1.le⟩
  have he₁ : Real.sin (Real.arcsin α) = α := Real.sin_arcsin (by linarith) hα1.le
  have he₁' : Real.sin (π - Real.arcsin α) = α := (Real.sin_pi_sub _).trans he₁
  have hmβ := Real.monotone_arcsin hmα.le
  have hlm' := Real.monotone_arcsin hlm.2.1.le
  have hll := Real.neg_pi_div_two_le_arcsin l
  set β := Real.arcsin α with hβ
  have hβu : β ≤ π / 2 := Real.arcsin_le_pi_div_two α
  have hπ := Real.pi_pos
  have hm' : Real.sin (π - Real.arcsin m) = m := by
    rw [Real.sin_pi_sub, Real.sin_arcsin (by linarith) hlm.2.2.le]
  have hid : ∀ s ∈ Icc (π - Real.arcsin m) (3 * π / 2), f.toFun (Real.sin s) = 0 := fun s hs =>
    hm _ (sin_mem_of_mem_left ⟨le_rfl, by norm_num⟩ ⟨by linarith, hlm.2.2.le⟩
      ⟨hs.1, by rw [Real.arcsin_neg_one]; linarith [hs.2]⟩)
  have hmark : |f.toFun (Real.sin (π - Real.arcsin m))| < 1 := by
    rw [hm', hm m ⟨by linarith, le_rfl⟩, abs_zero]
    exact one_pos
  have A1 := hA 0 (by omega) (-(π / 2)) β (by linarith) (by simpa using s1) (by
    simpa [rectangleTimes] using carriesArc_right_whole le_rfl hβu
      (by rw [exp_neg_pi_div_two]; exact discShiftFun_neg_I f)
      (discShiftFun_exp_I hf he₁.ge))
  have A2 := hB 0 (by omega) β (π / 2) hβu (by simpa using s2) (by
    simpa [bigonTimes] using carriesArc_right_whole (by linarith : -(π / 2) ≤ β) le_rfl
      (discShiftFun_exp_neg_I hg he₁.le)
      (by rw [exp_pi_div_two]; exact discShiftFun_I g))
  have E2 := hB 1 (by omega) (π / 2) (π - β) (by linarith) (by simpa using s3) (by
    simpa [bigonTimes] using carriesArc_left_whole le_rfl (by linarith : π - β ≤ 3 * π / 2)
      (by rw [exp_pi_div_two]; exact discShiftFun_I g)
      (discShiftFun_exp_neg_I hg he₁'.le))
  have E1 := hA 1 (by omega) (π - β) (π - Real.arcsin m) (by linarith)
    (by simpa using fun s h1 h2 => s4 s ⟨h1, by linarith⟩) (by
    simpa [rectangleTimes] using carriesArc_left_above (by linarith) (by linarith)
      ⟨by linarith, by linarith⟩ (discShiftFun_exp_I hf he₁'.ge)
      (discShiftFun_exp_self (hid _ ⟨le_rfl, by linarith⟩)) hmark
      (fun t _ => by rw [hm', hm m ⟨by linarith, le_rfl⟩]; exact N.nonpos t))
  have C := hA 2 (by omega) (π - Real.arcsin m) (π - Real.arcsin l) (by linarith)
    (by simpa using fun s h1 h2 => s4 s ⟨by linarith, by linarith⟩) (by
    simpa [rectangleTimes] using carriesArc_self (p := f) (s₀ := π - Real.arcsin m)
      (s₁ := π - Real.arcsin l) (by linarith) fun s hs => hid s ⟨hs.1, by linarith [hs.2]⟩)
  have B := hA 3 (by omega) (π - Real.arcsin l) (3 * π / 2) (by linarith)
    (by simpa using fun s h1 h2 => s4 s ⟨by linarith, h2⟩) (by
    simpa [rectangleTimes] using carriesArc_self (p := f) (s₀ := π - Real.arcsin l)
      (s₁ := 3 * π / 2) (by linarith) fun s hs => hid s ⟨by linarith [hs.1], hs.2⟩)
  refine ⟨Θx, Θy, Θz, Θv, hΘx, hΘy, hΘz, hΘv, Ψ, fun i => match i with
    | 0 => δ₁ 0 + δ₂ 0
    | 1 => δ₂ 1 + δ₁ 1
    | 2 => δ₁ 2
    | _ => δ₁ 3, hΨ, fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, _ =>
      simp only [rectangleTimes]
      exact A1.trans A2 (by linarith) hβu (isClosedEmbedding_torus hq hfib ha).injective
    | 1, _ =>
      simp only [rectangleTimes]
      exact E2.trans E1 (by linarith) (by linarith) (isClosedEmbedding_torus hq hfib he).injective
    | 2, _ => exact C
    | 3, _ => exact B
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, bigonAngles, rectangleAngles]
      at hμ₁ hμ₂ ⊢
    push_cast
    linarith

include hq hfib hbij in
/-- A disc from `y` to `y'` spliced at the second vertex of a rectangle adds its index. -/
theorem hasRectangleIndex_splice_second (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hbc : Crosses b c)
    (hu₁ : IsWhitneyDisk (torus.model q fun i => range (b i))
      (torus.model q fun i => range (c i)) y y' u₁)
    (h₁ : HasMaslovIndex q (fun i => range (b i)) (fun i => range (c i)) y y' u₁ μ₁)
    (h₂ : HasRectangleIndex q a b c e x y' z v 0 m u₂ μ₂)
    (N : IsIncomingNeck α f g) (hn : n ∈ Ioo (0 : ℝ) 1) (hm : m ∈ Ioo (0 : ℝ) 1)
    (hnm : n ^ 2 + m ^ 2 = 1) (hz : ∀ t ∈ Icc (-n) 1, g.toFun t = 0)
    (h : u₁ (N.pinch circleI circleNegI).node₁ = u₂ (N.pinch circleI circleNegI).node₂) :
    HasRectangleIndex q a b c e x y z v 0 m ((N.pinch circleI circleNegI).splice u₁ u₂ h)
      (μ₁ + μ₂) := by
  revert h
  unfold IsIncomingNeck.pinch
  rw [circleI_eq_exp, circleNegI_eq_exp, ← Circle.exp_zero]
  intro h
  obtain ⟨Θx, Θy', Θz, Θv, hΘx, hΘy', hΘz, hΘv, hP⟩ := h₂
  obtain ⟨Θy, -, hΘy, -⟩ := exists_diskAngles hq hfib hb hc hu₁
  obtain ⟨Ψ, δ₁, δ₂, hΨ, hμ₁, hμ₂, hA, hB⟩ := exists_shiftPinch_turns h bigonTimes_lengths
    (rectangleTimes_lengths hm.1.le)
    (hasPolygonIndex_of_hasMaslovIndex hq hfib hbij hb hc hbc hu₁ hΘy hΘy' h₁) hP
  obtain ⟨hα1, hα0⟩ := N.mem_Ioo
  have hαn := N.lt_of_eq_zero hz
  have hf := N.fst_eq
  have hg := N.snd_eq
  obtain ⟨s1, s2, s3, s4⟩ := sin_arcs (α := α) ⟨hα1.le, by linarith⟩
  have he₁ : Real.sin (Real.arcsin α) = α := Real.sin_arcsin hα1.le (by linarith)
  have he₁' : Real.sin (π - Real.arcsin α) = α := (Real.sin_pi_sub _).trans he₁
  have hsm := sin_arcsin_sub_pi_div_two hn.1.le hnm
  have hm0 : 0 ≤ Real.arcsin m := Real.arcsin_nonneg.2 hm.1.le
  have hmu := Real.arcsin_le_pi_div_two m
  have hπ := Real.pi_pos
  have hβm : Real.arcsin α ≤ Real.arcsin m - π / 2 := by
    rw [← Real.arcsin_sin (x := Real.arcsin m - π / 2) (by linarith) (by linarith), hsm]
    exact Real.monotone_arcsin hαn.le
  set β := Real.arcsin α with hβ
  have hβl : -(π / 2) ≤ β := Real.neg_pi_div_two_le_arcsin α
  set τ := π - Real.arcsin m with hτ
  have hsτ : Real.sin (τ + π / 2) = -n := by
    rw [show τ + π / 2 = π - (Real.arcsin m - π / 2) by rw [hτ]; ring, Real.sin_pi_sub, hsm]
  have hid : ∀ s ∈ Icc 0 (τ + π / 2), g.toFun (Real.sin s) = 0 := fun s hs => by
    refine hz _ ⟨?_, Real.sin_le_one s⟩
    rcases le_total s π with h' | h'
    · exact le_trans (by linarith [hn.1]) (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 h')
    · rw [← hsτ, ← Real.sin_pi_sub (τ + π / 2), ← Real.sin_pi_sub s]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hs.2])
  have hgτ : g.toFun (Real.sin (τ + π / 2)) = 0 := hid _ ⟨by linarith, le_rfl⟩
  have hgz : g.toFun (Real.sin 0) = 0 := hid 0 ⟨le_rfl, by linarith⟩
  have hmark : |g.toFun (Real.sin (τ + π / 2))| < 1 := by rw [hgτ, abs_zero]; exact one_pos
  have hmark' : |g.toFun (Real.sin 0)| < 1 := by rw [hgz, abs_zero]; exact one_pos
  have hup : ∀ s ∈ Icc 0 (τ + π / 2), α ≤ Real.sin s := fun s hs => by
    rcases le_total s (π / 2) with h' | h'
    · exact s2 s ⟨by linarith [hs.1], h'⟩
    · exact s3 s ⟨h', by linarith [hs.2]⟩
  have A := hB 0 (by omega) (-(π / 2)) (π / 2) (by linarith)
    (fun s hs => hup s ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by
    rw [show -(π / 2) + π / 2 = 0 by ring, show π / 2 + π / 2 = π by ring,
      show rectangleTimes 0 m 0 - -(π / 2) = 0 by simp [rectangleTimes],
      show rectangleTimes 0 m (0 + 1) - -(π / 2) = π by simp only [rectangleTimes]; ring]
    exact carriesArc_self hπ.le fun s hs => hid s ⟨hs.1, by linarith [hs.2]⟩)
  have E := hB 1 (by omega) (π / 2) τ (by linarith)
    (fun s hs => hup s ⟨by linarith [hs.1], hs.2⟩) (by
    rw [show π / 2 + π / 2 = π by ring,
      show rectangleTimes 0 m 1 - -(π / 2) = π by simp only [rectangleTimes]; ring,
      show rectangleTimes 0 m (1 + 1) - -(π / 2) = τ + π / 2 by
        simp only [rectangleTimes]; rw [hτ]; ring]
    exact carriesArc_self (by linarith) fun s hs => hid s ⟨by linarith [hs.1], hs.2⟩)
  have C2 := hB 2 (by omega) τ (π / 2 - β) (by linarith)
    (by
      rw [show π / 2 - β + π / 2 = π - β by ring]
      exact fun s hs => s3 s ⟨by linarith [hs.1], hs.2⟩) (by
    rw [show π / 2 - β + π / 2 = π - β by ring,
      show rectangleTimes 0 m 2 - -(π / 2) = τ + π / 2 by
        simp only [rectangleTimes]; rw [hτ]; ring,
      show rectangleTimes 0 m (2 + 1) - -(π / 2) = 3 * π / 2 by
        simp only [rectangleTimes, Real.arcsin_zero]; ring]
    exact carriesArc_left_below (by linarith) (by linarith) ⟨by linarith, by linarith⟩
      (discShiftFun_exp_self hgτ) (discShiftFun_exp_neg_I hg he₁'.le) hmark
      (fun t _ => by rw [hgτ]; exact N.nonneg t))
  have C1 := hA 1 (by omega) (π / 2 - β) π (by linarith)
    (by
      rw [show π / 2 - β + π / 2 = π - β by ring, show π + π / 2 = 3 * π / 2 by ring]
      exact s4) (by
    rw [show π / 2 - β + π / 2 = π - β by ring, show π + π / 2 = 3 * π / 2 by ring,
      show bigonTimes 1 - 0 = π / 2 by simp [bigonTimes],
      show bigonTimes (1 + 1) - 0 = 3 * π / 2 by simp [bigonTimes]]
    exact carriesArc_left_whole (by linarith) le_rfl (discShiftFun_exp_I hf he₁'.ge)
      (by rw [exp_three_pi_div_two]; exact discShiftFun_neg_I f))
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
      (by rw [exp_neg_pi_div_two]; exact discShiftFun_neg_I f) (discShiftFun_exp_I hf he₁.ge))
  have B2 := hB 3 (by omega) (β + 3 * π / 2) (3 * π / 2) (by linarith)
    (by
      intro s hs
      rw [show Real.sin s = Real.sin (s - 2 * π) from (Real.sin_sub_two_pi s).symm]
      exact s2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by
    rw [show β + 3 * π / 2 + π / 2 = β + 2 * π by ring,
      show 3 * π / 2 + π / 2 = 0 + 2 * π by ring,
      show rectangleTimes 0 m 3 - -(π / 2) = -(π / 2) + 2 * π by
        simp only [rectangleTimes, Real.arcsin_zero]; ring,
      show rectangleTimes 0 m (3 + 1) - -(π / 2) = 0 + 2 * π by
        simp only [rectangleTimes]; ring]
    exact (carriesArc_right_below hβl (by linarith) ⟨by linarith, by linarith⟩
      (discShiftFun_exp_neg_I hg he₁.le) (discShiftFun_exp_self hgz) hmark'
      (fun t _ => by rw [hgz]; exact N.nonneg t)).add_two_pi)
  refine ⟨Θx, Θy, Θz, Θv, hΘx, hΘy, hΘz, hΘv, Ψ, fun i => match i with
    | 0 => δ₂ 0
    | 1 => δ₂ 1
    | 2 => δ₂ 2 + δ₁ 1
    | _ => δ₁ 0 + δ₂ 3, hΨ, fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, _ => exact A
    | 1, _ => exact E
    | 2, _ =>
      simp only [rectangleTimes, Real.arcsin_zero, sub_zero]
      exact C2.trans C1 (by linarith) (by linarith) (isClosedEmbedding_torus hq hfib hc).injective
    | 3, _ =>
      simp only [rectangleTimes, Real.arcsin_zero, sub_zero]
      exact B1.trans B2 (by linarith) (by linarith) (isClosedEmbedding_torus hq hfib hb).injective
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, bigonAngles, rectangleAngles]
      at hμ₁ hμ₂ ⊢
    push_cast
    linarith

include hq hfib hbij in
/-- A disc from `z` to `z'` spliced at the third vertex of a rectangle adds its index. -/
theorem hasRectangleIndex_splice_third (hc : IsCurveFamily c) (he : IsCurveFamily e)
    (hce : Crosses c e)
    (hu₁ : IsWhitneyDisk (torus.model q fun i => range (c i))
      (torus.model q fun i => range (e i)) z z' u₁)
    (h₁ : HasMaslovIndex q (fun i => range (c i)) (fun i => range (e i)) z z' u₁ μ₁)
    (h₂ : HasRectangleIndex q a b c e x y z' v (-m) 0 u₂ μ₂)
    (N : IsIncomingNeck α f g) (hn : n ∈ Ioo (0 : ℝ) 1) (hm : m ∈ Ioo (0 : ℝ) 1)
    (hnm : n ^ 2 + m ^ 2 = 1) (hz : ∀ t ∈ Icc (-n) 1, g.toFun t = 0)
    (h : u₁ (N.pinch circleI circleNegI).node₁ = u₂ (N.pinch circleI circleNegI).node₂) :
    HasRectangleIndex q a b c e x y z v (-m) 0 ((N.pinch circleI circleNegI).splice u₁ u₂ h)
      (μ₁ + μ₂) := by
  revert h
  unfold IsIncomingNeck.pinch
  rw [circleI_eq_exp, circleNegI_eq_exp, ← Circle.exp_zero]
  intro h
  obtain ⟨Θx, Θy, Θz', Θv, hΘx, hΘy, hΘz', hΘv, hP⟩ := h₂
  obtain ⟨Θz, -, hΘz, -⟩ := exists_diskAngles hq hfib hc he hu₁
  obtain ⟨Ψ, δ₁, δ₂, hΨ, hμ₁, hμ₂, hA, hB⟩ := exists_shiftPinch_turns h bigonTimes_lengths
    (rectangleTimes_lengths (neg_nonpos.2 hm.1.le))
    (hasPolygonIndex_of_hasMaslovIndex hq hfib hbij hc he hce hu₁ hΘz hΘz' h₁) hP
  obtain ⟨hα1, hα0⟩ := N.mem_Ioo
  have hαn := N.lt_of_eq_zero hz
  have hf := N.fst_eq
  have hg := N.snd_eq
  obtain ⟨s1, s2, s3, s4⟩ := sin_arcs (α := α) ⟨hα1.le, by linarith⟩
  have he₁ : Real.sin (Real.arcsin α) = α := Real.sin_arcsin hα1.le (by linarith)
  have he₁' : Real.sin (π - Real.arcsin α) = α := (Real.sin_pi_sub _).trans he₁
  have hsm := sin_arcsin_sub_pi_div_two hn.1.le hnm
  have hm0 : 0 ≤ Real.arcsin m := Real.arcsin_nonneg.2 hm.1.le
  have hmu := Real.arcsin_le_pi_div_two m
  have hπ := Real.pi_pos
  have hβm : Real.arcsin α ≤ Real.arcsin m - π / 2 := by
    rw [← Real.arcsin_sin (x := Real.arcsin m - π / 2) (by linarith) (by linarith), hsm]
    exact Real.monotone_arcsin hαn.le
  set β := Real.arcsin α with hβ
  have hβl : -(π / 2) ≤ β := Real.neg_pi_div_two_le_arcsin α
  set σ := Real.arcsin m - π / 2 with hσ
  have hid : ∀ s ∈ Icc σ π, g.toFun (Real.sin s) = 0 := fun s hs => by
    refine hz _ ⟨?_, Real.sin_le_one s⟩
    rcases le_total 0 s with h' | h'
    · exact le_trans (by linarith [hn.1]) (Real.sin_nonneg_of_nonneg_of_le_pi h' hs.2)
    · rw [← hsm]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hs.1
  have hgπ : g.toFun (Real.sin π) = 0 := hid π ⟨by linarith, le_rfl⟩
  have hgσ : g.toFun (Real.sin σ) = 0 := hid σ ⟨le_rfl, by linarith⟩
  have hmark : |g.toFun (Real.sin π)| < 1 := by rw [hgπ, abs_zero]; exact one_pos
  have hmark' : |g.toFun (Real.sin σ)| < 1 := by rw [hgσ, abs_zero]; exact one_pos
  have A := hB 0 (by omega) (-(π / 2)) (π / 2) (by linarith)
    (by
      rw [show -(π / 2) + π / 2 = 0 by ring, show π / 2 + π / 2 = π by ring]
      exact fun s hs => hα0.le.trans (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2)) (by
    rw [show -(π / 2) + π / 2 = 0 by ring, show π / 2 + π / 2 = π by ring,
      show rectangleTimes (-m) 0 0 - -(π / 2) = 0 by simp [rectangleTimes],
      show rectangleTimes (-m) 0 (0 + 1) - -(π / 2) = π by simp only [rectangleTimes]; ring]
    exact carriesArc_self hπ.le fun s hs => hid s ⟨by linarith [hs.1], hs.2⟩)
  have E2 := hB 1 (by omega) (π / 2) (π / 2 - β) (by linarith)
    (by
      rw [show π / 2 + π / 2 = π by ring, show π / 2 - β + π / 2 = π - β by ring]
      exact fun s hs => s3 s ⟨by linarith [hs.1], hs.2⟩) (by
    rw [show π / 2 + π / 2 = π by ring, show π / 2 - β + π / 2 = π - β by ring,
      show rectangleTimes (-m) 0 1 - -(π / 2) = π by simp only [rectangleTimes]; ring,
      show rectangleTimes (-m) 0 (1 + 1) - -(π / 2) = 3 * π / 2 by
        simp only [rectangleTimes, Real.arcsin_zero]; ring]
    exact carriesArc_left_below (by linarith) (by linarith) ⟨by linarith, by linarith⟩
      (discShiftFun_exp_self hgπ) (discShiftFun_exp_neg_I hg he₁'.le) hmark
      (fun t _ => by rw [hgπ]; exact N.nonneg t))
  have E1 := hA 1 (by omega) (π / 2 - β) π (by linarith)
    (by
      rw [show π / 2 - β + π / 2 = π - β by ring, show π + π / 2 = 3 * π / 2 by ring]
      exact s4) (by
    rw [show π / 2 - β + π / 2 = π - β by ring, show π + π / 2 = 3 * π / 2 by ring,
      show bigonTimes 1 - 0 = π / 2 by simp [bigonTimes],
      show bigonTimes (1 + 1) - 0 = 3 * π / 2 by simp [bigonTimes]]
    exact carriesArc_left_whole (by linarith) le_rfl (discShiftFun_exp_I hf he₁'.ge)
      (by rw [exp_three_pi_div_two]; exact discShiftFun_neg_I f))
  have C1 := hA 0 (by omega) π (β + 3 * π / 2) (by linarith)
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
      (by rw [exp_neg_pi_div_two]; exact discShiftFun_neg_I f) (discShiftFun_exp_I hf he₁.ge))
  have C2 := hB 2 (by omega) (β + 3 * π / 2) (π + Real.arcsin m) (by linarith)
    (by
      intro s hs
      rw [show Real.sin s = Real.sin (s - 2 * π) from (Real.sin_sub_two_pi s).symm]
      exact s2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by
    rw [show β + 3 * π / 2 + π / 2 = β + 2 * π by ring,
      show π + Real.arcsin m + π / 2 = σ + 2 * π by rw [hσ]; ring,
      show rectangleTimes (-m) 0 2 - -(π / 2) = -(π / 2) + 2 * π by
        simp only [rectangleTimes, Real.arcsin_zero]; ring,
      show rectangleTimes (-m) 0 (2 + 1) - -(π / 2) = σ + 2 * π by
        simp only [rectangleTimes, Real.arcsin_neg]; rw [hσ]; ring]
    exact (carriesArc_right_below hβl (by linarith) ⟨by linarith, by linarith⟩
      (discShiftFun_exp_neg_I hg he₁.le) (discShiftFun_exp_self hgσ) hmark'
      (fun t _ => by rw [hgσ]; exact N.nonneg t)).add_two_pi)
  have B := hB 3 (by omega) (π + Real.arcsin m) (3 * π / 2) (by linarith)
    (by
      intro s hs
      rw [show Real.sin s = Real.sin (s - 2 * π) from (Real.sin_sub_two_pi s).symm]
      exact s2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by
    rw [show π + Real.arcsin m + π / 2 = σ + 2 * π by rw [hσ]; ring,
      show 3 * π / 2 + π / 2 = 0 + 2 * π by ring,
      show rectangleTimes (-m) 0 3 - -(π / 2) = σ + 2 * π by
        simp only [rectangleTimes, Real.arcsin_neg]; rw [hσ]; ring,
      show rectangleTimes (-m) 0 (3 + 1) - -(π / 2) = 0 + 2 * π by
        simp only [rectangleTimes]; ring]
    exact (carriesArc_self (by linarith : σ ≤ 0) fun s hs =>
      hid s ⟨hs.1, by linarith [hs.2]⟩).add_two_pi)
  refine ⟨Θx, Θy, Θz, Θv, hΘx, hΘy, hΘz, hΘv, Ψ, fun i => match i with
    | 0 => δ₂ 0
    | 1 => δ₂ 1 + δ₁ 1
    | 2 => δ₁ 0 + δ₂ 2
    | _ => δ₂ 3, hΨ, fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, _ => exact A
    | 1, _ =>
      simp only [rectangleTimes, Real.arcsin_zero, sub_zero]
      exact E2.trans E1 (by linarith) (by linarith) (isClosedEmbedding_torus hq hfib he).injective
    | 2, _ =>
      simp only [rectangleTimes, Real.arcsin_zero, Real.arcsin_neg, sub_zero, sub_neg_eq_add]
      exact C1.trans C2 (by linarith) (by linarith) (isClosedEmbedding_torus hq hfib hc).injective
    | 3, _ =>
      simp only [rectangleTimes, Real.arcsin_neg, sub_neg_eq_add]
      exact B
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, bigonAngles, rectangleAngles]
      at hμ₁ hμ₂ ⊢
    push_cast
    linarith

section Classes

variable [Nonempty S] {x x' y y' z z' v v' : SymmetricProductSpace S d} {μ ν : ℤ}

/-- The index of a class is that of a representative at any heights. -/
theorem IsRectangleClassIndex.exists_at {ψ : RectangleClass (torus fun i => range (a i))
      (torus fun i => range (b i)) (torus fun i => range (c i)) (torus fun i => range (e i))
      x y z v} (hψ : IsRectangleClassIndex a b c e ψ μ) (h : -1 < l ∧ l < m ∧ m < 1) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (hu : BoundaryIn (rectangleBoundary l m (torus fun i => range (a i))
        (torus fun i => range (b i)) (torus fun i => range (c i)) (torus fun i => range (e i))
        x y z v) u),
      rectangleClassAt h u hu = ψ ∧
        HasRectangleIndex SymmetricProductSpace.mk a b c e x y z v l m u μ := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨u, hu, rfl, hμ⟩ := hψ
  have hp := (exists_isRectangleMap h standardHeights).choose_spec
  exact ⟨_, hp.boundaryIn_comp hu,
    (rectangleClassAt_comp h standardHeights hp hu).trans (rectangleClassAt_standard hu),
    hμ.comp hp h standardHeights⟩

/-- The index adds when a class of discs is spliced at the first vertex of a rectangle. -/
theorem isRectangleClassIndex_spliceRectangleFirst (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b)
    {φ : WhitneyClass (torus fun i => range (a i)) (torus fun i => range (b i)) x x'}
    {R : RectangleClass (torus fun i => range (a i)) (torus fun i => range (b i))
      (torus fun i => range (c i)) (torus fun i => range (e i)) x' y z v}
    (hφ : IsMaslovIndex (fun i => range (a i)) (fun i => range (b i)) φ μ)
    (hR : IsRectangleClassIndex a b c e R ν) :
    IsRectangleClassIndex a b c e (spliceRectangleFirst φ R) (μ + ν) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨w₁, k₁, rfl, e₁⟩ := hφ
  obtain ⟨w₂, k₂, rfl, e₂⟩ := hR.exists_at standardHeights
  have hz : ∀ t ∈ Icc (-1 / 2 : ℝ) 1,
      (ShiftProfile.rampUp (-3 / 4) (-1 / 2) (by norm_num) (by norm_num)).toFun t = 0 :=
    fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 ht.1
  refine Eq.subst (motive := fun ψ => IsRectangleClassIndex a b c e ψ (μ + ν))
    (spliceRectangleFirst_eq isIncomingNeck_rectangle standardHeights hz k₁ k₂).symm ?_
  exact isRectangleClassIndex_rectangleClassAt standardHeights _
    (hasRectangleIndex_splice_first SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff
      (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
      ha hb hab k₁ e₁ e₂ isIncomingNeck_rectangle standardHeights hz _)

/-- The index adds when a class of discs is spliced at the last vertex of a rectangle. -/
theorem isRectangleClassIndex_spliceRectangleLast (ha : IsCurveFamily a) (he : IsCurveFamily e)
    (hae : Crosses a e)
    {R : RectangleClass (torus fun i => range (a i)) (torus fun i => range (b i))
      (torus fun i => range (c i)) (torus fun i => range (e i)) x y z v'}
    {φ : WhitneyClass (torus fun i => range (a i)) (torus fun i => range (e i)) v' v}
    (hR : IsRectangleClassIndex a b c e R μ)
    (hφ : IsMaslovIndex (fun i => range (a i)) (fun i => range (e i)) φ ν) :
    IsRectangleClassIndex a b c e (spliceRectangleLast R φ) (μ + ν) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨w₂, k₂, rfl, e₂⟩ := hφ
  obtain ⟨w₁, k₁, rfl, e₁⟩ := hR.exists_at standardHeights
  have hz : ∀ t ∈ Icc (-1 : ℝ) (1 / 2),
      (ShiftProfile.rampDown (1 / 2) (3 / 4) (by norm_num) (by norm_num)).toFun t = 0 :=
    fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.1 ht.2
  refine Eq.subst (motive := fun ψ => IsRectangleClassIndex a b c e ψ (μ + ν))
    (spliceRectangleLast_eq isOutgoingNeck_rectangle standardHeights hz k₁ k₂).symm ?_
  exact isRectangleClassIndex_rectangleClassAt standardHeights _
    (hasRectangleIndex_splice_last SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff
      (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
      ha he hae e₁ k₂ e₂ isOutgoingNeck_rectangle standardHeights hz _)

/-- The index adds when a class of discs is spliced at the second vertex of a rectangle. -/
theorem isRectangleClassIndex_spliceRectangleSecond (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hbc : Crosses b c)
    {φ : WhitneyClass (torus fun i => range (b i)) (torus fun i => range (c i)) y y'}
    {R : RectangleClass (torus fun i => range (a i)) (torus fun i => range (b i))
      (torus fun i => range (c i)) (torus fun i => range (e i)) x y' z v}
    (hφ : IsMaslovIndex (fun i => range (b i)) (fun i => range (c i)) φ μ)
    (hR : IsRectangleClassIndex a b c e R ν) :
    IsRectangleClassIndex a b c e (spliceRectangleSecond φ R) (μ + ν) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨w₁, k₁, rfl, e₁⟩ := hφ
  have hm : (3 / 5 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hn : (4 / 5 : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨w₂, k₂, rfl, e₂⟩ := hR.exists_at ⟨by norm_num, hm.1, hm.2⟩
  have hz : ∀ t ∈ Icc (-(4 / 5) : ℝ) 1,
      (ShiftProfile.rampUp (-9 / 10) (-4 / 5) (by norm_num) (by norm_num)).toFun t = 0 :=
    fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 (by linarith [ht.1])
  refine Eq.subst (motive := fun ψ => IsRectangleClassIndex a b c e ψ (μ + ν))
    (spliceRectangleSecond_eq isIncomingNeck_side hn hm (by norm_num) hz k₁ k₂).symm ?_
  exact isRectangleClassIndex_rectangleClassAt ⟨by norm_num, hm.1, hm.2⟩ _
    (hasRectangleIndex_splice_second SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff
      (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
      hb hc hbc k₁ e₁ e₂ isIncomingNeck_side hn hm (by norm_num) hz _)

/-- The index adds when a class of discs is spliced at the third vertex of a rectangle. -/
theorem isRectangleClassIndex_spliceRectangleThird (hc : IsCurveFamily c) (he : IsCurveFamily e)
    (hce : Crosses c e)
    {φ : WhitneyClass (torus fun i => range (c i)) (torus fun i => range (e i)) z z'}
    {R : RectangleClass (torus fun i => range (a i)) (torus fun i => range (b i))
      (torus fun i => range (c i)) (torus fun i => range (e i)) x y z' v}
    (hφ : IsMaslovIndex (fun i => range (c i)) (fun i => range (e i)) φ μ)
    (hR : IsRectangleClassIndex a b c e R ν) :
    IsRectangleClassIndex a b c e (spliceRectangleThird φ R) (μ + ν) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨w₁, k₁, rfl, e₁⟩ := hφ
  have hm : (3 / 5 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hn : (4 / 5 : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨w₂, k₂, rfl, e₂⟩ :=
    hR.exists_at ⟨neg_lt_neg hm.2, neg_lt_zero.2 hm.1, zero_lt_one⟩
  have hz : ∀ t ∈ Icc (-(4 / 5) : ℝ) 1,
      (ShiftProfile.rampUp (-9 / 10) (-4 / 5) (by norm_num) (by norm_num)).toFun t = 0 :=
    fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 (by linarith [ht.1])
  refine Eq.subst (motive := fun ψ => IsRectangleClassIndex a b c e ψ (μ + ν))
    (spliceRectangleThird_eq isIncomingNeck_side hn hm (by norm_num) hz k₁ k₂).symm ?_
  exact isRectangleClassIndex_rectangleClassAt ⟨neg_lt_neg hm.2, neg_lt_zero.2 hm.1, zero_lt_one⟩ _
    (hasRectangleIndex_splice_third SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff
      (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
      hc he hce k₁ e₁ e₂ isIncomingNeck_side hn hm (by norm_num) hz _)

end Classes

end FloerAnalysis.Polygon
