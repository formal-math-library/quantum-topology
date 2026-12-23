/-
The index of two triangle classes spliced to a class of rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairs
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex

/-!
# The index of a pair of triangles spliced to a rectangle

In both of the ways in which a rectangle pinches into two triangles, each edge of the rectangle is
carried onto one edge, or two edges of one family, of the triangles.  So the index of the
rectangle is the sum of those of the triangles, which is what gluing two triangles to an end of a
space of rectangles needs (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.Polygon.hasRectangleIndex_splice_firstPair`,
  `FloerAnalysis.Polygon.hasRectangleIndex_splice_secondPair`: the index of a spliced map.
* `FloerAnalysis.Polygon.isRectangleClassIndex_spliceFirstPair`,
  `FloerAnalysis.Polygon.isRectangleClassIndex_spliceSecondPair`: the index of spliced classes.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov
open Complex Metric Set Filter
open HeegaardFloer.CurveFamily
open scoped Manifold Topology Real ContDiff

/-- The point of the left half at the height that the length there carries to zero goes to `-1`. -/
theorem discShiftFun_exp_pi {p : ShiftProfile} {s : ℝ} (hs : Real.cos s ≤ 0)
    (hp : Real.sin s = translationHeight (p.toFun (Real.sin s))) :
    discShiftFun p 1 (Complex.exp (s * I)) = Complex.exp ((π : ℂ) * I) := by
  have hn := norm_exp_ofReal_mul_I s
  rw [← exp_ofReal_mul_I_im s] at hp
  have hdown := im_discShiftFun_nonpos_of_le p hn hp.le
  have hup := im_discShiftFun_nonneg_of_le p hn hp.ge
  rw [Complex.exp_pi_mul_I]
  exact eq_neg_one_of_im_eq_zero (norm_discShiftFun_exp p s) (le_antisymm hdown hup)
    ((re_discShiftFun_sign p _).2 (by rwa [exp_ofReal_mul_I_re]))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X] {q : (Fin d → S) → X}
  {a b c e : Fin d → Circle → S} {x y z u v w : X} {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))
  {k α : ℝ} {f g : ShiftProfile} {μ₁ μ₂ : ℤ}

include hq hfib hbij in
/-- Two triangles of a first pair, spliced with any neck, give a rectangle with the sum of their
indices. -/
theorem hasRectangleIndex_splice_firstPair (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (he : IsCurveFamily e) (hab : Crosses a b) (hbc : Crosses b c)
    (hac : Crosses a c) (hce : Crosses c e) (hae : Crosses a e)
    (hu₁ : IsWhitneyTriangle (torus.model q fun i => range (a i))
      (torus.model q fun i => range (b i)) (torus.model q fun i => range (c i)) x y w u₁)
    (hu₂ : IsWhitneyTriangle (torus.model q fun i => range (a i))
      (torus.model q fun i => range (c i)) (torus.model q fun i => range (e i)) w z v u₂)
    (h₁ : HasTriangleIndex q (fun i => range (a i)) (fun i => range (b i)) (fun i => range (c i))
      x y w u₁ μ₁)
    (h₂ : HasTriangleIndex q (fun i => range (a i)) (fun i => range (c i)) (fun i => range (e i))
      w z v u₂ μ₂)
    (N : IsFirstPairNeck k α f g) (h : u₁ N.neck.pinch.node₁ = u₂ N.neck.pinch.node₂) :
    HasRectangleIndex q a b c e x y z v 0 (translationHeight k) (N.neck.pinch.splice u₁ u₂ h)
      (μ₁ + μ₂) := by
  revert h
  unfold IsOutgoingNeck.pinch
  rw [← Circle.exp_zero]
  intro h
  obtain ⟨Θx, Θy, Θw, hΘx, hΘy, hΘw, -⟩ := exists_triangleAngles hq hfib ha hb hc hu₁
  obtain ⟨-, Θz, Θv, -, hΘz, hΘv, -⟩ := exists_triangleAngles hq hfib ha hc he hu₂
  obtain ⟨Ψ, δ₁, δ₂, hΨ, hμ₁, hμ₂, hA, hB⟩ := exists_shiftPinch_turns h triangleTimes_lengths
    triangleTimes_lengths
    (hasPolygonIndex_of_hasTriangleIndex hq hfib hbij ha hb hc hab hbc hac hu₁ hΘx hΘy hΘw h₁)
    (hasPolygonIndex_of_hasTriangleIndex hq hfib hbij ha hc he hac hce hae hu₂ hΘw hΘz hΘv h₂)
  obtain ⟨hα0, hα1⟩ := N.neck.mem_Ioo
  obtain ⟨hm0, hm1⟩ := (translationHeight_spec N.mem).1
  have hf := N.neck.fst_eq
  have hg := N.neck.snd_eq
  obtain ⟨s1, s2, s3, s4⟩ := sin_arcs (α := α) ⟨by linarith, hα1.le⟩
  have he₁ : Real.sin (Real.arcsin α) = α := Real.sin_arcsin (by linarith) hα1.le
  have he₁' : Real.sin (π - Real.arcsin α) = α := (Real.sin_pi_sub _).trans he₁
  set m := translationHeight k with hm
  have hem : Real.sin (π - Real.arcsin m) = m := by
    rw [Real.sin_pi_sub, Real.sin_arcsin (by linarith) hm1.le]
  have hβm := Real.monotone_arcsin N.lt.le
  set β := Real.arcsin α with hβ
  have hβu : β ≤ π / 2 := Real.arcsin_le_pi_div_two α
  have hβ0 : 0 ≤ β := Real.arcsin_nonneg.2 hα0.le
  have hmu := Real.arcsin_le_pi_div_two m
  set τ := π - Real.arcsin m with hτ
  have hπ := Real.pi_pos
  have hf00 : f.toFun (Real.sin π) = 0 := by
    rw [Real.sin_pi]
    exact N.neck.eq_zero 0 ⟨by norm_num, le_rfl⟩
  have hmark : |f.toFun (Real.sin π)| < 1 := by rw [hf00, abs_zero]; exact one_pos
  have hgτ : g.toFun (Real.sin τ) = k := by rw [hem]; exact N.eq m ⟨le_rfl, hm1.le⟩
  have hmark' : |g.toFun (Real.sin τ)| < 1 := by
    rw [hgτ, abs_of_pos N.mem.1]
    exact N.mem.2
  have hτπ : discShiftFun g 1 (Complex.exp (τ * I)) = Complex.exp ((π : ℂ) * I) :=
    discShiftFun_exp_pi (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
      (by rw [hgτ]; exact hem)
  have A1 := hA 0 (by omega) (-(π / 2)) β (by linarith) (by simpa using s1) (by
    simpa [triangleTimes] using carriesArc_right_whole le_rfl hβu
      (by rw [exp_neg_pi_div_two]; exact discShiftFun_neg_I f)
      (discShiftFun_exp_I hf he₁.ge))
  have A2 := hB 0 (by omega) β (π / 2) hβu (by simpa using s2) (by
    simpa [triangleTimes] using carriesArc_right_whole (by linarith : -(π / 2) ≤ β) le_rfl
      (discShiftFun_exp_neg_I hg he₁.le)
      (by rw [exp_pi_div_two]; exact discShiftFun_I g))
  have D := hB 1 (by omega) (π / 2) τ (by linarith)
    (by simpa using fun s h1 h2 => s3 s ⟨h1, by linarith⟩) (by
    simpa [triangleTimes] using carriesArc_left_above le_rfl (by linarith)
      ⟨by linarith, by linarith⟩ (by rw [exp_pi_div_two]; exact discShiftFun_I g) hτπ hmark'
      (fun t ht => by
        rw [Real.sin_pi_div_two, hem] at ht
        rw [hgτ, N.eq t ht]))
  have C2 := hB 2 (by omega) τ (π - β) (by linarith)
    (by simpa using fun s h1 h2 => s3 s ⟨by linarith, h2⟩) (by
    simpa [triangleTimes] using carriesArc_left_below (by linarith) (by linarith)
      ⟨by linarith, by linarith⟩ hτπ (discShiftFun_exp_neg_I hg he₁'.le) hmark'
      (fun t _ => by rw [hgτ]; exact N.le t))
  have C1 := hA 1 (by omega) (π - β) π (by linarith)
    (by simpa using fun s h1 h2 => s4 s ⟨h1, by linarith⟩) (by
    simpa [triangleTimes] using carriesArc_left_above (by linarith) (by linarith)
      ⟨by linarith, by linarith⟩ (discShiftFun_exp_I hf he₁'.ge)
      (discShiftFun_exp_self hf00) hmark
      (fun t _ => by rw [hf00]; exact N.neck.nonpos t))
  have B1 := hA 2 (by omega) π (3 * π / 2) (by linarith)
    (by simpa using fun s h1 h2 => s4 s ⟨by linarith, h2⟩) (by
    simpa [triangleTimes] using carriesArc_left_below (by linarith) le_rfl
      ⟨by linarith, by linarith⟩ (discShiftFun_exp_self hf00)
      (by rw [exp_three_pi_div_two]; exact discShiftFun_neg_I f) hmark
      (fun t ht => by
        rw [hf00]
        rw [Real.sin_pi, show (3 * π / 2) = π / 2 + π by ring, Real.sin_add_pi,
          Real.sin_pi_div_two] at ht
        exact (N.neck.eq_zero t ht).ge))
  refine ⟨Θx, Θy, Θz, Θv, hΘx, hΘy, hΘz, hΘv, Ψ, fun i => match i with
    | 0 => δ₁ 0 + δ₂ 0
    | 1 => δ₂ 1
    | 2 => δ₂ 2 + δ₁ 1
    | _ => δ₁ 2, hΨ, fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, _ =>
      simp only [rectangleTimes]
      exact A1.trans A2 (by linarith) hβu (isClosedEmbedding_torus hq hfib ha).injective
    | 1, _ => exact D
    | 2, _ =>
      simp only [rectangleTimes, Real.arcsin_zero, sub_zero]
      exact C2.trans C1 (by linarith) (by linarith) (isClosedEmbedding_torus hq hfib hc).injective
    | 3, _ =>
      simp only [rectangleTimes, Real.arcsin_zero, sub_zero]
      exact B1
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, triangleAngles, rectangleAngles]
      at hμ₁ hμ₂ ⊢
    push_cast
    linarith

include hq hfib hbij in
/-- Two triangles of a second pair, spliced with any neck, give a rectangle with the sum of their
indices. -/
theorem hasRectangleIndex_splice_secondPair (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (he : IsCurveFamily e) (hab : Crosses a b) (hbc : Crosses b c)
    (hbe : Crosses b e) (hce : Crosses c e) (hae : Crosses a e)
    (hu₁ : IsWhitneyTriangle (torus.model q fun i => range (b i))
      (torus.model q fun i => range (c i)) (torus.model q fun i => range (e i)) y z u u₁)
    (hu₂ : IsWhitneyTriangle (torus.model q fun i => range (a i))
      (torus.model q fun i => range (b i)) (torus.model q fun i => range (e i)) x u v u₂)
    (h₁ : HasTriangleIndex q (fun i => range (b i)) (fun i => range (c i)) (fun i => range (e i))
      y z u u₁ μ₁)
    (h₂ : HasTriangleIndex q (fun i => range (a i)) (fun i => range (b i)) (fun i => range (e i))
      x u v u₂ μ₂)
    (N : IsSecondPairNeck k α f g)
    (h : u₁ (N.neck.pinch circleI circleNegI).node₁ = u₂ (N.neck.pinch circleI circleNegI).node₂) :
    HasRectangleIndex q a b c e x y z v 0 (translationCoheight k)
      ((N.neck.pinch circleI circleNegI).splice u₁ u₂ h) (μ₁ + μ₂) := by
  revert h
  unfold IsIncomingNeck.pinch
  rw [circleI_eq_exp, circleNegI_eq_exp, ← Circle.exp_zero]
  intro h
  obtain ⟨Θy, Θz, Θu, hΘy, hΘz, hΘu, -⟩ := exists_triangleAngles hq hfib hb hc he hu₁
  obtain ⟨Θx, -, Θv, hΘx, -, hΘv, -⟩ := exists_triangleAngles hq hfib ha hb he hu₂
  obtain ⟨Ψ, δ₁, δ₂, hΨ, hμ₁, hμ₂, hA, hB⟩ := exists_shiftPinch_turns h triangleTimes_lengths
    triangleTimes_lengths
    (hasPolygonIndex_of_hasTriangleIndex hq hfib hbij hb hc he hbc hce hbe hu₁ hΘy hΘz hΘu h₁)
    (hasPolygonIndex_of_hasTriangleIndex hq hfib hbij ha hb he hab hbe hae hu₂ hΘx hΘu hΘv h₂)
  obtain ⟨hα1, hα0⟩ := N.neck.mem_Ioo
  obtain ⟨⟨hn0, hn1⟩, ⟨hm0, hm1⟩, hnm⟩ := translationHeight_spec N.mem
  have hf := N.neck.fst_eq
  have hg := N.neck.snd_eq
  obtain ⟨s1, s2, s3, s4⟩ := sin_arcs (α := α) ⟨hα1.le, by linarith⟩
  have he₁ : Real.sin (Real.arcsin α) = α := Real.sin_arcsin hα1.le (by linarith)
  have he₁' : Real.sin (π - Real.arcsin α) = α := (Real.sin_pi_sub _).trans he₁
  have hlt := N.lt
  set m := translationCoheight k with hm
  set n := translationHeight k with hn
  have hsm : Real.sin (Real.arcsin m - π / 2) = -n := by
    rw [Real.sin_sub_pi_div_two, Real.cos_arcsin, show 1 - m ^ 2 = n ^ 2 by linarith,
      Real.sqrt_sq hn0.le]
  have hm0' : 0 ≤ Real.arcsin m := Real.arcsin_nonneg.2 hm0.le
  have hmu := Real.arcsin_le_pi_div_two m
  have hπ := Real.pi_pos
  have hmβ : Real.arcsin m - π / 2 ≤ Real.arcsin α := by
    rw [← Real.arcsin_sin (x := Real.arcsin m - π / 2) (by linarith) (by linarith), hsm]
    exact Real.monotone_arcsin hlt.le
  set β := Real.arcsin α with hβ
  have hβl : -(π / 2) ≤ β := Real.neg_pi_div_two_le_arcsin α
  have hβ0 : β ≤ 0 := Real.arcsin_nonpos.2 hα0.le
  set τ := π - Real.arcsin m with hτ
  have hsτ : Real.sin (τ + π / 2) = -n := by
    rw [show τ + π / 2 = π - (Real.arcsin m - π / 2) by rw [hτ]; ring, Real.sin_pi_sub, hsm]
  have hg0 : g.toFun 0 = 0 := N.neck.eq_zero 0 ⟨le_rfl, zero_le_one⟩
  have hgπ : g.toFun (Real.sin π) = 0 := by rw [Real.sin_pi, hg0]
  have hgz : g.toFun (Real.sin 0) = 0 := by rw [Real.sin_zero, hg0]
  have hmark : |g.toFun (Real.sin π)| < 1 := by rw [hgπ, abs_zero]; exact one_pos
  have hmark' : |g.toFun (Real.sin 0)| < 1 := by rw [hgz, abs_zero]; exact one_pos
  have hfτ : f.toFun (Real.sin (τ + π / 2)) = -k := by
    rw [hsτ]
    exact N.eq _ ⟨by linarith, le_rfl⟩
  have hmarkτ : |f.toFun (Real.sin (τ + π / 2))| < 1 := by
    rw [hfτ, abs_neg, abs_of_pos N.mem.1]
    exact N.mem.2
  have hτπ : discShiftFun f 1 (Complex.exp ((τ + π / 2 : ℝ) * I)) = Complex.exp ((π : ℂ) * I) :=
    discShiftFun_exp_pi (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
      (by rw [hfτ, translationHeight_neg]; exact hsτ)
  -- the edge of `a` is the upper half of the circle
  have A := hB 0 (by omega) (-(π / 2)) (π / 2) (by linarith)
    (by
      rw [show -(π / 2) + π / 2 = 0 by ring, show π / 2 + π / 2 = π by ring]
      exact fun s hs => hα0.le.trans (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2)) (by
    rw [show -(π / 2) + π / 2 = 0 by ring, show π / 2 + π / 2 = π by ring,
      show triangleTimes 0 - -(π / 2) = 0 by simp [triangleTimes],
      show triangleTimes (0 + 1) - -(π / 2) = π by simp only [triangleTimes]; ring]
    have hzero : ∀ t ∈ Icc (0 : ℝ) 1, g.toFun t ≤ 0 := fun t ht => (N.neck.eq_zero t ht).le
    exact (carriesArc_right_above (by linarith) le_rfl ⟨by linarith, by linarith⟩
      (discShiftFun_exp_self hgz) (by rw [exp_pi_div_two]; exact discShiftFun_I g) hmark'
      (fun t ht => by
        rw [hgz]
        rw [Real.sin_zero, Real.sin_pi_div_two] at ht
        exact hzero t ht)).trans
      (carriesArc_left_above le_rfl (by linarith) ⟨by linarith, by linarith⟩
        (by rw [exp_pi_div_two]; exact discShiftFun_I g) (discShiftFun_exp_self hgπ) hmark
        (fun t ht => by
          rw [hgπ]
          rw [Real.sin_pi, Real.sin_pi_div_two] at ht
          exact hzero t ht)) (by linarith) (by linarith))
  -- the edge of `e`
  have E2 := hB 1 (by omega) (π / 2) (π / 2 - β) (by linarith)
    (by
      rw [show π / 2 + π / 2 = π by ring, show π / 2 - β + π / 2 = π - β by ring]
      exact fun s hs => s3 s ⟨by linarith [hs.1], hs.2⟩) (by
    rw [show π / 2 + π / 2 = π by ring, show π / 2 - β + π / 2 = π - β by ring,
      show triangleTimes 1 - -(π / 2) = π by simp only [triangleTimes]; ring,
      show triangleTimes (1 + 1) - -(π / 2) = 3 * π / 2 by simp only [triangleTimes]; ring]
    exact carriesArc_left_below (by linarith) (by linarith) ⟨by linarith, by linarith⟩
      (discShiftFun_exp_self hgπ) (discShiftFun_exp_neg_I hg he₁'.le) hmark
      (fun t _ => by rw [hgπ]; exact N.neck.nonneg t))
  have E1 := hA 1 (by omega) (π / 2 - β) τ (by linarith)
    (by
      rw [show π / 2 - β + π / 2 = π - β by ring]
      exact fun s hs => s4 s ⟨hs.1, by linarith [hs.2]⟩) (by
    rw [show π / 2 - β + π / 2 = π - β by ring,
      show triangleTimes 1 - 0 = π / 2 by simp [triangleTimes],
      show triangleTimes (1 + 1) - 0 = π by simp [triangleTimes]]
    exact carriesArc_left_above (by linarith) (by linarith) ⟨by linarith, by linarith⟩
      (discShiftFun_exp_I hf he₁'.ge) hτπ hmarkτ (fun t _ => by rw [hfτ]; exact N.le t))
  -- the edge of `c`
  have C := hA 2 (by omega) τ π (by linarith)
    (by
      rw [show π + π / 2 = 3 * π / 2 by ring]
      exact fun s hs => s4 s ⟨by linarith [hs.1], hs.2⟩) (by
    rw [show π + π / 2 = 3 * π / 2 by ring,
      show triangleTimes 2 - 0 = π by simp [triangleTimes],
      show triangleTimes (2 + 1) - 0 = 3 * π / 2 by simp [triangleTimes]]
    exact carriesArc_left_below (by linarith) le_rfl ⟨by linarith, by linarith⟩ hτπ
      (by rw [exp_three_pi_div_two]; exact discShiftFun_neg_I f) hmarkτ
      (fun t ht => by
        rw [hfτ]
        rw [hsτ, show (3 * π / 2) = π / 2 + π by ring, Real.sin_add_pi,
          Real.sin_pi_div_two] at ht
        exact (N.eq t ht).ge))
  -- the edge of `b`
  have B1 := hA 0 (by omega) π (β + 3 * π / 2) (by linarith)
    (by
      intro s hs
      rw [show Real.sin s = Real.sin (s - 2 * π) from (Real.sin_sub_two_pi s).symm]
      exact s1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by
    rw [show triangleTimes 0 - 0 = -(π / 2) by simp [triangleTimes],
      show triangleTimes (0 + 1) - 0 = π / 2 by simp [triangleTimes]]
    refine CarriesArc.of_sub_two_pi ?_
    rw [show π + π / 2 - 2 * π = -(π / 2) by ring,
      show β + 3 * π / 2 + π / 2 - 2 * π = β by ring]
    exact carriesArc_right_whole le_rfl (by linarith)
      (by rw [exp_neg_pi_div_two]; exact discShiftFun_neg_I f) (discShiftFun_exp_I hf he₁.ge))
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
      (discShiftFun_exp_neg_I hg he₁.le) (discShiftFun_exp_self hgz) hmark'
      (fun t _ => by rw [hgz]; exact N.neck.nonneg t)).add_two_pi)
  refine ⟨Θx, Θy, Θz, Θv, hΘx, hΘy, hΘz, hΘv, Ψ, fun i => match i with
    | 0 => δ₂ 0
    | 1 => δ₂ 1 + δ₁ 1
    | 2 => δ₁ 2
    | _ => δ₁ 0 + δ₂ 2, hΨ, fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, _ => exact A
    | 1, _ =>
      simp only [rectangleTimes]
      exact E2.trans E1 (by linarith) (by linarith) (isClosedEmbedding_torus hq hfib he).injective
    | 2, _ =>
      simp only [rectangleTimes, Real.arcsin_zero, sub_zero]
      exact C
    | 3, _ =>
      simp only [rectangleTimes, Real.arcsin_zero, sub_zero]
      exact B1.trans B2 (by linarith) (by linarith) (isClosedEmbedding_torus hq hfib hb).injective
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, triangleAngles, rectangleAngles]
      at hμ₁ hμ₂ ⊢
    push_cast
    linarith

section Classes

variable [Nonempty S] {x y z u v w : SymmetricProductSpace S d} {μ ν : ℤ}

/-- The index adds when a first pair of classes of triangles is spliced. -/
theorem isRectangleClassIndex_spliceFirstPair (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (he : IsCurveFamily e) (hab : Crosses a b) (hbc : Crosses b c)
    (hac : Crosses a c) (hce : Crosses c e) (hae : Crosses a e)
    {ψ : TriangleClass (torus fun i => range (a i)) (torus fun i => range (b i))
      (torus fun i => range (c i)) x y w}
    {ψ' : TriangleClass (torus fun i => range (a i)) (torus fun i => range (c i))
      (torus fun i => range (e i)) w z v}
    (hψ : IsTriangleIndex (fun i => range (a i)) (fun i => range (b i)) (fun i => range (c i))
      ψ μ)
    (hψ' : IsTriangleIndex (fun i => range (a i)) (fun i => range (c i)) (fun i => range (e i))
      ψ' ν) :
    IsRectangleClassIndex a b c e (spliceFirstPair ψ ψ') (μ + ν) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨v₁, h₁, rfl, e₁⟩ := hψ
  obtain ⟨v₂, h₂, rfl, e₂⟩ := hψ'
  have N := isFirstPairNeck_standard
  rw [spliceFirstPair_eq N h₁ h₂]
  exact isRectangleClassIndex_rectangleClassAt (translationHeights_admissible N.mem).1 _
    (hasRectangleIndex_splice_firstPair SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff
      (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
      ha hb hc he hab hbc hac hce hae h₁ h₂ e₁ e₂ N _)

/-- The index adds when a second pair of classes of triangles is spliced. -/
theorem isRectangleClassIndex_spliceSecondPair (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (he : IsCurveFamily e) (hab : Crosses a b) (hbc : Crosses b c)
    (hbe : Crosses b e) (hce : Crosses c e) (hae : Crosses a e)
    {ψ : TriangleClass (torus fun i => range (b i)) (torus fun i => range (c i))
      (torus fun i => range (e i)) y z u}
    {ψ' : TriangleClass (torus fun i => range (a i)) (torus fun i => range (b i))
      (torus fun i => range (e i)) x u v}
    (hψ : IsTriangleIndex (fun i => range (b i)) (fun i => range (c i)) (fun i => range (e i))
      ψ μ)
    (hψ' : IsTriangleIndex (fun i => range (a i)) (fun i => range (b i)) (fun i => range (e i))
      ψ' ν) :
    IsRectangleClassIndex a b c e (spliceSecondPair ψ ψ') (μ + ν) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨v₁, h₁, rfl, e₁⟩ := hψ
  obtain ⟨v₂, h₂, rfl, e₂⟩ := hψ'
  have N := isSecondPairNeck_standard
  rw [spliceSecondPair_eq N h₁ h₂]
  exact isRectangleClassIndex_rectangleClassAt (translationHeights_admissible N.mem).2 _
    (hasRectangleIndex_splice_secondPair SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff
      (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
      ha hb hc he hab hbc hbe hce hae h₁ h₂ e₁ e₂ N _)

end Classes

end FloerAnalysis.Polygon
