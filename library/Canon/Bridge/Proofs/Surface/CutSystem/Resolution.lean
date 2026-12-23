/-
The curve obtained from two curves which cross once by rounding the crossing.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FibredBands
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Surgery
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph

/-!
# Resolution of a crossing

Two curves which cross once are joined, by rounding the crossing, to one simple closed curve which
follows both away from the crossing.

## Main results

* `Canon.exists_resolution`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve which near a parameter follows another affinely has there a multiple of its
velocity. -/
private lemma velocity_eq_of_eventuallyEq {f γ : SimpleClosedCurve (𝓡 2) F} {k c v : ℝ}
    (h : ∀ᶠ x in 𝓝 v, f x = γ (k * x + c)) :
    f.velocity v = k • γ.velocity (k * v + c) := by
  refine Eq.trans ?_ (γ.mfderiv_affine_comp k c v)
  show mfderiv 𝓘(ℝ) (𝓡 2) f.toFun v (1 : ℝ) = _
  rw [Filter.EventuallyEq.mfderiv_eq (f₁ := f.toFun) (f := fun x => γ (k * x + c)) h]
  rfl

/-- Two curves crossing once inside an open set are resolved to a curve of the set which follows
them off any closed set that keeps away from the crossing. -/
theorem exists_resolution (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U) (hab : a.MeetsOnce b)
    {K : Set F} (hK : IsClosed K) (hKp : Disjoint (a.range ∩ b.range) K) :
    ∃ f : SimpleClosedCurve (𝓡 2) F, f.range ⊆ U ∧ f.range ∩ K = (a.range ∪ b.range) ∩ K ∧
      ∀ g : SimpleClosedCurve (𝓡 2) F, g.range ⊆ K → a.IsTransverse g → b.IsTransverse g →
        f.IsTransverse g := by
  obtain ⟨a', b', hra, hrb, h0, ht', h1⟩ := exists_shift_crossing hab.1 hab.2
  suffices h : ∃ f : SimpleClosedCurve (𝓡 2) F, f.range ⊆ U ∧
      f.range ∩ K = (a'.range ∪ b'.range) ∩ K ∧ ∀ g : SimpleClosedCurve (𝓡 2) F, g.range ⊆ K →
        a'.IsTransverse g → b'.IsTransverse g → f.IsTransverse g by
    obtain ⟨f, hf, hfK, hft⟩ := h
    exact ⟨f, hf, by rw [hfK, hra, hrb], fun g hg hag hbg =>
      hft g hg (hag.of_range_eq hra rfl) (hbg.of_range_eq hrb rfl)⟩
  obtain ⟨e, w, hes, he, hcore, heU⟩ :=
    exists_isFibredBand o h0 ht' (fun s t h => (h1 s t h).1) hU (hrb ▸ hb)
  have hp : a' 0 ∉ K := fun h => disjoint_left.1 hKp
    ⟨hra ▸ ⟨0, rfl⟩, hrb ▸ ⟨0, h0.symm⟩⟩ h
  -- a small square about the crossing misses the closed set
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hes.continuous.continuousAt.eventually
    (hK.isOpen_compl.mem_nhds (show e (0, 0) ∉ K by rwa [he.fibre 0 (by simpa using he.band.pos)])))
  have hw := he.band.pos
  have hw8 := he.width_lt
  obtain ⟨ε, hε, hεw, hεδ⟩ : ∃ ε > 0, 2 * ε < w ∧ 2 * ε < δ :=
    ⟨min w δ / 4, by positivity, by linarith [min_le_left w δ],
      by linarith [min_le_right w δ]⟩
  have hΦ := isCornerPath_cornerPath hε le_rfl (by linarith)
  set Φ := cornerPath ε
  have hsq : ∀ x y : ℝ, |x| < δ → |y| < δ → e (x, y) ∉ K := fun x y hx hy =>
    hball (by simp [Prod.dist_eq, hx, hy])
  have hnearA : ∀ s, |s| ≤ ε → a' s ∉ K := fun s hs => by
    rw [← he.fibre s (by linarith)]
    exact hsq 0 s (by simpa using hδ) (by linarith)
  have hnearB : ∀ s, |s| ≤ ε → b' s ∉ K := fun s hs => by
    rw [← hcore]
    exact hsq s 0 (by linarith) (by simpa using hδ)
  obtain ⟨L, -, -, hfam⟩ := he.exists_cornerLoopFamily hΦ hΦ hεw
  obtain ⟨f, -, hfr, hev⟩ := hfam 0
  simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero] at hfr hev
  -- where the loop follows the curves
  have h_before : ∀ {v}, 2 * v < -ε → cornerCurve e a' w Φ v = a' (2 * v + 0) := fun {v} hv => by
    rw [add_zero]
    refine he.cornerCurve_of_le ?_ (by linarith)
    rw [show Φ = cornerPath ε from rfl, cornerPath_of_le hε (by linarith),
      cornerRise_of_le hε hv.le]
  have h_mid : ∀ {v}, ε < 2 * v → 2 * v < 1 - ε → cornerCurve e a' w Φ v = b' (2 * v + 0) :=
    fun {v} hv hv' => by
    have hΦv : Φ (2 * v) = 2 * v := by
      rw [show Φ = cornerPath ε from rfl, cornerPath_of_le hε hv'.le, cornerRise_of_ge hε hv.le]
    rw [add_zero, cornerCurve, if_pos ⟨by linarith, by linarith⟩, hΦv, sub_self, hcore]
  have h_after : ∀ {v}, 1 + ε < 2 * v → cornerCurve e a' w Φ v = a' (2 * v + -1) := fun {v} hv => by
    refine he.cornerCurve_of_ge ?_ (by linarith)
    rw [show Φ = cornerPath ε from rfl, cornerPath_of_ge hε (by linarith),
      cornerRise_of_ge hε (by linarith)]
    ring
  have h_corner : ∀ {v}, |2 * v| ≤ ε ∨ |2 * v - 1| ≤ ε → cornerCurve e a' w Φ v ∉ K := by
    intro v hv
    have hin : 2 * v ∈ Ioo (-w) (1 + w) := by
      rcases hv with h | h <;> constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]
    rw [cornerCurve, if_pos hin]
    have hbd := hΦ.abs_sub_le (2 * v) (by
      rcases hv with h | h <;> constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2])
    rcases hv with h | h
    · refine hsq _ _ ?_ (lt_of_le_of_lt hbd hεδ)
      rw [show Φ = cornerPath ε from rfl, cornerPath_of_le hε (by linarith [(abs_le.1 h).2]), abs_lt]
      obtain ⟨hlo, hhi⟩ := cornerRise_bounds hε (2 * v)
      constructor
      · linarith [le_max_right (2 * v) 0]
      · rcases max_cases (2 * v) 0 with ⟨e', -⟩ | ⟨e', -⟩ <;>
          linarith [(abs_le.1 h).2]
    · rw [show (Φ (2 * v), 2 * v - Φ (2 * v)) = (Φ (2 * v) - 1 + 1, 2 * v - Φ (2 * v)) by simp,
        he.band.periodic]
      refine hsq _ _ ?_ (lt_of_le_of_lt hbd hεδ)
      rw [show Φ = cornerPath ε from rfl, cornerPath_of_ge hε (by linarith [(abs_le.1 h).1]), abs_lt]
      obtain ⟨hlo, hhi⟩ := cornerRise_bounds hε (2 * v - 1)
      rcases max_cases (2 * v - 1) 0 with ⟨e', -⟩ | ⟨e', -⟩ <;> constructor <;>
        linarith [(abs_le.1 h).1, (abs_le.1 h).2]
  -- locally affine along one of the curves on the closed set
  have key : ∀ v, f v ∈ K → ∃ γ ∈ ({a', b'} : Set (SimpleClosedCurve (𝓡 2) F)), ∃ c : ℝ,
      ∀ᶠ x in 𝓝 v, f x = γ (2 * x + c) := by
    intro v hv
    obtain ⟨m, hm⟩ : ∃ m : ℤ, v - m ∈ Icc (-(1 / 4) : ℝ) (3 / 4) := by
      refine ⟨⌊v + 1 / 4⌋, ?_, ?_⟩ <;>
        linarith [Int.floor_le (v + 1 / 4), Int.lt_floor_add_one (v + 1 / 4)]
    have hper : ∀ x : ℝ, f x = f (x - m) := fun x => by
      simpa using (f.periodic.sub_int_mul_eq m).symm
    have hev' : ∀ᶠ x in 𝓝 v, f x = cornerCurve e a' w Φ (x - m) :=
      ((continuous_id.sub continuous_const).continuousAt.eventually (hev _ hm)).mono
        fun x hx => (hper x).trans hx
    have hK' : cornerCurve e a' w Φ (v - m) ∈ K := hev'.self_of_nhds ▸ hv
    obtain ⟨hm0, hm1⟩ := hm
    have hopen : ∀ {p : ℝ → Prop}, IsOpen {x | p x} → p (v - m) → ∀ᶠ x in 𝓝 v, p (x - m) :=
      fun hp hx => (continuous_id.sub continuous_const).continuousAt.eventually (hp.mem_nhds hx)
    rcases lt_or_ge (2 * (v - m)) (-ε) with h | h
    · refine ⟨a', .inl rfl, 0 - 2 * m, ?_⟩
      filter_upwards [hev', hopen (p := fun x => 2 * x < -ε)
        (isOpen_lt (by fun_prop) continuous_const) h] with x hx hx'
      rw [hx, h_before hx']
      exact congrArg a'.toFun (by ring)
    rcases le_or_gt (2 * (v - m)) ε with h' | h'
    · exact absurd hK' (h_corner (.inl (abs_le.2 ⟨h, h'⟩)))
    rcases lt_or_ge (2 * (v - m)) (1 - ε) with h'' | h''
    · refine ⟨b', .inr rfl, 0 - 2 * m, ?_⟩
      filter_upwards [hev', hopen (p := fun x => ε < 2 * x ∧ 2 * x < 1 - ε)
        ((isOpen_lt (f := fun _ => ε) (g := fun x => 2 * x) continuous_const (by fun_prop)).inter
          (isOpen_lt (f := fun x => 2 * x) (g := fun _ => 1 - ε) (by fun_prop) continuous_const))
        ⟨h', h''⟩] with x hx hx'
      rw [hx, h_mid hx'.1 hx'.2]
      exact congrArg b'.toFun (by ring)
    rcases le_or_gt (2 * (v - m)) (1 + ε) with h3 | h3
    · exact absurd hK' (h_corner (.inr (abs_le.2 ⟨by linarith, by linarith⟩)))
    · refine ⟨a', .inl rfl, -1 - 2 * m, ?_⟩
      filter_upwards [hev', hopen (p := fun x => 1 + ε < 2 * x)
        (isOpen_lt continuous_const (by fun_prop)) h3] with x hx hx'
      rw [hx, h_after hx']
      exact congrArg a'.toFun (by ring)
  refine ⟨f, hfr ▸ IsFibredBand.cornerRange_subset heU (hra ▸ ha) hΦ hεw, subset_antisymm ?_ ?_,
    fun g hg hag hbg v u hvu => ?_⟩
  · rintro _ ⟨⟨v, rfl⟩, hv⟩
    obtain ⟨γ, hγ, c, hc⟩ := key v hv
    rw [hc.self_of_nhds] at hv ⊢
    rcases hγ with rfl | rfl
    exacts [⟨.inl ⟨_, rfl⟩, hv⟩, ⟨.inr ⟨_, rfl⟩, hv⟩]
  · rintro _ ⟨⟨s, rfl⟩ | ⟨s, rfl⟩, hs⟩
    · refine ⟨?_, hs⟩
      rw [hfr]
      obtain ⟨r, ⟨hr₀, hr₁⟩, hsr⟩ := a'.periodic.exists_mem_Ico one_pos s (-(1 / 2))
      rw [show a'.toFun s = a'.toFun r from hsr]
      replace hs : a' r ∈ K := by rwa [hsr] at hs
      have hr : r < -ε ∨ ε < r := by
        by_contra! h
        exact hnearA r (abs_le.2 h) hs
      rcases hr with h | h
      · refine ⟨r / 2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [h_before (by linarith)]
        exact congrArg a'.toFun (by ring)
      · refine ⟨(r + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [h_after (by linarith)]
        exact congrArg a'.toFun (by ring)
    · refine ⟨?_, hs⟩
      rw [hfr]
      obtain ⟨r, ⟨hr₀, hr₁⟩, hsr⟩ := b'.periodic.exists_mem_Ico one_pos s 0
      rw [show b'.toFun s = b'.toFun r from hsr]
      replace hs : b' r ∈ K := by rwa [hsr] at hs
      have hr : ε < r ∧ r < 1 - ε := by
        refine ⟨not_le.1 fun h => hnearB r (abs_le.2 ⟨by linarith, h⟩) hs,
          not_le.1 fun h => hnearB (r - 1) (abs_le.2 ⟨by linarith, by linarith⟩) ?_⟩
        rwa [show b' (r - 1) = b' r from b'.periodic.sub_eq r]
      refine ⟨r / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [h_mid (by linarith) (by linarith)]
      exact congrArg b'.toFun (by ring)
  · obtain ⟨γ, hγ, c, hc⟩ := key v (hg ⟨u, hvu.symm⟩)
    rw [velocity_eq_of_eventuallyEq hc, SimpleClosedCurve.span_smul_pair two_ne_zero]
    rw [hc.self_of_nhds] at hvu
    rcases hγ with rfl | rfl
    exacts [hag _ _ hvu, hbg _ _ hvu]

end Canon
