/-
The crossings with the cores that a thin family avoids.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCore

/-!
# No common point with the cores and a third family

For a fixed slope the points where a thin circle on the pants meets the cores move with the
displacement, and those in the bands are the zeros of the sine on the cores.  So for small
displacements the thin family misses any given finite set of points of the cores that avoids
these zeros.

## Main results

* `FarFloer.Signs.eventually_disjoint_thinFamily`: the thin family misses them.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} {B : SlideFrame S d K}

/-- The displacement at which a thin circle passes through a given point of the cores is one of
two values fixed by the slope and the abscissa of the point. -/
theorem exists_two_displacements {ν : ℝ} (hν : 0 < ν) {p : S} (hp : p ∈ circleSet B.coreCurve)
    (hfix : ∀ l, l ≠ B.slid → l ≠ B.kept → ∀ u, Real.sin u = 0 → B.shell l (u, 0) ≠ p) :
    ∃ e₁ e₂ : ℝ, ∀ η, IsThinParam B ν η → p ∈ circleSet (thinFamily B ν η) →
      η = e₁ ∨ η = e₂ := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  -- the abscissa of `p` in the chart, if it has one
  classical
  set x : ℝ := if h : p ∈ B.chart '' B.window then h.choose.re else 0
  refine ⟨((1 + ν) * x - (B.shape.oldRight + ν * B.shape.oldLeft)) / ν,
    4 * x - 2 * (B.shape.keptLeft + B.shape.keptRight), fun η P hη => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hη
  by_cases hjp : j = B.slid ∨ j = B.kept
  swap
  · exfalso
    obtain ⟨hjs, hjk⟩ := not_or.1 hjp
    have hband := (range_subset_pants P (l := j)).2 hjp
    have hip : ¬(i = B.slid ∨ i = B.kept) := fun h => disjoint_left.1 hband.2 (hband.1.2 hj)
      (((range_subset_pants P).1 h).1 hi)
    rw [B.range_coreCurve] at hi
    rw [thinFamily_other B ν η hjs hjk, B.isBandFamily_shell.range_bandCurve] at hj
    obtain ⟨θ, rfl⟩ := hi
    obtain ⟨θ', hθ'⟩ := hj
    have hb₁ : (θ', wave (η, 0) θ') ∈ bandStrip := ⟨mem_univ _, abs_lt.1
      ((abs_wave_le (η, 0) θ').trans_lt (by simp [abs_of_pos P.η_pos, P.η_lt]))⟩
    have hb₀ : (θ, (0 : ℝ)) ∈ bandStrip := ⟨mem_univ _, by norm_num⟩
    obtain ⟨hji, h0, k, hk⟩ :=
      B.isBandFamily_shell.isBandSystem.eq_of_apply_eq j i _ _ hb₁ hb₀ hθ'
    subst hji
    simp only at h0 hk
    have hsin : Real.sin θ' = 0 := by
      rcases mul_eq_zero.1 (show η * Real.sin θ' = 0 by simpa [wave] using h0) with h | h
      · exact absurd h P.η_pos.ne'
      · exact h
    refine hfix j hjs hjk θ' hsin ?_
    simpa [h0] using hθ'
  -- in the window: the point is on a circle before the slide as well
  have hpW : p ∈ B.chart '' B.window := ((range_subset_pants P).1 hjp).2 hj
  have hip : i = B.slid ∨ i = B.kept := by
    by_contra h
    exact disjoint_left.1 ((range_subset_pants P (l := i)).2 h).2
      (((range_subset_pants P (l := i)).2 h).1.1 hi) hpW
  obtain ⟨hzW, hze⟩ := hpW.choose_spec
  have hx : hpW.choose.re = x := by simp only [x, dif_pos hpW]
  set z := hpW.choose
  have hη0 := P.η_pos
  have := P.η_le
  have hdom : ∀ {a b : ℝ}, a < b → a ∈ B.shape.axis (8 * B.δ) → b ∈ B.shape.axis (8 * B.δ) →
      roundCircle a b ⊆ B.domain := fun hab ha hb =>
    range_roundCurve hab ▸ (B.range_roundCurve_subset_window hab ha hb).trans B.window_subset
  have hon : ∀ {a b : ℝ}, roundCircle a b ⊆ B.domain → p ∈ B.chart '' roundCircle a b →
      (z.re - a) * (z.re - b) + z.im ^ 2 = 0 := fun {a b} hab hm => by
    obtain ⟨w, hw, he⟩ := hm
    rw [← hze] at he
    obtain rfl := B.isDisc.injOn (hab hw) (B.window_subset hzW) he
    exact (roundForm_eq a b z).symm.trans hw
  have hold := hdom B.shape.old_lt (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
  have hkept := hdom B.shape.kept_lt (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
    (Or.inr ⟨by linarith, by linarith⟩)
  rcases hjp with rfl | rfl
  · -- the thin slid circle: below the old one only left of the band
    left
    rw [thinFamily_slid, range_comp] at hj
    obtain ⟨w, hw, he⟩ := hj
    obtain rfl : w = z := by
      refine B.isDisc.injOn (B.window_subset ?_) (B.window_subset hzW) (he.trans hze.symm)
      obtain ⟨u, rfl⟩ := hw
      exact P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩
        ⟨u, by simp [thinCurve, movingProfile, profileMap]⟩
    have hthin := ((mem_range_profileCurve_iff
      (show B.shape.oldLeft + η < B.shape.keptRight + η by linarith)
      (fun x _ => P.slidProfile_pos x) _).1 hw).2
    rcases hip with rfl | rfl
    swap
    · exfalso
      have hc := hon hkept ((range_coreCurve_round (B := B)).2 ▸ hi)
      have hI := mem_Icc_of_form_nonpos B.shape.kept_lt.le hc.le
      have := P.lt_slid_of_kept (p := B.shape.keptLeft) (q := B.shape.keptRight) (by linarith)
        le_rfl (by linarith) hI
      linarith
    have hc := hon hold ((range_coreCurve_round (B := B)).1 ▸ hi)
    have hI := mem_Icc_of_form_nonpos B.shape.old_lt.le hc.le
    have hleft : z.re ≤ B.shape.oldRight + ν * η - 2 * thinSigma B ν := by
      by_contra! hle
      linarith [lt_slid_of_ge P hI hle.le]
    have hprof := P.isThinShape.mul_thinProfile_of_le (h := √ν * outWidth B) hleft
    unfold slidProfile at hthin
    have hkey : η * ((1 + ν) * x - (B.shape.oldRight + ν * B.shape.oldLeft) - ν * η) = 0 := by
      rw [← hx]
      nlinarith [hprof, hthin, hc]
    rw [eq_div_iff hν.ne']
    rcases mul_eq_zero.1 hkey with h | h
    · exact absurd h hη0.ne'
    · linarith
  · right
    rw [thinFamily_kept, range_comp, range_roundCurve (by linarith)] at hj
    have h1 := hon (hdom (by linarith) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      (Or.inr ⟨by linarith, by linarith⟩)) hj
    rcases hip with rfl | rfl
    · exfalso
      have hc := hon hold ((range_coreCurve_round (B := B)).1 ▸ hi)
      have hI := mem_Icc_of_form_nonpos B.shape.old_lt.le hc.le
      have hI' := mem_Icc_of_form_nonpos
        (show B.shape.keptLeft + η / 2 ≤ B.shape.keptRight + η / 2 by linarith) h1.le
      linarith [hI.2, hI'.1]
    have hc := hon hkept ((range_coreCurve_round (B := B)).2 ▸ hi)
    have hkey : η * (B.shape.keptLeft + B.shape.keptRight - 2 * x + η / 2) = 0 := by
      rw [← hx]
      nlinarith [h1, hc]
    rcases mul_eq_zero.1 hkey with h | h
    · exact absurd h hη0.ne'
    · linarith

omit [CompactSpace S] in
/-- The zeros of the sine on the cores off the pants are corners of the thin slide. -/
theorem shell_mem_thinCorners {l : Fin d} (hs : l ≠ B.slid) (hk : l ≠ B.kept) {u : ℝ}
    (hu : Real.sin u = 0) : B.shell l (u, 0) ∈ thinCorners B := by
  obtain ⟨k, rfl⟩ := Real.sin_eq_zero_iff.1 hu
  have hper := B.isBandFamily_shell.isBandSystem.periodic l 0
  refine mem_iUnion.2 ⟨l, ?_⟩
  obtain ⟨j, rfl | rfl⟩ := k.even_or_odd'
  · refine ⟨0, by simp [cornerAngles, hs, hk], ?_⟩
    have h := hper.int_mul j 0
    simp only [zero_add] at h
    show B.shell l (0, 0) = _
    rw [← h]
    congr 2
    push_cast
    ring
  · refine ⟨Real.pi, by simp [cornerAngles, hs, hk], ?_⟩
    have h := hper.int_mul j Real.pi
    show B.shell l (Real.pi, 0) = _
    rw [← h]
    congr 2
    push_cast
    ring

/-- **The thin family misses given crossings with the cores** for small displacements, when the
corners of the slide are not among them. -/
theorem eventually_disjoint_thinFamily {X : Set S} (hX : X.Finite)
    (hXb : X ⊆ circleSet B.coreCurve) (hfix : Disjoint (thinCorners B) X) {ν : ℝ}
    (hν : 0 < ν) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η → Disjoint X (circleSet (thinFamily B ν η)) := by
  choose e₁ e₂ he using fun p : X => exists_two_displacements hν (hXb p.2)
    fun l hs hk u hu h => disjoint_left.1 hfix (shell_mem_thinCorners hs hk hu) (h ▸ p.2)
  have : Finite X := hX.to_subtype
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((((finite_range e₁).union (finite_range e₂)).sdiff (t := {0})).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl)] with η hη hne P
  refine disjoint_left.2 fun p hp hpc => hne ⟨?_, (ne_of_gt hη : η ≠ 0)⟩
  rcases he ⟨p, hp⟩ η P hpc with h | h
  · exact Or.inl ⟨_, h.symm⟩
  · exact Or.inr ⟨_, h.symm⟩

end FarFloer.Signs

end
