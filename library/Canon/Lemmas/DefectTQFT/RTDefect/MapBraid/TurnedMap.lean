/-
Maps of the sphere carry paths around marked points to such paths.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Turned
import Canon.Lemmas.Topology.SpherePolarLift

/-!
# Paths around marked points under maps

A homeomorphism of the sphere that is isotopic to the identity and carries the marked point `j` to
`j'` carries paths that turn around `j` to paths that turn around `j'`.

## Main definition and results

* `DefectTQFT.RTDefect.IsPolarLift G j j' ρ Λ`: the homeomorphism `G` in polar coordinates.
* `DefectTQFT.RTDefect.exists_isPolarLift`,
  `DefectTQFT.RTDefect.IsPolarLift.isAbout_map`: these paths.
-/

open CategoryTheory Set Filter Topology
open scoped OnePoint unitInterval

noncomputable section

namespace DefectTQFT.RTDefect

variable {N : ℕ} {G : OnePoint ℂ ≃ₜ OnePoint ℂ} {j j' : Fin N} {ρ : ℝ} {Λ : ℂ → ℂ}

/-- The map `Λ` is the homeomorphism `G` of the sphere in polar coordinates around the marked points
`j` and `j'`, on a disc with the radius `exp ρ`.  The real part is the logarithm of the distance and
the imaginary part is the angle. -/
structure IsPolarLift (G : OnePoint ℂ ≃ₜ OnePoint ℂ) (j j' : Fin N) (ρ : ℝ) (Λ : ℂ → ℂ) : Prop where
  nonpos : ρ ≤ 0
  continuous : Continuous Λ
  add_two_pi : ∀ w, Λ (w + 2 * Real.pi * Complex.I) = Λ w + 2 * Real.pi * Complex.I
  apply_eq : ∀ w : ℂ, w.re < ρ → G ((j + Complex.exp w : ℂ)) = ((j' + Complex.exp (Λ w) : ℂ))
  re_neg : ∀ w : ℂ, w.re < ρ → (Λ w).re < 0

/-- Homeomorphisms that are isotopic to the identity turn counterclockwise. -/
theorem exists_isPolarLift (hG : Homeomorph.IsotopicThrough ⊤ 1 G)
    (hj : G ((j : ℂ) : OnePoint ℂ) = ((j' : ℂ) : OnePoint ℂ)) {s : ℝ} (hs : s ≤ 0) :
    ∃ ρ ≤ s, ∃ Λ, IsPolarLift G j j' ρ Λ ∧ ∀ w : ℂ, w.re < ρ → (Λ w).re < s := by
  have hnear : ∀ᶠ z : ℂ in 𝓝 (j : ℂ),
      G z ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (j' : ℂ) (Real.exp s) :=
    (G.continuous.comp OnePoint.continuous_coe).continuousAt.eventually
      ((OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds
        ⟨j', Metric.mem_ball_self (Real.exp_pos s), hj.symm⟩)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hnear
  have hmem {w : ℂ} (hw : w.re < min s (Real.log ε)) :
      G (j + Complex.exp w : ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (j' : ℂ) (Real.exp s) := by
    refine h ?_
    rw [dist_self_add_left, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hε]
    exact hw.trans_le (min_le_right _ _)
  obtain ⟨Λ, hΛ, hturn, he⟩ := Homeomorph.exists_polarLift hG hj
    (ρ := min s (Real.log ε) - 1) fun w hw => by
      obtain ⟨z, -, hz⟩ := hmem (w := w) (by linarith)
      exact hz ▸ OnePoint.coe_ne_infty z
  have hlt {w : ℂ} (hw : w.re < min s (Real.log ε) - 1) : (Λ w).re < s := by
    obtain ⟨z, hz, hz'⟩ := hmem (w := w) (by linarith)
    rw [he w hw.le] at hz'
    obtain rfl := OnePoint.coe_injective hz'
    rwa [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_exp, Real.exp_lt_exp] at hz
  have hρ : min s (Real.log ε) - 1 ≤ s := by linarith [min_le_left s (Real.log ε)]
  exact ⟨_, hρ, Λ, ⟨hρ.trans hs, hΛ, hturn, fun w hw => he w hw.le, fun w hw =>
    (hlt hw).trans_le hs⟩, fun w => hlt⟩

namespace IsPolarLift

variable (hΛ : IsPolarLift G j j' ρ Λ)

include hΛ

/-- Smaller discs. -/
theorem mono {ρ' : ℝ} (h : ρ' ≤ ρ) : IsPolarLift G j j' ρ' Λ :=
  ⟨h.trans hΛ.nonpos, hΛ.continuous, hΛ.add_two_pi, fun w hw => hΛ.apply_eq w (hw.trans_le h),
    fun w hw => hΛ.re_neg w (hw.trans_le h)⟩

/-- Points close to `j` in polar coordinates around its image. -/
theorem exists_polar {g : C(Unmarked N, Unmarked N)} (hg : ∀ a, (g a : OnePoint ℂ) = G a)
    {x : polarStrip} (hx : x.1.1 < Real.exp ρ) : ∃ h, g (polar j x) =
      polar j' ⟨(Real.exp (Λ (Real.log x.1.1 + x.1.2 * Complex.I)).re,
        (Λ (Real.log x.1.1 + x.1.2 * Complex.I)).im), h⟩ := by
  have hw : (Real.log x.1.1 + x.1.2 * Complex.I : ℂ).re < ρ := by
    simpa using (Real.log_lt_iff_lt_exp x.2.1.1).2 hx
  refine ⟨⟨⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (hΛ.re_neg _ hw)⟩, mem_univ _⟩,
    Subtype.ext ((hg _).trans ?_)⟩
  have h := hΛ.apply_eq _ hw
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log x.2.1.1] at h
  refine h.trans (congrArg (fun z : ℂ => ((j' + z : ℂ) : OnePoint ℂ)) ?_)
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- Paths that turn around `j` close to it go to paths that turn around `j'`. -/
theorem isAbout_map {g : C(Unmarked N, Unmarked N)} (hg : ∀ a, (g a : OnePoint ℂ) = G a)
    {x y : polarStrip} (hx : x.1.1 < Real.exp ρ) (hy : y.1.1 < Real.exp ρ)
    {γ : Path.Homotopic.Quotient (polar j x) (polar j y)} (hγ : IsAbout j x.1.2 y.1.2 γ) :
    IsAbout j' (Λ (Real.log x.1.1 + x.1.2 * Complex.I)).im
      (Λ (Real.log y.1.1 + y.1.2 * Complex.I)).im (γ.map g) := by
  have hm (t : I) : Path.segment x.1 y.1 t ∈ Ioo 0 (min 1 (Real.exp ρ)) ×ˢ (univ : Set ℝ) := by
    have hc : Convex ℝ (Ioo 0 (min 1 (Real.exp ρ)) ×ˢ (univ : Set ℝ)) :=
      (convex_Ioo _ _).prod convex_univ
    refine hc.segment_subset ⟨⟨x.2.1.1, lt_min x.2.1.2 hx⟩, mem_univ _⟩
      ⟨⟨y.2.1.1, lt_min y.2.1.2 hy⟩, mem_univ _⟩ ?_
    rw [← Path.range_segment]
    exact mem_range_self t
  let q : Path x y := ⟨⟨fun t => ⟨Path.segment x.1 y.1 t, ⟨(hm t).1.1,
    (hm t).1.2.trans_le (min_le_left _ _)⟩, mem_univ _⟩,
      (Path.segment x.1 y.1).continuous.subtype_mk _⟩,
        Subtype.ext (Path.segment x.1 y.1).source, Subtype.ext (Path.segment x.1 y.1).target⟩
  obtain rfl : γ = .mk (q.map (polar j).continuous) :=
    hγ.eq ⟨_, rfl, q.toContinuousMap, by simp, by simp, fun t => rfl⟩
  have hq (t : I) : (q t).1.1 < Real.exp ρ := (hm t).1.2.trans_le (min_le_right _ _)
  choose h h' using fun t => hΛ.exists_polar hg (hq t)
  have hw : Continuous fun t => (Λ (Real.log (q t).1.1 + (q t).1.2 * Complex.I)) := by
    have h₁ : Continuous fun t => Real.log (q t).1.1 :=
      Continuous.log (by fun_prop) fun t => (q t).2.1.1.ne'
    exact hΛ.continuous.comp (by fun_prop)
  refine ⟨_, rfl, ⟨fun t => ⟨_, h t⟩, Continuous.subtype_mk ((Real.continuous_exp.comp
    (Complex.continuous_re.comp hw)).prodMk (Complex.continuous_im.comp hw)) _⟩, ?_, ?_, h'⟩
  · simp
  · simp

end IsPolarLift

end DefectTQFT.RTDefect
