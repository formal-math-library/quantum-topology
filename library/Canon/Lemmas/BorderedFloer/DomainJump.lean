/-
The jump of the domain of a curve across a β-circle.
-/
import Canon.Lemmas.BorderedFloer.DomainCount
import Canon.Lemmas.RiemannSurface.PairFunction
import Canon.Lemmas.Topology.CircleLog
import Mathlib.Analysis.Real.Cardinality

/-!
# The jump of a domain across a β-circle

Let a β-circle be parametrised by angles and lift the line of a curve over it to the angles.  For
two points next to a point of the circle off the α-curves the difference of the multiplicities is
read from the lift alone: with `h` a function with a zero at one point and a pole at the other,
it is the difference at the two limits of the lift of a logarithm of `h` along the circle, each
corrected by the principal logarithm there.

## Main results

* `BorderedFloer.DomainJump.exists_lift`: the lift and its limits at the generators.
* `BorderedFloer.DomainJump.exists_sub_eq_increment`: the jump.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.DomainJump

open DomainCount ChartPair

/-- A continuous real function whose image on the circle converges converges. -/
theorem exists_tendsto_of_circleExp {A : ℝ → ℝ} (hA : Continuous A) {s : Circle}
    (h : Tendsto (fun t => Circle.exp (A t)) atTop (𝓝 s)) :
    ∃ θ, Circle.exp θ = s ∧ Tendsto A atTop (𝓝 θ) := by
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective s
  have hπ := Real.pi_pos
  have hopen : ∀ ε > 0, Circle.exp '' Metric.ball θ₀ ε ∈ 𝓝 (Circle.exp θ₀) := fun ε hε =>
    (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ Metric.isOpen_ball).mem_nhds
      (mem_image_of_mem _ (Metric.mem_ball_self hε))
  -- the nearest turn
  set g : ℝ → ℝ := fun t => (A t - θ₀) / (2 * π) + 1 / 2 with hg
  have hnear : ∀ ε > 0, ε ≤ 1 → ∀ t, Circle.exp (A t) ∈ Circle.exp '' Metric.ball θ₀ ε →
      |A t - (θ₀ + ⌊g t⌋ * (2 * π))| < ε ∧ g t ∈ Ioo (⌊g t⌋ : ℝ) (⌊g t⌋ + 1) := by
    rintro ε hε hε1 t ⟨θ, hθ, he⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he.symm
    rw [Metric.mem_ball, Real.dist_eq] at hθ
    obtain ⟨h1, h2⟩ := abs_lt.1 hθ
    have h3 := Real.two_le_pi
    have hgt : g t = (θ - θ₀) / (2 * π) + 1 / 2 + m := by
      rw [hg]; simp only [hm]; field_simp; ring
    have hlo : -(1 / 2) < (θ - θ₀) / (2 * π) := by rw [lt_div_iff₀ (by positivity)]; linarith
    have hhi : (θ - θ₀) / (2 * π) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have hfl : ⌊g t⌋ = m := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    rw [hfl]
    exact ⟨by rw [hm, abs_lt]; constructor <;> linarith, by linarith, by linarith⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h.eventually_mem (hopen 1 one_pos))
  have hconst : ∀ t ≥ T, ⌊g t⌋ = ⌊g T⌋ := by
    intro t ht
    refine isPreconnected_Ici.constant (f := fun t => ⌊g t⌋) (fun a ha => ?_) ht self_mem_Ici
    refine (continuousWithinAt_const (b := ⌊g a⌋)).congr_of_eventuallyEq ?_ rfl
    have hga : ContinuousAt g a := by
      rw [hg]; fun_prop
    filter_upwards [nhdsWithin_le_nhds (hga.eventually (Ioo_mem_nhds
      (hnear 1 one_pos le_rfl a (hT a ha)).2.1 (hnear 1 one_pos le_rfl a (hT a ha)).2.2))]
      with b hb
    exact Int.floor_eq_iff.2 ⟨hb.1.le, hb.2⟩
  refine ⟨θ₀ + ⌊g T⌋ * (2 * π), Circle.exp_eq_exp.2 ⟨⌊g T⌋, rfl⟩,
    Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [h.eventually_mem (hopen (min ε 1) (lt_min hε one_pos)), eventually_ge_atTop T]
    with t ht htT
  have := (hnear _ (lt_min hε one_pos) (min_le_right _ _) t ht).1
  rw [hconst t htT] at this
  rw [Real.dist_eq]
  exact this.trans_le (min_le_left _ _)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- The point of the β-circle at an angle. -/
abbrev circlePoint (j : Fin H.genus) (θ : ℝ) : H.Surface :=
  H.beta j (Circle.exp θ)

/-- The β-circle is continuous in the angle. -/
theorem continuous_circlePoint (j : Fin H.genus) : Continuous (circlePoint (H := H) j) :=
  (H.circle_spec.1 j).1.isEmbedding.continuous.comp Circle.exp.continuous

variable (h : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v)
include h

/-- **The lift.** The line of a curve over a β-circle lifts to the angles, with limits at angles of
the points of the generators. -/
theorem exists_lift (j : Fin H.genus) :
    ∃ (Q : ℝ → X) (A : ℝ → ℝ) (θx θy : ℝ), Continuous Q ∧
      (∀ t : ℝ, Q t ∉ Pm ∪ Pp ∧ v (Q t) = t * Complex.I ∧ u (Q t) ∈ range (H.beta j)) ∧
      Continuous A ∧ (∀ t, circlePoint j (A t) = u (Q t)) ∧
      Tendsto A atBot (𝓝 θx) ∧ Tendsto A atTop (𝓝 θy) ∧
      circlePoint j θx ∈ x.1 ∧ circlePoint j θy ∈ y.1 := by
  obtain ⟨Q, hQc, hQ⟩ := BetaCollar.exists_betaPath h j
  have hemb := (H.circle_spec.1 j).1.isEmbedding
  choose ψ hψ using fun t => (hQ t).2.2
  have hψc : Continuous ψ := hemb.continuous_iff.2 (by
    rw [show H.beta j ∘ ψ = u ∘ Q from funext hψ]; exact h.continuous.1.comp hQc)
  obtain ⟨L, hLc, hL⟩ := CircleLog.exists_continuous_log (A := ℝ)
    (fun t => (ψ t : ℂ)) (continuous_subtype_val.comp hψc) fun t => Circle.coe_ne_zero _
  set A : ℝ → ℝ := fun t => (L t).im
  have hA : ∀ t, Circle.exp (A t) = ψ t := fun t => Subtype.ext <| by
    have h1 : Complex.exp (L t) = (ψ t : ℂ) := hL t
    have hre : (L t).re = 0 := by
      have := congrArg norm h1
      rwa [Complex.norm_exp, Circle.norm_coe, Real.exp_eq_one_iff] at this
    rw [Circle.coe_exp, ← h1]
    congr 1
    exact Complex.ext (by simp [hre]) (by simp [A])
  have hAc : Continuous A := Complex.continuous_im.comp hLc
  obtain ⟨η, hη⟩ := (y.2.2.1 j).exists
  obtain ⟨ξ, hξ⟩ := (x.2.2.1 j).exists
  obtain ⟨sy, hsy⟩ := hη.2
  obtain ⟨sx, hsx⟩ := hξ.2
  have hty : Tendsto (fun t => Circle.exp (A t)) atTop (𝓝 sy) := by
    rw [hemb.tendsto_nhds_iff, hsy, tendsto_def]
    intro N hN
    filter_upwards [BetaCollar.eventually_mem_top h j hQ hη hN] with t ht
    show H.beta j (Circle.exp (A t)) ∈ N
    rw [hA, hψ]
    exact ht
  have htx : Tendsto (fun t => Circle.exp (A (-t))) atTop (𝓝 sx) := by
    rw [hemb.tendsto_nhds_iff, hsx, tendsto_def]
    intro N hN
    filter_upwards [tendsto_neg_atTop_atBot.eventually
      (BetaCollar.eventually_mem_bot h j hQ hξ hN)] with t ht
    show H.beta j (Circle.exp (A (-t))) ∈ N
    rw [hA, hψ]
    exact ht
  obtain ⟨θy, hθy, hly⟩ := exists_tendsto_of_circleExp hAc hty
  obtain ⟨θx, hθx, hlx⟩ :=
    exists_tendsto_of_circleExp (A := fun t => A (-t)) (hAc.comp continuous_neg) htx
  refine ⟨Q, A, θx, θy, hQc, hQ, hAc, fun t => by rw [circlePoint, hA, hψ], ?_, hly,
    by rw [circlePoint, hθx, hsx]; exact hξ.1, by rw [circlePoint, hθy, hsy]; exact hη.1⟩
  simpa [Function.comp_def] using hlx.comp tendsto_neg_atBot_atTop

/-- Off the curves only inner points of the source are sent. -/
theorem mem_interior_of_notMem {q : X} (hq : u q ∉ H.alphaSet ∪ H.betaSet) :
    q ∈ (𝓡∂ 2).interior X ∧ u q ∉ x.1 := by
  refine ⟨?_, fun hx => hq (.inl (x.2.1 hx).1.1)⟩
  by_contra hb
  have hbd : q ∈ (𝓡∂ 2).boundary X := by rwa [← (𝓡∂ 2).compl_interior]
  by_cases hP : q ∈ Pm ∪ Pp ∪ E
  · rcases hP with (hP | hP) | hP
    · exact hq (.inl (x.2.1 (h.asymptotic.1.2 ▸ mem_image_of_mem u hP)).1.1)
    · exact hq (.inl (y.2.1 (h.asymptotic.2.2 ▸ mem_image_of_mem u hP)).1.1)
    · exact hq (.inl (.inl (.inl ((h.eq_puncture_iff q).2 hP))))
  · rcases h.boundary q ⟨hbd, hP⟩ with h1 | h1
    exacts [hq (.inl h1.2), hq (.inr h1.2)]

/-- Over a point of a β-circle off the α-curves the boundary of the source is on the line. -/
theorem eq_line_of_mem_boundary {j : Fin H.genus} {Q : ℝ → X}
    (hQ : ∀ t : ℝ, Q t ∉ Pm ∪ Pp ∧ v (Q t) = t * Complex.I ∧ u (Q t) ∈ range (H.beta j)) {q : X}
    (hq : u q ∈ range (H.beta j)) (hα : u q ∉ H.alphaSet) (hb : q ∈ (𝓡∂ 2).boundary X) :
    q = Q (v q).im := by
  have hP : q ∉ Pm ∪ Pp ∪ E := by
    rintro ((hP | hP) | hP)
    · exact hα (x.2.1 (h.asymptotic.1.2 ▸ mem_image_of_mem u hP)).1.1
    · exact hα (y.2.1 (h.asymptotic.2.2 ▸ mem_image_of_mem u hP)).1.1
    · exact hα (.inl (.inl ((h.eq_puncture_iff q).2 hP)))
  rcases h.boundary q ⟨hb, hP⟩ with h1 | h1
  · exact absurd h1.2 hα
  · exact ((h.monotone (v q).im).1 j).unique ⟨fun h' => hP (.inl h'), Complex.ext
      (by simp [h1.1]) (by simp), hq⟩ ⟨(hQ _).1, (hQ _).2.1, (hQ _).2.2⟩

variable (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J) (hpos : IsPositive J)
include hJ hpos

/-- The points off the curves of which the curve takes each value finitely often. -/
theorem finite_fibre_off {z : H.Surface} (hz : z ∉ H.alphaSet ∪ H.betaSet) :
    (u ⁻¹' {z}).Finite := by
  have := h.source.1
  have := h.source.2
  have hf := DomainCount.finite_fibre (K := univ) (z := z) isCompact_univ h.continuous.1
    fun q _ hq => by
      obtain ⟨hi, hx⟩ := mem_interior_of_notMem h (q := q) (by rw [hq]; exact hz)
      exact (eventually_isSimple h hJ hpos hi hx).mono fun r hr => hq ▸ hr.1
  simpa using hf

/-- **The jump.** Next to a point of a β-circle off the α-curves the difference of the
multiplicities at two points is the difference at the two limits of the lift of a logarithm of
their pair function along the circle, corrected by the principal logarithms there. -/
theorem exists_sub_eq_increment {j : Fin H.genus} {Q : ℝ → X} {A : ℝ → ℝ} {θx θy : ℝ}
    (hQc : Continuous Q)
    (hQ : ∀ t : ℝ, Q t ∉ Pm ∪ Pp ∧ v (Q t) = t * Complex.I ∧ u (Q t) ∈ range (H.beta j))
    (hAc : Continuous A) (hA : ∀ t, circlePoint j (A t) = u (Q t))
    (hAx : Tendsto A atBot (𝓝 θx)) (hAy : Tendsto A atTop (𝓝 θy))
    (hθx : circlePoint j θx ∈ x.1) (hθy : circlePoint j θy ∈ y.1)
    {n : H.Surface → ℤ} (hn : H.IsDomain u n)
    {b : H.Surface} (hb : b ∈ range (H.beta j)) (hbα : b ∉ H.alphaSet)
    {p₀ : H.Surface} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : Metric.closedBall c r ⊆ (chartAt ℂ p₀).target) (hbs : b ∈ (chartAt ℂ p₀).source)
    (hbc : ‖chartAt ℂ p₀ b - c‖ < r / 16) :
    ∃ ρ > 0, ∃ B : Set H.Surface, B.Countable ∧ ∀ a a' : ℂ, a ≠ a' →
      ‖a - chartAt ℂ p₀ b‖ < ρ → ‖a' - chartAt ℂ p₀ b‖ < ρ →
      (chartAt ℂ p₀).symm a ∉ H.alphaSet ∪ H.betaSet ∪ B →
      (chartAt ℂ p₀).symm a' ∉ H.alphaSet ∪ H.betaSet ∪ B →
      ∀ L : ℝ → ℂ, Continuous L →
        (∀ θ, Complex.exp (L θ) = pairFunction (chartAt ℂ p₀) c r a a' (circlePoint j θ)) →
        ((n ((chartAt ℂ p₀).symm a) - n ((chartAt ℂ p₀).symm a') : ℤ) : ℂ) * (2 * π * Complex.I) =
          (L θx - Complex.log (pairFunction (chartAt ℂ p₀) c r a a' (circlePoint j θx))) -
            (L θy - Complex.log (pairFunction (chartAt ℂ p₀) c r a a' (circlePoint j θy))) := by
  classical
  have := h.source.1
  have := h.source.2
  set φ₀ := chartAt ℂ p₀ with hφ₀
  set β₀ := φ₀ b with hβ₀
  have hbx : b ∉ x.1 := fun hx => hbα (x.2.1 hx).1.1
  have hby : b ∉ y.1 := fun hy => hbα (y.2.1 hy).1.1
  -- near the limits the lift stays away from `b`
  obtain ⟨ε, hε, hεb⟩ : ∃ ε > 0, ∀ θ, |θ - θx| ≤ ε ∨ |θ - θy| ≤ ε → circlePoint j θ ≠ b := by
    have hev : ∀ θ₀, circlePoint j θ₀ ≠ b → ∀ᶠ θ in 𝓝 θ₀, circlePoint j θ ≠ b := fun θ₀ hθ₀ =>
      (continuous_circlePoint j).continuousAt.eventually_ne hθ₀
    obtain ⟨ε₁, hε₁, h₁⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hev θx fun e => hbx (e ▸ hθx))
    obtain ⟨ε₂, hε₂, h₂⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hev θy fun e => hby (e ▸ hθy))
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun θ hθ => ?_⟩
    rcases hθ with hθ | hθ
    · exact h₁ (Metric.mem_closedBall.2 ((Real.dist_eq _ _).trans_le (hθ.trans (min_le_left _ _))))
    · exact h₂ (Metric.mem_closedBall.2 ((Real.dist_eq _ _).trans_le (hθ.trans (min_le_right _ _))))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hAy ε hε).and
    ((tendsto_neg_atTop_atBot.eventually (Metric.tendsto_nhds.1 hAx ε hε))))
  set T := max T₁ 1 with hT
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have htail : ∀ t, T ≤ |t| → circlePoint j (A t) ≠ b := fun t ht => hεb _ <| by
    rcases abs_choice t with e | e <;> rw [e] at ht
    · exact .inr ((Real.dist_eq _ _).symm.trans_le (hT₁ t ((le_max_left _ _).trans ht)).1.le)
    · have := (hT₁ (-t) ((le_max_left _ _).trans ht)).2
      rw [neg_neg] at this
      exact .inl ((Real.dist_eq _ _).symm.trans_le this.le)
  -- the collar, and a rectangle whose outer sides miss `b`
  obtain ⟨δ₀, hδ₀, hδ₀1, φ, hφc, hφv, hφQ, hφo⟩ := BetaCollar.exists_collar h j hQc hQ T
  set g : ℂ → H.Surface := u ∘ φ with hg
  have hgc : ContinuousOn g (Icc 0 δ₀ ×ℂ Icc (-T) T) := h.continuous.1.comp_continuousOn hφc
  have hcorner : ∀ t : ℝ, |t| = T → g (t * Complex.I) ≠ b := fun t ht => by
    have htI : t ∈ Icc (-T) T := abs_le.1 ht.le
    show u (φ _) ≠ b
    rw [hφQ t htI, ← hA]
    exact htail t ht.ge
  have hbad : ({q | q ∈ (𝓡∂ 2).interior X ∧ u q = b}).Countable :=
    countable_fibre h hJ hpos hbx
  obtain ⟨δ, hδ, hδle, hright, hhor⟩ : ∃ δ > 0, δ ≤ δ₀ ∧
      (∀ t ∈ Icc (-T) T, g ((δ : ℂ) + t * Complex.I) ≠ b) ∧
      ∀ s ∈ Icc 0 δ, g ((s : ℂ) + T * Complex.I) ≠ b ∧
        g ((s : ℂ) + (-T : ℝ) * Complex.I) ≠ b := by
    have hline : ∀ t : ℝ, |t| = T → ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) η, s ≤ δ₀ →
        g ((s : ℂ) + t * Complex.I) ≠ b := fun t ht => by
      have hγ : ContinuousWithinAt (fun s : ℝ => g ((s : ℂ) + t * Complex.I)) (Icc 0 δ₀) 0 :=
        (hgc.comp (by fun_prop) fun s hs => Complex.mem_reProdIm.2
          ⟨by simpa using hs, by simpa using abs_le.1 ht.le⟩) 0 ⟨le_rfl, hδ₀.le⟩
      obtain ⟨η, hη, hη'⟩ := Metric.mem_nhdsWithin_iff.1
        (hγ.eventually_ne (by simpa using hcorner t ht))
      refine ⟨η / 2, half_pos hη, fun s hs hs' => hη' ⟨?_, hs.1, hs'⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2]
    obtain ⟨η₁, hη₁, h₁⟩ := hline T (abs_of_pos hT0)
    obtain ⟨η₂, hη₂, h₂⟩ := hline (-T) (by rw [abs_neg, abs_of_pos hT0])
    set M := min (min η₁ η₂) δ₀
    have hM : 0 < M := lt_min (lt_min hη₁ hη₂) hδ₀
    obtain ⟨δ, hδ, hδn⟩ : ∃ δ ∈ Ioc 0 M, δ ∉ (fun q => (v q).re) ''
        {q | q ∈ (𝓡∂ 2).interior X ∧ u q = b} := by
      by_contra hall
      refine hM.not_ge (Cardinal.Real.Ioc_countable_iff.1 ((hbad.image (fun q => (v q).re)).mono fun s hs => ?_))
      by_contra hs'
      exact hall ⟨s, hs, hs'⟩
    refine ⟨δ, hδ.1, hδ.2.trans (min_le_right _ _), fun t ht he => hδn ?_, fun s hs => ?_⟩
    · have hw : (δ : ℂ) + t * Complex.I ∈ Icc 0 δ₀ ×ℂ Icc (-T) T := Complex.mem_reProdIm.2
        ⟨by simpa using ⟨hδ.1.le, hδ.2.trans (min_le_right _ _)⟩, by simpa using ht⟩
      refine ⟨φ _, ⟨?_, he⟩, by show (v (φ _)).re = δ; rw [(hφv _ hw).2]; simp⟩
      have hre : (v (φ ((δ : ℂ) + t * Complex.I))).re = δ := by rw [(hφv _ hw).2]; simp
      refine BetaCollar.mem_interior_of_re_mem_Ioo h (hφv _ hw).1 ?_
      rw [hre]
      exact ⟨hδ.1, lt_of_le_of_lt (hδ.2.trans (min_le_right _ _)) hδ₀1⟩
    · have hs' : s ≤ δ₀ := hs.2.trans (hδ.2.trans (min_le_right _ _))
      refine ⟨h₁ s ⟨hs.1, ?_⟩ hs', h₂ s ⟨hs.1, ?_⟩ hs'⟩
      · exact hs.2.trans (hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _)))
      · exact hs.2.trans (hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _)))
  set R : Set ℂ := Icc 0 δ ×ℂ Icc (-T) T
  have hR : R ⊆ Icc 0 δ₀ ×ℂ Icc (-T) T := fun w hw =>
    Complex.mem_reProdIm.2 ⟨Icc_subset_Icc_right hδle (Complex.mem_reProdIm.1 hw).1,
      (Complex.mem_reProdIm.1 hw).2⟩
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  set R' : Set ℂ := {w | 0 < w.re ∧ w.re < δ ∧ -T < w.im ∧ w.im < T}
  have hR'o : IsOpen R' := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))
  have hR'R : R' ⊆ R := fun w hw =>
    Complex.mem_reProdIm.2 ⟨⟨hw.1.le, hw.2.1.le⟩, hw.2.2.1.le, hw.2.2.2.le⟩
  have hgs : CauchyTransform.IsSurfaceCurveOn J g id R' :=
    BetaCollar.isSurfaceCurveOn_comp h hJ hpos hR'o
      (fun w hw => ⟨hw.1, hw.2.1.trans_le (hδle.trans hδ₀1.le)⟩)
      (hφc.mono (hR'R.trans hR)) (fun w hw => hφv w (hR (hR'R hw))) fun t ht hto => by
        rw [show t = t ∩ {w : ℂ | 0 ≤ w.re} from
          (inter_eq_left.2 fun w hw => (ht hw).1.le).symm]
        exact hφo t hto fun w hw => hR (hR'R (ht hw.1))
  -- the part of the source outside the rectangle
  set s₀ : Set ℂ := {w | w.re < δ ∧ -T < w.im ∧ w.im < T}
  have hs₀R : s₀ ∩ {w | 0 ≤ w.re} ⊆ R := fun w hw =>
    Complex.mem_reProdIm.2 ⟨⟨hw.2, hw.1.1.le⟩, hw.1.2.1.le, hw.1.2.2.le⟩
  have hO : IsOpen (φ '' (s₀ ∩ {w | 0 ≤ w.re})) := hφo _
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))
    (hs₀R.trans hR)
  set K : Set X := (φ '' (s₀ ∩ {w | 0 ≤ w.re}))ᶜ
  have hK : IsCompact K := hO.isClosed_compl.isCompact
  have hφR : IsClosed (φ '' R) := (hRc.image_of_continuousOn (hφc.mono hR)).isClosed
  have hsides : ∀ w ∈ R, w ∉ s₀ → g w ≠ b := fun w hw hw' => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Complex.mem_reProdIm.1 hw
    rcases h2.lt_or_eq with h2' | h2'
    · rcases h3.lt_or_eq with h3' | h3'
      · rcases h4.lt_or_eq with h4' | h4'
        · exact absurd ⟨h2', h3', h4'⟩ hw'
        · have := (hhor w.re ⟨h1, h2⟩).1
          rwa [← h4', Complex.re_add_im] at this
      · have := (hhor w.re ⟨h1, h2⟩).2
        rwa [h3', Complex.re_add_im] at this
    · have := hright w.im ⟨h3, h4⟩
      rwa [← h2', Complex.re_add_im] at this
  have hKb : ∀ q ∈ K, u q = b → K ∈ 𝓝 q ∧ q ∈ (𝓡∂ 2).interior X := fun q hqK hqb => by
    constructor
    · by_cases hq : q ∈ φ '' R
      · obtain ⟨w, hw, rfl⟩ := hq
        refine absurd hqb (hsides w hw fun hw' => hqK ⟨w, ⟨hw', ?_⟩, rfl⟩)
        exact (Complex.mem_reProdIm.1 hw).1.1
      · exact mem_of_superset (hφR.isOpen_compl.mem_nhds hq)
          (compl_subset_compl.2 (image_mono hs₀R))
    · by_contra hi
      have hbd : q ∈ (𝓡∂ 2).boundary X := by rwa [← (𝓡∂ 2).compl_interior]
      have hqQ := eq_line_of_mem_boundary h hQ (hqb ▸ hb) (hqb ▸ hbα) hbd
      set t := (v q).im
      rcases lt_or_ge |t| T with ht | ht
      · obtain ⟨h1, h2⟩ := abs_lt.1 ht
        refine hqK ⟨(t : ℂ) * Complex.I, ⟨⟨by simpa using hδ, by simpa using h1, by simpa using h2⟩,
          by simp⟩, ?_⟩
        rw [hφQ t ⟨h1.le, h2.le⟩, ← hqQ]
      · exact htail t ht (by rw [hA, ← hqQ, hqb])
  set G : Set X := {q | q ∈ interior K ∧ q ∈ (𝓡∂ 2).interior X ∧ (IsSimple u q ∨ u q = b)}
  have hG : ∀ q ∈ K, u q = b → q ∈ interior G := fun q hqK hqb => by
    obtain ⟨hKn, hi⟩ := hKb q hqK hqb
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [interior_mem_nhds.2 hKn,
      BorderedRiemannSurface.isOpen_interior.mem_nhds hi,
      eventually_nhdsWithin_iff.1 (eventually_isSimple h hJ hpos hi (hqb ▸ hbx))] with p hp hp' hp''
    refine ⟨hp, hp', ?_⟩
    by_cases e : p = q
    · exact .inr (e ▸ hqb)
    · exact .inl (hp'' e).2
  -- what has to be missed
  set C : Set H.Surface := g '' (R \ s₀) ∪ u '' (K \ interior G) ∪
    circlePoint j '' (Icc (θx - ε) (θx + ε) ∪ Icc (θy - ε) (θy + ε)) with hC
  have hCc : IsCompact C := by
    refine ((((hRc.diff ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))).image_of_continuousOn
          (hgc.mono (sdiff_subset.trans hR))).union
      ((hK.diff isOpen_interior).image h.continuous.1)).union
      ((isCompact_Icc.union isCompact_Icc).image (continuous_circlePoint j)))
  have hbC : b ∉ C := by
    rintro ((⟨w, hw, hwb⟩ | ⟨q, hq, hqb⟩) | ⟨θ, hθ, hθb⟩)
    · exact hsides w hw.1 hw.2 hwb
    · exact hq.2 (hG q hq.1 hqb)
    · refine hεb θ ?_ hθb
      rcases hθ with hθ | hθ
      · exact .inl (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      · exact .inr (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  have hβt : β₀ ∈ φ₀.target := φ₀.map_source hbs
  obtain ⟨ρ₀, hρ₀, hρ₀C⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (φ₀.open_target.mem_nhds hβt)
      ((φ₀.continuousAt_symm hβt).preimage_mem_nhds
        (hCc.isClosed.isOpen_compl.mem_nhds (by rw [hβ₀, φ₀.left_inv hbs]; exact hbC))))
  set ρ := min (ρ₀ / 3) (r / 32)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρ3 : 3 * ρ ≤ ρ₀ := by linarith [min_le_left (ρ₀ / 3) (r / 32)]
  have hρr : ρ ≤ r / 32 := min_le_right _ _
  -- the countably many bad values
  set crit : Set ℂ :=
    {w | w ∈ R' ∧ g w ∉ x.1 ∧ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g w (1 : ℂ) : ℂ) = 0}
  have hcrit : crit.Countable := countable_of_isolated fun w hw => by
    have hne : ¬ ∀ᶠ z in 𝓝 w, g z = g w := fun hc => by
      refine not_eventually_eq h hJ hpos (q := φ w) hw.2.1 ?_
      obtain ⟨N, hN, hNo, hwN⟩ := _root_.mem_nhds_iff.1 (inter_mem hc (hR'o.mem_nhds hw.1))
      have ho := hφo N hNo (inter_subset_left.trans fun z hz => hR (hR'R (hN hz).2))
      filter_upwards [ho.mem_nhds ⟨w, ⟨hwN, hw.1.1.le⟩, rfl⟩] with p hp _
      obtain ⟨z, hz, rfl⟩ := hp
      exact (hN hz.1).1
    filter_upwards [eventually_velocity_ne_zero hgs hw.1 hne] with z hz hz'
    exact hz hz'.2.2
  obtain ⟨-, Bn, hBn, hBn'⟩ := hn
  refine ⟨ρ, hρ, Bn ∪ u '' {q | q ∈ (𝓡∂ 2).interior X ∧ u q ∉ x.1 ∧ ¬ IsSimple u q} ∪ g '' crit,
    (hBn.union ((countable_not_isSimple h hJ hpos).image u)).union (hcrit.image g), ?_⟩
  intro a a' haa ha ha' hz hz' L hLc hL
  set z := φ₀.symm a with hzdef
  set z' := φ₀.symm a' with hz'def
  set F : H.Surface → ℂ := pairFunction φ₀ c r a a'
  have hac : ‖a - c‖ ≤ r / 8 := by
    linarith [norm_sub_le_norm_sub_add_norm_sub a β₀ c]
  have ha'c : ‖a' - c‖ ≤ r / 8 := by
    linarith [norm_sub_le_norm_sub_add_norm_sub a' β₀ c]
  have hat : a ∈ φ₀.target := hc (mem_closedBall_iff_norm.2 (by linarith))
  have ha't : a' ∈ φ₀.target := hc (mem_closedBall_iff_norm.2 (by linarith))
  have hpole : ∀ w, IsPole φ₀ a a' w ↔ w = z ∨ w = z' := fun w => by
    constructor
    · rintro ⟨hw, e | e⟩
      · exact .inl (by rw [hzdef, ← e, φ₀.left_inv hw])
      · exact .inr (by rw [hz'def, ← e, φ₀.left_inv hw])
    · rintro (rfl | rfl)
      · exact ⟨φ₀.map_target hat, .inl (φ₀.right_inv hat)⟩
      · exact ⟨φ₀.map_target ha't, .inr (φ₀.right_inv ha't)⟩
  have hFc : ∀ {s : Set H.Surface}, (∀ w ∈ s, ¬ IsPole φ₀ a a' w) → ContinuousOn F s := fun hs =>
    (continuousOn_pairFunction (φ := φ₀) hr hc).comp
      (f := fun w => ((a, a'), w)) (continuous_const.prodMk continuous_id).continuousOn
      fun w hw => ⟨hac, ha'c, hs w hw⟩
  have hslit : ∀ w ∈ C, F w ∈ Complex.slitPlane := fun w hw =>
    pairFunction_mem_slitPlane fun hws _ => by
      have h1 : ¬ ‖φ₀ w - β₀‖ ≤ ρ₀ := fun hle => by
        have := (hρ₀C (mem_closedBall_iff_norm.2 hle)).2
        rw [mem_preimage, φ₀.left_inv hws] at this
        exact this hw
      have h2 : ‖a - a'‖ ≤ ‖a - β₀‖ + ‖a' - β₀‖ := by
        rw [show a - a' = (a - β₀) - (a' - β₀) by ring]; exact norm_sub_le _ _
      linarith [norm_sub_le_norm_sub_add_norm_sub (φ₀ w) a' β₀]
  have hnpC : ∀ w ∈ C, ¬ IsPole φ₀ a a' w := fun w hw hp => by
    have hz0 : ∀ e : ℂ, ‖e - β₀‖ < ρ → φ₀.symm e ∉ C := fun e he =>
      (hρ₀C (mem_closedBall_iff_norm.2 (by linarith))).2
    rcases (hpole w).1 hp with rfl | rfl
    exacts [hz0 a ha hw, hz0 a' ha' hw]
  -- the fibres
  have hside : ∀ e : ℂ, ‖e - β₀‖ < ρ → φ₀.symm e ∉ H.alphaSet ∪ H.betaSet →
      ∀ w ∈ R, g w = φ₀.symm e → w ∈ R' := by
    intro e he hoff w hw hge
    by_cases hw0 : w ∈ s₀
    · obtain ⟨⟨h1, -⟩, -⟩ := Complex.mem_reProdIm.1 hw
      refine ⟨h1.lt_of_ne fun e0 => hoff (.inr ?_), hw0⟩
      have hw' : w = (w.im : ℂ) * Complex.I := Complex.ext (by simp [← e0]) (by simp)
      rw [← hge, hw', hg, Function.comp_apply, hφQ _ ⟨hw0.2.1.le, hw0.2.2.le⟩]
      exact mem_iUnion.2 ⟨j, (hQ _).2.2⟩
    · exact absurd (show g w ∈ C from .inl (.inl ⟨w, ⟨hw, hw0⟩, rfl⟩)) (hge ▸
        (hρ₀C (mem_closedBall_iff_norm.2 (by linarith))).2)
  have hphiinj : InjOn φ R := fun p hp q hq e => by
    rw [← (hφv p (hR hp)).2, ← (hφv q (hR hq)).2, e]
  have hcount : ∀ e : ℂ, ‖e - β₀‖ < ρ → φ₀.symm e ∉ H.alphaSet ∪ H.betaSet →
      φ₀.symm e ∉ Bn → ∃ S : Finset ℂ, (∀ w, w ∈ S ↔ w ∈ R ∧ g w = φ₀.symm e) ∧
        n (φ₀.symm e) = (K ∩ u ⁻¹' {φ₀.symm e}).ncard + S.card := by
    intro e he hoff hB
    have hfin := finite_fibre_off h hJ hpos hoff
    have hS : {w | w ∈ R ∧ g w = φ₀.symm e}.Finite := (hfin.image v).subset fun w hw =>
      ⟨φ w, hw.2, (hφv w (hR hw.1)).2⟩
    refine ⟨hS.toFinset, fun w => by simp, ?_⟩
    have hsplit : u ⁻¹' {φ₀.symm e} =
        (K ∩ u ⁻¹' {φ₀.symm e}) ∪ φ '' {w | w ∈ R ∧ g w = φ₀.symm e} := by
      refine subset_antisymm (fun q hq => ?_) ?_
      · by_cases hqK : q ∈ K
        · exact .inl ⟨hqK, hq⟩
        · obtain ⟨w, hw, rfl⟩ := not_not.1 hqK
          exact .inr ⟨w, ⟨hs₀R hw, hq⟩, rfl⟩
      · rintro q (hq | ⟨w, hw, rfl⟩)
        exacts [hq.2, hw.2]
    rw [hBn' _ fun h' => h'.elim hoff hB]
    conv_lhs => rw [hsplit]
    rw [ncard_union_eq ?_ (hfin.subset inter_subset_right) (hS.image φ),
      InjOn.ncard_image (hphiinj.mono fun w hw => hw.1), ncard_eq_toFinset_card _ hS]
    · push_cast; rfl
    · refine disjoint_left.2 fun q hq hq' => hq.1 ?_
      obtain ⟨w, hw, rfl⟩ := hq'
      have hwR' := hside e he hoff w hw.1 hw.2
      exact ⟨w, ⟨hwR'.2, hwR'.1.le⟩, rfl⟩
  have hzoff : z ∉ H.alphaSet ∪ H.betaSet := fun h' => hz (.inl h')
  have hz'off : z' ∉ H.alphaSet ∪ H.betaSet := fun h' => hz' (.inl h')
  obtain ⟨S, hS, hnS⟩ := hcount a ha hzoff fun h' => hz (.inr (.inl (.inl h')))
  obtain ⟨S', hS', hnS'⟩ := hcount a' ha' hz'off fun h' => hz' (.inr (.inl (.inl h')))
  have hKeq : (K ∩ u ⁻¹' {z}).ncard = (K ∩ u ⁻¹' {z'}).ncard := by
    have hsub : Metric.ball β₀ ρ ⊆ φ₀.target := fun e he => (hρ₀C (mem_closedBall_iff_norm.2
      (by rw [Metric.mem_ball, dist_eq_norm] at he; linarith))).1
    refine ncard_preimage_eq hK h.continuous.1
      ((BorderedRiemannSurface.isPreconnected_ball_diff_singleton (c := β₀) hρ).image φ₀.symm
        (φ₀.continuousOn_symm.mono (sdiff_subset.trans hsub))) ?_
      ⟨a, ⟨Metric.mem_ball.2 (by rwa [dist_eq_norm]), fun e => hzoff (.inr ?_)⟩, rfl⟩
      ⟨a', ⟨Metric.mem_ball.2 (by rwa [dist_eq_norm]), fun e => hz'off (.inr ?_)⟩, rfl⟩
    · rintro q hq ⟨e, ⟨he, hne⟩, hqe⟩
      have hqC : u q ∉ C := by
        rw [← hqe]
        exact (hρ₀C (mem_closedBall_iff_norm.2
          (by rw [Metric.mem_ball, dist_eq_norm] at he; linarith))).2
      have hqG : q ∈ interior G := by
        by_contra hn'
        exact hqC (.inl (.inr ⟨q, ⟨hq, hn'⟩, rfl⟩))
      obtain ⟨h1, -, h3⟩ := interior_subset hqG
      refine ⟨mem_interior_iff_mem_nhds.1 h1, h3.resolve_right fun hqb => hne ?_⟩
      show e = β₀
      rw [hβ₀, ← hqb, ← hqe, φ₀.right_inv (hsub he)]
    · rw [hzdef, show a = β₀ from e, hβ₀, φ₀.left_inv hbs]
      exact mem_iUnion.2 ⟨j, hb⟩
    · rw [hz'def, show a' = β₀ from e, hβ₀, φ₀.left_inv hbs]
      exact mem_iUnion.2 ⟨j, hb⟩
  -- the argument principle
  have hdisj : Disjoint S S' := Finset.disjoint_left.2 fun w hw hw' => haa (by
    rw [← φ₀.right_inv hat, ← φ₀.right_inv ha't, ← hzdef, ← hz'def,
      show z = g w from ((hS w).1 hw).2.symm, show z' = g w from ((hS' w).1 hw').2.symm])
  set m : ℂ → ℤ := fun w => if w ∈ S then 1 else -1
  have hin : ∀ w ∈ S ∪ S', w ∈ R' := fun w hw => by
    rcases Finset.mem_union.1 hw with hw | hw
    exacts [hside a ha hzoff w ((hS w).1 hw).1 ((hS w).1 hw).2,
      hside a' ha' hz'off w ((hS' w).1 hw).1 ((hS' w).1 hw).2]
  have hnp : ∀ w ∈ R \ (↑(S ∪ S') : Set ℂ), ¬ IsPole φ₀ a a' (g w) := fun w hw hp => hw.2 <| by
    rcases (hpole _).1 hp with e | e
    · exact Finset.mem_union_left _ ((hS w).2 ⟨hw.1, e⟩)
    · exact Finset.mem_union_right _ ((hS' w).2 ⟨hw.1, e⟩)
  have hFR : ContinuousOn (F ∘ g) (R \ (↑(S ∪ S') : Set ℂ)) :=
    (hFc (s := g '' (R \ (↑(S ∪ S') : Set ℂ))) (by rintro _ ⟨w, hw, rfl⟩; exact hnp w hw)).comp
      (hgc.mono (sdiff_subset.trans hR)) (mapsTo_image _ _)
  have key := Complex.boundaryIncrement_eq_sum_index (a := 0) (b := δ) (c := -T) (d := T)
    hδ.le (by linarith) (S ∪ S') m (F := F ∘ g)
    (fun w hw => ⟨⟨(hin w hw).1, (hin w hw).2.1⟩, (hin w hw).2.2⟩) hFR
    (fun w hw => pairFunction_ne_zero (hnp w hw)) fun w hw => ?_
  swap
  · -- the index at a preimage
    have hwR' := hin w hw
    obtain ⟨e, hwe, hec, hzb⟩ : ∃ e, g w = φ₀.symm e ∧ (e = a ∨ e = a') ∧
        g w ∉ H.alphaSet ∪ H.betaSet ∪ (g '' crit) := by
      rcases Finset.mem_union.1 hw with hw' | hw'
      · exact ⟨a, ((hS w).1 hw').2, .inl rfl, by
          rw [((hS w).1 hw').2]; exact fun h' => hz (h'.imp id fun h'' => .inr h'')⟩
      · exact ⟨a', ((hS' w).1 hw').2, .inr rfl, by
          rw [((hS' w).1 hw').2]; exact fun h' => hz' (h'.imp id fun h'' => .inr h'')⟩
    have het : e ∈ φ₀.target := by rcases hec with rfl | rfl <;> assumption
    have hne0 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g w (1 : ℂ) : ℂ) ≠ 0 := fun h0 =>
      hzb (.inr ⟨w, ⟨hwR', fun hx => hzb (.inl (.inl (x.2.1 hx).1.1)), h0⟩, rfl⟩)
    have hsrc : g w ∈ φ₀.source := hwe ▸ φ₀.map_target het
    obtain ⟨D, hD, hDpos⟩ := orientation_pos hgs hwR' hne0 (p := p₀) hsrc
    obtain ⟨κ, θ, hθ, hX⟩ := Complex.exists_norm_sub_one_le_of_hasFDerivAt hD hDpos
    have hval : φ₀ (g w) = e := by rw [hwe, φ₀.right_inv het]
    have hlim : Tendsto (fun q => φ₀ (g q)) (𝓝[≠] w) (𝓝 e) := by
      have := hD.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := w) (s := ({w}ᶜ : Set ℂ)))
      rw [Function.comp_def] at this
      change Tendsto (fun q => φ₀ (g q)) _ (𝓝 (φ₀ (g w))) at this
      rwa [hval] at this
    have hquot : ∀ᶠ q in 𝓝[≠] w, (F ∘ g) q = (φ₀ (g q) - a) / (φ₀ (g q) - a') := by
      have hgw : ContinuousAt g w := hgs.smooth.continuousOn.continuousAt (hR'o.mem_nhds hwR')
      have hec' : ‖φ₀ (g w) - c‖ < r / 2 := by
        rw [hval]; rcases hec with rfl | rfl <;> linarith
      exact (hgw.eventually (pairFunction_eventuallyEq (a := a) (b := a') hr hsrc hec')).filter_mono
        nhdsWithin_le_nhds
    rcases hec with rfl | rfl
    · have hm : m w = 1 := if_pos ((hS w).2 ⟨hR'R hwR', hwe⟩)
      obtain ⟨κ', θ', hθ', h'⟩ := Complex.exists_norm_sub_one_le_mul hθ hX
        (inv_ne_zero (sub_ne_zero.2 haa)) ((hlim.sub_const a').inv₀ (sub_ne_zero.2 haa))
      refine ⟨κ', θ', hθ', ?_⟩
      filter_upwards [h', hquot] with q hq hq'
      rw [hq', hm, zpow_one]
      convert hq using 3
      simp only [Function.comp_apply, ← hφ₀, hval]
      ring
    · have hm : m w = -1 := if_neg fun hwS =>
        Finset.disjoint_left.1 hdisj hwS ((hS' w).2 ⟨hR'R hwR', hwe⟩)
      obtain ⟨κ₁, hX'⟩ := Complex.exists_norm_sub_one_le_inv hθ hX
      obtain ⟨κ', θ', hθ', h'⟩ := Complex.exists_norm_sub_one_le_mul hθ hX'
        (sub_ne_zero.2 haa.symm) (hlim.sub_const a)
      refine ⟨κ', θ', hθ', ?_⟩
      filter_upwards [h', hquot] with q hq hq'
      rw [hq', hm, zpow_neg_one, inv_inv]
      convert hq using 3
      simp only [Function.comp_apply, ← hφ₀, hval, mul_inv, inv_inv, div_eq_mul_inv]
      ring
  -- the four sides
  have hSC : ∀ w ∈ R, w ∉ s₀ → g w ∈ C := fun w hw hw' => .inl (.inl ⟨w, ⟨hw, hw'⟩, rfl⟩)
  have hlogside : ∀ {p q : ℝ} (γ : ℝ → ℂ), p ≤ q → Continuous γ → MapsTo γ (Icc p q) (R \ s₀) →
      Complex.logIncrement (fun x => F (g (γ x))) p q =
        Complex.log (F (g (γ q))) - Complex.log (F (g (γ p))) := fun {p q} γ hpq hγ hm => by
    refine Complex.logIncrement_eq (L := fun x => Complex.log (F (g (γ x)))) hpq ?_
      fun x hx => Complex.exp_log (Complex.slitPlane_ne_zero (hslit _ (hSC _ (hm hx).1 (hm hx).2)))
    exact ((hFc hnpC).comp (hgc.comp hγ.continuousOn fun x hx => hR (hm hx).1)
      fun x hx => hSC _ (hm hx).1 (hm hx).2).clog fun x hx => hslit _ (hSC _ (hm hx).1 (hm hx).2)
  have hleft : ∀ t ∈ Icc (-T) T, g ((0 : ℝ) + (t : ℂ) * Complex.I) = circlePoint j (A t) :=
    fun t ht => by
      rw [Complex.ofReal_zero, zero_add, hA, hg, Function.comp_apply, hφQ t ht]
  have hnpβ : ∀ θ, ¬ IsPole φ₀ a a' (circlePoint j θ) := fun θ hp => by
    rcases (hpole _).1 hp with e | e
    · exact hzoff (.inr (e ▸ mem_iUnion.2 ⟨j, mem_range_self _⟩))
    · exact hz'off (.inr (e ▸ mem_iUnion.2 ⟨j, mem_range_self _⟩))
  have hlog4 : Complex.logIncrement (fun t => (F ∘ g) (Complex.ofPair (0, t))) (-T) T =
      L (A T) - L (A (-T)) :=
    Complex.logIncrement_eq (L := fun t => L (A t)) (by linarith)
      (hLc.comp hAc).continuousOn fun t ht => by
        rw [hL, Function.comp_apply]
        exact congrArg F (hleft t ht).symm
  have hb1 : MapsTo (fun s : ℝ => (s : ℂ) + (-T : ℝ) * Complex.I) (Icc 0 δ) (R \ s₀) := fun s hs =>
    ⟨Complex.mem_reProdIm.2 ⟨by simpa using hs, by simp [hT0.le]⟩, fun h' => by simpa using h'.2.1⟩
  have ht1 : MapsTo (fun s : ℝ => (s : ℂ) + (T : ℝ) * Complex.I) (Icc 0 δ) (R \ s₀) := fun s hs =>
    ⟨Complex.mem_reProdIm.2 ⟨by simpa using hs, by simp [hT0.le]⟩, fun h' => by simpa using h'.2.2⟩
  have hr1 : MapsTo (fun t : ℝ => (δ : ℂ) + (t : ℂ) * Complex.I) (Icc (-T) T) (R \ s₀) :=
    fun t ht => ⟨Complex.mem_reProdIm.2 ⟨by simp [hδ.le], by simpa using ht⟩,
      fun h' => by simpa using h'.1⟩
  simp only [Complex.boundaryIncrement, hlog4] at key
  simp only [Function.comp_apply, Complex.ofPair] at key
  rw [hlogside _ hδ.le (by fun_prop) hb1, hlogside _ hδ.le (by fun_prop) ht1,
    hlogside _ (by linarith) (by fun_prop) hr1, hleft T ⟨by linarith, le_rfl⟩,
    hleft (-T) ⟨le_rfl, by linarith⟩] at key
  -- the correction is constant near the two limits
  have hconst : ∀ θ₀, (∀ θ ∈ Icc (θ₀ - ε) (θ₀ + ε), circlePoint j θ ∈ C) →
      ∀ θ₁, |θ₁ - θ₀| ≤ ε → L θ₁ - Complex.log (F (circlePoint j θ₁)) =
        L θ₀ - Complex.log (F (circlePoint j θ₀)) := fun θ₀ hθ₀ θ₁ hθ₁ => by
    have := Complex.log_sub_log_eq_of_isPreconnected (isPreconnected_Icc (a := θ₀ - ε) (b := θ₀ + ε))
      hLc.continuousOn
      (((hFc fun w hw => hnpC w hw).comp (continuous_circlePoint j).continuousOn
        fun θ hθ => hθ₀ θ hθ).clog fun θ hθ => hslit _ (hθ₀ θ hθ))
      (fun θ hθ => (hL θ).trans (Complex.exp_log (Complex.slitPlane_ne_zero
        (hslit _ (hθ₀ θ hθ)))).symm)
      (show θ₀ ∈ Icc (θ₀ - ε) (θ₀ + ε) from ⟨by linarith, by linarith⟩)
      (show θ₁ ∈ Icc (θ₀ - ε) (θ₀ + ε) by rcases abs_le.1 hθ₁ with ⟨h1, h2⟩; exact ⟨by linarith,
        by linarith⟩)
    simp only [Function.comp_apply] at this
    linear_combination this
  have hAT := hconst θy (fun θ hθ => .inr ⟨θ, .inr hθ, rfl⟩) (A T)
    ((Real.dist_eq _ _).symm.trans_le (hT₁ T (le_max_left _ _)).1.le)
  have hAT' := hconst θx (fun θ hθ => .inr ⟨θ, .inl hθ, rfl⟩) (A (-T))
    ((Real.dist_eq _ _).symm.trans_le (hT₁ T (le_max_left _ _)).2.le)
  have hsum : ∑ w ∈ S ∪ S', m w = (S.card : ℤ) - S'.card := by
    rw [Finset.sum_union hdisj, Finset.sum_congr rfl (fun w hw => if_pos hw),
      Finset.sum_congr rfl (g := fun _ => (-1 : ℤ))
        (fun w hw => if_neg (Finset.disjoint_right.1 hdisj hw))]
    simp [sub_eq_add_neg]
  rw [hsum] at key
  have hn2 : n z - n z' = (S.card : ℤ) - S'.card := by
    rw [hnS, hnS', hKeq]; ring
  rw [hn2]
  linear_combination -key - hAT + hAT'

end BorderedFloer.DomainJump
