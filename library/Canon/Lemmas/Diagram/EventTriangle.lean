/-
The third Reidemeister move at a triple point of the projection of a family of links.
-/
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.Analysis.PlaneFamily
import Canon.Lemmas.Diagram.EventBranches
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Reidemeister.Smooth.LocalTriple

/-!
# The third Reidemeister move at a triple point

Let `F u` be a smooth family of links in `ℝ³` whose vertical projection has, at the time `e`, a
nondegenerate triple point (`Diagram.IsTripleTime`).  For times `s < e < t` near `e` the diagram
of `F s` and the diagram of the hybrid link, which is `F t` over a small disc round the triple
point and `F s` away from it, differ by one third Reidemeister move, whose oriented form is read
off from the velocities of the three branches at the triple point.

## Main results

* `Diagram.exists_pos_forall_hybrid_close`: a curve of a smooth family read at a slowly varying
  time near `e` is close, with its velocity, to the curve at the time `e`.
* `Diagram.PlaneDiagram.meetsDisc_of_three_boxes`: a round disc that meets a diagram in three
  arcs, from the parameters that the diagram maps into the disc.
* `Diagram.IsTripleTime.exists_slidesTriangle_of_isOver`: the move, for a family of plane curves
  and two diagrams whose overcrossings near the triple point are layered.
* `Diagram.IsTripleTime.exists_slidesTriangle`, `Diagram.IsTripleTime.exists_isForwardMove`: the
  move, for a family of links.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Diagram

variable {n : ℕ}

/-- Parameter points near two different points of the circles are different points of the
circles: if `(i, s₀)` and `(j, t₀)` are not the same parameter point, then for some `d > 0` no
parameter within `d` of `s₀` on the `i`-th circle and parameter within `d` of `t₀` on the `j`-th
circle are the same parameter point. -/
theorem exists_pos_forall_not_sameParam {i j : Fin n} {s₀ t₀ : ℝ} (h : ¬ SameParam i j s₀ t₀) :
    ∃ d > 0, ∀ a b, |a - s₀| ≤ d → |b - t₀| ≤ d → ¬ SameParam i j a b := by
  by_cases hij : i = j
  · have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    set q := (s₀ - t₀) / (2 * Real.pi) with hq
    have hne : q - round q ≠ 0 := by
      intro h0
      refine h ⟨hij, round q, ?_⟩
      have h1 : q = round q := by linarith
      rw [← h1, hq]
      field_simp
    have hpos : 0 < |q - round q| := abs_pos.2 hne
    refine ⟨|q - round q| * Real.pi / 2, by positivity, fun a b ha hb hab => ?_⟩
    obtain ⟨-, m, hm⟩ := hab
    have h1 : |q - round q| ≤ |q - m| := round_le q m
    have h2 : (q - m) * (2 * Real.pi) = (s₀ - a) - (t₀ - b) := by
      rw [hq]
      field_simp
      linarith
    have h3 : |q - m| * (2 * Real.pi) = |(s₀ - a) - (t₀ - b)| := by
      rw [← h2, abs_mul, abs_of_pos hpi]
    have h4 : |(s₀ - a) - (t₀ - b)| ≤ |a - s₀| + |b - t₀| := by
      rw [abs_sub_comm a s₀, abs_sub_comm b t₀]
      exact abs_sub _ _
    have h5 : |q - round q| * (2 * Real.pi) ≤ |q - m| * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right h1 hpi.le
    have h6 : 0 < |q - round q| * Real.pi := mul_pos hpos Real.pi_pos
    linarith
  · exact ⟨1, one_pos, fun a b _ _ hab => hij hab.1⟩

/-- A curve of a smooth family read at a slowly varying time is close to the curve at a fixed
time.  Let `Φ l (u, τ)` be finitely many jointly smooth families of closed curves of period `2π`
in the parameter `τ`.  For every `ε > 0` there is `δ > 0` such that for every differentiable time
function `θ` with values within `δ` of `e` and derivative of absolute value less than `δ`, the
curve `τ ↦ Φ l (θ τ, τ)` is differentiable and within `ε` of the curve `τ ↦ Φ l (e, τ)` at every
parameter, together with its velocity. -/
theorem exists_pos_forall_hybrid_close {ι : Type*} [Finite ι]
    {Φ : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hΦ : ∀ l, ContDiff ℝ ∞ (Φ l))
    (hper : ∀ l u, Function.Periodic (fun τ => Φ l (u, τ)) (2 * Real.pi)) (e : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ (l : ι) (θ : ℝ → ℝ), Differentiable ℝ θ → (∀ τ, |θ τ - e| < δ) →
      (∀ τ, |deriv θ τ| < δ) → ∀ τ, DifferentiableAt ℝ (fun τ => Φ l (θ τ, τ)) τ ∧
        dist (Φ l (θ τ, τ)) (Φ l (e, τ)) < ε ∧
        dist (deriv (fun τ => Φ l (θ τ, τ)) τ) (deriv (fun τ => Φ l (e, τ)) τ) < ε := by
  have hd : ∀ l (x : ℝ × ℝ), HasFDerivAt (Φ l) (fderiv ℝ (Φ l) x) x := fun l x =>
    ((hΦ l).differentiable (by simp) x).hasFDerivAt
  -- the velocity along a time function, by the chain rule
  have hchain : ∀ l (θ : ℝ → ℝ) (τ : ℝ), DifferentiableAt ℝ θ τ →
      HasDerivAt (fun τ => Φ l (θ τ, τ)) (fderiv ℝ (Φ l) (θ τ, τ) (deriv θ τ, 1)) τ :=
    fun l θ τ hθ => HasFDerivAt.comp_hasDerivAt (f := fun τ => (θ τ, τ)) τ (hd l (θ τ, τ))
      (hθ.hasDerivAt.prodMk (hasDerivAt_id' τ))
  have hchain0 : ∀ l (τ : ℝ),
      HasDerivAt (fun τ => Φ l (e, τ)) (fderiv ℝ (Φ l) (e, τ) (0, 1)) τ :=
    fun l τ => HasFDerivAt.comp_hasDerivAt (f := fun τ => (e, τ)) τ (hd l (e, τ))
      ((hasDerivAt_const τ e).prodMk (hasDerivAt_id' τ))
  -- position and velocity as a function of the time, the rate of the time and the parameter
  set Ψ : ι → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun l q =>
    (Φ l (q.1.1, q.2), fderiv ℝ (Φ l) (q.1.1, q.2) (q.1.2, 1)) with hΨ
  have hΨc : ∀ l, Continuous (Ψ l) := by
    intro l
    have h1 : Continuous (fderiv ℝ (Φ l)) := (hΦ l).continuous_fderiv (by simp)
    exact ((hΦ l).continuous.comp (by fun_prop)).prodMk
      ((h1.comp (by fun_prop)).clm_apply (by fun_prop))
  have hΨp : ∀ l (a : ℝ × ℝ), Function.Periodic (fun τ => Ψ l (a, τ)) (2 * Real.pi) := by
    intro l a τ
    have h1 : (fun x : ℝ × ℝ => Φ l (x + (0, 2 * Real.pi))) = Φ l := by
      funext x
      have h2 := hper l x.1 x.2
      simp only [Prod.add_def, add_zero] at h2 ⊢
      exact h2
    have h3 : fderiv ℝ (Φ l) (a.1, τ + 2 * Real.pi) = fderiv ℝ (Φ l) (a.1, τ) := by
      have h4 := fderiv_comp_add_right (𝕜 := ℝ) (f := Φ l) (x := (a.1, τ)) (0, 2 * Real.pi)
      rw [h1] at h4
      rw [h4]
      simp
    have h5 : Φ l (a.1, τ + 2 * Real.pi) = Φ l (a.1, τ) := hper l a.1 τ
    simp only [hΨ]
    rw [h3, h5]
  have hev : ∀ l, ∀ᶠ a in 𝓝 ((e, 0) : ℝ × ℝ), ∀ τ, dist (Ψ l (a, τ)) (Ψ l ((e, 0), τ)) < ε :=
    fun l => Reidemeister.eventually_forall_dist_lt Real.two_pi_pos (hΨc l) (hΨp l) (e, 0) hε
  obtain ⟨δ, hδ, hδΨ⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hev)
  refine ⟨δ, hδ, fun l θ hθ hθe hθ' τ => ?_⟩
  have h1 : dist (Ψ l ((θ τ, deriv θ τ), τ)) (Ψ l ((e, 0), τ)) < ε :=
    hδΨ (y := (θ τ, deriv θ τ)) (by
      rw [Prod.dist_eq]
      exact max_lt (by rw [Real.dist_eq]; exact hθe τ)
        (by rw [Real.dist_eq, sub_zero]; exact hθ' τ)) l τ
  rw [Prod.dist_eq] at h1
  have h2 := max_lt_iff.1 h1
  refine ⟨(hchain l θ τ (hθ τ)).differentiableAt, h2.1, ?_⟩
  rw [(hchain l θ τ (hθ τ)).deriv, (hchain0 l τ).deriv]
  exact h2.2

/-- The sign of the determinant of the velocities of two smooth families of plane curves is
locally constant where the determinant is not zero: if the velocities at the time `e` and the
parameters `a₀`, `b₀` are independent, then for all times near `e` and parameters near `a₀`,
`b₀` the determinant of the velocities is positive exactly if it is so at `(e, a₀, b₀)`. -/
theorem exists_pos_forall_planeDet_pos_iff {c₁ c₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => c₁ p.1 p.2)
    (h₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => c₂ p.1 p.2) {e a₀ b₀ : ℝ}
    (h : planeDet (deriv (c₁ e) a₀) (deriv (c₂ e) b₀) ≠ 0) :
    ∃ d > 0, ∀ u a b, |u - e| < d → |a - a₀| < d → |b - b₀| < d →
      (0 < planeDet (deriv (c₁ u) a) (deriv (c₂ u) b) ↔
        0 < planeDet (deriv (c₁ e) a₀) (deriv (c₂ e) b₀)) := by
  have hg : Continuous fun q : ℝ × ℝ × ℝ =>
      planeDet (deriv (c₁ q.1) q.2.1) (deriv (c₂ q.1) q.2.2) := by
    have k₁ : Continuous fun p : ℝ × ℝ => deriv (c₁ p.1) p.2 :=
      Knot.continuous_deriv_slice (h₁.of_le (by simp))
    have k₂ : Continuous fun p : ℝ × ℝ => deriv (c₂ p.1) p.2 :=
      Knot.continuous_deriv_slice (h₂.of_le (by simp))
    exact Reidemeister.continuous_planeDet_comp
      (k₁.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)))
      (k₂.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)))
  have hball : ∀ {d u a b : ℝ}, |u - e| < d → |a - a₀| < d → |b - b₀| < d →
      ((u, a, b) : ℝ × ℝ × ℝ) ∈ Metric.ball (e, a₀, b₀) d := by
    intro d u a b hu ha hb
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (by rw [Real.dist_eq]; exact hu)
      (max_lt (by rw [Real.dist_eq]; exact ha) (by rw [Real.dist_eq]; exact hb))
  rcases lt_or_gt_of_ne h with hneg | hpos
  · obtain ⟨d, hd, hsub⟩ :=
      Metric.isOpen_iff.1 (isOpen_lt hg continuous_const) (e, a₀, b₀) hneg
    refine ⟨d, hd, fun u a b hu ha hb => ?_⟩
    have h1 : planeDet (deriv (c₁ u) a) (deriv (c₂ u) b) < 0 := hsub (hball hu ha hb)
    exact ⟨fun h2 => absurd h2 (not_lt.2 h1.le), fun h2 => absurd h2 (not_lt.2 hneg.le)⟩
  · obtain ⟨d, hd, hsub⟩ :=
      Metric.isOpen_iff.1 (isOpen_lt continuous_const hg) (e, a₀, b₀) hpos
    refine ⟨d, hd, fun u a b hu ha hb => ?_⟩
    have h1 : 0 < planeDet (deriv (c₁ u) a) (deriv (c₂ u) b) := hsub (hball hu ha hb)
    exact ⟨fun _ => hpos, fun _ => h1⟩

/-- A strict lower bound of a continuous function of a time and a parameter persists near a
point where it holds. -/
theorem exists_pos_forall_lt_of_continuous {g : ℝ × ℝ → ℝ} (hg : Continuous g) {e a₀ m : ℝ}
    (h : m < g (e, a₀)) : ∃ d > 0, ∀ u a, |u - e| < d → |a - a₀| < d → m < g (u, a) := by
  obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hg) (e, a₀) h
  refine ⟨d, hd, fun u a hu ha => hsub ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  exact max_lt (by rw [Real.dist_eq]; exact hu) (by rw [Real.dist_eq]; exact ha)

namespace PlaneDiagram

/-- A round disc that meets a diagram in three arcs.  If in each of three parameter boxes, on the
circles `i`, `j`, `k`, the parameters mapped by the diagram `D` into the closed disc with centre
`x₀` and radius `r` form a closed interval, those mapped into the open disc being its interior,
and if the points of the circles outside the three boxes are mapped outside the closed disc, then
the disc meets the diagram in these three arcs. -/
theorem meetsDisc_of_three_boxes (D : PlaneDiagram n) (x₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (i j k : Fin n) {lo₁ hi₁ lo₂ hi₂ lo₃ hi₃ a b a' b' a'' b'' : ℝ}
    (hsub₁ : Icc a b ⊆ Icc lo₁ hi₁) (hsub₂ : Icc a' b' ⊆ Icc lo₂ hi₂)
    (hsub₃ : Icc a'' b'' ⊆ Icc lo₃ hi₃)
    (hbox₁ : ∀ τ ∈ Icc lo₁ hi₁, (D i τ ∈ Metric.closedBall x₀ r ↔ τ ∈ Icc a b) ∧
      (D i τ ∈ Metric.ball x₀ r ↔ τ ∈ Ioo a b))
    (hbox₂ : ∀ τ ∈ Icc lo₂ hi₂, (D j τ ∈ Metric.closedBall x₀ r ↔ τ ∈ Icc a' b') ∧
      (D j τ ∈ Metric.ball x₀ r ↔ τ ∈ Ioo a' b'))
    (hbox₃ : ∀ τ ∈ Icc lo₃ hi₃, (D k τ ∈ Metric.closedBall x₀ r ↔ τ ∈ Icc a'' b'') ∧
      (D k τ ∈ Metric.ball x₀ r ↔ τ ∈ Ioo a'' b''))
    (hout : ∀ l u, ¬ OnArc i lo₁ hi₁ l u → ¬ OnArc j lo₂ hi₂ l u → ¬ OnArc k lo₃ hi₃ l u →
      r < dist (D l u) x₀) :
    D.MeetsDisc x₀ r (fun l u => OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u)
      (fun l u => InArc i a b l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u) := by
  have h := D.meetsDisc_of_boxes x₀ r ![i, j, k] ![lo₁, lo₂, lo₃] ![hi₁, hi₂, hi₃]
    ![a, a', a''] ![b, b', b''] ?_ ?_ ?_
  · refine ⟨fun l u => (h.1 l u).trans ?_, fun l u => (h.2 l u).trans ?_⟩
    · simp [Fin.exists_fin_succ]
    · simp [Fin.exists_fin_succ]
  · intro l
    fin_cases l
    · exact hsub₁
    · exact hsub₂
    · exact hsub₃
  · intro l
    fin_cases l
    · exact hbox₁
    · exact hbox₂
    · exact hbox₃
  · intro l u hl
    exact hout l u (hl 0) (hl 1) (hl 2)

end PlaneDiagram

/-- **The third Reidemeister move at a triple point, for families of plane curves.**  Let `c` be
a jointly smooth family of systems of closed plane curves with a nondegenerate triple point at
the time `e`, where the branches through the parameters `s₀`, `t₀`, `r₀` of the curves `i`, `j`,
`k` meet.  There are arbitrarily small parameter boxes of half-width `w` round `s₀`, `t₀`, `r₀`
such that for every small bump `χ` at the triple point and all times `s < e < t` close to `e` the
following holds.  Let `D` be a diagram with the curves of the time `s` and `H` a diagram whose
curves are those of the family read at the time `s + (t - s) χ`, with the same overcrossings as
`D` at the points that at the time `e` lie outside the support of the bump.  If in both diagrams
the first branch passes over the second and the third, and the second over the third, wherever
they meet in the boxes, then `H` is obtained from `D` by sliding a triangle in a round disc about
the triple point of radius at least `2 ρ`, and the signs of the crossings are those of the
determinants of the velocities of the branches at the triple point. -/
theorem IsTripleTime.exists_slidesTriangle_of_isOver
    {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 l p.2)
    (hper : ∀ u l, Function.Periodic (c u l) (2 * Real.pi)) {e : ℝ} {i j k : Fin n}
    {s₀ t₀ r₀ : ℝ} (he : IsTripleTime c e i j k s₀ t₀ r₀) {w₁ : ℝ} (hw₁ : 0 < w₁) :
    ∃ w, 0 < w ∧ w ≤ w₁ ∧ ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ (c e i s₀) ρ →
      ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ → ∀ D H : PlaneDiagram n,
        (∀ l τ, D l τ = c s l τ) → (∀ l τ, H l τ = c (s + (t - s) * χ (c e l τ)) l τ) →
        (∀ l τ, c e l τ ∉ Metric.ball (c e i s₀) ρ → (H.IsOver l τ ↔ D.IsOver l τ)) →
        (∀ a b, |a - s₀| ≤ w → |b - t₀| ≤ w → D i a = D j b → D.IsOver i a) →
        (∀ a q, |a - s₀| ≤ w → |q - r₀| ≤ w → D i a = D k q → D.IsOver i a) →
        (∀ b q, |b - t₀| ≤ w → |q - r₀| ≤ w → D j b = D k q → D.IsOver j b) →
        (∀ a b, |a - s₀| ≤ w → |b - t₀| ≤ w → H i a = H j b → H.IsOver i a) →
        (∀ a q, |a - s₀| ≤ w → |q - r₀| ≤ w → H i a = H k q → H.IsOver i a) →
        (∀ b q, |b - t₀| ≤ w → |q - r₀| ≤ w → H j b = H k q → H.IsOver j b) →
        ∃ R a b a' b' a'' b'' x y z x' y' z', 2 * ρ ≤ R ∧
          D.SlidesTriangle H (c e i s₀) R i j k a b a' b' a'' b'' x y z x' y' z' ∧
          (0 < planeDet (deriv (c e i) s₀) (deriv (c e j) t₀) ↔
            0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2)) ∧
          (0 < planeDet (deriv (c e i) s₀) (deriv (c e k) r₀) ↔
            0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2)) ∧
          (0 < planeDet (deriv (c e j) t₀) (deriv (c e k) r₀) ↔
            0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2)) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have mr : ∀ {x y z : ℝ}, y ≤ z → min x y ≤ z := min_le_of_right_le
  have hγ : ∀ l, ContDiff ℝ ∞ (c e l) := fun l => (hc l).comp (contDiff_prodMk_right e)
  have hγ1 : ∀ l, ContDiff ℝ 1 (c e l) := fun l => (hγ l).of_le (by simp)
  have hγc : ∀ l, Continuous (c e l) := fun l => (hγ l).continuous
  have hx₂ : c e j t₀ = c e i s₀ := he.eq₁₂.symm
  have hx₃ : c e k r₀ = c e i s₀ := he.eq₂₃.symm.trans hx₂
  have ht₁₂ := he.transversal i j s₀ t₀ he.eq₁₂ he.not_sameParam₁₂
  have ht₁₃ := he.transversal i k s₀ r₀ (he.eq₁₂.trans he.eq₂₃) he.not_sameParam₁₃
  have ht₂₃ := he.transversal j k t₀ r₀ he.eq₂₃ he.not_sameParam₂₃
  -- arcs, injectivity and signs near each branch
  obtain ⟨wa₁, hwa₁, A₁⟩ := exists_pos_forall_mul_inner_pos (hγ1 i) (he.deriv_ne_zero i s₀)
  obtain ⟨wa₂, hwa₂, A₂⟩ := exists_pos_forall_mul_inner_pos (hγ1 j) (he.deriv_ne_zero j t₀)
  obtain ⟨wa₃, hwa₃, A₃⟩ := exists_pos_forall_mul_inner_pos (hγ1 k) (he.deriv_ne_zero k r₀)
  obtain ⟨wi₁, hwi₁, ηi₁, hηi₁, I₁⟩ := exists_pos_injOn_of_close (hγ1 i) (he.deriv_ne_zero i s₀)
  obtain ⟨wi₂, hwi₂, ηi₂, hηi₂, I₂⟩ := exists_pos_injOn_of_close (hγ1 j) (he.deriv_ne_zero j t₀)
  obtain ⟨wi₃, hwi₃, ηi₃, hηi₃, I₃⟩ := exists_pos_injOn_of_close (hγ1 k) (he.deriv_ne_zero k r₀)
  obtain ⟨ds₁₂, hds₁₂, S₁₂⟩ := exists_pos_forall_planeDet_pos_iff (c₁ := fun u => c u i)
    (c₂ := fun u => c u j) (hc i) (hc j) ht₁₂
  obtain ⟨ds₁₃, hds₁₃, S₁₃⟩ := exists_pos_forall_planeDet_pos_iff (c₁ := fun u => c u i)
    (c₂ := fun u => c u k) (hc i) (hc k) ht₁₃
  obtain ⟨ds₂₃, hds₂₃, S₂₃⟩ := exists_pos_forall_planeDet_pos_iff (c₁ := fun u => c u j)
    (c₂ := fun u => c u k) (hc j) (hc k) ht₂₃
  -- the half-width of the boxes
  obtain ⟨w₂, hw₂, hw₂₁, hw₂a₁, hw₂a₂, hw₂a₃, hw₂i₁, hw₂i₂, hw₂i₃, hw₂s₁₂, hw₂s₁₃, hw₂s₂₃⟩ :
      ∃ w₂ > 0, w₂ ≤ w₁ ∧ w₂ ≤ wa₁ ∧ w₂ ≤ wa₂ ∧ w₂ ≤ wa₃ ∧ w₂ ≤ wi₁ ∧ w₂ ≤ wi₂ ∧ w₂ ≤ wi₃ ∧
        w₂ ≤ ds₁₂ ∧ w₂ ≤ ds₁₃ ∧ w₂ ≤ ds₂₃ :=
    ⟨min w₁ (min wa₁ (min wa₂ (min wa₃ (min wi₁ (min wi₂ (min wi₃
      (min ds₁₂ (min ds₁₃ ds₂₃)))))))), by positivity,
      min_le_left _ _, mr (min_le_left _ _), mr (mr (min_le_left _ _)),
      mr (mr (mr (min_le_left _ _))), mr (mr (mr (mr (min_le_left _ _)))),
      mr (mr (mr (mr (mr (min_le_left _ _))))), mr (mr (mr (mr (mr (mr (min_le_left _ _)))))),
      mr (mr (mr (mr (mr (mr (mr (min_le_left _ _))))))),
      mr (mr (mr (mr (mr (mr (mr (mr (min_le_left _ _)))))))),
      mr (mr (mr (mr (mr (mr (mr (mr (min_le_right _ _))))))))⟩
  obtain ⟨w, hw, hww, δL, hδL, X, Y, Z, σ₁, σ₂, σ₃, hσ₁, hσ₂, hσ₃, LT, LS⟩ :=
    Reidemeister.Smooth.exists_local_triple (c₁ := fun u => c u i) (c₂ := fun u => c u j)
      (c₃ := fun u => c u k) (hc i) (hc j) (hc k) he.eq₁₂ he.eq₂₃ ht₁₂ ht₁₃ ht₂₃
      he.injective_fderiv w₂ hw₂
  -- parameters mapped near the triple point lie in the boxes
  have hx : ∀ l q, c e l q = c e i s₀ →
      ∃ b : Fin 3, SameParam (![i, j, k] b) l (![s₀, t₀, r₀] b) q := by
    intro l q hq
    rcases he.sameParam_of_eq l q hq with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  -- a disc that every nearby system of curves meets in one arc per branch
  have hτ : ∀ β : Fin 3, c e (![i, j, k] β) (![s₀, t₀, r₀] β) = c e i s₀ := by
    intro β
    fin_cases β
    exacts [rfl, hx₂, hx₃]
  have hrad : ∀ (β : Fin 3) (t : ℝ), |t - ![s₀, t₀, r₀] β| ≤ w → t ≠ ![s₀, t₀, r₀] β →
      0 < (t - ![s₀, t₀, r₀] β) *
        inner ℝ (c e (![i, j, k] β) t - c e i s₀) (deriv (c e (![i, j, k] β)) t) := by
    intro β t ht hne
    fin_cases β
    · exact A₁ t (ht.trans (hww.trans hw₂a₁)) hne
    · have h1 := A₂ t (ht.trans (hww.trans hw₂a₂)) hne
      rw [hx₂] at h1
      exact h1
    · have h1 := A₃ t (ht.trans (hww.trans hw₂a₃)) hne
      rw [hx₃] at h1
      exact h1
  obtain ⟨R, hR, ηa, hηa, HA⟩ := exists_disc_arcs (γ := c e) hγ1 (hper e) hτ hx hw hrad
  refine ⟨w, hw, hww.trans hw₂₁, R / 2, half_pos hR, fun ρ hρ hρR χ hχ => ?_⟩
  -- parameters near the event parameters, where the bump is one
  have hone : ∀ l τ₀, c e l τ₀ = c e i s₀ → ∃ η > 0, ∀ a, |a - τ₀| < η → χ (c e l a) = 1 := by
    intro l τ₀ hl
    obtain ⟨η, hη, h1⟩ := Metric.continuousAt_iff.1 ((hγc l).continuousAt (x := τ₀)) (ρ / 2)
      (half_pos hρ)
    refine ⟨η, hη, fun a ha => hχ.eq_one _ ?_⟩
    rw [Metric.mem_closedBall, ← hl]
    exact (h1 (by rw [Real.dist_eq]; exact ha)).le
  obtain ⟨η₁, hη₁, N₁⟩ := hone i s₀ rfl
  obtain ⟨η₂, hη₂, N₂⟩ := hone j t₀ hx₂
  obtain ⟨η₃, hη₃, N₃⟩ := hone k r₀ hx₃
  obtain ⟨η₀, hη₀, hη₀₁, hη₀₂, hη₀₃⟩ : ∃ η₀ > 0, η₀ ≤ η₁ ∧ η₀ ≤ η₂ ∧ η₀ ≤ η₃ :=
    ⟨min η₁ (min η₂ η₃), by positivity, min_le_left _ _, mr (min_le_left _ _),
      mr (min_le_right _ _)⟩
  -- the only common points of the branches in the boxes at the time `e`
  have hs₀ : s₀ ∈ Icc (s₀ - w) (s₀ + w) := ⟨by linarith, by linarith⟩
  have ht₀ : t₀ ∈ Icc (t₀ - w) (t₀ + w) := ⟨by linarith, by linarith⟩
  have hr₀ : r₀ ∈ Icc (r₀ - w) (r₀ + w) := ⟨by linarith, by linarith⟩
  obtain ⟨-, -, -, hXe, -, -, -, hYe, -, -, -, hZe⟩ :=
    LT e (by rw [sub_self, abs_zero]; exact hδL)
  have hXe' : ∀ a ∈ Icc (s₀ - w) (s₀ + w), ∀ b ∈ Icc (t₀ - w) (t₀ + w), c e i a = c e j b →
      a = s₀ ∧ b = t₀ := by
    intro a ha b hb hab
    have h3 : (a, b) = (s₀, t₀) :=
      (hXe a ha b hb hab).trans (hXe s₀ hs₀ t₀ ht₀ he.eq₁₂).symm
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  have hYe' : ∀ a ∈ Icc (s₀ - w) (s₀ + w), ∀ q ∈ Icc (r₀ - w) (r₀ + w), c e i a = c e k q →
      a = s₀ ∧ q = r₀ := by
    intro a ha q hq hab
    have h3 : (a, q) = (s₀, r₀) :=
      (hYe a ha q hq hab).trans (hYe s₀ hs₀ r₀ hr₀ (he.eq₁₂.trans he.eq₂₃)).symm
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  have hZe' : ∀ b ∈ Icc (t₀ - w) (t₀ + w), ∀ q ∈ Icc (r₀ - w) (r₀ + w), c e j b = c e k q →
      b = t₀ ∧ q = r₀ := by
    intro b hb q hq hab
    have h3 : (b, q) = (t₀, r₀) :=
      (hZe b hb q hq hab).trans (hZe t₀ ht₀ r₀ hr₀ he.eq₂₃).symm
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  obtain ⟨m₁₂, hm₁₂, M₁₂⟩ := exists_pos_forall_near_of_close isCompact_Icc isCompact_Icc
    (hγc i).continuousOn (hγc j).continuousOn hXe' hη₀
  obtain ⟨m₁₃, hm₁₃, M₁₃⟩ := exists_pos_forall_near_of_close isCompact_Icc isCompact_Icc
    (hγc i).continuousOn (hγc k).continuousOn hYe' hη₀
  obtain ⟨m₂₃, hm₂₃, M₂₃⟩ := exists_pos_forall_near_of_close isCompact_Icc isCompact_Icc
    (hγc j).continuousOn (hγc k).continuousOn hZe' hη₀
  -- a bound for the rate of the time function of the hybrid
  have hχγ : ∀ l, ContDiff ℝ 1 fun τ => χ (c e l τ) := fun l =>
    (hχ.contDiff.comp (hγ l)).of_le (by simp)
  obtain ⟨L, hL, hLb⟩ : ∃ L > 0, ∀ l τ, |deriv (fun τ => χ (c e l τ)) τ| ≤ L := by
    have h1 : ∀ l, ∃ M > 0, ∀ τ, ‖deriv (fun τ => χ (c e l τ)) τ‖ ≤ M := fun l =>
      Reidemeister.exists_norm_deriv_le hpi (hχγ l) fun τ => by
        show χ (c e l (τ + 2 * Real.pi)) = χ (c e l τ)
        rw [hper e l τ]
    choose M hM hMb using h1
    have hsum : 0 ≤ ∑ l, M l := Finset.sum_nonneg fun l _ => (hM l).le
    refine ⟨1 + ∑ l, M l, by linarith, fun l τ => ?_⟩
    have h2 := hMb l τ
    rw [Real.norm_eq_abs] at h2
    have h3 : M l ≤ ∑ l, M l :=
      Finset.single_le_sum (fun l _ => (hM l).le) (Finset.mem_univ l)
    linarith
  -- the closeness of the two diagrams to the curves at the time `e`
  obtain ⟨ε, hε, hεa, hεi₁, hεi₂, hεi₃, hεR, hεm₁₂, hεm₁₃, hεm₂₃⟩ :
      ∃ ε > 0, ε ≤ ηa ∧ ε ≤ ηi₁ ∧ ε ≤ ηi₂ ∧ ε ≤ ηi₃ ∧ ε ≤ R / 4 ∧ ε ≤ m₁₂ ∧ ε ≤ m₁₃ ∧
        ε ≤ m₂₃ :=
    ⟨min ηa (min ηi₁ (min ηi₂ (min ηi₃ (min (R / 4) (min m₁₂ (min m₁₃ m₂₃)))))),
      by positivity, min_le_left _ _, mr (min_le_left _ _), mr (mr (min_le_left _ _)),
      mr (mr (mr (min_le_left _ _))), mr (mr (mr (mr (min_le_left _ _)))),
      mr (mr (mr (mr (mr (min_le_left _ _))))), mr (mr (mr (mr (mr (mr (min_le_left _ _)))))),
      mr (mr (mr (mr (mr (mr (min_le_right _ _))))))⟩
  obtain ⟨δ₁, hδ₁, HC⟩ := exists_pos_forall_hybrid_close
    (Φ := fun l (p : ℝ × ℝ) => c p.1 l p.2) hc (fun l u => hper u l) e hε
  obtain ⟨δ, hδ, hδL', hδ₁', hδL'', hδs₁₂, hδs₁₃, hδs₂₃⟩ : ∃ δ > 0, δ ≤ δL ∧ δ ≤ δ₁ ∧
      δ ≤ δ₁ / (2 * L) ∧ δ ≤ ds₁₂ ∧ δ ≤ ds₁₃ ∧ δ ≤ ds₂₃ :=
    ⟨min δL (min δ₁ (min (δ₁ / (2 * L)) (min ds₁₂ (min ds₁₃ ds₂₃)))), by positivity,
      min_le_left _ _, mr (min_le_left _ _), mr (mr (min_le_left _ _)),
      mr (mr (mr (min_le_left _ _))), mr (mr (mr (mr (min_le_left _ _)))),
      mr (mr (mr (mr (min_le_right _ _))))⟩
  refine ⟨δ, hδ, fun s t hs hse het ht D H hD hH hov hD₁₂ hD₁₃ hD₂₃ hH₁₂ hH₁₃ hH₂₃ => ?_⟩
  have hse' : |s - e| < δ := by rw [abs_lt]; constructor <;> linarith
  have hte' : |t - e| < δ := by rw [abs_lt]; constructor <;> linarith
  have hts : 0 ≤ t - s := by linarith
  -- the time function of the hybrid
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin n → ℝ → ℝ, ∀ l τ, θ l τ = s + (t - s) * χ (c e l τ) :=
    ⟨fun l τ => s + (t - s) * χ (c e l τ), fun _ _ => rfl⟩
  have hHθ : ∀ l τ, H l τ = c (θ l τ) l τ := fun l τ => by rw [hθ]; exact hH l τ
  have hθmem : ∀ l τ, s ≤ θ l τ ∧ θ l τ ≤ t := by
    intro l τ
    have h1 := hχ.mem_Icc (c e l τ)
    rw [hθ]
    have h2 : (t - s) * χ (c e l τ) ≤ (t - s) * 1 := mul_le_mul_of_nonneg_left h1.2 hts
    exact ⟨le_add_of_nonneg_right (mul_nonneg hts h1.1), by linarith only [h2]⟩
  have hθfun : ∀ l, θ l = fun τ => s + (t - s) * χ (c e l τ) := fun l => funext (hθ l)
  have hθd : ∀ l, Differentiable ℝ (θ l) := by
    intro l
    rw [hθfun]
    exact (((hχγ l).differentiable one_ne_zero).const_mul (t - s)).const_add s
  have hθ' : ∀ l τ, |deriv (θ l) τ| < δ₁ := by
    intro l τ
    have h1 : deriv (θ l) τ = (t - s) * deriv (fun τ => χ (c e l τ)) τ := by
      rw [hθfun, deriv_const_add, deriv_const_mul _ ((hχγ l).differentiable one_ne_zero τ)]
    rw [h1, abs_mul, abs_of_nonneg hts]
    have h3 : (t - s) * |deriv (fun τ => χ (c e l τ)) τ| ≤ (t - s) * L :=
      mul_le_mul_of_nonneg_left (hLb l τ) hts
    have h5 : (t - s) * L < 2 * δ * L := mul_lt_mul_of_pos_right (by linarith) hL
    have h6 : δ * (2 * L) ≤ δ₁ := (le_div_iff₀ (by positivity)).1 hδL''
    linarith
  have hDc : ∀ l τ, DifferentiableAt ℝ (D l) τ ∧ dist (D l τ) (c e l τ) < ε ∧
      dist (deriv (D l) τ) (deriv (c e l) τ) < ε := by
    intro l τ
    have h1 : DifferentiableAt ℝ (c s l) τ ∧ dist (c s l τ) (c e l τ) < ε ∧
        dist (deriv (c s l) τ) (deriv (c e l) τ) < ε :=
      HC l (fun _ => s) (differentiable_const s) (fun _ => hse'.trans_le hδ₁')
        (fun τ => by rw [deriv_const, abs_zero]; exact hδ₁) τ
    have e1 : c s l = D l := funext fun τ => (hD l τ).symm
    rw [e1] at h1
    exact h1
  have hHc : ∀ l τ, DifferentiableAt ℝ (H l) τ ∧ dist (H l τ) (c e l τ) < ε ∧
      dist (deriv (H l) τ) (deriv (c e l) τ) < ε := by
    intro l τ
    have e1 : H l = fun τ => c (θ l τ) l τ := funext (hHθ l)
    rw [e1]
    exact HC l (θ l) (hθd l) (fun τ => by
      have h1 := hθmem l τ
      rw [abs_lt]
      constructor <;> linarith) (hθ' l) τ
  have hTc : ∀ l τ, dist (c t l τ) (c e l τ) < ε := fun l τ =>
    (HC l (fun _ => t) (differentiable_const t) (fun _ => hte'.trans_le hδ₁')
      (fun τ => by rw [deriv_const, abs_zero]; exact hδ₁) τ).2.1
  have hSc : ∀ l τ, dist (c s l τ) (c e l τ) < ε := fun l τ => by
    rw [← hD]
    exact (hDc l τ).2.1
  -- the hybrid away from the triple point and near it
  have hHoff : ∀ l u, c e l u ∉ Metric.ball (c e i s₀) ρ → H l u = D l u := by
    intro l u hu
    rw [hH, hD, hχ.eq_zero _ hu, mul_zero, add_zero]
  have hHone : ∀ l u, χ (c e l u) = 1 → H l u = c t l u := by
    intro l u hu
    have e2 : s + (t - s) = t := by ring
    rw [hH, hu, mul_one, e2]
  have hχin : ∀ l u, χ (c e l u) = 1 → dist (c e l u) (c e i s₀) < ρ := by
    intro l u hu
    by_contra hcon
    have h1 := hχ.eq_zero (c e l u) (by rw [Metric.mem_ball]; exact hcon)
    rw [hu] at h1
    exact one_ne_zero h1
  have hDin : ∀ l u, dist (c e l u) (c e i s₀) < ρ → D l u ∈ Metric.ball (c e i s₀) R := by
    intro l u hu
    rw [Metric.mem_ball]
    linarith [dist_triangle (D l u) (c e l u) (c e i s₀), (hDc l u).2.1]
  have hHin : ∀ l u, dist (c e l u) (c e i s₀) < ρ → H l u ∈ Metric.ball (c e i s₀) R := by
    intro l u hu
    rw [Metric.mem_ball]
    linarith [dist_triangle (H l u) (c e l u) (c e i s₀), (hHc l u).2.1]
  -- the three arcs of the diagram of the time `s` in the disc
  obtain ⟨hfar, a₃, b₃, hab₃⟩ := HA (fun l => D l) (fun l τ => (hDc l τ).1) fun l τ =>
    ⟨(hDc l τ).2.1.le.trans hεa, (hDc l τ).2.2.le.trans hεa⟩
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, a ∈ Ioo (s₀ - w) s₀ ∧ b ∈ Ioo s₀ (s₀ + w) ∧
      ∀ τ ∈ Icc (s₀ - w) (s₀ + w), (D i τ ∈ Metric.closedBall (c e i s₀) R ↔ τ ∈ Icc a b) ∧
        (D i τ ∈ Metric.ball (c e i s₀) R ↔ τ ∈ Ioo a b) := ⟨a₃ 0, b₃ 0, hab₃ 0⟩
  obtain ⟨a', b', ha', hb', hab'⟩ : ∃ a b, a ∈ Ioo (t₀ - w) t₀ ∧ b ∈ Ioo t₀ (t₀ + w) ∧
      ∀ τ ∈ Icc (t₀ - w) (t₀ + w), (D j τ ∈ Metric.closedBall (c e i s₀) R ↔ τ ∈ Icc a b) ∧
        (D j τ ∈ Metric.ball (c e i s₀) R ↔ τ ∈ Ioo a b) := ⟨a₃ 1, b₃ 1, hab₃ 1⟩
  obtain ⟨a'', b'', ha'', hb'', hab''⟩ : ∃ a b, a ∈ Ioo (r₀ - w) r₀ ∧ b ∈ Ioo r₀ (r₀ + w) ∧
      ∀ τ ∈ Icc (r₀ - w) (r₀ + w), (D k τ ∈ Metric.closedBall (c e i s₀) R ↔ τ ∈ Icc a b) ∧
        (D k τ ∈ Metric.ball (c e i s₀) R ↔ τ ∈ Ioo a b) := ⟨a₃ 2, b₃ 2, hab₃ 2⟩
  have hsub₁ : Icc a b ⊆ Icc (s₀ - w) (s₀ + w) := Icc_subset_Icc ha.1.le hb.2.le
  have hsub₂ : Icc a' b' ⊆ Icc (t₀ - w) (t₀ + w) := Icc_subset_Icc ha'.1.le hb'.2.le
  have hsub₃ : Icc a'' b'' ⊆ Icc (r₀ - w) (r₀ + w) := Icc_subset_Icc ha''.1.le hb''.2.le
  have hMD : D.MeetsDisc (c e i s₀) R
      (fun l u => PlaneDiagram.OnArc i a b l u ∨ PlaneDiagram.OnArc j a' b' l u ∨
        PlaneDiagram.OnArc k a'' b'' l u)
      (fun l u => PlaneDiagram.InArc i a b l u ∨ PlaneDiagram.InArc j a' b' l u ∨
        PlaneDiagram.InArc k a'' b'' l u) := by
    refine D.meetsDisc_of_three_boxes (c e i s₀) R i j k hsub₁ hsub₂ hsub₃ hab hab' hab''
      fun l u h1 h2 h3 => ?_
    by_contra hle
    obtain ⟨β, hβ⟩ := hfar l u (not_lt.1 hle)
    fin_cases β
    exacts [h1 hβ, h2 hβ, h3 hβ]
  -- the hybrid meets the disc in the same arcs
  have hHD : ∀ l u, (H l u ∈ Metric.closedBall (c e i s₀) R ↔
      D l u ∈ Metric.closedBall (c e i s₀) R) ∧
      (H l u ∈ Metric.ball (c e i s₀) R ↔ D l u ∈ Metric.ball (c e i s₀) R) := by
    intro l u
    by_cases hu : c e l u ∈ Metric.ball (c e i s₀) ρ
    · have h1 := hHin l u (Metric.mem_ball.1 hu)
      have h2 := hDin l u (Metric.mem_ball.1 hu)
      exact ⟨⟨fun _ => Metric.ball_subset_closedBall h2,
        fun _ => Metric.ball_subset_closedBall h1⟩, ⟨fun _ => h2, fun _ => h1⟩⟩
    · rw [hHoff l u hu]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hMH : H.MeetsDisc (c e i s₀) R
      (fun l u => PlaneDiagram.OnArc i a b l u ∨ PlaneDiagram.OnArc j a' b' l u ∨
        PlaneDiagram.OnArc k a'' b'' l u)
      (fun l u => PlaneDiagram.InArc i a b l u ∨ PlaneDiagram.InArc j a' b' l u ∨
        PlaneDiagram.InArc k a'' b'' l u) :=
    ⟨fun l u => (hHD l u).1.trans (hMD.1 l u), fun l u => (hHD l u).2.trans (hMD.2 l u)⟩
  -- no arc has a double point
  have hbI₁ : Icc (s₀ - w) (s₀ + w) ⊆ Icc (s₀ - wi₁) (s₀ + wi₁) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hbI₂ : Icc (t₀ - w) (t₀ + w) ⊆ Icc (t₀ - wi₂) (t₀ + wi₂) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hbI₃ : Icc (r₀ - w) (r₀ + w) ⊆ Icc (r₀ - wi₃) (r₀ + wi₃) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hself : ∀ P : PlaneDiagram n, (∀ l τ, DifferentiableAt ℝ (P l) τ ∧
      dist (P l τ) (c e l τ) < ε ∧ dist (deriv (P l) τ) (deriv (c e l) τ) < ε) →
      P.arcSelfMeet i a b = ∅ ∧ P.arcSelfMeet j a' b' = ∅ ∧ P.arcSelfMeet k a'' b'' = ∅ := by
    intro P hP
    have key : ∀ (l : Fin n) (S : Set ℝ) (α β : ℝ), InjOn (P l) S → Icc α β ⊆ S →
        P.arcSelfMeet l α β = ∅ := by
      intro l S α β hinj hsub
      refine Set.eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨p1, p2, p3, p4⟩ := hp
      exact absurd (hinj (hsub p1) (hsub p2) p4) (ne_of_lt p3)
    exact ⟨key i _ a b (I₁ (P i) fun τ _ => ⟨(hP i τ).1, (hP i τ).2.2.le.trans hεi₁⟩)
        (hsub₁.trans hbI₁),
      key j _ a' b' (I₂ (P j) fun τ _ => ⟨(hP j τ).1, (hP j τ).2.2.le.trans hεi₂⟩)
        (hsub₂.trans hbI₂),
      key k _ a'' b'' (I₃ (P k) fun τ _ => ⟨(hP k τ).1, (hP k τ).2.2.le.trans hεi₃⟩)
        (hsub₃.trans hbI₃)⟩
  obtain ⟨sD₁, sD₂, sD₃⟩ := hself D hDc
  obtain ⟨sH₁, sH₂, sH₃⟩ := hself H hHc
  -- common points of curves close to two branches lie where the bump is one
  have hloc : ∀ (l l' : Fin n) (c₁ c₂ m : ℝ), ε ≤ m →
      (∀ P₁ P₂ : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ x ∈ Icc (c₁ - w) (c₁ + w), dist (P₁ x) (c e l x) ≤ m) →
        (∀ y ∈ Icc (c₂ - w) (c₂ + w), dist (P₂ y) (c e l' y) ≤ m) →
        ∀ x ∈ Icc (c₁ - w) (c₁ + w), ∀ y ∈ Icc (c₂ - w) (c₂ + w), P₁ x = P₂ y →
          |x - c₁| < η₀ ∧ |y - c₂| < η₀) →
      (∀ x, |x - c₁| < η₀ → χ (c e l x) = 1) → (∀ y, |y - c₂| < η₀ → χ (c e l' y) = 1) →
      ∀ Q₁ Q₂ : ℝ → EuclideanSpace ℝ (Fin 2), (∀ x, dist (Q₁ x) (c e l x) < ε) →
        (∀ y, dist (Q₂ y) (c e l' y) < ε) →
        ∀ x ∈ Icc (c₁ - w) (c₁ + w), ∀ y ∈ Icc (c₂ - w) (c₂ + w), Q₁ x = Q₂ y →
          χ (c e l x) = 1 ∧ χ (c e l' y) = 1 := by
    intro l l' c₁ c₂ m hm hM hN hN' Q₁ Q₂ hQ₁ hQ₂ x hx y hy hxy
    obtain ⟨h2, h3⟩ := hM Q₁ Q₂ (fun a _ => (hQ₁ a).le.trans hm) (fun b _ => (hQ₂ b).le.trans hm)
      x hx y hy hxy
    exact ⟨hN x h2, hN' y h3⟩
  -- the common points of two arcs of a diagram that is the curve of a time `u` near the
  -- triple point
  have hmeet : ∀ (P : PlaneDiagram n) (u : ℝ), (∀ l τ, dist (P l τ) (c e l τ) < ε) →
      (∀ l τ, dist (c u l τ) (c e l τ) < ε) → (∀ l τ, χ (c e l τ) = 1 → P l τ = c u l τ) →
      ∀ (l l' : Fin n) (c₁ c₂ α β α' β' : ℝ) (W : ℝ × ℝ),
        (∀ Q₁ Q₂ : ℝ → EuclideanSpace ℝ (Fin 2), (∀ x, dist (Q₁ x) (c e l x) < ε) →
          (∀ y, dist (Q₂ y) (c e l' y) < ε) →
          ∀ x ∈ Icc (c₁ - w) (c₁ + w), ∀ y ∈ Icc (c₂ - w) (c₂ + w), Q₁ x = Q₂ y →
            χ (c e l x) = 1 ∧ χ (c e l' y) = 1) →
        Icc α β ⊆ Icc (c₁ - w) (c₁ + w) → Icc α' β' ⊆ Icc (c₂ - w) (c₂ + w) →
        (∀ τ ∈ Icc (c₁ - w) (c₁ + w), D l τ ∈ Metric.closedBall (c e i s₀) R → τ ∈ Icc α β) →
        (∀ τ ∈ Icc (c₂ - w) (c₂ + w), D l' τ ∈ Metric.closedBall (c e i s₀) R →
          τ ∈ Icc α' β') →
        W.1 ∈ Ioo (c₁ - w) (c₁ + w) → W.2 ∈ Ioo (c₂ - w) (c₂ + w) → c u l W.1 = c u l' W.2 →
        (∀ x ∈ Icc (c₁ - w) (c₁ + w), ∀ y ∈ Icc (c₂ - w) (c₂ + w), c u l x = c u l' y →
          (x, y) = W) →
        P.arcMeet l α β l' α' β' = {W} ∧ P l W.1 = P l' W.2 := by
    intro P u hP hu hPu l l' c₁ c₂ α β α' β' W hlc hs hs' hα hα' hW1 hW2 hWeq hWu
    have hW1' := Ioo_subset_Icc_self hW1
    have hW2' := Ioo_subset_Icc_self hW2
    have hχW := hlc (c u l) (c u l') (hu l) (hu l') W.1 hW1' W.2 hW2' hWeq
    have hPW : P l W.1 = P l' W.2 := by
      rw [hPu l _ hχW.1, hPu l' _ hχW.2]
      exact hWeq
    refine ⟨?_, hPW⟩
    ext p
    simp only [PlaneDiagram.arcMeet, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hχp := hlc (P l) (P l') (hP l) (hP l') p.1 (hs h1) p.2 (hs' h2) h3
      rw [hPu l _ hχp.1, hPu l' _ hχp.2] at h3
      exact hWu p.1 (hs h1) p.2 (hs' h2) h3
    · intro hp
      rw [hp]
      exact ⟨hα _ hW1' (Metric.ball_subset_closedBall (hDin l _ (hχin l _ hχW.1))),
        hα' _ hW2' (Metric.ball_subset_closedBall (hDin l' _ (hχin l' _ hχW.2))), hPW⟩
  obtain ⟨hX1, hX2, hXeq, hXu, hY1, hY2, hYeq, hYu, hZ1, hZ2, hZeq, hZu⟩ :=
    LT s (hse'.trans_le hδL')
  obtain ⟨hX1', hX2', hXeq', hXu', hY1', hY2', hYeq', hYu', hZ1', hZ2', hZeq', hZu'⟩ :=
    LT t (hte'.trans_le hδL')
  have hl₁₂ := hloc i j s₀ t₀ m₁₂ hεm₁₂ M₁₂ (fun x hx => N₁ x (hx.trans_le hη₀₁))
    (fun y hy => N₂ y (hy.trans_le hη₀₂))
  have hl₁₃ := hloc i k s₀ r₀ m₁₃ hεm₁₃ M₁₃ (fun x hx => N₁ x (hx.trans_le hη₀₁))
    (fun y hy => N₃ y (hy.trans_le hη₀₃))
  have hl₂₃ := hloc j k t₀ r₀ m₂₃ hεm₂₃ M₂₃ (fun x hx => N₂ x (hx.trans_le hη₀₂))
    (fun y hy => N₃ y (hy.trans_le hη₀₃))
  have hα₁ : ∀ τ ∈ Icc (s₀ - w) (s₀ + w), D i τ ∈ Metric.closedBall (c e i s₀) R →
      τ ∈ Icc a b := fun τ hτ hmem => ((hab τ hτ).1).1 hmem
  have hα₂ : ∀ τ ∈ Icc (t₀ - w) (t₀ + w), D j τ ∈ Metric.closedBall (c e i s₀) R →
      τ ∈ Icc a' b' := fun τ hτ hmem => ((hab' τ hτ).1).1 hmem
  have hα₃ : ∀ τ ∈ Icc (r₀ - w) (r₀ + w), D k τ ∈ Metric.closedBall (c e i s₀) R →
      τ ∈ Icc a'' b'' := fun τ hτ hmem => ((hab'' τ hτ).1).1 hmem
  have mD := hmeet D s (fun l τ => (hDc l τ).2.1) hSc (fun l τ _ => hD l τ)
  have mH := hmeet H t (fun l τ => (hHc l τ).2.1) hTc hHone
  obtain ⟨xD, xDe⟩ := mD i j s₀ t₀ a b a' b' (X s) hl₁₂ hsub₁ hsub₂ hα₁ hα₂ hX1 hX2 hXeq hXu
  obtain ⟨yD, yDe⟩ := mD i k s₀ r₀ a b a'' b'' (Y s) hl₁₃ hsub₁ hsub₃ hα₁ hα₃ hY1 hY2 hYeq hYu
  obtain ⟨zD, zDe⟩ := mD j k t₀ r₀ a' b' a'' b'' (Z s) hl₂₃ hsub₂ hsub₃ hα₂ hα₃ hZ1 hZ2 hZeq
    hZu
  obtain ⟨xH, xHe⟩ := mH i j s₀ t₀ a b a' b' (X t) hl₁₂ hsub₁ hsub₂ hα₁ hα₂ hX1' hX2' hXeq'
    hXu'
  obtain ⟨yH, yHe⟩ := mH i k s₀ r₀ a b a'' b'' (Y t) hl₁₃ hsub₁ hsub₃ hα₁ hα₃ hY1' hY2' hYeq'
    hYu'
  obtain ⟨zH, zHe⟩ := mH j k t₀ r₀ a' b' a'' b'' (Z t) hl₂₃ hsub₂ hsub₃ hα₂ hα₃ hZ1' hZ2'
    hZeq' hZu'
  -- the diagrams agree outside the open arcs
  have hagree : ∀ l u, ¬ PlaneDiagram.InArc i a b l u → ¬ PlaneDiagram.InArc j a' b' l u →
      ¬ PlaneDiagram.InArc k a'' b'' l u → H l u = D l u ∧ (H.IsOver l u ↔ D.IsOver l u) := by
    intro l u h1 h2 h3
    have h4 : D l u ∉ Metric.ball (c e i s₀) R := fun hmem => by
      rcases (hMD.2 l u).1 hmem with h | h | h
      exacts [h1 h, h2 h, h3 h]
    have h5 : c e l u ∉ Metric.ball (c e i s₀) ρ := fun hmem =>
      h4 (hDin l u (Metric.mem_ball.1 hmem))
    exact ⟨hHoff l u h5, hov l u h5⟩
  -- the order of the crossings along the arcs is reversed
  have ord : ∀ {σ p q p' q' : ℝ}, σ = 1 ∨ σ = -1 → 0 < σ * (s - e) * (p - q) →
      0 < σ * (t - e) * (p' - q') → p < q ∧ q' < p' ∨ q < p ∧ p' < q' := by
    intro σ p q p' q' hσ h1 h2
    have hs0 : s - e < 0 := by linarith
    have ht0 : 0 < t - e := by linarith
    rcases hσ with rfl | rfl
    · rw [one_mul] at h1 h2
      exact Or.inl ⟨by linarith [neg_of_mul_pos_right h1 hs0.le],
        by linarith [pos_of_mul_pos_right h2 ht0.le]⟩
    · have h1' : 0 < (s - e) * (q - p) := by linarith
      have h2' : 0 < (t - e) * (q' - p') := by linarith
      exact Or.inr ⟨by linarith [neg_of_mul_pos_right h1' hs0.le],
        by linarith [pos_of_mul_pos_right h2' ht0.le]⟩
  obtain ⟨o1, o2, o3⟩ := LS s (ne_of_lt hse) (hse'.trans_le hδL')
  obtain ⟨o1', o2', o3'⟩ := LS t (ne_of_gt het) (hte'.trans_le hδL')
  -- overcrossings
  have habs : ∀ {x c₀ : ℝ}, x ∈ Ioo (c₀ - w) (c₀ + w) → |x - c₀| ≤ w := fun hx => by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have habs' : ∀ {x c₀ d : ℝ}, x ∈ Ioo (c₀ - w) (c₀ + w) → w ≤ d → |x - c₀| < d :=
    fun hx hd => by
      rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2]
  -- the signs of the crossings of the diagram of the time `s`
  have eD : ∀ l, D l = c s l := fun l => funext (hD l)
  have g₁₂ : 0 < planeDet (deriv (c e i) s₀) (deriv (c e j) t₀) ↔
      0 < planeDet (deriv (D i) (X s).1) (deriv (D j) (X s).2) := by
    rw [eD i, eD j]
    exact (S₁₂ s (X s).1 (X s).2 (hse'.trans_le hδs₁₂) (habs' hX1 (hww.trans hw₂s₁₂))
      (habs' hX2 (hww.trans hw₂s₁₂))).symm
  have g₁₃ : 0 < planeDet (deriv (c e i) s₀) (deriv (c e k) r₀) ↔
      0 < planeDet (deriv (D i) (Y s).1) (deriv (D k) (Y s).2) := by
    rw [eD i, eD k]
    exact (S₁₃ s (Y s).1 (Y s).2 (hse'.trans_le hδs₁₃) (habs' hY1 (hww.trans hw₂s₁₃))
      (habs' hY2 (hww.trans hw₂s₁₃))).symm
  have g₂₃ : 0 < planeDet (deriv (c e j) t₀) (deriv (c e k) r₀) ↔
      0 < planeDet (deriv (D j) (Z s).1) (deriv (D k) (Z s).2) := by
    rw [eD j, eD k]
    exact (S₂₃ s (Z s).1 (Z s).2 (hse'.trans_le hδs₂₃) (habs' hZ1 (hww.trans hw₂s₂₃))
      (habs' hZ2 (hww.trans hw₂s₂₃))).symm
  exact ⟨R, a, b, a', b', a'', b'', X s, Y s, Z s, X t, Y t, Z t, by linarith,
    ⟨hagree,
      ⟨hMD, sD₁, sD₂, sD₃, xD, yD, zD, hD₁₂ _ _ (habs hX1) (habs hX2) xDe,
        hD₁₃ _ _ (habs hY1) (habs hY2) yDe, hD₂₃ _ _ (habs hZ1) (habs hZ2) zDe⟩,
      ⟨hMH, sH₁, sH₂, sH₃, xH, yH, zH, hH₁₂ _ _ (habs hX1') (habs hX2') xHe,
        hH₁₃ _ _ (habs hY1') (habs hY2') yHe, hH₂₃ _ _ (habs hZ1') (habs hZ2') zHe⟩,
      ord hσ₁ o1 o1', ord hσ₂ o2 o2', ord hσ₃ o3 o3'⟩, g₁₂, g₁₃, g₂₃⟩

/-- **The third Reidemeister move at a triple point of the projection of a family of links.**
Let `F` be a smooth family of links in `ℝ³` whose vertical projection has a nondegenerate triple
point at the time `e`, the branches through the parameters `s₀`, `t₀`, `r₀` of the components
`i`, `j`, `k` lying over it in decreasing order of height.  For every small bump `χ` at the
triple point and all times `s < e < t` close to `e`, let `G` be the hybrid link, read from the
family at the time `s + (t - s) χ` (so it is `F t` over the disc where `χ = 1` and `F s` where
`χ = 0`), and let `D` and `H` be diagrams of `F s` and of `G` with the same overcrossings at the
points that at the time `e` lie outside the support of `χ`.  Then `H` is obtained from `D` by
sliding a triangle in a round disc about the triple point of radius at least `2 ρ`. -/
theorem IsTripleTime.exists_slidesTriangle
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ} {i j k : Fin n}
    {s₀ t₀ r₀ : ℝ} (he : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s₀ t₀ r₀)
    (h₁₂ : F e j t₀ 2 < F e i s₀ 2) (h₂₃ : F e k r₀ 2 < F e j t₀ 2) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ (vertProj (F e i s₀)) ρ → ∃ δ > 0,
      ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
      ∀ (G : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D H : PlaneDiagram n),
        (∀ l τ, G l τ = F (s + (t - s) * χ (vertProj (F e l τ))) l τ) →
        D.IsProjectionOf (F s) → H.IsProjectionOf G →
        (∀ l τ, vertProj (F e l τ) ∉ Metric.ball (vertProj (F e i s₀)) ρ →
          (H.IsOver l τ ↔ D.IsOver l τ)) →
        ∃ R a b a' b' a'' b'' x y z x' y' z', 2 * ρ ≤ R ∧
          D.SlidesTriangle H (vertProj (F e i s₀)) R i j k a b a' b' a'' b'' x y z x' y' z' ∧
          (0 < planeDet (deriv (fun t => vertProj (F e i t)) s₀)
              (deriv (fun t => vertProj (F e j t)) t₀) ↔
            0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2)) ∧
          (0 < planeDet (deriv (fun t => vertProj (F e i t)) s₀)
              (deriv (fun t => vertProj (F e k t)) r₀) ↔
            0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2)) ∧
          (0 < planeDet (deriv (fun t => vertProj (F e j t)) t₀)
              (deriv (fun t => vertProj (F e k t)) r₀) ↔
            0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2)) := by
  have hc : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => vertProj (F p.1 l p.2) := fun l =>
    contDiff_vertProj.comp (hF l)
  have hper : ∀ u l, Function.Periodic (fun t => vertProj (F u l t)) (2 * Real.pi) :=
    fun u l t => congrArg vertProj ((F u).periodic l t)
  have mr : ∀ {x y z : ℝ}, y ≤ z → min x y ≤ z := min_le_of_right_le
  -- points of the circles near the event parameters are different
  obtain ⟨d₁₂, hd₁₂, P₁₂⟩ := exists_pos_forall_not_sameParam he.not_sameParam₁₂
  obtain ⟨d₁₃, hd₁₃, P₁₃⟩ := exists_pos_forall_not_sameParam he.not_sameParam₁₃
  obtain ⟨d₂₃, hd₂₃, P₂₃⟩ := exists_pos_forall_not_sameParam he.not_sameParam₂₃
  -- the heights of the three branches near the event are separated by two levels
  have hht : ∀ l, Continuous fun p : ℝ × ℝ => F p.1 l p.2 2 := fun l =>
    (contDiff_piLp_apply (𝕜 := ℝ) (n := 1) (p := 2) (i := (2 : Fin 3))).continuous.comp
      (hF l).continuous
  obtain ⟨m₁, hm₁a, hm₁b⟩ := exists_between h₁₂
  obtain ⟨m₂, hm₂a, hm₂b⟩ := exists_between h₂₃
  obtain ⟨dh₁, hdh₁, T₁⟩ := exists_pos_forall_lt_of_continuous (hht i) (e := e) (a₀ := s₀) hm₁b
  obtain ⟨dh₂, hdh₂, T₂⟩ := exists_pos_forall_lt_of_continuous (hht j).neg (e := e) (a₀ := t₀)
    (m := -m₁) (neg_lt_neg hm₁a)
  obtain ⟨dh₃, hdh₃, T₃⟩ := exists_pos_forall_lt_of_continuous (hht j) (e := e) (a₀ := t₀) hm₂b
  obtain ⟨dh₄, hdh₄, T₄⟩ := exists_pos_forall_lt_of_continuous (hht k).neg (e := e) (a₀ := r₀)
    (m := -m₂) (neg_lt_neg hm₂a)
  obtain ⟨dh, hdh, hb₁, hb₂, hb₃, hb₄⟩ : ∃ dh > 0, dh ≤ dh₁ ∧ dh ≤ dh₂ ∧ dh ≤ dh₃ ∧ dh ≤ dh₄ :=
    ⟨min dh₁ (min dh₂ (min dh₃ dh₄)), by positivity, min_le_left _ _, mr (min_le_left _ _),
      mr (mr (min_le_left _ _)), mr (mr (min_le_right _ _))⟩
  obtain ⟨w₁, hw₁, hc₁, hc₂, hc₃, hc₄⟩ : ∃ w₁ > 0, w₁ ≤ d₁₂ ∧ w₁ ≤ d₁₃ ∧ w₁ ≤ d₂₃ ∧
      w₁ ≤ dh / 2 :=
    ⟨min d₁₂ (min d₁₃ (min d₂₃ (dh / 2))), by positivity, min_le_left _ _,
      mr (min_le_left _ _), mr (mr (min_le_left _ _)), mr (mr (min_le_right _ _))⟩
  obtain ⟨w, hw, hww, ρ₀, hρ₀, K⟩ := IsTripleTime.exists_slidesTriangle_of_isOver
    (c := fun u l τ => vertProj (F u l τ)) hc hper he hw₁
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρρ χ hχ => ?_⟩
  obtain ⟨δ', hδ', K'⟩ := K ρ hρ hρρ χ hχ
  refine ⟨min δ' dh, lt_min hδ' hdh, fun s t hs hse het ht G D H hG hDp hHp hov => ?_⟩
  have hst : s ≤ t := (hse.trans het).le
  have hu : ∀ u, s ≤ u → u ≤ t → |u - e| < dh := fun u h1 h2 => by
    rw [abs_lt]
    constructor <;> linarith [min_le_right δ' dh]
  have hwd : ∀ {x c₀ : ℝ}, |x - c₀| ≤ w → |x - c₀| < dh := fun hx => by linarith
  have hθ : ∀ l τ, s ≤ s + (t - s) * χ (vertProj (F e l τ)) ∧
      s + (t - s) * χ (vertProj (F e l τ)) ≤ t := by
    intro l τ
    have h1 := hχ.mem_Icc (vertProj (F e l τ))
    have hts : 0 ≤ t - s := by linarith
    have h2 : (t - s) * χ (vertProj (F e l τ)) ≤ (t - s) * 1 :=
      mul_le_mul_of_nonneg_left h1.2 hts
    exact ⟨le_add_of_nonneg_right (mul_nonneg hts h1.1), by linarith⟩
  -- the heights of the branches in the boxes, at any times between `s` and `t`
  have H₁₂ : ∀ u u' a b, s ≤ u → u ≤ t → s ≤ u' → u' ≤ t → |a - s₀| ≤ w → |b - t₀| ≤ w →
      F u' j b 2 < F u i a 2 := by
    intro u u' a b h1 h2 h3 h4 ha hb
    have k1 : m₁ < F u i a 2 := T₁ u a ((hu u h1 h2).trans_le hb₁) ((hwd ha).trans_le hb₁)
    have k2 : -m₁ < -(F u' j b 2) :=
      T₂ u' b ((hu u' h3 h4).trans_le hb₂) ((hwd hb).trans_le hb₂)
    linarith
  have H₁₃ : ∀ u u' a q, s ≤ u → u ≤ t → s ≤ u' → u' ≤ t → |a - s₀| ≤ w → |q - r₀| ≤ w →
      F u' k q 2 < F u i a 2 := by
    intro u u' a q h1 h2 h3 h4 ha hq
    have k1 : m₁ < F u i a 2 := T₁ u a ((hu u h1 h2).trans_le hb₁) ((hwd ha).trans_le hb₁)
    have k2 : -m₂ < -(F u' k q 2) :=
      T₄ u' q ((hu u' h3 h4).trans_le hb₄) ((hwd hq).trans_le hb₄)
    linarith
  have H₂₃ : ∀ u u' b q, s ≤ u → u ≤ t → s ≤ u' → u' ≤ t → |b - t₀| ≤ w → |q - r₀| ≤ w →
      F u' k q 2 < F u j b 2 := by
    intro u u' b q h1 h2 h3 h4 hb hq
    have k1 : m₂ < F u j b 2 := T₃ u b ((hu u h1 h2).trans_le hb₃) ((hwd hb).trans_le hb₃)
    have k2 : -m₂ < -(F u' k q 2) :=
      T₄ u' q ((hu u' h3 h4).trans_le hb₄) ((hwd hq).trans_le hb₄)
    linarith
  have hGθ : ∀ l τ, G l τ 2 = F (s + (t - s) * χ (vertProj (F e l τ))) l τ 2 := fun l τ => by
    rw [hG]
  refine K' s t (by linarith [min_le_left δ' dh]) hse het (by linarith [min_le_left δ' dh]) D H
    hDp.1 (fun l τ => ?_) hov ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hHp.1, hG]
  · intro a b ha hb hab
    exact (hDp.2 i j a b hab (P₁₂ a b (ha.trans (hww.trans hc₁)) (hb.trans (hww.trans hc₁)))).2
      (H₁₂ s s a b le_rfl hst le_rfl hst ha hb)
  · intro a q ha hq hab
    exact (hDp.2 i k a q hab (P₁₃ a q (ha.trans (hww.trans hc₂)) (hq.trans (hww.trans hc₂)))).2
      (H₁₃ s s a q le_rfl hst le_rfl hst ha hq)
  · intro b q hb hq hab
    exact (hDp.2 j k b q hab (P₂₃ b q (hb.trans (hww.trans hc₃)) (hq.trans (hww.trans hc₃)))).2
      (H₂₃ s s b q le_rfl hst le_rfl hst hb hq)
  · intro a b ha hb hab
    refine (hHp.2 i j a b hab
      (P₁₂ a b (ha.trans (hww.trans hc₁)) (hb.trans (hww.trans hc₁)))).2 ?_
    rw [hGθ, hGθ]
    exact H₁₂ _ _ a b (hθ i a).1 (hθ i a).2 (hθ j b).1 (hθ j b).2 ha hb
  · intro a q ha hq hab
    refine (hHp.2 i k a q hab
      (P₁₃ a q (ha.trans (hww.trans hc₂)) (hq.trans (hww.trans hc₂)))).2 ?_
    rw [hGθ, hGθ]
    exact H₁₃ _ _ a q (hθ i a).1 (hθ i a).2 (hθ k q).1 (hθ k q).2 ha hq
  · intro b q hb hq hab
    refine (hHp.2 j k b q hab
      (P₂₃ b q (hb.trans (hww.trans hc₃)) (hq.trans (hww.trans hc₃)))).2 ?_
    rw [hGθ, hGθ]
    exact H₂₃ _ _ b q (hθ j b).1 (hθ j b).2 (hθ k q).1 (hθ k q).2 hb hq

/-- **The third Reidemeister move at a triple point of the projection of a family of links, with
its oriented form.**
Let `F` be a smooth family of links in `ℝ³` whose vertical projection has a nondegenerate triple
point at the time `e`, the branches through the parameters `s₀`, `t₀`, `r₀` of the components
`i`, `j`, `k` lying over it in decreasing order of height.  For every small bump `χ` at the
triple point and all times `s < e < t` close to `e`, let `G` be the hybrid link, read from the
family at the time `s + (t - s) χ` (so it is `F t` over the disc where `χ = 1` and `F s` where
`χ = 0`), and let `D` and `H` be diagrams of `F s` and of `G` with the same overcrossings at the
points that at the time `e` lie outside the support of `χ`.  Then `H` is obtained from `D` by a
third Reidemeister move, whose oriented form is given by the signs of the determinants of the
velocities of the upper and the middle, the upper and the lower, and the middle and the lower
branch at the triple point. -/
theorem IsTripleTime.exists_isForwardMove
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ} {i j k : Fin n}
    {s₀ t₀ r₀ : ℝ} (he : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s₀ t₀ r₀)
    (h₁₂ : F e j t₀ 2 < F e i s₀ 2) (h₂₃ : F e k r₀ 2 < F e j t₀ 2) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ (vertProj (F e i s₀)) ρ → ∃ δ > 0,
      ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
      ∀ (G : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D H : PlaneDiagram n),
        (∀ l τ, G l τ = F (s + (t - s) * χ (vertProj (F e l τ))) l τ) →
        D.IsProjectionOf (F s) → H.IsProjectionOf G →
        (∀ l τ, vertProj (F e l τ) ∉ Metric.ball (vertProj (F e i s₀)) ρ →
          (H.IsOver l τ ↔ D.IsOver l τ)) →
        D.IsForwardMove (.inr (.inr
          (decide (0 < planeDet (deriv (fun t => vertProj (F e i t)) s₀)
              (deriv (fun t => vertProj (F e j t)) t₀)),
            decide (0 < planeDet (deriv (fun t => vertProj (F e i t)) s₀)
              (deriv (fun t => vertProj (F e k t)) r₀)),
            decide (0 < planeDet (deriv (fun t => vertProj (F e j t)) t₀)
              (deriv (fun t => vertProj (F e k t)) r₀))))) H := by
  obtain ⟨ρ₀, hρ₀, h⟩ := he.exists_slidesTriangle F hF h₁₂ h₂₃
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
  obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
  refine ⟨δ, hδ, fun s t h1 h2 h3 h4 G D H hG hD hH hover => ?_⟩
  obtain ⟨R, a, b, a', b', a'', b'', x, y, z, x', y', z', -, hs, g₁, g₂, g₃⟩ :=
    h s t h1 h2 h3 h4 G D H hG hD hH hover
  exact ⟨_, R, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hs,
    decide_eq_true_iff.trans g₁, decide_eq_true_iff.trans g₂, decide_eq_true_iff.trans g₃⟩

end Diagram
