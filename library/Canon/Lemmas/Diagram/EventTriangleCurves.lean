/-
A triple point of a family of closed plane curves turns a triangle over in a round disc.
-/
import Canon.Lemmas.Diagram.EventCurves
import Canon.Lemmas.Diagram.EventTriangle

/-!
# A triple point turns a triangle over, for families of plane curves

Let `c` be a jointly smooth family of systems of closed plane curves which has, at the time `e`,
a nondegenerate triple point (`Diagram.IsLocalTriple`: only conditions at the point of the
event).  For times `s < e < t` near `e`, the system of the time `s` and the hybrid of the times
`s` and `t` made with a small bump at the triple point (`Diagram.hybridCurves`) differ only
inside a round disc, which both meet in the same three arcs; in either system the three arcs
have no double points and meet pairwise exactly once (`Diagram.IsTriangleArcs`), along each arc
the order of its two crossings is opposite in the two systems, and every crossing keeps its
sense.

The statement is for the curves alone, with the disc and the arcs exposed, and under the local
hypothesis only.

## Main result

* `Diagram.IsLocalTriple.exists_disc_triangle`: the triangle in the round disc.
-/

open scoped ContDiff Topology
open Set Filter

namespace Diagram

variable {n : ℕ}

open PlaneDiagram

/-- **A triple point is a triangle turned over in a round disc.**  Let `c` be a jointly smooth
family of systems of closed plane curves with a nondegenerate triple point at the time `e`,
where the branches through the parameters `s₀`, `t₀`, `r₀` of the curves `i`, `j`, `k` meet.
For every small bump `χ` at the triple point and all times `s < e < t` close to `e` there are
a round disc about the triple point, of radius between `2 ρ` and `R₁`, and arcs `[a, b]`,
`[a', b']`, `[a'', b'']` of the three curves, inside the parameter boxes of half-width `w₁` about
`s₀`, `t₀`, `r₀`, such that: the system of the time `s` and the hybrid of the times `s` and `t`
differ only inside the disc, which meets both of them exactly in the three arcs; the points of the
circles off the open arcs lie, at the time `e`, outside the support of the bump; in either
system the three arcs have no double points and meet pairwise in exactly one point, on the open
arcs; along each arc the two crossings come in opposite orders in the two systems; and each of
the three crossings has the same sense in the two systems. -/
theorem IsLocalTriple.exists_disc_triangle {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 l p.2)
    (hper : ∀ u l, Function.Periodic (c u l) (2 * Real.pi)) {e : ℝ} {i j k : Fin n}
    {s₀ t₀ r₀ : ℝ} (he : IsLocalTriple c e i j k s₀ t₀ r₀) {R₁ w₁ : ℝ} (hR₁ : 0 < R₁)
    (hw₁ : 0 < w₁) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ (c e i s₀) ρ → ∃ δ > 0, ∀ s t,
      e - δ < s → s < e → e < t → t < e + δ →
      ∃ (R a b a' b' a'' b'' : ℝ) (x y z x' y' z' : ℝ × ℝ), 2 * ρ ≤ R ∧ R ≤ R₁ ∧
        Icc a b ⊆ Icc (s₀ - w₁) (s₀ + w₁) ∧ Icc a' b' ⊆ Icc (t₀ - w₁) (t₀ + w₁) ∧
        Icc a'' b'' ⊆ Icc (r₀ - w₁) (r₀ + w₁) ∧
        CurvesChangedInDisc (c s) (hybridCurves c e χ s t) (c e i s₀) R
          (fun l u => OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u)
          (fun l u => InArc i a b l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u) ∧
        (∀ l u, ¬ (InArc i a b l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u) →
          c e l u ∉ Metric.ball (c e i s₀) ρ) ∧
        IsTriangleArcs (c s) i j k a b a' b' a'' b'' x y z ∧
        IsTriangleArcs (hybridCurves c e χ s t) i j k a b a' b' a'' b'' x' y' z' ∧
        (x.1 < y.1 ∧ y'.1 < x'.1 ∨ y.1 < x.1 ∧ x'.1 < y'.1) ∧
        (x.2 < z.1 ∧ z'.1 < x'.2 ∨ z.1 < x.2 ∧ x'.2 < z'.1) ∧
        (y.2 < z.2 ∧ z'.2 < y'.2 ∨ z.2 < y.2 ∧ y'.2 < z'.2) ∧
        (0 < planeDet (deriv (c s i) x.1) (deriv (c s j) x.2) ↔
          0 < planeDet (deriv (hybridCurves c e χ s t i) x'.1)
            (deriv (hybridCurves c e χ s t j) x'.2)) ∧
        (0 < planeDet (deriv (c s i) y.1) (deriv (c s k) y.2) ↔
          0 < planeDet (deriv (hybridCurves c e χ s t i) y'.1)
            (deriv (hybridCurves c e χ s t k) y'.2)) ∧
        (0 < planeDet (deriv (c s j) z.1) (deriv (c s k) z.2) ↔
          0 < planeDet (deriv (hybridCurves c e χ s t j) z'.1)
            (deriv (hybridCurves c e χ s t k) z'.2)) := by
  have mr : ∀ {x y z : ℝ}, y ≤ z → min x y ≤ z := min_le_of_right_le
  have hγ : ∀ l, ContDiff ℝ ∞ (c e l) := fun l => (hc l).comp (contDiff_prodMk_right e)
  have hγ1 : ∀ l, ContDiff ℝ 1 (c e l) := fun l => (hγ l).of_le (by simp)
  have hγc : ∀ l, Continuous (c e l) := fun l => (hγ l).continuous
  have hx₂ : c e j t₀ = c e i s₀ := he.eq₁₂.symm
  have hx₃ : c e k r₀ = c e i s₀ := he.eq₂₃.symm.trans hx₂
  have ht₁₂ := he.planeDet_ne_zero₁₂
  have ht₁₃ := he.planeDet_ne_zero₁₃
  have ht₂₃ := he.planeDet_ne_zero₂₃
  -- arcs, injectivity and signs near each branch
  obtain ⟨wa₁, hwa₁, A₁⟩ := exists_pos_forall_mul_inner_pos (hγ1 i) he.deriv_ne_zero₁
  obtain ⟨wa₂, hwa₂, A₂⟩ := exists_pos_forall_mul_inner_pos (hγ1 j) he.deriv_ne_zero₂
  obtain ⟨wa₃, hwa₃, A₃⟩ := exists_pos_forall_mul_inner_pos (hγ1 k) he.deriv_ne_zero₃
  obtain ⟨wi₁, hwi₁, ηi₁, hηi₁, I₁⟩ := exists_pos_injOn_of_close (hγ1 i) he.deriv_ne_zero₁
  obtain ⟨wi₂, hwi₂, ηi₂, hηi₂, I₂⟩ := exists_pos_injOn_of_close (hγ1 j) he.deriv_ne_zero₂
  obtain ⟨wi₃, hwi₃, ηi₃, hηi₃, I₃⟩ := exists_pos_injOn_of_close (hγ1 k) he.deriv_ne_zero₃
  obtain ⟨ds₁₂, hds₁₂, S₁₂⟩ := exists_pos_forall_planeDet_pos_iff (c₁ := fun u => c u i)
    (c₂ := fun u => c u j) (hc i) (hc j) ht₁₂
  obtain ⟨ds₁₃, hds₁₃, S₁₃⟩ := exists_pos_forall_planeDet_pos_iff (c₁ := fun u => c u i)
    (c₂ := fun u => c u k) (hc i) (hc k) ht₁₃
  obtain ⟨ds₂₃, hds₂₃, S₂₃⟩ := exists_pos_forall_planeDet_pos_iff (c₁ := fun u => c u j)
    (c₂ := fun u => c u k) (hc j) (hc k) ht₂₃
  -- a parameter box of the first branch which is mapped into the disc of radius `R₁`
  obtain ⟨wR, hwR, WR⟩ : ∃ wR > 0, ∀ a, |a - s₀| ≤ wR → dist (c e i a) (c e i s₀) ≤ R₁ := by
    obtain ⟨ν, hν, h1⟩ := Metric.continuousAt_iff.1 ((hγc i).continuousAt (x := s₀)) R₁ hR₁
    exact ⟨ν / 2, by positivity, fun a ha => (h1 (by rw [Real.dist_eq]; linarith)).le⟩
  -- the half-width of the boxes
  obtain ⟨w₂, hw₂, hw₂₁, hw₂a₁, hw₂a₂, hw₂a₃, hw₂i₁, hw₂i₂, hw₂i₃, hw₂s₁₂, hw₂s₁₃, hw₂s₂₃,
      hw₂R⟩ :
      ∃ w₂ > 0, w₂ ≤ w₁ ∧ w₂ ≤ wa₁ ∧ w₂ ≤ wa₂ ∧ w₂ ≤ wa₃ ∧ w₂ ≤ wi₁ ∧ w₂ ≤ wi₂ ∧ w₂ ≤ wi₃ ∧
        w₂ ≤ ds₁₂ ∧ w₂ ≤ ds₁₃ ∧ w₂ ≤ ds₂₃ ∧ w₂ ≤ wR :=
    ⟨min w₁ (min wa₁ (min wa₂ (min wa₃ (min wi₁ (min wi₂ (min wi₃
      (min ds₁₂ (min ds₁₃ (min ds₂₃ wR))))))))), by positivity,
      min_le_left _ _, mr (min_le_left _ _), mr (mr (min_le_left _ _)),
      mr (mr (mr (min_le_left _ _))), mr (mr (mr (mr (min_le_left _ _)))),
      mr (mr (mr (mr (mr (min_le_left _ _))))), mr (mr (mr (mr (mr (mr (min_le_left _ _)))))),
      mr (mr (mr (mr (mr (mr (mr (min_le_left _ _))))))),
      mr (mr (mr (mr (mr (mr (mr (mr (min_le_left _ _)))))))),
      mr (mr (mr (mr (mr (mr (mr (mr (mr (min_le_left _ _))))))))),
      mr (mr (mr (mr (mr (mr (mr (mr (mr (min_le_right _ _)))))))))⟩
  obtain ⟨w, hw, hww, δL, hδL, X, Y, Z, σ₁, σ₂, σ₃, hσ₁, hσ₂, hσ₃, LT, LS⟩ :=
    Reidemeister.Smooth.exists_local_triple (c₁ := fun u => c u i) (c₂ := fun u => c u j)
      (c₃ := fun u => c u k) (hc i) (hc j) (hc k) he.eq₁₂ he.eq₂₃ ht₁₂ ht₁₃ ht₂₃
      he.injective_fderiv w₂ hw₂
  have hww₁ : w ≤ w₁ := hww.trans hw₂₁
  -- parameters mapped to the triple point are the three event parameters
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
  -- the radius of the disc is at most `R₁`: an end of the arc of the first branch at the time
  -- `e` lies on the circle of radius `R` and in the box mapped into the disc of radius `R₁`
  have hRR₁ : R ≤ R₁ := by
    obtain ⟨-, a₀, b₀, hab₀⟩ := HA (c e) (fun l => (hγ1 l).differentiable one_ne_zero)
      fun l τ => ⟨by rw [dist_self]; exact hηa.le, by rw [dist_self]; exact hηa.le⟩
    obtain ⟨α, β, hα, hβ, hαβ⟩ : ∃ a b, a ∈ Ioo (s₀ - w) s₀ ∧ b ∈ Ioo s₀ (s₀ + w) ∧
        ∀ τ ∈ Icc (s₀ - w) (s₀ + w), (dist (c e i τ) (c e i s₀) ≤ R ↔ τ ∈ Icc a b) ∧
          (dist (c e i τ) (c e i s₀) < R ↔ τ ∈ Ioo a b) := ⟨a₀ 0, b₀ 0, hab₀ 0⟩
    have hmem : α ∈ Icc (s₀ - w) (s₀ + w) := ⟨hα.1.le, by linarith [hα.2]⟩
    have h1 : ¬ dist (c e i α) (c e i s₀) < R := fun h =>
      lt_irrefl α (((hαβ α hmem).2).1 h).1
    have h2 : dist (c e i α) (c e i s₀) ≤ R₁ := WR α (by
      rw [abs_le]
      constructor <;> linarith [hα.1, hα.2])
    linarith
  refine ⟨R / 2, half_pos hR, fun ρ hρ hρR χ hχ => ?_⟩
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
  -- the closeness of the two systems to the curves at the time `e`
  obtain ⟨ε, hε, hεa, hεi₁, hεi₂, hεi₃, hεR, hεm₁₂, hεm₁₃, hεm₂₃⟩ :
      ∃ ε > 0, ε ≤ ηa ∧ ε ≤ ηi₁ ∧ ε ≤ ηi₂ ∧ ε ≤ ηi₃ ∧ ε ≤ R / 4 ∧ ε ≤ m₁₂ ∧ ε ≤ m₁₃ ∧
        ε ≤ m₂₃ :=
    ⟨min ηa (min ηi₁ (min ηi₂ (min ηi₃ (min (R / 4) (min m₁₂ (min m₁₃ m₂₃)))))),
      by positivity, min_le_left _ _, mr (min_le_left _ _), mr (mr (min_le_left _ _)),
      mr (mr (mr (min_le_left _ _))), mr (mr (mr (mr (min_le_left _ _)))),
      mr (mr (mr (mr (mr (min_le_left _ _))))), mr (mr (mr (mr (mr (mr (min_le_left _ _)))))),
      mr (mr (mr (mr (mr (mr (min_le_right _ _))))))⟩
  obtain ⟨δ₁, hδ₁, HC⟩ := exists_pos_forall_hybridCurves_close hc hper hχ.contDiff e hε
  obtain ⟨δ, hδ, hδL', hδ₁', hδs₁₂, hδs₁₃, hδs₂₃⟩ : ∃ δ > 0, δ ≤ δL ∧ δ ≤ δ₁ ∧ δ ≤ ds₁₂ ∧
      δ ≤ ds₁₃ ∧ δ ≤ ds₂₃ :=
    ⟨min δL (min δ₁ (min ds₁₂ (min ds₁₃ ds₂₃))), by positivity,
      min_le_left _ _, mr (min_le_left _ _), mr (mr (min_le_left _ _)),
      mr (mr (mr (min_le_left _ _))), mr (mr (mr (min_le_right _ _)))⟩
  refine ⟨δ, hδ, fun s t hs hse het ht => ?_⟩
  have hse' : |s - e| < δ := by rw [abs_lt]; constructor <;> linarith
  have hte' : |t - e| < δ := by rw [abs_lt]; constructor <;> linarith
  -- the two systems: the time `s` and the hybrid
  obtain ⟨D, hDeq⟩ : ∃ D : Fin n → ℝ → EuclideanSpace ℝ (Fin 2), D = c s := ⟨_, rfl⟩
  obtain ⟨H, hHeq⟩ : ∃ H : Fin n → ℝ → EuclideanSpace ℝ (Fin 2),
      H = hybridCurves c e χ s t := ⟨_, rfl⟩
  have hDd : ∀ l, Differentiable ℝ (D l) := fun l => by
    rw [hDeq]
    exact ((hc l).comp (contDiff_prodMk_right s)).differentiable (by simp)
  have hHd : ∀ l, Differentiable ℝ (H l) := fun l => by
    rw [hHeq]
    exact (contDiff_hybridCurves hc hχ.contDiff s t l).differentiable (by simp)
  have hDc : ∀ l τ, dist (D l τ) (c e l τ) < ε ∧
      dist (deriv (D l) τ) (deriv (c e l) τ) < ε := by
    intro l τ
    have h1 := HC s s (hse'.trans_le hδ₁') (hse'.trans_le hδ₁') l τ
    rw [hybridCurves_self] at h1
    rw [hDeq]
    exact h1
  have hHc : ∀ l τ, dist (H l τ) (c e l τ) < ε ∧
      dist (deriv (H l) τ) (deriv (c e l) τ) < ε := by
    intro l τ
    rw [hHeq]
    exact HC s t (hse'.trans_le hδ₁') (hte'.trans_le hδ₁') l τ
  have hTc : ∀ l τ, dist (c t l τ) (c e l τ) < ε := fun l τ => by
    have h1 := HC t t (hte'.trans_le hδ₁') (hte'.trans_le hδ₁') l τ
    rw [hybridCurves_self] at h1
    exact h1.1
  have hSc : ∀ l τ, dist (c s l τ) (c e l τ) < ε := fun l τ => by
    rw [← hDeq]
    exact (hDc l τ).1
  -- the hybrid away from the triple point and near it
  have hHoff : ∀ l u, c e l u ∉ Metric.ball (c e i s₀) ρ → H l u = D l u := by
    intro l u hu
    rw [hHeq, hDeq]
    exact hybridCurves_of_eq_zero (hχ.eq_zero _ hu) s t
  have hHone : ∀ l u, χ (c e l u) = 1 → H l u = c t l u := by
    intro l u hu
    rw [hHeq]
    exact hybridCurves_of_eq_one hu s t
  have hχin : ∀ l u, χ (c e l u) = 1 → dist (c e l u) (c e i s₀) < ρ := by
    intro l u hu
    by_contra hcon
    have h1 := hχ.eq_zero (c e l u) (by rw [Metric.mem_ball]; exact hcon)
    rw [hu] at h1
    exact one_ne_zero h1
  have hDin : ∀ l u, dist (c e l u) (c e i s₀) < ρ → dist (D l u) (c e i s₀) < R := by
    intro l u hu
    linarith [dist_triangle (D l u) (c e l u) (c e i s₀), (hDc l u).1]
  have hHin : ∀ l u, dist (c e l u) (c e i s₀) < ρ → dist (H l u) (c e i s₀) < R := by
    intro l u hu
    linarith [dist_triangle (H l u) (c e l u) (c e i s₀), (hHc l u).1]
  -- the three arcs of the system of the time `s` in the disc
  obtain ⟨hfar, a₃, b₃, hab₃⟩ := HA D hDd fun l τ =>
    ⟨(hDc l τ).1.le.trans hεa, (hDc l τ).2.le.trans hεa⟩
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, a ∈ Ioo (s₀ - w) s₀ ∧ b ∈ Ioo s₀ (s₀ + w) ∧
      ∀ τ ∈ Icc (s₀ - w) (s₀ + w), (dist (D i τ) (c e i s₀) ≤ R ↔ τ ∈ Icc a b) ∧
        (dist (D i τ) (c e i s₀) < R ↔ τ ∈ Ioo a b) := ⟨a₃ 0, b₃ 0, hab₃ 0⟩
  obtain ⟨a', b', ha', hb', hab'⟩ : ∃ a b, a ∈ Ioo (t₀ - w) t₀ ∧ b ∈ Ioo t₀ (t₀ + w) ∧
      ∀ τ ∈ Icc (t₀ - w) (t₀ + w), (dist (D j τ) (c e i s₀) ≤ R ↔ τ ∈ Icc a b) ∧
        (dist (D j τ) (c e i s₀) < R ↔ τ ∈ Ioo a b) := ⟨a₃ 1, b₃ 1, hab₃ 1⟩
  obtain ⟨a'', b'', ha'', hb'', hab''⟩ : ∃ a b, a ∈ Ioo (r₀ - w) r₀ ∧ b ∈ Ioo r₀ (r₀ + w) ∧
      ∀ τ ∈ Icc (r₀ - w) (r₀ + w), (dist (D k τ) (c e i s₀) ≤ R ↔ τ ∈ Icc a b) ∧
        (dist (D k τ) (c e i s₀) < R ↔ τ ∈ Ioo a b) := ⟨a₃ 2, b₃ 2, hab₃ 2⟩
  have hsub₁ : Icc a b ⊆ Icc (s₀ - w) (s₀ + w) := Icc_subset_Icc ha.1.le hb.2.le
  have hsub₂ : Icc a' b' ⊆ Icc (t₀ - w) (t₀ + w) := Icc_subset_Icc ha'.1.le hb'.2.le
  have hsub₃ : Icc a'' b'' ⊆ Icc (r₀ - w) (r₀ + w) := Icc_subset_Icc ha''.1.le hb''.2.le
  have hMD : (∀ l u, D l u ∈ Metric.closedBall (c e i s₀) R ↔
        OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u) ∧
      ∀ l u, D l u ∈ Metric.ball (c e i s₀) R ↔
        InArc i a b l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u := by
    have h := curvesMeetDisc_of_boxes (Q := D) (fun l => by rw [hDeq]; exact hper s l)
      (c e i s₀) R ![i, j, k] ![s₀ - w, t₀ - w, r₀ - w] ![s₀ + w, t₀ + w, r₀ + w]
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
      · exact hab
      · exact hab'
      · exact hab''
    · intro l u hl
      by_contra hle
      obtain ⟨β, hβ⟩ := hfar l u (not_lt.1 hle)
      fin_cases β
      exacts [hl 0 hβ, hl 1 hβ, hl 2 hβ]
  -- the hybrid meets the disc in the same arcs
  have hHD : ∀ l u, (H l u ∈ Metric.closedBall (c e i s₀) R ↔
      D l u ∈ Metric.closedBall (c e i s₀) R) ∧
      (H l u ∈ Metric.ball (c e i s₀) R ↔ D l u ∈ Metric.ball (c e i s₀) R) := by
    intro l u
    by_cases hu : c e l u ∈ Metric.ball (c e i s₀) ρ
    · have h1 : H l u ∈ Metric.ball (c e i s₀) R := hHin l u (Metric.mem_ball.1 hu)
      have h2 : D l u ∈ Metric.ball (c e i s₀) R := hDin l u (Metric.mem_ball.1 hu)
      exact ⟨⟨fun _ => Metric.ball_subset_closedBall h2,
        fun _ => Metric.ball_subset_closedBall h1⟩, ⟨fun _ => h2, fun _ => h1⟩⟩
    · rw [hHoff l u hu]
      exact ⟨Iff.rfl, Iff.rfl⟩
  -- off the open arcs the point lies outside the support of the bump, and the systems agree
  have hoff : ∀ l u, ¬ (InArc i a b l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u) →
      c e l u ∉ Metric.ball (c e i s₀) ρ := by
    intro l u hno hmem
    exact hno ((hMD.2 l u).1 (hDin l u (Metric.mem_ball.1 hmem)))
  have hchanged : CurvesChangedInDisc D H (c e i s₀) R
      (fun l u => OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u)
      (fun l u => InArc i a b l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u) :=
    ⟨fun l u hno => hHoff l u (hoff l u hno), hMD.1, hMD.2,
      fun l u => (hHD l u).1.trans (hMD.1 l u), fun l u => (hHD l u).2.trans (hMD.2 l u)⟩
  -- no arc has a double point
  have hbI₁ : Icc (s₀ - w) (s₀ + w) ⊆ Icc (s₀ - wi₁) (s₀ + wi₁) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hbI₂ : Icc (t₀ - w) (t₀ + w) ⊆ Icc (t₀ - wi₂) (t₀ + wi₂) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hbI₃ : Icc (r₀ - w) (r₀ + w) ⊆ Icc (r₀ - wi₃) (r₀ + wi₃) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hself : ∀ P : Fin n → ℝ → EuclideanSpace ℝ (Fin 2), (∀ l, Differentiable ℝ (P l)) →
      (∀ l τ, dist (P l τ) (c e l τ) < ε ∧ dist (deriv (P l) τ) (deriv (c e l) τ) < ε) →
      InjOn (P i) (Icc a b) ∧ InjOn (P j) (Icc a' b') ∧ InjOn (P k) (Icc a'' b'') := by
    intro P hPd hP
    exact ⟨(I₁ (P i) fun τ _ => ⟨hPd i τ, (hP i τ).2.le.trans hεi₁⟩).mono (hsub₁.trans hbI₁),
      (I₂ (P j) fun τ _ => ⟨hPd j τ, (hP j τ).2.le.trans hεi₂⟩).mono (hsub₂.trans hbI₂),
      (I₃ (P k) fun τ _ => ⟨hPd k τ, (hP k τ).2.le.trans hεi₃⟩).mono (hsub₃.trans hbI₃)⟩
  obtain ⟨sD₁, sD₂, sD₃⟩ := hself D hDd hDc
  obtain ⟨sH₁, sH₂, sH₃⟩ := hself H hHd hHc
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
  -- the common points of two arcs of a system that is the system of a time `u` near the
  -- triple point
  have hmeet : ∀ (P : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ),
      (∀ l τ, dist (P l τ) (c e l τ) < ε) →
      (∀ l τ, dist (c u l τ) (c e l τ) < ε) → (∀ l τ, χ (c e l τ) = 1 → P l τ = c u l τ) →
      ∀ (l l' : Fin n) (c₁ c₂ α β α' β' : ℝ) (W : ℝ × ℝ),
        (∀ Q₁ Q₂ : ℝ → EuclideanSpace ℝ (Fin 2), (∀ x, dist (Q₁ x) (c e l x) < ε) →
          (∀ y, dist (Q₂ y) (c e l' y) < ε) →
          ∀ x ∈ Icc (c₁ - w) (c₁ + w), ∀ y ∈ Icc (c₂ - w) (c₂ + w), Q₁ x = Q₂ y →
            χ (c e l x) = 1 ∧ χ (c e l' y) = 1) →
        Icc α β ⊆ Icc (c₁ - w) (c₁ + w) → Icc α' β' ⊆ Icc (c₂ - w) (c₂ + w) →
        (∀ τ ∈ Icc (c₁ - w) (c₁ + w), dist (D l τ) (c e i s₀) < R → τ ∈ Ioo α β) →
        (∀ τ ∈ Icc (c₂ - w) (c₂ + w), dist (D l' τ) (c e i s₀) < R → τ ∈ Ioo α' β') →
        W.1 ∈ Ioo (c₁ - w) (c₁ + w) → W.2 ∈ Ioo (c₂ - w) (c₂ + w) → c u l W.1 = c u l' W.2 →
        (∀ x ∈ Icc (c₁ - w) (c₁ + w), ∀ y ∈ Icc (c₂ - w) (c₂ + w), c u l x = c u l' y →
          (x, y) = W) →
        (W.1 ∈ Ioo α β ∧ W.2 ∈ Ioo α' β') ∧
          ∀ x ∈ Icc α β, ∀ y ∈ Icc α' β', P l x = P l' y ↔ (x, y) = W := by
    intro P u hP hu hPu l l' c₁ c₂ α β α' β' W hlc hs hs' hα hα' hW1 hW2 hWeq hWu
    have hW1' := Ioo_subset_Icc_self hW1
    have hW2' := Ioo_subset_Icc_self hW2
    have hχW := hlc (c u l) (c u l') (hu l) (hu l') W.1 hW1' W.2 hW2' hWeq
    have hPW : P l W.1 = P l' W.2 := by
      rw [hPu l _ hχW.1, hPu l' _ hχW.2]
      exact hWeq
    refine ⟨⟨hα _ hW1' (hDin l _ (hχin l _ hχW.1)), hα' _ hW2' (hDin l' _ (hχin l' _ hχW.2))⟩,
      fun x hx y hy => ⟨fun h3 => ?_, fun hp => ?_⟩⟩
    · have hχp := hlc (P l) (P l') (hP l) (hP l') x (hs hx) y (hs' hy) h3
      rw [hPu l _ hχp.1, hPu l' _ hχp.2] at h3
      exact hWu x (hs hx) y (hs' hy) h3
    · have h1 : x = W.1 := congrArg Prod.fst hp
      have h2 : y = W.2 := congrArg Prod.snd hp
      rw [h1, h2]
      exact hPW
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
  have hα₁ : ∀ τ ∈ Icc (s₀ - w) (s₀ + w), dist (D i τ) (c e i s₀) < R → τ ∈ Ioo a b :=
    fun τ hτ hmem => ((hab τ hτ).2).1 hmem
  have hα₂ : ∀ τ ∈ Icc (t₀ - w) (t₀ + w), dist (D j τ) (c e i s₀) < R → τ ∈ Ioo a' b' :=
    fun τ hτ hmem => ((hab' τ hτ).2).1 hmem
  have hα₃ : ∀ τ ∈ Icc (r₀ - w) (r₀ + w), dist (D k τ) (c e i s₀) < R → τ ∈ Ioo a'' b'' :=
    fun τ hτ hmem => ((hab'' τ hτ).2).1 hmem
  have mD := hmeet D s (fun l τ => (hDc l τ).1) hSc (fun l τ _ => by rw [hDeq])
  have mH := hmeet H t (fun l τ => (hHc l τ).1) hTc hHone
  obtain ⟨xDm, xD⟩ := mD i j s₀ t₀ a b a' b' (X s) hl₁₂ hsub₁ hsub₂ hα₁ hα₂ hX1 hX2 hXeq hXu
  obtain ⟨yDm, yD⟩ := mD i k s₀ r₀ a b a'' b'' (Y s) hl₁₃ hsub₁ hsub₃ hα₁ hα₃ hY1 hY2 hYeq hYu
  obtain ⟨zDm, zD⟩ := mD j k t₀ r₀ a' b' a'' b'' (Z s) hl₂₃ hsub₂ hsub₃ hα₂ hα₃ hZ1 hZ2 hZeq
    hZu
  obtain ⟨xHm, xH⟩ := mH i j s₀ t₀ a b a' b' (X t) hl₁₂ hsub₁ hsub₂ hα₁ hα₂ hX1' hX2' hXeq'
    hXu'
  obtain ⟨yHm, yH⟩ := mH i k s₀ r₀ a b a'' b'' (Y t) hl₁₃ hsub₁ hsub₃ hα₁ hα₃ hY1' hY2' hYeq'
    hYu'
  obtain ⟨zHm, zH⟩ := mH j k t₀ r₀ a' b' a'' b'' (Z t) hl₂₃ hsub₂ hsub₃ hα₂ hα₃ hZ1' hZ2'
    hZeq' hZu'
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
  -- the senses of the crossings
  have habs' : ∀ {x c₀ d : ℝ}, x ∈ Ioo (c₀ - w) (c₀ + w) → w ≤ d → |x - c₀| < d :=
    fun hx hd => by
      rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2]
  -- near a crossing of the time `t` the hybrid is the system of the time `t`
  have hderiv : ∀ (l : Fin n) (c₀ η x : ℝ), (∀ a, |a - c₀| < η → χ (c e l a) = 1) →
      |x - c₀| < η → deriv (H l) x = deriv (c t l) x := by
    intro l c₀ η x hN hx
    refine Filter.EventuallyEq.deriv_eq ?_
    have hopen : IsOpen {a : ℝ | |a - c₀| < η} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hx] with a ha
    exact hHone l a (hN a ha)
  have g₁₂ : 0 < planeDet (deriv (D i) (X s).1) (deriv (D j) (X s).2) ↔
      0 < planeDet (deriv (H i) (X t).1) (deriv (H j) (X t).2) := by
    obtain ⟨n1, n2⟩ := M₁₂ (c t i) (c t j) (fun a _ => (hTc i a).le.trans hεm₁₂)
      (fun b _ => (hTc j b).le.trans hεm₁₂) _ (Ioo_subset_Icc_self hX1') _
      (Ioo_subset_Icc_self hX2') hXeq'
    rw [hderiv i s₀ η₁ _ N₁ (n1.trans_le hη₀₁), hderiv j t₀ η₂ _ N₂ (n2.trans_le hη₀₂), hDeq]
    exact (S₁₂ s (X s).1 (X s).2 (hse'.trans_le hδs₁₂) (habs' hX1 (hww.trans hw₂s₁₂))
      (habs' hX2 (hww.trans hw₂s₁₂))).trans
      (S₁₂ t (X t).1 (X t).2 (hte'.trans_le hδs₁₂) (habs' hX1' (hww.trans hw₂s₁₂))
        (habs' hX2' (hww.trans hw₂s₁₂))).symm
  have g₁₃ : 0 < planeDet (deriv (D i) (Y s).1) (deriv (D k) (Y s).2) ↔
      0 < planeDet (deriv (H i) (Y t).1) (deriv (H k) (Y t).2) := by
    obtain ⟨n1, n2⟩ := M₁₃ (c t i) (c t k) (fun a _ => (hTc i a).le.trans hεm₁₃)
      (fun b _ => (hTc k b).le.trans hεm₁₃) _ (Ioo_subset_Icc_self hY1') _
      (Ioo_subset_Icc_self hY2') hYeq'
    rw [hderiv i s₀ η₁ _ N₁ (n1.trans_le hη₀₁), hderiv k r₀ η₃ _ N₃ (n2.trans_le hη₀₃), hDeq]
    exact (S₁₃ s (Y s).1 (Y s).2 (hse'.trans_le hδs₁₃) (habs' hY1 (hww.trans hw₂s₁₃))
      (habs' hY2 (hww.trans hw₂s₁₃))).trans
      (S₁₃ t (Y t).1 (Y t).2 (hte'.trans_le hδs₁₃) (habs' hY1' (hww.trans hw₂s₁₃))
        (habs' hY2' (hww.trans hw₂s₁₃))).symm
  have g₂₃ : 0 < planeDet (deriv (D j) (Z s).1) (deriv (D k) (Z s).2) ↔
      0 < planeDet (deriv (H j) (Z t).1) (deriv (H k) (Z t).2) := by
    obtain ⟨n1, n2⟩ := M₂₃ (c t j) (c t k) (fun a _ => (hTc j a).le.trans hεm₂₃)
      (fun b _ => (hTc k b).le.trans hεm₂₃) _ (Ioo_subset_Icc_self hZ1') _
      (Ioo_subset_Icc_self hZ2') hZeq'
    rw [hderiv j t₀ η₂ _ N₂ (n1.trans_le hη₀₂), hderiv k r₀ η₃ _ N₃ (n2.trans_le hη₀₃), hDeq]
    exact (S₂₃ s (Z s).1 (Z s).2 (hse'.trans_le hδs₂₃) (habs' hZ1 (hww.trans hw₂s₂₃))
      (habs' hZ2 (hww.trans hw₂s₂₃))).trans
      (S₂₃ t (Z t).1 (Z t).2 (hte'.trans_le hδs₂₃) (habs' hZ1' (hww.trans hw₂s₂₃))
        (habs' hZ2' (hww.trans hw₂s₂₃))).symm
  subst hDeq hHeq
  exact ⟨R, a, b, a', b', a'', b'', X s, Y s, Z s, X t, Y t, Z t, by linarith, hRR₁,
    hsub₁.trans (Icc_subset_Icc (by linarith) (by linarith)),
    hsub₂.trans (Icc_subset_Icc (by linarith) (by linarith)),
    hsub₃.trans (Icc_subset_Icc (by linarith) (by linarith)), hchanged, hoff,
    ⟨sD₁, sD₂, sD₃, xDm, yDm, zDm, xD, yD, zD⟩, ⟨sH₁, sH₂, sH₃, xHm, yHm, zHm, xH, yH, zH⟩,
    ord hσ₁ o1 o1', ord hσ₂ o2 o2', ord hσ₃ o3 o3', g₁₂, g₁₃, g₂₃⟩

end Diagram
