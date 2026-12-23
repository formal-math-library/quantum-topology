/-
The first Reidemeister move at a cusp of the projection of an isotopy.
-/
import Canon.Lemmas.Diagram.EventBigon
import Canon.Lemmas.Diagram.EventBranches
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.Reidemeister.Smooth.EventIsolated
import Canon.Lemmas.Reidemeister.Smooth.LocalCusp

/-!
# The first Reidemeister move at a cusp

Let `F u` be a smooth family of links in `ℝ³` whose vertical projection has a nondegenerate cusp
at the time `e`.  For times `s < e < t` close to `e`, the diagram of `F s` and the diagram of the
hybrid link, which is `F t` near the point of the cusp and `F s` away from it, differ by a first
Reidemeister move in a round disc about that point: `Diagram.IsCuspTime.exists_addsKink`,
`Diagram.IsCuspTime.exists_isOmega1`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Diagram

variable {n : ℕ}

open PlaneDiagram in
/-- **The first Reidemeister move at a cusp.**  Let the vertical projection of the smooth family
`F` of links have a nondegenerate cusp at the time `e` over the point `x` of the plane.  Then for
all small radii `ρ`, every bump function `χ` of radius `ρ` at `x` and all times `s < e < t` close
enough to `e`, the diagram of `F s` and the diagram of the hybrid link
`τ ↦ F (s + (t - s) * χ (π (F e l τ))) l τ`, which is `F t` near `x` and `F s` away from `x`,
differ by a kink in a round disc of radius at least `2 ρ` about `x`, provided the overcrossings of
the two diagrams agree away from the disc of radius `ρ` about `x`. -/
theorem IsCuspTime.exists_addsKink
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ} {i : Fin n} {t₀ : ℝ}
    (he : IsCuspTime (fun u i t => vertProj (F u i t)) e i t₀) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ (vertProj (F e i t₀)) ρ → ∃ δ > 0, ∀ s t,
      e - δ < s → s < e → e < t → t < e + δ →
      ∀ (G : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D H : PlaneDiagram n),
        (∀ j τ, G j τ = F (s + (t - s) * χ (vertProj (F e j τ))) j τ) →
        D.IsProjectionOf (F s) → H.IsProjectionOf G →
        (∀ j τ, vertProj (F e j τ) ∉ Metric.ball (vertProj (F e i t₀)) ρ →
          (H.IsOver j τ ↔ D.IsOver j τ)) →
        ∃ R a b u v, 2 * ρ ≤ R ∧
          (D.AddsKink H (vertProj (F e i t₀)) R i a b u v ∨
            H.AddsKink D (vertProj (F e i t₀)) R i a b u v) := by
  classical
  set c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun u l t => vertProj (F u l t) with hc
  set x : EuclideanSpace ℝ (Fin 2) := c e i t₀ with hx
  have hper : ∀ u l, Function.Periodic (F u l) (2 * Real.pi) := fun u l => (F u).periodic l
  have hcs : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 l p.2 := fun l =>
    vertProjL.contDiff.comp (hF l)
  have hcu : ∀ u l, ContDiff ℝ ∞ (c u l) := fun u l =>
    (hcs l).comp (contDiff_const.prodMk contDiff_id)
  have hc1 : ∀ l, ContDiff ℝ 1 (c e l) := fun l => (hcu e l).of_le (by norm_cast)
  have hcper : ∀ l, Function.Periodic (c e l) (2 * Real.pi) := fun l t => by
    simp only [hc]
    rw [hper e l t]
  have hcd : ∀ l, Continuous fun τ => dist (c e l τ) x := fun l =>
    (hcu e l).continuous.dist continuous_const
  have honly : ∀ l t, c e l t = x → ∃ _β : Unit, SameParam i l t₀ t := fun l t hlt =>
    ⟨(), he.sameParam_of_eq hlt.symm⟩
  -- the radial motion near the cusp
  have h2 : deriv (deriv (c e i)) t₀ ≠ 0 := by
    intro h0
    apply he.planeDet_cusp
    have h3 : iteratedDeriv 2 (c e i) t₀ = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact h0
    rw [h3]
    simp [planeDet]
  obtain ⟨w₁, hw₁, hrad₁⟩ := exists_pos_mul_inner_of_deriv_eq_zero
    ((hcu e i).of_le (by norm_cast)) he.deriv_eq_zero h2
  -- the cusp point is the only double point in a disc
  obtain ⟨ρi, hρi, hiso⟩ := IsEventTimeAt.exists_pos_forall_eq_of_mem_closedBall (c := c)
    (e := e) (x := x) hcs hcper (Or.inl ⟨i, t₀, he, rfl⟩)
  obtain ⟨w₂, hw₂, hw₂'⟩ : ∃ w₂ > 0, ∀ a, |a - t₀| < w₂ → dist (c e i a) x < ρi := by
    obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1
      ((hcu e i).continuous.continuousAt (x := t₀)) ρi hρi
    exact ⟨ν, hν, fun a ha => hν' (by rwa [Real.dist_eq])⟩
  -- the local picture of the cusp
  obtain ⟨w, hw, hww, δ₀, hδ₀, -, hLinj, hLdbl⟩ :=
    Reidemeister.Smooth.exists_local_cusp_signed (c := fun u => c u i) (hcs i)
      he.deriv_eq_zero he.planeDet_time he.planeDet_cusp (min (min w₁ (w₂ / 2)) 1)
      (lt_min (lt_min hw₁ (by positivity)) one_pos)
  have hww₁ : w ≤ w₁ := hww.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hww₂ : w < w₂ := by
    have := hww.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hw1 : w ≤ 1 := hww.trans (min_le_right _ _)
  have hrad : ∀ (_β : Unit) t, |t - t₀| ≤ w → t ≠ t₀ →
      0 < (t - t₀) * inner ℝ (c e i t - x) (deriv (c e i) t) :=
    fun _ t ht hne => hrad₁ t hne (ht.trans hww₁)
  have hwin : ∀ {a}, a ∈ Icc (t₀ - w) (t₀ + w) → dist (c e i a) x < ρi := fun {a} ha =>
    hw₂' a (lt_of_le_of_lt (abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩) hww₂)
  -- the disc
  obtain ⟨R, hR, εA, hεA, hA⟩ := exists_disc_arcs (γ := c e) (B := Unit) hc1 hcper
    (κ := fun _ => i) (τ := fun _ => t₀) (fun _ => rfl) honly hw hrad
  refine ⟨R / 2, by positivity, fun ρ hρ hρR χ hχ => ?_⟩
  -- closeness of the curves at nearby times and of the hybrid curves to the curves at `e`
  set ε := min (min εA (R / 2)) (ρ / 8) with hεdef
  have hε : 0 < ε := lt_min (lt_min hεA (by positivity)) (by positivity)
  have hεεA : ε ≤ εA := (min_le_left _ _).trans (min_le_left _ _)
  have hεR : ε ≤ R / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hερ : ε ≤ ρ / 8 := min_le_right _ _
  -- no double point over the annulus between the radii `ρ / 4` and `ρi`
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  have hh : ∀ l, ContDiff ℝ 1 fun z => vertProj (freeze (fun u l => F u l) e χ l z) := fun l =>
    vertProjL.contDiff.comp ((contDiff_freeze hF hχ.contDiff l).of_le (by simp))
  have hperg : ∀ l a, Function.Periodic
      (fun y => vertProj (freeze (fun u l => F u l) e χ l (a, y))) (2 * Real.pi) :=
    fun l a y => congrArg vertProj (periodic_freeze hper l a y)
  have hinjR := Reidemeister.eventually_injective_on hT hh hperg
    (R := fun l => {τ | ρ / 4 ≤ dist (c e l τ) x ∧ dist (c e l τ) x ≤ ρi})
    (fun l => (isClosed_le continuous_const (hcd l)).inter (isClosed_le (hcd l) continuous_const))
    (fun l τ m hτ => by
      show ρ / 4 ≤ dist (c e l (τ - m * (2 * Real.pi))) x ∧
        dist (c e l (τ - m * (2 * Real.pi))) x ≤ ρi
      rw [(hcper l).sub_int_mul_eq m]
      exact hτ)
    (a₀ := ((e, e, 0) : ℝ × ℝ × ℝ))
    (fun l τ hτ h0 => by
      have hfun : (fun y => vertProj (freeze (fun u l => F u l) e χ l ((e, e, 0), y))) =
          c e l := funext fun y => by rw [freeze_diag]
      rw [hfun] at h0
      have h1 := apply_eq_of_sameParam_of_periodic hcper (he.sameParam_of_deriv_eq_zero l τ h0)
      have h3 : ρ / 4 ≤ dist (c e l τ) x := hτ.1
      rw [← h1, hx, dist_self] at h3
      linarith)
    (fun l l' σ hσ τ hτ heq => by
      rw [freeze_diag, freeze_diag] at heq
      by_contra hns
      have h1 := hiso l l' σ τ heq hns (Metric.mem_closedBall.2 hσ.2)
      have h3 : ρ / 4 ≤ dist (c e l σ) x := hσ.1
      rw [h1, dist_self] at h3
      linarith)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_freeze_close (F := fun u l => F u l) hF hper hχ.contDiff e 0 hε).and hinjR)
  refine ⟨min δ₁ δ₀, lt_min hδ₁ hδ₀, fun s t hs hse het ht G D H hG hD hH hover => ?_⟩
  have hδδ₁ : min δ₁ δ₀ ≤ δ₁ := min_le_left _ _
  have hδδ₀ : min δ₁ δ₀ ≤ δ₀ := min_le_right _ _
  have hsabs : |s - e| < min δ₁ δ₀ := by
    rw [abs_lt]
    constructor <;> linarith
  have htabs : |t - e| < min δ₁ δ₀ := by
    rw [abs_lt]
    constructor <;> linarith
  -- what is known of the frozen curve at the times `(s', t')`
  have key : ∀ s' t', |s' - e| < δ₁ → |t' - e| < δ₁ →
      (∀ l τ', dist (vertProj (freeze (fun u l => F u l) e χ l ((s', t', 0), τ'))) (c e l τ') < ε ∧
        dist (deriv (fun y => vertProj (freeze (fun u l => F u l) e χ l ((s', t', 0), y))) τ')
          (deriv (c e l) τ') < ε) ∧
      ∀ p ∈ Icc (t₀ - w) (t₀ + w), ∀ q ∈ Icc (t₀ - w) (t₀ + w), p < q →
        vertProj (freeze (fun u l => F u l) e χ i ((s', t', 0), p)) =
          vertProj (freeze (fun u l => F u l) e χ i ((s', t', 0), q)) →
        dist (c e i p) x < ρ / 2 ∧ dist (c e i q) x < ρ / 2 := by
    intro s' t' hs' ht'
    have hmem : dist ((s', t', 0) : ℝ × ℝ × ℝ) (e, e, 0) < δ₁ := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_self]
      exact max_lt hs' (max_lt ht' hδ₁)
    obtain ⟨hclose, -, hinj⟩ := hball hmem
    refine ⟨hclose, fun p hp q hq hpq heq => ?_⟩
    have hcp := (hclose i p).1
    have hcq := (hclose i q).1
    rw [heq] at hcp
    by_cases h1 : ρ / 4 ≤ dist (c e i p) x
    · by_cases h2 : ρ / 4 ≤ dist (c e i q) x
      · exfalso
        obtain ⟨-, k, hk⟩ := hinj i i p ⟨h1, (hwin hp).le⟩ q ⟨h2, (hwin hq).le⟩ heq
        have hk0 : (k : ℝ) < 0 := by
          by_contra hk0
          have : 0 ≤ (k : ℝ) * (2 * Real.pi) := mul_nonneg (not_lt.1 hk0) hT.le
          linarith
        have hk1 : (k : ℝ) ≤ -1 := by
          have : k ≤ -1 := by
            have : k < 0 := by exact_mod_cast hk0
            omega
          exact_mod_cast this
        have h3 : (k : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith
        have h4 := Real.two_le_pi
        linarith [hp.1, hq.2]
      · have h3 := dist_triangle (c e i p) (vertProj (freeze (fun u l => F u l) e χ i
          ((s', t', 0), q))) x
        have h4 := dist_triangle (vertProj (freeze (fun u l => F u l) e χ i
          ((s', t', 0), q))) (c e i q) x
        rw [dist_comm] at hcp
        constructor <;> linarith
    · have h3 := dist_triangle (c e i q) (vertProj (freeze (fun u l => F u l) e χ i
        ((s', t', 0), q))) x
      have h4 := dist_triangle (vertProj (freeze (fun u l => F u l) e χ i
        ((s', t', 0), q))) (c e i p) x
      rw [dist_comm] at hcq
      constructor <;> linarith
  have hDf : ∀ l, D l = fun y => vertProj (freeze (fun u l => F u l) e χ l ((s, s, 0), y)) :=
    fun l => funext fun y => by
      rw [hD.1]
      simp [freeze]
  have hHf : ∀ l, H l = fun y => vertProj (freeze (fun u l => F u l) e χ l ((s, t, 0), y)) :=
    fun l => funext fun y => by
      rw [hH.1, hG, freeze_zero]
  have hTf : ∀ l, c t l = fun y => vertProj (freeze (fun u l => F u l) e χ l ((t, t, 0), y)) :=
    fun l => funext fun y => by
      simp [freeze, hc]
  have hs₁ : |s - e| < δ₁ := hsabs.trans_le hδδ₁
  have ht₁ : |t - e| < δ₁ := htabs.trans_le hδδ₁
  have hDc : ∀ l τ', dist (D l τ') (c e l τ') < ε ∧
      dist (deriv (D l) τ') (deriv (c e l) τ') < ε := by
    intro l τ'
    rw [hDf l]
    exact (key s s hs₁ hs₁).1 l τ'
  have hHc : ∀ l τ', dist (H l τ') (c e l τ') < ε ∧
      dist (deriv (H l) τ') (deriv (c e l) τ') < ε := by
    intro l τ'
    rw [hHf l]
    exact (key s t hs₁ ht₁).1 l τ'
  have hDloc : ∀ p ∈ Icc (t₀ - w) (t₀ + w), ∀ q ∈ Icc (t₀ - w) (t₀ + w), p < q →
      D i p = D i q → dist (c e i p) x < ρ / 2 ∧ dist (c e i q) x < ρ / 2 := by
    intro p hp q hq hpq heq
    rw [hDf i] at heq
    exact (key s s hs₁ hs₁).2 p hp q hq hpq heq
  have hHloc : ∀ p ∈ Icc (t₀ - w) (t₀ + w), ∀ q ∈ Icc (t₀ - w) (t₀ + w), p < q →
      H i p = H i q → dist (c e i p) x < ρ / 2 ∧ dist (c e i q) x < ρ / 2 := by
    intro p hp q hq hpq heq
    rw [hHf i] at heq
    exact (key s t hs₁ ht₁).2 p hp q hq hpq heq
  have hTloc : ∀ p ∈ Icc (t₀ - w) (t₀ + w), ∀ q ∈ Icc (t₀ - w) (t₀ + w), p < q →
      c t i p = c t i q → dist (c e i p) x < ρ / 2 ∧ dist (c e i q) x < ρ / 2 := by
    intro p hp q hq hpq heq
    rw [hTf i] at heq
    exact (key t t ht₁ ht₁).2 p hp q hq hpq heq
  have hDdiff : ∀ l, Differentiable ℝ (D l) := fun l => (D.contDiff l).differentiable (by simp)
  -- the arc of the diagram of `F s` in the disc
  obtain ⟨hlocD, a, b, hab⟩ := hA D hDdiff fun l τ' =>
    ⟨(hDc l τ').1.le.trans hεεA, (hDc l τ').2.le.trans hεεA⟩
  obtain ⟨ha, hb, hbox⟩ := hab ()
  have hsub : Icc (a ()) (b ()) ⊆ Icc (t₀ - w) (t₀ + w) := Icc_subset_Icc ha.1.le hb.2.le
  have hMD : D.MeetsDisc x R (OnArc i (a ()) (b ())) (InArc i (a ()) (b ())) :=
    D.meetsDisc_of_box x R i (t₀ - w) (t₀ + w) (a ()) (b ()) hsub hbox fun l u hlu => by
      by_contra h2
      obtain ⟨_, hβ⟩ := hlocD l u (not_lt.1 h2)
      exact hlu hβ
  -- away from the small disc the hybrid is the curve at the time `s`; over it both curves are
  -- inside the disc of the move
  have hdich : ∀ l u, (c e l u ∉ Metric.ball x ρ ∧ H l u = D l u) ∨
      (dist (H l u) x < R ∧ dist (D l u) x < R) := by
    intro l u
    by_cases hmem : c e l u ∈ Metric.ball x ρ
    · right
      rw [Metric.mem_ball] at hmem
      constructor
      · have h1 := dist_triangle (H l u) (c e l u) x
        linarith [(hHc l u).1]
      · have h1 := dist_triangle (D l u) (c e l u) x
        linarith [(hDc l u).1]
    · left
      refine ⟨hmem, ?_⟩
      rw [hH.1, hG, hD.1, hχ.eq_zero _ hmem, mul_zero, add_zero]
  have hMH : H.MeetsDisc x R (OnArc i (a ()) (b ())) (InArc i (a ()) (b ())) := by
    refine ⟨fun l u => ?_, fun l u => ?_⟩
    · rw [← hMD.1 l u, Metric.mem_closedBall, Metric.mem_closedBall]
      rcases hdich l u with ⟨-, h1⟩ | ⟨h1, h2⟩
      · rw [h1]
      · exact ⟨fun _ => h2.le, fun _ => h1.le⟩
    · rw [← hMD.2 l u, Metric.mem_ball, Metric.mem_ball]
      rcases hdich l u with ⟨-, h1⟩ | ⟨h1, h2⟩
      · rw [h1]
      · exact ⟨fun _ => h2, fun _ => h1⟩
  have hoff : ∀ l u, ¬ InArc i (a ()) (b ()) l u →
      H l u = D l u ∧ (H.IsOver l u ↔ D.IsOver l u) := by
    intro l u hO
    have h1 : ¬ dist (D l u) x < R := fun h2 => hO ((hMD.2 l u).1 (Metric.mem_ball.2 h2))
    rcases hdich l u with ⟨h2, h3⟩ | ⟨-, h3⟩
    · exact ⟨h3, hover l u h2⟩
    · exact absurd h3 h1
  -- over the disc of radius `ρ / 2` the hybrid is the curve at the time `t`, inside the arc
  have hHin : ∀ τ', dist (c e i τ') x < ρ / 2 → H i τ' = c t i τ' := by
    intro τ' hτ'
    rw [hH.1, hG, hχ.eq_one _ (Metric.mem_closedBall.2 hτ'.le), mul_one, add_sub_cancel]
  have hin : ∀ τ' ∈ Icc (t₀ - w) (t₀ + w), dist (c e i τ') x < ρ / 2 →
      τ' ∈ Icc (a ()) (b ()) := by
    intro τ' hτ' hn
    have h1 := dist_triangle (D i τ') (c e i τ') x
    have h2 : dist (D i τ') x < R := by
      linarith [(hDc i τ').1]
    exact Ioo_subset_Icc_self ((hbox τ' hτ').2.1 h2)
  have hDs : D i = c s i := funext fun y => hD.1 i y
  -- the two cases: the loop is born, or it dies
  have hAB : planeDet (deriv (fun u => deriv (c u i) t₀) e) (iteratedDeriv 2 (c e i) t₀) *
      planeDet (iteratedDeriv 2 (c e i) t₀) (iteratedDeriv 3 (c e i) t₀) ≠ 0 :=
    mul_ne_zero he.planeDet_time he.planeDet_cusp
  rcases lt_or_gt_of_ne hAB with hneg | hpos
  · -- the loop dies
    obtain ⟨a', b', ha', hab', hb', heq, -, huniq⟩ := hLdbl s (hsabs.trans_le hδδ₀)
      (mul_pos_of_neg_of_neg hneg (by linarith))
    have hTinj : InjOn (c t i) (Icc (t₀ - w) (t₀ + w)) := hLinj t (htabs.trans_le hδδ₀)
      (mul_nonpos_of_nonpos_of_nonneg hneg.le (by linarith))
    have ha'w : a' ∈ Icc (t₀ - w) (t₀ + w) := ⟨ha'.le, by linarith⟩
    have hb'w : b' ∈ Icc (t₀ - w) (t₀ + w) := ⟨by linarith, hb'.le⟩
    refine ⟨R, a (), b (), a', b', by linarith, Or.inr
      ⟨⟨fun l u hO => ⟨(hoff l u hO).1.symm, (hoff l u hO).2.symm⟩, hMH, hMD⟩, ?_, ?_⟩⟩
    · refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hz
      obtain ⟨n1, n2⟩ := hHloc z.1 (hsub h1) z.2 (hsub h2) h3 h4
      rw [hHin z.1 n1, hHin z.2 n2] at h4
      exact absurd (hTinj (hsub h1) (hsub h2) h4) h3.ne
    · ext z
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        rw [hDs] at h4
        obtain ⟨u1, u2⟩ := huniq z.1 (hsub h1) z.2 (hsub h2) h3 h4
        exact Prod.ext u1 u2
      · rintro rfl
        have heq' : D i a' = D i b' := by
          rw [hDs]
          exact heq
        obtain ⟨n1, n2⟩ := hDloc a' ha'w b' hb'w hab' heq'
        exact ⟨hin a' ha'w n1, hin b' hb'w n2, hab', heq'⟩
  · -- the loop is born
    obtain ⟨a', b', ha', hab', hb', heq, -, huniq⟩ := hLdbl t (htabs.trans_le hδδ₀)
      (mul_pos hpos (by linarith))
    have hSinj : InjOn (c s i) (Icc (t₀ - w) (t₀ + w)) := hLinj s (hsabs.trans_le hδδ₀)
      (mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith))
    have ha'w : a' ∈ Icc (t₀ - w) (t₀ + w) := ⟨ha'.le, by linarith⟩
    have hb'w : b' ∈ Icc (t₀ - w) (t₀ + w) := ⟨by linarith, hb'.le⟩
    refine ⟨R, a (), b (), a', b', by linarith, Or.inl ⟨⟨hoff, hMD, hMH⟩, ?_, ?_⟩⟩
    · rw [← hDs] at hSinj
      exact arcSelfMeet_eq_empty_of_injOn hSinj hsub
    · ext z
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        obtain ⟨n1, n2⟩ := hHloc z.1 (hsub h1) z.2 (hsub h2) h3 h4
        rw [hHin z.1 n1, hHin z.2 n2] at h4
        obtain ⟨u1, u2⟩ := huniq z.1 (hsub h1) z.2 (hsub h2) h3 h4
        exact Prod.ext u1 u2
      · rintro rfl
        obtain ⟨n1, n2⟩ := hTloc a' ha'w b' hb'w hab' heq
        refine ⟨hin a' ha'w n1, hin b' hb'w n2, hab', ?_⟩
        rw [hHin a' n1, hHin b' n2]
        exact heq

open PlaneDiagram in
/-- **The first Reidemeister move at a cusp.**  Near a nondegenerate cusp the diagrams of `F s` and
of the hybrid link differ by a first Reidemeister move. -/
theorem IsCuspTime.exists_isOmega1
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ} {i : Fin n} {t₀ : ℝ}
    (he : IsCuspTime (fun u i t => vertProj (F u i t)) e i t₀) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ (vertProj (F e i t₀)) ρ → ∃ δ > 0, ∀ s t,
      e - δ < s → s < e → e < t → t < e + δ →
      ∀ (G : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D H : PlaneDiagram n),
        (∀ j τ, G j τ = F (s + (t - s) * χ (vertProj (F e j τ))) j τ) →
        D.IsProjectionOf (F s) → H.IsProjectionOf G →
        (∀ j τ, vertProj (F e j τ) ∉ Metric.ball (vertProj (F e i t₀)) ρ →
          (H.IsOver j τ ↔ D.IsOver j τ)) →
        D.IsOmega1 H := by
  obtain ⟨ρ₀, hρ₀, h⟩ := he.exists_addsKink F hF
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
  obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
  refine ⟨δ, hδ, fun s t h1 h2 h3 h4 G D H hG hD hH hover => ?_⟩
  obtain ⟨R, a, b, u, v, -, hk⟩ := h s t h1 h2 h3 h4 G D H hG hD hH hover
  exact hk.imp (fun hk => ⟨_, R, i, a, b, u, v, hk⟩) fun hk => ⟨_, R, i, a, b, u, v, hk⟩

end Diagram
