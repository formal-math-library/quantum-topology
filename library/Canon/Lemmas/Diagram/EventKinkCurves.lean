/-
A cusp of a family of closed plane curves is a kink born or dying in a round disc.
-/
import Canon.Lemmas.Diagram.EventCurves
import Canon.Lemmas.Reidemeister.Smooth.LocalCusp

/-!
# A cusp is a kink born or dying in a round disc

Let `c u` be a jointly smooth family of systems of closed plane curves which has a nondegenerate
cusp at the time `e`, in the sense of `Diagram.IsLocalCusp`: only the conditions at the point of
the cusp are asked.  For times `s < e < t` close to `e`, the system of the time `s` and the hybrid
system, which is the system of the time `t` near the point of the cusp and the system of the time
`s` away from it, differ only inside a round disc about that point, which meets both in one arc
of the curve of the cusp; on this arc one of the two systems is injective and the other has
exactly one double point: `Diagram.IsLocalCusp.exists_disc_kink`.

This is `Diagram.IsCuspTime.exists_isOmega1` of `Canon/Lemmas/Diagram/EventKink.lean`, read on
the curves alone and with the disc and the arc made explicit.
-/

open scoped ContDiff Topology
open Set Filter

namespace Diagram

variable {n : ℕ}

open PlaneDiagram

/-- The hybrid of the systems of two times of a jointly smooth family of plane curves is of class
`C¹` in the two times and the parameter of the curve together. -/
theorem contDiff_one_hybridCurves_prod {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 l p.2) {χ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (e : ℝ) (l : Fin n) :
    ContDiff ℝ 1 fun z : (ℝ × ℝ) × ℝ => hybridCurves c e χ z.1.1 z.1.2 l z.2 := by
  have h1 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => χ (c e l z.2) :=
    hχ.comp ((hc l).comp (contDiff_const.prodMk contDiff_snd))
  have a1 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => z.1.1 := contDiff_fst.comp contDiff_fst
  have a2 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => z.1.2 := contDiff_snd.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => hybridCurves c e χ z.1.1 z.1.2 l z.2 :=
    (hc l).comp ((a1.add ((a2.sub a1).mul h1)).prodMk contDiff_snd)
  exact h2.of_le (by norm_cast)

/-- **A cusp is a kink born or dying in a round disc.**  Let the jointly smooth family `c` of
systems of closed plane curves have a nondegenerate cusp at the time `e`, at the parameter `t₀`
of the `i`-th curve, with image `x`, and let bounds `R₁ > 0` and `w₁ > 0` be given.  Then for all
small radii `ρ`, every bump function `χ` of radius `ρ` at `x` and all times `s < e < t` close
enough to `e`, there are a round disc about `x`, of radius at most `R₁`, and an arc `[a, b]` of
the `i`-th circle, within `w₁` of `t₀`, such that: the system of the time `s` and the hybrid of
the systems of the times `s` and `t` differ only inside the disc, which meets both exactly in
this arc; the system of the time `e` maps the complement of the open arc outside the disc of
radius `ρ` about `x`; and on the arc one of the two systems is injective while the other has
exactly one double point, with parameters in the open arc. -/
theorem IsLocalCusp.exists_disc_kink {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 l p.2)
    (hper : ∀ u l, Function.Periodic (c u l) (2 * Real.pi)) {e : ℝ} {i : Fin n} {t₀ : ℝ}
    (he : IsLocalCusp c e i t₀) {R₁ w₁ : ℝ} (hR₁ : 0 < R₁) (hw₁ : 0 < w₁) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ (c e i t₀) ρ → ∃ δ > 0, ∀ s t,
      e - δ < s → s < e → e < t → t < e + δ →
      ∃ (R a b : ℝ) (z : ℝ × ℝ), 0 < R ∧ R ≤ R₁ ∧ Icc a b ⊆ Icc (t₀ - w₁) (t₀ + w₁) ∧
        CurvesChangedInDisc (c s) (hybridCurves c e χ s t) (c e i t₀) R
          (OnArc i a b) (InArc i a b) ∧
        (∀ l u, ¬ InArc i a b l u → c e l u ∉ Metric.ball (c e i t₀) ρ) ∧
        (IsKinkPair (c s) (hybridCurves c e χ s t) i a b z ∨
          IsKinkPair (hybridCurves c e χ s t) (c s) i a b z) := by
  set x : EuclideanSpace ℝ (Fin 2) := c e i t₀ with hx
  have hcu : ∀ u l, ContDiff ℝ ∞ (c u l) := fun u l =>
    (hc l).comp (contDiff_const.prodMk contDiff_id)
  have hc1 : ∀ l, ContDiff ℝ 1 (c e l) := fun l => (hcu e l).of_le (by norm_cast)
  have hcont : ∀ l, Continuous (c e l) := fun l => (hc1 l).continuous
  have hcper : ∀ l, Function.Periodic (c e l) (2 * Real.pi) := hper e
  have hcd : ∀ l, Continuous fun τ => dist (c e l τ) x := fun l =>
    (hcont l).dist continuous_const
  have honly : ∀ l t, c e l t = x → ∃ _β : Unit, SameParam i l t₀ t := fun l t hlt =>
    ⟨(), he.sameParam_of_eq l t hlt⟩
  -- the radial motion near the cusp
  have h2 : deriv (deriv (c e i)) t₀ ≠ 0 := by
    intro h0
    apply he.planeDet_cusp
    have h3 : iteratedDeriv 2 (c e i) t₀ = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact h0
    rw [h3]
    simp [planeDet]
  obtain ⟨w₀, hw₀, hrad₀⟩ := exists_pos_mul_inner_of_deriv_eq_zero
    ((hcu e i).of_le (by norm_cast)) he.deriv_eq_zero h2
  -- the cusp point is the only double point in a disc
  obtain ⟨wi, hwi, -, δi, hδi, -, hinji, -⟩ :=
    Reidemeister.Smooth.exists_local_cusp_signed (c := fun u => c u i) (hc i)
      he.deriv_eq_zero he.planeDet_time he.planeDet_cusp 1 one_pos
  have hIi : InjOn (c e i) (Icc (t₀ - wi) (t₀ + wi)) :=
    hinji e (by simpa using hδi) (by simp)
  obtain ⟨ρd, hρd, hiso⟩ := exists_pos_forall_eq_of_branches hcont hcper x
    (fun _ : Unit => i) (fun _ => t₀) honly
    (fun _ => ⟨wi, hwi, fun a a' ha ha' heq =>
      hIi ⟨by linarith [(abs_lt.1 ha).1], by linarith [(abs_lt.1 ha).2]⟩
        ⟨by linarith [(abs_lt.1 ha').1], by linarith [(abs_lt.1 ha').2]⟩ heq⟩)
    (fun b b' hbb => absurd (Subsingleton.elim b b') hbb)
  -- the parameters mapped near the cusp point are near the cusp
  obtain ⟨ρn, hρn, hnear⟩ := exists_pos_forall_mem_closedBall_near hcont hcper x
    (fun _ : Unit => i) (fun _ => t₀) honly hw₀
  -- the velocity does not vanish in a punctured disc about the cusp point
  have hvel : ∀ l τ, dist (c e l τ) x ≤ ρn → deriv (c e l) τ = 0 → c e l τ = x := by
    intro l τ hτ h0
    obtain ⟨-, hl, k, hk⟩ := hnear l τ (Metric.mem_closedBall.2 hτ)
    subst hl
    have hd : deriv (c e i) (τ + k * (2 * Real.pi)) = 0 := by
      rw [(Reidemeister.periodic_deriv (hcper i)).int_mul k τ]
      exact h0
    have hv : c e i (τ + k * (2 * Real.pi)) = c e i τ := (hcper i).int_mul k τ
    by_cases hτ' : τ + k * (2 * Real.pi) = t₀
    · rw [← hv, hτ']
    · have h1 := hrad₀ _ hτ' hk.le
      rw [hd, inner_zero_right, mul_zero] at h1
      exact absurd h1 (lt_irrefl _)
  set ρi := min (min ρd ρn) R₁ with hρidef
  have hρi : 0 < ρi := lt_min (lt_min hρd hρn) hR₁
  have hρid : ρi ≤ ρd := (min_le_left _ _).trans (min_le_left _ _)
  have hρin : ρi ≤ ρn := (min_le_left _ _).trans (min_le_right _ _)
  have hρiR : ρi ≤ R₁ := min_le_right _ _
  obtain ⟨w₂, hw₂, hw₂'⟩ : ∃ w₂ > 0, ∀ a, |a - t₀| < w₂ → dist (c e i a) x < ρi := by
    obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1
      ((hcont i).continuousAt (x := t₀)) ρi hρi
    exact ⟨ν, hν, fun a ha => hν' (by rwa [Real.dist_eq])⟩
  -- the local picture of the cusp
  obtain ⟨w, hw, hww, δ₀, hδ₀, -, hLinj, hLdbl⟩ :=
    Reidemeister.Smooth.exists_local_cusp_signed (c := fun u => c u i) (hc i)
      he.deriv_eq_zero he.planeDet_time he.planeDet_cusp (min (min (min w₀ (w₂ / 2)) 1) w₁)
      (lt_min (lt_min (lt_min hw₀ (by positivity)) one_pos) hw₁)
  have hww₀ : w ≤ w₀ :=
    hww.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hww₂ : w < w₂ := by
    have := hww.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    linarith
  have hw1 : w ≤ 1 := hww.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hww₁ : w ≤ w₁ := hww.trans (min_le_right _ _)
  have hrad : ∀ (_β : Unit) t, |t - t₀| ≤ w → t ≠ t₀ →
      0 < (t - t₀) * inner ℝ (c e i t - x) (deriv (c e i) t) :=
    fun _ t ht hne => hrad₀ t hne (ht.trans hww₀)
  have hwin : ∀ {a}, a ∈ Icc (t₀ - w) (t₀ + w) → dist (c e i a) x < ρi := fun {a} ha =>
    hw₂' a (lt_of_le_of_lt (abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩) hww₂)
  -- the disc
  obtain ⟨R, hR, εA, hεA, hA⟩ := exists_disc_arcs (γ := c e) (B := Unit) hc1 hcper
    (κ := fun _ => i) (τ := fun _ => t₀) (fun _ => rfl) honly hw hrad
  -- its radius is at most `R₁`: the arc of the time `e` ends on its boundary
  have hRR₁ : R ≤ R₁ := by
    obtain ⟨-, a₀, b₀, hab₀⟩ := hA (c e) (fun l => (hcu e l).differentiable (by simp))
      fun l τ => by simp [hεA.le]
    obtain ⟨ha₀, hb₀, hbox₀⟩ := hab₀ ()
    have hmem : a₀ () ∈ Icc (t₀ - w) (t₀ + w) := ⟨ha₀.1.le, by linarith [ha₀.2]⟩
    have h1 : ¬ dist (c e i (a₀ ())) x < R := fun h =>
      lt_irrefl _ ((hbox₀ _ hmem).2.1 h).1
    linarith [hwin hmem]
  refine ⟨R / 2, by positivity, fun ρ hρ hρR χ hχ => ?_⟩
  -- closeness of the curves at nearby times and of the hybrid curves to the curves at `e`
  set ε := min (min εA (R / 2)) (ρ / 8) with hεdef
  have hε : 0 < ε := lt_min (lt_min hεA (by positivity)) (by positivity)
  have hεεA : ε ≤ εA := (min_le_left _ _).trans (min_le_left _ _)
  have hεR : ε ≤ R / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hερ : ε ≤ ρ / 8 := min_le_right _ _
  obtain ⟨δc, hδc, hclose⟩ := exists_pos_forall_hybridCurves_close hc hper hχ.contDiff e hε
  -- no double point over the annulus between the radii `ρ / 4` and `ρi`
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  have hinjR := Reidemeister.eventually_injective_on hT
    (h := fun l (z : (ℝ × ℝ) × ℝ) => hybridCurves c e χ z.1.1 z.1.2 l z.2)
    (fun l => contDiff_one_hybridCurves_prod hc hχ.contDiff e l)
    (fun l a => periodic_hybridCurves hper a.1 a.2 l)
    (R := fun l => {τ | ρ / 4 ≤ dist (c e l τ) x ∧ dist (c e l τ) x ≤ ρi})
    (fun l => (isClosed_le continuous_const (hcd l)).inter (isClosed_le (hcd l) continuous_const))
    (fun l τ m hτ => by
      show ρ / 4 ≤ dist (c e l (τ - m * (2 * Real.pi))) x ∧
        dist (c e l (τ - m * (2 * Real.pi))) x ≤ ρi
      rw [(hcper l).sub_int_mul_eq m]
      exact hτ)
    (a₀ := ((e, e) : ℝ × ℝ))
    (fun l τ hτ h0 => by
      have hfun : (fun y => hybridCurves c e χ e e l y) = c e l := by
        rw [hybridCurves_self]
      rw [hfun] at h0
      have h1 := hvel l τ (hτ.2.trans hρin) h0
      have h3 : ρ / 4 ≤ dist (c e l τ) x := hτ.1
      rw [h1, dist_self] at h3
      linarith)
    (fun l l' σ hσ τ hτ heq => by
      simp only [hybridCurves_self] at heq
      by_contra hns
      have h1 := hiso l l' σ τ heq hns (Metric.mem_closedBall.2 (hσ.2.trans hρid))
      have h3 : ρ / 4 ≤ dist (c e l σ) x := hσ.1
      rw [h1, dist_self] at h3
      linarith)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 hinjR
  refine ⟨min (min δc δ₁) δ₀, lt_min (lt_min hδc hδ₁) hδ₀, fun s t hs hse het ht => ?_⟩
  have hδδc : min (min δc δ₁) δ₀ ≤ δc := (min_le_left _ _).trans (min_le_left _ _)
  have hδδ₁ : min (min δc δ₁) δ₀ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδδ₀ : min (min δc δ₁) δ₀ ≤ δ₀ := min_le_right _ _
  have hsabs : |s - e| < min (min δc δ₁) δ₀ := by
    rw [abs_lt]
    constructor <;> linarith
  have htabs : |t - e| < min (min δc δ₁) δ₀ := by
    rw [abs_lt]
    constructor <;> linarith
  -- a double point of a hybrid on the window lies over the disc of radius `ρ / 2`
  have key : ∀ s' t', |s' - e| < min (min δc δ₁) δ₀ → |t' - e| < min (min δc δ₁) δ₀ →
      ∀ p ∈ Icc (t₀ - w) (t₀ + w), ∀ q ∈ Icc (t₀ - w) (t₀ + w), p < q →
        hybridCurves c e χ s' t' i p = hybridCurves c e χ s' t' i q →
        dist (c e i p) x < ρ / 2 ∧ dist (c e i q) x < ρ / 2 := by
    intro s' t' hs' ht' p hp q hq hpq heq
    have hmem : dist ((s', t') : ℝ × ℝ) (e, e) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (hs'.trans_le hδδ₁) (ht'.trans_le hδδ₁)
    obtain ⟨-, hinj⟩ := hball hmem
    have hcl := hclose s' t' (hs'.trans_le hδδc) (ht'.trans_le hδδc) i
    have hcp := (hcl p).1
    have hcq := (hcl q).1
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
      · have h3 := dist_triangle (c e i p) (hybridCurves c e χ s' t' i q) x
        have h4 := dist_triangle (hybridCurves c e χ s' t' i q) (c e i q) x
        rw [dist_comm] at hcp
        constructor <;> linarith
    · have h3 := dist_triangle (c e i q) (hybridCurves c e χ s' t' i q) x
      have h4 := dist_triangle (hybridCurves c e χ s' t' i q) (c e i p) x
      rw [dist_comm] at hcq
      constructor <;> linarith
  -- the two systems
  set H : Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := hybridCurves c e χ s t with hHdef
  have hDc : ∀ l τ', dist (c s l τ') (c e l τ') < ε ∧
      dist (deriv (c s l) τ') (deriv (c e l) τ') < ε := by
    intro l τ'
    have h1 := hclose s s (hsabs.trans_le hδδc) (hsabs.trans_le hδδc) l τ'
    rwa [hybridCurves_self] at h1
  have hHc : ∀ l τ', dist (H l τ') (c e l τ') < ε :=
    fun l τ' => (hclose s t (hsabs.trans_le hδδc) (htabs.trans_le hδδc) l τ').1
  have hDloc : ∀ p ∈ Icc (t₀ - w) (t₀ + w), ∀ q ∈ Icc (t₀ - w) (t₀ + w), p < q →
      c s i p = c s i q → dist (c e i p) x < ρ / 2 ∧ dist (c e i q) x < ρ / 2 := by
    intro p hp q hq hpq heq
    refine key s s hsabs hsabs p hp q hq hpq ?_
    rwa [hybridCurves_self]
  have hHloc : ∀ p ∈ Icc (t₀ - w) (t₀ + w), ∀ q ∈ Icc (t₀ - w) (t₀ + w), p < q →
      H i p = H i q → dist (c e i p) x < ρ / 2 ∧ dist (c e i q) x < ρ / 2 :=
    fun p hp q hq hpq heq => key s t hsabs htabs p hp q hq hpq heq
  have hTloc : ∀ p ∈ Icc (t₀ - w) (t₀ + w), ∀ q ∈ Icc (t₀ - w) (t₀ + w), p < q →
      c t i p = c t i q → dist (c e i p) x < ρ / 2 ∧ dist (c e i q) x < ρ / 2 := by
    intro p hp q hq hpq heq
    refine key t t htabs htabs p hp q hq hpq ?_
    rwa [hybridCurves_self]
  -- the arc of the system of the time `s` in the disc
  obtain ⟨hlocD, a, b, hab⟩ := hA (c s) (fun l => (hcu s l).differentiable (by simp))
    fun l τ' => ⟨(hDc l τ').1.le.trans hεεA, (hDc l τ').2.le.trans hεεA⟩
  obtain ⟨ha, hb, hbox⟩ := hab ()
  have hsub : Icc (a ()) (b ()) ⊆ Icc (t₀ - w) (t₀ + w) := Icc_subset_Icc ha.1.le hb.2.le
  obtain ⟨hMD₁, hMD₂⟩ := curvesMeetDisc_of_boxes (hper s) x R (fun _ : Unit => i)
    (fun _ => t₀ - w) (fun _ => t₀ + w) a b (fun _ => hsub) (fun _ => hbox) fun l u hlu => by
      by_contra h2
      obtain ⟨_, hβ⟩ := hlocD l u (not_lt.1 h2)
      exact hlu () hβ
  have hMDc : ∀ l u, c s l u ∈ Metric.closedBall x R ↔ OnArc i (a ()) (b ()) l u :=
    fun l u => (hMD₁ l u).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  have hMDo : ∀ l u, c s l u ∈ Metric.ball x R ↔ InArc i (a ()) (b ()) l u :=
    fun l u => (hMD₂ l u).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  -- away from the small disc the hybrid is the curve at the time `s`; over it both curves are
  -- inside the disc of the move
  have hdich : ∀ l u, (c e l u ∉ Metric.ball x ρ ∧ H l u = c s l u) ∨
      (dist (H l u) x < R ∧ dist (c s l u) x < R) := by
    intro l u
    by_cases hmem : c e l u ∈ Metric.ball x ρ
    · right
      rw [Metric.mem_ball] at hmem
      constructor
      · have h1 := dist_triangle (H l u) (c e l u) x
        linarith [hHc l u]
      · have h1 := dist_triangle (c s l u) (c e l u) x
        linarith [(hDc l u).1]
    · left
      exact ⟨hmem, hybridCurves_of_eq_zero (hχ.eq_zero _ hmem) s t⟩
  have hMHc : ∀ l u, H l u ∈ Metric.closedBall x R ↔ OnArc i (a ()) (b ()) l u := by
    intro l u
    rw [← hMDc l u, Metric.mem_closedBall, Metric.mem_closedBall]
    rcases hdich l u with ⟨-, h1⟩ | ⟨h1, h2⟩
    · rw [h1]
    · exact ⟨fun _ => h2.le, fun _ => h1.le⟩
  have hMHo : ∀ l u, H l u ∈ Metric.ball x R ↔ InArc i (a ()) (b ()) l u := by
    intro l u
    rw [← hMDo l u, Metric.mem_ball, Metric.mem_ball]
    rcases hdich l u with ⟨-, h1⟩ | ⟨h1, h2⟩
    · rw [h1]
    · exact ⟨fun _ => h2, fun _ => h1⟩
  have hoff : ∀ l u, ¬ InArc i (a ()) (b ()) l u →
      c e l u ∉ Metric.ball x ρ ∧ H l u = c s l u := by
    intro l u hO
    have h1 : ¬ dist (c s l u) x < R := fun h2 => hO ((hMDo l u).1 (Metric.mem_ball.2 h2))
    rcases hdich l u with h2 | ⟨-, h3⟩
    · exact h2
    · exact absurd h3 h1
  have hchanged : CurvesChangedInDisc (c s) H x R (OnArc i (a ()) (b ()))
      (InArc i (a ()) (b ())) :=
    ⟨fun l u hO => (hoff l u hO).2, hMDc, hMDo, hMHc, hMHo⟩
  -- over the disc of radius `ρ / 2` the hybrid is the curve at the time `t`, inside the arc
  have hHin : ∀ τ', dist (c e i τ') x < ρ / 2 → H i τ' = c t i τ' := fun τ' hτ' =>
    hybridCurves_of_eq_one (hχ.eq_one _ (Metric.mem_closedBall.2 hτ'.le)) s t
  have hin : ∀ τ' ∈ Icc (t₀ - w) (t₀ + w), dist (c e i τ') x < ρ / 2 →
      τ' ∈ Ioo (a ()) (b ()) := by
    intro τ' hτ' hn
    have h1 := dist_triangle (c s i τ') (c e i τ') x
    have h2 : dist (c s i τ') x < R := by
      linarith [(hDc i τ').1]
    exact (hbox τ' hτ').2.1 h2
  refine ⟨R, a (), b (), ?_⟩
  have hwsub : Icc (a ()) (b ()) ⊆ Icc (t₀ - w₁) (t₀ + w₁) :=
    hsub.trans (Icc_subset_Icc (by linarith) (by linarith))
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
    obtain ⟨n1, n2⟩ := hDloc a' ha'w b' hb'w hab' heq
    have hHinj : ∀ p ∈ Icc (a ()) (b ()), ∀ q ∈ Icc (a ()) (b ()), p < q → H i p ≠ H i q := by
      intro p hp q hq hpq h4
      obtain ⟨m1, m2⟩ := hHloc p (hsub hp) q (hsub hq) hpq h4
      rw [hHin p m1, hHin q m2] at h4
      exact absurd (hTinj (hsub hp) (hsub hq) h4) hpq.ne
    refine ⟨(a', b'), hR, hRR₁, hwsub, hchanged, fun l u hO => (hoff l u hO).1, Or.inr
      ⟨fun p hp q hq h4 => ?_, hin a' ha'w n1, hin b' hb'w n2, hab', fun u hu v hv huv =>
        ⟨fun h4 => huniq u (hsub hu) v (hsub hv) huv h4, ?_⟩⟩⟩
    · rcases lt_trichotomy p q with h | h | h
      · exact absurd h4 (hHinj p hp q hq h)
      · exact h
      · exact absurd h4.symm (hHinj q hq p hp h)
    · rintro ⟨rfl, rfl⟩
      exact heq
  · -- the loop is born
    obtain ⟨a', b', ha', hab', hb', heq, -, huniq⟩ := hLdbl t (htabs.trans_le hδδ₀)
      (mul_pos hpos (by linarith))
    have hSinj : InjOn (c s i) (Icc (t₀ - w) (t₀ + w)) := hLinj s (hsabs.trans_le hδδ₀)
      (mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith))
    have ha'w : a' ∈ Icc (t₀ - w) (t₀ + w) := ⟨ha'.le, by linarith⟩
    have hb'w : b' ∈ Icc (t₀ - w) (t₀ + w) := ⟨by linarith, hb'.le⟩
    obtain ⟨n1, n2⟩ := hTloc a' ha'w b' hb'w hab' heq
    refine ⟨(a', b'), hR, hRR₁, hwsub, hchanged, fun l u hO => (hoff l u hO).1, Or.inl
      ⟨hSinj.mono hsub, hin a' ha'w n1, hin b' hb'w n2, hab', fun u hu v hv huv =>
        ⟨fun h4 => ?_, ?_⟩⟩⟩
    · obtain ⟨m1, m2⟩ := hHloc u (hsub hu) v (hsub hv) huv h4
      rw [hHin u m1, hHin v m2] at h4
      exact huniq u (hsub hu) v (hsub hv) huv h4
    · rintro ⟨rfl, rfl⟩
      rw [hHin _ n1, hHin _ n2]
      exact heq

end Diagram
