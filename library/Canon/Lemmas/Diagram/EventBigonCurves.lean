/-
A tangency of a family of closed plane curves is a bigon born or dying in a round disc.
-/
import Canon.Lemmas.Diagram.EventCurves
import Canon.Lemmas.Reidemeister.Smooth.LocalTangency

/-!
# The bigon of a tangency, for families of plane curves

Let `c` be a jointly smooth family of systems of closed plane curves with a nondegenerate
tangency of two branches at the time `e`, at the point `x` of the plane, through which no third
branch passes.  For every small bump `χ` at `x` and all times `s < e < t` close to `e`, the
system of the time `s` and the hybrid system, which is the system of the time `t` near `x` and
the system of the time `s` away from `x`, differ only in a round disc about `x`, which meets
both in one arc of each of the two branches; in one of the two systems the arcs are disjoint,
in the other they cross exactly twice, in opposite senses.

This is the statement of `Diagram.IsTangencyTime.exists_isOmega2` for the curves alone, with the
disc and the arcs made explicit.

* `Diagram.IsLocalTangency.exists_disc_bigon`: the statement.
-/

open scoped ContDiff Topology
open Set Filter

namespace Diagram

variable {n : ℕ}

open PlaneDiagram in
/-- **A tangency is a bigon born or dying in a round disc.**  Let the jointly smooth family `c`
of systems of closed plane curves have a nondegenerate tangency at the time `e`, at the point
`x`.  Then for all small radii `ρ`, every bump `χ` of radius `ρ` at `x` and all times
`s < e < t` close enough to `e`, there is a disc about `x`, of radius at most `R₁`, which meets
the system of the time `s` and the hybrid system in the same two arcs, inside the windows of
half-width `w₁` about the parameters of the tangency; off the open arcs the two systems agree
and the curves of the time `e` stay outside the support of the bump; and the two arcs are
disjoint in one system and cross exactly twice, in opposite senses, in the other. -/
theorem IsLocalTangency.exists_disc_bigon {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 l p.2)
    (hper : ∀ u l, Function.Periodic (c u l) (2 * Real.pi)) {e : ℝ} {i j : Fin n} {s₀ t₀ : ℝ}
    (he : IsLocalTangency c e i j s₀ t₀) {R₁ w₁ : ℝ} (hR₁ : 0 < R₁) (hw₁ : 0 < w₁) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ (c e i s₀) ρ → ∃ δ > 0, ∀ s t,
      e - δ < s → s < e → e < t → t < e + δ →
      ∃ (R a b a' b' : ℝ) (z₁ z₂ : ℝ × ℝ), 0 < R ∧ R ≤ R₁ ∧
        Icc a b ⊆ Icc (s₀ - w₁) (s₀ + w₁) ∧ Icc a' b' ⊆ Icc (t₀ - w₁) (t₀ + w₁) ∧
        CurvesChangedInDisc (c s) (hybridCurves c e χ s t) (c e i s₀) R
          (fun l u => OnArc i a b l u ∨ OnArc j a' b' l u)
          (fun l u => InArc i a b l u ∨ InArc j a' b' l u) ∧
        (∀ l u, ¬ (InArc i a b l u ∨ InArc j a' b' l u) → c e l u ∉ Metric.ball (c e i s₀) ρ) ∧
        (IsBigonPair (c s) (hybridCurves c e χ s t) i j a b a' b' z₁ z₂ ∨
          IsBigonPair (hybridCurves c e χ s t) (c s) i j a b a' b' z₁ z₂) := by
  classical
  set x : EuclideanSpace ℝ (Fin 2) := c e i s₀ with hx
  have hxj : c e j t₀ = x := he.eq.symm
  have hcu : ∀ u l, ContDiff ℝ ∞ (c u l) := fun u l =>
    (hc l).comp (contDiff_const.prodMk contDiff_id)
  have hc1 : ∀ l, ContDiff ℝ 1 (c e l) := fun l => (hcu e l).of_le (by norm_cast)
  have hcper : ∀ l, Function.Periodic (c e l) (2 * Real.pi) := fun l => hper e l
  -- the two branches
  set κ : Bool → Fin n := fun β => bif β then j else i with hκ
  set τ : Bool → ℝ := fun β => bif β then t₀ else s₀ with hτ
  have hτx : ∀ β, c e (κ β) (τ β) = x := by
    intro β
    cases β
    · rfl
    · exact hxj
  have honly : ∀ l t, c e l t = x → ∃ β, SameParam (κ β) l (τ β) t := by
    intro l t hlt
    rcases he.sameParam_of_eq l t hlt with h1 | h1
    · exact ⟨false, h1⟩
    · exact ⟨true, h1⟩
  -- the scales of the radial motion and of injectivity, and the local picture of the tangency
  obtain ⟨v₁, hv₁, hrad₁⟩ := exists_pos_forall_mul_inner_pos (hc1 i) he.deriv_ne_zero_left
  obtain ⟨v₂, hv₂, hrad₂⟩ := exists_pos_forall_mul_inner_pos (hc1 j) he.deriv_ne_zero_right
  obtain ⟨v₃, hv₃, ε₃, hε₃, hinj₁⟩ := exists_pos_injOn_of_close (hc1 i) he.deriv_ne_zero_left
  obtain ⟨v₄, hv₄, ε₄, hε₄, hinj₂⟩ := exists_pos_injOn_of_close (hc1 j) he.deriv_ne_zero_right
  obtain ⟨v₅, hv₅, hv₅'⟩ : ∃ v₅ > 0, ∀ a, |a - s₀| < v₅ → dist (c e i a) x < R₁ := by
    obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1
      ((hcu e i).continuous.continuousAt (x := s₀)) R₁ hR₁
    exact ⟨ν, hν, fun a ha => hν' (by rwa [Real.dist_eq])⟩
  obtain ⟨w, hw, hww, δ₀, hδ₀, σ, hσ, hL0, hL1, hL2⟩ :=
    Reidemeister.Smooth.exists_local_tangency (c₁ := fun u a => c u i a)
      (c₂ := fun u b => c u j b) (hc i) (hc j) he.eq he.deriv_ne_zero_left
      he.deriv_ne_zero_right he.planeDet_eq_zero he.injective_fderiv
      (min (min (min v₁ v₂) (min v₃ v₄)) (min w₁ (v₅ / 2)))
      (lt_min (lt_min (lt_min hv₁ hv₂) (lt_min hv₃ hv₄)) (lt_min hw₁ (by positivity)))
  have hwwa : w ≤ min (min v₁ v₂) (min v₃ v₄) := hww.trans (min_le_left _ _)
  have hwwb : w ≤ min w₁ (v₅ / 2) := hww.trans (min_le_right _ _)
  have hww₁ : w ≤ v₁ := hwwa.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hww₂ : w ≤ v₂ := hwwa.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hww₃ : w ≤ v₃ := hwwa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hww₄ : w ≤ v₄ := hwwa.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hww₅ : w ≤ w₁ := hwwb.trans (min_le_left _ _)
  have hww₆ : w < v₅ := by
    have := hwwb.trans (min_le_right _ _)
    linarith
  have hrad : ∀ β t, |t - τ β| ≤ w → t ≠ τ β →
      0 < (t - τ β) * inner ℝ (c e (κ β) t - x) (deriv (c e (κ β)) t) := by
    intro β t ht hne
    cases β
    · exact hrad₁ t (ht.trans hww₁) hne
    · have h1 := hrad₂ t (ht.trans hww₂) hne
      rwa [hxj] at h1
  -- the disc
  obtain ⟨R, hR, εA, hεA, hA⟩ := exists_disc_arcs (γ := c e) hc1 hcper hτx honly hw hrad
  -- the radius of the disc is at most `R₁`
  have hRR₁ : R ≤ R₁ := by
    obtain ⟨-, a₀, b₀, hab₀⟩ := hA (c e) (fun l => (hcu e l).differentiable (by simp))
      (fun l t => by simp [hεA.le])
    obtain ⟨ha₀, hb₀, hbox₀⟩ := hab₀ false
    have hmem : a₀ false ∈ Icc (τ false - w) (τ false + w) :=
      ⟨ha₀.1.le, by linarith [ha₀.2]⟩
    have h1 : ¬ dist (c e (κ false) (a₀ false)) x < R := fun h2 =>
      lt_irrefl _ (((hbox₀ _ hmem).2.1 h2).1)
    have h3 : dist (c e i (a₀ false)) x < R₁ := by
      refine hv₅' _ ?_
      rw [abs_lt]
      constructor
      · have := ha₀.1
        show -v₅ < a₀ false - s₀
        have h4 : τ false = s₀ := rfl
        linarith
      · have := ha₀.2
        have h4 : τ false = s₀ := rfl
        linarith
    have h5 : R ≤ dist (c e i (a₀ false)) x := not_lt.1 h1
    linarith
  refine ⟨R / 2, by positivity, fun ρ hρ hρR χ hχ => ?_⟩
  -- parameters near the tangency are mapped into the disc where the bump is `1`
  obtain ⟨η₁, hη₁, hη₁'⟩ : ∃ η > 0, ∀ a, |a - s₀| < η → dist (c e i a) x < ρ / 2 := by
    obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1
      ((hcu e i).continuous.continuousAt (x := s₀)) (ρ / 2) (by positivity)
    exact ⟨ν, hν, fun a ha => hν' (by rwa [Real.dist_eq])⟩
  obtain ⟨η₂, hη₂, hη₂'⟩ : ∃ η > 0, ∀ b, |b - t₀| < η → dist (c e j b) x < ρ / 2 := by
    obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1
      ((hcu e j).continuous.continuousAt (x := t₀)) (ρ / 2) (by positivity)
    refine ⟨ν, hν, fun b hb => ?_⟩
    have h1 := hν' (x := b) (by rwa [Real.dist_eq])
    rwa [hxj] at h1
  set η := min η₁ η₂ with hηdef
  have hη : 0 < η := lt_min hη₁ hη₂
  have hηη₁ : η ≤ η₁ := min_le_left _ _
  have hηη₂ : η ≤ η₂ := min_le_right _ _
  obtain ⟨εC, hεC, hC⟩ := exists_pos_forall_near_of_close (γ₁ := c e i) (γ₂ := c e j)
    (isCompact_Icc (a := s₀ - w) (b := s₀ + w)) (isCompact_Icc (a := t₀ - w) (b := t₀ + w))
    (hcu e i).continuous.continuousOn (hcu e j).continuous.continuousOn hL0 hη
  -- closeness of the curves at nearby times and of the hybrid curves to the curves at `e`
  set ε := min (min εA (R / 2)) (min (min ε₃ ε₄) εC) with hεdef
  have hε : 0 < ε := lt_min (lt_min hεA (by positivity)) (lt_min (lt_min hε₃ hε₄) hεC)
  have hεεA : ε ≤ εA := (min_le_left _ _).trans (min_le_left _ _)
  have hεR : ε ≤ R / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεε₃ : ε ≤ ε₃ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεε₄ : ε ≤ ε₄ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεεC : ε ≤ εC := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₁, hδ₁, key⟩ := exists_pos_forall_hybridCurves_close hc hper hχ.contDiff e hε
  refine ⟨min δ₁ δ₀, lt_min hδ₁ hδ₀, fun s t hs hse het ht => ?_⟩
  have hδδ₁ : min δ₁ δ₀ ≤ δ₁ := min_le_left _ _
  have hδδ₀ : min δ₁ δ₀ ≤ δ₀ := min_le_right _ _
  have hsabs : |s - e| < min δ₁ δ₀ := by
    rw [abs_lt]
    constructor <;> linarith
  have htabs : |t - e| < min δ₁ δ₀ := by
    rw [abs_lt]
    constructor <;> linarith
  set H : Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := hybridCurves c e χ s t with hH
  have hDc : ∀ l τ', dist (c s l τ') (c e l τ') < ε ∧
      dist (deriv (c s l) τ') (deriv (c e l) τ') < ε := by
    intro l τ'
    have h1 := key s s (hsabs.trans_le hδδ₁) (hsabs.trans_le hδδ₁) l τ'
    rwa [hybridCurves_self] at h1
  have hHc : ∀ l τ', dist (H l τ') (c e l τ') < ε ∧
      dist (deriv (H l) τ') (deriv (c e l) τ') < ε := fun l τ' =>
    key s t (hsabs.trans_le hδδ₁) (htabs.trans_le hδδ₁) l τ'
  have hTc : ∀ l τ', dist (c t l τ') (c e l τ') < ε := by
    intro l τ'
    have h1 := key t t (htabs.trans_le hδδ₁) (htabs.trans_le hδδ₁) l τ'
    rw [hybridCurves_self] at h1
    exact h1.1
  have hDdiff : ∀ l, Differentiable ℝ (c s l) := fun l => (hcu s l).differentiable (by simp)
  have hHdiff : ∀ l, Differentiable ℝ (H l) := fun l =>
    (contDiff_hybridCurves hc hχ.contDiff s t l).differentiable (by simp)
  -- the arcs of the curves of the time `s` in the disc
  obtain ⟨hlocD, a, b, hab⟩ := hA (c s) hDdiff fun l τ' =>
    ⟨(hDc l τ').1.le.trans hεεA, (hDc l τ').2.le.trans hεεA⟩
  have hsub₁ : Icc (a false) (b false) ⊆ Icc (s₀ - w) (s₀ + w) :=
    Icc_subset_Icc (hab false).1.1.le (hab false).2.1.2.le
  have hsub₂ : Icc (a true) (b true) ⊆ Icc (t₀ - w) (t₀ + w) :=
    Icc_subset_Icc (hab true).1.1.le (hab true).2.1.2.le
  have hMD : (∀ l u, c s l u ∈ Metric.closedBall x R ↔
        OnArc i (a false) (b false) l u ∨ OnArc j (a true) (b true) l u) ∧
      ∀ l u, c s l u ∈ Metric.ball x R ↔
        InArc i (a false) (b false) l u ∨ InArc j (a true) (b true) l u := by
    have h1 := curvesMeetDisc_of_boxes (Q := c s) (hper s) x R κ (fun β => τ β - w)
      (fun β => τ β + w) a b
      (fun β => Icc_subset_Icc (hab β).1.1.le (hab β).2.1.2.le) (fun β t ht => (hab β).2.2 t ht)
      (fun l u hlu => by
        by_contra h2
        obtain ⟨β, hβ⟩ := hlocD l u (not_lt.1 h2)
        exact hlu β hβ)
    exact ⟨fun l u => (h1.1 l u).trans Bool.exists_bool,
      fun l u => (h1.2 l u).trans Bool.exists_bool⟩
  -- away from the small disc the hybrid is the curve at the time `s`; over it both curves are
  -- inside the disc
  have hdich : ∀ l u, (c e l u ∉ Metric.ball x ρ ∧ H l u = c s l u) ∨
      (dist (H l u) x < R ∧ dist (c s l u) x < R) := by
    intro l u
    by_cases hmem : c e l u ∈ Metric.ball x ρ
    · right
      rw [Metric.mem_ball] at hmem
      constructor
      · have h1 := dist_triangle (H l u) (c e l u) x
        linarith [(hHc l u).1]
      · have h1 := dist_triangle (c s l u) (c e l u) x
        linarith [(hDc l u).1]
    · left
      exact ⟨hmem, hybridCurves_of_eq_zero (hχ.eq_zero _ hmem) s t⟩
  have hMH : (∀ l u, H l u ∈ Metric.closedBall x R ↔
        OnArc i (a false) (b false) l u ∨ OnArc j (a true) (b true) l u) ∧
      ∀ l u, H l u ∈ Metric.ball x R ↔
        InArc i (a false) (b false) l u ∨ InArc j (a true) (b true) l u := by
    refine ⟨fun l u => ?_, fun l u => ?_⟩
    · rw [← hMD.1 l u, Metric.mem_closedBall, Metric.mem_closedBall]
      rcases hdich l u with ⟨-, h1⟩ | ⟨h1, h2⟩
      · rw [h1]
      · exact ⟨fun _ => h2.le, fun _ => h1.le⟩
    · rw [← hMD.2 l u, Metric.mem_ball, Metric.mem_ball]
      rcases hdich l u with ⟨-, h1⟩ | ⟨h1, h2⟩
      · rw [h1]
      · exact ⟨fun _ => h2, fun _ => h1⟩
  have hoff : ∀ l u, ¬ (InArc i (a false) (b false) l u ∨ InArc j (a true) (b true) l u) →
      c e l u ∉ Metric.ball x ρ ∧ H l u = c s l u := by
    intro l u hO
    have h1 : ¬ dist (c s l u) x < R := fun h2 => hO ((hMD.2 l u).1 (Metric.mem_ball.2 h2))
    rcases hdich l u with h2 | ⟨-, h3⟩
    · exact h2
    · exact absurd h3 h1
  have hchanged : CurvesChangedInDisc (c s) H x R
      (fun l u => OnArc i (a false) (b false) l u ∨ OnArc j (a true) (b true) l u)
      (fun l u => InArc i (a false) (b false) l u ∨ InArc j (a true) (b true) l u) :=
    ⟨fun l u hO => (hoff l u hO).2, hMD.1, hMD.2, hMH.1, hMH.2⟩
  -- the arcs have no double points
  have hDinj₁ : InjOn (c s i) (Icc (s₀ - w) (s₀ + w)) :=
    (hinj₁ (c s i) fun t' _ => ⟨(hDdiff i).differentiableAt, (hDc i t').2.le.trans hεε₃⟩).mono
      (Icc_subset_Icc (by linarith) (by linarith))
  have hDinj₂ : InjOn (c s j) (Icc (t₀ - w) (t₀ + w)) :=
    (hinj₂ (c s j) fun t' _ => ⟨(hDdiff j).differentiableAt, (hDc j t').2.le.trans hεε₄⟩).mono
      (Icc_subset_Icc (by linarith) (by linarith))
  have hHinj₁ : InjOn (H i) (Icc (s₀ - w) (s₀ + w)) :=
    (hinj₁ (H i) fun t' _ => ⟨(hHdiff i).differentiableAt, (hHc i t').2.le.trans hεε₃⟩).mono
      (Icc_subset_Icc (by linarith) (by linarith))
  have hHinj₂ : InjOn (H j) (Icc (t₀ - w) (t₀ + w)) :=
    (hinj₂ (H j) fun t' _ => ⟨(hHdiff j).differentiableAt, (hHc j t').2.le.trans hεε₄⟩).mono
      (Icc_subset_Icc (by linarith) (by linarith))
  -- common points of the two boxes are near the tangency
  have hnear : ∀ P₁ P₂ : ℝ → EuclideanSpace ℝ (Fin 2), (∀ a', dist (P₁ a') (c e i a') < ε) →
      (∀ b', dist (P₂ b') (c e j b') < ε) → ∀ a' ∈ Icc (s₀ - w) (s₀ + w),
      ∀ b' ∈ Icc (t₀ - w) (t₀ + w), P₁ a' = P₂ b' → |a' - s₀| < η ∧ |b' - t₀| < η :=
    fun P₁ P₂ h1 h2 => hC P₁ P₂ (fun a' _ => (h1 a').le.trans hεεC)
      (fun b' _ => (h2 b').le.trans hεεC)
  have hχ₁ : ∀ a', |a' - s₀| < η → χ (c e i a') = 1 := fun a' ha' =>
    hχ.eq_one _ (Metric.mem_closedBall.2 (hη₁' a' (ha'.trans_le hηη₁)).le)
  have hχ₂ : ∀ b', |b' - t₀| < η → χ (c e j b') = 1 := fun b' hb' =>
    hχ.eq_one _ (Metric.mem_closedBall.2 (hη₂' b' (hb'.trans_le hηη₂)).le)
  have hH₁ : ∀ a', |a' - s₀| < η → H i a' = c t i a' := fun a' ha' =>
    hybridCurves_of_eq_one (hχ₁ a' ha') s t
  have hH₂ : ∀ b', |b' - t₀| < η → H j b' = c t j b' := fun b' hb' =>
    hybridCurves_of_eq_one (hχ₂ b' hb') s t
  have hin₁ : ∀ a' ∈ Icc (s₀ - w) (s₀ + w), |a' - s₀| < η → a' ∈ Ioo (a false) (b false) := by
    intro a' ha' hn
    have h1 := dist_triangle (c s i a') (c e i a') x
    have h2 : dist (c s i a') x < R := by
      linarith [(hDc i a').1, hη₁' a' (hn.trans_le hηη₁)]
    exact (((hab false).2.2 a' ha').2).1 h2
  have hin₂ : ∀ b' ∈ Icc (t₀ - w) (t₀ + w), |b' - t₀| < η → b' ∈ Ioo (a true) (b true) := by
    intro b' hb' hn
    have h1 := dist_triangle (c s j b') (c e j b') x
    have h2 : dist (c s j b') x < R := by
      linarith [(hDc j b').1, hη₂' b' (hn.trans_le hηη₂)]
    exact (((hab true).2.2 b' hb').2).1 h2
  -- the velocities of the hybrid near the tangency are those of the time `t`
  have hHd₁ : ∀ a', |a' - s₀| < η → deriv (H i) a' = deriv (c t i) a' := by
    intro a' ha'
    refine Filter.EventuallyEq.deriv_eq ?_
    have hopen : IsOpen {y : ℝ | |y - s₀| < η} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds ha'] with y hy
    exact hH₁ y hy
  have hHd₂ : ∀ b', |b' - t₀| < η → deriv (H j) b' = deriv (c t j) b' := by
    intro b' hb'
    refine Filter.EventuallyEq.deriv_eq ?_
    have hopen : IsOpen {y : ℝ | |y - t₀| < η} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hb'] with y hy
    exact hH₂ y hy
  have hIoo₁ : ∀ {a'}, a' ∈ Ioo (s₀ - w) s₀ ∨ a' ∈ Ioo s₀ (s₀ + w) →
      a' ∈ Icc (s₀ - w) (s₀ + w) := by
    rintro a' (h | h)
    · exact ⟨h.1.le, by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], h.2.le⟩
  have hwin₁ : Icc (a false) (b false) ⊆ Icc (s₀ - w₁) (s₀ + w₁) :=
    hsub₁.trans (Icc_subset_Icc (by linarith) (by linarith))
  have hwin₂ : Icc (a true) (b true) ⊆ Icc (t₀ - w₁) (t₀ + w₁) :=
    hsub₂.trans (Icc_subset_Icc (by linarith) (by linarith))
  have hoffρ : ∀ l u, ¬ (InArc i (a false) (b false) l u ∨ InArc j (a true) (b true) l u) →
      c e l u ∉ Metric.ball x ρ := fun l u hO => (hoff l u hO).1
  -- the two cases: the crossings are born, or they die
  rcases hσ with rfl | rfl
  · have hnone := hL1 s (by linarith) (by linarith)
    obtain ⟨a₁, b₁, a₂, b₂, ha₁, ha₂, hb₁, hb₂, e₁, e₂, hdet, huniq⟩ :=
      hL2 t (by linarith) (by linarith)
    obtain ⟨n1, n2⟩ := hnear (c t i) (c t j) (hTc i) (hTc j) a₁ (hIoo₁ (Or.inl ha₁)) b₁
      (Ioo_subset_Icc_self hb₁) e₁
    obtain ⟨m1, m2⟩ := hnear (c t i) (c t j) (hTc i) (hTc j) a₂ (hIoo₁ (Or.inr ha₂)) b₂
      (Ioo_subset_Icc_self hb₂) e₂
    refine ⟨R, a false, b false, a true, b true, (a₁, b₁), (a₂, b₂), hR, hRR₁, hwin₁, hwin₂,
      hchanged, hoffρ, Or.inl ?_⟩
    refine ⟨hDinj₁.mono hsub₁, hDinj₂.mono hsub₂, hHinj₁.mono hsub₁, hHinj₂.mono hsub₂,
      fun u hu v hv => hnone u (hsub₁ hu) v (hsub₂ hv),
      ⟨hin₁ a₁ (hIoo₁ (Or.inl ha₁)) n1, hin₂ b₁ (Ioo_subset_Icc_self hb₁) n2⟩,
      ⟨hin₁ a₂ (hIoo₁ (Or.inr ha₂)) m1, hin₂ b₂ (Ioo_subset_Icc_self hb₂) m2⟩, ?_, ?_, ?_⟩
    · intro heq
      have h1 : a₁ = a₂ := (Prod.mk.inj heq).1
      linarith [ha₁.2, ha₂.1]
    · intro u hu v hv
      constructor
      · intro h3
        obtain ⟨k1, k2⟩ := hnear (H i) (H j) (fun a' => (hHc i a').1) (fun b' => (hHc j b').1)
          u (hsub₁ hu) v (hsub₂ hv) h3
        rw [hH₁ u k1, hH₂ v k2] at h3
        rcases huniq u (hsub₁ hu) v (hsub₂ hv) h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · exact Or.inl (Prod.ext h4 h5)
        · exact Or.inr (Prod.ext h4 h5)
      · rintro (h3 | h3)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
          rw [hH₁ u n1, hH₂ v n2]
          exact e₁
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
          rw [hH₁ u m1, hH₂ v m2]
          exact e₂
    · show planeDet (deriv (H i) a₁) (deriv (H j) b₁) *
        planeDet (deriv (H i) a₂) (deriv (H j) b₂) < 0
      rw [hHd₁ a₁ n1, hHd₂ b₁ n2, hHd₁ a₂ m1, hHd₂ b₂ m2]
      exact hdet
  · have hnone := hL1 t (by linarith) (by linarith)
    obtain ⟨a₁, b₁, a₂, b₂, ha₁, ha₂, hb₁, hb₂, e₁, e₂, hdet, huniq⟩ :=
      hL2 s (by linarith) (by linarith)
    obtain ⟨n1, n2⟩ := hnear (c s i) (c s j) (fun a' => (hDc i a').1) (fun b' => (hDc j b').1)
      a₁ (hIoo₁ (Or.inl ha₁)) b₁ (Ioo_subset_Icc_self hb₁) e₁
    obtain ⟨m1, m2⟩ := hnear (c s i) (c s j) (fun a' => (hDc i a').1) (fun b' => (hDc j b').1)
      a₂ (hIoo₁ (Or.inr ha₂)) b₂ (Ioo_subset_Icc_self hb₂) e₂
    refine ⟨R, a false, b false, a true, b true, (a₁, b₁), (a₂, b₂), hR, hRR₁, hwin₁, hwin₂,
      hchanged, hoffρ, Or.inr ?_⟩
    refine ⟨hHinj₁.mono hsub₁, hHinj₂.mono hsub₂, hDinj₁.mono hsub₁, hDinj₂.mono hsub₂,
      fun u hu v hv h3 => ?_,
      ⟨hin₁ a₁ (hIoo₁ (Or.inl ha₁)) n1, hin₂ b₁ (Ioo_subset_Icc_self hb₁) n2⟩,
      ⟨hin₁ a₂ (hIoo₁ (Or.inr ha₂)) m1, hin₂ b₂ (Ioo_subset_Icc_self hb₂) m2⟩, ?_, ?_, hdet⟩
    · obtain ⟨k1, k2⟩ := hnear (H i) (H j) (fun a' => (hHc i a').1) (fun b' => (hHc j b').1)
        u (hsub₁ hu) v (hsub₂ hv) h3
      rw [hH₁ u k1, hH₂ v k2] at h3
      exact hnone u (hsub₁ hu) v (hsub₂ hv) h3
    · intro heq
      have h1 : a₁ = a₂ := (Prod.mk.inj heq).1
      linarith [ha₁.2, ha₂.1]
    · intro u hu v hv
      constructor
      · intro h3
        rcases huniq u (hsub₁ hu) v (hsub₂ hv) h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · exact Or.inl (Prod.ext h4 h5)
        · exact Or.inr (Prod.ext h4 h5)
      · rintro (h3 | h3)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
          exact e₁
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
          exact e₂

end Diagram
