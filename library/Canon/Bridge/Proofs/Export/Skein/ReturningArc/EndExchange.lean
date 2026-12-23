/-
The exchange of the heights of two straight ends of a plus-stated tangle.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.Raise
import Canon.Lemmas.Skein.Cut.HeightExchange
import Canon.Lemmas.Skein.EndWeightBoundary
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.HalfPlaneCharts
import Canon.Skein.StatedAlgebra

/-!
# Exchanging the heights of two ends

Two straight ends over one half-plane chart, with no other end between their heights, are brought
by translations along the vertical lines to the pictures of the height exchange.  So a plus-stated
tangle is zero if it is zero after the two ends have changed their heights with each other.

## Main definition and statements

* `Export.IsStraightAt`: a set is a straight ribbon near a point of the boundary.
* `Export.IsStraightAt.raised`: straight ribbons under translations.
* `Export.mk_eq_zero_of_exchange`: the exchange.
-/

noncomputable section

open Set Function Filter Topology
open Skein (halfPlanePt)
open scoped Manifold ContDiff

namespace Export

variable {F : Type*} [TopologicalSpace F] {ψ : EuclideanHalfSpace 2 → F} {B : Set (F × ℝ)}
  {ρ y t : ℝ} {N : Set F}

/-- Inside the open set `N` around the boundary point `ψ (0, y)` the set `B` is, near this point,
the vertical ribbon of heights within `ρ` of `t` over the line of second coordinate `y`. -/
structure IsStraightAt (ψ : EuclideanHalfSpace 2 → F) (B : Set (F × ℝ)) (ρ : ℝ) (N : Set F)
    (y t : ℝ) : Prop where
  isOpen : IsOpen N
  mem : ψ (halfPlanePt 0 y) ∈ N
  line : ∀ z ∈ N, ∀ s, (z, s) ∈ B → ∃ x, 0 ≤ x ∧ z = ψ (halfPlanePt x y) ∧ |s - t| ≤ ρ
  ribbon : ∃ δ > 0, ∀ x ∈ Icc 0 δ, ∀ s, |s - t| ≤ ρ → (ψ (halfPlanePt x y), s) ∈ B

/-- A point of the half-plane in its coordinates. -/
theorem halfPlanePt_coords (p : EuclideanHalfSpace 2) : halfPlanePt (p.1 0) (p.1 1) = p :=
  Skein.halfPlane_ext (max_eq_left p.2) rfl

/-- A straight ribbon translated by a function that is constant near its end. -/
theorem IsStraightAt.raised (h : IsStraightAt ψ B ρ N y t) (hψ : Continuous ψ) {g : F → ℝ}
    {N' : Set F} (hN' : IsOpen N') (hsub : N' ⊆ N) (hy : ψ (halfPlanePt 0 y) ∈ N') {k : ℝ}
    (hg : ∀ z ∈ N', g z = k) {B' : Set (F × ℝ)}
    (hB' : ∀ p, p ∈ B' ↔ (p.1, p.2 - g p.1) ∈ B) :
    IsStraightAt ψ B' ρ N' y (t + k) := by
  refine ⟨hN', hy, fun z hz s hs => ?_, ?_⟩
  · obtain ⟨x, hx, e, hs⟩ := h.line z (hsub hz) _ ((hB' _).1 hs)
    exact ⟨x, hx, e, by rwa [show s - (t + k) = s - g z - t by rw [hg z hz]; ring]⟩
  · obtain ⟨δ, hδ, hδB⟩ := h.ribbon
    have hc : Continuous fun x : ℝ => ψ (halfPlanePt x y) :=
      hψ.comp (Skein.continuous_halfPlanePt.comp (continuous_id.prodMk continuous_const))
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 (hN'.preimage hc) 0 hy
    refine ⟨min δ (e / 2), by positivity, fun x hx s hs => (hB' _).2 ?_⟩
    have hx' : ψ (halfPlanePt x y) ∈ N' := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      linarith [hx.2, min_le_right δ (e / 2)])
    refine hδB x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩ _ ?_
    show |s - g (ψ (halfPlanePt x y)) - t| ≤ ρ
    rwa [hg _ hx', show s - k - t = s - (t + k) by ring]

/-- The cut-off of width `η`: one at `0`, zero at distance `η` or more. -/
def narrowBump (η u : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * (u / η) ^ 2)

theorem narrowBump_zero (η : ℝ) : narrowBump η 0 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

theorem narrowBump_eq_zero {η u : ℝ} (hη : 0 < η) (hu : η ≤ |u|) : narrowBump η u = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 1 ≤ (u / η) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity), one_mul, ← sq_abs u]
    exact pow_le_pow_left₀ hη.le hu 2
  linarith

/-- The translation of the heights in a chart that puts straight strands over the lines `±1` into
the pictures of the height exchange: along the line `1` by `A`, and by `k` more at the boundary,
along the line `-1` by `A'` and `k'`. -/
def exchangeLift (η A A' k k' : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  narrowBump η (v 1 - 1) *
      (A * (1 - Real.smoothTransition (v 0 - 4)) + k * Real.smoothTransition (1 - v 0)) +
    narrowBump η (v 1 + 1) *
      (A' * (1 - Real.smoothTransition (v 0 - 4)) + k' * Real.smoothTransition (1 - v 0))

variable {η A A' k k' : ℝ} {v : EuclideanSpace ℝ (Fin 2)}

theorem contDiff_exchangeLift : ContDiff ℝ ∞ (exchangeLift η A A' k k') := by
  unfold exchangeLift narrowBump
  have := Real.smoothTransition.contDiff (n := ⊤)
  fun_prop

theorem exchangeLift_eq_zero (hη : 0 < η) (h : η ≤ |v 1 - 1|) (h' : η ≤ |v 1 + 1|) :
    exchangeLift η A A' k k' v = 0 := by
  simp [exchangeLift, narrowBump_eq_zero hη h, narrowBump_eq_zero hη h']

theorem exchangeLift_one (hη : 0 < η) (hη' : η ≤ 1 / 2) (h1 : v 1 = 1) (h0 : v 0 ≤ 4) :
    exchangeLift η A A' k k' v = A + k * Real.smoothTransition (1 - v 0) := by
  rw [exchangeLift, h1, sub_self, narrowBump_zero,
    narrowBump_eq_zero hη (u := 1 + 1) (by norm_num; linarith),
    Real.smoothTransition.zero_of_nonpos (x := v 0 - 4) (by linarith)]
  ring

theorem exchangeLift_neg_one (hη : 0 < η) (hη' : η ≤ 1 / 2) (h1 : v 1 = -1) (h0 : v 0 ≤ 4) :
    exchangeLift η A A' k k' v = A' + k' * Real.smoothTransition (1 - v 0) := by
  rw [exchangeLift, h1, neg_add_cancel, narrowBump_zero,
    narrowBump_eq_zero hη (u := -1 - 1) (by norm_num; linarith),
    Real.smoothTransition.zero_of_nonpos (x := v 0 - 4) (by linarith)]
  ring

variable [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation (𝓡∂ 2) F}

/-- The boundary points of a chart. -/
theorem mem_boundary_halfPlanePt (hψ : Canon.Skein.IsPositiveHalfPlaneChart o.toOther ψ) (s : ℝ) :
    ψ (halfPlanePt 0 s) ∈ (𝓡∂ 2).boundary F :=
  hψ.isBoundaryPoint (by simp [Skein.halfPlanePt_val_zero])

/-- The boundary line of a chart lies in one component of the boundary. -/
theorem connectedComponentIn_halfPlanePt (hψ : Canon.Skein.IsPositiveHalfPlaneChart o.toOther ψ)
    (s s' : ℝ) : connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePt 0 s)) =
      connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePt 0 s')) := by
  refine (connectedComponentIn_eq ((isPreconnected_range
    (f := fun u : ℝ => ψ (halfPlanePt 0 u)) (hψ.1.continuous.comp
      (Skein.continuous_halfPlanePt.comp (continuous_const.prodMk continuous_id))))
    |>.subset_connectedComponentIn ⟨s, rfl⟩ (range_subset_iff.2 (mem_boundary_halfPlanePt hψ))
      ⟨s', rfl⟩))

/-- A chart rescaled separately along and away from the boundary. -/
theorem exists_affineChart (hψ : Canon.Skein.IsPositiveHalfPlaneChart o.toOther ψ) (d : ℝ)
    {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    ∃ φ, Canon.Skein.IsPositiveHalfPlaneChart o.toOther φ ∧
      ∀ x y, 0 ≤ x → φ (halfPlanePt x y) = ψ (halfPlanePt (ε * x) (d + s * y)) := by
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ε • EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
      (s • EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1) with hL
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v => d • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) + L v with hf
  have h0 : ∀ v, f v 0 = ε * v 0 := fun v => by simp [hf, hL]
  have h1 : ∀ v, f v 1 = d + s * v 1 := fun v => by simp [hf, hL]
  have h := Canon.Skein.isPositiveHalfPlaneChart_planeCoords
    (contDiff_const.add L.contDiff : ContDiff ℝ ∞ f)
    (fun v w e => by
      have e0 := congrArg (fun u => u 0) e
      have e1 := congrArg (fun u => u 1) e
      replace e0 := (h0 v).symm.trans (e0.trans (h0 w))
      replace e1 := (h1 v).symm.trans (e1.trans (h1 w))
      ext i
      fin_cases i
      · exact mul_left_cancel₀ hε.ne' e0
      · exact mul_left_cancel₀ hs.ne' (add_left_cancel e1))
    (fun v => by rw [h0]; exact mul_nonneg_iff_of_pos_left hε)
    fun v => by
      rw [(L.hasFDerivAt.const_add _).fderiv]
      simp [hL, Canon.SmoothDisc.cross, mul_pos hε hs]
  refine ⟨_, hψ.comp h, fun x y hx => congrArg ψ (Skein.halfPlane_ext ?_ ?_)⟩
  · rw [Canon.Skein.planeCoords_zero (by rw [h0]; exact mul_nonneg hε.le (le_max_right _ _)),
      h0, Skein.halfPlanePt_val_zero, Skein.halfPlanePt_val_zero, max_eq_left hx,
      max_eq_left (mul_nonneg hε.le hx)]
  · rw [Canon.Skein.planeCoords_one (by rw [h0]; exact mul_nonneg hε.le (le_max_right _ _)),
      h1, Skein.halfPlanePt_val_one, Skein.halfPlanePt_val_one]

variable [T2Space F] {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- Two straight ends of one chart are put into the lines `±1` of a narrow chart in whose window
of heights nothing else of the tangle lies. -/
theorem exists_exchangeChart (hψ : Canon.Skein.IsPositiveHalfPlaneChart o.toOther ψ)
    (hB : IsCompact B) {yp ym Hp Hm : ℝ} (hy : ym < yp) {Np Nm : Set F}
    (hp : IsStraightAt ψ B ρ Np yp Hp) (hm : IsStraightAt ψ B ρ Nm ym Hm) {lo hi : ℝ}
    (hwin : ∀ q ∈ B, q.1 ∈ (𝓡∂ 2).boundary F →
      connectedComponentIn ((𝓡∂ 2).boundary F) q.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePt 0 yp)) →
      q.1 ≠ ψ (halfPlanePt 0 yp) → q.1 ≠ ψ (halfPlanePt 0 ym) → q.2 ∉ Icc lo hi) :
    ∃ φ η, Canon.Skein.IsPositiveHalfPlaneChart o.toOther φ ∧ 0 < η ∧ η ≤ 1 / 2 ∧
      φ (halfPlanePt 0 1) = ψ (halfPlanePt 0 yp) ∧ φ (halfPlanePt 0 (-1)) = ψ (halfPlanePt 0 ym) ∧
      (∀ x ∈ Icc (0 : ℝ) 5, ∀ y, |y - 1| < η → ∀ t,
        ((φ (halfPlanePt x y), t) ∈ B ↔ y = 1 ∧ |t - Hp| ≤ ρ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 5, ∀ y, |y + 1| < η → ∀ t,
        ((φ (halfPlanePt x y), t) ∈ B ↔ y = -1 ∧ |t - Hm| ≤ ρ)) ∧
      ∀ x ∈ Icc (0 : ℝ) 3, ∀ y, |y| ≤ 3 → ∀ t ∈ Icc lo hi,
        (φ (halfPlanePt x y), t) ∈ B → y = 1 ∨ y = -1 := by
  set P : ℝ × ℝ → F := fun q => ψ (halfPlanePt q.1 q.2) with hP
  have hPc : Continuous P := hψ.1.continuous.comp Skein.continuous_halfPlanePt
  have hinj : ∀ {x y x' y' : ℝ}, 0 ≤ x → 0 ≤ x' →
      ψ (halfPlanePt x y) = ψ (halfPlanePt x' y') → x = x' ∧ y = y' := by
    intro x y x' y' hx hx' e
    have e' := hψ.1.injective e
    constructor
    · simpa [Skein.halfPlanePt_val_zero, hx, hx'] using congrArg (fun p => p.1 0) e'
    · simpa [Skein.halfPlanePt_val_one] using congrArg (fun p => p.1 1) e'
  obtain ⟨δp, hδp, hribp⟩ := hp.ribbon
  obtain ⟨δm, hδm, hribm⟩ := hm.ribbon
  obtain ⟨ap, hap, hballp⟩ := Metric.isOpen_iff.1 (hp.isOpen.preimage hPc) (0, yp) hp.mem
  obtain ⟨am, ham, hballm⟩ := Metric.isOpen_iff.1 (hm.isOpen.preimage hPc) (0, ym) hm.mem
  -- the shadow of the rest in the window avoids the segment of the edge
  set K : Set F := Prod.fst '' (B ∩ ((Np ∪ Nm)ᶜ ×ˢ Icc lo hi)) with hK
  have hKc : IsClosed K := ((hB.inter_right
    ((hp.isOpen.union hm.isOpen).isClosed_compl.prod isClosed_Icc)).image continuous_fst).isClosed
  set s := (yp - ym) / 2 with hs
  set d := (yp + ym) / 2 with hd
  have hs0 : 0 < s := by positivity [sub_pos.2 hy]
  obtain ⟨U, V, hUo, -, hU, hV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_Icc (a := d - 3 * s) (b := d + 3 * s)) (hKc.isOpen_compl.preimage hPc) (by
      rintro ⟨x, y⟩ ⟨hx, -⟩ hmem
      obtain rfl : x = 0 := hx
      obtain ⟨⟨z, t⟩, ⟨hzB, hzN, ht⟩, e⟩ := hmem
      obtain rfl : z = P (0, y) := e
      refine hwin _ hzB (mem_boundary_halfPlanePt hψ y) (connectedComponentIn_halfPlanePt hψ _ _)
        (fun e => hzN (.inl ?_)) (fun e => hzN (.inr ?_)) ht
      · exact (show P (0, y) = _ from e) ▸ hp.mem
      · exact (show P (0, y) = _ from e) ▸ hm.mem)
  obtain ⟨au, hau, hballu⟩ := Metric.isOpen_iff.1 hUo 0 (hU rfl)
  set a := min ap am with ha
  set ε := min (min a au) (min δp δm) / 6 with hε
  have ha0 : 0 < a := lt_min hap ham
  have hε0 : 0 < ε := by positivity
  have hεle : 6 * ε ≤ a ∧ 6 * ε ≤ au ∧ 6 * ε ≤ δp ∧ 6 * ε ≤ δm := by
    have := min_le_left (min a au) (min δp δm)
    have := min_le_right (min a au) (min δp δm)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left a au, min_le_right a au, min_le_left δp δm, min_le_right δp δm]
  set η := min (1 / 2) (a / (2 * s)) with hη
  have hsη : s * η ≤ a / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hs0.le).trans_eq ?_
    field_simp
  obtain ⟨φ, hφ, hφψ⟩ := exists_affineChart hψ d hε0 hs0
  have hlp : d + s * 1 = yp := by rw [hd, hs]; ring
  have hlm : d + s * (-1) = ym := by rw [hd, hs]; ring
  have near : ∀ (N : Set F) (b H δ : ℝ) (y₀ : ℝ), IsStraightAt ψ B ρ N b H →
      Metric.ball ((0 : ℝ), b) a ⊆ P ⁻¹' N → 6 * ε ≤ δ →
      (∀ x ∈ Icc 0 δ, ∀ t, |t - H| ≤ ρ → (ψ (halfPlanePt x b), t) ∈ B) → d + s * y₀ = b →
      ∀ x ∈ Icc (0 : ℝ) 5, ∀ y, |y - y₀| < η → ∀ t,
        ((φ (halfPlanePt x y), t) ∈ B ↔ y = y₀ ∧ |t - H| ≤ ρ) := by
    intro N b H δ y₀ hN hball hδ hrib hb x hx y hy t
    rw [hφψ x y hx.1]
    have hx0 : 0 ≤ ε * x := mul_nonneg hε0.le hx.1
    have hx5 : ε * x ≤ 5 * ε := by nlinarith [hx.2]
    have hmem : ψ (halfPlanePt (ε * x) (d + s * y)) ∈ N := by
      refine hball (show (ε * x, d + s * y) ∈ _ from ?_)
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg hx0, ← hb]
      refine ⟨by linarith [hεle.1], ?_⟩
      rw [show d + s * y - (d + s * y₀) = s * (y - y₀) by ring, abs_mul, abs_of_pos hs0]
      linarith [mul_lt_mul_of_pos_left hy hs0]
    constructor
    · intro ht
      obtain ⟨x', hx', e, ht'⟩ := hN.line _ hmem t ht
      refine ⟨?_, ht'⟩
      have := (hinj hx0 hx' e).2
      rw [← hb] at this
      exact mul_left_cancel₀ hs0.ne' (add_left_cancel this)
    · rintro ⟨rfl, ht⟩
      rw [hb]
      exact hrib _ ⟨hx0, by linarith⟩ t ht
  refine ⟨φ, η, hφ, by positivity, min_le_left _ _,
    by rw [hφψ 0 1 le_rfl, mul_zero, hlp], by rw [hφψ 0 (-1) le_rfl, mul_zero, hlm],
    near Np yp Hp δp 1 hp ((Metric.ball_subset_ball (min_le_left _ _)).trans hballp) hεle.2.2.1
      hribp hlp,
    fun x hx y hy => near Nm ym Hm δm (-1) hm
      ((Metric.ball_subset_ball (min_le_right _ _)).trans hballm) hεle.2.2.2 hribm hlm x hx y
      (by rwa [sub_neg_eq_add]),
    fun x hx y hy t ht hB' => ?_⟩
  rw [hφψ x y hx.1] at hB'
  have hx0 : 0 ≤ ε * x := mul_nonneg hε0.le hx.1
  by_cases hN : ψ (halfPlanePt (ε * x) (d + s * y)) ∈ Np ∪ Nm
  · rcases hN with hN | hN
    · obtain ⟨x', hx', e, -⟩ := hp.line _ hN t hB'
      exact .inl (mul_left_cancel₀ hs0.ne' (add_left_cancel ((hinj hx0 hx' e).2.trans hlp.symm)))
    · obtain ⟨x', hx', e, -⟩ := hm.line _ hN t hB'
      exact .inr (mul_left_cancel₀ hs0.ne' (add_left_cancel ((hinj hx0 hx' e).2.trans hlm.symm)))
  · have hy' := abs_le.1 hy
    refine absurd (show P (ε * x, d + s * y) ∈ K from ⟨(_, t), ⟨hB', hN, ht⟩, rfl⟩)
      (hUV ⟨hballu ?_, hV ⟨by nlinarith [hy'.1], by nlinarith [hy'.2]⟩⟩)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx0]
    nlinarith [hεle.2.1, hx.2]

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- Two translations of two ends into one window of heights free of other ends give the ends
distinct heights, and the same order if they order the two ends alike. -/
theorem raised_order (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) {xu xv : F}
    (hcc : connectedComponentIn ((𝓡∂ 2).boundary F) xv =
      connectedComponentIn ((𝓡∂ 2).boundary F) xu) {hu hv lo hi : ℝ}
    (hbu : ∀ p ∈ Skein.bandSystemSet c a, p.1 = xu → |p.2 - hu| ≤ ρ)
    (hbv : ∀ p ∈ Skein.bandSystemSet c a, p.1 = xv → |p.2 - hv| ≤ ρ)
    (hother : ∀ p ∈ Skein.bandSystemSet c a, p.1 ∈ (𝓡∂ 2).boundary F →
      connectedComponentIn ((𝓡∂ 2).boundary F) p.1 = connectedComponentIn ((𝓡∂ 2).boundary F) xu →
      p.1 ≠ xu → p.1 ≠ xv → p.2 ∉ Icc lo hi)
    {g : F → ℝ} (hg0 : ∀ p ∈ Skein.bandSystemSet c a, p.1 ∈ (𝓡∂ 2).boundary F → p.1 ≠ xu →
      p.1 ≠ xv → g p.1 = 0)
    (hU : hu + g xu ∈ Icc (lo + ρ) (hi - ρ)) (hV : hv + g xv ∈ Icc (lo + ρ) (hi - ρ))
    (hsep : 2 * ρ < |hu + g xu - (hv + g xv)|) :
    (∀ p ∈ Skein.bandSystemSet c a, ∀ q ∈ Skein.bandSystemSet c a,
      p.1 ∈ (𝓡∂ 2).boundary F → q.1 ∈ (𝓡∂ 2).boundary F →
      connectedComponentIn ((𝓡∂ 2).boundary F) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) q.1 →
      p.2 + g p.1 = q.2 + g q.1 → p = q) ∧
    ∀ {g' : F → ℝ}, (∀ p ∈ Skein.bandSystemSet c a, p.1 ∈ (𝓡∂ 2).boundary F → p.1 ≠ xu →
      p.1 ≠ xv → g' p.1 = 0) →
      hu + g' xu ∈ Icc (lo + ρ) (hi - ρ) → hv + g' xv ∈ Icc (lo + ρ) (hi - ρ) →
      (2 * ρ < hu + g xu - (hv + g xv) → 2 * ρ < hu + g' xu - (hv + g' xv)) →
      (2 * ρ < hv + g xv - (hu + g xu) → 2 * ρ < hv + g' xv - (hu + g' xu)) →
      ∀ p ∈ Skein.bandSystemSet c a, ∀ q ∈ Skein.bandSystemSet c a,
      p.1 ∈ (𝓡∂ 2).boundary F → q.1 ∈ (𝓡∂ 2).boundary F →
      connectedComponentIn ((𝓡∂ 2).boundary F) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) q.1 →
      p.2 + g p.1 < q.2 + g q.1 → p.2 + g' p.1 < q.2 + g' q.1 := by
  have kind : ∀ p ∈ Skein.bandSystemSet c a, p.1 ∈ (𝓡∂ 2).boundary F →
      (p.1 = xu ∧ hu - ρ ≤ p.2 ∧ p.2 ≤ hu + ρ) ∨ (p.1 = xv ∧ hv - ρ ≤ p.2 ∧ p.2 ≤ hv + ρ) ∨
        (p.1 ≠ xu ∧ p.1 ≠ xv) := by
    intro p hp _
    by_cases h1 : p.1 = xu
    · exact .inl ⟨h1, by linarith [(abs_le.1 (hbu p hp h1)).1],
        by linarith [(abs_le.1 (hbu p hp h1)).2]⟩
    by_cases h2 : p.1 = xv
    · exact .inr (.inl ⟨h2, by linarith [(abs_le.1 (hbv p hp h2)).1],
        by linarith [(abs_le.1 (hbv p hp h2)).2]⟩)
    exact .inr (.inr ⟨h1, h2⟩)
  have out : ∀ p ∈ Skein.bandSystemSet c a, ∀ q : F × ℝ, p.1 ∈ (𝓡∂ 2).boundary F →
      p.1 ≠ xu → p.1 ≠ xv → (q.1 = xu ∨ q.1 = xv) →
      connectedComponentIn ((𝓡∂ 2).boundary F) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) q.1 →
      p.2 < lo ∨ hi < p.2 := by
    intro p hp q hpb h1 h2 hq hc
    have := hother p hp hpb
      (hc.trans (by rcases hq with e | e <;> rw [e]; exact hcc)) h1 h2
    rcases lt_or_ge p.2 lo with hl | hl
    · exact .inl hl
    · exact .inr (lt_of_not_ge fun hh => this ⟨hl, hh⟩)
  obtain ⟨hU1, hU2⟩ := hU
  obtain ⟨hV1, hV2⟩ := hV
  refine ⟨fun p hp q hq hpb hqb hc e => ?_, fun {g'} hg0' ⟨hU1', hU2'⟩ ⟨hV1', hV2'⟩ hsg hsg'
    p hp q hq hpb hqb hc hlt => ?_⟩
  · rcases kind p hp hpb with ⟨ep, hp1, hp2⟩ | ⟨ep, hp1, hp2⟩ | ⟨np, np'⟩ <;>
      rcases kind q hq hqb with ⟨eq', hq1, hq2⟩ | ⟨eq', hq1, hq2⟩ | ⟨nq, nq'⟩
    case inl.inl | inr.inl.inr.inl =>
      rw [ep, eq'] at e
      exact Prod.ext (ep.trans eq'.symm) (by linarith)
    case inr.inr.inr.inr =>
      rw [hg0 p hp hpb np np', hg0 q hq hqb nq nq', add_zero, add_zero] at e
      exact h.2.2.2 p hp q hq (Skein.TangleStack.mem_boundary_prod_real_iff.2 hpb)
        (Skein.TangleStack.mem_boundary_prod_real_iff.2 hqb) hc e
    case inl.inr.inl | inr.inl.inl =>
      rw [ep, eq'] at e
      rcases lt_abs.1 hsep with h' | h' <;> linarith
    case inr.inr.inl | inr.inr.inr.inl =>
      rw [hg0 p hp hpb np np', eq', add_zero] at e
      rcases out p hp q hpb np np' (by simp [eq']) hc with h' | h' <;> linarith
    case inl.inr.inr | inr.inl.inr.inr =>
      rw [hg0 q hq hqb nq nq', ep, add_zero] at e
      rcases out q hq p hqb nq nq' (by simp [ep]) hc.symm with h' | h' <;> linarith
  · rcases kind p hp hpb with ⟨ep, hp1, hp2⟩ | ⟨ep, hp1, hp2⟩ | ⟨np, np'⟩ <;>
      rcases kind q hq hqb with ⟨eq', hq1, hq2⟩ | ⟨eq', hq1, hq2⟩ | ⟨nq, nq'⟩
    case inl.inl | inr.inl.inr.inl =>
      rw [ep, eq'] at hlt ⊢
      linarith
    case inr.inr.inr.inr =>
      rw [hg0 p hp hpb np np', hg0 q hq hqb nq nq', add_zero, add_zero] at hlt
      rw [hg0' p hp hpb np np', hg0' q hq hqb nq nq', add_zero, add_zero]
      exact hlt
    case inl.inr.inl | inr.inl.inl =>
      rw [ep, eq'] at hlt ⊢
      rcases lt_abs.1 hsep with h' | h'
      · have := hsg h'
        linarith
      · have := hsg' (by linarith)
        linarith
    case inr.inr.inl | inr.inr.inr.inl =>
      rw [hg0 p hp hpb np np', eq', add_zero] at hlt
      rw [hg0' p hp hpb np np', eq', add_zero]
      rcases out p hp q hpb np np' (by simp [eq']) hc with h' | h' <;> linarith
    case inl.inr.inr | inr.inl.inr.inr =>
      rw [hg0 q hq hqb nq nq', ep, add_zero] at hlt
      rw [hg0' q hq hqb nq nq', ep, add_zero]
      rcases out q hq p hqb nq nq' (by simp [ep]) hc.symm with h' | h' <;> linarith

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The ends of a plus-stated tangle are the points of its bands on the boundary. -/
theorem ends_ofParam_plus (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) :
    (Skein.StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)).1.2 = fun l =>
      {p | p ∈ Skein.bandSystemSet c a ∧ p.1 ∈ (𝓡∂ 2).boundary F ∧ 1 = l} := by
  funext l
  ext p
  simp only [Skein.StatedTangle.ofParam_val]
  rw [Skein.mem_bandEnds_iff]
  constructor
  · rintro ⟨⟨j, b⟩, hl, s, hs, rfl⟩
    have hr : (Skein.endParam b, s) ∈ Skein.bandRect :=
      ⟨by cases b <;> simp [Skein.endParam], hs⟩
    exact ⟨.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hr⟩),
      Skein.TangleStack.mem_boundary_prod_real_iff.1
        ((h.1.2.2.2.2.1 j _ hr).2 (by cases b <;> simp [Skein.endParam])), hl⟩
  · rintro ⟨hp, hpb, rfl⟩
    obtain ⟨j, t, ht, s, hs, rfl⟩ :=
      h.exists_end_of_mem_boundary hp (Skein.TangleStack.mem_boundary_prod_real_iff.2 hpb)
    rcases ht with rfl | rfl
    exacts [⟨(j, false), rfl, s, hs, rfl⟩, ⟨(j, true), rfl, s, hs, rfl⟩]

/-- A tangle with straight strands over the lines `±1` of a chart, and nothing else in a window
over its half-disc, translated to the two pictures of the height exchange in the window. -/
theorem exists_pictures {φ : EuclideanHalfSpace 2 → F}
    (hφ : Canon.Skein.IsPositiveHalfPlaneChart o.toOther φ) (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (hρ : 0 < ρ) {Hp Hm b : ℝ}
    (hp : ∀ x ∈ Icc (0 : ℝ) 5, ∀ y, |y - 1| < η → ∀ t,
      ((φ (halfPlanePt x y), t) ∈ B ↔ y = 1 ∧ |t - Hp| ≤ ρ))
    (hm : ∀ x ∈ Icc (0 : ℝ) 5, ∀ y, |y + 1| < η → ∀ t,
      ((φ (halfPlanePt x y), t) ∈ B ↔ y = -1 ∧ |t - Hm| ≤ ρ))
    (hwin : ∀ x ∈ Icc (0 : ℝ) 3, ∀ y, |y| ≤ 3 → ∀ t ∈ Icc (b - 12 * ρ) (b + 12 * ρ),
      (φ (halfPlanePt x y), t) ∈ B → y = 1 ∨ y = -1) :
    ∃ gP gN : F → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ gP ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ gN ∧
      Hp + gN (φ (halfPlanePt 0 1)) = b + 4 * ρ ∧ Hm + gN (φ (halfPlanePt 0 (-1))) = b ∧
      Hp + gP (φ (halfPlanePt 0 1)) = b ∧ Hm + gP (φ (halfPlanePt 0 (-1))) = b + 4 * ρ ∧
      (∀ q ∈ B, q.1 ∈ (𝓡∂ 2).boundary F → q.1 ≠ φ (halfPlanePt 0 1) →
        q.1 ≠ φ (halfPlanePt 0 (-1)) → gP q.1 = 0 ∧ gN q.1 = 0) ∧
      {p | (p.1, p.2 - gN p.1) ∈ B} ∩
          Prod.map φ (fun h => b + 4 * ρ * h) '' Skein.standardHalfBall =
        Prod.map φ (fun h => b + 4 * ρ * h) '' (Skein.endStrandsNeg ∩ Skein.standardHalfBall) ∧
      {p | (p.1, p.2 - gP p.1) ∈ B} ∩
          Prod.map φ (fun h => b + 4 * ρ * h) '' Skein.standardHalfBall =
        Prod.map φ (fun h => b + 4 * ρ * h) '' (Skein.endStrands ∩ Skein.standardHalfBall) ∧
      {p | (p.1, p.2 - gP p.1) ∈ B} \
          Prod.map φ (fun h => b + 4 * ρ * h) '' Skein.standardHalfBall =
        {p | (p.1, p.2 - gN p.1) ∈ B} \
          Prod.map φ (fun h => b + 4 * ρ * h) '' Skein.standardHalfBall := by
  set f : ℝ → ℝ := fun h => b + 4 * ρ * h with hf
  set G : ℝ → ℝ → EuclideanHalfSpace 2 → ℝ :=
    fun k k' p => exchangeLift η (b - Hp) (b - Hm) k k' p.1 with hG
  have hKc : IsCompact ((fun q : ℝ × ℝ => halfPlanePt q.1 q.2) '' (Icc 0 5 ×ˢ Icc (-2) 2)) :=
    (isCompact_Icc.prod isCompact_Icc).image Skein.continuous_halfPlanePt
  have hsm : ∀ k k', ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (extend φ (G k k') 0) := fun k k' => by
    refine contMDiff_extend_chart hφ
      (contDiff_exchangeLift.contMDiff.comp (𝓡∂ 2).contMDiff) hKc fun p hp' => ?_
    by_cases h0 : 5 < p.1 0
    · simp [hG, exchangeLift, Real.smoothTransition.one_of_one_le (x := p.1 0 - 4) (by linarith),
        Real.smoothTransition.zero_of_nonpos (x := 1 - p.1 0) (by linarith)]
    · have h1 : 2 < |p.1 1| := lt_of_not_ge fun h1 =>
        hp' ⟨(p.1 0, p.1 1), ⟨⟨p.2, not_lt.1 h0⟩, abs_le.1 h1⟩, halfPlanePt_coords p⟩
      refine exchangeLift_eq_zero hη ?_ ?_ <;>
        rcases lt_abs.1 h1 with h | h <;>
        first
        | (rw [abs_of_nonneg (by linarith)]; linarith)
        | (rw [abs_of_nonpos (by linarith)]; linarith)
  have hgφ : ∀ k k' p, extend φ (G k k') 0 (φ p) = G k k' p := fun k k' p =>
    hφ.1.injective.extend_apply _ _ p
  have hG1 : ∀ k k' (p : EuclideanHalfSpace 2), p.1 1 = 1 → p.1 0 ≤ 4 →
      G k k' p = b - Hp + k * Real.smoothTransition (1 - p.1 0) :=
    fun k k' p h1 h0 => exchangeLift_one hη hη' h1 h0
  have hG2 : ∀ k k' (p : EuclideanHalfSpace 2), p.1 1 = -1 → p.1 0 ≤ 4 →
      G k k' p = b - Hm + k' * Real.smoothTransition (1 - p.1 0) :=
    fun k k' p h1 h0 => exchangeLift_neg_one hη hη' h1 h0
  have hv : ∀ k k', Hp + extend φ (G k k') 0 (φ (halfPlanePt 0 1)) = b + k ∧
      Hm + extend φ (G k k') 0 (φ (halfPlanePt 0 (-1))) = b + k' := fun k k' => by
    rw [hgφ, hgφ, hG1 _ _ _ (Skein.halfPlanePt_val_one _ _) (by simp [Skein.halfPlanePt_val_zero]),
      hG2 _ _ _ (Skein.halfPlanePt_val_one _ _) (by simp [Skein.halfPlanePt_val_zero])]
    simp [Skein.halfPlanePt_val_zero, Real.smoothTransition.one_of_one_le le_rfl]
    constructor <;> ring
  have hnear : ∀ (p : EuclideanHalfSpace 2) (t : ℝ), p.1 0 ≤ 5 → (φ p, t) ∈ B →
      (|p.1 1 - 1| < η → p.1 1 = 1 ∧ |t - Hp| ≤ ρ) ∧
        (|p.1 1 + 1| < η → p.1 1 = -1 ∧ |t - Hm| ≤ ρ) := fun p t h5 ht => by
    rw [← halfPlanePt_coords p] at ht
    exact ⟨fun h => (hp _ ⟨p.2, h5⟩ _ h t).1 ht, fun h => (hm _ ⟨p.2, h5⟩ _ h t).1 ht⟩
  have h0 : ∀ q ∈ B, q.1 ∈ (𝓡∂ 2).boundary F → q.1 ≠ φ (halfPlanePt 0 1) →
      q.1 ≠ φ (halfPlanePt 0 (-1)) → ∀ k k', extend φ (G k k') 0 q.1 = 0 := by
    intro q hq hqb h1 h2 k k'
    by_cases hr : q.1 ∈ range φ
    · obtain ⟨p, hp'⟩ := hr
      have hp0 : p.1 0 = 0 := hφ.zero_of_isBoundaryPoint (hp' ▸ hqb)
      have hq' : (φ p, q.2) ∈ B := by rw [hp']; exact hq
      rw [← hp', hgφ]
      refine exchangeLift_eq_zero hη (le_of_not_gt fun hlt => h1 ?_)
        (le_of_not_gt fun hlt => h2 ?_)
      · have e := ((hnear p _ (by linarith) hq').1 hlt).1
        rw [← hp', ← halfPlanePt_coords p, hp0, e]
      · have e := ((hnear p _ (by linarith) hq').2 hlt).1
        rw [← hp', ← halfPlanePt_coords p, hp0, e]
    · exact extend_apply' _ _ _ hr
  have hbox : ∀ k k', {p | (p.1, p.2 - extend φ (G k k') 0 p.1) ∈ B} ∩
      Prod.map φ f '' Skein.standardHalfBall = Prod.map φ f ''
        (({p | p.1.1 1 = 1 ∧ |p.2 - k / (4 * ρ) * Real.smoothTransition (1 - p.1.1 0)| ≤ 1 / 4} ∪
          {p | p.1.1 1 = -1 ∧ |p.2 - k' / (4 * ρ) * Real.smoothTransition (1 - p.1.1 0)| ≤ 1 / 4}) ∩
          Skein.standardHalfBall) := by
    intro k k'
    rw [inter_comm, ← image_inter_preimage, inter_comm]
    refine congrArg _ (Set.ext fun ⟨p, t⟩ => and_congr_left fun hpt => ?_)
    obtain ⟨hpd, ht1, ht2⟩ : (∀ i, |p.1 i| ≤ 3) ∧ -3 ≤ t ∧ t ≤ 3 := hpt
    have hp3 : p.1 0 ≤ 3 := (le_abs_self _).trans (hpd 0)
    show (φ p, f t - extend φ (G k k') 0 (φ p)) ∈ B ↔ _
    rw [hgφ, ← halfPlanePt_coords p]
    set x := p.1 0
    set y := p.1 1
    have hx : x ∈ Icc (0 : ℝ) 5 := ⟨p.2, by linarith⟩
    rw [halfPlanePt_coords p]
    have scale : ∀ H k : ℝ, |f t - (b - H + k * Real.smoothTransition (1 - x)) - H| ≤ ρ ↔
        |t - k / (4 * ρ) * Real.smoothTransition (1 - x)| ≤ 1 / 4 := fun H k => by
      rw [show f t - (b - H + k * Real.smoothTransition (1 - x)) - H =
        4 * ρ * (t - k / (4 * ρ) * Real.smoothTransition (1 - x)) by
          rw [hf]; field_simp; ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * ρ)]
      constructor <;> intro h <;> nlinarith
    constructor
    · intro hB'
      by_cases hy1 : |y - 1| < η
      · obtain ⟨e, ht⟩ := (hnear p _ hx.2 hB').1 hy1
        rw [hG1 k k' p e (by linarith)] at ht
        exact .inl ⟨e, (scale Hp k).1 ht⟩
      by_cases hy2 : |y + 1| < η
      · obtain ⟨e, ht⟩ := (hnear p _ hx.2 hB').2 hy2
        rw [hG2 k k' p e (by linarith)] at ht
        exact .inr ⟨e, (scale Hm k').1 ht⟩
      rw [show G k k' p = 0 from exchangeLift_eq_zero hη (not_lt.1 hy1) (not_lt.1 hy2),
        sub_zero, ← halfPlanePt_coords p] at hB'
      rcases hwin x ⟨p.2, hp3⟩ y (hpd 1) _
          ⟨by simp only [hf]; nlinarith, by simp only [hf]; nlinarith⟩ hB' with e | e
      · exact absurd (by simpa [e] using hη) hy1
      · exact absurd (by simpa [e] using hη) hy2
    · rintro (⟨e, ht⟩ | ⟨e, ht⟩)
      · have := (hp x hx y (by rw [show y = 1 from e]; simpa using hη) (f t - G k k' p)).2
          ⟨e, by rw [hG1 k k' p e (by linarith)]; exact (scale Hp k).2 ht⟩
        rwa [halfPlanePt_coords] at this
      · have := (hm x hx y (by rw [show y = -1 from e]; simpa using hη) (f t - G k k' p)).2
          ⟨e, by rw [hG2 k k' p e (by linarith)]; exact (scale Hm k').2 ht⟩
        rwa [halfPlanePt_coords] at this
  have hdiff : ∀ k₁ k₁' k₂ k₂', (∀ k ∈ ({k₁, k₁', k₂, k₂'} : Set ℝ), k = 0 ∨ k = 4 * ρ) →
      ∀ p, (p.1, p.2 - extend φ (G k₁ k₁') 0 p.1) ∈ B →
      p ∉ Prod.map φ f '' Skein.standardHalfBall →
      extend φ (G k₁ k₁') 0 p.1 = extend φ (G k₂ k₂') 0 p.1 := by
    intro k₁ k₁' k₂ k₂' hk p hB' hpbox
    by_cases hr : p.1 ∈ range φ
    · obtain ⟨q, hq⟩ := hr
      rw [← hq, hgφ] at hB'
      rw [← hq, hgφ, hgφ]
      by_cases h1 : 1 ≤ q.1 0
      · simp [hG, exchangeLift,
          Real.smoothTransition.zero_of_nonpos (x := 1 - q.1 0) (by linarith)]
      have hST := And.intro (Real.smoothTransition.nonneg (1 - q.1 0))
        (Real.smoothTransition.le_one (1 - q.1 0))
      have inbox : ∀ k, (k = 0 ∨ k = 4 * ρ) →
          |p.2 - b - k * Real.smoothTransition (1 - q.1 0)| ≤ ρ → |q.1 1| = 1 → False := by
        intro k hk' ht hy
        refine hpbox ⟨(q, (p.2 - b) / (4 * ρ)), ⟨fun i => ?_, ?_⟩,
          Prod.ext hq (by simp only [hf, Prod.map_snd]; field_simp; ring)⟩
        · fin_cases i
          · show |q.1 0| ≤ 3
            exact abs_le.2 ⟨by linarith [q.2], by linarith⟩
          · exact hy.le.trans (by norm_num)
        · obtain ⟨ht1, ht2⟩ := abs_le.1 ht
          rw [mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
          rcases hk' with rfl | rfl <;> constructor <;> nlinarith
      by_cases hy1 : |q.1 1 - 1| < η
      · obtain ⟨e, ht⟩ := (hnear q _ (by linarith) hB').1 hy1
        rw [hG1 _ _ q e (by linarith)] at ht
        exact (inbox k₁ (hk _ (by simp)) (by convert ht using 2; ring) (by simp [e])).elim
      by_cases hy2 : |q.1 1 + 1| < η
      · obtain ⟨e, ht⟩ := (hnear q _ (by linarith) hB').2 hy2
        rw [hG2 _ _ q e (by linarith)] at ht
        exact (inbox k₁' (hk _ (by simp)) (by convert ht using 2; ring) (by simp [e])).elim
      rw [show G k₁ k₁' q = 0 from exchangeLift_eq_zero hη (not_lt.1 hy1) (not_lt.1 hy2),
        show G k₂ k₂' q = 0 from exchangeLift_eq_zero hη (not_lt.1 hy1) (not_lt.1 hy2)]
    · rw [extend_apply' _ _ _ hr, extend_apply' _ _ _ hr]
  refine ⟨extend φ (G 0 (4 * ρ)) 0, extend φ (G (4 * ρ) 0) 0, hsm _ _, hsm _ _, (hv _ _).1,
    (hv _ _).2.trans (add_zero b), (hv _ _).1.trans (add_zero b), (hv _ _).2,
    fun q hq hqb h1 h2 => ⟨h0 q hq hqb h1 h2 _ _, h0 q hq hqb h1 h2 _ _⟩, ?_, ?_, ?_⟩
  · refine (hbox (4 * ρ) 0).trans ?_
    simp [Skein.endStrandsNeg, div_self (by positivity : 4 * ρ ≠ 0)]
  · refine (hbox 0 (4 * ρ)).trans ?_
    simp [div_self (by positivity : 4 * ρ ≠ 0), union_comm]
  · have hk : ∀ k ∈ ({0, 4 * ρ, 4 * ρ, 0} : Set ℝ), k = 0 ∨ k = 4 * ρ := by simp
    have hk' : ∀ k ∈ ({4 * ρ, 0, 0, 4 * ρ} : Set ℝ), k = 0 ∨ k = 4 * ρ := by simp
    ext p
    constructor <;> rintro ⟨hB', hpbox⟩ <;> refine ⟨?_, hpbox⟩
    · show (p.1, _) ∈ B
      rwa [← hdiff _ _ _ _ hk p hB' hpbox]
    · show (p.1, _) ∈ B
      rwa [← hdiff _ _ _ _ hk' p hB' hpbox]

/-- **The exchange.**  Two straight ends over one chart have no other end between their heights.
If the plus-stated tangle obtained by exchanging their heights by a translation along the
vertical lines is zero, so is the tangle. -/
theorem mk_eq_zero_of_exchange {R : Type*} [CommRing R] (r : Rˣ)
    (hψ : Canon.Skein.IsPositiveHalfPlaneChart o.toOther ψ)
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (hρ : 0 < ρ) {yu yv hu hv : ℝ}
    (hne : yu ≠ yv) {Nu Nv : Set F}
    (hU : IsStraightAt ψ (Skein.bandSystemSet c a) ρ Nu yu hu)
    (hV : IsStraightAt ψ (Skein.bandSystemSet c a) ρ Nv yv hv) (hle : hv + 4 * ρ ≤ hu)
    (hother : ∀ p ∈ Skein.bandSystemSet c a, p.1 ∈ (𝓡∂ 2).boundary F →
      connectedComponentIn ((𝓡∂ 2).boundary F) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePt 0 yu)) →
      p.1 ≠ ψ (halfPlanePt 0 yu) → p.1 ≠ ψ (halfPlanePt 0 yv) →
      p.2 ∉ Icc (hv - 12 * ρ) (hu + 12 * ρ))
    {g : F → ℝ} (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ g)
    (hgu : g (ψ (halfPlanePt 0 yu)) = hv - hu) (hgv : g (ψ (halfPlanePt 0 yv)) = hu - hv)
    (hg0 : ∀ p ∈ Skein.bandSystemSet c a, p.1 ∈ (𝓡∂ 2).boundary F →
      p.1 ≠ ψ (halfPlanePt 0 yu) → p.1 ≠ ψ (halfPlanePt 0 yv) → g p.1 = 0)
    (hzero : ∀ h' : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (raised g c) (raised g a),
      Skein.StatedSkein.mk o R r (Skein.StatedTangle.ofParam h' fun _ _ => (1 : ℤˣ)) = 0) :
    Skein.StatedSkein.mk o R r (Skein.StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)) = 0 := by
  set xu := ψ (halfPlanePt 0 yu)
  set xv := ψ (halfPlanePt 0 yv)
  have hcc : connectedComponentIn ((𝓡∂ 2).boundary F) xv =
      connectedComponentIn ((𝓡∂ 2).boundary F) xu := connectedComponentIn_halfPlanePt hψ _ _
  have hbu : ∀ p ∈ Skein.bandSystemSet c a, p.1 = xu → |p.2 - hu| ≤ ρ := fun p hp e =>
    let ⟨_, _, _, ht⟩ := hU.line p.1 (by rw [e]; exact hU.mem) p.2 hp
    ht
  have hbv : ∀ p ∈ Skein.bandSystemSet c a, p.1 = xv → |p.2 - hv| ≤ ρ := fun p hp e =>
    let ⟨_, _, _, ht⟩ := hV.line p.1 (by rw [e]; exact hV.mem) p.2 hp
    ht
  have hmem : ∀ t, hv ≤ t → t ≤ hu → t ∈ Icc (hv - 12 * ρ + ρ) (hu + 12 * ρ - ρ) :=
    fun t h1 h2 => ⟨by linarith, by linarith⟩
  obtain ⟨hg1, hg2⟩ := raised_order h hcc hbu hbv hother hg0
    (by rw [hgu]; exact hmem _ (by linarith) (by linarith))
    (by rw [hgv]; exact hmem _ (by linarith) (by linarith))
    (by rw [hgu, hgv, abs_of_nonpos (by linarith)]; linarith)
  have hg' := isTangleParam_raised h hg hg1
  obtain ⟨-, h0⟩ := raised_order h hcc hbu hbv hother (g := fun _ => 0) (fun _ _ _ _ _ => rfl)
    (by simpa using hmem hu (by linarith) le_rfl) (by simpa using hmem hv le_rfl (by linarith))
    (by rw [add_zero, add_zero, abs_of_nonneg (by linarith)]; linarith)
  have hid : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (raised (fun _ => 0) c)
      (raised (fun _ => 0) a) := by rwa [raised_zero, raised_zero]
  -- the chart with the higher of the two lines at `1`
  obtain ⟨φ, η, Hp, Hm, hφ, hη, hη', hp, hm, hwin, hcase⟩ : ∃ φ η Hp Hm,
      Canon.Skein.IsPositiveHalfPlaneChart o.toOther φ ∧ 0 < η ∧ η ≤ 1 / 2 ∧
      (∀ x ∈ Icc (0 : ℝ) 5, ∀ y, |y - 1| < η → ∀ t,
        ((φ (halfPlanePt x y), t) ∈ Skein.bandSystemSet c a ↔ y = 1 ∧ |t - Hp| ≤ ρ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 5, ∀ y, |y + 1| < η → ∀ t,
        ((φ (halfPlanePt x y), t) ∈ Skein.bandSystemSet c a ↔ y = -1 ∧ |t - Hm| ≤ ρ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 3, ∀ y, |y| ≤ 3 → ∀ t ∈ Icc (hv - 12 * ρ) (hv + 12 * ρ),
        (φ (halfPlanePt x y), t) ∈ Skein.bandSystemSet c a → y = 1 ∨ y = -1) ∧
      (φ (halfPlanePt 0 1) = xu ∧ φ (halfPlanePt 0 (-1)) = xv ∧ Hp = hu ∧ Hm = hv ∨
        φ (halfPlanePt 0 1) = xv ∧ φ (halfPlanePt 0 (-1)) = xu ∧ Hp = hv ∧ Hm = hu) := by
    have hB := h.1.isCompact
    have hI : Icc (hv - 12 * ρ) (hv + 12 * ρ) ⊆ Icc (hv - 12 * ρ) (hu + 12 * ρ) :=
      Icc_subset_Icc_right (by linarith)
    rcases hne.lt_or_gt with hlt | hlt
    · obtain ⟨φ, η, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_exchangeChart hψ hB hlt hV hU
        (lo := hv - 12 * ρ) (hi := hv + 12 * ρ) fun q hq hqb hc n1 n2 hh =>
          hother q hq hqb (hc.trans hcc) n2 n1 (hI hh)
      exact ⟨φ, η, hv, hu, h1, h2, h3, h6, h7, h8, .inr ⟨h4, h5, rfl, rfl⟩⟩
    · obtain ⟨φ, η, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_exchangeChart hψ hB hlt hU hV
        (lo := hv - 12 * ρ) (hi := hv + 12 * ρ) fun q hq hqb hc n1 n2 hh =>
          hother q hq hqb hc n1 n2 (hI hh)
      exact ⟨φ, η, hu, hv, h1, h2, h3, h6, h7, h8, .inl ⟨h4, h5, rfl, rfl⟩⟩
  obtain ⟨gP, gN, hP, hN, hNp, hNm, hPp, hPm, hzero0, hboxN, hboxP, hdiff⟩ :=
    exists_pictures (b := hv) hφ hη hη' hρ hp hm hwin
  set f : ℝ → ℝ := fun t => hv + 4 * ρ * t
  -- the two pictures are tangles
  have hf0 : ∀ q ∈ Skein.bandSystemSet c a, q.1 ∈ (𝓡∂ 2).boundary F → q.1 ≠ xu → q.1 ≠ xv →
      gP q.1 = 0 ∧ gN q.1 = 0 := fun q hq hqb n1 n2 => by
    rcases hcase with ⟨e1, e2, -, -⟩ | ⟨e1, e2, -, -⟩
    · exact hzero0 q hq hqb (by rwa [e1]) (by rwa [e2])
    · exact hzero0 q hq hqb (by rwa [e1]) (by rwa [e2])
  have hT : ∀ γ : F → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ γ →
      (∀ q ∈ Skein.bandSystemSet c a, q.1 ∈ (𝓡∂ 2).boundary F → q.1 ≠ xu → q.1 ≠ xv →
        γ q.1 = 0) →
      (hu + γ xu = hv ∧ hv + γ xv = hv + 4 * ρ ∨ hu + γ xu = hv + 4 * ρ ∧ hv + γ xv = hv) →
      ∃ hγ : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (raised γ c) (raised γ a),
        (hu + γ xu = hv + 4 * ρ → Skein.StatedSkein.mk o R r
          (Skein.StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)) = Skein.StatedSkein.mk o R r
            (Skein.StatedTangle.ofParam hγ fun _ _ => (1 : ℤˣ))) ∧
        (hu + γ xu = hv → Skein.StatedSkein.mk o R r
            (Skein.StatedTangle.ofParam hγ fun _ _ => (1 : ℤˣ)) = 0) := by
    intro γ hγs hγ0 hval
    have hI1 : hu + γ xu ∈ Icc (hv - 12 * ρ + ρ) (hu + 12 * ρ - ρ) := by
      rcases hval with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> exact hmem _ (by linarith) (by linarith)
    have hI2 : hv + γ xv ∈ Icc (hv - 12 * ρ + ρ) (hu + 12 * ρ - ρ) := by
      rcases hval with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact hmem _ (by linarith) (by linarith)
    obtain ⟨hend, -⟩ := raised_order h hcc hbu hbv hother hγ0 hI1 hI2 (by
      rcases hval with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith)
    refine ⟨isTangleParam_raised h hγs hend, fun e => ?_, fun e => ?_⟩
    · have e' : hv + γ xv = hv := by
        rcases hval with ⟨e₁, -⟩ | ⟨-, e₂⟩
        · linarith
        · exact e₂
      have hord := h0 (g' := γ) hγ0 hI1 hI2 (fun _ => by linarith) (fun _ => by linarith)
      refine Eq.trans ?_ (Skein.StatedSkein.mk_eq_of_isotopic
        (isotopicB_raised h contMDiff_const hγs hid (isTangleParam_raised h hγs hend) hord _))
      congr 1
      exact Subtype.ext (by
        rw [Skein.StatedTangle.ofParam_val, Skein.StatedTangle.ofParam_val, raised_zero,
          raised_zero])
    · have e' : hv + γ xv = hv + 4 * ρ := by
        rcases hval with ⟨-, e₂⟩ | ⟨e₁, -⟩
        · exact e₂
        · linarith
      have hord := hg2 (g' := γ) hγ0 hI1 hI2 (fun _ => by linarith) (fun _ => by linarith)
      exact (Skein.StatedSkein.mk_eq_of_isotopic
        (isotopicB_raised h hg hγs hg' (isTangleParam_raised h hγs hend) hord _)).symm.trans
          (hzero hg')
  obtain ⟨hNt, hN1, hN2⟩ := hT gN hN (fun q hq hqb n1 n2 => (hf0 q hq hqb n1 n2).2) (by
    rcases hcase with ⟨e1, e2, rfl, rfl⟩ | ⟨e1, e2, rfl, rfl⟩ <;> rw [e1] at hNp <;> rw [e2] at hNm
    · exact .inr ⟨hNp, hNm⟩
    · exact .inl ⟨hNm, hNp⟩)
  obtain ⟨hPt, hP1, hP2⟩ := hT gP hP (fun q hq hqb n1 n2 => (hf0 q hq hqb n1 n2).1) (by
    rcases hcase with ⟨e1, e2, rfl, rfl⟩ | ⟨e1, e2, rfl, rfl⟩ <;> rw [e1] at hPp <;> rw [e2] at hPm
    · exact .inl ⟨hPp, hPm⟩
    · exact .inr ⟨hPm, hPp⟩)
  -- the height exchange
  have hd := isOrientedHalfDisc_of_isPositiveHalfPlaneChart hφ
  have hfh : Skein.IsHeightChange f := ⟨by fun_prop, fun t => by
    rw [show f = fun x => hv + 4 * ρ * id x from rfl,
      (((hasDerivAt_id t).const_mul (4 * ρ)).const_add hv).deriv]
    positivity⟩
  set box := Prod.map φ f '' Skein.standardHalfBall
  set T := Skein.StatedTangle.ofParam hNt fun _ _ => (1 : ℤˣ)
  set P := Skein.StatedTangle.ofParam hPt fun _ _ => (1 : ℤˣ)
  have hset : ∀ γ, Skein.bandSystemSet (raised γ c) (raised γ a) =
      {p | (p.1, p.2 - γ p.1) ∈ Skein.bandSystemSet c a} := fun γ =>
    Set.ext fun p => mem_bandSystemSet_raised
  have hTs : T.1.1 = _ := hset gN
  have hPs : P.1.1 = _ := hset gP
  set E : ℤˣ → Set (F × ℝ) := fun l => {p | p ∈ T.1.1 \ box ∧ p.1 ∈ (𝓡∂ 2).boundary F ∧ 1 = l}
  have hends : ∀ (X : Skein.StatedSurfaceTangle (𝓡∂ 2) F)
      (Q U V : Set (EuclideanHalfSpace 2 × ℝ)),
      X.1.1 \ box = T.1.1 \ box → X.1.1 ∩ box = Prod.map φ f '' (Q ∩ Skein.standardHalfBall) →
      (∀ l, X.1.2 l = {p | p ∈ X.1.1 ∧ p.1 ∈ (𝓡∂ 2).boundary F ∧ 1 = l}) →
      (∀ p, p ∈ Q ∩ Skein.standardHalfBall ∧ p.1.1 0 = 0 ↔ p ∈ U ∨ p ∈ V) →
      X.1.2 = Skein.addEnds E (Prod.map φ f '' U) (Prod.map φ f '' V) 1 1 := by
    intro X Q U V hout hin hX hQ
    funext l
    rw [hX l]
    ext p
    constructor
    · rintro ⟨hp', hpb, rfl⟩
      by_cases hbx : p ∈ box
      · obtain ⟨q, hq, rfl⟩ := (hin.subset ⟨hp', hbx⟩ : p ∈ Prod.map φ f '' _)
        rcases (hQ q).1 ⟨hq, (hd.2.2.2 q.1).1 hpb⟩ with h' | h'
        · exact .inl (.inr ⟨mem_image_of_mem _ h', rfl⟩)
        · exact .inr ⟨mem_image_of_mem _ h', rfl⟩
      · exact .inl (.inl ⟨hout.subset ⟨hp', hbx⟩, hpb, rfl⟩)
    · rintro ((⟨hp', hpb, rfl⟩ | ⟨⟨q, hq, rfl⟩, rfl⟩) | ⟨⟨q, hq, rfl⟩, rfl⟩)
      · exact ⟨(hout.superset hp').1, hpb, rfl⟩
      · obtain ⟨h1, h2⟩ := (hQ q).2 (.inl hq)
        exact ⟨(hin.superset (mem_image_of_mem _ h1)).1, (hd.2.2.2 q.1).2 h2, rfl⟩
      · obtain ⟨h1, h2⟩ := (hQ q).2 (.inr hq)
        exact ⟨(hin.superset (mem_image_of_mem _ h1)).1, (hd.2.2.2 q.1).2 h2, rfl⟩
  have hplus : ∀ {γ} (hγ : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (raised γ c)
      (raised γ a)) (l : ℤˣ), (Skein.StatedTangle.ofParam hγ fun _ _ => (1 : ℤˣ)).1.2 l =
      {p | p ∈ Skein.bandSystemSet (raised γ c) (raised γ a) ∧ p.1 ∈ (𝓡∂ 2).boundary F ∧ 1 = l} :=
    fun hγ l => congrFun (ends_ofParam_plus hγ) l
  have hTE : T.1.2 = Skein.addEnds E (Prod.map φ f '' Skein.turnEndUpper 1)
      (Prod.map φ f '' Skein.turnEndLower 1) 1 1 := by
    refine hends T Skein.endStrandsNeg _ _ rfl (by rw [hTs]; exact hboxN) (hplus hNt) fun p => ?_
    constructor
    · rintro ⟨⟨(⟨e, ht⟩ | ⟨e, ht⟩), -⟩, h00⟩
      · rw [h00, sub_zero, Real.smoothTransition.one_of_one_le le_rfl] at ht
        exact .inl ⟨h00, e, ht⟩
      · exact .inr ⟨h00, e, ht⟩
    · have hball : p.1.1 0 = 0 → |p.1.1 1| = 1 → -1 ≤ p.2 → p.2 ≤ 2 →
          p ∈ Skein.standardHalfBall := fun a b c d =>
        ⟨fun i => by fin_cases i <;> simp [a, b], by linarith, by linarith⟩
      rintro (⟨h00, e, ht⟩ | ⟨h00, e, ht⟩) <;> obtain ⟨ht1, ht2⟩ := abs_le.1 ht
      · exact ⟨⟨.inl ⟨e, by rwa [h00, sub_zero, Real.smoothTransition.one_of_one_le le_rfl]⟩,
          hball h00 (by simp [e]) (by linarith) (by linarith)⟩, h00⟩
      · exact ⟨⟨.inr ⟨e, ht⟩, hball h00 (by simp [e]) (by linarith) (by linarith)⟩, h00⟩
  have hPE : P.1.2 = Skein.addEnds E (Prod.map φ f '' Skein.upperEnd)
      (Prod.map φ f '' Skein.lowerEnd) 1 1 := by
    refine hends P Skein.endStrands _ _ (by rw [hPs, hTs]; exact hdiff)
      (by rw [hPs]; exact hboxP) (hplus hPt) fun p => ?_
    constructor
    · rintro ⟨⟨(⟨e, ht⟩ | ⟨e, ht⟩), -⟩, h00⟩
      · rw [h00, sub_zero, Real.smoothTransition.one_of_one_le le_rfl] at ht
        exact .inl ⟨h00, e, ht⟩
      · exact .inr ⟨h00, e, ht⟩
    · rintro (hq | hq)
      · exact ⟨⟨.inl ⟨hq.2.1, by
          rw [hq.1, sub_zero, Real.smoothTransition.one_of_one_le le_rfl]; exact hq.2.2⟩,
          Skein.upperEnd_subset_standardHalfBall hq⟩, hq.1⟩
      · exact ⟨⟨.inr hq.2, Skein.lowerEnd_subset_standardHalfBall hq⟩, hq.1⟩
  have hno : Skein.NoEndBetween (𝓡∂ 2) (T.1.1 \ box) (φ 0)
      (Prod.map φ f '' Skein.turnEndLower 1) (Prod.map φ f '' Skein.turnEndUpper 1) := by
    rintro p ⟨hp', hpbox⟩ hpb hpc _ ⟨q, ⟨-, -, hq⟩, rfl⟩ _ ⟨q', ⟨-, -, hq'⟩, rfl⟩ ⟨hl, hr⟩
    obtain ⟨hq1, hq2⟩ := abs_le.1 hq
    obtain ⟨hq1', hq2'⟩ := abs_le.1 hq'
    simp only [Prod.map_snd, f] at hl hr
    rw [hTs] at hp'
    have e0 : φ 0 = φ (halfPlanePt 0 0) :=
      congrArg φ (Skein.eq_halfPlanePt_zero (x := 0) rfl rfl)
    by_cases hn : p.1 = φ (halfPlanePt 0 1) ∨ p.1 = φ (halfPlanePt 0 (-1))
    · refine hpbox ?_
      rcases hn with e | e
      all_goals
        refine ⟨(_, (p.2 - hv) / (4 * ρ)), ⟨Skein.halfPlanePt_mem_standardHalfDisc
          (by norm_num) (by norm_num), ?_⟩, Prod.ext e.symm
          (by simp only [Prod.map_snd, f]; field_simp; ring)⟩
        rw [mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
        constructor <;> nlinarith
    · push Not at hn
      have h0' := hzero0 _ hp' hpb hn.1 hn.2
      have hp'' : p ∈ Skein.bandSystemSet c a := by
        have := hp'
        simp only [mem_ofPred_eq, h0'.2, sub_zero] at this
        exact this
      have hne' : p.1 ≠ xu ∧ p.1 ≠ xv := by
        rcases hcase with ⟨e1, e2, -, -⟩ | ⟨e1, e2, -, -⟩ <;> rw [e1, e2] at hn
        · exact hn
        · exact hn.symm
      refine hother p hp'' hpb ?_ hne'.1 hne'.2 ⟨by nlinarith, by nlinarith⟩
      rw [hpc, e0, connectedComponentIn_halfPlanePt hφ 0 1]
      rcases hcase with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1]
      exact hcc
  obtain ⟨P', hP'1, hP'2, hP'⟩ := Skein.StatedSkein.exists_endStrands_of_endStrandsNeg o R r hd
    hfh (T := T) (by rw [hTs]; exact hboxN) hno ⟨1, 1, hTE⟩
    fun l => Set.disjoint_left.2 fun x (hx : x ∈ E l) hx' => hx.1.2 hx'
  have hPeq : P' 1 1 = P := Subtype.ext (Prod.ext (by
      rw [hP'1, hTs, hPs, ← hdiff, ← hboxP, sdiff_union_inter])
    ((hP'2 1 1).trans hPE.symm))
  have hmain := (hP' T rfl).1 hTE
  rw [hPeq] at hmain
  rcases hcase with ⟨e1, e2, rfl, rfl⟩ | ⟨e1, e2, rfl, rfl⟩
  · rw [e1] at hNp hPp
    rw [hN1 hNp, hmain, hP2 hPp, smul_zero]
  · rw [e2] at hNm hPm
    rw [hP1 hPm]
    have hT0 := hN2 hNm
    rw [hmain] at hT0
    exact ((Units.isUnit (r ^ 2)⁻¹).smul_eq_zero).1 hT0

end Export

end
