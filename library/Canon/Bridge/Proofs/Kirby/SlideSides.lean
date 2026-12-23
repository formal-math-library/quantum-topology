/-
The two sides of a band, straight in a thin chart, with parameters adapted to them.
-/
import Canon.Bridge.Proofs.Kirby.BandArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.SideChart

/-!
# Two loops at the sides of a band in a thin chart

Let `C` be a band sum of loops `γ` and `β` along a band that misses a closed set `S`.  In a thin
chart of the band the loops run up the side `x = -1` and down the side `x = 1` on a quarter of
their periods and slightly longer, in parameters of their own, and are met by the cube of the
chart there only.  A parameter of `C` runs with those of `γ` and `β` outside two windows, inside
which `C` stays in the square.

## Main results

* `Kirby.BandCurves.exists_sides`: the chart and the parameters.
-/

noncomputable section

open Set Filter Function Canon
open scoped Topology ContDiff

namespace Kirby

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The sides of the band of a band sum `C` of `γ` and `β`, straight in a thin chart that avoids
`S`, with parameters adapted to them. -/
structure BandSides (γ β C : ℝ → EuclideanSpace ℝ (Fin 3))
    (b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (S : Set (EuclideanSpace ℝ (Fin 3))) where
  /-- The chart of the band. -/
  ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- The length of parameter by which the straight sides overshoot the band. -/
  δ : ℝ
  /-- The thickness of the box around the square. -/
  η : ℝ
  /-- The parameter of the first loop. -/
  ga : CircleReparam
  /-- The parameter of the second loop. -/
  gb : CircleReparam
  /-- The parameter of the sum. -/
  g : CircleReparam
  chart : IsBandChart ψ
  pos : ∀ q, 0 < (coordMatrix (fderiv ℝ ψ q)).det
  δ_pos : 0 < δ
  δ_le : δ ≤ 1 / 100
  η_pos : 0 < η
  η_le : η ≤ 16 * δ
  side_a : ∀ t ∈ Icc (-δ) (1 / 4 + δ), γ (ga.toFun t) = ψ !₂[-1, 16 * t - 2, 0]
  side_b : ∀ t ∈ Icc (-δ) (1 / 4 + δ), β (gb.toFun t) = ψ !₂[1, 2 - 16 * t, 0]
  box_a : ∀ t, ∀ q ∈ bandCube ∪ thinBandBox η, ψ q = γ (ga.toFun t) →
    q 0 = -1 ∧ q 2 = 0 ∧ ∃ n : ℤ, t + n ∈ Icc (-δ) (1 / 4 + δ) ∧ q 1 = 16 * (t + n) - 2
  box_b : ∀ t, ∀ q ∈ bandCube ∪ thinBandBox η, ψ q = β (gb.toFun t) →
    q 0 = 1 ∧ q 2 = 0 ∧ ∃ n : ℤ, t + n ∈ Icc (-δ) (1 / 4 + δ) ∧ q 1 = 2 - 16 * (t + n)
  box_spectators : Disjoint (ψ '' thinBandBox η) S
  cube_spectators : Disjoint (ψ '' bandCube) S
  square_mem : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → ψ !₂[x, y, 0] ∈ b '' Icc 0 1
  sum_left : ∀ t ∈ Icc (1 / 30 : ℝ) (13 / 30),
    C (g.toFun t) = γ (ga.toFun (15 / 8 * t + 3 / 16))
  sum_right : ∀ t ∈ Icc (16 / 30 : ℝ) (14 / 15),
    C (g.toFun t) = β (gb.toFun (15 / 8 * t - 3 / 4))
  sum_middle : ∀ t ∈ Icc (13 / 30 : ℝ) (16 / 30) ∪ Icc (14 / 15 : ℝ) (31 / 30),
    ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 2 ∧ C (g.toFun t) = ψ !₂[x, y, 0]

/-- A change of parameter shifted in time. -/
theorem exists_circleReparam_shift (θ : CircleReparam) (s : ℝ) :
    ∃ g : CircleReparam, ∀ t, g.toFun t = θ.toFun (t + s) :=
  ⟨⟨fun t => θ.toFun (t + s), θ.smooth.comp (contDiff_id.add contDiff_const),
    fun t => by rw [deriv_comp_add_const]; exact θ.deriv_pos _,
    fun t => by rw [show t + 1 + s = t + s + 1 by ring, θ.map_add_one]⟩, fun _ => rfl⟩

/-- A parameter that increases along a straight side and slightly beyond, over less than a
period, is the start of a change of parameter of the circle. -/
theorem exists_sideReparam {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) {c m δ : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 100) (hpos : ∀ y, 0 < m * deriv τ y)
    (hlt : τ (c + m * (1 / 4 + δ)) < τ (c + m * (-δ)) + 1) :
    ∃ g : CircleReparam, ∀ t ∈ Icc (-δ) (1 / 4 + δ), g.toFun t = τ (c + m * t) := by
  have hd : ∀ s, HasDerivAt (fun s => τ (c + m * (s - δ)))
      (deriv τ (c + m * (s - δ)) * (m * 1)) s := fun s =>
    HasDerivAt.comp (h₂ := τ) (h := fun s => c + m * (s - δ)) s
      (hτ.differentiable (by simp) _).hasDerivAt
      ((((hasDerivAt_id' s).sub_const δ).const_mul m).const_add c)
  obtain ⟨θ, hθ⟩ := CircleReparam.exists_eqOn (f := fun s => τ (c + m * (s - δ)))
    (hτ.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))))
    (fun s => by rw [(hd s).deriv, mul_one, mul_comm]; exact hpos _)
    (a := 1 / 4 + 2 * δ) (by linarith) (by linarith) (by ring_nf at hlt ⊢; linarith)
  obtain ⟨g, hg⟩ := exists_circleReparam_shift θ δ
  refine ⟨g, fun t ht => ?_⟩
  rw [hg, hθ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  simp only
  ring_nf

/-- Two positive increasing functions in succession over less than a period are the parts of a
change of parameter of the circle. -/
theorem exists_twoPieceReparam {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (dA : ∀ t, 0 < deriv A t) (dB : ∀ t, 0 < deriv B t) {a₀ a₁ b₀ b₁ : ℝ} (h₀ : a₀ < a₁)
    (h₁ : a₁ < b₀) (h₂ : b₀ < b₁) (h₃ : b₁ < a₀ + 1) (hAB : A a₁ < B b₀) (hlt : B b₁ < A a₀ + 1) :
    ∃ g : CircleReparam, EqOn g.toFun A (Icc a₀ a₁) ∧ EqOn g.toFun B (Icc b₀ b₁) := by
  obtain ⟨h, hh, hha, hhb, hhd⟩ := exists_increasing_germs (f := A) (g := B) h₁ isOpen_univ
    (mem_univ a₁) hA.contDiffOn isOpen_univ (mem_univ b₀) hB.contDiffOn (dA _) (dB _) hAB
  set k : ℝ → ℝ := fun t => if t ≤ b₀ then h t else B t
  have hk : ContDiff ℝ ∞ k := contDiff_ite_le hh hB hhb
  have hka : k =ᶠ[𝓝 a₁] A := by
    filter_upwards [hha, eventually_lt_nhds h₁] with t ht ht'
    simp only [k, if_pos ht'.le, ht]
  set F : ℝ → ℝ := fun t => if t ≤ a₁ then A t else k t
  have hF : ContDiff ℝ ∞ F := contDiff_ite_le hA hk hka.symm
  have hFd : ∀ t, 0 < deriv F t := by
    intro t
    rcases lt_or_ge t a₁ with ht | ht
    · rw [(show F =ᶠ[𝓝 t] A from by
        filter_upwards [eventually_lt_nhds ht] with s hs
        simp only [F, if_pos hs.le]).deriv_eq]
      exact dA t
    have e : F =ᶠ[𝓝 t] k := by
      rcases ht.eq_or_lt with rfl | ht'
      · filter_upwards [hka] with s hs
        simp only [F]
        split_ifs
        exacts [hs.symm, rfl]
      · filter_upwards [eventually_gt_nhds ht'] with s hs
        simp only [F, if_neg (not_le.2 hs)]
    rw [e.deriv_eq]
    rcases lt_or_ge t b₀ with htb | htb
    · rw [(show k =ᶠ[𝓝 t] h from by
        filter_upwards [eventually_lt_nhds htb] with s hs
        simp only [k, if_pos hs.le]).deriv_eq]
      exact hhd t ⟨ht, htb.le⟩
    · rw [(show k =ᶠ[𝓝 t] B from by
        rcases htb.eq_or_lt with rfl | htb'
        · filter_upwards [hhb] with s hs
          simp only [k]
          split_ifs
          exacts [hs, rfl]
        · filter_upwards [eventually_gt_nhds htb'] with s hs
          simp only [k, if_neg (not_le.2 hs)]).deriv_eq]
      exact dB t
  have hFA : ∀ t ≤ a₁, F t = A t := fun t ht => by simp only [F, if_pos ht]
  have hFB : ∀ t, b₀ ≤ t → F t = B t := fun t ht => by
    simp only [F, if_neg (not_le.2 (h₁.trans_le ht)), k]
    split_ifs with h'
    · rw [le_antisymm h' ht]; exact hhb.eq_of_nhds
    · rfl
  obtain ⟨θ, hθ⟩ := CircleReparam.exists_eqOn (f := fun s => F (s + a₀))
    (hF.comp (contDiff_id.add contDiff_const))
    (fun s => by rw [deriv_comp_add_const]; exact hFd _) (a := b₁ - a₀) (by linarith) (by linarith)
    (by simp only [sub_add_cancel, zero_add, hFA a₀ h₀.le, hFB b₁ h₂.le]; exact hlt)
  obtain ⟨g, hg⟩ := exists_circleReparam_shift θ (-a₀)
  have key : ∀ t ∈ Icc a₀ b₁, g.toFun t = F t := fun t ht => by
    rw [hg, hθ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    simp
  exact ⟨g, fun t ht => (key t ⟨ht.1, by linarith [ht.2]⟩).trans (hFA t ht.2),
    fun t ht => (key t ⟨by linarith [ht.1], ht.2⟩).trans (hFB t ht.1)⟩

/-- A point of a loop in a set that misses its arc `[τ Y, τ (-Y) + 1]` lies on the segment
`τ [-Y, Y]`. -/
theorem exists_segment_param {γ : ℝ → E3} (hγ : Periodic γ 1) {τ : ℝ → ℝ} {lo hi : ℝ}
    (hc : ContinuousOn τ (uIcc lo hi)) {C : Set E3}
    (hC : γ '' Icc (τ hi) (τ lo + 1) ⊆ C) {u : ℝ} (hu : γ u ∉ C) :
    ∃ y ∈ uIcc lo hi, ∃ n : ℤ, u + n = τ y := by
  obtain ⟨n, hn0, hn1⟩ : ∃ n : ℤ, τ lo ≤ u + n ∧ u + n < τ lo + 1 :=
    ⟨-⌊u - τ lo⌋, by push_cast; constructor <;>
      linarith [Int.floor_le (u - τ lo), Int.lt_floor_add_one (u - τ lo)]⟩
  rcases le_or_gt (τ hi) (u + n) with h | h
  · exact absurd (hC ⟨u + n, ⟨h, hn1.le⟩, by simpa using hγ.int_mul n u⟩) hu
  · obtain ⟨y, hy, e⟩ := intermediate_value_uIcc hc
      (show u + n ∈ uIcc (τ lo) (τ hi) from Set.mem_uIcc.2 (.inl ⟨hn0, h.le⟩))
    exact ⟨y, hy, n, e.symm⟩

/-- **The sides of a band.** -/
theorem BandCurves.exists_sides {γ β C : ℝ → E3} {b : ℝ × ℝ → E3} (hB : BandCurves γ β C b)
    {S : Set E3} (hS : IsClosed S) (hbS : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∉ S) :
    Nonempty (BandSides γ β C b S) := by
  obtain ⟨φ, τa, τb, ρa, ρb, hφ, hφpos, hsq, hsideγ, hsideβ, sτa, dτa, pa, la, sτb, dτb, pb, lb,
    sρa, dρa, eρa, sρb, dρb, eρb, hQp, hqP, hgap⟩ := hB.exists_arcs
  have ma : StrictMono τa := strictMono_of_deriv_pos dτa
  have mb : StrictAnti τb := strictAnti_of_deriv_neg dτb
  -- the bent chart
  have hline : ∀ a : ℝ, ContDiff ℝ ∞ fun y : ℝ => (!₂[a, y, 0] : E3) := fun a =>
    contDiff_euclidean.2 fun k => by
      fin_cases k
      exacts [contDiff_const, contDiff_id, contDiff_const]
  obtain ⟨G, κ, hκ, sG, iG, pG, flatG, sideG⟩ := exists_sideChart hφ
    (fun s y => if s then β (τb y) else γ (τa y))
    (fun s y => fderiv ℝ φ !₂[bandSideSign s, y, 0] (EuclideanSpace.single 2 1))
    (fun s => by
      cases s
      exacts [hB.left.smooth.comp sτa, hB.right.smooth.comp sτb])
    (fun s => ((hφ.smooth.fderiv_right (by norm_num)).comp (hline _)).clm_apply contDiff_const)
    (fun s y hy => by
      cases s <;> simp only [bandSideSign, Bool.false_eq_true, if_false, if_true]
      exacts [pa y hy, pb y hy])
    (fun s y _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩)
  set φ₁ : E3 → E3 := φ ∘ G
  have hφ₁p : ∀ q, 0 < (coordMatrix (fderiv ℝ φ₁ q)).det := fun q => by
    rw [fderiv_comp q (hφ.smooth.differentiable (by simp) _) (sG.differentiable (by simp) _),
      det_coordMatrix_comp]
    exact mul_pos (hφpos _) (pG _)
  have hφ₁ : IsBandChart φ₁ := ⟨hφ.smooth.comp sG, hφ.injective.comp iG,
    fun q => injective_of_det_coordMatrix_ne_zero (hφ₁p q).ne'⟩
  have hφ₁sq : ∀ x y : ℝ, |y| ≤ 2 → φ₁ !₂[x, y, 0] = φ !₂[x, y, 0] := fun x y hy => by
    show φ (G _) = _
    rw [(flatG !₂[x, y, 0] (by simpa using hy) (by simp)).1]
  -- the overshoot
  obtain ⟨δ, hδ, hδκ, hδ1, hla, hlb⟩ : ∃ δ : ℝ, 0 < δ ∧ 16 * δ ≤ κ ∧ δ ≤ 1 / 100 ∧
      τa (2 + 16 * δ) < τa (-2 - 16 * δ) + 1 ∧ τb (-2 - 16 * δ) < τb (2 + 16 * δ) + 1 := by
    have ea : ∀ᶠ d in 𝓝 (0 : ℝ), τa (2 + 16 * d) < τa (-2 - 16 * d) + 1 :=
      (sτa.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousAt
        |>.eventually_lt ((sτa.continuous.comp (continuous_const.sub (continuous_const.mul
          continuous_id))).add continuous_const).continuousAt (by simpa using la)
    have eb : ∀ᶠ d in 𝓝 (0 : ℝ), τb (-2 - 16 * d) < τb (2 + 16 * d) + 1 :=
      (sτb.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))).continuousAt
        |>.eventually_lt ((sτb.continuous.comp (continuous_const.add (continuous_const.mul
          continuous_id))).add continuous_const).continuousAt (by simpa using lb)
    obtain ⟨d, hd, h1, h2⟩ := (((ea.and eb).filter_mono nhdsWithin_le_nhds).and
      (Ioc_mem_nhdsGT (show (0 : ℝ) < min (κ / 16) (1 / 100) by positivity))).exists.imp
        fun d h => (⟨h.2, h.1⟩ : d ∈ Ioc 0 (min (κ / 16) (1 / 100)) ∧ _)
    exact ⟨d, hd.1, by linarith [hd.2.trans (min_le_left _ _)], hd.2.trans (min_le_right _ _),
      h1, h2⟩
  set Y : ℝ := 2 + 16 * δ
  have hY : -Y = -2 - 16 * δ := by simp only [Y]; ring
  have lineA : ∀ y ∈ Icc (-Y) Y, φ₁ !₂[-1, y, 0] = γ (τa y) := fun y hy => by
    have hy' : |y| ≤ 2 + κ := (abs_le.2 hy).trans (by simp only [Y]; linarith)
    simpa [φ₁, bandSideSign] using (sideG false y hy').1
  have lineB : ∀ y ∈ Icc (-Y) Y, φ₁ !₂[1, y, 0] = β (τb y) := fun y hy => by
    have hy' : |y| ≤ 2 + κ := (abs_le.2 hy).trans (by simp only [Y]; linarith)
    simpa [φ₁, bandSideSign] using (sideG true y hy').1
  -- what the thin chart avoids
  set Ca := γ '' Icc (τa Y) (τa (-Y) + 1)
  set Cb := β '' Icc (τb (-Y)) (τb Y + 1)
  have hCc : IsClosed (Ca ∪ Cb ∪ S) :=
    (((isCompact_Icc.image hB.left.smooth.continuous).isClosed).union
      ((isCompact_Icc.image hB.right.smooth.continuous).isClosed)).union hS
  have havoid : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → φ₁ !₂[x, y, 0] ∉ Ca ∪ Cb ∪ S := by
    intro x y hx hy
    rw [hφ₁sq x y hy]
    have hy' : y ∈ Icc (-2 : ℝ) 2 := abs_le.1 hy
    have hyY : y ∈ Ioo (-Y) Y := ⟨by simp only [Y]; linarith [hy'.1],
        by simp only [Y]; linarith [hy'.2]⟩
    rintro ((⟨u, hu, e⟩ | ⟨u, hu, e⟩) | h)
    · have hx' := hsideγ x y hx hy ⟨u, e⟩
      rw [hx', ← pa y hy'] at e
      obtain ⟨n, hn⟩ := hB.left.eq_imp _ _ e
      have h1 : (-1 : ℝ) < n := by linarith [hu.2, ma hyY.1]
      have h2 : (n : ℝ) < 0 := by linarith [hu.1, ma hyY.2]
      have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < 0 := by exact_mod_cast h2
      omega
    · have hx' := hsideβ x y hx hy ⟨u, e⟩
      rw [hx', ← pb y hy'] at e
      obtain ⟨n, hn⟩ := hB.right.eq_imp _ _ e
      have h1 : (-1 : ℝ) < n := by linarith [hu.2, mb hyY.2]
      have h2 : (n : ℝ) < 0 := by linarith [hu.1, mb hyY.1]
      have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < 0 := by exact_mod_cast h2
      omega
    · obtain ⟨p, hp, e⟩ := (hsq _).2 ⟨x, y, hx, hy, rfl⟩
      exact hbS p hp (e ▸ h)
  obtain ⟨ψ, η₀, hη₀, hψ, hψp, hψflat, -, hbox, hcube⟩ := exists_thinChart hφ₁ hφ₁p hCc havoid
  set η := min η₀ (16 * δ)
  have hη : 0 < η := lt_min hη₀ (by linarith)
  have hsub : thinBandBox η ⊆ thinBandBox η₀ := fun q hq =>
    ⟨hq.1, hq.2.1.trans (by linarith [min_le_left η₀ (16 * δ)]),
      hq.2.2.trans (min_le_left _ _)⟩
  have hCbox : ∀ q ∈ bandCube ∪ thinBandBox η, ψ q ∉ Ca ∪ Cb ∪ S := fun q hq h => by
    rcases hq with hq | hq
    · exact disjoint_left.1 hcube h ⟨q, hq, rfl⟩
    · exact disjoint_left.1 hbox h ⟨q, hsub hq, rfl⟩
  -- the parameters
  obtain ⟨ga, hga⟩ := exists_sideReparam (c := -2) (m := 16) sτa hδ.le hδ1
    (fun y => mul_pos (by norm_num) (dτa y))
    (by rw [show (-2 : ℝ) + 16 * (1 / 4 + δ) = Y by simp only [Y]; ring,
          show (-2 : ℝ) + 16 * -δ = -2 - 16 * δ by ring]
        exact hla)
  obtain ⟨gb, hgb⟩ := exists_sideReparam (c := 2) (m := -16) sτb hδ.le hδ1
    (fun y => mul_pos_of_neg_of_neg (by norm_num) (dτb y))
    (by rw [show (2 : ℝ) + -16 * (1 / 4 + δ) = -2 - 16 * δ by ring,
          show (2 : ℝ) + -16 * -δ = Y by simp only [Y]; ring]
        exact hlb)
  have hside : ∀ t ∈ Icc (-δ) (1 / 4 + δ), 16 * t - 2 ∈ Icc (-Y) Y ∧ 2 - 16 * t ∈ Icc (-Y) Y :=
    fun t ht => by
      simp only [Y, mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ht.1, ht.2]
  have ga0 : ga.toFun (1 / 4) = τa 2 ∧ ga.toFun 1 = τa (-2) + 1 := by
    constructor
    · rw [hga _ ⟨by linarith, by linarith⟩]; norm_num
    · have := ga.map_add_one 0
      rw [zero_add] at this
      rw [this, hga 0 ⟨by linarith, by linarith⟩]; norm_num
  have gb0 : gb.toFun (1 / 4) = τb (-2) ∧ gb.toFun 1 = τb 2 + 1 := by
    constructor
    · rw [hgb _ ⟨by linarith, by linarith⟩]; norm_num
    · have := gb.map_add_one 0
      rw [zero_add] at this
      rw [this, hgb 0 ⟨by linarith, by linarith⟩]; norm_num
  set A : ℝ → ℝ := fun t => ρa (ga.toFun (15 / 8 * t + 3 / 16))
  set B : ℝ → ℝ := fun t => ρb (gb.toFun (15 / 8 * t - 3 / 4))
  have dpos : ∀ {ρ : ℝ → ℝ} (θ : CircleReparam), ContDiff ℝ ∞ ρ → (∀ u, 0 < deriv ρ u) →
      ∀ c t : ℝ, 0 < deriv (fun t => ρ (θ.toFun (15 / 8 * t + c))) t := fun {ρ} θ hρ hd c t => by
    have h1 : HasDerivAt (fun t => θ.toFun (15 / 8 * t + c))
        (deriv θ.toFun (15 / 8 * t + c) * (15 / 8 * 1)) t :=
      HasDerivAt.comp (h₂ := θ.toFun) (h := fun t => 15 / 8 * t + c) t
        (θ.differentiable _).hasDerivAt (((hasDerivAt_id' t).const_mul (15 / 8)).add_const c)
    have h2 : HasDerivAt (fun t => ρ (θ.toFun (15 / 8 * t + c)))
        (deriv ρ (θ.toFun (15 / 8 * t + c)) * (deriv θ.toFun (15 / 8 * t + c) * (15 / 8 * 1))) t :=
      HasDerivAt.comp (h₂ := ρ) (h := fun t => θ.toFun (15 / 8 * t + c)) t
        (hρ.differentiable (by simp) _).hasDerivAt h1
    rw [h2.deriv]
    exact mul_pos (hd _) (mul_pos (θ.deriv_pos _) (by norm_num))
  obtain ⟨g, hgA, hgB⟩ := exists_twoPieceReparam (A := A) (B := B)
    (sρa.comp (ga.smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const)))
    (sρb.comp (gb.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
    (dpos ga sρa dρa (3 / 16))
    (by simpa only [B, sub_eq_add_neg] using dpos gb sρb dρb (-(3 / 4)))
    (a₀ := 1 / 30) (a₁ := 13 / 30) (b₀ := 16 / 30) (b₁ := 14 / 15) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by simp only [A, B]; norm_num [ga0, gb0]; exact hQp)
    (by simp only [A, B]; norm_num [ga0, gb0]; exact hqP)
  refine ⟨{
    ψ := ψ, δ := δ, η := η, ga := ga, gb := gb, g := g, chart := hψ, pos := hψp, δ_pos := hδ
    δ_le := hδ1, η_pos := hη, η_le := min_le_right _ _
    side_a := fun t ht => ?_, side_b := fun t ht => ?_, box_a := fun t q hq e => ?_
    box_b := fun t q hq e => ?_, box_spectators := ?_, cube_spectators := ?_
    square_mem := fun x y hx hy => ?_, sum_left := fun t ht => ?_, sum_right := fun t ht => ?_
    sum_middle := fun t ht => ?_ }⟩
  · rw [hψflat _ _ (by norm_num), lineA _ (hside t ht).1, hga t ht]
    ring_nf
  · rw [hψflat _ _ (by norm_num), lineB _ (hside t ht).2, hgb t ht]
    ring_nf
  · obtain ⟨y, hy, n, hn⟩ := exists_segment_param hB.left.periodic (lo := -Y) (hi := Y)
      sτa.continuous.continuousOn
      ((subset_union_left.trans subset_union_left : Ca ⊆ Ca ∪ Cb ∪ S)) (e ▸ hCbox q hq)
    rw [uIcc_of_le (by simp only [Y]; linarith)] at hy
    have hw : (y + 2) / 16 ∈ Icc (-δ) (1 / 4 + δ) := by
      simp only [Y] at hy
      constructor <;> linarith [hy.1, hy.2]
    have hgy : ga.toFun ((y + 2) / 16) = τa y := by rw [hga _ hw]; ring_nf
    have hq' : q = !₂[-1, y, 0] := hψ.injective (by
      rw [e, hψflat _ _ (by norm_num), lineA y hy, ← hn]
      simpa using (hB.left.periodic.int_mul n _).symm)
    have ht : t + n = (y + 2) / 16 := ga.strictMono.injective (by rw [ga.map_add_int, hgy, hn])
    refine ⟨by simp [hq'], by simp [hq'], n, ht ▸ hw, ?_⟩
    rw [ht, hq']
    simp
    ring
  · obtain ⟨y, hy, n, hn⟩ := exists_segment_param hB.right.periodic (lo := Y) (hi := -Y)
      sτb.continuous.continuousOn
      ((subset_union_right.trans subset_union_left : Cb ⊆ Ca ∪ Cb ∪ S)) (e ▸ hCbox q hq)
    rw [uIcc_of_ge (by simp only [Y]; linarith)] at hy
    have hw : (2 - y) / 16 ∈ Icc (-δ) (1 / 4 + δ) := by
      simp only [Y] at hy
      constructor <;> linarith [hy.1, hy.2]
    have hgy : gb.toFun ((2 - y) / 16) = τb y := by rw [hgb _ hw]; ring_nf
    have hq' : q = !₂[1, y, 0] := hψ.injective (by
      rw [e, hψflat _ _ (by norm_num), lineB y hy, ← hn]
      simpa using (hB.right.periodic.int_mul n _).symm)
    have ht : t + n = (2 - y) / 16 := gb.strictMono.injective (by rw [gb.map_add_int, hgy, hn])
    refine ⟨by simp [hq'], by simp [hq'], n, ht ▸ hw, ?_⟩
    rw [ht, hq']
    simp
    ring
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ h
    exact hCbox q (.inr hq) (.inr h)
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ h
    exact hCbox q (.inl hq) (.inr h)
  · rw [hψflat x y hx, hφ₁sq x y hy]
    exact (hsq _).2 ⟨x, y, hx, hy, rfl⟩
  · rw [hgA ht]
    refine eρa _ ⟨?_, ?_⟩
    · rw [← ga0.1]; exact ga.strictMono.monotone (by linarith [ht.1])
    · rw [← ga0.2]; exact ga.strictMono.monotone (by linarith [ht.2])
  · rw [hgB ht]
    refine eρb _ ⟨?_, ?_⟩
    · rw [← gb0.1]; exact gb.strictMono.monotone (by linarith [ht.1])
    · rw [← gb0.2]; exact gb.strictMono.monotone (by linarith [ht.2])
  · have m := g.strictMono.monotone
    have e₁ : g.toFun (13 / 30) = ρa (τa (-2) + 1) := by
      rw [hgA ⟨by norm_num, le_rfl⟩]; simp only [A]; norm_num [ga0]
    have e₂ : g.toFun (16 / 30) = ρb (τb (-2)) := by
      rw [hgB ⟨le_rfl, by norm_num⟩]; simp only [B]; norm_num [gb0]
    have e₃ : g.toFun (14 / 15) = ρb (τb 2 + 1) := by
      rw [hgB ⟨by norm_num, le_rfl⟩]; simp only [B]; norm_num [gb0]
    have e₄ : g.toFun (31 / 30) = ρa (τa 2) + 1 := by
      rw [show (31 / 30 : ℝ) = 1 / 30 + 1 by norm_num, g.map_add_one, hgA ⟨le_rfl, by norm_num⟩]
      simp only [A]; norm_num [ga0]
    obtain ⟨x, y, hx, hy, e⟩ := (hsq _).1 (hgap (g.toFun t) (by
      rcases ht with ht | ht
      · exact .inl ⟨e₁ ▸ m ht.1, e₂ ▸ m ht.2⟩
      · exact .inr ⟨e₃ ▸ m ht.1, e₄ ▸ m ht.2⟩))
    exact ⟨x, y, hx, hy, by rw [hψflat x y hx, hφ₁sq x y hy, e]⟩

end Kirby
