/-
Lemmas only: closed curves near a node.
-/
import Canon.Lemmas.BareCurves.DoublePoints
import Canon.Lemmas.BareCurves.NodeBoxes

/-!
# Closed curves near a node

Two strands of closed curves in three-space meet at a node, and a family of curves smooths it along
a hyperbola.  Another family follows these curves away from the node, but near it the strands pass
each other, on one side or the other.  It starts with the same curves, and its framed points are
those of a crossing.

## Main definitions

* `BareCurves.IsNodeFamily`: curves with two windows, in which they run on a hyperbola.
* `BareCurves.nodeCurve`: the curves that cross at the node.

## Main results

* `BareCurves.IsNodeFamily.isLinkFamily`: these curves are a family of closed curves.
* `BareCurves.IsNodeFamily.iUnion_framedPointsOn`: their framed points.
* `BareCurves.IsNodeFamily.iUnion_framedPointsOn_curve`: the framed points of the curves on the
  hyperbola.
* `BareCurves.IsNodeFamily.eventually_notMem`: away from the node the curves miss a small cube.

This file contains definitions for lemmas only.
-/

open Filter Function Homfly Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {ρ δ σ r : ℝ} {Θ V : ℝ × R3 → R3} {Y : ℝ → Fin n → ℝ → R3}
  {A B : Fin n → Set ℝ} {x y : Fin n → ℝ → ℝ}

/-- The parameters `A j` of closed curves form a window with the coordinate `x`, which runs through
`(-ρ, ρ)`. -/
structure IsWindow (ρ : ℝ) (A : Fin n → Set ℝ) (x : Fin n → ℝ → ℝ) : Prop where
  isOpen : ∀ j, IsOpen (A j)
  isClosed : ∀ j, ∀ R < ρ, IsClosed {s ∈ A j | |x j s| ≤ R}
  add_one : ∀ j s, (s + 1 ∈ A j ↔ s ∈ A j) ∧ x j (s + 1) = x j s
  contDiffAt : ∀ j, ∀ s ∈ A j, ContDiffAt ℝ ∞ (x j) s
  deriv_pos : ∀ j, ∀ s ∈ A j, 0 < deriv (x j) s
  abs_lt : ∀ j, ∀ s ∈ A j, |x j s| < ρ
  exists_eq : ∀ a, |a| < ρ → ∃ j, ∃ s ∈ A j, x j s = a

/-- The closed curves `Y r` have two windows, in which they run on the hyperbola `x * y = -r` in the
coordinates `Θ r`. -/
structure IsNodeFamily (ρ : ℝ) (Θ V : ℝ × R3 → R3) (Y : ℝ → Fin n → ℝ → R3) (A B : Fin n → Set ℝ)
    (x y : Fin n → ℝ → ℝ) : Prop where
  left : IsWindow ρ A x
  right : IsWindow ρ B y
  disjoint : ∀ j, Disjoint (A j) (B j)
  periodic : ∀ r j, Periodic (Y r j) 1
  eq_left : ∀ r, |r| < ρ ^ 2 → ∀ j, ∀ s ∈ A j, |r| ≤ ρ * |x j s| →
    Y r j s = Θ (r, !₂[x j s, -r / x j s, 0])
  eq_right : ∀ r, |r| < ρ ^ 2 → ∀ j, ∀ s ∈ B j, |r| ≤ ρ * |y j s| →
    Y r j s = Θ (r, !₂[-r / y j s, y j s, 0])
  contDiffAt : ∀ j s, (s ∈ A j → x j s ≠ 0) → (s ∈ B j → y j s ≠ 0) →
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Y q.1 j q.2) (0, s)
  contDiffAt_curve : ∀ ε > 0, ∀ᶠ r in 𝓝 0, 0 ≤ r → ∀ j s, (s ∈ A j → ε ≤ |x j s|) →
    (s ∈ B j → ε ≤ |y j s|) → ContDiffAt ℝ ∞ (Y r j) s
  contDiffAt_coord : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ Θ q
  contDiffAt_field : ∀ j s, ∀ᶠ q in 𝓝 (0, Y 0 j s), ContDiffAt ℝ ∞ V q
  coord_eq : ∀ r p, Θ (r, p) = Θ (r, !₂[p 0, p 1, 0]) + p 2 • V (r, Θ (r, !₂[p 0, p 1, 0]))

/-- The curves that cross at the node: near it, they leave the hyperbola and pass each other. -/
def nodeCurve (δ σ : ℝ) (Θ : ℝ × R3 → R3) (Y : ℝ → Fin n → ℝ → R3) (A B : Fin n → Set ℝ)
    (x y : Fin n → ℝ → ℝ) (r : ℝ) (j : Fin n) (s : ℝ) : R3 := by
  classical
  exact if s ∈ A j ∧ |x j s| < 8 * δ then
      Θ (r, δ • firstStrand (r / δ ^ 2) (σ * r) (x j s / δ))
    else if s ∈ B j ∧ |y j s| < 8 * δ then
      Θ (r, δ • secondStrand (r / δ ^ 2) (-(σ * r)) (y j s / δ))
    else Y r j s

/-- In the first window. -/
theorem IsNodeFamily.eventually_left (h : IsNodeFamily ρ Θ V Y A B x y) {j : Fin n} {s : ℝ}
    (hs : s ∈ A j) (hx : |x j s| < 8 * δ) : ∀ᶠ s' in 𝓝 s, (s' ∈ A j ∧ |x j s'| < 8 * δ) ∧
      ∀ σ r, nodeCurve δ σ Θ Y A B x y r j s' =
        Θ (r, δ • firstStrand (r / δ ^ 2) (σ * r) (x j s' / δ)) := by
  filter_upwards [(h.left.isOpen j).mem_nhds hs,
    (h.left.contDiffAt j s hs).continuousAt.abs.eventually_lt continuousAt_const hx] with s' h1 h2
  exact ⟨⟨h1, h2⟩, fun σ r => if_pos ⟨h1, h2⟩⟩

/-- In the second window. -/
theorem IsNodeFamily.eventually_right (h : IsNodeFamily ρ Θ V Y A B x y) {j : Fin n} {s : ℝ}
    (hs : s ∈ B j) (hy : |y j s| < 8 * δ) : ∀ᶠ s' in 𝓝 s, (s' ∈ B j ∧ |y j s'| < 8 * δ) ∧
      ∀ σ r, nodeCurve δ σ Θ Y A B x y r j s' =
        Θ (r, δ • secondStrand (r / δ ^ 2) (-(σ * r)) (y j s' / δ)) := by
  filter_upwards [(h.right.isOpen j).mem_nhds hs,
    (h.right.contDiffAt j s hs).continuousAt.abs.eventually_lt continuousAt_const hy] with s' h1 h2
  exact ⟨⟨h1, h2⟩, fun σ r => (if_neg fun h3 => disjoint_left.1 (h.disjoint j) h3.1 h1).trans
    (if_pos ⟨h1, h2⟩)⟩

/-- Away from the node. -/
theorem IsNodeFamily.eventually_off (h : IsNodeFamily ρ Θ V Y A B x y) (hδ : 0 < δ)
    (hδρ : 8 * δ ≤ ρ) {j : Fin n} {s : ℝ} (hx : s ∈ A j → 3 / 4 * δ < |x j s|)
    (hy : s ∈ B j → 3 / 4 * δ < |y j s|) : ∀ᶠ s' in 𝓝 s, ∀ σ r, |r| ≤ δ ^ 2 →
      nodeCurve δ σ Θ Y A B x y r j s' = Y r j s' := by
  have h1 : 3 / 4 * δ < ρ := by linarith
  filter_upwards [(h.left.isClosed j _ h1).isOpen_compl.mem_nhds fun h2 => (hx h2.1).not_ge h2.2,
    (h.right.isClosed j _ h1).isOpen_compl.mem_nhds fun h2 => (hy h2.1).not_ge h2.2]
    with s' h2 h3 σ r hr
  have hr1 : |r| < ρ ^ 2 := by nlinarith
  have hdiv : ∀ a : ℝ, 3 / 4 * δ < |a| → 3 / 4 ≤ |a / δ| := fun a ha => by
    rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ]
    exact ha.le
  have hsc : ∀ a : ℝ, δ * (-(r / δ ^ 2) / (a / δ)) = -r / a := fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · field_simp
  rw [nodeCurve]
  split_ifs with h4 h5
  · have h6 : 3 / 4 * δ < |x j s'| := not_le.1 fun h6 => h2 ⟨h4.1, h6⟩
    rw [h.eq_left r hr1 j s' h4.1 (by nlinarith), firstStrand_of_le_abs (hdiv _ h6)]
    congr 2
    ext k
    fin_cases k
    · exact mul_div_cancel₀ _ hδ.ne'
    · exact hsc _
    · exact mul_zero δ
  · have h6 : 3 / 4 * δ < |y j s'| := not_le.1 fun h6 => h3 ⟨h5.1, h6⟩
    rw [h.eq_right r hr1 j s' h5.1 (by nlinarith), secondStrand_of_le_abs (hdiv _ h6)]
    congr 2
    ext k
    fin_cases k
    · exact hsc _
    · exact mul_div_cancel₀ _ hδ.ne'
    · exact mul_zero δ
  · rfl

/-- The strands stay in the cube. -/
theorem firstStrand_mem {r h a : ℝ} (hr : |r| ≤ 1) (hh : |h| < 8) (ha : |a| < 8) :
    firstStrand r h a ∈ nodeCube ∧ secondStrand r h a ∈ nodeCube := by
  have h0 : 0 ≤ nodeCut a := Real.smoothTransition.nonneg _
  have h0' : nodeCut a ≤ 1 := Real.smoothTransition.le_one _
  have h1 : |-r * (1 - nodeCut a) / a| < 8 := by
    rcases le_total |a| (1 / 2) with h2 | h2
    · simp [nodeCut_of_abs_le h2]
    · have h3 : |1 - nodeCut a| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      rw [abs_div, abs_mul, abs_neg, div_lt_iff₀ (by linarith)]
      nlinarith [abs_nonneg r, abs_nonneg (1 - nodeCut a)]
  have h2 : |h * nodeCut a| < 8 := by
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith [abs_nonneg h]
  constructor <;> intro k <;> fin_cases k
  exacts [ha, h1, h2, h1, ha, h2]

/-- In the windows the curves are smooth. -/
theorem IsNodeFamily.contDiffAt_window (h : IsNodeFamily ρ Θ V Y A B x y) (hδ : 0 < δ)
    (hΘ : ∀ r p, |r| ≤ δ ^ 2 → p ∈ nodeCube → ContDiffAt ℝ ∞ Θ (r, δ • p)) (hr : |r| ≤ δ ^ 2)
    (hσ : |σ * r| < 8) {j : Fin n} {s : ℝ}
    (hs : (s ∈ A j ∧ |x j s| < 8 * δ) ∨ s ∈ B j ∧ |y j s| < 8 * δ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => nodeCurve δ σ Θ Y A B x y q.1 j q.2) (r, s) := by
  have hr' : |r / δ ^ 2| ≤ 1 := by
    rwa [abs_div, abs_of_pos (pow_pos hδ 2), div_le_one (pow_pos hδ 2)]
  have hd : ∀ a : ℝ, |a| < 8 * δ → |a / δ| < 8 := fun a ha => by
    rwa [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]
  have h0 : ∀ {g : ℝ → ℝ}, ContDiffAt ℝ ∞ g s → ∀ σ : ℝ, ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ => (q.1 / δ ^ 2, σ * q.1, g q.2 / δ)) (r, s) := fun {g} hg σ =>
    (contDiffAt_fst.div_const _).prodMk ((contDiffAt_const.mul contDiffAt_fst).prodMk
      ((ContDiffAt.comp (r, s) hg contDiffAt_snd).div_const _))
  rcases hs with ⟨hs, hx⟩ | ⟨hs, hx⟩
  · have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
        Θ (q.1, δ • firstStrand (q.1 / δ ^ 2) (σ * q.1) (x j q.2 / δ))) (r, s) :=
      ContDiffAt.comp (r, s) (hΘ r _ hr (firstStrand_mem hr' hσ (hd _ hx)).1)
        (contDiffAt_fst.prodMk ((contDiff_firstStrand.contDiffAt.comp (r, s)
          (h0 (h.left.contDiffAt j s hs) σ)).const_smul δ))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (r, s)).eventually (h.eventually_left hs hx)] with q hq
    exact hq.2 σ q.1
  · have hσ' : |(-σ) * r| < 8 := by rwa [neg_mul, abs_neg]
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
        Θ (q.1, δ • secondStrand (q.1 / δ ^ 2) ((-σ) * q.1) (y j q.2 / δ))) (r, s) :=
      ContDiffAt.comp (r, s) (hΘ r _ hr (firstStrand_mem hr' hσ' (hd _ hx)).2)
        (contDiffAt_fst.prodMk ((contDiff_secondStrand.contDiffAt.comp (r, s)
          (h0 (h.right.contDiffAt j s hs) (-σ))).const_smul δ))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (r, s)).eventually (h.eventually_right hs hx)] with q hq
    rw [hq.2 σ q.1, neg_mul]

/-- At the time zero nothing is changed. -/
theorem IsNodeFamily.nodeCurve_zero (h : IsNodeFamily ρ Θ V Y A B x y) (hδ : 0 < δ)
    (hρ : 0 < ρ) (σ : ℝ) : nodeCurve δ σ Θ Y A B x y 0 = Y 0 := by
  have h0 : |(0 : ℝ)| < ρ ^ 2 := by
    rw [abs_zero]
    positivity
  funext j s
  rw [nodeCurve]
  split_ifs with h1 h2
  · rw [h.eq_left 0 h0 j s h1.1 (by rw [abs_zero]; positivity)]
    congr 2
    ext k
    fin_cases k
    · exact mul_div_cancel₀ _ hδ.ne'
    · simp [firstStrand]
    · simp [firstStrand]
  · rw [h.eq_right 0 h0 j s h2.1 (by rw [abs_zero]; positivity)]
    congr 2
    ext k
    fin_cases k
    · simp [secondStrand]
    · exact mul_div_cancel₀ _ hδ.ne'
    · simp [secondStrand]
  · rfl

/-- The curves are closed. -/
theorem IsNodeFamily.periodic_nodeCurve (h : IsNodeFamily ρ Θ V Y A B x y) (r : ℝ) (j : Fin n) :
    Periodic (nodeCurve δ σ Θ Y A B x y r j) 1 := fun s => by
  obtain ⟨h1, h2⟩ := h.left.add_one j s
  obtain ⟨h3, h4⟩ := h.right.add_one j s
  rw [nodeCurve, nodeCurve, h2, h4, h.periodic r j s]
  classical
  exact if_congr (and_congr_left' h1) rfl (if_congr (and_congr_left' h3) rfl rfl)

/-- **The curves that cross at the node** are a family of closed curves. -/
theorem IsNodeFamily.isLinkFamily (h : IsNodeFamily ρ Θ V Y A B x y) (hδ : 0 < δ)
    (hδρ : 8 * δ ≤ ρ)
    (hΘ : ∀ r p, |r| ≤ δ ^ 2 → p ∈ nodeCube → ContDiffAt ℝ ∞ Θ (r, δ • p)) (σ : ℝ) :
    IsLinkFamily (Ici 0) (nodeCurve δ σ Θ Y A B x y)
      fun r j s => V (r, nodeCurve δ 0 Θ Y A B x y r j s) := by
  have hρ : 0 < ρ := by linarith
  have hr0 : ∀ σ : ℝ, ∀ᶠ r in 𝓝 (0 : ℝ), |r| ≤ δ ^ 2 ∧ |σ * r| < 8 := fun σ => by
    have h1 : ContinuousAt (fun r : ℝ => |σ * r|) 0 := by fun_prop
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (pow_pos hδ 2),
      h1.eventually_lt continuousAt_const (show |σ * 0| < 8 by simp)] with r h2 h3
    exact ⟨by simpa using h2, h3⟩
  have hoff : ∀ j s, ¬ ((s ∈ A j ∧ |x j s| < 8 * δ) ∨ s ∈ B j ∧ |y j s| < 8 * δ) →
      (s ∈ A j → 8 * δ ≤ |x j s|) ∧ (s ∈ B j → 8 * δ ≤ |y j s|) := fun j s hs =>
    ⟨fun h1 => not_lt.1 fun h2 => hs (.inl ⟨h1, h2⟩),
      fun h1 => not_lt.1 fun h2 => hs (.inr ⟨h1, h2⟩)⟩
  have h1 : ∀ σ j s, ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => nodeCurve δ σ Θ Y A B x y q.1 j q.2) (0, s) := fun σ j s => by
    by_cases hs : (s ∈ A j ∧ |x j s| < 8 * δ) ∨ s ∈ B j ∧ |y j s| < 8 * δ
    · exact (h.contDiffAt_window hδ hΘ (hr0 σ).self_of_nhds.1 (hr0 σ).self_of_nhds.2 hs).of_le
        (by simp)
    · obtain ⟨h2, h3⟩ := hoff j s hs
      refine (h.contDiffAt j s (fun h4 => abs_pos.1 (by linarith [h2 h4]))
        fun h4 => abs_pos.1 (by linarith [h3 h4])).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst.tendsto ((0 : ℝ), s)).eventually (hr0 σ),
        (continuous_snd.tendsto ((0 : ℝ), s)).eventually (h.eventually_off hδ hδρ
          (fun h4 => by linarith [h2 h4]) fun h4 => by linarith [h3 h4])] with q h4 h5
      exact h5 σ q.1 h4.1
  have h2 : ∀ j s, ∀ᶠ q in 𝓝 ((0 : ℝ), s), ContinuousAt
      (fun q : ℝ × ℝ => nodeCurve δ 0 Θ Y A B x y q.1 j q.2) q ∧
        ContDiffAt ℝ ∞ V (q.1, nodeCurve δ 0 Θ Y A B x y q.1 j q.2) := fun j s => by
    have h3 : ContinuousAt (fun q : ℝ × ℝ => (q.1, nodeCurve δ 0 Θ Y A B x y q.1 j q.2)) (0, s) :=
      continuousAt_fst.prodMk (h1 0 j s).continuousAt
    refine (((h1 0 j s).eventually (by simp)).mono fun q hq => hq.continuousAt).and
      (h3.eventually ?_)
    show ∀ᶠ q in 𝓝 ((0 : ℝ), nodeCurve δ 0 Θ Y A B x y 0 j s), ContDiffAt ℝ ∞ V q
    rw [h.nodeCurve_zero hδ hρ 0]
    exact h.contDiffAt_field j s
  have h3 : ∀ᶠ r in 𝓝 0, ∀ j s, ContDiffAt ℝ ∞ V (r, nodeCurve δ 0 Θ Y A B x y r j s) := by
    have h4 : ∀ᶠ r in 𝓝 0, ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ ∞ V (r, nodeCurve δ 0 Θ Y A B x y r j s) :=
      eventually_all.2 fun j => isCompact_Icc.eventually_forall_of_forall_eventually fun s _ =>
        (h2 j s).mono fun q hq => hq.2
    filter_upwards [h4] with r h4 j s
    have h5 := (h.periodic_nodeCurve (δ := δ) (σ := 0) r j).int_mul ⌊s⌋ (Int.fract s)
    rw [mul_one, Int.fract_add_floor] at h5
    rw [h5]
    exact h4 j _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have h4 : ∀ σ, ∀ᶠ r in 𝓝 0, 0 ≤ r → ∀ j,
      ContDiff ℝ ∞ (nodeCurve δ σ Θ Y A B x y r j) := fun σ => by
    filter_upwards [h.contDiffAt_curve (8 * δ) (by linarith), hr0 σ] with r h5 h6 hr j
    refine contDiff_iff_contDiffAt.2 fun s => ?_
    by_cases hs : (s ∈ A j ∧ |x j s| < 8 * δ) ∨ s ∈ B j ∧ |y j s| < 8 * δ
    · exact ContDiffAt.comp (g := fun q : ℝ × ℝ => nodeCurve δ σ Θ Y A B x y q.1 j q.2)
        (f := fun s => (r, s)) s (h.contDiffAt_window hδ hΘ h6.1 h6.2 hs)
        (contDiffAt_const.prodMk contDiffAt_id)
    · obtain ⟨h8, h9⟩ := hoff j s hs
      exact (h5 hr j s h8 h9).congr_of_eventuallyEq ((h.eventually_off hδ hδρ
        (fun h4 => by linarith [h8 h4]) fun h4 => by linarith [h9 h4]).mono
          fun s' hs' => hs' σ r h6.1)
  refine ⟨h1 σ, fun j s => (h2 j s).mono fun q hq => ?_, ?_, ?_⟩
  · exact ContinuousAt.comp (f := fun q : ℝ × ℝ => (q.1, nodeCurve δ 0 Θ Y A B x y q.1 j q.2))
      hq.2.continuousAt (continuousAt_fst.prodMk hq.1)
  · filter_upwards [h4 σ, h4 0, h3] with r h5 h6 h7 hr j
    exact ⟨h5 hr j, contDiff_iff_contDiffAt.2 fun s => ContDiffAt.comp s (h7 j s)
      (contDiffAt_const.prodMk (h6 hr j).contDiffAt)⟩
  · exact Eventually.of_forall fun r _ j => ⟨h.periodic_nodeCurve r j, fun s => by
      simp only [h.periodic_nodeCurve (δ := δ) (σ := 0) r j s]⟩

/-! ### Framed points -/

/-- The framed points of a curve lie over its points. -/
theorem mem_framedPointsOn_iff {γ f : ℝ → R3} {S : Set ℝ} {q : R3 × R3 × R3} :
    q ∈ framedPointsOn γ f S ↔ ∃ s ∈ S, q ∈ framedPointsOn γ f {s} :=
  ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, s, rfl, h⟩, fun ⟨_, hs, s, hs', h⟩ => ⟨s, hs' ▸ hs, h⟩⟩

/-- The framed points do not depend on the parameter of a curve. -/
theorem framedPointsOn_singleton_eq {G f P Q : ℝ → R3} {g : ℝ → ℝ} {s c : ℝ}
    (hG : G =ᶠ[𝓝 s] P ∘ g) (hP : DifferentiableAt ℝ P (g s)) (hg : DifferentiableAt ℝ g s)
    (hg' : 0 < deriv g s) (hc : 0 < c) (hf : f s = c • Q (g s)) :
    framedPointsOn G f {s} = framedPointsOn P Q {g s} := by
  have hd : deriv G s = deriv g s • deriv P (g s) :=
    hG.deriv_eq.trans (hP.hasDerivAt.scomp s hg.hasDerivAt).deriv
  have h0 : G s = P (g s) := hG.eq_of_nhds
  ext q
  constructor
  · rintro ⟨t, rfl, a, e, b, ha, he, rfl⟩
    exact ⟨_, rfl, a * deriv g t, e * c, b * deriv g t, mul_pos ha hg', mul_pos he hc, by
      rw [hd, hf, h0]
      simp only [smul_smul]⟩
  · rintro ⟨_, rfl, a, e, b, ha, he, rfl⟩
    exact ⟨_, rfl, a / deriv g s, e / c, b / deriv g s, div_pos ha hg', div_pos he hc, by
      rw [hd, hf, h0]
      simp only [smul_smul, div_mul_cancel₀ _ hg'.ne', div_mul_cancel₀ _ hc.ne']⟩

/-- The framed points of the image of a curve. -/
theorem image_framedPointsOn_singleton {h : R3 → R3} {γ f : ℝ → R3} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) (hh : DifferentiableAt ℝ h (γ s)) :
    pushPoints h '' framedPointsOn γ f {s} =
      framedPointsOn (h ∘ γ) (fun s => fderiv ℝ h (γ s) (f s)) {s} := by
  have hd : deriv (h ∘ γ) s = fderiv ℝ h (γ s) (deriv γ s) :=
    (hh.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt).deriv
  ext q
  constructor
  · rintro ⟨_, ⟨t, rfl, a, e, b, ha, he, rfl⟩, rfl⟩
    exact ⟨t, rfl, a, e, b, ha, he, by simp [pushPoints, hd]⟩
  · rintro ⟨t, rfl, a, e, b, ha, he, rfl⟩
    exact ⟨_, ⟨t, rfl, a, e, b, ha, he, rfl⟩, by simp [pushPoints, hd]⟩

/-- The vertical direction is the one of the vector field. -/
theorem fderiv_vertical_of_eq
    (h : ∀ r p, Θ (r, p) = Θ (r, !₂[p 0, p 1, 0]) + p 2 • V (r, Θ (r, !₂[p 0, p 1, 0]))) {p : R3}
    (hp : DifferentiableAt ℝ (fun p => Θ (r, δ • p)) p) :
    fderiv ℝ (fun p => Θ (r, δ • p)) p vertical = δ • V (r, Θ (r, !₂[δ * p 0, δ * p 1, 0])) := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (vertical : R3)).const_add p
  have h2 : HasDerivAt (fun t : ℝ => Θ (r, δ • (p + t • vertical)))
      (fderiv ℝ (fun p => Θ (r, δ • p)) p vertical) 0 := by
    have h3 : HasFDerivAt (fun p => Θ (r, δ • p)) (fderiv ℝ (fun p => Θ (r, δ • p)) p)
      (p + (0 : ℝ) • vertical) := by
      rw [zero_smul, add_zero]
      exact hp.hasFDerivAt
    exact h3.comp_hasDerivAt 0 h1
  have h3 : HasDerivAt (fun t : ℝ => Θ (r, !₂[δ * p 0, δ * p 1, 0]) +
      (δ * (p 2 + t)) • V (r, Θ (r, !₂[δ * p 0, δ * p 1, 0])))
      (δ • V (r, Θ (r, !₂[δ * p 0, δ * p 1, 0]))) 0 := by
    have h4 : HasDerivAt (fun t : ℝ => δ * (p 2 + t)) δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 2)).const_mul δ
    exact (h4.smul_const _).const_add _
  refine h2.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  show Θ (r, δ • (p + t • vertical)) = _
  rw [h]
  simp [vertical, mul_add]

/-- At the node the third direction is the one of the vector field. -/
theorem fderiv_single_two
    (h : ∀ r p, Θ (r, p) = Θ (r, !₂[p 0, p 1, 0]) + p 2 • V (r, Θ (r, !₂[p 0, p 1, 0])))
    (hΘ : DifferentiableAt ℝ (fun p : R3 => Θ (0, p)) 0) :
    fderiv ℝ (fun p => Θ (0, p)) 0 (EuclideanSpace.single 2 1) = V (0, Θ 0) := by
  have h1 := fderiv_vertical_of_eq h (r := 0) (δ := 1) (p := 0) (by simpa only [one_smul])
  have h2 : (!₂[1 * (0 : R3) 0, 1 * (0 : R3) 1, 0] : R3) = 0 := by
    ext k
    fin_cases k <;> simp
  simp only [one_smul, h2] at h1
  rw [show (0 : ℝ × R3) = (0, 0) from rfl, ← h1]
  congr 1
  ext k
  fin_cases k <;> simp [vertical]

/-- The framed points over a point depend on the curve near this point. -/
theorem framedPointsOn_singleton_congr {G f P Q : ℝ → R3} {s : ℝ} (hG : G =ᶠ[𝓝 s] P)
    (hf : f s = Q s) : framedPointsOn G f {s} = framedPointsOn P Q {s} := by
  have h1 := hG.deriv_eq
  have h2 := hG.eq_of_nhds
  ext q
  constructor
  · rintro ⟨t, rfl, a, e, b, ha, he, rfl⟩
    exact ⟨t, rfl, a, e, b, ha, he, by rw [h1, h2, hf]⟩
  · rintro ⟨t, rfl, a, e, b, ha, he, rfl⟩
    exact ⟨t, rfl, a, e, b, ha, he, by rw [h1, h2, hf]⟩

/-- The framed points of the curves away from the node. -/
def farPoints (δ : ℝ) (V : ℝ × R3 → R3) (Y : ℝ → Fin n → ℝ → R3) (A B : Fin n → Set ℝ)
    (x y : Fin n → ℝ → ℝ) (r : ℝ) : Set (R3 × R3 × R3) :=
  ⋃ j, framedPointsOn (Y r j) (fun s => V (r, Y r j s))
    {s | (s ∈ A j → 8 * δ ≤ |x j s|) ∧ (s ∈ B j → 8 * δ ≤ |y j s|)}

/-- **The framed points of the curves that cross at the node.** -/
theorem IsNodeFamily.iUnion_framedPointsOn (h : IsNodeFamily ρ Θ V Y A B x y) (hδ : 0 < δ)
    (hδρ : 8 * δ ≤ ρ) (hΘ : ∀ r p, |r| ≤ δ ^ 2 → p ∈ nodeCube → ContDiffAt ℝ ∞ Θ (r, δ • p))
    (hr : |r| ≤ δ ^ 2) (hσ : |σ * r| < 8) :
    ⋃ j, framedPointsOn (nodeCurve δ σ Θ Y A B x y r j)
        (fun s => V (r, nodeCurve δ 0 Θ Y A B x y r j s)) univ =
      farPoints δ V Y A B x y r ∪
        pushPoints (fun p => Θ (r, δ • p)) '' nodeCrossing (r / δ ^ 2) (σ * r) := by
  have hr' : |r / δ ^ 2| ≤ 1 := by
    rwa [abs_div, abs_of_pos (pow_pos hδ 2), div_le_one (pow_pos hδ 2)]
  have hd : ∀ a : ℝ, |a| < 8 * δ ↔ a / δ ∈ Ioo (-8) 8 := fun a => by
    rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]
  have hψ : ∀ p ∈ nodeCube, DifferentiableAt ℝ (fun p => Θ (r, δ • p)) p := fun p hp =>
    (ContDiffAt.comp p (hΘ r p hr hp) (contDiffAt_const.prodMk
      (contDiffAt_id.const_smul δ))).differentiableAt (by simp)
  have hfar : ∀ j s, (s ∈ A j → 8 * δ ≤ |x j s|) → (s ∈ B j → 8 * δ ≤ |y j s|) →
      framedPointsOn (nodeCurve δ σ Θ Y A B x y r j)
        (fun s => V (r, nodeCurve δ 0 Θ Y A B x y r j s)) {s} =
      framedPointsOn (Y r j) (fun s => V (r, Y r j s)) {s} := fun j s h1 h2 => by
    have h3 := h.eventually_off hδ hδρ (fun h4 => by linarith [h1 h4]) fun h4 => by linarith [h2 h4]
    exact framedPointsOn_singleton_congr (h3.mono fun s' hs' => hs' σ r hr)
      (congrArg (fun p => V (r, p)) (h3.self_of_nhds 0 r hr))
  have hleft : ∀ j s, s ∈ A j → |x j s| < 8 * δ →
      framedPointsOn (nodeCurve δ σ Θ Y A B x y r j)
        (fun s => V (r, nodeCurve δ 0 Θ Y A B x y r j s)) {s} =
      pushPoints (fun p => Θ (r, δ • p)) '' framedPointsOn (firstStrand (r / δ ^ 2) (σ * r))
        (fun _ => vertical) {x j s / δ} := fun j s h1 h2 => by
    have h3 := h.eventually_left h1 h2
    have h4 := (firstStrand_mem hr' hσ (abs_lt.2 ((hd _).1 h2))).1
    have h5 : ContDiff ℝ ∞ (firstStrand (r / δ ^ 2) (σ * r)) :=
      contDiff_firstStrand.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have h6 := (h.left.contDiffAt j s h1).differentiableAt (by simp)
    rw [image_framedPointsOn_singleton (h5.differentiable (by simp) _) (hψ _ h4)]
    refine framedPointsOn_singleton_eq (g := fun s => x j s / δ) (c := δ⁻¹)
      (h3.mono fun s' hs' => hs'.2 σ r)
      (DifferentiableAt.comp _ (hψ _ h4) (h5.differentiable (by simp) _)) (h6.div_const δ) ?_
      (inv_pos.2 hδ) ?_
    · rw [deriv_div_const]
      exact div_pos (h.left.deriv_pos j s h1) hδ
    · rw [fderiv_vertical_of_eq h.coord_eq (hψ _ h4), inv_smul_smul₀ hδ.ne', h3.self_of_nhds.2 0 r]
      congr 4
      ext k
      fin_cases k <;> simp [firstStrand]
  have hright : ∀ j s, s ∈ B j → |y j s| < 8 * δ →
      framedPointsOn (nodeCurve δ σ Θ Y A B x y r j)
        (fun s => V (r, nodeCurve δ 0 Θ Y A B x y r j s)) {s} =
      pushPoints (fun p => Θ (r, δ • p)) '' framedPointsOn (secondStrand (r / δ ^ 2) (-(σ * r)))
        (fun _ => vertical) {y j s / δ} := fun j s h1 h2 => by
    have h3 := h.eventually_right h1 h2
    have h4 := (firstStrand_mem hr' (show |-(σ * r)| < 8 by rwa [abs_neg])
      (abs_lt.2 ((hd _).1 h2))).2
    have h5 : ContDiff ℝ ∞ (secondStrand (r / δ ^ 2) (-(σ * r))) :=
      contDiff_secondStrand.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have h6 := (h.right.contDiffAt j s h1).differentiableAt (by simp)
    rw [image_framedPointsOn_singleton (h5.differentiable (by simp) _) (hψ _ h4)]
    refine framedPointsOn_singleton_eq (g := fun s => y j s / δ) (c := δ⁻¹)
      (h3.mono fun s' hs' => hs'.2 σ r)
      (DifferentiableAt.comp _ (hψ _ h4) (h5.differentiable (by simp) _)) (h6.div_const δ) ?_
      (inv_pos.2 hδ) ?_
    · rw [deriv_div_const]
      exact div_pos (h.right.deriv_pos j s h1) hδ
    · rw [fderiv_vertical_of_eq h.coord_eq (hψ _ h4), inv_smul_smul₀ hδ.ne', h3.self_of_nhds.2 0 r]
      congr 4
      ext k
      fin_cases k <;> simp [secondStrand]
  rw [nodeCrossing, image_union]
  ext q
  constructor
  · intro hq
    obtain ⟨j, s, -, hq⟩ := (mem_iUnion.1 hq).imp fun j => mem_framedPointsOn_iff.1
    by_cases h1 : s ∈ A j ∧ |x j s| < 8 * δ
    · rw [hleft j s h1.1 h1.2] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      exact .inr (.inl ⟨q', mem_framedPointsOn_iff.2 ⟨_, (hd _).1 h1.2, hq'⟩, rfl⟩)
    by_cases h2 : s ∈ B j ∧ |y j s| < 8 * δ
    · rw [hright j s h2.1 h2.2] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      exact .inr (.inr ⟨q', mem_framedPointsOn_iff.2 ⟨_, (hd _).1 h2.2, hq'⟩, rfl⟩)
    · have h3 : (s ∈ A j → 8 * δ ≤ |x j s|) ∧ (s ∈ B j → 8 * δ ≤ |y j s|) :=
        ⟨fun h4 => not_lt.1 fun h5 => h1 ⟨h4, h5⟩, fun h4 => not_lt.1 fun h5 => h2 ⟨h4, h5⟩⟩
      rw [hfar j s h3.1 h3.2] at hq
      exact .inl (mem_iUnion.2 ⟨j, mem_framedPointsOn_iff.2 ⟨s, h3, hq⟩⟩)
  · rintro (hq | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨j, s, hs, hq⟩ := (mem_iUnion.1 hq).imp fun j => mem_framedPointsOn_iff.1
      rw [← hfar j s hs.1 hs.2] at hq
      exact mem_iUnion.2 ⟨j, mem_framedPointsOn_iff.2 ⟨s, trivial, hq⟩⟩
    · obtain ⟨a, ha, hq⟩ := mem_framedPointsOn_iff.1 hq
      have h1 : |δ * a| < 8 * δ := (hd _).2 (by rwa [mul_div_cancel_left₀ _ hδ.ne'])
      obtain ⟨j, s, hs, hsa⟩ := h.left.exists_eq (δ * a) (by linarith)
      refine mem_iUnion.2 ⟨j, mem_framedPointsOn_iff.2 ⟨s, trivial, ?_⟩⟩
      rw [hleft j s hs (by rwa [hsa]), hsa, mul_div_cancel_left₀ _ hδ.ne']
      exact ⟨q, hq, rfl⟩
    · obtain ⟨a, ha, hq⟩ := mem_framedPointsOn_iff.1 hq
      have h1 : |δ * a| < 8 * δ := (hd _).2 (by rwa [mul_div_cancel_left₀ _ hδ.ne'])
      obtain ⟨j, s, hs, hsa⟩ := h.right.exists_eq (δ * a) (by linarith)
      refine mem_iUnion.2 ⟨j, mem_framedPointsOn_iff.2 ⟨s, trivial, ?_⟩⟩
      rw [hright j s hs (by rwa [hsa]), hsa, mul_div_cancel_left₀ _ hδ.ne']
      exact ⟨q, hq, rfl⟩

/-- **The framed points of the curves that run on the hyperbola.** -/
theorem IsNodeFamily.iUnion_framedPointsOn_curve (h : IsNodeFamily ρ Θ V Y A B x y) (hδ : 0 < δ)
    (hδρ : 8 * δ ≤ ρ) (hΘ : ∀ r p, |r| ≤ δ ^ 2 → p ∈ nodeCube → ContDiffAt ℝ ∞ Θ (r, δ • p))
    (hr : 0 < r) (hr1 : r ≤ δ ^ 2) :
    ⋃ j, framedPointsOn (Y r j) (fun s => V (r, Y r j s))
        {s | (s ∈ A j → r < 8 * δ * |x j s|) ∧ (s ∈ B j → r < 8 * δ * |y j s|)} =
      farPoints δ V Y A B x y r ∪
        pushPoints (fun p => Θ (r, δ • p)) '' nodeSmoothing (r / δ ^ 2) := by
  have hrρ : |r| < ρ ^ 2 := by
    rw [abs_of_pos hr]
    nlinarith
  have hd : ∀ a : ℝ, |a| < 8 * δ ∧ r < 8 * δ * |a| ↔
      a / δ ∈ {a | r / δ ^ 2 / 8 < |a| ∧ |a| < 8} := fun a => by
    have h1 : |a / δ| = |a| / δ := by rw [abs_div, abs_of_pos hδ]
    rw [mem_ofPred_eq, h1, div_lt_iff₀ hδ, div_div, div_lt_div_iff₀ (by positivity) hδ, and_comm]
    refine and_congr_left' ⟨fun h2 => ?_, fun h2 => ?_⟩ <;> nlinarith
  have hψ : ∀ p ∈ nodeCube, DifferentiableAt ℝ (fun p => Θ (r, δ • p)) p := fun p hp =>
    (ContDiffAt.comp p (hΘ r p (by rwa [abs_of_pos hr]) hp) (contDiffAt_const.prodMk
      (contDiffAt_id.const_smul δ))).differentiableAt (by simp)
  have hr' : 0 < r / δ ^ 2 := by positivity
  have hbound : ∀ a : ℝ, r / δ ^ 2 / 8 < |a| → |-(r / δ ^ 2) / a| < 8 := fun a ha => by
    rw [abs_div, abs_neg, abs_of_pos hr', div_lt_iff₀ (lt_trans (by positivity) ha)]
    linarith
  have hsc : ∀ a : ℝ, δ * (-(r / δ ^ 2) / (a / δ)) = -r / a := fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · field_simp
  have hH : ∀ a : ℝ, a ≠ 0 → DifferentiableAt ℝ (fun a => (!₂[a, -(r / δ ^ 2) / a, 0] : R3)) a ∧
      DifferentiableAt ℝ (fun a => (!₂[-(r / δ ^ 2) / a, a, 0] : R3)) a := fun a ha => by
    have h1 : DifferentiableAt ℝ (fun a => -(r / δ ^ 2) / a) a :=
      (differentiableAt_const _).div differentiableAt_id ha
    constructor <;> refine differentiableAt_euclidean.2 fun k => ?_ <;> fin_cases k
    exacts [differentiableAt_id, h1, differentiableAt_const _, h1, differentiableAt_id,
      differentiableAt_const _]
  have hleft : ∀ j s, s ∈ A j → |x j s| < 8 * δ → r < 8 * δ * |x j s| →
      framedPointsOn (Y r j) (fun s => V (r, Y r j s)) {s} =
      pushPoints (fun p => Θ (r, δ • p)) '' framedPointsOn (fun a => !₂[a, -(r / δ ^ 2) / a, 0])
        (fun _ => vertical) {x j s / δ} := fun j s h1 h2 h2' => by
    obtain ⟨h3, h4⟩ := (hd _).1 ⟨h2, h2'⟩
    have h0 : x j s / δ ≠ 0 := abs_pos.1 (lt_trans (by positivity) h3)
    have h5 : (!₂[x j s / δ, -(r / δ ^ 2) / (x j s / δ), 0] : R3) ∈ nodeCube := fun k => by
      fin_cases k
      exacts [h4, hbound _ h3, by simp]
    have h6 := (h.left.contDiffAt j s h1).differentiableAt (by simp)
    have h7 : ∀ᶠ s' in 𝓝 s, Y r j s' =
        Θ (r, δ • !₂[x j s' / δ, -(r / δ ^ 2) / (x j s' / δ), 0]) := by
      filter_upwards [(h.left.isOpen j).mem_nhds h1,
        continuousAt_const.eventually_lt (h6.continuousAt.abs.const_mul (8 * δ)) h2'] with s' h8 h9
      rw [h.eq_left r hrρ j s' h8 (by
        rw [abs_of_pos hr]
        nlinarith [abs_nonneg (x j s')])]
      congr 2
      ext k
      fin_cases k
      exacts [(mul_div_cancel₀ _ hδ.ne').symm, (hsc _).symm, (mul_zero δ).symm]
    rw [image_framedPointsOn_singleton (hH _ h0).1 (hψ _ h5)]
    refine framedPointsOn_singleton_eq (g := fun s => x j s / δ) (c := δ⁻¹) h7
      (DifferentiableAt.comp _ (hψ _ h5) (hH _ h0).1) (h6.div_const δ) ?_ (inv_pos.2 hδ) ?_
    · rw [deriv_div_const]
      exact div_pos (h.left.deriv_pos j s h1) hδ
    · rw [fderiv_vertical_of_eq h.coord_eq (hψ _ h5), inv_smul_smul₀ hδ.ne', h7.self_of_nhds]
      congr 4
      ext k
      fin_cases k <;> simp
  have hright : ∀ j s, s ∈ B j → |y j s| < 8 * δ → r < 8 * δ * |y j s| →
      framedPointsOn (Y r j) (fun s => V (r, Y r j s)) {s} =
      pushPoints (fun p => Θ (r, δ • p)) '' framedPointsOn (fun a => !₂[a, -(r / δ ^ 2) / a, 0])
        (fun _ => vertical) {-(r / δ ^ 2) / (y j s / δ)} := fun j s h1 h2 h2' => by
    obtain ⟨h3, h4⟩ := (hd _).1 ⟨h2, h2'⟩
    have h0 : y j s / δ ≠ 0 := abs_pos.1 (lt_trans (by positivity) h3)
    have h5 : (!₂[-(r / δ ^ 2) / (y j s / δ), y j s / δ, 0] : R3) ∈ nodeCube := fun k => by
      fin_cases k
      exacts [hbound _ h3, h4, by simp]
    have h6 := (h.right.contDiffAt j s h1).differentiableAt (by simp)
    have h7 : ∀ᶠ s' in 𝓝 s, Y r j s' =
        Θ (r, δ • !₂[-(r / δ ^ 2) / (y j s' / δ), y j s' / δ, 0]) := by
      filter_upwards [(h.right.isOpen j).mem_nhds h1,
        continuousAt_const.eventually_lt (h6.continuousAt.abs.const_mul (8 * δ)) h2'] with s' h8 h9
      rw [h.eq_right r hrρ j s' h8 (by
        rw [abs_of_pos hr]
        nlinarith [abs_nonneg (y j s')])]
      congr 2
      ext k
      fin_cases k
      exacts [(hsc _).symm, (mul_div_cancel₀ _ hδ.ne').symm, (mul_zero δ).symm]
    have h8 : framedPointsOn (fun a => (!₂[-(r / δ ^ 2) / a, a, 0] : R3)) (fun _ => vertical)
        {y j s / δ} = framedPointsOn (fun a => !₂[a, -(r / δ ^ 2) / a, 0]) (fun _ => vertical)
        {-(r / δ ^ 2) / (y j s / δ)} := by
      have h9 : HasDerivAt (fun a => -(r / δ ^ 2) / a) (r / δ ^ 2 / (y j s / δ) ^ 2) (y j s / δ) :=
        ((hasDerivAt_const (y j s / δ) (-(r / δ ^ 2))).div (hasDerivAt_id (y j s / δ))
          h0).congr_deriv (by simp)
      refine framedPointsOn_singleton_eq (g := fun a => -(r / δ ^ 2) / a) (c := 1) ?_
        (hH _ (div_ne_zero (neg_ne_zero.2 hr'.ne') h0)).1 h9.differentiableAt ?_ one_pos
        (one_smul ℝ _).symm
      · refine Eventually.of_forall fun a => ?_
        show _ = (!₂[-(r / δ ^ 2) / a, -(r / δ ^ 2) / (-(r / δ ^ 2) / a), 0] : R3)
        rw [div_div_cancel₀ (neg_ne_zero.2 hr'.ne')]
      · rw [h9.deriv]
        have := sq_pos_of_ne_zero h0
        positivity
    rw [← h8, image_framedPointsOn_singleton (hH _ h0).2 (hψ _ h5)]
    refine framedPointsOn_singleton_eq (g := fun s => y j s / δ) (c := δ⁻¹) h7
      (DifferentiableAt.comp _ (hψ _ h5) (hH _ h0).2) (h6.div_const δ) ?_ (inv_pos.2 hδ) ?_
    · rw [deriv_div_const]
      exact div_pos (h.right.deriv_pos j s h1) hδ
    · rw [fderiv_vertical_of_eq h.coord_eq (hψ _ h5), inv_smul_smul₀ hδ.ne', h7.self_of_nhds]
      congr 4
      ext k
      fin_cases k <;> simp
  ext q
  constructor
  · intro hq
    obtain ⟨j, s, ⟨h1, h2⟩, hq⟩ := (mem_iUnion.1 hq).imp fun j => mem_framedPointsOn_iff.1
    by_cases h3 : s ∈ A j ∧ |x j s| < 8 * δ
    · rw [hleft j s h3.1 h3.2 (h1 h3.1)] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      exact .inr ⟨q', mem_framedPointsOn_iff.2 ⟨_, (hd _).1 ⟨h3.2, h1 h3.1⟩, hq'⟩, rfl⟩
    by_cases h4 : s ∈ B j ∧ |y j s| < 8 * δ
    · rw [hright j s h4.1 h4.2 (h2 h4.1)] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      obtain ⟨h5, h6⟩ := (hd _).1 ⟨h4.2, h2 h4.1⟩
      refine .inr ⟨q', mem_framedPointsOn_iff.2 ⟨_, ⟨?_, hbound _ h5⟩, hq'⟩, rfl⟩
      rw [abs_div, abs_neg, abs_of_pos hr', lt_div_iff₀ (lt_trans (by positivity) h5)]
      nlinarith
    · exact .inl (mem_iUnion.2 ⟨j, mem_framedPointsOn_iff.2 ⟨s,
        ⟨fun h5 => not_lt.1 fun h6 => h3 ⟨h5, h6⟩, fun h5 => not_lt.1 fun h6 => h4 ⟨h5, h6⟩⟩, hq⟩⟩)
  · rintro (hq | ⟨q, hq, rfl⟩)
    · obtain ⟨j, s, ⟨h1, h2⟩, hq⟩ := (mem_iUnion.1 hq).imp fun j => mem_framedPointsOn_iff.1
      refine mem_iUnion.2 ⟨j, mem_framedPointsOn_iff.2 ⟨s, ⟨fun h3 => ?_, fun h3 => ?_⟩, hq⟩⟩
      · nlinarith [h1 h3]
      · nlinarith [h2 h3]
    · obtain ⟨a, ha, hq⟩ := mem_framedPointsOn_iff.1 hq
      obtain ⟨h1, h2⟩ := (hd (δ * a)).2 (by rwa [mul_div_cancel_left₀ _ hδ.ne'])
      obtain ⟨j, s, hs, hsa⟩ := h.left.exists_eq (δ * a) (by linarith)
      refine mem_iUnion.2 ⟨j, mem_framedPointsOn_iff.2 ⟨s, ⟨fun _ => by rwa [hsa], fun h3 =>
        absurd h3 (disjoint_left.1 (h.disjoint j) hs)⟩, ?_⟩⟩
      rw [hleft j s hs (by rwa [hsa]) (by rwa [hsa]), hsa, mul_div_cancel_left₀ _ hδ.ne']
      exact ⟨q, hq, rfl⟩

/-- **Away from the node the curves do not meet a small cube.** -/
theorem IsNodeFamily.eventually_notMem (h : IsNodeFamily ρ Θ V Y A B x y) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hδ₀ρ : 8 * δ₀ ≤ ρ) (hinj : ∀ᶠ r in 𝓝 0, InjOn (fun p => Θ (r, δ₀ • p)) nodeCube)
    (h0 : ∀ j s, Y 0 j s = Θ 0 → (s ∈ A j ∧ x j s = 0) ∨ (s ∈ B j ∧ y j s = 0)) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in 𝓝 0, ∀ q ∈ farPoints δ V Y A B x y r,
      q.1 ∉ (fun p => Θ (r, δ • p)) '' nodeCube := by
  let Z (j : Fin n) : Set ℝ :=
    {s | (s ∈ A j → 8 * δ₀ ≤ |x j s|) ∧ (s ∈ B j → 8 * δ₀ ≤ |y j s|)} ∩ Icc 0 1
  have hw : ∀ {A : Fin n → Set ℝ} {x : Fin n → ℝ → ℝ}, IsWindow ρ A x → ∀ j,
      IsClosed {s | s ∈ A j → 8 * δ₀ ≤ |x j s|} := fun {A x} hA j => by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs => ?_)
    have h1 : s ∈ A j ∧ |x j s| < 8 * δ₀ := by
      have h2 : ¬ (s ∈ A j → 8 * δ₀ ≤ |x j s|) := hs
      push Not at h2
      exact h2
    filter_upwards [(hA.isOpen j).mem_nhds h1.1, (hA.contDiffAt j s
      h1.1).continuousAt.abs.eventually_lt continuousAt_const h1.2] with s' h2 h3 h4
    exact h3.not_ge (h4 h2)
  have hZ : ∀ j, IsCompact (Z j) := fun j =>
    isCompact_Icc.inter_left ((hw h.left j).inter (hw h.right j))
  -- far from the node the curves stay away from it
  obtain ⟨d, hd, hfar⟩ : ∃ d > 0, ∀ᶠ r in 𝓝 0, ∀ j, ∀ s ∈ Z j, d ≤ dist (Y r j s) (Θ 0) := by
    have h1 : ∀ j, ∃ d > 0, ∀ᶠ r in 𝓝 0, ∀ s ∈ Z j, d ≤ dist (Y r j s) (Θ 0) := fun j => by
      have hne : ∀ s ∈ Z j, (s ∈ A j → x j s ≠ 0) ∧ (s ∈ B j → y j s ≠ 0) := fun s hs =>
        ⟨fun h2 => abs_pos.1 (by linarith [hs.1.1 h2]),
          fun h2 => abs_pos.1 (by linarith [hs.1.2 h2])⟩
      have hc : ∀ s ∈ Z j, ContinuousAt (fun q : ℝ × ℝ => dist (Y q.1 j q.2) (Θ 0)) (0, s) :=
        fun s hs => (h.contDiffAt j s (hne s hs).1 (hne s hs).2).continuousAt.dist
          continuousAt_const
      have hc0 : ContinuousOn (fun s => dist (Y 0 j s) (Θ 0)) (Z j) := fun s hs =>
        (ContinuousAt.comp (f := fun s : ℝ => ((0 : ℝ), s)) (hc s hs)
          (by fun_prop)).continuousWithinAt
      obtain ⟨d, hd, hd'⟩ := (hZ j).exists_forall_le' hc0 (a := 0) fun s hs =>
        dist_pos.2 fun h2 => by
          rcases h0 j s h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          exacts [(hne s hs).1 h3 h4, (hne s hs).2 h3 h4]
      refine ⟨d / 2, half_pos hd, (hZ j).eventually_forall_of_forall_eventually fun s hs => ?_⟩
      exact (continuousAt_const.eventually_lt (hc s hs)
        (show d / 2 < dist (Y 0 j s) (Θ 0) by linarith [hd' s hs])).mono fun q hq => hq.le
    choose d hd hd' using h1
    have h2 : ∃ e > 0, ∀ j, e ≤ d j := by
      rcases isEmpty_or_nonempty (Fin n) with hn | hn
      · exact ⟨1, one_pos, fun j => hn.elim j⟩
      · obtain ⟨j, hj⟩ := Finite.exists_min d
        exact ⟨d j, hd j, hj⟩
    obtain ⟨e, he, he'⟩ := h2
    exact ⟨e, he, (eventually_all.2 hd').mono fun r hr j s hs => (he' j).trans (hr j s hs)⟩
  -- the cubes are small
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝 0, ∀ p ∈ nodeCube,
      dist (Θ (r, δ • p)) (Θ 0) < d := by
    have h1 : ∀ᶠ q in 𝓝 (0 : ℝ × R3), dist (Θ q) (Θ 0) < d :=
      h.contDiffAt_coord.self_of_nhds.continuousAt.eventually (Metric.ball_mem_nhds _ hd)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ p ∈ nodeCube, ‖p‖ ≤ 14 := fun p hp => by
      refine (EuclideanSpace.norm_eq p).trans_le (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
      have h4 : ∀ k, ‖p k‖ ^ 2 ≤ 64 := fun k => by
        have := hp k
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (p k)]
      rw [Fin.sum_univ_three]
      linarith [h4 0, h4 1, h4 2]
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 15 by positivity)] with δ hδ
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with r hr p hp
    refine h2 _ ?_
    rw [mem_ball_zero_iff] at hr ⊢
    refine max_lt hr ?_
    rw [norm_smul, Real.norm_of_nonneg hδ.1.le]
    nlinarith [h3 p hp, hδ.2, hδ.1]
  filter_upwards [hsmall, Ioo_mem_nhdsGT hδ₀] with δ h1 hδ
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), |r| < 8 * δ * (8 * δ₀) := by
    have h3 : 0 < 8 * δ * (8 * δ₀) := mul_pos (by linarith [hδ.1]) (by linarith)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h3] with r hr using by simpa using hr
  have hrρ : 8 * δ * (8 * δ₀) < ρ ^ 2 := by nlinarith [hδ.1, hδ.2]
  filter_upwards [h1, hfar, hinj, h2] with r h1 hfar hinj h2 q hq hq'
  obtain ⟨j, s, ⟨hA, hB⟩, hq⟩ := (mem_iUnion.1 hq).imp fun j => mem_framedPointsOn_iff.1
  obtain ⟨p, hp, hpq⟩ := hq'
  obtain ⟨s, rfl, a, e, b, -, -, rfl⟩ := hq
  have hpq : Θ (r, δ • p) = Y r j s := hpq
  have hp' : (δ / δ₀) • p ∈ nodeCube := fun k => by
    have h3 : |δ / δ₀| ≤ 1 := by
      rw [abs_of_pos (div_pos hδ.1 hδ₀), div_le_one hδ₀]
      exact hδ.2.le
    show |δ / δ₀ * p k| < 8
    rw [abs_mul]
    nlinarith [hp k, abs_nonneg (p k)]
  have hpp : δ • p = δ₀ • (δ / δ₀) • p := by rw [smul_smul, mul_div_cancel₀ _ hδ₀.ne']
  have hin : ∀ a : ℝ, 8 * δ ≤ |a| → |a| < 8 * δ₀ →
      |a / δ₀| < 8 ∧ |-r / a / δ₀| < 8 := fun a h3 h4 => by
    have h5 : 0 < |a| := by linarith [hδ.1]
    rw [abs_div, abs_div, abs_div, abs_neg, abs_of_pos hδ₀, div_lt_iff₀ hδ₀, div_lt_iff₀ hδ₀,
      div_lt_iff₀ h5]
    refine ⟨h4, h2.trans_le ?_⟩
    nlinarith
  by_cases h3 : s ∈ A j ∧ |x j s| < 8 * δ₀
  · obtain ⟨h4, h5⟩ := hin _ (hA h3.1) h3.2
    have h6 := h.eq_left r (h2.trans hrρ) j s h3.1 (by nlinarith [hA h3.1, hδ.1])
    have h7 : (δ / δ₀) • p = !₂[x j s / δ₀, -r / x j s / δ₀, 0] := by
      refine hinj hp' (fun k => ?_) ?_
      · fin_cases k
        exacts [h4, h5, by simp]
      · show Θ (r, δ₀ • (δ / δ₀) • p) = Θ (r, δ₀ • !₂[x j s / δ₀, -r / x j s / δ₀, 0])
        rw [← hpp, hpq, h6]
        congr 2
        ext k
        fin_cases k
        exacts [(mul_div_cancel₀ _ hδ₀.ne').symm, (mul_div_cancel₀ _ hδ₀.ne').symm,
          (mul_zero δ₀).symm]
    have h8 : δ / δ₀ * p 0 = x j s / δ₀ := congrArg (fun p : R3 => p 0) h7
    have h9 : x j s = δ * p 0 := by
      field_simp at h8
      exact h8.symm
    have h10 := hA h3.1
    rw [h9, abs_mul, abs_of_pos hδ.1] at h10
    nlinarith [hp 0, hδ.1]
  by_cases h4 : s ∈ B j ∧ |y j s| < 8 * δ₀
  · obtain ⟨h4', h5⟩ := hin _ (hB h4.1) h4.2
    have h6 := h.eq_right r (h2.trans hrρ) j s h4.1 (by nlinarith [hB h4.1, hδ.1])
    have h7 : (δ / δ₀) • p = !₂[-r / y j s / δ₀, y j s / δ₀, 0] := by
      refine hinj hp' (fun k => ?_) ?_
      · fin_cases k
        exacts [h5, h4', by simp]
      · show Θ (r, δ₀ • (δ / δ₀) • p) = Θ (r, δ₀ • !₂[-r / y j s / δ₀, y j s / δ₀, 0])
        rw [← hpp, hpq, h6]
        congr 2
        ext k
        fin_cases k
        exacts [(mul_div_cancel₀ _ hδ₀.ne').symm, (mul_div_cancel₀ _ hδ₀.ne').symm,
          (mul_zero δ₀).symm]
    have h8 : δ / δ₀ * p 1 = y j s / δ₀ := congrArg (fun p : R3 => p 1) h7
    have h9 : y j s = δ * p 1 := by
      field_simp at h8
      exact h8.symm
    have h10 := hB h4.1
    rw [h9, abs_mul, abs_of_pos hδ.1] at h10
    nlinarith [hp 1, hδ.1]
  · -- far from the node
    have hper : ∀ {A : Fin n → Set ℝ} {x : Fin n → ℝ → ℝ}, IsWindow ρ A x →
        ∀ s, (Int.fract s ∈ A j ↔ s ∈ A j) ∧ x j (Int.fract s) = x j s := fun {A x} hA s => by
      have h5 : Periodic (fun s => s ∈ A j) 1 := fun s => propext (hA.add_one j s).1
      have h6 : Periodic (x j) 1 := fun s => (hA.add_one j s).2
      have h7 := h5.int_mul ⌊s⌋ (Int.fract s)
      have h8 := h6.int_mul ⌊s⌋ (Int.fract s)
      rw [mul_one, Int.fract_add_floor] at h7 h8
      exact ⟨(iff_of_eq h7).symm, h8.symm⟩
    have h5 := (h.periodic r j).int_mul ⌊s⌋ (Int.fract s)
    rw [mul_one, Int.fract_add_floor] at h5
    have h6 : Int.fract s ∈ Z j := by
      refine ⟨⟨fun h7 => ?_, fun h7 => ?_⟩, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
      · rw [(hper h.left s).2]
        exact not_lt.1 fun h8 => h3 ⟨(hper h.left s).1.1 h7, h8⟩
      · rw [(hper h.right s).2]
        exact not_lt.1 fun h8 => h4 ⟨(hper h.right s).1.1 h7, h8⟩
    have h7 := hfar j _ h6
    rw [← h5, ← hpq] at h7
    exact h7.not_gt (h1 p hp)

/-- The velocities of the two strands at the node. -/
theorem IsNodeFamily.hasDerivAt_nodeCurve (h : IsNodeFamily ρ Θ V Y A B x y) (hδ : 0 < δ)
    (hV : ∀ᶠ q in 𝓝 (0, Θ 0), ContDiffAt ℝ ∞ V q) {j : Fin n} {s : ℝ} :
    (s ∈ A j → x j s = 0 → HasDerivAt (fun r => nodeCurve δ σ Θ Y A B x y r j s)
      (deriv (fun r => Θ (r, 0)) 0 + (δ * σ) • V (0, Θ 0)) 0) ∧
    (s ∈ B j → y j s = 0 → HasDerivAt (fun r => nodeCurve δ σ Θ Y A B x y r j s)
      (deriv (fun r => Θ (r, 0)) 0 - (δ * σ) • V (0, Θ 0)) 0) := by
  have h1 : ContDiffAt ℝ ∞ (fun r : ℝ => Θ (r, 0)) 0 :=
    ContDiffAt.comp (f := fun r : ℝ => (r, (0 : R3))) 0 h.contDiffAt_coord.self_of_nhds
      (contDiffAt_id.prodMk contDiffAt_const)
  have h2 : ContDiffAt ℝ ∞ (fun r : ℝ => V (r, Θ (r, 0))) 0 :=
    ContDiffAt.comp (f := fun r : ℝ => (r, Θ (r, 0))) 0 hV.self_of_nhds (contDiffAt_id.prodMk h1)
  have h3 : ∀ σ : ℝ, HasDerivAt (fun r => Θ (r, 0) + (δ * (σ * r)) • V (r, Θ (r, 0)))
      (deriv (fun r => Θ (r, 0)) 0 + (δ * σ) • V (0, Θ 0)) 0 := fun σ => by
    have h4 : HasDerivAt (fun r : ℝ => δ * (σ * r)) (δ * σ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_mul δ
    have h5 := (h1.differentiableAt (by simp)).hasDerivAt.fun_add
      (h4.fun_smul (h2.differentiableAt (by simp)).hasDerivAt)
    refine h5.congr_deriv ?_
    simp [show ((0 : ℝ), (0 : R3)) = 0 from rfl]
  have h0 : nodeCut 0 = 1 := nodeCut_of_abs_le (by simp)
  have h6 : ∀ r a : ℝ,
      Θ (r, δ • !₂[0, 0, a]) = Θ (r, 0) + (δ * a) • V (r, Θ (r, 0)) := fun r a => by
    rw [h.coord_eq]
    have h7 : (!₂[(δ • !₂[0, 0, a] : R3) 0, (δ • !₂[0, 0, a] : R3) 1, 0] : R3) = 0 := by
      ext k
      fin_cases k <;> simp
    rw [h7]
    simp
  refine ⟨fun hs hx => ?_, fun hs hy => ?_⟩
  · refine (h3 σ).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    show nodeCurve δ σ Θ Y A B x y r j s = _
    rw [(h.eventually_left hs (by rw [hx, abs_zero]; linarith)).self_of_nhds.2 σ r, hx]
    refine Eq.trans ?_ (h6 r (σ * r))
    congr 3
    ext k
    fin_cases k <;> simp [firstStrand, h0]
  · refine ((h3 (-σ)).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv
      (by rw [mul_neg, neg_smul, sub_eq_add_neg])
    show nodeCurve δ σ Θ Y A B x y r j s = _
    rw [(h.eventually_right hs (by rw [hy, abs_zero]; linarith)).self_of_nhds.2 σ r, hy]
    refine Eq.trans ?_ (h6 r (-σ * r))
    congr 3
    ext k
    fin_cases k <;> simp [secondStrand, h0]

end BareCurves
