/-
The kink at a turn of a swept arc.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Bigon
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Levels
import Canon.Lemmas.FloerLinks.MoveStep.MoveArcs
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The kink at a turn

Where the arc turns, its swung shadows are a bend of the plane with the vertex on the axis.  A
small bump of the position at the vertex moves the zero of the position to either side of it: on
the side of the bend the shadow crosses itself once, on the other not at all.  So the two shadows
differ by a kink in a round disc about the vertex, and the positions agree outside it.

## Main results

* `FloerLinks.Sweep.exists_bend`: the shape of a function at a bend.
* `FloerLinks.Sweep.IsSweepRest.exists_turnKink`: **a turn is a kink.**
* `FloerLinks.Sweep.isMoveArcs_of_addsKink_or`: its arcs.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter Metric
open FloerLinks.SphereLoops
open Diagram (vertProj SameParam PlaneDiagram)
open Diagram.PlaneDiagram (OnArc InArc)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The square of a distance in the plane. -/
theorem dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simp [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- Near a critical point `θ₀` where `X` bends and `ρ` rises or falls, `ρ` is one-to-one and both
`X'' θ₀ * (X - X θ₀)` and `(X - X θ₀) ^ 2 * (1 + (ρ s) ^ 2)` fall and then rise. -/
theorem exists_bend {X ρ : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hρ : ContDiff ℝ ∞ ρ) {θ₀ : ℝ}
    (h1 : deriv X θ₀ = 0) (h2 : deriv (deriv X) θ₀ ≠ 0) (hρ' : deriv ρ θ₀ ≠ 0) (s : ℝ)
    {w₀ : ℝ} (hw₀ : 0 < w₀) :
    ∃ w, 0 < w ∧ w ≤ w₀ ∧ InjOn ρ (Icc (θ₀ - w) (θ₀ + w)) ∧
      StrictMonoOn (fun θ => deriv (deriv X) θ₀ * (X θ - X θ₀)) (Icc θ₀ (θ₀ + w)) ∧
      StrictAntiOn (fun θ => deriv (deriv X) θ₀ * (X θ - X θ₀)) (Icc (θ₀ - w) θ₀) ∧
      StrictMonoOn (fun θ => (X θ - X θ₀) ^ 2 * (1 + (ρ θ * s) ^ 2)) (Icc θ₀ (θ₀ + w)) ∧
      StrictAntiOn (fun θ => (X θ - X θ₀) ^ 2 * (1 + (ρ θ * s) ^ 2)) (Icc (θ₀ - w) θ₀) := by
  obtain ⟨hXd, hX1⟩ := contDiff_infty_iff_deriv.1 hX
  obtain ⟨hX1d, hX2⟩ := contDiff_infty_iff_deriv.1 hX1
  obtain ⟨hρd, hρ1⟩ := contDiff_infty_iff_deriv.1 hρ
  set κ := deriv (deriv X) θ₀ with hκ
  have e1 : ∀ᶠ θ in 𝓝 θ₀, 0 < κ * deriv (deriv X) θ :=
    (continuous_const.mul hX2.continuous).continuousAt.eventually_const_lt (mul_self_pos.2 h2)
  have e2 : ∀ᶠ θ in 𝓝 θ₀, 0 < deriv ρ θ₀ * deriv ρ θ :=
    (continuous_const.mul hρ1.continuous).continuousAt.eventually_const_lt (mul_self_pos.2 hρ')
  have e3 : ∀ᶠ θ in 𝓝 θ₀, |θ - θ₀| * |ρ θ * deriv ρ θ * s ^ 2| < 1 :=
    (((continuous_id.sub continuous_const).abs).mul
      ((hρ.continuous.mul hρ1.continuous).mul
        continuous_const).abs).continuousAt.eventually_lt_const (by simp)
  obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  set w := min w₀ (ε / 2) with hw
  have hw0 : 0 < w := lt_min hw₀ (half_pos hε)
  have hin : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), 0 < κ * deriv (deriv X) θ ∧
      0 < deriv ρ θ₀ * deriv ρ θ ∧ |θ - θ₀| * |ρ θ * deriv ρ θ * s ^ 2| < 1 := fun θ hθ =>
    hev (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2, min_le_right w₀ (ε / 2)])
  have hR : Icc θ₀ (θ₀ + w) ⊆ Icc (θ₀ - w) (θ₀ + w) := Icc_subset_Icc (by linarith) le_rfl
  have hL : Icc (θ₀ - w) θ₀ ⊆ Icc (θ₀ - w) (θ₀ + w) := Icc_subset_Icc le_rfl (by linarith)
  -- the slope of the bend
  have dψ : ∀ θ, HasDerivAt (fun u => κ * deriv X u) (κ * deriv (deriv X) θ) θ := fun θ =>
    (hX1d θ).hasDerivAt.const_mul κ
  have dφ : ∀ θ, HasDerivAt (fun u => κ * (X u - X θ₀)) (κ * deriv X θ) θ := fun θ =>
    ((hXd θ).hasDerivAt.sub_const _).const_mul κ
  have cψ : Continuous fun u => κ * deriv X u := continuous_const.mul hX1.continuous
  have cφ : Continuous fun u => κ * (X u - X θ₀) :=
    continuous_const.mul (hX.continuous.sub continuous_const)
  have mψ : StrictMonoOn (fun u => κ * deriv X u) (Icc (θ₀ - w) (θ₀ + w)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) cψ.continuousOn fun u hu => by
      rw [(dψ u).deriv]
      exact (hin u (interior_subset hu)).1
  have h0 : θ₀ ∈ Icc (θ₀ - w) (θ₀ + w) := ⟨by linarith, by linarith⟩
  have ψpos : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), θ₀ < θ → 0 < κ * deriv X θ := fun θ hθ hlt => by
    have := mψ h0 hθ hlt
    simpa [h1] using this
  have ψneg : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), θ < θ₀ → κ * deriv X θ < 0 := fun θ hθ hlt => by
    have := mψ hθ h0 hlt
    simpa [h1] using this
  have φR : StrictMonoOn (fun θ => κ * (X θ - X θ₀)) (Icc θ₀ (θ₀ + w)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) cφ.continuousOn fun u hu => by
      rw [interior_Icc] at hu
      rw [(dφ u).deriv]
      exact ψpos u (hR (Ioo_subset_Icc_self hu)) hu.1
  have φL : StrictAntiOn (fun θ => κ * (X θ - X θ₀)) (Icc (θ₀ - w) θ₀) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) cφ.continuousOn fun u hu => by
      rw [interior_Icc] at hu
      rw [(dφ u).deriv]
      exact ψneg u (hL (Ioo_subset_Icc_self hu)) hu.2
  -- the bend stays below its tangent
  have dq : ∀ θ, HasDerivAt (fun u => (u - θ₀) * (κ * deriv X u) - κ * (X u - X θ₀))
      ((θ - θ₀) * (κ * deriv (deriv X) θ)) θ := fun θ => by
    have := (((hasDerivAt_id θ).sub_const θ₀).mul (dψ θ)).sub (dφ θ)
    exact this.congr_deriv (by simp only [id]; ring)
  have cq : Continuous fun u => (u - θ₀) * (κ * deriv X u) - κ * (X u - X θ₀) :=
    ((continuous_id.sub continuous_const).mul cψ).sub cφ
  have htan : ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), κ * (X θ - X θ₀) ≤ (θ - θ₀) * (κ * deriv X θ) := by
    intro θ hθ
    rcases le_total θ₀ θ with hle | hle
    · have hm : MonotoneOn (fun u => (u - θ₀) * (κ * deriv X u) - κ * (X u - X θ₀))
          (Icc θ₀ (θ₀ + w)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _) cq.continuousOn
          (fun u _ => (dq u).differentiableAt.differentiableWithinAt) fun u hu => by
          rw [interior_Icc] at hu
          rw [(dq u).deriv]
          exact mul_nonneg (by linarith [hu.1]) (hin u (hR (Ioo_subset_Icc_self hu))).1.le
      have := hm (left_mem_Icc.2 (by linarith)) ⟨hle, hθ.2⟩ hle
      simp at this
      linarith
    · have hm : AntitoneOn (fun u => (u - θ₀) * (κ * deriv X u) - κ * (X u - X θ₀))
          (Icc (θ₀ - w) θ₀) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _) cq.continuousOn
          (fun u _ => (dq u).differentiableAt.differentiableWithinAt) fun u hu => by
          rw [interior_Icc] at hu
          rw [(dq u).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.2])
            (hin u (hL (Ioo_subset_Icc_self hu))).1.le
      have := hm ⟨hθ.1, hle⟩ (right_mem_Icc.2 (by linarith)) hle
      simp at this
      linarith
  -- the squared distance from the vertex
  have dg : ∀ θ, HasDerivAt (fun u => (X u - X θ₀) ^ 2 * (1 + (ρ u * s) ^ 2))
      (2 * (X θ - X θ₀) * deriv X θ * (1 + (ρ θ * s) ^ 2) +
        (X θ - X θ₀) ^ 2 * (2 * (ρ θ * deriv ρ θ * s ^ 2))) θ := fun θ => by
    have := (((hXd θ).hasDerivAt.sub_const (X θ₀)).pow 2).mul
      ((((hρd θ).hasDerivAt.mul_const s).pow 2).const_add 1)
    exact this.congr_deriv (by
      simp only [Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      ring)
  have cg : Continuous fun u => (X u - X θ₀) ^ 2 * (1 + (ρ u * s) ^ 2) :=
    ((hX.continuous.sub continuous_const).pow 2).mul
      (continuous_const.add ((hρ.continuous.mul continuous_const).pow 2))
  have hκ2 : 0 < κ ^ 2 := by positivity
  refine ⟨w, hw0, min_le_left _ _, ?_, φR, φL, ?_, ?_⟩
  · have dρ : ∀ θ, HasDerivAt (fun u => deriv ρ θ₀ * ρ u) (deriv ρ θ₀ * deriv ρ θ) θ := fun θ =>
      (hρd θ).hasDerivAt.const_mul _
    have hm : StrictMonoOn (fun u => deriv ρ θ₀ * ρ u) (Icc (θ₀ - w) (θ₀ + w)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuous_const.mul hρ.continuous).continuousOn fun u hu => by
        rw [(dρ u).deriv]
        exact (hin u (interior_subset hu)).2.1
    exact fun u hu v hv e => hm.injOn hu hv (by simp [e])
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) cg.continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(dg u).deriv]
    have hu' := hR (Ioo_subset_Icc_self hu)
    have hφ : 0 < κ * (X u - X θ₀) := by
      simpa using φR (left_mem_Icc.2 (by linarith)) (Ioo_subset_Icc_self hu) hu.1
    have hψ := ψpos u hu' hu.1
    have hsmall := (hin u hu').2.2
    rw [abs_of_pos (sub_pos.2 hu.1)] at hsmall
    set m := ρ u * deriv ρ u * s ^ 2
    have hφm : κ * (X u - X θ₀) * |m| ≤ (u - θ₀) * (κ * deriv X u) * |m| :=
      mul_le_mul_of_nonneg_right (htan u hu') (abs_nonneg m)
    have hsum : 0 < κ * deriv X u * (1 + (ρ u * s) ^ 2) + κ * (X u - X θ₀) * m := by
      have h₃ : κ * (X u - X θ₀) * -|m| ≤ κ * (X u - X θ₀) * m :=
        mul_le_mul_of_nonneg_left (neg_abs_le m) hφ.le
      nlinarith [mul_nonneg hψ.le (sq_nonneg (ρ u * s))]
    refine pos_of_mul_pos_right ?_ hκ2.le
    have := mul_pos hφ hsum
    nlinarith
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) cg.continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(dg u).deriv]
    have hu' := hL (Ioo_subset_Icc_self hu)
    have hφ : 0 < κ * (X u - X θ₀) := by
      simpa using φL (Ioo_subset_Icc_self hu) (right_mem_Icc.2 (by linarith)) hu.2
    have hψ := ψneg u hu' hu.2
    have hsmall := (hin u hu').2.2
    rw [abs_of_neg (sub_neg.2 hu.2)] at hsmall
    set m := ρ u * deriv ρ u * s ^ 2
    have hφm : κ * (X u - X θ₀) * |m| ≤ (u - θ₀) * (κ * deriv X u) * |m| :=
      mul_le_mul_of_nonneg_right (htan u hu') (abs_nonneg m)
    have hsum : κ * deriv X u * (1 + (ρ u * s) ^ 2) + κ * (X u - X θ₀) * m < 0 := by
      have h₃ : κ * (X u - X θ₀) * m ≤ κ * (X u - X θ₀) * |m| :=
        mul_le_mul_of_nonneg_left (le_abs_self m) hφ.le
      nlinarith [mul_nonneg (neg_pos.2 hψ).le (sq_nonneg (ρ u * s))]
    by_contra hge
    have := mul_neg_of_pos_of_neg hφ hsum
    nlinarith [mul_nonneg hκ2.le (not_lt.1 hge)]

/-- The sublevels of a function with a well at `θ₀` are intervals about `θ₀`. -/
private theorem exists_sublevels {g : ℝ → ℝ} {θ₀ w : ℝ} (hw : 0 < w) (hg : Continuous g)
    (gR : StrictMonoOn g (Icc θ₀ (θ₀ + w))) (gL : StrictAntiOn g (Icc (θ₀ - w) θ₀)) {y : ℝ}
    (h₀ : g θ₀ < y) (hl : y < g (θ₀ - w)) (hr : y < g (θ₀ + w)) :
    ∃ lo hi, θ₀ - w < lo ∧ lo < θ₀ ∧ θ₀ < hi ∧ hi < θ₀ + w ∧ g lo = y ∧ g hi = y ∧
      ∀ θ ∈ Icc (θ₀ - w) (θ₀ + w), (g θ ≤ y ↔ θ ∈ Icc lo hi) ∧ (g θ < y ↔ θ ∈ Ioo lo hi) := by
  obtain ⟨hi, ⟨hhi₀, hhiw⟩, hghi⟩ :=
    intermediate_value_Ioo (by linarith : θ₀ ≤ θ₀ + w) hg.continuousOn ⟨h₀, hr⟩
  obtain ⟨lo, ⟨hlow, hlo₀⟩, hglo⟩ :=
    intermediate_value_Ioo' (by linarith : θ₀ - w ≤ θ₀) hg.continuousOn ⟨h₀, hl⟩
  refine ⟨lo, hi, hlow, hlo₀, hhi₀, hhiw, hglo, hghi, fun θ hθ => ?_⟩
  rcases le_total θ₀ θ with hle | hle
  · have hm : θ ∈ Icc θ₀ (θ₀ + w) := ⟨hle, hθ.2⟩
    have hmi : hi ∈ Icc θ₀ (θ₀ + w) := ⟨hhi₀.le, hhiw.le⟩
    rw [← hghi, gR.le_iff_le hm hmi, gR.lt_iff_lt hm hmi]
    exact ⟨⟨fun h => ⟨hlo₀.le.trans hle, h⟩, fun h => h.2⟩,
      ⟨fun h => ⟨hlo₀.trans_le hle, h⟩, fun h => h.2⟩⟩
  · have hm : θ ∈ Icc (θ₀ - w) θ₀ := ⟨hθ.1, hle⟩
    have hml : lo ∈ Icc (θ₀ - w) θ₀ := ⟨hlow.le, hlo₀.le⟩
    rw [← hglo, gL.le_iff_ge hm hml, gL.lt_iff_gt hm hml]
    exact ⟨⟨fun h => ⟨h, hle.trans hhi₀.le⟩, fun h => h.1⟩,
      ⟨fun h => ⟨h, hle.trans_lt hhi₀⟩, fun h => h.1⟩⟩

/-- A line with a low bump has one zero. -/
private theorem bumpedLine_eq_zero_iff {β : ℝ → ℝ} {s z₀ u B : ℝ} (hs : s ≠ 0)
    (hβ : Differentiable ℝ β) (hB : ∀ z, |deriv β z| ≤ B) (hu : |u| * B < |s|)
    (h₁ : β (z₀ - u / s) = 1) (z : ℝ) : s * (z - z₀) + u * β z = 0 ↔ z = z₀ - u / s := by
  have hmono : StrictMono fun z => s * (s * (z - z₀) + u * β z) := by
    refine strictMono_of_deriv_pos fun z => ?_
    have hderiv : HasDerivAt (fun z => s * (s * (z - z₀) + u * β z))
        (s * (s + u * deriv β z)) z := by
      have h' : HasDerivAt (fun z => s * (z - z₀)) s z := by
        simpa using ((hasDerivAt_id z).sub_const z₀).const_mul s
      exact (h'.add ((hβ z).hasDerivAt.const_mul u)).const_mul s
    rw [hderiv.deriv]
    have h₂ : |u * deriv β z| < |s| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hB z) (abs_nonneg u)).trans_lt hu
    nlinarith [mul_lt_mul_of_pos_left h₂ (abs_pos.2 hs), abs_mul s (u * deriv β z),
      neg_abs_le (s * (u * deriv β z)), abs_mul_abs_self s]
  have h₀ : s * (z₀ - u / s - z₀) + u * β (z₀ - u / s) = 0 := by
    rw [h₁]
    field_simp
    ring
  exact ⟨fun h => hmono.injective (show s * _ = s * _ by rw [h, h₀]), fun h => h ▸ h₀⟩

/-- Beyond a bend there is nothing. -/
private theorem bend_ne {X : ℝ → ℝ} {κ θ₀ lo hi y v : ℝ}
    (φR : StrictMonoOn (fun θ => κ * (X θ - X θ₀)) (Icc θ₀ hi))
    (φL : StrictAntiOn (fun θ => κ * (X θ - X θ₀)) (Icc lo θ₀))
    (hy : κ * (y - X θ₀) < 0) (hv : v ∈ Icc lo hi) : X v ≠ y := by
  intro e
  refine hy.not_ge ?_
  rcases le_total θ₀ v with hle | hle
  · simpa [e] using φR.monotoneOn (left_mem_Icc.2 (hle.trans hv.2)) ⟨hle, hv.2⟩ hle
  · simpa [e] using φL.antitoneOn ⟨hv.1, hle⟩ (right_mem_Icc.2 (hv.1.trans hle)) hle

/-- On the side of a bend each level nearer than the ends is reached twice. -/
private theorem exists_bend_pair {X : ℝ → ℝ} {κ θ₀ lo hi y : ℝ} (hX : Continuous X)
    (hlo : lo < θ₀) (hhi : θ₀ < hi)
    (φR : StrictMonoOn (fun θ => κ * (X θ - X θ₀)) (Icc θ₀ hi))
    (φL : StrictAntiOn (fun θ => κ * (X θ - X θ₀)) (Icc lo θ₀)) (hy : 0 < κ * (y - X θ₀))
    (hylo : |y - X θ₀| < |X lo - X θ₀|) (hyhi : |y - X θ₀| < |X hi - X θ₀|) :
    ∃ v t, v ∈ Icc lo hi ∧ t ∈ Icc lo hi ∧ v < t ∧ X v = y ∧ X t = y ∧
      ∀ x ∈ Icc lo hi, X x = y → x = v ∨ x = t := by
  have hκ : κ ≠ 0 := left_ne_zero_of_mul hy.ne'
  have hc : Continuous fun x => κ * (X x - X θ₀) :=
    continuous_const.mul (hX.sub continuous_const)
  have hlt : ∀ x, 0 ≤ κ * (X x - X θ₀) → |y - X θ₀| < |X x - X θ₀| →
      κ * (y - X θ₀) < κ * (X x - X θ₀) := fun x hx h => by
    rw [← abs_of_pos hy, ← abs_of_nonneg hx, abs_mul, abs_mul]
    exact mul_lt_mul_of_pos_left h (abs_pos.2 hκ)
  have heq : ∀ x, κ * (X x - X θ₀) = κ * (y - X θ₀) → X x = y := fun x hx => by
    linarith [mul_left_cancel₀ hκ hx]
  obtain ⟨v, hv, hve⟩ := intermediate_value_Ioo' hlo.le hc.continuousOn
    (show κ * (y - X θ₀) ∈ Ioo _ _ from ⟨by simpa using hy, hlt lo (by
      simpa using φL.antitoneOn (left_mem_Icc.2 hlo.le) (right_mem_Icc.2 hlo.le) hlo.le) hylo⟩)
  obtain ⟨t, ht, hte⟩ := intermediate_value_Ioo hhi.le hc.continuousOn
    (show κ * (y - X θ₀) ∈ Ioo _ _ from ⟨by simpa using hy, hlt hi (by
      simpa using φR.monotoneOn (left_mem_Icc.2 hhi.le) (right_mem_Icc.2 hhi.le) hhi.le) hyhi⟩)
  refine ⟨v, t, ⟨hv.1.le, (hv.2.trans hhi).le⟩, ⟨(hlo.trans ht.1).le, ht.2.le⟩,
    hv.2.trans ht.1, heq v hve, heq t hte, fun x hx e => ?_⟩
  rcases le_total θ₀ x with hle | hle
  · exact .inr (φR.injOn ⟨hle, hx.2⟩ (Ioo_subset_Icc_self ht) (by simp [e, heq t hte]))
  · exact .inl (φL.injOn ⟨hx.1, hle⟩ (Ioo_subset_Icc_self hv) (by simp [e, heq v hve]))

open MoveStep (InArcs) in
/-- Diagrams of links that agree off an arc in a disc differ only in the disc. -/
private theorem changedInDisc_of_agree {n : ℕ} {Q : Fin 2 → Link (𝓡 3) Space n}
    {P : Fin 2 → PlaneDiagram n} (hP : ∀ e, (P e).IsProjectionOf (Q e)) {p : Plane}
    {R lo hi : ℝ} {i : Fin n}
    (hclosed : ∀ e j θ, P e j θ ∈ closedBall p R ↔ OnArc i lo hi j θ)
    (hopen : ∀ e j θ, P e j θ ∈ ball p R ↔ InArc i lo hi j θ)
    (hQ : ∀ j θ, ¬ InArc i lo hi j θ → Q 0 j θ = Q 1 j θ) :
    (P 0).ChangedInDisc (P 1) p R (OnArc i lo hi) (InArc i lo hi) := by
  have hI : ∀ j θ, InArcs (fun _ : Fin 1 => i) (fun _ => lo) (fun _ => hi) j θ ↔
      InArc i lo hi j θ := fun j θ => exists_const (Fin 1)
  exact ⟨fun j θ hθ => ⟨by rw [(hP 1).1, (hP 0).1, hQ j θ hθ],
      isOver_agree hP (fun e j θ => (hopen e j θ).trans (hI j θ).symm)
        (fun j θ h => hQ j θ (mt (hI j θ).2 h)) (mt (hI j θ).1 hθ)⟩,
    ⟨hclosed 0, hopen 0⟩, ⟨hclosed 1, hopen 1⟩⟩

namespace IsSweepRest

variable {n : ℕ} {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ : ℝ}
  (h : IsSweepRest L M i a b ρ c θ₁ θ₂) {σ : ℝ} {r : ℝ → ℝ}

include h

/-- Off the arc the swung positions are the link at rest. -/
theorem sweptCurve_of_offArc {j : Fin n} {θ : ℝ} (hθ : OffArc i a b j θ) :
    sweptCurve M i ρ σ r j θ = M j θ := by
  rw [sweptCurve]
  split_ifs with e
  · rw [h.radius.eq_off θ (hθ.resolve_left (not_not.2 e))]
    simp
  · simp

/-- The coordinates of the swung arc. -/
theorem sweptCurve_arc {θ : ℝ} (hθ : θ ∈ Icc a b) :
    sweptCurve M i ρ σ r i θ = !₂[M i θ 0, ρ θ * r (M i θ 0), ρ θ * σ] := by
  obtain ⟨-, hY, hZ⟩ := h.arc_coord hθ
  ext k
  fin_cases k <;> simp [sweptCurve, hY, hZ]
  ring

/-- The swung positions have the period of the link. -/
theorem sweptCurve_int_mul (j : Fin n) (θ : ℝ) (k : ℤ) :
    sweptCurve M i ρ σ r j (θ + k * (2 * Real.pi)) = sweptCurve M i ρ σ r j θ := by
  rw [sweptCurve, sweptCurve, (M.periodic j).int_mul k θ, h.radius.periodic.int_mul k θ]

/-- At a turn the arc is far out. -/
theorem two_lt_abs_turn {θ₀ : ℝ} (hθ₀ : θ₀ = θ₁ ∨ θ₀ = θ₂) : 2 < |M i θ₀ 0| := by
  rcases hθ₀ with rfl | rfl
  · exact lt_abs.2 (.inl h.turn_far.1)
  · exact lt_abs.2 (.inr (by linarith [h.turn_far.2]))

/-- **Nowhere else is the arc as far out as at a turn.** -/
theorem eq_turn_of_eq {θ₀ θ : ℝ} (hθ₀ : θ₀ = θ₁ ∨ θ₀ = θ₂) (hθ : θ ∈ Icc a b)
    (e : M i θ 0 = M i θ₀ 0) : θ = θ₀ := by
  have hc : Continuous fun u => M i u 0 :=
    (contDiff_euclidean.1 (M.contMDiff i).contDiff 0).continuous
  obtain ⟨h₁, h₂⟩ := h.turn_far
  obtain ⟨ha₁, h₁₂, h₂b⟩ := h.turn_mem
  have hne : Set.Nonempty (Icc a b) := nonempty_Icc.2 h.turned.lt.le
  have hloc : ∀ v ∈ Icc a b, 1 < |M i v 0| → (IsMaxOn (fun u => M i u 0) (Icc a b) v ∨
      IsMinOn (fun u => M i u 0) (Icc a b) v) → v = θ₁ ∨ v = θ₂ := fun v hv hfar hext => by
    have hva : a < v := lt_of_le_of_ne hv.1 fun e' => by
      rw [← e', h.start, abs_one] at hfar
      exact hfar.false
    have hvb : v < b := lt_of_le_of_ne hv.2 fun e' => by
      rw [e', h.finish, abs_neg, abs_one] at hfar
      exact hfar.false
    refine h.turn_only v hv (IsLocalExtr.deriv_eq_zero ?_)
    rcases hext with hm | hm
    · exact .inr (hm.isLocalMax (Icc_mem_nhds hva hvb))
    · exact .inl (hm.isLocalMin (Icc_mem_nhds hva hvb))
  rcases hθ₀ with rfl | rfl
  · obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc.continuousOn
    have hge : M i θ₀ 0 ≤ M i v 0 := hmax ⟨ha₁.le, (h₁₂.trans h₂b).le⟩
    rcases hloc v hv (lt_abs.2 (.inl (by linarith))) (.inl hmax) with rfl | rfl
    · rcases hloc θ hθ (lt_abs.2 (.inl (by linarith)))
        (.inl fun u hu => le_trans (hmax hu) e.ge) with h' | rfl
      · exact h'
      · linarith
    · linarith
  · obtain ⟨v, hv, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc.continuousOn
    have hge : M i v 0 ≤ M i θ₀ 0 := hmin ⟨(ha₁.trans h₁₂).le, h₂b.le⟩
    rcases hloc v hv (lt_abs.2 (.inr (by linarith))) (.inr hmin) with rfl | rfl
    · linarith
    · rcases hloc θ hθ (lt_abs.2 (.inr (by linarith)))
        (.inr fun u hu => le_trans e.le (hmin hu)) with rfl | h'
      · linarith
      · exact h'

/-- A swung arc that a disc meets in an interval, the rest being outside: what the disc holds of
the whole link. -/
private theorem disc_of_arc {ctr : Plane} {R lo hi : ℝ} {r₀ r : ℝ → ℝ}
    (hab : Icc lo hi ⊆ Icc a b)
    (hrest : ∀ j θ, OffArc i a b j θ → R < dist (vertProj (M j θ)) ctr)
    (hcore : ∀ θ ∈ Icc a b,
      (dist (vertProj (sweptCurve M i ρ σ r i θ)) ctr ≤ R ↔ θ ∈ Icc lo hi) ∧
      (dist (vertProj (sweptCurve M i ρ σ r i θ)) ctr < R ↔ θ ∈ Ioo lo hi) ∧
      (θ ∉ Ioo lo hi → r (M i θ 0) = r₀ (M i θ 0))) (j : Fin n) (θ : ℝ) :
    (dist (vertProj (sweptCurve M i ρ σ r j θ)) ctr ≤ R ↔ OnArc i lo hi j θ) ∧
      (dist (vertProj (sweptCurve M i ρ σ r j θ)) ctr < R ↔ InArc i lo hi j θ) ∧
      (¬ InArc i lo hi j θ → sweptCurve M i ρ σ r j θ = sweptCurve M i ρ σ r₀ j θ) := by
  have hon : OnArc i lo hi j θ → dist (vertProj (sweptCurve M i ρ σ r j θ)) ctr ≤ R := by
    rintro ⟨rfl, k, hk⟩
    rw [← h.sweptCurve_int_mul j θ k]
    exact (hcore _ (hab hk)).1.2 hk
  have hin : InArc i lo hi j θ → dist (vertProj (sweptCurve M i ρ σ r j θ)) ctr < R := by
    rintro ⟨rfl, k, hk⟩
    rw [← h.sweptCurve_int_mul j θ k]
    exact (hcore _ (hab (Ioo_subset_Icc_self hk))).2.1.2 hk
  obtain ⟨k, ⟨rfl, hk⟩ | hk⟩ := exists_reduced i a b j θ
  · have hc := hcore _ (Ioo_subset_Icc_self hk)
    simp only [h.sweptCurve_int_mul j θ k] at hc
    refine ⟨⟨fun h' => ⟨rfl, k, hc.1.1 h'⟩, hon⟩, ⟨fun h' => ⟨rfl, k, hc.2.1.1 h'⟩, hin⟩,
      fun h' => ?_⟩
    rw [← h.sweptCurve_int_mul j θ k, ← h.sweptCurve_int_mul j θ k,
      h.sweptCurve_arc (Ioo_subset_Icc_self hk), h.sweptCurve_arc (Ioo_subset_Icc_self hk),
      hc.2.2 fun hm => h' ⟨rfl, k, hm⟩]
  · have hgt : R < dist (vertProj (sweptCurve M i ρ σ r j θ)) ctr := by
      rw [← h.sweptCurve_int_mul j θ k, h.sweptCurve_of_offArc hk]
      exact hrest j _ hk
    refine ⟨iff_of_false hgt.not_ge fun h' => (hon h').not_gt hgt,
      iff_of_false hgt.not_gt fun h' => (hin h').not_ge hgt.le, fun _ => ?_⟩
    rw [← h.sweptCurve_int_mul j θ k, ← h.sweptCurve_int_mul j θ k,
      h.sweptCurve_of_offArc hk, h.sweptCurve_of_offArc hk]

/-- The double points of the swung arc are over the zero of the position. -/
private theorem mem_arcSelfMeet_iff {Q : Link (𝓡 3) Space n} {D : PlaneDiagram n}
    (hD : D.IsProjectionOf Q) (hQ : ∀ j θ, Q j θ = sweptCurve M i ρ σ r j θ) {lo hi z₁ : ℝ}
    (hab : Icc lo hi ⊆ Icc a b) (hρ : InjOn ρ (Icc lo hi))
    (hzero : ∀ z, r z = 0 ↔ z = z₁) (v t : ℝ) :
    (v, t) ∈ D.arcSelfMeet i lo hi ↔
      v ∈ Icc lo hi ∧ t ∈ Icc lo hi ∧ v < t ∧ M i v 0 = z₁ ∧ M i t 0 = z₁ := by
  have heq : v ∈ Icc lo hi → t ∈ Icc lo hi → v ≠ t →
      (D i v = D i t ↔ M i v 0 = z₁ ∧ M i t 0 = z₁) := by
    intro hv ht hne
    have hP : D i v = D i t ↔
        M i v 0 = M i t 0 ∧ ρ v * r (M i v 0) = ρ t * r (M i t 0) := by
      rw [hD.1, hD.1, hQ, hQ, h.sweptCurve_arc (hab hv), h.sweptCurve_arc (hab ht)]
      simp only [vertProj]
      constructor
      · intro e
        exact ⟨by simpa using congrArg (fun p : Plane => p 0) e,
          by simpa using congrArg (fun p : Plane => p 1) e⟩
      · rintro ⟨e₀, e₁⟩
        ext k
        fin_cases k
        exacts [e₀, e₁]
    rw [hP]
    constructor
    · rintro ⟨hXe, hYe⟩
      rw [← hXe] at hYe ⊢
      have : r (M i v 0) = 0 := by
        by_contra h0
        exact hne (hρ hv ht (mul_right_cancel₀ h0 hYe))
      exact ⟨(hzero _).1 this, (hzero _).1 this⟩
    · rintro ⟨ev, et⟩
      rw [(hzero _).2 ev, (hzero _).2 et, ev, et]
      simp
  constructor
  · rintro ⟨hv, ht, hlt, e⟩
    exact ⟨hv, ht, hlt, (heq hv ht hlt.ne).1 e⟩
  · rintro ⟨hv, ht, hlt, e⟩
    exact ⟨hv, ht, hlt, (heq hv ht hlt.ne).2 e⟩

/-- The disc and the bump at a turn: the bent arc crosses the disc once, and a low bump moves the
only zero of the position by less than the ends of the arc are away. -/
private theorem exists_turnDisc (hσ : σ = 1 ∨ σ = -1) {θ₀ : ℝ} (hθ₀ : θ₀ = θ₁ ∨ θ₀ = θ₂) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ 0 < β (M i θ₀ 0) ∧ ∃ R lo hi δ : ℝ,
      (0 < R ∧ R < 1 ∧ a < lo ∧ lo < θ₀ ∧ θ₀ < hi ∧ hi < b ∧ 0 < δ) ∧
      InjOn ρ (Icc lo hi) ∧
      StrictMonoOn (fun θ => deriv (deriv fun t => M i t 0) θ₀ * (M i θ 0 - M i θ₀ 0))
        (Icc θ₀ hi) ∧
      StrictAntiOn (fun θ => deriv (deriv fun t => M i t 0) θ₀ * (M i θ 0 - M i θ₀ 0))
        (Icc lo θ₀) ∧
      ∀ u, |u| < δ →
        (∀ z, sideLine c σ (M i θ₀ 0) z + u * β z = 0 ↔ z = M i θ₀ 0 - u / (σ / (4 * c))) ∧
        |u / (σ / (4 * c))| < |M i lo 0 - M i θ₀ 0| ∧
        |u / (σ / (4 * c))| < |M i hi 0 - M i θ₀ 0| ∧
        ∀ θ ∈ Icc a b,
          (dist (vertProj (sweptCurve M i ρ σ
            (fun z => sideLine c σ (M i θ₀ 0) z + u * β z) i θ)) !₂[M i θ₀ 0, 0] ≤ R ↔
              θ ∈ Icc lo hi) ∧
          (dist (vertProj (sweptCurve M i ρ σ
            (fun z => sideLine c σ (M i θ₀ 0) z + u * β z) i θ)) !₂[M i θ₀ 0, 0] < R ↔
              θ ∈ Ioo lo hi) ∧
          (θ ∉ Ioo lo hi → β (M i θ 0) = 0) := by
  set X : ℝ → ℝ := fun θ => M i θ 0 with hXdef
  have hX : ContDiff ℝ ∞ X := contDiff_euclidean.1 (M.contMDiff i).contDiff 0
  obtain ⟨hd1, hd2, hdρ⟩ := h.turn_nondegenerate θ₀ hθ₀
  have hθab : a < θ₀ ∧ θ₀ < b := by
    rcases hθ₀ with rfl | rfl
    exacts [⟨h.turn_mem.1, h.turn_mem.2.1.trans h.turn_mem.2.2⟩,
      ⟨h.turn_mem.1.trans h.turn_mem.2.1, h.turn_mem.2.2⟩]
  set z₀ := M i θ₀ 0 with hz₀
  set s := σ / (4 * c) with hs
  have hs0 : s ≠ 0 := div_ne_zero (by rcases hσ with rfl | rfl <;> norm_num)
    (by linarith [h.pos])
  -- the window of the bend
  obtain ⟨w, hw, hwab, hρinj, φR, φL, gR, gL⟩ := exists_bend hX h.radius.smooth hd1 hd2 hdρ s
    (w₀ := min (θ₀ - a) (b - θ₀) / 2)
    (half_pos (lt_min (by linarith [hθab.1]) (by linarith [hθab.2])))
  have haw : a < θ₀ - w := by linarith [min_le_left (θ₀ - a) (b - θ₀)]
  have hwb : θ₀ + w < b := by linarith [min_le_right (θ₀ - a) (b - θ₀)]
  -- elsewhere the arc is not over the vertex
  obtain ⟨e, he, hfar⟩ : ∃ e > 0, ∀ θ ∈ Icc a b, θ ∉ Icc (θ₀ - w) (θ₀ + w) → e ≤ |X θ - z₀| := by
    have hK : IsCompact (Icc a b ∩ {θ | w ≤ |θ - θ₀|}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const
        (continuous_id.sub continuous_const).abs)
    obtain ⟨v, hv, hmin⟩ := hK.exists_isMinOn (f := fun θ => |X θ - z₀|)
      ⟨a, left_mem_Icc.2 h.turned.lt.le, by
        show w ≤ |a - θ₀|
        linarith [neg_le_abs (a - θ₀)]⟩
      (hX.continuous.sub continuous_const).abs.continuousOn
    refine ⟨|X v - z₀|, abs_pos.2 (sub_ne_zero.2 fun e' => ?_), fun θ hθ hout => hmin ⟨hθ, ?_⟩⟩
    · have := hv.2
      rw [mem_ofPred_eq, h.eq_turn_of_eq hθ₀ hv.1 e'] at this
      simp at this
      linarith
    · show w ≤ |θ - θ₀|
      by_contra hlt
      obtain ⟨h₁, h₂⟩ := abs_lt.1 (not_le.1 hlt)
      exact hout ⟨by linarith, by linarith⟩
  set g : ℝ → ℝ := fun θ => (X θ - X θ₀) ^ 2 * (1 + (ρ θ * s) ^ 2) with hg
  have hgc : Continuous g :=
    ((hX.continuous.sub continuous_const).pow 2).mul
      (continuous_const.add ((h.radius.smooth.continuous.mul continuous_const).pow 2))
  have hg0 : g θ₀ = 0 := by simp [hg]
  have hgl : 0 < g (θ₀ - w) :=
    hg0 ▸ gL (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  have hgr : 0 < g (θ₀ + w) :=
    hg0 ▸ gR (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  -- the radius and the arc
  obtain ⟨R, hR0, hR1, hRe, hRl, hRr⟩ : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ R < e ∧
      R ^ 2 < g (θ₀ - w) ∧ R ^ 2 < g (θ₀ + w) := by
    set m := min 1 (min e (min (g (θ₀ - w)) (g (θ₀ + w)))) with hm
    have hm0 : 0 < m := lt_min one_pos (lt_min he (lt_min hgl hgr))
    obtain ⟨h₁, h₂⟩ := le_min_iff.1 hm.le
    obtain ⟨h₂, h₃, h₄⟩ : m ≤ e ∧ m ≤ g (θ₀ - w) ∧ m ≤ g (θ₀ + w) := by
      simpa only [le_min_iff] using h₂
    have h₅ : (m / 2) ^ 2 ≤ m / 2 := pow_le_of_le_one (by linarith) (by linarith) two_ne_zero
    exact ⟨m / 2, half_pos hm0, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨lo, hi, hlow, hlo0, hhi0, hhiw, hglo, hghi, hgiff⟩ :=
    exists_sublevels hw hgc gR gL (y := R ^ 2) (by rw [hg0]; positivity) hRl hRr
  have hsubW : Icc lo hi ⊆ Icc (θ₀ - w) (θ₀ + w) := Icc_subset_Icc hlow.le hhiw.le
  have hρ4 : ∀ θ ∈ Icc a b, |ρ θ| ≤ 4 := fun θ hθ => by
    refine abs_le.2 ⟨?_, h.radius_le θ⟩
    rw [h.radius.eq_arc θ hθ]
    rcases eq_or_lt_of_le hθ.1 with rfl | h₁
    · simp [h.turned.axis_start]
    rcases eq_or_lt_of_le hθ.2 with rfl | h₂
    · simp [h.turned.axis_finish]
    linarith [h.turned.side θ ⟨h₁, h₂⟩]
  -- the bump
  set d := R / (2 * (1 + 4 * (|s| + 1))) with hd
  have hd0 : 0 < d := by positivity
  have hdR : d * (1 + 4 * (|s| + 1)) = R / 2 := by
    rw [hd]
    field_simp
  let β : ContDiffBump z₀ := ⟨d / 2, d, half_pos hd0, half_lt_self hd0⟩
  have hβ : ContDiff ℝ ∞ (β : ℝ → ℝ) := β.contDiff
  obtain ⟨B, hB⟩ := (hβ.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.deriv (𝕜 := ℝ) β.hasCompactSupport)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set δ := min d (min (|s| * (d / 2)) (|s| / (B + 1))) with hδ
  have hδ0 : 0 < δ := lt_min hd0 (lt_min (by positivity) (by positivity))
  have hnear : ∀ {θ y}, θ ∈ Icc a b → |X θ - z₀| < d → |y| ≤ (|s| + 1) * d →
      (X θ - z₀) ^ 2 + (ρ θ * y) ^ 2 < R ^ 2 := by
    intro θ y hθ hx hy
    have h₁ : |ρ θ * y| ≤ 4 * (|s| + 1) * d := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hρ4 θ hθ) hy (abs_nonneg _) (by norm_num)
    have h₂ : |X θ - z₀| + |ρ θ * y| < R := by linarith [hdR, h₁]
    have h₃ := pow_lt_pow_left₀ h₂ (add_nonneg (abs_nonneg _) (abs_nonneg _)) two_ne_zero
    rw [add_sq, sq_abs, sq_abs] at h₃
    linarith [mul_nonneg (abs_nonneg (X θ - z₀)) (abs_nonneg (ρ θ * y))]
  have hline : ∀ z, sideLine c σ z₀ z = s * (z - z₀) := fun z => by
    simp only [sideLine, hs]
    ring
  have hend : ∀ v ∈ Icc lo hi, g v = R ^ 2 → d ≤ |X v - z₀| := by
    intro v hv hgv
    by_contra hlt
    refine (hnear (Icc_subset_Icc (by linarith) (by linarith) hv) (not_le.1 hlt)
      (y := s * (X v - z₀)) ?_).ne ?_
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (not_le.1 hlt).le (abs_nonneg s)).trans (by linarith)
    · rw [← hgv]
      simp only [hg, hXdef, hz₀]
      ring
  refine ⟨β, hβ, β.pos_of_mem_ball (mem_ball_self hd0), R, lo, hi, δ,
    ⟨hR0, hR1, by linarith, hlo0, hhi0, by linarith, hδ0⟩, hρinj.mono hsubW,
    φR.mono (Icc_subset_Icc le_rfl hhiw.le), φL.mono (Icc_subset_Icc hlow.le le_rfl),
    fun u hu => ?_⟩
  have hus : |u / s| < d / 2 := by
    rw [abs_div, div_lt_iff₀ (abs_pos.2 hs0)]
    linarith [hu.trans_le ((min_le_right d _).trans (min_le_left _ _))]
  refine ⟨fun z => ?_, hus.trans_le (by linarith [hend lo (left_mem_Icc.2 (by linarith)) hglo]),
    hus.trans_le (by linarith [hend hi (right_mem_Icc.2 (by linarith)) hghi]), fun θ hθ => ?_⟩
  · have h₁ : β (z₀ - u / s) = 1 := β.one_of_mem_closedBall (by
      show z₀ - u / s ∈ closedBall z₀ (d / 2)
      rw [mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg]
      exact hus.le)
    have hu' : |u| * (B + 1) < |s| :=
      (lt_div_iff₀ (by positivity)).1
        (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [hline]
    exact bumpedLine_eq_zero_iff hs0 (hβ.differentiable (by simp))
      (fun z => (hB z).trans (by linarith)) hu' h₁ z
  rw [← pow_le_pow_iff_left₀ dist_nonneg hR0.le two_ne_zero,
    ← pow_lt_pow_iff_left₀ dist_nonneg hR0.le two_ne_zero, dist_sq_eq, h.sweptCurve_arc hθ]
  simp only [vertProj, hline]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  rcases lt_or_ge |X θ - z₀| d with hx | hx
  · -- over the bump all is inside
    have hW : θ ∈ Icc (θ₀ - w) (θ₀ + w) := by
      by_contra hout
      linarith [hfar θ hθ hout,
        le_mul_of_one_le_right hd0.le (show 1 ≤ 1 + 4 * (|s| + 1) by linarith [abs_nonneg s])]
    have hlz : |s * (X θ - z₀)| ≤ |s| * d := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hx.le (abs_nonneg s)
    have hub : |u * β (X θ)| ≤ d := by
      rw [abs_mul, abs_of_nonneg β.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg u) β.le_one).trans
        (hu.le.trans (min_le_left _ _))
    have hlt := hnear hθ hx (y := s * (X θ - z₀) + u * β (X θ))
      ((abs_add_le _ _).trans (by linarith))
    have hin : θ ∈ Ioo lo hi := (hgiff θ hW).2.1 (lt_of_eq_of_lt
      (by simp only [hg, hXdef, hz₀]; ring)
      (hnear hθ hx (y := s * (X θ - z₀)) (hlz.trans (by linarith))))
    exact ⟨iff_of_true hlt.le (Ioo_subset_Icc_self hin), iff_of_true hlt hin,
      fun h' => absurd hin h'⟩
  · -- elsewhere it is the line
    have hβ0 : β (X θ) = 0 := β.zero_of_le_dist (by rwa [Real.dist_eq])
    have hG : (X θ - z₀) ^ 2 + (ρ θ * (s * (X θ - z₀) + u * β (X θ))) ^ 2 = g θ := by
      rw [hβ0]
      simp only [hg, hXdef, hz₀]
      ring
    rw [hG]
    by_cases hW : θ ∈ Icc (θ₀ - w) (θ₀ + w)
    · exact ⟨(hgiff θ hW).1, (hgiff θ hW).2, fun _ => hβ0⟩
    · have hgt : R ^ 2 < g θ := by
        have h₁ : R ^ 2 < |X θ - z₀| ^ 2 :=
          pow_lt_pow_left₀ (hRe.trans_le (hfar θ hθ hW)) hR0.le two_ne_zero
        rw [sq_abs] at h₁
        exact (h₁.trans_le (le_add_of_nonneg_right (sq_nonneg _))).trans_eq hG
      have hnot : θ ∉ Icc lo hi := fun h' => hW (hsubW h')
      exact ⟨iff_of_false hgt.not_ge hnot,
        iff_of_false hgt.not_gt fun h' => hnot (Ioo_subset_Icc_self h'), fun _ => hβ0⟩

/-- **A turn is a kink.**  For a bump `β` at the vertex and small `u`, a round disc about the
vertex, free of the rest, meets each bumped shadow in one arc, outside which the positions agree,
and the shadows of `-η` and `η` differ there by a kink. -/
theorem exists_turnKink (hσ : σ = 1 ∨ σ = -1) {θ₀ : ℝ} (hθ₀ : θ₀ = θ₁ ∨ θ₀ = θ₂) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ 0 < β (M i θ₀ 0) ∧ ∃ R lo hi δ : ℝ,
      0 < R ∧ R < 1 ∧ a < lo ∧ lo < θ₀ ∧ θ₀ < hi ∧ hi < b ∧ 0 < δ ∧
      (∀ j θ, OffArc i a b j θ → R < dist (vertProj (M j θ)) !₂[M i θ₀ 0, 0]) ∧
      (∀ u, |u| < δ → ∀ j θ,
        (dist (vertProj (sweptCurve M i ρ σ
          (fun z => sideLine c σ (M i θ₀ 0) z + u * β z) j θ)) !₂[M i θ₀ 0, 0] ≤ R ↔
            OnArc i lo hi j θ) ∧
        (dist (vertProj (sweptCurve M i ρ σ
          (fun z => sideLine c σ (M i θ₀ 0) z + u * β z) j θ)) !₂[M i θ₀ 0, 0] < R ↔
            InArc i lo hi j θ) ∧
        (¬ InArc i lo hi j θ →
          sweptCurve M i ρ σ (fun z => sideLine c σ (M i θ₀ 0) z + u * β z) j θ =
            sweptCurve M i ρ σ (sideLine c σ (M i θ₀ 0)) j θ)) ∧
      ∀ η, η ≠ 0 → |η| < δ → ∀ (Q₀ Q₁ : Link (𝓡 3) Space n) (D₀ D₁ : PlaneDiagram n),
        (∀ j θ, Q₀ j θ = sweptCurve M i ρ σ
          (fun z => sideLine c σ (M i θ₀ 0) z + -η * β z) j θ) →
        (∀ j θ, Q₁ j θ = sweptCurve M i ρ σ
          (fun z => sideLine c σ (M i θ₀ 0) z + η * β z) j θ) →
        D₀.IsProjectionOf Q₀ → D₁.IsProjectionOf Q₁ →
        ∃ v t, D₀.AddsKink D₁ !₂[M i θ₀ 0, 0] R i lo hi v t ∨
          D₁.AddsKink D₀ !₂[M i θ₀ 0, 0] R i lo hi v t := by
  obtain ⟨β, hβ, hβ₀, R, lo, hi, δ, ⟨hR0, hR1, halo, hlo0, hhi0, hhib, hδ0⟩, hρinj, φR, φL,
    hu⟩ := h.exists_turnDisc hσ hθ₀
  set κ := deriv (deriv fun t => M i t 0) θ₀
  set s := σ / (4 * c)
  have hs0 : s ≠ 0 := div_ne_zero (by rcases hσ with rfl | rfl <;> norm_num)
    (by linarith [h.pos])
  have hκ0 : κ ≠ 0 := (h.turn_nondegenerate θ₀ hθ₀).2.1
  have hab : Icc lo hi ⊆ Icc a b := Icc_subset_Icc halo.le hhib.le
  have hX : Continuous fun t => M i t 0 :=
    (contDiff_euclidean.1 (M.contMDiff i).contDiff 0).continuous
  -- the rest is outside
  have hrest : ∀ j θ, OffArc i a b j θ → R < dist (vertProj (M j θ)) !₂[M i θ₀ 0, 0] := by
    intro j θ hθ
    refine lt_of_lt_of_le hR1 ?_
    refine le_trans ?_ (le_trans (Real.norm_eq_abs _).ge
      ((PiLp.norm_apply_le (vertProj (M j θ) - !₂[M i θ₀ 0, 0]) 0).trans_eq
        (dist_eq_norm _ _).symm))
    have h₁ : |M i θ₀ 0| - |M j θ 0| ≤ |M j θ 0 - M i θ₀ 0| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    simp [vertProj]
    linarith [h.abs_coord_le_one hθ 0, h.two_lt_abs_turn hθ₀]
  have hdisc := fun u (hsmall : |u| < δ) => h.disc_of_arc (σ := σ) hab hrest
    (r₀ := sideLine c σ (M i θ₀ 0))
    (r := fun z => sideLine c σ (M i θ₀ 0) z + u * β z) fun θ hθ =>
      ((hu u hsmall).2.2.2 θ hθ).imp_right fun h' => h'.imp_right fun h'' hθ' => by simp [h'' hθ']
  refine ⟨β, hβ, hβ₀, R, lo, hi, δ, hR0, hR1, halo, hlo0, hhi0, hhib, hδ0, hrest, hdisc,
    fun η hη hηδ Q₀ Q₁ D₀ D₁ hQ₀ hQ₁ hD₀ hD₁ => ?_⟩
  -- on the side of the bend there is a double point, on the other none
  have key : ∀ u, |u| < δ → |-u| < δ → 0 < κ * (-u / s) →
      ∀ {Q Q' : Link (𝓡 3) Space n} {D D' : PlaneDiagram n},
      (∀ j θ, Q j θ =
        sweptCurve M i ρ σ (fun z => sideLine c σ (M i θ₀ 0) z + -u * β z) j θ) →
      (∀ j θ, Q' j θ =
        sweptCurve M i ρ σ (fun z => sideLine c σ (M i θ₀ 0) z + u * β z) j θ) →
      D.IsProjectionOf Q → D'.IsProjectionOf Q' →
      ∃ v t, D.AddsKink D' !₂[M i θ₀ 0, 0] R i lo hi v t := by
    intro u hp hm hpos Q Q' D D' hQ hQ' hD hD'
    obtain ⟨hzero, hl, hr, -⟩ := hu u hp
    obtain ⟨v, t, hv, ht, hlt, ev, et, huniq⟩ := exists_bend_pair hX hlo0 hhi0 φR φL
      (y := M i θ₀ 0 - u / s) (by simpa [neg_div] using hpos) (by simpa using hl)
      (by simpa using hr)
    refine ⟨v, t, changedInDisc_of_agree (P := ![D, D']) (Q := ![Q, Q'])
      (Fin.forall_fin_two.2 ⟨hD, hD'⟩) (fun e j θ => ?_) (fun e j θ => ?_) (fun j θ hθ => ?_),
      eq_empty_of_forall_notMem fun ⟨x, y⟩ hxy => ?_, Set.ext fun ⟨x, y⟩ => ?_⟩
    · fin_cases e <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, mem_closedBall, hD.1, hD'.1, hQ, hQ']
      exacts [(hdisc _ hm j θ).1, (hdisc _ hp j θ).1]
    · fin_cases e <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, mem_ball, hD.1, hD'.1, hQ, hQ']
      exacts [(hdisc _ hm j θ).2.1, (hdisc _ hp j θ).2.1]
    · show Q j θ = Q' j θ
      rw [hQ, hQ', (hdisc _ hm j θ).2.2 hθ, (hdisc _ hp j θ).2.2 hθ]
    · obtain ⟨hx, -, -, e, -⟩ := (h.mem_arcSelfMeet_iff hD hQ hab hρinj (hu _ hm).1 x y).1 hxy
      refine bend_ne φR φL ?_ hx e
      rw [neg_div, sub_neg_eq_add, add_sub_cancel_left]
      rw [neg_div, mul_neg] at hpos
      linarith
    · rw [h.mem_arcSelfMeet_iff hD' hQ' hab hρinj hzero x y, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, hy, hxy, ex, ey⟩
        rcases huniq x hx ex with rfl | rfl <;> rcases huniq y hy ey with rfl | rfl
        exacts [absurd hxy (lt_irrefl _), ⟨rfl, rfl⟩, absurd hxy hlt.not_gt,
          absurd hxy (lt_irrefl _)]
      · rintro ⟨rfl, rfl⟩
        exact ⟨hv, ht, hlt, ev, et⟩
  have hηδ' : |-η| < δ := by rwa [abs_neg]
  rcases (show κ * (-η / s) ≠ 0 by simp [hκ0, hη, hs0]).lt_or_gt with hneg | hpos
  · obtain ⟨v, t, hk⟩ := key (-η) hηδ' (by rwa [neg_neg])
      (by rw [neg_neg]; rw [neg_div, mul_neg] at hneg; linarith) (Q := Q₁) (D := D₁)
      (by simpa using hQ₁) hQ₀ hD₁ hD₀
    exact ⟨v, t, .inr hk⟩
  · obtain ⟨v, t, hk⟩ := key η hηδ hηδ' hpos hQ₀ hQ₁ hD₀ hD₁
    exact ⟨v, t, .inl hk⟩

end IsSweepRest

open FloerLinks.MoveStep in
/-- A kink added either way has the arc of a first move. -/
theorem isMoveArcs_of_addsKink_or {n : ℕ} {i : Fin n} {D₀ D₁ : PlaneDiagram n}
    {o : EuclideanSpace ℝ (Fin 2)} {R lo hi v t : ℝ}
    (hk : D₀.AddsKink D₁ o R i lo hi v t ∨ D₁.AddsKink D₀ o R i lo hi v t) :
    IsMoveArcs ![D₀, D₁] o R (fun _ : Fin 1 => i) (fun _ => lo) (fun _ => hi) :=
  hk.elim exists_isMoveArcs_kink fun h' => by
    simpa using (exists_isMoveArcs_kink h').swap (by norm_num)

end FloerLinks.Sweep

end
