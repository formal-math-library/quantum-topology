/-
The drawn surface in frame coordinates along the edges and over the boxes' first axes.
-/
import Canon.Knot.StateSurface.Proofs.Model.Frames
import Canon.Knot.StateSurface.Proofs.Model.EdgeSection
import Canon.Knot.StateSurface.Proofs.Model.OverSection

/-!
# Single points in the standard frame

Where the frame is the standard one `(A, B) = (-1, 0)`, so that `r` is the drop below the link and
`-s` the lateral coordinate, the drawn surface has single points in frame coordinates: along the
edges outside the boxes and along the overcrossing arcs.

## Main definition

* `SkeinStructure.StateSurface.BoxSystem.HasSinglePoints`

## Main results

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.hasSinglePoints_edge`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.hasSinglePoints_over`
-/

open Set Filter Topology Metric
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

variable {n : ℕ} {D : PlaneDiagram n}

namespace BoxSystem

variable (X : BoxSystem D)
  (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
  (A B : Fin n → ℝ → ℝ)

/-- Near the parameter `t₀` of a component a set has **single points** in frame coordinates: it
lies in `r ≥ 0`, meets a short line `r = const` once at most and, for small `r ≥ 0`, near the
link. -/
def HasSinglePoints (F : Set (EuclideanSpace ℝ (Fin 3))) (i : Fin n) (t₀ : ℝ) : Prop :=
  (∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 (t₀, 0, 0, 0),
    X.framePoint L A B i p.1 p.2.1 p.2.2.1 ∈ F → 0 ≤ p.2.1 ∧
      (X.framePoint L A B i p.1 p.2.1 p.2.2.2 ∈ F → p.2.2.1 = p.2.2.2)) ∧
    ∀ ρ > 0, ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, 0),
      0 ≤ p.2 → ∃ s, |s| ≤ ρ ∧ X.framePoint L A B i p.1 p.2 s ∈ F

variable {X L A B}

/-- An adapted exterior from single points at all parameters. -/
theorem exists_isExteriorAdaptedTo_of_hasSinglePoints (hL : D.IsProjectionOf L)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i))
    (hAper : ∀ i, Function.Periodic (A i) (2 * Real.pi))
    (hBper : ∀ i, Function.Periodic (B i) (2 * Real.pi))
    (hAB : ∀ i t, A i t ^ 2 + B i t ^ 2 ≠ 0)
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F)
    (h : ∀ i t₀, X.HasSinglePoints L A B F i t₀) :
    ∃ E, L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E :=
  X.exists_isExteriorAdaptedTo_of_frames hL hA hB hAper hBper hAB hF (fun i t₀ => (h i t₀).1)
    fun i t₀ => (h i t₀).2

/-- A parameter inside the boxes runs along an axis of one of them. -/
theorem exists_axis_of_mem_boxes {i : Fin n} {t : ℝ} (h : D i t ∈ ⋃ x, X.box x '' square) :
    ∃ x : D.crossings, ∃ u ∈ Icc (-1 : ℝ) 1,
      SameParam i (X.overComp x) t (X.overParam x + X.unit * u) ∨
        SameParam i (X.underComp x) t (X.underParam x + X.sgn x * (X.unit * u)) := by
  obtain ⟨x, p, hp, he⟩ := mem_iUnion.1 h
  rcases X.axes_of_mem x (square_subset_wide hp) he.symm with ⟨-, hs⟩ | ⟨-, hs⟩
  · exact ⟨x, p.1, hp.1, Or.inl hs⟩
  · exact ⟨x, p.2, hp.2, Or.inr hs⟩

namespace StateDiscs

variable (S : X.StateDiscs) {δ : ℝ}

/-- Where the frame is standard the drawn surface has single points along the edges. -/
theorem hasSinglePoints_edge
    (hflat : ∀ i r, (∀ x : D.crossings, D i r ∉ X.box x '' square) → L i r = lift (D i r) 0)
    {i : Fin n} {t₀ : ℝ} (h : D i t₀ ∉ ⋃ x, X.box x '' square)
    (hAB : ∀ᶠ t in 𝓝 t₀, A i t = -1 ∧ B i t = 0) :
    X.HasSinglePoints L A B (S.surface δ) i t₀ := by
  obtain ⟨hu, he⟩ := S.edge_section (δ := δ) h
  have hpt : ∀ᶠ t in 𝓝 t₀, ∀ r s,
      X.framePoint L A B i t r s = lift (X.lateral i t (-s)) (-r) := by
    filter_upwards [hAB, (D.contDiff i).continuous.continuousAt.eventually
      (X.isCompact_boxes.isClosed.isOpen_compl.mem_nhds h)] with t ht hout r s
    have hz : L i t = lift (D i t) 0 := hflat i t fun x hx => hout (mem_iUnion.2 ⟨x, hx⟩)
    simp [framePoint, ht.1, ht.2, hz, lift]
  refine ⟨?_, fun ρ hρ => ?_⟩
  · have hmap : Tendsto (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, -p.2.2.1, -p.2.2.2, -p.2.1))
        (𝓝 (t₀, 0, 0, 0)) (𝓝 (t₀, 0, 0, 0)) :=
      (Continuous.prodMk continuous_fst (by fun_prop)).tendsto' _ _ (by simp)
    filter_upwards [hmap.eventually hu, continuous_fst.continuousAt.eventually hpt] with p hp hq hm
    rw [hq] at hm
    refine ⟨neg_nonpos.1 (hp hm).1, fun hm' => ?_⟩
    rw [hq] at hm'
    exact neg_inj.1 ((hp hm).2 hm')
  · have hmap : Tendsto (fun p : ℝ × ℝ => (p.1, -p.2)) (𝓝 (t₀, 0)) (𝓝 (t₀, 0)) :=
      (Continuous.prodMk continuous_fst (by fun_prop)).tendsto' _ _ (by simp)
    filter_upwards [hmap.eventually (he ρ hρ), continuous_fst.continuousAt.eventually hpt]
      with p hp hq h0
    obtain ⟨w, hw, hm⟩ := hp (neg_nonpos.2 h0)
    exact ⟨-w, by rwa [abs_neg], by rwa [hq, neg_neg]⟩

/-- Where the frame is standard the drawn surface has single points along the overcrossing
arcs. -/
theorem hasSinglePoints_over (hδ : 0 < δ)
    (hax : ∀ x : D.crossings, ∀ u : ℝ, |u| ≤ 2 →
      L (X.overComp x) (X.overParam x + X.unit * u) = lift (X.box x (u, 0)) (δ * profile u))
    (x : D.crossings) {t₀ u₀ : ℝ} {k : ℤ} (hu₀ : |u₀| < 3 / 2)
    (ht₀ : t₀ = X.overParam x + X.unit * u₀ + k * (2 * Real.pi))
    (hAB : ∀ᶠ t in 𝓝 t₀, A (X.overComp x) t = -1 ∧ B (X.overComp x) t = 0) :
    X.HasSinglePoints L A B (S.surface δ) (X.overComp x) t₀ := by
  have he := X.unit_pos.ne'
  set φ : ℝ → ℝ := fun t => (t - X.overParam x - k * (2 * Real.pi)) / X.unit with hφ
  have hφc : Continuous φ := by fun_prop
  have hφ0 : φ t₀ = u₀ := by rw [hφ, ht₀]; field_simp; ring
  have hpt : ∀ᶠ t in 𝓝 t₀, ∀ r s, X.framePoint L A B (X.overComp x) t r s =
      lift (X.box x (φ t, -s / X.unit)) (δ * profile (φ t) - r) := by
    filter_upwards [hAB, ((hφc.abs).tendsto' t₀ |u₀| (by rw [hφ0])).eventually_lt_const hu₀]
      with t ht hlt r s
    have e : X.overParam x + X.unit * φ t + k * (2 * Real.pi) = t := by
      simp only [φ]
      field_simp
      ring
    have hz : L (X.overComp x) t 2 = δ * profile (φ t) := by
      have h := (L.periodic (X.overComp x)).int_mul k (X.overParam x + X.unit * φ t)
      rw [e] at h
      rw [h, hax x _ (by linarith)]
      simp [lift]
    have hlat : X.lateral (X.overComp x) t (-s) = X.box x (φ t, -s / X.unit) := by
      have h := (X.lateral_periodic (X.overComp x) (-s)).int_mul k (X.overParam x + X.unit * φ t)
      simp only [e] at h
      rw [h, X.lateral_over x hlt.le]
    simp [framePoint, ht.1, ht.2, hz, hlat, sub_eq_add_neg]
  refine ⟨?_, fun ρ hρ => ?_⟩
  · have h1 : Tendsto (fun p : ℝ × ℝ × ℝ × ℝ =>
        (φ p.1, -p.2.2.1 / X.unit, δ * profile (φ p.1) - p.2.1)) (𝓝 (t₀, 0, 0, 0))
        (𝓝 (u₀, 0, δ * profile u₀)) :=
      Continuous.tendsto' (by
        have := contDiff_profile.continuous
        fun_prop) _ _ (by simp [hφ0])
    have h2 : Tendsto (fun p : ℝ × ℝ × ℝ × ℝ =>
        (φ p.1, -p.2.2.1 / X.unit, -p.2.2.2 / X.unit, δ * profile (φ p.1) - p.2.1))
        (𝓝 (t₀, 0, 0, 0)) (𝓝 (u₀, 0, 0, δ * profile u₀)) :=
      Continuous.tendsto' (by
        have := contDiff_profile.continuous
        fun_prop) _ _ (by simp [hφ0])
    filter_upwards [h1.eventually (S.eventually_le_over hδ x hu₀),
      h2.eventually (S.eventually_eq_over hδ x hu₀), continuous_fst.continuousAt.eventually hpt]
      with p hle heq hq hm
    rw [hq] at hm
    refine ⟨by linarith [hle hm], fun hm' => ?_⟩
    rw [hq] at hm'
    have := heq hm hm'
    field_simp at this
    linarith
  · have h1 : Tendsto (fun p : ℝ × ℝ => (φ p.1, p.2)) (𝓝 (t₀, 0)) (𝓝 (u₀, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [hφ0])
    filter_upwards [h1.eventually (S.eventually_exists_over hδ x hu₀ (div_pos hρ X.unit_pos)),
      continuous_fst.continuousAt.eventually hpt] with p hp hq h0
    obtain ⟨v, hv, hm⟩ := hp h0
    refine ⟨-(X.unit * v), ?_, ?_⟩
    · rw [abs_neg, abs_mul, abs_of_pos X.unit_pos]
      rwa [le_div_iff₀' X.unit_pos] at hv
    · rwa [hq, neg_neg, mul_div_cancel_left₀ _ he]

end StateDiscs

end BoxSystem

end SkeinStructure.StateSurface
