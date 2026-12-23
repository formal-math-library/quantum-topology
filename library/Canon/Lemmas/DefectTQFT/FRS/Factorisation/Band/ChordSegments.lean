/-
The edge in the uncut sheet as a curve.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.StripNet

/-!
# The curve of the edge

What the collar moves onto the graph of the height is a curve with the sideways coordinate as
parameter; its restrictions are the rays and segments of the picture.

## Main definitions

* `DefectTQFT.FRS.edgeCurve f c b e right`: the curve, seen from one end.

## Main results

* `DefectTQFT.FRS.IsChordCollar.contMDiffOn_edgeCurve`: it is smooth.
* `DefectTQFT.FRS.IsChordCollar.exists_hasMFDerivWithinAt_edgeCurve`: it is regular.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open CapModel (side_mul_self)
open Net (Plane)

/-- The point moved onto the edge at the sideways coordinate `t`, seen from one end. -/
def edgeCurve {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    (f : ℝ × ℝ → X) (c : BoundaryCollar X) (b : ℝ) (e : ℝ → ℝ) (right : Bool) (t : ℝ) : X :=
  c.unpush (stripDraw f b right !₂[t, edgeHeightFrom e right t])

/-- The graph seen from an end is the graph. -/
theorem stripDraw_graph {α : Type*} (f : ℝ × ℝ → α) (b : ℝ) (e : ℝ → ℝ) (right : Bool) (t : ℝ) :
    stripDraw f b right !₂[t, edgeHeightFrom e right t] =
      f (stripPoint b (20 + side right * t, e (20 + side right * t))) := by
  simp [stripDraw, edgeHeightFrom, ← _root_.mul_assoc, side_mul_self]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {c : BoundaryCollar X.carrier} {r : ℝ → ℝ} {a φ₁ b : ℝ}

namespace IsChordCollar

variable (hc : IsChordCollar f c r a φ₁) (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε)
  (hf : IsIntervalCollar X f ε M N) (hb : b ∈ Ioc 0 (φ₁ / 100))
  {e : ℝ → ℝ} (he : IsEdgeHeight e) (right : Bool) {t : ℝ}

omit [BraidedCategory C] [MonObj A] in
include he in
theorem abs_edgeHeightFrom_le : |edgeHeightFrom e right t| ≤ 80 := by
  linarith [he.abs_from_lt right t]

include hc hr hφ₁ hf hb he in
/-- The curve is moved onto the graph. -/
theorem push_edgeCurve (ht : t ∈ Icc (-10 : ℝ) 10) :
    c.push (edgeCurve f c b e right t) = stripDraw f b right !₂[t, edgeHeightFrom e right t] :=
  c.push_unpush (hc.depth_stripDraw hr hφ₁ hf hb right (z := !₂[t, edgeHeightFrom e right t])
    (abs_le.2 ht) (abs_edgeHeightFrom_le he right)).1

omit [BraidedCategory C] [MonObj A] in
include he in
theorem mapsTo_graph :
    MapsTo (fun t => (!₂[t, edgeHeightFrom e right t] : Plane)) (Icc (-10) 10) stripWindow :=
  fun t ht => ⟨show |t| < 13 from (abs_le.2 ht).trans_lt (by norm_num),
    show |edgeHeightFrom e right t| < 81 from (he.abs_from_lt right t).trans (by norm_num)⟩

omit [BraidedCategory C] [MonObj A] in
include he in
theorem contDiff_graph :
    ContDiff ℝ ∞ fun t => (!₂[t, edgeHeightFrom e right t] : Plane) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact contDiff_id
  · exact he.contDiff_from right

include hc hr hφ₁ hf hb he in
/-- **The curve is smooth.** -/
theorem contMDiffOn_edgeCurve :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (edgeCurve f c b e right) (Icc (-10) 10) := fun t ht =>
  c.contMDiffWithinAt_unpush
    (((stripDrawing hφ₁ hf hb right).1.smooth.comp (contDiff_graph he right).contMDiff.contMDiffOn
      (mapsTo_graph he right)) t ht)
    (fun t ht => (hc.depth_stripDraw hr hφ₁ hf hb right (z := !₂[t, edgeHeightFrom e right t])
      (abs_le.2 ht) (abs_edgeHeightFrom_le he right)).1) ht

include hc hr hφ₁ hf hb he in
/-- **The curve is regular.** -/
theorem exists_hasMFDerivWithinAt_edgeCurve (ht : t ∈ Icc (-10 : ℝ) 10) :
    ∃ D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), Function.Injective D ∧
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (edgeCurve f c b e right) (Icc (-10) 10) t D := by
  obtain ⟨hD, -⟩ := stripDrawing hφ₁ hf hb right
  set g : ℝ → Plane := fun t => !₂[t, edgeHeightFrom e right t] with hg
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-10 : ℝ) 10) t :=
    ((uniqueDiffOn_Icc (by norm_num)) t ht).uniqueMDiffWithinAt
  have hgd := ((contDiff_graph he right).differentiable (by simp) t).hasFDerivAt
  have hginj : Function.Injective (fderiv ℝ g t) := by
    have h0 : (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)).comp (fderiv ℝ g t) =
        ContinuousLinearMap.id ℝ ℝ := by
      have hp : HasFDerivAt (fun z : Plane => z 0)
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)) (g t) :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)).hasFDerivAt
      exact (hp.comp t hgd).unique (hasFDerivAt_id t)
    intro x y h
    have := congrArg (fun L : ℝ →L[ℝ] ℝ => (L x, L y)) h0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Prod.mk.injEq] at this
    rw [← this.1, ← this.2, h]
  have hd := (hD.hasMFDerivWithinAt (mapsTo_graph he right ht)).comp t
    hgd.hasMFDerivAt.hasMFDerivWithinAt (mapsTo_graph he right)
  have hdepth : ∀ t ∈ Icc (-10 : ℝ) 10, 1 ≤ c.depth ((stripDraw f b right ∘ g) t) := fun t ht =>
    (hc.depth_stripDraw hr hφ₁ hf hb right (z := g t) (abs_le.2 ht)
      (abs_edgeHeightFrom_le he right)).1
  refine ⟨_, c.injective_mfderivWithin_unpush ((hD.smooth.comp
      (contDiff_graph he right).contMDiff.contMDiffOn (mapsTo_graph he right)) t ht)
    hdepth ht hu ?_,
    (((hc.contMDiffOn_edgeCurve hr hφ₁ hf hb he right) t ht).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt⟩
  rw [hd.mfderivWithin hu]
  exact (hD.injective_drawDeriv (mapsTo_graph he right ht)).comp hginj

variable {G : Set X.carrier}
  (hG : ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → (f z ∈ G ↔ f z ∈ (𝓡∂ 2).boundary X.carrier ∨
    ∃ u ∈ Icc (10 : ℝ) 30, c.push (f z) = f (stripPoint b (u, e u))))

include hc hr hφ₁ hf hb hG he in
/-- The curve is in the set, and on the boundary only at the ends. -/
theorem edgeCurve_mem (ht : t ∈ Icc (-10 : ℝ) 10) :
    edgeCurve f c b e right t ∈ G ∧
      (edgeCurve f c b e right t ∈ (𝓡∂ 2).boundary X.carrier ↔ |t| = 10) := by
  have h := hc.mem_iff hr hφ₁ hf hb hG he (hc.push_edgeCurve hr hφ₁ hf hb he right ht)
    (abs_le.2 ht) (abs_edgeHeightFrom_le he right)
  exact ⟨h.1.2 (Or.inr rfl), h.2⟩

include hc hr hφ₁ hf hb he in
/-- Where the curve meets a drawing from an end, the sideways coordinates agree. -/
theorem side_mul_eq_of_edgeCurve {right' : Bool} (ht : t ∈ Icc (-10 : ℝ) 10) {z : Plane}
    (hz : z ∈ stripWindow) (h : c.push (edgeCurve f c b e right t) = stripDraw f b right' z) :
    side right * t = side right' * z 0 := by
  rw [hc.push_edgeCurve hr hφ₁ hf hb he right ht] at h
  simpa using congrArg (fun w : Plane => w 0)
    (smul_eq_of_stripDraw_eq hφ₁ hf hb (mapsTo_graph he right ht) hz h)

include hc hr hφ₁ hf hb he in
theorem injOn_edgeCurve : InjOn (edgeCurve f c b e right) (Icc (-10) 10) := fun t ht t' ht' h => by
  have h' := congrArg c.push h
  rw [hc.push_edgeCurve hr hφ₁ hf hb he right ht'] at h'
  exact mul_left_cancel₀ (by cases right <;> simp [side] : side right ≠ 0)
    (hc.side_mul_eq_of_edgeCurve hr hφ₁ hf hb he right ht (mapsTo_graph he right ht') h')

end IsChordCollar

end DefectTQFT.FRS

end
