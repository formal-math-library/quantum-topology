import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.OrbitJet
import Canon.CobordismLow.DimensionTwo.Proofs.Engine.Step
import Canon.Lemmas.CobordismLow.Generic.FiniteOrder

/-!
# The time component of the second vector on a box of orbits

On a box of orbits the time component of the second vector is a family of functions on lines,
whose derivatives along the lines are the derivatives of the last time along the second vector.
So validity of this family is validity along orbits, and where these derivatives do not all vanish
its zeros on each line are finite in number.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.OrbitBox.velocity`.

## Main results

* `CobordismLow.DimensionTwo.Framed.OrbitBox.iteratedDeriv_velocity`.
* `CobordismLow.DimensionTwo.Framed.OrbitBox.isValidPoint_velocity_iff`.
* `CobordismLow.DimensionTwo.Framed.OrbitBox.volume_velocity_zeros`: null zero sets.
-/

open Set Metric Filter MeasureTheory Canon.Bordism
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}

/-- The time component of the second vector in the coordinates of the box. -/
def OrbitBox.velocity (B : OrbitBox x W f) (q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len) : ℝ :=
  (f (B.chart q, q.2) 1).2 1

/-- The derivatives along the lines of the time component are the derivatives of the last time
along the second vector. -/
theorem OrbitBox.iteratedDeriv_velocity (B : OrbitBox x W f) (hf : IsFrameExtension x W f)
    {q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len} (hq : q ∈ ball 0 B.radius ×ˢ B.params) (i : ℕ) :
    iteratedDeriv i (fun u ↦ B.velocity ((u, q.1.2), q.2)) q.1.1 =
      lieIter (fun p ↦ f p 1) lastTimeCoord (1 + i) (B.chart q, q.2) := by
  obtain ⟨hqb, hqp⟩ := hq
  simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at hqb
  have hb : ∀ u ∈ Ioo (-B.radius) B.radius, (u, q.1.2) ∈ ball (0 : ℝ × ℝ) B.radius :=
    fun u hu ↦ mem_ball_zero_iff.2 (max_lt (abs_lt.2 hu) hqb.2)
  have h := iteratedDeriv_comp_eq_lieIter (isSmoothAlongFibres_lastTimeCoord W)
    (hf.2.1.comp_left (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Coords N) 1)) hf.1
    isOpen_Ioo (γ := fun u ↦ B.chart ((u, q.1.2), q.2))
    (fun u hu ↦ B.domain_subset (B.mem_domain _ ⟨hb u hu, hqp⟩))
    (fun u hu ↦ B.hasDerivAt_line (hb u hu) hqp) 1 i (abs_lt.1 hqb.1)
  refine Eq.trans ?_ h
  congr 1
  funext u
  exact (lieIter_lastTimeCoord f _).1.symm

/-- The time component on a box is smooth along fibres. -/
theorem OrbitBox.isSmoothAlongFibres_velocity (B : OrbitBox x W f) (hf : IsFrameExtension x W f) :
    IsSmoothAlongFibres B.velocity (ball 0 B.radius ×ˢ B.params) :=
  have hv := (hf.2.1.comp_left
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Coords N) 1))
  ((hv.comp_left (lastTimeLinear N)).comp B.isSmoothAlongFibres_chart
      (isOpen_ball.prod B.isOpen_params) hf.1 fun q hq ↦ B.domain_subset (B.mem_domain q hq))

/-- Validity of the time component on a box, with the label on the second vector, is validity
along orbits at the point of the chart. -/
theorem OrbitBox.isValidPoint_velocity_iff (B : OrbitBox x W f) (hf : IsFrameExtension x W f)
    {q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len} (hq : q ∈ ball 0 B.radius ×ˢ B.params)
    {g : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ}
    (hg : g q = (value x ⟨inclPoint N (B.chart q, q.2), B.mem_total q hq⟩).2.2) :
    IsValidPoint B.velocity g q ↔ IsOrbitValidAt x f (B.chart q, q.2) := by
  have h := B.iteratedDeriv_velocity hf hq
  obtain ⟨e₁, e₂, e₃⟩ := lieIter_lastTimeCoord f (B.chart q, q.2)
  have h₁ := h 1
  have h₂ := h 2
  rw [iteratedDeriv_one] at h₁
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h₂
  simp only [IsValidPoint, IsValidAt, IsOrbitValidAt, h₁, h₂, hg, e₂, e₃,
    forall_prop_of_true (B.mem_total q hq)]
  rfl

/-- Where some derivative of the last time along the second vector, of order from one to `r + 1`,
is not zero, the zeros of the time component on each line are a null set. -/
theorem OrbitBox.volume_velocity_zeros (B : OrbitBox x W f) (hf : IsFrameExtension x W f)
    {R : ℝ} (hR : R < B.radius) {P₁ : Set (Canon.TopologicalSimplex b.len)} (hP : P₁ ⊆ B.params)
    {r : ℕ} (h : ∀ q ∈ B.square R P₁,
      ∃ i ≤ r, lieIter (fun p ↦ f p 1) lastTimeCoord (i + 1) q ≠ 0)
    {y : ℝ} (hy : y ∈ Icc (-R) R) {p : Canon.TopologicalSimplex b.len} (hp : p ∈ P₁) :
    volume {s | s ∈ Icc (-R) R ∧ B.velocity ((s, y), p) = 0} = 0 := by
  rcases lt_or_ge R 0 with hR₀ | hR₀
  · exact absurd (hy.1.trans hy.2) (by linarith)
  obtain ⟨R', hRR', hR'⟩ := exists_between hR
  obtain ⟨R'', hR'', hR''ρ⟩ := exists_between hR'
  let χ : ContDiffBump (0 : ℝ) := ⟨R', R'', by linarith, hR''⟩
  have hball : ∀ u, |u| ≤ R'' → ((u, y), p) ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params :=
    fun u hu ↦ ⟨mem_ball_zero_iff.2 (max_lt (hu.trans_lt hR''ρ)
      ((abs_le.2 hy).trans_lt (by linarith))), hP hp⟩
  let φ : ℝ → ℝ := fun u ↦ χ u * B.velocity ((u, y), p)
  have hφ : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.2 fun u ↦ by
    rcases le_or_gt |u| R'' with hu | hu
    · have hv := (B.isSmoothAlongFibres_velocity hf).1 _ (hball u hu)
      have hc : ContDiffAt ℝ ∞ (fun u : ℝ ↦ (u, y)) u := contDiffAt_id.prodMk contDiffAt_const
      exact χ.contDiff.contDiffAt.mul (hv.comp (f := fun u : ℝ ↦ (u, y)) u hc)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with v hv
      exact mul_eq_zero_of_left (χ.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact hv.le)) _
  have heq : ∀ s ∈ Icc (-R) R, φ =ᶠ[𝓝 s] fun u ↦ B.velocity ((u, y), p) := fun s hs ↦ by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
      ((abs_le.2 hs).trans_lt hRR')] with u hu
    have : χ u = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hu.le)
    simp [φ, this]
  refine Set.Finite.measure_zero (Finite.subset (finite_zeros_of_exists_iteratedDeriv_ne_zero
    (f := φ) (r := r) (hφ.of_le (mod_cast le_top)) isCompact_Icc fun s hs _ ↦ ?_) fun s hs ↦
      ⟨hs.1, ((heq s hs.1).eq_of_nhds).trans hs.2⟩) _
  have hb : ((s, y), p) ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params :=
    hball s ((abs_le.2 hs).trans (by linarith))
  obtain ⟨i, hi, hne⟩ := h (B.chart ((s, y), p), p)
    ⟨((s, y), p), ⟨mem_closedBall_zero_iff.2 (max_le (abs_le.2 hs) (abs_le.2 hy)), hp⟩, rfl⟩
  refine ⟨i, hi, ?_⟩
  rw [(heq s hs).iteratedDeriv_eq i, B.iteratedDeriv_velocity hf hb i, add_comm 1 i]
  exact hne

end CobordismLow.DimensionTwo.Framed
