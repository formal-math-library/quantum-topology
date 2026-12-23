import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.PlaneChart
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Shift

/-!
# Boxes around sheets

A sheet box is a box of orbits of the second vector such that, on the closed square of three
quarters of its size over the marked parameters, the second orbit derivative of the last time has
one sign, the label on the second vector is not zero where that sign is negative, and the orbit
derivative of the last time changes sign between the two middle heights on every line.  In the
coordinates `(X, v)` the last time is then a fold family inside: it has one sheet.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.SheetBox`, `SheetBox.inside`.

## Main results

* `CobordismLow.DimensionTwo.Framed.SheetBox.dirDeriv_time`, `dirDeriv_dirDeriv_time`.
* `CobordismLow.DimensionTwo.Framed.SheetBox.isFoldFamily_time`, `abs_foldPoint_lt`.
-/

open CategoryTheory Set Filter Metric Canon.Bordism
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- A box of orbits with one sheet of vertically critical points. -/
structure SheetBox (x : StructuredFamily (fieldStructure labelType) m k b)
    (W : Set (Coords N × Canon.TopologicalSimplex b.len))
    (f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N)
    extends OrbitBox x W f where
  /-- The sign of the second orbit derivative. -/
  sign : ℝ
  sign_eq : sign = 1 ∨ sign = -1
  curved : ∀ q (_ : q ∈ closedBall 0 (3 * radius / 4) ×ˢ coreParams),
    0 < sign * orbitSecond f (chart q, q.2)
  label_ne_zero : sign = -1 → ∀ q (_ : q ∈ closedBall 0 (3 * radius / 4) ×ˢ coreParams),
    ∀ h : inclPoint N (chart q, q.2) ∈ x.family.total, (value x ⟨_, h⟩).2.2 ≠ 0
  edges : ∀ (X : ℝ) (_ : X ∈ Icc (-(3 * radius / 4)) (3 * radius / 4)), ∀ p ∈ coreParams,
    sign * (f (chart ((-(radius / 2), X), p), p) 1).2 1 < 0 ∧
      0 < sign * (f (chart ((radius / 2, X), p), p) 1).2 1

variable {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}

namespace SheetBox

variable (B : SheetBox x W f)

/-- Along the lines the derivative of the last time is the time component of the second vector. -/
theorem dirDeriv_time (hf : IsFrameExtension x W f)
    {q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len} (hq : q ∈ ball 0 B.radius ×ˢ B.params) :
    dirDeriv B.time (0, 1) q = (f (B.planeChart q, q.2) 1).2 1 :=
  (B.mixedPartial_time hf hq EventuallyEq.rfl).1

/-- The second derivative along the lines is the second orbit derivative. -/
theorem dirDeriv_dirDeriv_time (hf : IsFrameExtension x W f)
    {q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len} (hq : q ∈ ball 0 B.radius ×ˢ B.params) :
    dirDeriv (dirDeriv B.time (0, 1)) (0, 1) q = orbitSecond f (B.planeChart q, q.2) :=
  (B.mixedPartial_time hf hq EventuallyEq.rfl).2.1

/-- The open square of three quarters over the inner marked parameters. -/
def inside : Set ((ℝ × ℝ) × Canon.TopologicalSimplex b.len) :=
  ball 0 (3 * B.radius / 4) ×ˢ interior B.coreParams

/-- The inside is open. -/
theorem isOpen_inside : IsOpen B.inside :=
  isOpen_ball.prod isOpen_interior

/-- The inside lies in the domain of the chart. -/
theorem inside_subset : B.inside ⊆ ball 0 B.radius ×ˢ B.params :=
  prod_mono (ball_subset_ball (by linarith [B.radius_pos]))
    (interior_subset.trans B.coreParams_subset)

/-- Membership in the inside. -/
theorem mem_inside_iff {X v : ℝ} {p : Canon.TopologicalSimplex b.len} :
    ((X, v), p) ∈ B.inside ↔ X ∈ Ioo (-(3 * B.radius / 4)) (3 * B.radius / 4) ∧
      v ∈ Ioo (-(3 * B.radius / 4)) (3 * B.radius / 4) ∧ p ∈ interior B.coreParams := by
  simp only [inside, mem_prod, mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
    abs_lt, mem_Ioo, and_assoc]

/-- **One sheet.** The last time in a sheet box is a fold family inside. -/
theorem isFoldFamily_time (hf : IsFrameExtension x W f) :
    IsFoldFamily B.time B.inside B.sign where
  isOpen := B.isOpen_inside
  ordConnected X p := ⟨fun a ha c hc y hy ↦ by
    simp only [mem_ofPred_eq, B.mem_inside_iff] at ha hc ⊢
    exact ⟨ha.1, ⟨ha.2.1.1.trans_le hy.1, hy.2.trans_lt hc.2.1.2⟩, ha.2.2⟩⟩
  smooth := B.isSmoothAlongFibres_time.mono B.inside_subset
  sign := B.sign_eq
  curved q hq := by
    rw [B.dirDeriv_dirDeriv_time hf (B.inside_subset hq)]
    refine B.curved (q.1.swap, q.2) ⟨?_, interior_subset hq.2⟩
    have h := hq.1
    simp only [mem_ball_zero_iff, mem_closedBall_zero_iff, Prod.norm_def, Prod.fst_swap,
      Prod.snd_swap] at h ⊢
    rw [max_comm]
    exact h.le
  exists_zero q hq := by
    obtain ⟨⟨X, v₀⟩, p⟩ := q
    obtain ⟨hX, -, hp⟩ := B.mem_inside_iff.1 hq
    have hr := B.radius_pos
    have hmem : ∀ v ∈ Icc (-(B.radius / 2)) (B.radius / 2), ((X, v), p) ∈ B.inside := fun v hv ↦
      B.mem_inside_iff.2 ⟨hX, ⟨by linarith [hv.1], by linarith [hv.2]⟩, hp⟩
    have hcont : ContinuousOn (fun v ↦ B.sign * dirDeriv B.time (0, 1) ((X, v), p))
        (Icc (-(B.radius / 2)) (B.radius / 2)) :=
      continuousOn_const.mul ((isSmoothAlongFibres_dirDeriv B.isOpen_inside
        (B.isSmoothAlongFibres_time.mono B.inside_subset) (0, 1)).continuousOn.comp
          (by fun_prop) hmem)
    obtain ⟨h₁, h₂⟩ := B.edges X (Ioo_subset_Icc_self hX) p (interior_subset hp)
    obtain ⟨v, hv, he⟩ := intermediate_value_Icc (by linarith) hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by
        rw [B.dirDeriv_time hf (B.inside_subset (hmem _ ⟨le_rfl, by linarith⟩))]; exact h₁.le, by
        rw [B.dirDeriv_time hf (B.inside_subset (hmem _ ⟨by linarith, le_rfl⟩))]; exact h₂.le⟩)
    refine ⟨v, hmem v hv, (mul_eq_zero.1 he).resolve_left ?_⟩
    rcases B.sign_eq with e | e <;> norm_num [e]

/-- The sheet runs between the middle heights. -/
theorem abs_foldPoint_lt (hf : IsFrameExtension x W f) {X : ℝ}
    (hX : X ∈ Ioo (-(3 * B.radius / 4)) (3 * B.radius / 4))
    {p : Canon.TopologicalSimplex b.len} (hp : p ∈ interior B.coreParams) :
    |IsFoldFamily.foldPoint B.time B.inside (X, p)| < B.radius / 2 := by
  have h := B.isFoldFamily_time hf
  have hr := B.radius_pos
  have hmem : ∀ v, |v| ≤ B.radius / 2 → ((X, v), p) ∈ B.inside := fun v hv ↦ by
    rw [abs_le] at hv
    exact B.mem_inside_iff.2 ⟨hX, ⟨by linarith, by linarith⟩, hp⟩
  have hl : |-(B.radius / 2)| ≤ B.radius / 2 := by rw [abs_neg, abs_of_pos (by linarith)]
  have hu : |B.radius / 2| ≤ B.radius / 2 := by rw [abs_of_pos (by linarith)]
  obtain ⟨hmem₀, h₀⟩ := h.foldPoint_spec (z := (X, p))
    ⟨((X, B.radius / 2), p), hmem _ hu, rfl⟩
  obtain ⟨h₁, h₂⟩ := B.edges X (Ioo_subset_Icc_self hX) p (interior_subset hp)
  have e₁ : B.sign * dirDeriv B.time (0, 1) ((X, -(B.radius / 2)), p) < 0 := by
    rw [B.dirDeriv_time hf (B.inside_subset (hmem _ hl))]; exact h₁
  have e₂ : 0 < B.sign * dirDeriv B.time (0, 1) ((X, B.radius / 2), p) := by
    rw [B.dirDeriv_time hf (B.inside_subset (hmem _ hu))]; exact h₂
  have hm := h.strictMonoOn_dirDeriv X p
  refine abs_lt.2 ⟨(hm.lt_iff_lt (hmem _ hl) hmem₀).1 ?_, (hm.lt_iff_lt hmem₀ (hmem _ hu)).1 ?_⟩
  · simpa only [h₀, mul_zero] using e₁
  · simpa only [h₀, mul_zero] using e₂

end SheetBox

end CobordismLow.DimensionTwo.Framed
