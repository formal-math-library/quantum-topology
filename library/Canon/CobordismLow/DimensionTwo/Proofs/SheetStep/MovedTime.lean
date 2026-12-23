import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.BoxMove
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.PlaneChart
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Shift

/-!
# The last time in a moved box

A move which adds a function of the plane coordinates of a box to the last time adds it to the
last time in the moved box, and changes the time component of the second vector and the second
orbit derivative by its first two derivatives along the orbits.

## Main results

* `CobordismLow.DimensionTwo.Framed.OrbitBox.planeChart_moved`, `time_moved`.
* `CobordismLow.DimensionTwo.Framed.OrbitBox.fibreDeriv_planeChart_moved`: the moved frame.
* `CobordismLow.DimensionTwo.Framed.OrbitBox.abs_moved_sub_le`: the changes.
* `CobordismLow.DimensionTwo.Framed.planeJet_congr`.
-/

open Set Filter Metric Canon.Bordism
open CobordismLow.Generic (Move)
open scoped Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

/-- Functions equal on an open set have the same jets there. -/
theorem planeJet_congr {P : Type} [TopologicalSpace P] {G G' : (ℝ × ℝ) × P → ℝ}
    {O : Set ((ℝ × ℝ) × P)} (hO : IsOpen O) (h : EqOn G G' O) {q : (ℝ × ℝ) × P} (hq : q ∈ O)
    (slope : ℝ × ℝ →L[ℝ] ℝ) (lab : ℝ × ℝ) :
    fibreDeriv G q = fibreDeriv G' q ∧ planeJet G slope lab q = planeJet G' slope lab q := by
  have h₁ := eqOn_fibreDeriv hO h
  have h₂ := eqOn_fibreDeriv hO h₁
  exact ⟨h₁ hq, Prod.ext (h₂ hq) (Prod.ext (eqOn_fibreDeriv hO h₂ hq) rfl)⟩

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x y : StructuredFamily (fieldStructure labelType) m k b}
  {W W' : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f f' : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}
  {F : Move 2 N (Canon.TopologicalSimplex b.len)}
  {H : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ}
  {B : OrbitBox x W f} {B' : OrbitBox y W' f'}
  {q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len}

/-- The plane chart of a moved box is the moved plane chart. -/
theorem OrbitBox.planeChart_moved (hB' : ∀ q, B'.chart q = F.chartMap (B.chart q, q.2))
    (q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len) :
    B'.planeChart q = F.chartMap (B.planeChart q, q.2) :=
  hB' _

/-- The last time of a moved box gains the function added by the move. -/
theorem OrbitBox.time_moved (hB' : ∀ q, B'.chart q = F.chartMap (B.chart q, q.2))
    (hch : ∀ q ∈ ball 0 B.radius ×ˢ B.params,
      F.change (B.chart q, q.2) = (0, Pi.single 1 (H (q.1.swap, q.2))))
    (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) :
    B'.time q = B.time q + H q := by
  show (B'.planeChart q).2 1 = (B.planeChart q).2 1 + H q
  rw [B.planeChart_moved hB']
  simp [Move.chartMap, OrbitBox.planeChart, hch _ (B.swap_mem hq)]

/-- The moved first vector has the same coefficients in the moved plane chart. -/
theorem OrbitBox.fibreDeriv_planeChart_moved (hB' : ∀ q, B'.chart q = F.chartMap (B.chart q, q.2))
    (hM : IsMovedExtension F x W f y W' f') (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params)
    {v : ℝ × ℝ} (hv : fibreDeriv B.planeChart q v = f (B.planeChart q, q.2) 0) :
    fibreDeriv B'.planeChart q v = f' (B'.planeChart q, q.2) 0 := by
  have hd := HasFDerivAt.comp (g := fun e ↦ F.chartMap (e, q.2)) q.1
    (F.hasFDerivAt_chartMap (B.planeChart q, q.2))
    (B.isSmoothAlongFibres_planeChart.hasFDerivAt hq)
  rw [B.planeChart_moved hB', hM.frame_eq (B.planeChart q, q.2)
    (B.domain_subset (B.planeChart_mem_domain hq)), ← hv]
  show fderiv ℝ (fun e ↦ B'.planeChart (e, q.2)) q.1 v = _
  rw [show (fun e ↦ B'.planeChart (e, q.2)) = _ from
      funext fun e ↦ B.planeChart_moved hB' (e, q.2),
    show fderiv ℝ (fun e ↦ F.chartMap (B.planeChart (e, q.2), q.2)) q.1 = _ from hd.fderiv,
    show fibreDeriv F.chartMap (B.planeChart q, q.2) = _ from
      (F.hasFDerivAt_chartMap (B.planeChart q, q.2)).fderiv]
  rfl

/-- The changes of the time component of the second vector and of the second orbit derivative
are the derivatives along the orbits of the function added. -/
theorem OrbitBox.moved_eq_add (hB' : ∀ q, B'.chart q = F.chartMap (B.chart q, q.2))
    (hr : B'.radius = B.radius) (hP : B'.params = B.params) (hf : IsFrameExtension x W f)
    (hf' : IsFrameExtension y W' f') (hH : IsSmoothAlongFibres H univ)
    (hch : ∀ q ∈ ball 0 B.radius ×ˢ B.params,
      F.change (B.chart q, q.2) = (0, Pi.single 1 (H (q.1.swap, q.2))))
    (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) :
    (f' (B'.planeChart q, q.2) 1).2 1 =
        (f (B.planeChart q, q.2) 1).2 1 + dirDeriv H (0, 1) q ∧
      orbitSecond f' (B'.planeChart q, q.2) =
        orbitSecond f (B.planeChart q, q.2) + dirDeriv (dirDeriv H (0, 1)) (0, 1) q := by
  let O : Set ((ℝ × ℝ) × Canon.TopologicalSimplex b.len) := ball 0 B.radius ×ˢ B.params
  have hO : IsOpen O := isOpen_ball.prod B.isOpen_params
  have hT : IsSmoothAlongFibres B.time O := B.isSmoothAlongFibres_time
  have hH' := hH.mono (subset_univ O)
  have hev : (fun e ↦ (B.time + H) (e, q.2)) =ᶠ[𝓝 q.1] fun e ↦ B'.time (e, q.2) :=
    eventually_of_mem ((hO.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
      fun e he ↦ (B.time_moved hB' hch he).symm
  obtain ⟨e₁, e₂, -⟩ := B.mixedPartial_time hf hq (G := fun e ↦ B.time (e, q.2)) EventuallyEq.rfl
  obtain ⟨e₁', e₂', -⟩ := B'.mixedPartial_time hf' (by rw [hr, hP]; exact hq) hev
  rw [← e₁, ← e₁', ← e₂, ← e₂']
  refine ⟨hT.fibreDeriv_add_apply hH' hq (0, 1), ?_⟩
  have h₁ : ∀ᶠ e in 𝓝 q.1, dirDeriv (B.time + H) (0, 1) (e, q.2) =
      (dirDeriv B.time (0, 1) + dirDeriv H (0, 1)) (e, q.2) :=
    eventually_of_mem ((hO.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
      fun e he ↦ hT.fibreDeriv_add_apply hH' he (0, 1)
  exact (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq h₁) (0, 1)).trans
    ((isSmoothAlongFibres_dirDeriv hO hT (0, 1)).fibreDeriv_add_apply
      (isSmoothAlongFibres_dirDeriv hO hH' (0, 1)) hq (0, 1))

/-- **Small changes.** When the function added is supported in a square, its bounds bound the
changes of the time component of the second vector and of the second orbit derivative everywhere
on the members. -/
theorem OrbitBox.abs_moved_sub_le (hM : IsMovedExtension F x W f y W' f')
    (hf : IsFrameExtension x W f) (hB' : ∀ q, B'.chart q = F.chartMap (B.chart q, q.2))
    (hr : B'.radius = B.radius) (hP : B'.params = B.params) (hH : IsSmoothAlongFibres H univ)
    (hch : ∀ q ∈ ball 0 B.radius ×ˢ B.params,
      F.change (B.chart q, q.2) = (0, Pi.single 1 (H (q.1.swap, q.2))))
    {R : ℝ} (hR : R < B.radius) {P₁ : Set (Canon.TopologicalSimplex b.len)} (hP₁ : P₁ ⊆ B.params)
    (hoff : ∀ p ∉ B.square R P₁, inclPoint N p ∈ x.family.total →
      ∀ᶠ e in 𝓝 p.1, F.change (e, p.2) = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ q, ‖fibreDeriv H q‖ ≤ ε ∧ |dirDeriv (dirDeriv H (0, 1)) (0, 1) q| ≤ ε)
    {p : Coords N × Canon.TopologicalSimplex b.len} (hpW : p ∈ W)
    (hp : inclPoint N p ∈ x.family.total) :
    |(f' (F.chartMap p, p.2) 1).2 1 - (f p 1).2 1| ≤ ε ∧
      |orbitSecond f' (F.chartMap p, p.2) - orbitSecond f p| ≤ ε := by
  by_cases hps : p ∈ B.square R P₁
  · obtain ⟨q, hq, rfl⟩ := hps
    have hq' : (q.1.swap, q.2) ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params :=
      B.swap_mem ⟨closedBall_subset_ball hR hq.1, hP₁ hq.2⟩
    obtain ⟨e₁, e₂⟩ := B.moved_eq_add hB' hr hP hf hM.extension hH hch hq'
    simp only [OrbitBox.planeChart, Prod.swap_swap, Prod.mk.eta, hB'] at e₁ e₂
    rw [e₁, e₂, add_sub_cancel_left, add_sub_cancel_left]
    refine ⟨?_, (hb _).2⟩
    have h := (fibreDeriv H (q.1.swap, q.2)).le_opNorm (0, 1)
    simp only [Real.norm_eq_abs, Prod.norm_def, abs_zero, abs_one, zero_le_one, max_eq_right,
      mul_one] at h
    exact h.trans (hb _).1
  · have h0 := hoff p hps hp
    obtain ⟨e₁, e₂, -⟩ := lieIter_lastTimeCoord f p
    obtain ⟨e₁', e₂', -⟩ := lieIter_lastTimeCoord f' (F.chartMap p, p.2)
    have he : ∀ j, lieIter (fun p ↦ f p 1) (fun p ↦ (F.chartMap p).2 1) j p =
        lieIter (fun p ↦ f p 1) lastTimeCoord j p := fun j ↦
      (lieIter_eventuallyEq (V := fun p ↦ f p 1) (f := fun p ↦ (F.chartMap p).2 1)
        (g := lastTimeCoord) (h0.mono fun e he ↦ by simp [Move.chartMap, he, lastTimeCoord])
          j).eq_of_nhds
    rw [← e₁', ← e₂', ← hM.lieIter_eq p hpW 1, ← hM.lieIter_eq p hpW 2, he, he, e₁, e₂, sub_self,
      sub_self, abs_zero]
    exact ⟨hε, hε⟩

end CobordismLow.DimensionTwo.Framed
