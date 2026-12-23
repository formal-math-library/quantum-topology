/-
The soft tubes of a presentation as one family of periodic tubes.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.SoftTubes
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.PeriodicCarried
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Instances.Int

/-!
# Soft tubes as periodic tubes

The tubes of the arcs, continued periodically over the parameters that are not integers, and the
tubes of the closed components form one family of periodic tubes, in the open cube.

## Main definitions and results

* `FiniteTypeFoundations.tubeFamily`, `FiniteTypeFoundations.tubeTimes`
* `FiniteTypeFoundations.RelativeKirby.IsSoftTubes.isPeriodicTubes`
* `FiniteTypeFoundations.RelativeKirby.IsSoftTubes.isCompact_cubeExterior`
-/

open Set Filter Topology Metric

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ}

/-- The tubes of all components, those of the arcs repeated with period one. -/
def tubeFamily (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space) :
    ArcIndex g f ⊕ Fin k → ℝ × ℂ → Space :=
  Sum.elim (fun a p => K a (Int.fract p.1, p.2)) J

/-- The parameters of the open arcs and of the closed components. -/
def tubeTimes : ArcIndex g f ⊕ Fin k → Set ℝ :=
  Sum.elim (fun _ => (range ((↑) : ℤ → ℝ))ᶜ) fun _ => univ

theorem fract_mem_Ioo {t : ℝ} (ht : t ∉ range ((↑) : ℤ → ℝ)) : Int.fract t ∈ Ioo (0 : ℝ) 1 :=
  ⟨(Int.fract_nonneg t).lt_of_ne fun e => ht (Int.fract_eq_zero_iff.1 e.symm), Int.fract_lt_one t⟩

theorem mem_tubeTimes_add_one (i : ArcIndex g f ⊕ Fin k) (t : ℝ) :
    t + 1 ∈ tubeTimes i ↔ t ∈ tubeTimes i := by
  rcases i with a | j
  · refine not_congr ⟨fun ⟨n, hn⟩ => ⟨n - 1, by push_cast; linarith⟩,
      fun ⟨n, hn⟩ => ⟨n + 1, by push_cast; linarith⟩⟩
  · exact Iff.rfl

theorem isOpen_tubeTimes (i : ArcIndex g f ⊕ Fin k) : IsOpen (tubeTimes i) := by
  rcases i with a | j
  · exact Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl
  · exact isOpen_univ

namespace RelativeKirby.IsSoftTubes

variable {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
  {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space}

/-- The family of tubes runs in the open cube. -/
theorem tubeFamily_mem_openCube (h : IsSoftTubes S B K J) (i : ArcIndex g f ⊕ Fin k) {p : ℝ × ℂ}
    (hp : p.1 ∈ tubeTimes i) (hw : ‖p.2‖ ≤ 2) : tubeFamily K J i p ∈ openCube := by
  rcases i with a | j
  · exact h.arc_interior a _ (fract_mem_Ioo hp) _ hw
  · exact (h.circle_interior j p.1 p.2 hw).1

/-- A circle returns after an integral number of periods. -/
theorem circle_fract (h : IsSoftTubes S B K J) (j : Fin k) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    J j (Int.fract t, w) = J j (t, w) := by
  have hper : Function.Periodic (fun s => J j (s, w)) 1 := fun s =>
    (h.circle_interior j s w hw).2
  have := hper.sub_int_mul_eq ⌊t⌋ (x := t)
  simp only [mul_one] at this
  exact this

/-- Equal points of circles. -/
theorem circle_eq (h : IsSoftTubes S B K J) {j j' : Fin k} {t t' : ℝ} {w w' : ℂ} (hw : ‖w‖ ≤ 2)
    (hw' : ‖w'‖ ≤ 2) (e : J j (t, w) = J j' (t', w')) :
    j = j' ∧ w = w' ∧ ∃ n : ℤ, t' = t + n := by
  rw [← h.circle_fract j t hw, ← h.circle_fract j' t' hw'] at e
  have h1 := h.circle_injOn (x₁ := (j, Int.fract t, w)) (x₂ := (j', Int.fract t', w'))
    ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hw⟩
    ⟨⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩, hw'⟩ e
  simp only [Prod.mk.injEq] at h1
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h1.2.1.symm
  exact ⟨h1.1, h1.2.2, n, by linarith⟩

/-- **Soft tubes are periodic tubes of radius two.** -/
theorem isPeriodicTubes (h : IsSoftTubes S B K J) :
    IsPeriodicTubes (tubeFamily K J) tubeTimes 2 where
  isOpen := isOpen_tubeTimes
  add_one_mem := mem_tubeTimes_add_one
  continuousOn i := by
    rcases i with a | j
    · intro p hp
      have hf : Int.fract p.1 ∈ Ioo (0 : ℝ) 1 := fract_mem_Ioo hp.1
      have hK : ContinuousAt (K a) (Int.fract p.1, p.2) :=
        (h.arc_continuous a).continuousAt (mem_of_superset
          ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨hf, hp.2⟩)
          (prod_mono Ioo_subset_Icc_self ball_subset_closedBall))
      have hne : p.1 ≠ ⌊p.1⌋ := fun e => hp.1 ⟨⌊p.1⌋, e.symm⟩
      exact (hK.comp (f := fun q : ℝ × ℂ => ((Int.fract q.1, q.2) : ℝ × ℂ))
        (((continuousAt_fract hne).comp continuousAt_fst).prodMk
          continuousAt_snd)).continuousWithinAt
    · exact (h.circle_continuous j).mono (prod_mono subset_rfl ball_subset_closedBall)
  periodic i p hp := by
    rcases i with a | j
    · show K a (Int.fract (p.1 + 1), p.2) = K a (Int.fract p.1, p.2)
      rw [Int.fract_add_one]
    · exact (h.circle_interior j p.1 p.2 (mem_ball_zero_iff.1 hp.2).le).2
  inj i j p hp q hq e := by
    have hp2 := (mem_ball_zero_iff.1 hp.2).le
    have hq2 := (mem_ball_zero_iff.1 hq.2).le
    rcases i with a | i <;> rcases j with b | j
    · have h1 := h.arc_injOn (x₁ := (a, Int.fract p.1, p.2)) (x₂ := (b, Int.fract q.1, q.2))
        ⟨Ioo_subset_Icc_self (fract_mem_Ioo hp.1), hp2⟩
        ⟨Ioo_subset_Icc_self (fract_mem_Ioo hq.1), hq2⟩ e
      simp only [Prod.mk.injEq] at h1
      obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h1.2.1.symm
      exact ⟨congrArg Sum.inl h1.1, n, Prod.ext (by simp; linarith) (by simp [h1.2.2])⟩
    · exact absurd e (h.disjoint a j _ _ _ _ (Ioo_subset_Icc_self (fract_mem_Ioo hp.1)) hp2 hq2)
    · exact absurd e.symm (h.disjoint b i _ _ _ _ (Ioo_subset_Icc_self (fract_mem_Ioo hq.1)) hq2 hp2)
    · obtain ⟨rfl, hw, n, hn⟩ := h.circle_eq hp2 hq2 e
      exact ⟨rfl, n, Prod.ext (by simp [hn]) (by simp [hw])⟩

/-- The cube without the open tubes of the circles is compact. -/
theorem isCompact_cubeExterior (h : IsSoftTubes S B K J) : IsCompact (cubeExterior J) := by
  refine (isCompact_iff_compactSpace.2 compactSpace_standardCube).diff (isOpen_iUnion fun j => ?_)
  refine h.isPeriodicTubes.isOpen_image (Sum.inr j)
    (isOpen_lt continuous_snd.norm continuous_const) fun p hp => ⟨trivial, ?_⟩
  exact mem_ball_zero_iff.2 (lt_trans hp one_lt_two)

end RelativeKirby.IsSoftTubes

end FiniteTypeFoundations

end
