/-
Moves along a smooth family of closed curves with finitely many events.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Assembly
import Canon.Lemmas.LowDimensionalTopology.Moves.EventCount
import Canon.Lemmas.LowDimensionalTopology.Moves.LoopRate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Moves along a family of curves over an interval of time

Let curves of period `m` in space depend smoothly on a time, be links during `[s, t]` and have a
shadow in general position there outside finitely many event times.  The time is run through by
`u ↦ (s + t) / 2 + (t - s) / 2 * sin u`, which stays in the interval, so the count of moves along
isotopies applies: the diagrams of the two ends are joined by one move for each event.

## Main results

* `LowDimensionalTopology.joinedWithin_of_planeIsotopic`: isotopic diagrams are joined by no move.
* `LowDimensionalTopology.joinedWithin_of_curves`: one move for each event.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology

open Diagram

variable {k m : ℕ}

/-- Plane isotopic diagrams are joined by no move. -/
theorem joinedWithin_of_planeIsotopic {A B : PlaneDiagram k} (h : A.PlaneIsotopic B) (N : ℕ) :
    JoinedWithin N A B :=
  ⟨0, Nat.zero_le N, fun _ => A, rfl, fun i => i.elim0, h⟩

/-- One Reidemeister step joins within one move. -/
theorem joinedWithin_of_reidemeisterStep {A B : PlaneDiagram k} (h : A.ReidemeisterStep B) :
    JoinedWithin 1 A B :=
  ⟨1, le_rfl, ![A, B], rfl, fun i => by fin_cases i; exact h, PlaneDiagram.PlaneIsotopic.refl B⟩

/-- **One move for each event of a family of curves.**  The events are asked for the family run
through by any time change which moves with nonzero speed. -/
theorem joinedWithin_of_curves (c : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) {s t : ℝ}
    (hst : s < t) (hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 i p.2)
    (hlink : ∀ τ ∈ Icc s t,
      ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        ∀ i x, L i x = c τ i (x * (m / (2 * Real.pi))))
    {T : Set ℝ} (hT : T.Finite) (hs : s ∉ T) (ht : t ∉ T)
    (hgen : ∀ τ ∈ Icc s t, τ ∉ T → Reidemeister.IsGeneric (2 * Real.pi)
      fun i x => Reidemeister.shadowL (c τ i (x * (m / (2 * Real.pi)))))
    (hev : ∀ σ : ℝ → ℝ, ContDiff ℝ ∞ σ → ∀ u, deriv σ u ≠ 0 → σ u ∈ Ioo s t → σ u ∈ T →
      ∃ p, IsEventTimeAt
        (fun u i x => Reidemeister.shadowL (c (σ u) i (x * (m / (2 * Real.pi))))) u p)
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : ∀ i x, L i x = c s i (x * (m / (2 * Real.pi))))
    (hL' : ∀ i x, L' i x = c t i (x * (m / (2 * Real.pi))))
    {D D' : PlaneDiagram k} (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L') :
    JoinedWithin hT.toFinset.card D D' := by
  classical
  set σ : ℝ → ℝ := fun u => (s + t) / 2 + (t - s) / 2 * Real.sin u with hσdef
  have hπ := Real.pi_pos
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.add (contDiff_const.mul Real.contDiff_sin)
  have hd : ∀ u, deriv σ u = (t - s) / 2 * Real.cos u := fun u =>
    (((Real.hasDerivAt_sin u).const_mul _).const_add _).deriv
  have hmem : ∀ u, σ u ∈ Icc s t := fun u => by
    have := abs_le.1 (Real.abs_sin_le_one u)
    constructor <;> simp only [σ] <;> nlinarith
  have hσ0 : σ (-(Real.pi / 2)) = s := by simp [σ]; ring
  have hσ1 : σ (Real.pi / 2) = t := by simp [σ]; ring
  have hinj : InjOn σ (Icc (-(Real.pi / 2)) (Real.pi / 2)) := fun u hu u' hu' h =>
    Real.strictMonoOn_sin.injOn hu hu' (by
      simpa [σ, sub_ne_zero.2 hst.ne'] using h)
  choose F hF using fun u => hlink (σ u) (hmem u)
  set T' : Set ℝ := {u ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) | σ u ∈ T}
  have hT' : T'.Finite :=
    Finite.of_finite_image (hT.subset (image_subset_iff.2 fun u hu => hu.2))
      (hinj.mono fun u hu => hu.1)
  have hproj : ∀ u, (fun i x => vertProj (F u i x)) =
      fun i x => Reidemeister.shadowL (c (σ u) i (x * (m / (2 * Real.pi)))) := fun u =>
    funext fun i => funext fun x => by rw [hF, shadowL_eq_vertProj]
  have key := Moves.rel_card_of_isotopy_events (n := k) (r := JoinedWithin)
    (fun h h' => h.trans h') (fun h h' => h'.mono h) (fun h => joinedWithin_of_planeIsotopic h 0)
    (fun h => joinedWithin_of_reidemeisterStep h) F
    (fun i => by
      simp only [hF]
      exact (hc i).comp ((hσ.comp contDiff_fst).prodMk (contDiff_snd.mul contDiff_const)))
    hT' (by linarith : -(Real.pi / 2) ≤ Real.pi / 2) (fun h => hs (hσ0 ▸ h.2))
    (fun h => ht (hσ1 ▸ h.2))
    (fun u h₁ h₂ hu => by
      rw [hproj u]
      exact hgen _ (hmem u) fun h => hu ⟨⟨h₁, h₂⟩, h⟩)
    (fun u hu h₁ h₂ => by
      obtain ⟨p, hp⟩ := hev σ hσ u
        (by
          rw [hd]
          exact mul_ne_zero (by linarith) (Real.cos_pos_of_mem_Ioo ⟨h₁, h₂⟩).ne')
        ⟨lt_of_le_of_ne (hmem u).1 fun h => hs (h ▸ hu.2),
          lt_of_le_of_ne (hmem u).2 fun h => ht (h ▸ hu.2)⟩ hu.2
      refine ⟨p, ?_⟩
      rw [show (fun u i x => vertProj (F u i x)) =
        fun u i x => Reidemeister.shadowL (c (σ u) i (x * (m / (2 * Real.pi)))) from funext hproj]
      exact hp)
    D D'
    (by rwa [show F (-(Real.pi / 2)) = L from Knot.Link.ext fun i x => by rw [hF, hσ0, hL]])
    (by rwa [show F (Real.pi / 2) = L' from Knot.Link.ext fun i x => by rw [hF, hσ1, hL']])
  refine key.mono (Finset.card_le_card_of_injOn σ (fun u hu => ?_) fun u hu u' hu' h => ?_)
  · exact hT.mem_toFinset.2 (hT'.mem_toFinset.1 hu).2
  · exact hinj (hT'.mem_toFinset.1 hu).1 (hT'.mem_toFinset.1 hu').1 h

end LowDimensionalTopology
