/-
The labels across the middle of one step of the winding.
-/
import Canon.Lemmas.FloerAnalysis.SURG.EndClassLabels
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassWindows

/-!
# The shift of the labels across a step

Over windows of three crossings about the winding family with `a` and `b + 1` turns, the lifts
along the graphs one turn on and along the cores differ at the left ends by one turn back in the
band of the meridian and by no turn in the other bands: in the middle of the meridian the levels
differ by one turn, and in between both lifts lift the same arc.  So a triangle through the tuple
of the left ends lowers the label by one, and discs keep the labels of the graphs.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsWindingBandLifts.surgeryLabel_eq_of_graphDisc`: discs.
* `FloerAnalysis.Surgery.WindingFrame.IsWindingBandLifts.surgeryLabel_eq_sub_one_of_stepTriangle`:
  triangles through the left ends of the windows.
-/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d} {κ : ℝ} {L : ℝ × ℝ → S} {a b N : ℕ} {Hb Hw Hw' : Fin d → ℝ → ℝ}
  {M P' : Fin d → ℝ × ℝ → ℝ} {f : Fin d → ℝ → ℝ}

omit [RiemannSurface S] in
/-- The degrees of lifts along a winding family vanish modulo its number of turns. -/
theorem windingDegree_cast_eq_zero {a b : ℕ} (h : N = a + b + 1) (j : Fin d) :
    (F.windingDegree a b j : ZMod N) = 0 := by
  subst h
  rw [windingDegree]
  split_ifs
  · rw [Int.cast_neg, neg_eq_zero]
    exact_mod_cast ZMod.natCast_self (a + b + 1)
  · exact Int.cast_zero

namespace IsWindingBandLifts

/-- Discs keep the labels of the graphs over a winding family. -/
theorem surgeryLabel_eq_of_graphDisc (hP : F.IsWindingBandLifts L a b Hw P')
    (hL : F.IsLongitudeBand κ L) (hN : N = a + b + 1) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hper : ∀ j, Periodic (f j) (2 * π)) (hsmall : ∀ j s, |f j s| < 1)
    {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.graphFamily L a b f)) x y) :
    surgeryLabel N (F.graphFamily L a b f) (fun j s => P' j (s, f j s)) y =
      surgeryLabel N (F.graphFamily L a b f) (fun j s => P' j (s, f j s)) x :=
  surgeryLabel_eq_of_whitneyClass F.isCurveFamily_lower
    (hL.isCurveFamily_graphFamily hf hper hsmall) F.map_lower
    (hP.isLift_graphFamily hL (fun j => (hf j).continuous) hper)
    (hP.add_two_pi_graph hper) (windingDegree_cast_eq_zero hN) φ

variable {c : Fin d → Circle → S} {u p φ₁ φ₂ ρ : Fin d → ℝ} {g h : Fin d → ℝ → ℝ} {φ : ℝ}

/-- **The shift of the step.**  A triangle through the left ends of windows whose middle is near
the middle of the band of the meridian lowers the label by one. -/
theorem surgeryLabel_eq_sub_one_of_stepTriangle (hP' : F.IsWindingBandLifts L (a + 1) b Hw' P')
    (hL : F.IsLongitudeBand κ L) (hM : F.IsBandLifts Hb M)
    (hHw : F.IsWindingLifts a (b + 1) M Hw) (hHw' : F.IsWindingLifts (a + 1) b M Hw')
    (hN : N = a + b + 2) (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hper : ∀ j, Periodic (f j) (2 * π))
    (hsmall : ∀ j s, |f j s| < 1) (hφ : |φ| ≤ 1 / 4)
    (W : ∀ k, IsTopWindow (F.windingBand L a (b + 1) k) (F.winding a (b + 1))
      (F.graphFamily L (a + 1) b f) c k (u k) φ (p k) (φ₁ k) (φ₂ k) (ρ k) (g k) (h k))
    {x y v : SymmetricProductSpace S d}
    (hv : v = SymmetricProductSpace.mk fun k => F.winding a (b + 1) k (Circle.exp (u k)))
    (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a (b + 1)))
      (torus (range ∘ F.graphFamily L (a + 1) b f)) x v y) :
    surgeryLabel N (F.graphFamily L (a + 1) b f) (fun j s => P' j (s, f j s)) y =
      surgeryLabel N (F.winding a (b + 1)) Hw x - 1 := by
  obtain ⟨P, hP⟩ := exists_windingBandLifts hL hHw
  have hu : ∀ k, g k (u k) = 0 := fun k => (W k).strand.zero_left
  have hvb : ∀ k, F.graphFamily L (a + 1) b f k (Circle.exp (u k)) =
      F.winding a (b + 1) k (Circle.exp (u k)) := fun k => by
    rw [(W k).param_b _ (by simp [hu k]), hu k, (W k).param_a]
  have hm : ∀ k, P' k (u k, f k (u k)) - Hw k (u k) =
      ((if k = F.μ then -1 else 0 : ℤ) : ℝ) * (2 * π) := by
    intro k
    rw [← hP.apply_zero]
    have hwin : u k ∈ Icc (φ₁ k) (φ₂ k) :=
      ⟨(W k).lt_left.le, ((W k).strand.lt_left.trans
        ((W k).strand.lt_right.trans (W k).lt_right)).le⟩
    rcases eq_or_ne k F.μ with rfl | hk
    · obtain ⟨hφ0, hφ1⟩ := abs_le.1 hφ
      set k := F.μ
      have hst : stepTurns φ = 1 := by
        rw [stepTurns_eq.2 hφ0, Real.smoothStep_of_le (by norm_num) hφ1, sub_zero]
      have hstep : stepHeight κ (f k) φ = f k φ := by simp [stepHeight, hst]
      have hgraph : F.graphFamily L (a + 1) b f k (Circle.exp φ) =
          F.windingBand L a (b + 1) k (φ, f k φ) := by
        have := hL.graphFamily_succ_exp (a := a) (b := b) hper hsmall (θ := φ)
          (hstep.symm ▸ hsmall k φ)
        rwa [hstep] at this
      have hgφ : g k φ = f k φ :=
        ((W k).eq_b (φ, f k φ)
          ⟨((W k).lt_left.trans (W k).strand.lt_left).le,
            ((W k).strand.lt_right.trans (W k).lt_right).le⟩ (hsmall k φ)
          (mem_iUnion.2 ⟨k, Circle.exp φ, hgraph⟩)).symm
      -- both lifts lift the arc from the left end to the middle
      have harc := sub_eq_sub_of_exp_eq (s := Icc (u k) φ) isPreconnected_Icc
        (P := fun t => P' k (t, f k t)) (Q := fun t => P k (t, g k t))
        ((hP'.continuous k).comp (continuous_id.prodMk (hf k).continuous)).continuousOn
        ((hP.continuous k).comp
          (continuous_id.prodMk (W k).smooth_upper.continuous)).continuousOn
        (fun t ht => by
          have ht' : t ∈ Icc (u k) (p k) := ⟨ht.1, ht.2.trans (W k).strand.lt_right.le⟩
          rw [hP'.exp_eq, hP.exp_eq, ← hL.graphFamily_exp hper,
            (W k).param_b t ((W k).strand.small t ht').1])
        (left_mem_Icc.2 (W k).strand.lt_left.le) (right_mem_Icc.2 (W k).strand.lt_left.le)
      simp only [hu k, hgφ] at harc
      -- in the middle the levels differ by a turn
      have hmid := hP.sub_eq_graphLevel_sub (f := fun _ _ => f k φ) (f' := f) hP' hL hM hHw hHw'
        (by omega) (fun _ _ => rfl) hper (fun _ _ => hsmall k φ) hsmall (θ := φ)
        (by linarith [Real.pi_gt_three] : |φ| ≤ π)
        (by rw [hgraph, hL.graphFamily_exp (fun _ _ => rfl)])
      simp only [graphLevel, windingShift_succ, Pi.add_apply, stepShift, hst] at hmid
      rw [if_pos rfl]
      push_cast
      linarith
    · rw [if_neg hk, Int.cast_zero, zero_mul, sub_eq_zero, hP.eq_of_ne hP' hHw hHw' hk]
      suffices h0 : f k (u k) = 0 by rw [h0]
      have hB : F.windingBand L a (b + 1) k = F.windingBand L (a + 1) b k :=
        funext fun z => by rw [F.windingBand_of_ne L a (b + 1) hk, F.windingBand_of_ne L _ b hk]
      refine (((W k).eq_b (u k, f k (u k)) hwin (hsmall k _) ?_).trans (hu k))
      exact mem_iUnion.2 ⟨k, Circle.exp (u k), by rw [hL.graphFamily_exp hper, hB]⟩
  have key := surgeryLabel_eq_add_of_triangleClass (N := N) F.isCurveFamily_lower
    (F.isCurveFamily_winding a (b + 1)) (hL.isCurveFamily_graphFamily hf hper hsmall) F.map_lower
    hHw.isLift (hP'.isLift_graphFamily hL (fun j => (hf j).continuous) hper) hHw.add_two_pi
    (hP'.add_two_pi_graph hper) (windingDegree_cast_eq_zero (by omega))
    (windingDegree_cast_eq_zero (by omega)) hv.symm
    ((congrArg SymmetricProductSpace.mk (funext hvb)).trans hv.symm) hm ψ
  rw [key, Finset.sum_eq_single F.μ (fun j _ hj => by rw [if_neg hj, Int.cast_zero])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, Int.cast_neg, Int.cast_one, sub_eq_add_neg]

end IsWindingBandLifts

end FloerAnalysis.Surgery.WindingFrame

end
