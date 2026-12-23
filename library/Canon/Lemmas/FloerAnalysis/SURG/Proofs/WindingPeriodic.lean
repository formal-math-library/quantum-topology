/-
The periodic domains of the diagrams of a winding frame.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.RigidKnotDiagram
import Canon.Lemmas.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple

/-!
# Periodic domains in a winding frame

A winding diagram of a surgery with non-zero slope has no periodic domain, as the surgery is a
rational homology sphere.  The diagram of the knot is rigid, so it is admissible at each of the two
far points beside the basepoints on the middle radius, which lie in their regions.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.eq_zero_of_isPeriodicDomain`: none in the surgery's diagram.
* `FloerAnalysis.Surgery.WindingFrame.isAdmissibleDiagram_far`: admissibility at the far points.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3
open Metric (sphere)

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **No periodic domain.**  The winding diagram of a surgery with non-zero slope has none. -/
theorem eq_zero_of_isPeriodicDomain {T : Knot.Tube K} {n : ℤ} (hz : T.IsZeroFramed) (hn : n ≠ 0)
    {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}
    (hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n) (fun _ => 1) o)
    (hD : ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o) {f : S → ℤ}
    (hf : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.winding a b))
      (range (F.tripleZ a b).w) f) :
    ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0 := by
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  exact hD.eq_zero_of_forall_isNull rfl
    (Diag.isNull_of_isRationalHomologySphere
      (isRationalHomologySphere_and_firstHomologyOrder hz hn hN).1) hf

omit [RiemannSurface S] [Nonempty S] in
/-- Along the middle radius the far point beside a basepoint is in its region. -/
theorem band_mem_connectedComponentIn {s s' : ℝ} (hs : |s| < 1) (hs' : |s'| < 1)
    (h : 0 < s * s') : F.band F.μ (F.s₀, s') ∈
      connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet F.core))
        (F.band F.μ (F.s₀, s)) := by
  refine ((isPreconnected_uIcc (a := s) (b := s')).image (fun t => F.band F.μ (F.s₀, t))
    ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn)
      |>.subset_connectedComponentIn ⟨s, left_mem_uIcc, rfl⟩ ?_ ⟨s', right_mem_uIcc, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  have h1 : |t| < 1 ∧ t ≠ 0 := by
    obtain ⟨a1, a2⟩ := abs_lt.1 hs
    obtain ⟨b1, b2⟩ := abs_lt.1 hs'
    rcases mem_uIcc.1 ht with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, fun e => by subst e; nlinarith⟩
  exact ⟨trivial, fun e => e.elim (F.notMem_lower h1.1) (F.notMem_core h1.1 h1.2)⟩

/-- **Admissible at the far points.**  The diagram of the knot is admissible with each of the
far points beside the basepoints as its basepoint. -/
theorem isAdmissibleDiagram_far (hK : ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
      (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K) :
    IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, -(3 / 4))} ∧
      IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, 3 / 4)} := by
  have hrigid := Diag.isRigid_of_isKnotDiagramOf_sphere K _ _ hK
  have key : ∀ {s r : ℝ}, s = -(3 / 4) ∧ r = -(1 / 4) ∨ s = 3 / 4 ∧ r = 1 / 4 →
      ∀ φ : S → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.core)
        {F.band F.μ (F.s₀, s)} φ →
      ∀ y ∉ circleSet F.lower ∪ circleSet F.core, φ y = 0 := by
    intro s r hsr φ hφ
    set c := φ F.wPoint
    have hφ' : IsPeriodicDomain univ (circleSet F.lower) (circleSet F.core)
        (range fun _ : Fin 1 => F.wPoint) fun p => φ p - c := by
      refine ⟨fun x hx y hy => by simp only [hφ.1 x hx y hy], ?_, fun p hp e he q hq => ?_⟩
      · rintro _ ⟨-, rfl⟩
        exact sub_self _
      · simp only [mul_sub, Finset.sum_sub_distrib, hφ.2.2 p hp e he q hq, zero_sub, neg_eq_zero,
          ← Finset.sum_mul]
        rw [show (∑ j : ZMod 4, (-1 : ℤ) ^ j.val) = 0 by decide, zero_mul]
    have hvz : φ F.zPoint = c := sub_eq_zero.1 (show φ F.zPoint - c = 0 by
      have := hrigid.vanishes _ hφ'
      refine (Finset.sum_eq_single F.zPoint
        (fun p hp hne => absurd ((Set.Finite.mem_toFinset _).1 hp)
          (by rintro ⟨i, rfl⟩; exact hne rfl))
        (fun h => absurd ((Set.Finite.mem_toFinset _).2
          (mem_range_self (⟨0, one_pos⟩ : Fin ((F.tripleW a b).pair 0 2 (by decide)).k))) h)).symm.trans
            this)
    have hnear : φ (F.band F.μ (F.s₀, r)) = φ (F.band F.μ (F.s₀, s)) := by
      have h1 : |s| < 1 ∧ |r| < 1 ∧ 0 < s * r ∧ s ≠ 0 := by
        rcases hsr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      exact hφ.1 _ ⟨trivial, fun e => e.elim (F.notMem_lower h1.1)
        (F.notMem_core h1.1 h1.2.2.2)⟩ _ (F.band_mem_connectedComponentIn h1.1 h1.2.1 h1.2.2.1)
    have hc : c = 0 := by
      rcases hsr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnear.trans (hφ.2.1 _ rfl)
      · exact hvz.symm.trans (hnear.trans (hφ.2.1 _ rfl))
    intro y hy
    have := hrigid.eq_zero _ hφ' (fun p hp => by
      obtain ⟨i, rfl⟩ := (Set.Finite.mem_toFinset _).1 hp
      exact sub_eq_zero.2 hvz) y hy
    rwa [hc, sub_zero] at this
  exact ⟨fun φ hφ _ y hy => key (r := -(1 / 4)) (Or.inl ⟨rfl, rfl⟩) φ hφ y hy.2,
    fun φ hφ _ y hy => key (r := 1 / 4) (Or.inr ⟨rfl, rfl⟩) φ hφ y hy.2⟩

end FloerAnalysis.Surgery.WindingFrame
