import Canon.Bridge.Proofs.Knot.PeripheralPair
import Canon.Bridge.Proofs.Knot.TopologicalTube
import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Manifold.StandardTubeOrientation
import Canon.Other.Proofs.Lemmas.Knot.Tube.Lift
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Orientation of collared tubes

A tube with a collar that preserves orientation over the open solid torus preserves it on the whole
collar, because the local degree of an open embedding is constant on a connected domain.

## Main results

* `Canon.IsTube.isOrientationPreservingTube_of_isTopologicalTube`
* `Canon.IsTube.isSeifertFramed_of_parallel`
-/

noncomputable section

open Set Filter Topology Metric

namespace Canon

open SphereThree

/-- A collared tube whose local degree is one over the open solid torus is an
orientation-preserving tube. -/
theorem IsTube.isOrientationPreservingTube_of_isTopologicalTube {τ : SolidTorus → SphereThree}
    (hτ : IsTube τ) (ho : IsTopologicalTube τ) : IsOrientationPreservingTube τ := by
  obtain ⟨f, hf, hfτ⟩ := hτ
  refine ⟨f, hf, hfτ, fun v hv => ?_⟩
  set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun u => ofSphereThree (f (Circle.exp (u 0), ⟨u 1, u 2⟩))
  set U : Set (EuclideanSpace ℝ (Fin 3)) := {u | f (circlePlane u) ≠ northPole}
  have hfc : Continuous fun u => f (circlePlane u) := hf.continuous.comp circlePlane.continuous
  have hU : IsOpen U := isOpen_compl_singleton.preimage hfc
  have hcount : (Uᶜ).Countable := by
    rcases (Uᶜ).eq_empty_or_nonempty with h | ⟨u₀, hu₀⟩
    · rw [h]; exact countable_empty
    · refine (countable_range fun k : ℤ =>
        (!₂[u₀ 0 + k * (2 * Real.pi), u₀ 1, u₀ 2] : EuclideanSpace ℝ (Fin 3))).mono fun u hu => ?_
      simp only [U, mem_compl_iff, mem_ofPred_eq, not_not] at hu hu₀
      have h := hf.injective (hu.trans hu₀.symm)
      simp only [circlePlane_apply, Prod.mk.injEq, Complex.mk.injEq] at h
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h.1
      refine ⟨k, ?_⟩
      ext i
      fin_cases i <;> simp [hk, h.2.1, h.2.2]
  have hconn : IsPreconnected U := by
    have h := hcount.isPathConnected_compl_of_one_lt_rank (E := EuclideanSpace ℝ (Fin 3)) (by
      rw [← Module.finrank_eq_rank]
      simp)
    rw [compl_compl] at h
    exact h.isConnected.isPreconnected
  have hgc : ContinuousOn g U :=
    continuousOn_ofSphereThree.comp hfc.continuousOn fun _ h => h
  obtain ⟨u, hu, hus⟩ : ∃ u ∈ U, ‖(circlePlane u).2‖ < 1 := by
    by_contra! h
    have hB : IsOpen {u | ‖(circlePlane u).2‖ < 1} :=
      isOpen_lt circlePlane.continuous.snd.norm continuous_const
    obtain ⟨u, hu, hun⟩ := (hcount.dense_compl ℝ).exists_mem_open hB
      ⟨0, by
        show ‖(circlePlane 0).2‖ < 1
        rw [show (circlePlane (0 : EuclideanSpace ℝ (Fin 3))).2 = 0 from
          Complex.ext (by simp [circlePlane_apply]) (by simp [circlePlane_apply]), norm_zero]
        exact one_pos⟩
    exact (lt_irrefl (1 : ℝ)) ((h u (by simpa using hu)).trans_lt hun)
  have key : HasLocalClass g u (sphereToPunctured 3) ↔ HasLocalClass g v (sphereToPunctured 3) := by
    refine hconn.induction₂ (fun a b ↦
      HasLocalClass g a (sphereToPunctured 3) ↔ HasLocalClass g b (sphereToPunctured 3))
      (fun a ha ↦ ?_) (fun _ _ _ _ _ _ h h' ↦ h.trans h') (fun _ _ _ _ h ↦ h.symm) hu hv
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU a ha
    have hpi := lt_min hr Real.pi_pos
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hpi)] with b hb
    refine hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball a _).isPreconnected
      (hgc.mono fun x hx => hrU (ball_subset_ball (min_le_left _ _) hx)) (fun x hx y hy e => ?_)
      (mem_ball_self hpi) hb
    refine injOn_circlePlane a (ball_subset_ball (min_le_right _ _) hx)
      (ball_subset_ball (min_le_right _ _) hy) (hf.injective ?_)
    have h' := congrArg toSphereThree e
    simp only [g, ← circlePlane_apply] at h'
    rwa [toSphereThree_ofSphereThree (hrU (ball_subset_ball (min_le_left _ _) hx)),
      toSphereThree_ofSphereThree (hrU (ball_subset_ball (min_le_left _ _) hy))] at h'
  have hext : ∀ w, ‖(circlePlane w).2‖ < 1 →
      solidTorusExtend τ (circlePlane w) = f (circlePlane w) := fun w hw =>
    (solidTorusExtend_apply τ ((circlePlane w).1,
      ⟨(circlePlane w).2, mem_closedBall_zero_iff.2 hw.le⟩)).trans (hfτ _)
  rw [isOrientationPreservingAt_iff]
  refine key.1 (isOrientationPreservingAt_iff.1 ?_)
  have h := ho.orientation u hus (by rw [← circlePlane_apply, hext u hus]; exact hu)
  refine isOrientationPreservingAt_iff.2 ((isOrientationPreservingAt_iff.1 h).congr ?_)
  filter_upwards [(isOpen_lt circlePlane.continuous.snd.norm continuous_const).mem_nhds
    (show ‖(circlePlane u).2‖ < 1 from hus)] with w hw
  exact congrArg ofSphereThree (hext w hw)

/-- A tube whose parallel at `(1, 1)` vanishes in the abelianised knot group is Seifert framed. -/
theorem IsTube.isSeifertFramed_of_parallel {τ : SolidTorus → SphereThree} (hc : IsTube τ)
    {K : Set SphereThree} (h : Knot.IsTube K τ)
    (hp : Abelianization.of (h.parallel (1, 1)) = 1) : IsSeifertFramed τ := by
  obtain rfl : tubeCore τ = K := h.tubeCore_eq
  refine ⟨hc, ?_⟩
  have hq : curveClass hc.longitudeLoop = h.parallel (1, 1) := by
    refine congrArg (fun γ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (Path.ext (funext fun t => ?_))
    refine Subtype.ext (congrArg τ ?_)
    simp only [SolidTorus.boundaryMap, circlePath]
    exact Prod.ext (one_mul _).symm rfl
  exact (congrArg (fun γ => Additive.ofMul (Abelianization.of γ)) hq).trans
    (congrArg Additive.ofMul hp)

end Canon

end
