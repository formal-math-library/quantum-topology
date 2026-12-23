import Canon.Bridge.Proofs.Knot.ConeDegree
import Canon.Knot.SolidTorusOrientation
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.TopologicalTube

/-!
# Orientation-preserving tubes as topological tubes of the other part of the library

An embedding of the solid torus in the `3`-sphere that preserves orientation in the sense of
`Knot.PreservesOrientation`, by the local degree of its radial extension to `ℝ⁴`, is an
`Canon.IsTopologicalTube`, whose local degree is taken in the stereographic chart.

## Main results

* `Knot.isTopologicalTube_of_preservesOrientation`
* `Knot.IsTube.isTopologicalTube`
-/

noncomputable section

open Set Metric Topology Filter

namespace Knot

/-- An orientation-preserving topological embedding of the solid torus in the `3`-sphere is a
topological tube in the sense of the stereographic chart. -/
theorem isTopologicalTube_of_preservesOrientation
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : IsEmbedding ν) (hor : PreservesOrientation ν) : Canon.IsTopologicalTube ν := by
  refine ⟨hν, fun v hv hN => ?_⟩
  let E3 := EuclideanSpace ℝ (Fin 3)
  let ext : E3 → Canon.SphereThree := fun x => Canon.solidTorusExtend ν (Canon.circlePlane x)
  let g : E3 → E3 := fun x => Canon.ofSphereThree (ext x)
  let B : Set E3 := {x | ‖(Canon.circlePlane x).2‖ < 1}
  have hB : IsOpen B := isOpen_lt Canon.circlePlane.continuous.snd.norm continuous_const
  have hext : ContinuousOn ext B :=
    (Canon.continuousOn_solidTorusExtend hν).comp Canon.circlePlane.continuous.continuousOn
      fun x (hx : ‖(Canon.circlePlane x).2‖ < 1) => hx.le
  let U : Set E3 := (B ∩ ext ⁻¹' {Canon.SphereThree.northPole}ᶜ) ∩ ball v Real.pi
  have hU : IsOpen U :=
    (hext.isOpen_inter_preimage hB isOpen_compl_singleton).inter isOpen_ball
  have hc : ContinuousOn g U := Canon.continuousOn_ofSphereThree.comp
    (hext.mono fun x hx => hx.1.1) fun x hx => hx.1.2
  have happly : ∀ x (hx : x ∈ B),
      ext x = ν ((Canon.circlePlane x).1,
        ⟨(Canon.circlePlane x).2, mem_closedBall_zero_iff.2 (le_of_lt hx)⟩) := fun x hx =>
    Canon.solidTorusExtend_apply ν ((Canon.circlePlane x).1,
      ⟨(Canon.circlePlane x).2, mem_closedBall_zero_iff.2 (le_of_lt hx)⟩)
  have hi : InjOn g U := by
    intro x hx y hy e
    have h := congrArg Canon.toSphereThree e
    simp only [g, Canon.toSphereThree_ofSphereThree hx.1.2,
      Canon.toSphereThree_ofSphereThree hy.1.2] at h
    rw [happly x hx.1.1, happly y hy.1.1] at h
    have h' := hν.injective h
    refine Canon.injOn_circlePlane v hx.2 hy.2 (Prod.ext ?_ ?_)
    · exact congrArg (fun q : Circle × closedBall (0 : ℂ) 1 => q.1) h'
    · exact congrArg (fun q : Circle × closedBall (0 : ℂ) 1 => (q.2 : ℂ)) h'
  let u : EuclideanSpace ℝ (Fin 4) := !₂[1, v 0, v 1, v 2]
  have htail : Bridge.lastThree u = v := by
    rw [Bridge.lastThree_apply]
    ext i
    fin_cases i <;> simp [u]
  have hvU : v ∈ U := ⟨⟨hv, hN⟩, mem_ball_self Real.pi_pos⟩
  have hu0 : (0 : ℝ) < u 0 := by simp [u]
  have hu23 : u 2 ^ 2 + u 3 ^ 2 < 1 := by
    have h : ‖(Canon.circlePlane v).2‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).2 hv
    rw [Complex.sq_norm] at h
    simp [Canon.circlePlane, Complex.normSq_apply] at h
    simp [u]
    nlinarith
  have hcone : IsOrientationPreservingAt (Bridge.radialExtension g) u := by
    refine (hor u hu0 hu23).congr ?_
    have hnear : ∀ᶠ w in 𝓝 u, Bridge.lastThree w ∈ U :=
      (Bridge.lastThree.continuous.tendsto u).eventually (htail ▸ hU.mem_nhds hvU)
    filter_upwards [hnear] with w hw
    have hx : ext (Bridge.lastThree w) ≠ Canon.SphereThree.northPole := hw.1.2
    have hp : ‖(⟨w 2, w 3⟩ : ℂ)‖ ≤ 1 := by
      have h : ‖(Canon.circlePlane (Bridge.lastThree w)).2‖ < 1 := hw.1.1
      simpa [Canon.circlePlane, Bridge.lastThree_apply] using h.le
    have harg : (Circle.exp (w 1), discPoint ⟨w 2, w 3⟩) =
        (((Canon.circlePlane (Bridge.lastThree w)).1,
          ⟨(Canon.circlePlane (Bridge.lastThree w)).2,
            mem_closedBall_zero_iff.2 (le_of_lt hw.1.1)⟩) : Circle × closedBall (0 : ℂ) 1) := by
      refine Prod.ext ?_ (Subtype.ext ?_)
      · simp [Canon.circlePlane, Bridge.lastThree_apply]
      · simp [discPoint, max_eq_left hp, Canon.circlePlane, Bridge.lastThree_apply]
    change w 0 • (ν (Circle.exp (w 1), discPoint ⟨w 2, w 3⟩) : EuclideanSpace ℝ (Fin 4)) =
      w 0 • (Canon.toSphereThree (Canon.ofSphereThree (ext (Bridge.lastThree w))) :
        EuclideanSpace ℝ (Fin 4))
    rw [Canon.toSphereThree_ofSphereThree hx, happly _ hw.1.1, harg]
  have := (Bridge.preservingAt_radialExtension_iff hU hc hi hu0 (htail.symm ▸ hvU)).1 hcone
  rwa [htail] at this

/-- An orientation-preserving tube of a knot in the `3`-sphere is a topological tube. -/
theorem IsTube.isTopologicalTube {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : IsTube K ν) (hor : PreservesOrientation ν) : Canon.IsTopologicalTube ν :=
  isTopologicalTube_of_preservesOrientation hν.1 hor

end Knot
