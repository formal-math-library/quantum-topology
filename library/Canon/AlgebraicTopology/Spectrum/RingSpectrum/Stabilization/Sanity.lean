import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Stabilization
import Canon.Lemmas.FoundationalLemmas.LittleCubesComparison

/-!
# Tests for the stabilisation maps of the little cubes

The product of a rectilinear embedding with the interval keeps the last coordinate.  On the
morphisms the stabilisation maps agree with the stabilisation functors of the little cubes that are
given by corners.
-/

namespace ComplementaryLemmas.LittleCubes

universe u

open CategoryTheory Simplicial SSet InfinityCat FoundationalLemmas.LittleCubes

variable {k m n : ℕ}

/-- The product with the interval moves the first coordinates and keeps the last one. -/
theorem toFun_stabilize_snoc (c : RectEmb k) (x : Fin k → ℝ) (t : ℝ) :
    (stabilize c).toFun (Fin.snoc x t) = (Fin.snoc (c.toFun x) t : Fin (k + 1) → ℝ) := by
  funext i
  cases i using Fin.lastCases <;>
    simp [stabilize, RectEmb.toFun, RectEmb.scale, RectEmb.shift]

/-- In corners it is the product of a little cube with the unit interval. -/
theorem toCorner_stabilize (c : RectEmb k) : toCorner (stabilize c) = (toCorner c).stabilize := by
  ext i <;> cases i using Fin.lastCases <;>
    simp [toCorner, stabilize, Operad.LittleCube.stabilize, RectEmb.scale, RectEmb.shift]

/-- On the morphisms it agrees with the stabilisation functor of `Operad.LittleCubesTensor`. -/
theorem homHomeo_stabilizeHom (f : CubeFam.Hom k m n) :
    homHomeo (k + 1) m n (stabilizeHom f) =
      (Operad.LittleCubesTensor.stabilization k).map (X := m) (Y := n) (homHomeo k m n f) := by
  refine Subtype.ext (funext fun i => ?_)
  change slotEquiv (k + 1) n ((f.1 i).map id fun s => ⟨s.1, stabilize s.2⟩) =
    (slotEquiv k n (f.1 i)).map fun p => (p.1, p.2.stabilize)
  rcases f.1 i with _ | ⟨j, c⟩
  · rfl
  · exact congrArg (fun d => some (j, d)) (toCorner_stabilize c)

/-- The functor under the simplicial stabilisation functor takes the products of the morphisms with
the interval. -/
theorem underlying_stabilizationFunctor_map {m n : CubeFam k} (f : m ⟶ n) :
    (CoherentNerve.underlying (stabilizationFunctor k)).map f = stabilizeHom f := by
  rw [CoherentNerve.underlying_map, CubeFam.homEquiv'_eq]
  exact CubeFam.homEquiv'_symm_eq _

/-- The stabilisation map sends the edge of a morphism to the edge of its product with the
interval. -/
theorem stabilization_app_edge {m n : CubeFam k} (f : m ⟶ n) :
    (stabilization.{u} k).app _ (ULift.up (LittleCubesOperad.edge f)) =
      ULift.up (LittleCubesOperad.edge (stabilizeHom f)) := by
  have h := CoherentNerve.underlying_comp_map (CoherentNerve.ofOrderFunctor
    (CoherentNerve.down 1 ⋙ ComposableArrows.mk₁ f)) (stabilizationFunctor k)
    (CoherentNerve.edgePath (⟨0⟩ : ULift (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  rw [CoherentNerve.underlying_ofOrderFunctor_map_edgePath] at h
  refine congrArg ULift.up ((CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans ?_)
  exact congrArg (fun g => CoherentNerve.ofOrderFunctor (CoherentNerve.down 1 ⋙
    ComposableArrows.mk₁ g)) (h.trans (underlying_stabilizationFunctor_map f))

end ComplementaryLemmas.LittleCubes
