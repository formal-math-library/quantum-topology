import Canon.Hyperbolic.PoincareExtension
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Hyperbolic 3-space: the metric space and its isometries

This file makes the upper half-space `Hyperbolic.UpperHalfSpace` a metric space for the hyperbolic
distance, lets `SL(2, ℂ)` act on it by the Poincaré extension `Hyperbolic.poincareExtension` of
the Möbius transformations, and defines the homomorphism `Hyperbolic.moebius` into the isometry
group, with its range `Hyperbolic.orientationPreserving`.

The full isometry group of hyperbolic 3-space is Mathlib's group
`UpperHalfSpace ≃ᵢ UpperHalfSpace`.
-/

open ComplexConjugate MeasureTheory

noncomputable section

namespace Hyperbolic

namespace UpperHalfSpace

/-- The hyperbolic distance from a point to itself is zero. -/
theorem hyperbolicDist_self (p : UpperHalfSpace) : hyperbolicDist p p = 0 :=
  HalfSpaceAux.arsinh_self p.z p.t

/-- The hyperbolic distance is symmetric. -/
theorem hyperbolicDist_comm (p q : UpperHalfSpace) : hyperbolicDist p q = hyperbolicDist q p :=
  HalfSpaceAux.arsinh_comm p.z q.z p.t q.t

/-- The hyperbolic distance satisfies the triangle inequality. -/
theorem hyperbolicDist_triangle (p q r : UpperHalfSpace) :
    hyperbolicDist p r ≤ hyperbolicDist p q + hyperbolicDist q r :=
  HalfSpaceAux.arsinh_triangle p.z q.z r.z p.t_pos q.t_pos r.t_pos

/-- Two points at hyperbolic distance zero are equal. -/
theorem eq_of_hyperbolicDist_eq_zero {p q : UpperHalfSpace} (h : hyperbolicDist p q = 0) :
    p = q :=
  ext (HalfSpaceAux.eq_of_arsinh_eq_zero p.t_pos q.t_pos h).1
    (HalfSpaceAux.eq_of_arsinh_eq_zero p.t_pos q.t_pos h).2

/-- The metric space structure of the hyperbolic distance, with the topology that the distance
generates. The instance below replaces this topology by the equal topology of a subset of
`ℂ × ℝ`. -/
@[reducible]
def metricSpaceAux : MetricSpace UpperHalfSpace where
  dist := hyperbolicDist
  dist_self := hyperbolicDist_self
  dist_comm := hyperbolicDist_comm
  dist_triangle := hyperbolicDist_triangle
  eq_of_dist_eq_zero := eq_of_hyperbolicDist_eq_zero

/-- The topology of the upper half-space as a subset of `ℂ × ℝ` is the topology of the hyperbolic
distance. -/
theorem instTopologicalSpace_eq :
    (instTopologicalSpace : TopologicalSpace UpperHalfSpace) =
      metricSpaceAux.toUniformSpace.toTopologicalSpace := by
  refine le_antisymm (continuous_id_iff_le.1 ?_) (continuous_id_iff_le.1 ?_)
  · exact (@continuous_iff_continuous_dist UpperHalfSpace UpperHalfSpace
      metricSpaceAux.toPseudoMetricSpace _ _).2 HalfSpaceAux.continuous_rawDist
  · refine continuous_induced_rng.2 ?_
    refine (@Metric.continuous_iff UpperHalfSpace (ℂ × ℝ)
      metricSpaceAux.toPseudoMetricSpace _ _).2 fun q ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := HalfSpaceAux.dist_prod_lt_of_rawDist_lt q.z q.t_pos hε
    exact ⟨δ, hδ, fun p hp => h p.z p.t p.t_pos hp⟩

/-- The upper half-space with the hyperbolic distance is a metric space. -/
instance : MetricSpace UpperHalfSpace :=
  metricSpaceAux.replaceTopology instTopologicalSpace_eq

end UpperHalfSpace

/-- The Poincaré extension of the identity matrix is the identity. -/
theorem poincareExtension_one (p : UpperHalfSpace) : poincareExtension 1 p = p :=
  UpperHalfSpace.ext (HalfSpaceAux.mob_one p.z p.t).1 (HalfSpaceAux.mob_one p.z p.t).2

/-- The Poincaré extension of a product of matrices is the composite of their Poincaré
extensions. -/
theorem poincareExtension_mul (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    poincareExtension (g * h) p = poincareExtension g (poincareExtension h p) :=
  UpperHalfSpace.ext (HalfSpaceAux.mob_mul g h p.z p.t_pos).1
    (HalfSpaceAux.mob_mul g h p.z p.t_pos).2

/-- The Poincaré extension of a matrix of `SL(2, ℂ)` preserves the hyperbolic distance. -/
theorem dist_poincareExtension (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p q : UpperHalfSpace) :
    dist (poincareExtension g p) (poincareExtension g q) = dist p q :=
  HalfSpaceAux.mob_dist (HalfSpaceAux.det_entries g) p.z q.z p.t_pos q.t_pos

namespace UpperHalfSpace

/-- The action of `SL(2, ℂ)` on the upper half-space by the Poincaré extension of Möbius
transformations. -/
instance : SMul (Matrix.SpecialLinearGroup (Fin 2) ℂ) UpperHalfSpace where
  smul g p := poincareExtension g p

/-- The Poincaré extension is a group action of `SL(2, ℂ)`. -/
instance : MulAction (Matrix.SpecialLinearGroup (Fin 2) ℂ) UpperHalfSpace where
  one_smul := poincareExtension_one
  mul_smul := poincareExtension_mul

/-- `SL(2, ℂ)` acts on the upper half-space by isometries of the hyperbolic distance. -/
instance : IsIsometricSMul (Matrix.SpecialLinearGroup (Fin 2) ℂ) UpperHalfSpace where
  isometry_smul g := Isometry.of_dist_eq (dist_poincareExtension g)

end UpperHalfSpace

/-- The action of `SL(2, ℂ)` on hyperbolic 3-space as a homomorphism into its isometry group: a
matrix is sent to the Poincaré extension of its Möbius transformation.

See more: purcell-hyperbolic-knot-theory p.49
Convention: the action of `PSL(2, ℂ)` is given on matrices of `SL(2, ℂ)`; the matrices `A` and `-A` are sent to the same isometry, and only `1` and `-1` to the identity. -/
def moebius : Matrix.SpecialLinearGroup (Fin 2) ℂ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) where
  toFun g := IsometryEquiv.constSMul g
  map_one' := IsometryEquiv.ext fun p => one_smul (Matrix.SpecialLinearGroup (Fin 2) ℂ) p
  map_mul' g h := IsometryEquiv.ext fun p => mul_smul g h p

/-- The isometries of hyperbolic 3-space that are Poincaré extensions of Möbius transformations:
the image of `SL(2, ℂ)` in the isometry group, a copy of `PSL(2, ℂ)`. By a theorem that is not
proved here these are the isometries that preserve the orientation; the definition makes no
reference to an orientation of the upper half-space. -/
def orientationPreserving : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  moebius.range

end Hyperbolic
