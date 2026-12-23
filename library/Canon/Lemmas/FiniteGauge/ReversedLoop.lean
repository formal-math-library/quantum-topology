/-
The loop of the circle run backwards.
-/
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.CircleLoop

/-!
# The loop of the circle run backwards

The singular simplex of the circle `ℝ / ℤ` which sends the point with the barycentric
coordinates `(t₀, t₁)` to the class of `t₀` runs once around the circle against the parameter.
Together with the loop of the circle it bounds, up to a constant loop, the triangle folded onto
the circle along its middle coordinate; so it represents the opposite of the fundamental class.

## Main definitions

* `Manifold.FlatTorus.foldedTriangle`: the triangle folded onto the circle along its middle
  coordinate.

## Main results

* `Manifold.FlatTorus.isFundamentalCycle_neg_single_reversedLoop`: minus the loop of the circle
  run backwards is a fundamental cycle of the circle with its standard orientation.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

noncomputable section

namespace Manifold.FlatTorus

/-- The singular simplex of dimension two of the circle which sends the point with the
barycentric coordinates `(t₀, t₁, t₂)` to the class of `t₁`: the triangle folded onto the circle
along its middle coordinate. -/
def foldedTriangle : C(stdSimplex ℝ (Fin 3), FlatTorus 1) :=
  ofCircle.comp ⟨fun t => ((t.1 1 : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_apply 1).comp continuous_subtype_val)⟩

/-- The face of the folded simplex opposite to the vertex `0` is the loop of the circle run
backwards: the point with the barycentric coordinates `(t₀, t₁)` goes to the class of `t₀`. -/
theorem δ_zero_foldedTriangle :
    (TopCat.toSSet.obj (TopCat.of (FlatTorus 1))).δ 0 (SingularSimplex.ofMap foldedTriangle) =
      SingularSimplex.ofMap (ofCircle.comp
        ⟨fun t : stdSimplex ℝ (Fin 2) => ((t.1 0 : ℝ) : UnitAddCircle),
          (AddCircle.continuous_mk' (1 : ℝ)).comp
            ((continuous_apply 0).comp continuous_subtype_val)⟩) := by
  rw [SingularSimplex.δ_ofMap]
  congr 1
  ext s
  change ofCircle (((stdSimplex.map (Fin.succAbove (0 : Fin 3)) s).1 1 : ℝ) : UnitAddCircle) =
    ofCircle ((s.1 0 : ℝ) : UnitAddCircle)
  congr 2
  change (stdSimplex.map (Fin.succAbove (0 : Fin 3)) s : Fin 3 → ℝ) 1 = s.1 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have hf : (Finset.univ.filter fun k : Fin 2 => Fin.succAbove (0 : Fin 3) k = 1) = {0} := by
    decide
  rw [hf, Finset.sum_singleton]
  rfl

/-- The face of the folded simplex opposite to the vertex `1` is constant. -/
theorem δ_one_foldedTriangle :
    (TopCat.toSSet.obj (TopCat.of (FlatTorus 1))).δ 1 (SingularSimplex.ofMap foldedTriangle) =
      FiniteGauge.constSimplex (ofCircle 0) 1 := by
  rw [SingularSimplex.δ_ofMap, FiniteGauge.constSimplex]
  congr 1
  ext s
  change ofCircle (((stdSimplex.map (Fin.succAbove (1 : Fin 3)) s).1 1 : ℝ) : UnitAddCircle) =
    ofCircle 0
  congr 1
  have h1 : (stdSimplex.map (Fin.succAbove (1 : Fin 3)) s).1 1 = 0 := by
    change (stdSimplex.map (Fin.succAbove (1 : Fin 3)) s : Fin 3 → ℝ) 1 = 0
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    exact absurd (Finset.mem_filter.1 hk).2 (Fin.succAbove_ne 1 k)
  rw [h1, AddCircle.coe_zero]

/-- The face of the folded simplex opposite to the vertex `2` is the loop of the circle: the
point with the barycentric coordinates `(t₀, t₁)` goes to the class of `t₁`. -/
theorem δ_two_foldedTriangle :
    (TopCat.toSSet.obj (TopCat.of (FlatTorus 1))).δ 2 (SingularSimplex.ofMap foldedTriangle) =
      SingularSimplex.ofMap (ofCircle.comp
        ⟨fun t : stdSimplex ℝ (Fin 2) => ((t.1 1 : ℝ) : UnitAddCircle),
          (AddCircle.continuous_mk' (1 : ℝ)).comp
            ((continuous_apply 1).comp continuous_subtype_val)⟩) := by
  rw [SingularSimplex.δ_ofMap]
  congr 1
  ext s
  change ofCircle (((stdSimplex.map (Fin.succAbove (2 : Fin 3)) s).1 1 : ℝ) : UnitAddCircle) =
    ofCircle ((s.1 1 : ℝ) : UnitAddCircle)
  congr 2
  change (stdSimplex.map (Fin.succAbove (2 : Fin 3)) s : Fin 3 → ℝ) 1 = s.1 1
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have hf : (Finset.univ.filter fun k : Fin 2 => Fin.succAbove (2 : Fin 3) k = 1) = {1} := by
    decide
  rw [hf, Finset.sum_singleton]
  rfl

/-- **The loop of the circle run backwards represents the opposite class**: minus the singular
simplex which sends the point with the barycentric coordinates `(t₀, t₁)` to the class of `t₀`
is a fundamental cycle of the circle with its standard orientation.  The sum of this simplex
and the loop of the circle is the boundary of the folded simplex, up to a constant loop. -/
theorem isFundamentalCycle_neg_single_reversedLoop :
    IsFundamentalCycle (orientation 1) (-Finsupp.single (SingularSimplex.ofMap (ofCircle.comp
      ⟨fun t : stdSimplex ℝ (Fin 2) => ((t.1 0 : ℝ) : UnitAddCircle),
        (AddCircle.continuous_mk' (1 : ℝ)).comp
          ((continuous_apply 0).comp continuous_subtype_val)⟩)) (1 : ℤ)) := by
  have hb : singularChainBoundary (FlatTorus 1) 2
      (Finsupp.single (SingularSimplex.ofMap foldedTriangle) 1) =
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of (FlatTorus 1))).δ 0
          (SingularSimplex.ofMap foldedTriangle)) 1 -
        Finsupp.single ((TopCat.toSSet.obj (TopCat.of (FlatTorus 1))).δ 1
          (SingularSimplex.ofMap foldedTriangle)) 1 +
        Finsupp.single ((TopCat.toSSet.obj (TopCat.of (FlatTorus 1))).δ 2
          (SingularSimplex.ofMap foldedTriangle)) 1 := by
    rw [singularChainBoundary_single_eq_sum_single, Fin.sum_univ_three]
    simp [sub_eq_add_neg]
  have h := (isFundamentalCycle_cubeCycle 0).add_boundary (n := 0)
    (-(Finsupp.single (FiniteGauge.constSimplex (ofCircle 0) 2) 1 +
      Finsupp.single (SingularSimplex.ofMap foldedTriangle) 1)) rfl
  rw [map_neg, map_add, FiniteGauge.singularChainBoundary_single_constSimplex_two, hb,
    δ_zero_foldedTriangle, δ_one_foldedTriangle, δ_two_foldedTriangle, cubeCycle_one_eq_single] at h
  convert h using 1
  abel

end Manifold.FlatTorus
