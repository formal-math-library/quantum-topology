/-
Classes of the torus pulled back through a space in which a circle is collapsed.
-/
import Canon.Lemmas.Manifold.TorusFirstCohomology

/-!
# Classes of the torus pulled back through a collapse of a circle

Let `g` be a continuous map of the torus `ℝ² / ℤ²` into a space `X` which is constant on the
circle `t = 0`.  The classes of degree one pulled back from `X` have no period along this
circle, so they are multiples of the first winding class.  If moreover `X` maps back to the
torus so that the composite is the projection `(t, s) ↦ (t, 0)`, they are all the multiples of
the first winding class.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite
open Manifold Manifold.FlatTorus

noncomputable section

namespace BordismB.SphereTorus

/-- A cocycle of degree one vanishes on a segment whose two end points coincide: the triangle
with three equal vertices has this segment as each of its three faces. -/
theorem apply_seg_self {X : Type} [TopologicalSpace X] {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (φ : singularCocyclesB ℤ X ℤ 1) (g : C(E, X)) (P : E) :
    φ.1 (SingularSimplex.seg g P P) = 0 := by
  have h := congrFun (mem_singularCocycles_iff.1 φ.2) (SingularSimplex.tri g P P P)
  rw [singularCoboundary_one_apply, SingularSimplex.δ_zero_tri, SingularSimplex.δ_one_tri,
    SingularSimplex.δ_two_tri] at h
  simpa using h

/-- The value at a point of the standard simplex of the image, under a map `g` of the torus, of
a segment of the plane read in the torus. -/
theorem toMap_map_seg {X : Type} [TopologicalSpace X] (g : C(FlatTorus 2, X))
    (P Q : EuclideanSpace ℝ (Fin 2)) (s : stdSimplex ℝ (Fin 2)) :
    SingularSimplex.toMap ((TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋1⦌)
        (SingularSimplex.seg (projMap 2) P Q)) s = g (proj ((1 - s 1) • P + s 1 • Q)) := by
  change g (SingularSimplex.toMap (SingularSimplex.seg (projMap 2) P Q) s) = _
  rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  change g (proj (SingularSimplex.affine ![P, Q] s)) = _
  rw [SingularSimplex.affine_pair]

/-- A map of the torus which is constant on the circle `t = 0` sends the left side of the unit
square to the same singular simplex as the constant segment at the origin. -/
theorem map_seg_left_eq {X : Type} [TopologicalSpace X] (g : C(FlatTorus 2, X))
    (hg : ∀ s : ℝ, g (proj !₂[0, s]) = g (proj 0)) :
    (TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋1⦌)
        (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)) =
      (TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋1⦌)
        (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 0)) := by
  refine SingularSimplex.ext_toMap fun s => ?_
  rw [toMap_map_seg, toMap_map_seg]
  have h1 : (1 - s 1) • pt 0 0 + s 1 • pt 0 1 = !₂[0, s 1] := by
    ext i
    fin_cases i <;> simp [pt]
  have h2 : (1 - s 1) • pt 0 0 + s 1 • pt 0 0 = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp [pt]
  rw [h1, h2, hg, hg]

/-- A class of degree one pulled back along a map of the torus which is constant on the circle
`t = 0` has no period along this circle. -/
theorem periodTwo_map_eq_zero {X : Type} [TopologicalSpace X] (g : C(FlatTorus 2, X))
    (hg : ∀ s : ℝ, g (proj !₂[0, s]) = g (proj 0)) (b : singularCohomologyB ℤ X ℤ 1) :
    periodTwo ℤ (singularCohomologyB.map ℤ ℤ 1 g b) = 0 := by
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  rw [singularCohomologyB.map_mk, periodTwo_mk, coe_singularCocycleMap, singularCochainMap_apply,
    map_seg_left_eq g hg]
  exact apply_seg_self (singularCocycleMap ℤ ℤ 1 g ψ) (projMap 2) (pt 0 0)

/-- A map of the torus which is the projection `(t, s) ↦ (t, 0)` fixes the lower side of the
unit square. -/
theorem map_seg_lower_eq (h : C(FlatTorus 2, FlatTorus 2))
    (hh : ∀ z : EuclideanSpace ℝ (Fin 2), h (proj z) = proj !₂[z 0, 0]) :
    (TopCat.toSSet.map (TopCat.ofHom h)).app (op ⦋1⦌)
        (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) =
      SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0) := by
  refine SingularSimplex.ext_toMap fun s => ?_
  rw [toMap_map_seg, hh, SingularSimplex.seg, SingularSimplex.affineSimplex,
    SingularSimplex.toMap_ofMap]
  change _ = proj (SingularSimplex.affine ![pt 0 0, pt 1 0] s)
  rw [SingularSimplex.affine_pair]
  refine congrArg proj ?_
  ext i
  fin_cases i <;> simp [pt]

/-- The first winding class of the torus is pulled back to itself by a map of the torus which
is the projection `(t, s) ↦ (t, 0)`. -/
theorem map_windingClassOne_of_proj_fst (h : C(FlatTorus 2, FlatTorus 2))
    (hh : ∀ z : EuclideanSpace ℝ (Fin 2), h (proj z) = proj !₂[z 0, 0]) :
    singularCohomologyB.map ℤ ℤ 1 h (windingClassOne ℤ) = windingClassOne ℤ := by
  refine eq_of_periodOne_eq_of_periodTwo_eq ℤ ?_ ?_
  · rw [periodOne_windingClassOne, windingClassOne, singularCohomologyB.map_mk, periodOne_mk,
      coe_singularCocycleMap, singularCochainMap_apply, map_seg_lower_eq h hh]
    exact windingCocycleOne_lower ℤ
  · rw [periodTwo_windingClassOne]
    refine periodTwo_map_eq_zero h (fun s => ?_) _
    rw [hh, hh]
    simp

/-- Let `g` map the torus to a space `X`, constantly on the circle `t = 0`, and let `r` map `X`
back to the torus so that `r ∘ g` is the projection `(t, s) ↦ (t, 0)`.  Then the classes of
degree one of the torus pulled back from `X` along `g` are the multiples of the first winding
class. -/
theorem range_map_eq_span_windingClassOne {X : Type} [TopologicalSpace X] (g : C(FlatTorus 2, X))
    (r : C(X, FlatTorus 2)) (hg : ∀ s : ℝ, g (proj !₂[0, s]) = g (proj 0))
    (hr : ∀ z : EuclideanSpace ℝ (Fin 2), r (g (proj z)) = proj !₂[z 0, 0]) :
    LinearMap.range (singularCohomologyB.map ℤ ℤ 1 g) = Submodule.span ℤ {windingClassOne ℤ} := by
  refine le_antisymm ?_ ?_
  · rintro v ⟨b, rfl⟩
    refine Submodule.mem_span_singleton.2
      ⟨periodOne ℤ (singularCohomologyB.map ℤ ℤ 1 g b), ?_⟩
    refine eq_of_periodOne_eq_of_periodTwo_eq ℤ ?_ ?_
    · refine (map_smul (periodOne ℤ) _ _).trans ?_
      rw [periodOne_windingClassOne, smul_eq_mul, mul_one]
    · refine (map_smul (periodTwo ℤ) _ _).trans ?_
      rw [periodTwo_windingClassOne, smul_zero, periodTwo_map_eq_zero g hg b]
  · rw [Submodule.span_singleton_le_iff_mem]
    have hcomp := LinearMap.congr_fun (singularCohomologyB.map_comp ℤ ℤ 1 r g) (windingClassOne ℤ)
    rw [map_windingClassOne_of_proj_fst (r.comp g) hr] at hcomp
    exact ⟨singularCohomologyB.map ℤ ℤ 1 r (windingClassOne ℤ), hcomp.symm⟩

end BordismB.SphereTorus
