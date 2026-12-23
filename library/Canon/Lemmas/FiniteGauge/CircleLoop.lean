/-
The loop of the circle as a fundamental cycle, and singular simplices along a path.
-/
import Canon.Bordism.Cylinder
import Canon.Bordism.Ends
import Canon.Lemmas.FiniteGauge.ConstantSimplexPhase
import Canon.Lemmas.Manifold.TorusCubeCycle

/-!
# The loop of the circle and simplices along a path

The circle `ℝ / ℤ` is the torus of dimension one, and the cube of dimension one, the unit
segment read in the torus, is the singular simplex which runs once around the circle.  A path
in a space gives a singular simplex of dimension three whose last face is constant and whose
other faces are not.

## Main definitions

* `Manifold.FlatTorus.ofCircle`: the identification of the circle `ℝ / ℤ` with the torus of
  dimension one; `Manifold.FlatTorus.sigmaCircleHomeomorph`: the same as a homeomorphism from
  the disjoint union of one circle.
* `SingularSimplex.pathSimplex γ`: the singular simplex of dimension three that follows the
  path `γ` with its last barycentric coordinate.
* `BordismB.flatCircle`: the circle `ℝ / ℤ` as a closed oriented manifold.
* `BordismB.flatCircleHalfPath`: the path half way around the outgoing circle of the annulus.

## Main results

* `Manifold.FlatTorus.cubeCycle_one_eq_single`: the cube of dimension one is the loop of the
  circle.
* `SingularSimplex.δ_pathSimplex_three`, `SingularSimplex.δ_pathSimplex_ne`: the faces of the
  simplex of a path.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

noncomputable section

namespace Manifold.FlatTorus

/-- The circle `ℝ / ℤ` as the torus of dimension one: the class of `x` goes to the point of
`ℝ¹ / ℤ¹` with the coordinate `x`. -/
def ofCircle : C(UnitAddCircle, FlatTorus 1) :=
  ⟨fun x _ => x, continuous_pi fun _ => continuous_id⟩

/-- The identification of the circle with the torus of dimension one is injective. -/
theorem ofCircle_injective : Function.Injective ofCircle := fun _ _ h => congrFun h 0

/-- The identification of the circle with the torus of dimension one as a homeomorphism from
the disjoint union of one circle. -/
def sigmaCircleHomeomorph : (Σ _ : Unit, UnitAddCircle) ≃ₜ FlatTorus 1 where
  toFun p := ofCircle p.2
  invFun q := ⟨(), q 0⟩
  left_inv _ := rfl
  right_inv q := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  continuous_toFun := continuous_sigma fun _ => ofCircle.continuous
  continuous_invFun := continuous_sigmaMk.comp (continuous_apply 0)

/-- **The cube of dimension one is the loop of the circle**: the unit segment, read in the torus
of dimension one, is the singular simplex which sends the point with the barycentric
coordinates `(t₀, t₁)` to the class of `t₁`. -/
theorem cubeCycle_one_eq_single :
    cubeCycle 1 = Finsupp.single (SingularSimplex.ofMap (ofCircle.comp
      ⟨fun t : stdSimplex ℝ (Fin 2) => ((t.1 1 : ℝ) : UnitAddCircle),
        (AddCircle.continuous_mk' (1 : ℝ)).comp
          ((continuous_apply 1).comp continuous_subtype_val)⟩)) 1 := by
  rw [cubeCycle]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [affineChain, SingularSimplex.affineSimplex]
  have h1 : (Equiv.Perm.sign (default : Equiv.Perm (Fin 1)) : ℤˣ) = 1 := by
    rw [Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1, Equiv.Perm.sign_one]
  rw [h1, Units.val_one, one_smul]
  congr 2
  ext t
  funext i
  rw [Subsingleton.elim i 0]
  change proj (SingularSimplex.affine (cubeVertex default) t) 0 = ((t.1 1 : ℝ) : UnitAddCircle)
  rw [SingularSimplex.affine_apply, Fin.sum_univ_two]
  change (((t.1 0 • cubeVertex default 0 + t.1 1 • cubeVertex default 1 :
    EuclideanSpace ℝ (Fin 1)) 0 : ℝ) : UnitAddCircle) = _
  congr 1
  simp [cubeVertex_apply]

end Manifold.FlatTorus

namespace SingularSimplex

variable {X : Type} [TopologicalSpace X]

/-- The singular simplex of dimension three which follows a path `γ` with its last barycentric
coordinate: the point with the coordinates `(t₀, t₁, t₂, t₃)` goes to `γ t₃`. -/
def pathSimplex (γ : C(ℝ, X)) : (TopCat.toSSet.obj (TopCat.of X)) _⦋3⦌ :=
  ofMap (γ.comp ⟨fun t : stdSimplex ℝ (Fin 4) => t.1 3,
    (continuous_apply 3).comp continuous_subtype_val⟩)

/-- The last face of the simplex of a path is the constant simplex at the starting point. -/
theorem δ_pathSimplex_three (γ : C(ℝ, X)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 3 (pathSimplex γ) = FiniteGauge.constSimplex (γ 0) 2 := by
  rw [pathSimplex, δ_ofMap, FiniteGauge.constSimplex]
  congr 1
  ext s
  change γ ((stdSimplex.map (Fin.succAbove (3 : Fin 4)) s).1 3) = γ 0
  congr 1
  change (stdSimplex.map (Fin.succAbove (3 : Fin 4)) s : Fin 4 → ℝ) 3 = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  exact absurd (Finset.mem_filter.1 hk).2 (Fin.succAbove_ne 3 k)

/-- The other faces of the simplex of a path which is not at its starting point at the time `1`
are not the constant simplex at the starting point. -/
theorem δ_pathSimplex_ne (γ : C(ℝ, X)) (hγ : γ 1 ≠ γ 0) (i : Fin 4) (hi : i ≠ 3) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (pathSimplex γ) ≠ FiniteGauge.constSimplex (γ 0) 2 := by
  intro h
  refine hγ ?_
  have h1 := congrArg (fun σ => toMap σ (stdSimplex.vertex 2)) h
  rw [pathSimplex, δ_ofMap, FiniteGauge.constSimplex] at h1
  simp only [toMap_ofMap] at h1
  change γ ((stdSimplex.map (Fin.succAbove i) (stdSimplex.vertex (2 : Fin 3))).1 3) = γ 0 at h1
  rw [stdSimplex.map_vertex] at h1
  have h2 : Fin.succAbove i (2 : Fin 3) = 3 := by
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hi
  rw [h2] at h1
  have h3 : (stdSimplex.vertex (S := ℝ) (3 : Fin 4)).1 3 = 1 := by
    simp
  rwa [h3] at h1

end SingularSimplex

namespace BordismB

open Manifold

/-- The circle `ℝ / ℤ` with its standard orientation, a closed oriented manifold of dimension
one. -/
def flatCircle : ClosedOrientedManifold 1 :=
  ⟨FlatTorus 1, FlatTorus.orientation 1⟩

/-- The path which runs half way around the outgoing circle of the annulus `[0, 1] × S¹`: the
time `s` goes to the point of the outgoing circle with the coordinate `s / 2`. -/
def flatCircleHalfPath : C(ℝ, (cylinder flatCircle).carrier) :=
  (cylinder flatCircle).outEnd.comp (FlatTorus.ofCircle.comp
    ⟨fun s : ℝ => ((s / 2 : ℝ) : UnitAddCircle),
      (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.div_const 2)⟩)

/-- The path half way around the outgoing circle is not at its starting point at the time
`1`. -/
theorem flatCircleHalfPath_one_ne : flatCircleHalfPath 1 ≠ flatCircleHalfPath 0 := by
  intro h
  have h1 : ((cylinder flatCircle).outCollar (Manifold.halfLineMk 0,
      FlatTorus.ofCircle (((1 : ℝ) / 2 : ℝ) : UnitAddCircle))) =
      (cylinder flatCircle).outCollar (Manifold.halfLineMk 0,
        FlatTorus.ofCircle (((0 : ℝ) / 2 : ℝ) : UnitAddCircle)) := h
  have h2 := FlatTorus.ofCircle_injective
    (Prod.ext_iff.1 ((cylinder flatCircle).injective_outCollar h1)).2
  rw [zero_div, AddCircle.coe_zero, AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨n, hn⟩ := h2
  have h3 : (n : ℝ) = 1 / 2 := by simpa using hn
  have h4 : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact_mod_cast this
  omega

end BordismB
