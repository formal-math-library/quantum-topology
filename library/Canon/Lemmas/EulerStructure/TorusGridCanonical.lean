/-
The data of Turaev's correspondence of Euler structures on a triangulated torus.
-/
import Canon.Lemmas.EulerStructure.SphereCanonical
import Canon.Lemmas.EulerStructure.TorusGridField
import Canon.Lemmas.EulerStructure.TorusSquareChart
import Canon.Lemmas.EulerStructure.TorusSquareExtension

/-!
# Euler structures of the triangulated torus

The torus `ℝ² / ℤ²` is triangulated by the grid of nine squares, each cut along a diagonal: nine
vertices, twenty-seven edges and eighteen triangles, so that its Euler characteristic vanishes.
The singular field of this triangulation has its zeros at the fifty-four barycentres, and they
lie in the image of one open square of side `24 / 25`.  Inside the image of this square the field
is replaced by a field without zeros, and a spider of arcs joins the barycentres there.

## Main results

* `Manifold.signedCellSum_one_torusGridCW`: the alternating number of simplices is zero.
* `Manifold.torusGridSingularCoeff_barycentre`: the singular field vanishes at the barycentres.
* `Manifold.exists_eulerChain_torusGridTriangulation`: the data of Turaev's correspondence, an
  Euler chain through the barycentres inside a ball and a vector field without zeros which
  outside the ball is the singular field of the triangulation.
* `Manifold.isRelativeVectorField_flatTorus_two`: continuous coefficients without zeros in the
  coordinate frame give a relative vector field of the torus.
-/

open scoped Manifold ContDiff
open Set Metric Topology Topology.CWComplex AlgebraicTopology AbstractSimplicialComplex

namespace Manifold

open FlatTorus

/-- The triangulation of the torus `ℝ² / ℤ²` by the grid of nine squares, each cut along a
diagonal: the point with barycentric coordinates `y` in the triangle of a square goes to the
image in the torus of the point of the plane with the same barycentric coordinates in the
triangle with vertices in `(1 / 3) ℤ²`. -/
noncomputable def torusGridTriangulation : TriangulationB (FlatTorus 2) :=
  TriangulationB.ofHomeomorph torusGrid torusGridHomeomorph

/-- The CW structure of the torus triangulated by the grid: its cells are the simplices. -/
@[reducible] noncomputable def torusGridCW : Topology.CWComplex (univ : Set (FlatTorus 2)) :=
  torusGridTriangulation.cwComplex

attribute [local instance] torusGridCW

/-- The CW structure of the triangulated torus is finite. -/
theorem finite_torusGridCW : Topology.RelCWComplex.Finite (univ : Set (FlatTorus 2)) :=
  torusGridTriangulation.finite_cwComplex

attribute [local instance] finite_torusGridCW

/-- Membership in the grid is decidable: a nonempty set of vertices contained in one of the
eighteen triangles. -/
instance decidablePredMemTorusGrid : DecidablePred (· ∈ torusGrid.faces) := fun s =>
  inferInstanceAs (Decidable (s.Nonempty ∧ ∃ i j, s ⊆ gridLower i j ∨ s ⊆ gridUpper i j))

set_option maxRecDepth 100000 in
/-- The triangulation of the torus by the grid has as many simplices of even as of odd
dimension: nine vertices and eighteen triangles, twenty-seven edges. -/
theorem signedCellSum_one_torusGridCW :
    signedCellSum (fun _ : Σ n, cell (Set.univ : Set (FlatTorus 2)) n => (1 : ℤ)) = 0 := by
  rw [TriangulationB.signedCellSum_eq_finsum_faces]
  show ∑ᶠ s : {s : Finset (Fin 9) // s ∈ torusGrid.faces},
    (-1 : ℤ) ^ (s.1.card - 1) • (1 : ℤ) = 0
  rw [finsum_eq_sum_of_fintype]
  decide

/-- The singular field of the triangulated torus vanishes at the barycentres of the simplices. -/
theorem torusGridSingularCoeff_barycentre (s : Finset (Fin 9)) (hs : s ∈ torusGrid.faces) :
    torusGridSingularCoeff (torusGridTriangulation.barycentre s hs) = 0 := by
  obtain ⟨i, j, h⟩ := exists_square_of_mem_torusGrid hs
  have hy : ∀ k, k ∉ s → (torusGridTriangulation.barycentreCoord s hs).1 k = 0 :=
    fun k hk => if_neg hk
  have h1 := torusGridSingularCoeff_eq_gridLinear (torusGridTriangulation.barycentreCoord s hs)
    (h _ hy).1
  have h2 : gridSingular (torusGridTriangulation.barycentreCoord s hs).1 = 0 :=
    mul_sum_sq_sub_barycentre s
  rw [h2, map_zero] at h1
  exact h1

/-- **The data of Turaev's correspondence on the triangulated torus.**  For the torus
`ℝ² / ℤ²` triangulated by the grid there are an Euler chain `ξ` whose points are the
barycentres of the simplices, an open embedding `φ` of the plane whose disc `φ (B(0, 1))`
carries `ξ`, and continuous coefficients `c` without zeros which outside the disc are the
coefficients of the singular field of the triangulation in the coordinate frame. -/
theorem exists_eulerChain_torusGridTriangulation :
    ∃ (ξ : EulerChain (FlatTorus 2)) (φ : EuclideanSpace ℝ (Fin 2) → FlatTorus 2)
      (c : FlatTorus 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ k, ξ.point k = torusGridTriangulation.barycentre k.2.down.1 k.2.down.2.1) ∧
      IsOpenEmbedding φ ∧
      (∃ ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of ↥(φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1))).X 1,
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ :
              C(↥(φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1), FlatTorus 2)))).f 1).hom ζ =
          ξ.chain) ∧
      Continuous c ∧ (∀ x, c x ≠ 0) ∧
      ∀ x, x ∉ φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → c x = torusGridSingularCoeff x := by
  let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ => 19 / 36
  obtain ⟨U, hU, hU0, hUV⟩ := SmoothEulerStructure.exists_continuous_ne_zero_of_ne_zero_on_frame
    continuous_torusGridSingularCoeff c₀ (r := 12 / 25) (by norm_num) (by norm_num)
    fun x h1 h2 => torusGridSingularCoeff_ne_zero_of_frame h1 h2
  have hout : ∀ q, q ∉ squareChart c₀ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      U q = torusGridSingularCoeff q := by
    intro q hq
    obtain ⟨x, rfl, hx⟩ := exists_proj_eq_of_abs_le c₀ q
    refine hUV x hx ?_
    by_contra hne
    push Not at hne
    exact hq (proj_mem_squareChart_image_ball hne)
  have hbary : ∀ s (hs : s ∈ torusGridTriangulation.faces),
      torusGridTriangulation.barycentre s hs ∈
        squareChart c₀ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro s hs
    by_contra hq
    exact hU0 _ ((hout _ hq).trans (torusGridSingularCoeff_barycentre s hs))
  have hφ := isOpenEmbedding_squareChart c₀
  have hP : PathConnectedSpace ↥(squareChart c₀ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      (((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
        (nonempty_ball.2 one_pos)).image hφ.continuous)
  obtain ⟨ξ, hξ, ζ, hζ⟩ := torusGridTriangulation.exists_eulerChain_barycentre
    signedCellSum_one_torusGridCW _ hbary
  exact ⟨ξ, squareChart c₀, U, hξ, hφ, ⟨ζ, hζ⟩, hU, hU0, hout⟩

/-- Continuous coefficients in the coordinate frame give a continuous vector field of the torus
`ℝ² / ℤ²`. -/
theorem continuous_tangent_flatTorus_two {c : FlatTorus 2 → EuclideanSpace ℝ (Fin 2)}
    (hc : Continuous c) :
    Continuous fun q : FlatTorus 2 => (⟨q, c q⟩ : TangentBundle (𝓡 2) (FlatTorus 2)) := by
  have h := Manifold.continuous_tangent_smul_add_smul (I := 𝓡 2) (M := FlatTorus 2)
    (p := fun q : FlatTorus 2 => q) (σ := fun q => torusFrame 0 q) (τ := fun q => torusFrame 1 q)
    (a := fun q => c q 0) (b := fun q => c q 1)
    (contMDiff_torusFrame 0).continuous (contMDiff_torusFrame 1).continuous
    ((EuclideanSpace.proj 0).continuous.comp hc) ((EuclideanSpace.proj 1).continuous.comp hc)
  have e : (fun q : FlatTorus 2 => (⟨q, c q⟩ : TangentBundle (𝓡 2) (FlatTorus 2))) =
      fun q => ⟨q, c q 0 • torusFrame 0 q + c q 1 • torusFrame 1 q⟩ := by
    funext q
    refine congrArg (Bundle.TotalSpace.mk q) ?_
    show c q = c q 0 • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
      c q 1 • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
    ext i
    fin_cases i <;> simp
  exact e ▸ h

/-- **Vector fields of the torus in the coordinate frame.**  Continuous coefficients without
common zeros give a continuous vector field without zeros of the torus `ℝ² / ℤ²`, a relative
vector field since the torus has no boundary. -/
theorem isRelativeVectorField_flatTorus_two {c : FlatTorus 2 → EuclideanSpace ℝ (Fin 2)}
    (hc : Continuous c) (h0 : ∀ q, c q ≠ 0) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 2)
      (fun q : FlatTorus 2 => (c q : TangentSpace (𝓡 2) q)) := by
  refine ⟨continuous_tangent_flatTorus_two hc, fun q h => h0 q h, fun x hx => ?_⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact absurd hx (notMem_empty x)

end Manifold
