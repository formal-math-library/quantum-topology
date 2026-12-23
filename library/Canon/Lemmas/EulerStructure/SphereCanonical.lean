/-
Euler chains through the barycentres of a triangulation, and the Euler structures of the 3-sphere.
-/
import Canon.EulerStructure.Smooth
import Canon.Lemmas.EulerStructure.Quotient
import Canon.Lemmas.EulerStructure.SphereBall
import Canon.Lemmas.EulerStructure.SphereField
import Canon.Lemmas.EulerStructure.SphereSingularField
import Canon.Lemmas.SingularHomology.SimplexChain
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.Tangle.Higher.SphereFraming
import Canon.Lemmas.Triangulation.CellBarycentre

/-!
# Euler chains through barycentres, and the Euler structures of the 3-sphere

For the CW structure of a triangulated space whose Euler characteristic vanishes, a spider of arcs
from one point to the barycentres of the simplices, inside a path-connected set containing the
barycentres, is an Euler chain (`TriangulationB.exists_eulerChain_barycentre`).

The 3-sphere triangulated by the boundary of the 4-simplex has five vertices, ten edges, ten
triangles and five tetrahedra, so its Euler characteristic vanishes.  It has one combinatorial
Euler structure, since its first homology vanishes, and one smooth Euler structure, since all
vector fields without zeros are homologous.  The data of Turaev's correspondence between them are
assembled in `Manifold.exists_eulerChain_sphereTriangulation`: an Euler chain through the
barycentres inside a ball, and a vector field without zeros which outside the ball is the
singular field of the triangulation.
-/

universe u

open scoped Manifold ContDiff
open Set Metric Topology Topology.CWComplex AlgebraicTopology

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] (T : TriangulationB X)

/-- The cells of the CW structure of a triangulated space are its simplices. -/
def cellEquivFaces :
    (Σ n, ULift.{u} (T.Simplex n)) ≃ {s : Finset (Fin T.numVertices) // s ∈ T.faces} where
  toFun c := ⟨c.2.down.1, c.2.down.2.1⟩
  invFun s := ⟨s.1.card - 1, ULift.up ⟨s.1, s.2,
    (Nat.sub_add_cancel (Finset.card_pos.2 (T.nonempty_of_mem s.1 s.2))).symm⟩⟩
  left_inv := by
    rintro ⟨n, ⟨s, hs, hcard⟩⟩
    have hn : s.card - 1 = n := by omega
    subst hn
    rfl
  right_inv _ := rfl

/-- The alternating sum over the cells of a triangulated space is a sum over its simplices. -/
theorem signedCellSum_eq_finsum_faces {M : Type*} [AddCommGroup M] :
    letI := T.cwComplex
    ∀ f : (Σ n, cell (Set.univ : Set X) n) → M,
      signedCellSum f = ∑ᶠ s : {s : Finset (Fin T.numVertices) // s ∈ T.faces},
        (-1 : ℤ) ^ (s.1.card - 1) • f (T.cellEquivFaces.symm s) := fun _ =>
  (finsum_comp_equiv T.cellEquivFaces.symm).symm

/-- **A spider through the barycentres.**  Let the alternating number of simplices of a
triangulation of `X` vanish, and let `U` be a path-connected subset of `X` containing the
barycentres of all simplices.  For the CW structure of the triangulation there is an Euler chain
whose point in every cell is the barycentre of the simplex, and which is the image of a singular
chain of `U`. -/
theorem exists_eulerChain_barycentre
    (hχ : letI := T.cwComplex
      signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0)
    (U : Set X) [PathConnectedSpace U] (hU : ∀ s (hs : s ∈ T.faces), T.barycentre s hs ∈ U) :
    letI := T.cwComplex
    haveI := T.finite_cwComplex
    ∃ ξ : EulerChain X,
      (∀ c, ξ.point c = T.barycentre c.2.down.1 c.2.down.2.1) ∧
      ∃ ζ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥U)).X 1,
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)))).f 1).hom ζ = ξ.chain := by
  let := T.cwComplex
  have := T.finite_cwComplex
  obtain ⟨⟨x₀, hx₀⟩⟩ := (inferInstance : Nonempty U)
  choose σ hσU hσ0 hσ1 using fun c : Σ n, cell (Set.univ : Set X) n =>
    exists_simplex_joining U hx₀ (hU c.2.down.1 c.2.down.2.1)
  refine ⟨{ chain := signedCellSum fun c => simplexChain (σ c)
            point := fun c => T.barycentre c.2.down.1 c.2.down.2.1
            point_mem := fun c => TriangulationB.Simplex.barycentre_mem_openCell c.2.down
            d_chain := ?_ }, fun c => rfl, ?_⟩
  · rw [d_signedCellSum_simplexChain]
    have h0 : (fun c : Σ n, cell (Set.univ : Set X) n => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (σ c (stdSimplex.vertex 0)))) =
        fun _ => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) x₀) := by
      funext c
      rw [hσ0]
    rw [h0, signedCellSum_const, hχ, zero_smul, sub_zero]
    congr 1
    funext c
    rw [hσ1]
  · refine ⟨signedCellSum fun c => simplexChain
      (⟨fun w => ⟨σ c w, hσU c ⟨w, rfl⟩⟩, by fun_prop⟩ : C(stdSimplex ℝ (Fin 2), U)), ?_⟩
    refine (map_signedCellSum ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)))).f 1).hom.toAddMonoidHom
          _).trans (congrArg signedCellSum (funext fun c => ?_))
    exact map_simplexChain _ _

end TriangulationB

namespace Manifold

/-- The CW structure of the sphere `Sⁿ` triangulated by the boundary of the `(n + 1)`-simplex:
its cells are the simplices. -/
@[reducible] noncomputable def sphereTriangulationCW (n : ℕ) :
    Topology.CWComplex (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
  (sphereTriangulation n).cwComplex

attribute [local instance] sphereTriangulationCW

/-- The CW structure of the triangulated sphere is finite. -/
theorem finite_sphereTriangulationCW (n : ℕ) :
    Topology.RelCWComplex.Finite (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
  (sphereTriangulation n).finite_cwComplex

attribute [local instance] finite_sphereTriangulationCW

/-- The triangulation of the 3-sphere by the boundary of the 4-simplex has as many simplices of
even as of odd dimension: five vertices and ten triangles, ten edges and five tetrahedra. -/
theorem signedCellSum_one_sphereTriangulationCW :
    signedCellSum (fun _ : Σ n, cell (Set.univ : Set
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) n => (1 : ℤ)) = 0 := by
  rw [TriangulationB.signedCellSum_eq_finsum_faces]
  show ∑ᶠ s : {s : Finset (Fin 5) // s.Nonempty ∧ s ≠ Finset.univ},
    (-1 : ℤ) ^ (s.1.card - 1) • (1 : ℤ) = 0
  rw [finsum_eq_sum_of_fintype]
  decide

/-- The coefficients in the quaternion frame of a continuous vector field of the 3-sphere are
continuous. -/
theorem continuous_quatFrame_symm
    {u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    (hu : Continuous fun x => (⟨x, u x⟩ :
      TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    Continuous fun x => (quatFrame x).symm (u x) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h1 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) x (u x) :=
    (HigherTangle.continuous_mvfderiv_apply (contMDiff_coe_sphere (m := ∞) (n := 3))).comp hu
  have h2 : (fun x => (quatFrame x).symm (u x)) = fun x => WithLp.toLp 2 fun i =>
      inner ℝ (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) x (u x))
        (quatMul (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single i 1)) := by
    funext x
    ext i
    exact quatFrame_symm_apply x (u x) i
  rw [h2]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    h1.inner (continuous_quatMul.comp (continuous_subtype_val.prodMk continuous_const)))

/-- **The 3-sphere has one smooth Euler structure**: any two vector fields without zeros of the
3-sphere are homologous. -/
theorem homologous_sphere_three
    {u v : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v) :
    SmoothEulerStructure.Homologous (𝓡 3) u v := by
  intro x
  obtain ⟨F, hF, hne, h01⟩ := SmoothEulerStructure.exists_homotopy_quatFrame
    (continuous_quatFrame_symm hu.1) (continuous_quatFrame_symm hv.1)
    (fun y h => hu.2.1 y (by
      have := (quatFrame y).apply_symm_apply (u y)
      rw [h, map_zero] at this
      exact this.symm))
    (fun y h => hv.2.1 y (by
      have := (quatFrame y).apply_symm_apply (v y)
      rw [h, map_zero] at this
      exact this.symm)) x
  refine ⟨F, hF.mono (prod_mono (subset_univ _) fun y hy => hy.2),
    fun t _ y hy => ⟨hne t y hy.2, fun hb => ?_⟩, fun y hy => ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty y)
  · obtain ⟨h0, h1⟩ := h01 y hy.2
    rw [LinearEquiv.apply_symm_apply] at h0 h1
    exact ⟨h0, h1⟩

/-- **The 3-sphere has one combinatorial Euler structure** for every finite CW structure: the
Euler structures are permuted transitively by the first homology, which vanishes. -/
theorem eulerStructure_eq_sphere_three
    [cw : Topology.CWComplex (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))]
    [fin : Topology.RelCWComplex.Finite (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))]
    (e e' : EulerStructure (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : e = e' := by
  obtain ⟨h, rfl⟩ := EulerStructure.exists_vadd_eq e e'
  have := subsingleton_singularHomology_sphere (R := ℤ) (M := ModuleCat.of ℤ (ULift.{0} ℤ))
    (k := 1) (d := 3) one_ne_zero (by norm_num)
  rw [Subsingleton.elim h 0, zero_vadd]

/-- The singular field of a triangulation vanishes at the barycentres: the vector with
components `y i * (∑ j, y j ^ 2 - y i)` is zero at the point with coordinates `1 / card s` on
`s`. -/
theorem mul_sum_sq_sub_barycentre {n : ℕ} (s : Finset (Fin n)) :
    (fun i => (if i ∈ s then ((s.card : ℝ))⁻¹ else 0) *
      (∑ j, (if j ∈ s then ((s.card : ℝ))⁻¹ else 0) ^ 2 -
        (if i ∈ s then ((s.card : ℝ))⁻¹ else 0))) = 0 := by
  funext i
  by_cases hi : i ∈ s
  · have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i, hi⟩).ne'
    have hsum : ∑ j, (if j ∈ s then ((s.card : ℝ))⁻¹ else 0) ^ 2 = (s.card : ℝ)⁻¹ := by
      simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, sq, ← mul_assoc,
        mul_inv_cancel₀ hcard, one_mul]
    show (if i ∈ s then ((s.card : ℝ))⁻¹ else 0) * _ = 0
    rw [hsum, if_pos hi, sub_self, mul_zero]
  · show (if i ∈ s then ((s.card : ℝ))⁻¹ else 0) * _ = 0
    rw [if_neg hi, zero_mul]

/-- **The data of Turaev's correspondence on the triangulated 3-sphere.**  For the 3-sphere
triangulated by the boundary of the 4-simplex there are an Euler chain `ξ` whose points are the
barycentres of the simplices, an open embedding `φ` of `ℝ³` whose ball `φ (B(0, 1))` carries
`ξ`, and continuous coefficients `c` without zeros which outside the ball are the coefficients
of the singular field of the triangulation in the quaternion frame. -/
theorem exists_eulerChain_sphereTriangulation :
    ∃ (ξ : EulerChain (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (φ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (c : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3)),
      (∀ k, ξ.point k = (sphereTriangulation 3).barycentre k.2.down.1 k.2.down.2.1) ∧
      IsOpenEmbedding φ ∧
      (∃ ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of ↥(φ '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1))).X 1,
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ :
              C(↥(φ '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
                sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))).f 1).hom ζ = ξ.chain) ∧
      Continuous c ∧ (∀ x, c x ≠ 0) ∧
      ∀ x, x ∉ φ '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → c x = sphereSingularCoeff x := by
  obtain ⟨p, hp⟩ := exists_sphereSingularCoeff_ne_zero
  obtain ⟨φ, c, hφ, hc, hc0, hout, hzero⟩ :=
    exists_isOpenEmbedding_ball_of_ne_zero continuous_sphereSingularCoeff hp
  have hU : PathConnectedSpace ↥(φ '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      (((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPathConnected
        (nonempty_ball.2 one_pos)).image hφ.continuous)
  have hbary : ∀ s (hs : s ∈ (sphereTriangulation 3).faces),
      (sphereTriangulation 3).barycentre s hs ∈ φ '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun s hs => hzero _ ((sphereSingularCoeff_eq_zero_iff _).2 (mul_sum_sq_sub_barycentre s))
  obtain ⟨ξ, hξ, ζ, hζ⟩ := (sphereTriangulation 3).exists_eulerChain_barycentre
    signedCellSum_one_sphereTriangulationCW _ hbary
  exact ⟨ξ, φ, c, hξ, hφ, ⟨ζ, hζ⟩, hc, hc0, hout⟩

end Manifold
