/-
The alternating number of cells of the exterior of a link in the 3-sphere.
-/
import Canon.Lemmas.CWComplex.EulerPoincare
import Canon.Lemmas.Knot.ExteriorDouble
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.SingularHomology.EulerCover
import Canon.Lemmas.SingularHomology.UniverseCongr
import Canon.Lemmas.TopManifold.EulerBoundary
import Canon.Lemmas.TopManifold.FinProd

/-!
# The alternating number of cells of a link exterior

The boundary of the exterior of a link in the 3-sphere consists of tori, so the Euler
characteristic of the exterior, which is half that of its boundary, vanishes: every finite cell
structure on the exterior has alternating number of cells zero.

* `Knot.Tube.nonempty_homeomorph_boundary_exterior_tori`: the boundary is a disjoint union of tori.
* `Knot.Tube.finsum_neg_one_pow_card_cell_exterior`: the alternating number of cells.
-/

open Set Metric Topology AlgebraicTopology
open scoped Manifold

namespace Knot.Tube

variable {n : ℕ}

section Tori

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {L : Link (𝓡 3) M n}

/-- The boundary of the exterior of a tube of an `n`-component link in a closed 3-manifold is
homeomorphic to `n` tori. -/
theorem nonempty_homeomorph_boundary_exterior_tori (T : Tube L) :
    Nonempty (Fin n × (Circle × Circle) ≃ₜ ↥(TopManifold.boundary 3 ↥T.exterior)) := by
  have hmem : ∀ x : Fin n × (Circle × Circle),
      T x.1 (Complex.arg (x.2.1 : ℂ), (x.2.2 : ℂ)) ∈ T.boundaryTorus x.1 := fun x =>
    T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe x.2.2⟩
  let f : Fin n × (Circle × Circle) → ↥(TopManifold.boundary 3 ↥T.exterior) := fun x =>
    ⟨⟨_, T.boundaryTorus_subset_exterior x.1 (hmem x)⟩, T.mem_boundary_exterior (hmem x)⟩
  have hf : Continuous f := by
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have h := (T.continuous_apply_int_mul_arg i 1).comp
      (show Continuous fun x : Circle × Circle => (x.1, (x.2 : ℂ)) by fun_prop)
    simpa [Function.comp_def] using h
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      have h' : T x.1 (Complex.arg (x.2.1 : ℂ), (x.2.2 : ℂ)) =
          T y.1 (Complex.arg (y.2.1 : ℂ), (y.2.2 : ℂ)) :=
        congrArg (fun p : ↥(TopManifold.boundary 3 ↥T.exterior) => ((p : ↥T.exterior) : M)) h
      obtain ⟨h1, h2, m, hm⟩ := T.injective h'
      refine Prod.ext h1 (Prod.ext ?_ (Circle.ext h2))
      rw [← Circle.exp_arg x.2.1, ← Circle.exp_arg y.2.1]
      exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
    · intro y
      obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, htw⟩ :=
        mem_iUnion.1 ((Set.ext_iff.1 T.boundary_exterior y.1).1 y.2)
      have hw' : ‖w‖ = 1 := by simpa using hw
      refine ⟨(i, Circle.exp t, ⟨w, mem_sphere_zero_iff_norm.2 hw'⟩), ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change T i (Complex.arg (Circle.exp t : ℂ), w) = _
      rw [T.apply_arg_exp, htw]
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)⟩

end Tori

/-- **The alternating number of cells of the exterior of a link in the 3-sphere is zero**, for
every finite cell structure. -/
theorem finsum_neg_one_pow_card_cell_exterior
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L)
    [Topology.CWComplex (Set.univ : Set ↥T.exterior)]
    [Topology.CWComplex.Finite (Set.univ : Set ↥T.exterior)] :
    ∑ᶠ k : ℕ, (-1 : ℤ) ^ k *
      (Nat.card (Topology.RelCWComplex.cell (Set.univ : Set ↥T.exterior) k) : ℤ) = 0 := by
  obtain ⟨o⟩ : Nonempty
      (TopManifold.ROrientation ℤ 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    have h := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 3)
      (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).1 (Manifold.isOrientable_sphere 3)
    rwa [finrank_euclideanSpace_fin] at h
  obtain ⟨μ, -⟩ := T.exists_rOrientation_interior o
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  obtain ⟨e⟩ := T.nonempty_homeomorph_boundary_exterior_tori
  have h := TopManifold.eulerCharacteristic_boundary_eq_two_mul (X := ↥T.exterior) (d := 2)
    ⟨1, rfl⟩ T.isTopologicalManifold_exterior μ
  rw [← eulerCharacteristic_eq_of_homeomorph e,
    TopManifold.eulerCharacteristic_fin_prod_circle_prod TopManifold.isTopologicalManifold_circle n,
    eulerCharacteristic_eq_finsum_finrank] at h
  rw [← Topology.CWComplex.finsum_finrank_singularHomology_univ]
  exact (mul_eq_zero.1 h.symm).resolve_left two_ne_zero

end Knot.Tube
