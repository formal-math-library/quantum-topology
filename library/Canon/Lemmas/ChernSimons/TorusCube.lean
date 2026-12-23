/-
The cube of the three-torus as the cylinder over the square.
-/
import Canon.Lemmas.ChernSimons.TorusCylinder
import Canon.Lemmas.Manifold.TorusCubeCycle

/-!
# The cube of the three-torus as a cylinder

The product of the unit path with the square of `T²`, carried to `T³` by `(t, x) ↦ (t, x)`, is
the cube cut into six simplices, so it is a fundamental cycle of the torus.

## Main results

* `ChernSimons.ThreeLattice.toSingularChain_sweepCycle`: the cylinder is the cube.
* `ChernSimons.ThreeLattice.isFundamentalCycle_sweepCycle`: it is a fundamental cycle.
-/

open Bundle MulOpposite Manifold AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.ThreeLattice

/-- The cylinder over the square. -/
def sweepCycle : SmoothSimplex (𝓡 3) (FlatTorus 3) 3 →₀ ℤ :=
  pushChain contMDiff_sweep 3 (crossOne 2 (Finsupp.single SmoothSimplex.unitPath 1)
    CircleTorus.squareChain)

/-- A simplex of the prism over a triangle is affine: its vertices are the pairs of vertices. -/
theorem toSingular_prism (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
    (((SmoothSimplex.unitPath.comap (edgeMap j)).prod
      ((CircleTorus.torusTriangle p).comap j.predAbove)).map contMDiff_sweep).toSingular =
      SingularSimplex.affineSimplex (FlatTorus.projMap 3)
        fun i => join (((edgeMap j i : ℕ) : ℝ), p (j.predAbove i)) := by
  refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun b => ?_)
  rw [SmoothSimplex.toSingular_apply]
  show sweep (FunOnFinite.linearMap ℝ ℝ (edgeMap j) b.1 1,
      FlatTorus.proj (∑ l, FunOnFinite.linearMap ℝ ℝ j.predAbove b.1 l • p l)) = _
  rw [sweep_proj]
  refine congrArg FlatTorus.proj ?_
  show _ = SingularSimplex.affine _ (b : stdSimplex ℝ (Fin 4))
  rw [SingularSimplex.affine_apply]
  simp only [← map_smul, ← map_sum]
  refine congrArg join (Prod.ext ?_ ?_)
  · rw [Prod.fst_sum, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    show (∑ a, if edgeMap j a = 1 then b.1 a else 0) = _
    apply Finset.sum_congr rfl
    intro i _
    generalize edgeMap j i = e
    fin_cases e <;> simp
    rfl
  · rw [Prod.snd_sum]
    simp only [FunOnFinite.linearMap_apply_apply, Prod.smul_mk, Finset.sum_smul]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin 4)) j.predAbove]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
    rfl

/-- The cylinder over the square is the cube. -/
theorem toSingularChain_sweepCycle : toSingularChain 3 sweepCycle = FlatTorus.cubeCycle 3 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1,
      Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  simp only [sweepCycle, CircleTorus.squareChain, map_sub, crossOne_single, map_smul, map_sum,
    pushChain_single, toSingularChain_single, toSingular_prism, mul_one,
    one_smul]
  rw [FlatTorus.cubeCycle, hu]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, map_one,
    Equiv.Perm.sign_mul, Equiv.Perm.sign_swap]
  have hv : ∀ (q : Fin 3 → EuclideanSpace ℝ (Fin 2)) (j : Fin 3) (σ : Equiv.Perm (Fin 3)),
      (∀ i k, join (((edgeMap j i : ℕ) : ℝ), q (j.predAbove i)) k = FlatTorus.cubeVertex σ i k) →
      Finsupp.single (SingularSimplex.affineSimplex (FlatTorus.projMap 3)
          fun i => join (((edgeMap j i : ℕ) : ℝ), q (j.predAbove i))) (1 : ℤ) =
        affineChain (FlatTorus.projMap 3) (FlatTorus.cubeVertex σ) := by
    intro q j σ h
    rw [show (fun i => join (((edgeMap j i : ℕ) : ℝ), q (j.predAbove i))) =
      FlatTorus.cubeVertex σ from funext fun i => WithLp.ofLp_injective 2 (funext (h i))]
    rfl
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  rw [hv _ 0 1, hv _ 1 (Equiv.swap 0 1), hv _ 2 (Equiv.swap 0 1 * Equiv.swap 1 2),
    hv _ 0 (Equiv.swap 1 2), hv _ 1 (Equiv.swap 1 2 * Equiv.swap 0 1), hv _ 2 (Equiv.swap 0 2)]
  · simp
    abel
  all_goals
    intro i k
    refine Fin.cases ?_ (fun m => ?_) k
    · rw [join_zero, FlatTorus.cubeVertex_apply]
      fin_cases i <;> simp +decide [edgeMap]
    · rw [join_succ, FlatTorus.cubeVertex_apply]
      fin_cases i <;> fin_cases m <;>
        simp +decide [Fin.predAbove, Fin.castPred, Fin.castLT, Fin.pred, FlatTorus.pt]

/-- The cylinder over the square is a fundamental cycle of the torus. -/
theorem isFundamentalCycle_sweepCycle :
    IsFundamentalCycle (FlatTorus.orientation 3) (toSingularChain 3 sweepCycle) := by
  rw [toSingularChain_sweepCycle]
  exact FlatTorus.isFundamentalCycle_cubeCycle 2

end ChernSimons.ThreeLattice
