import Canon.Lemmas.ComplementaryLemmas.Clutching.DegreeClass
import Canon.Lemmas.ComplementaryLemmas.Clutching.Transgression
import Canon.Lemmas.MarkedSurface.TorusLoop.Classify
import Canon.Lemmas.SingularCohomology.Zero

/-!
# The transgression of the first Chern class is determined by its properties

Based loops of the same degree in the circle are joined by a path of based loops. So an additive
class of degree zero on the based loops is determined by its value at the loop of degree one, and the
transgression of the first Chern class is minus the degree.
-/

open Set MulOpposite CategoryTheory Simplicial AlgebraicTopology Manifold CircleLevel Metric
  FurtherTheory.FirstChernClass
open scoped Real ContDiff unitInterval

noncomputable section

namespace ComplementaryLemmas.Clutching

/-- Based loops of the same degree are joined by a path of based loops. -/
theorem joined_of_degree_eq {γ δ : basedLoops Circle} (h : Circle.degree γ.1 = Circle.degree δ.1) :
    Joined γ δ := by
  obtain ⟨φ, hφ⟩ := Torus.exists_eq_mul_exp h
  have hγ : γ.1 1 = 1 := γ.2
  have hδ : δ.1 1 = 1 := δ.2
  have h1 : Circle.exp (φ 1) = 1 := by
    have h := hφ 1
    rwa [hγ, hδ, one_mul, eq_comm] at h
  let F : C(I × Circle, Circle) :=
    ⟨fun p => δ.1 p.2 * Circle.exp ((1 - p.1) * (φ p.2 - φ 1)), by fun_prop⟩
  have hF (t : I) : F.curry t ∈ basedLoops Circle := by
    show δ.1 1 * Circle.exp ((1 - t) * (φ 1 - φ 1)) = 1
    rw [hδ, sub_self, mul_zero, Circle.exp_zero, one_mul]
  exact ⟨{
    toFun := fun t => ⟨F.curry t, hF t⟩
    continuous_toFun := F.curry.continuous.subtype_mk hF
    source' := Subtype.ext (ContinuousMap.ext fun z => by
      show δ.1 z * Circle.exp ((1 - (0 : I)) * (φ z - φ 1)) = γ.1 z
      rw [Icc.coe_zero, sub_zero, one_mul, Circle.exp_sub, h1, div_one, hφ])
    target' := Subtype.ext (ContinuousMap.ext fun z => by
      show δ.1 z * Circle.exp ((1 - (1 : I)) * (φ z - φ 1)) = δ.1 z
      rw [Icc.coe_one, sub_self, zero_mul, Circle.exp_zero, mul_one]) }⟩

/-- An additive class of degree zero on the based loops in the circle is a multiple of the degree. -/
theorem apply_vertexAt_eq {φ : singularCocyclesB ℝ (basedLoops Circle) ℝ 0}
    (hφ : singularCohomologyB.map ℝ ℝ 0 (basedLoops.mulMap Circle) (Submodule.Quotient.mk φ) =
      singularCohomologyB.map ℝ ℝ 0 .fst (Submodule.Quotient.mk φ) +
        singularCohomologyB.map ℝ ℝ 0 .snd (Submodule.Quotient.mk φ)) (γ : basedLoops Circle) :
    φ.1 (SingularSimplex.vertexAt γ) =
      Circle.degree γ.1 * φ.1 (SingularSimplex.vertexAt idLoop) := by
  have hadd (γ δ : basedLoops Circle) : φ.1 (SingularSimplex.vertexAt (γ * δ)) =
      φ.1 (SingularSimplex.vertexAt γ) + φ.1 (SingularSimplex.vertexAt δ) :=
    congrArg (fun ψ => ψ.1 (SingularSimplex.vertexAt (γ, δ))) (eq_of_mk_eq hφ)
  let c : basedLoops Circle →* Multiplicative ℝ :=
    MonoidHom.mk' (fun γ => .ofAdd (φ.1 (SingularSimplex.vertexAt γ))) hadd
  have h1 : Circle.degree γ.1 = Circle.degree (idLoop ^ Circle.degree γ.1).1 := by
    have h : (idLoop ^ Circle.degree γ.1).1 = ⟨fun z => z ^ Circle.degree γ.1, continuous_zpow _⟩ :=
      ContinuousMap.ext fun z => by simp [idLoop]
    rw [h, Circle.degree_zpow]
  rw [mem_singularCocycles_zero_iff.1 φ.2 _ _ (joined_of_degree_eq h1)]
  have h2 := map_zpow c idLoop (Circle.degree γ.1)
  exact (congrArg Multiplicative.toAdd h2).trans (zsmul_eq_mul _ _)

attribute [local instance] finrank_complexPlane

/-- **The transgression of the first Chern class is minus the degree.** -/
theorem transgression_chernForm (D : Representation.LoopGroupChernWeil (𝓡 1) Circle) :
    D.transgression 0 chernForm = -degreeClass := by
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (D.transgression 0 chernForm)
  have h1 := D.transgression_mul 0 chernForm
  rw [← hφ] at h1 ⊢
  let F := EuclideanSpace ℝ (Fin (2 * 0))
  have : Subsingleton F := Module.finrank_zero_iff.1 (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have : CompactSpace F := Finite.compactSpace
  let o : Orientation (𝓡 (2 * 0)) F := .ofModel _ (Module.finBasis ℝ F).orientation
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_sphere_prod o
  obtain ⟨y, hy⟩ := exists_isFundamentalCycle_of_compactSpace o (n := 2 * 0) (by simp)
  have hΘ := isConnection_hopfBundle (M := F) (IM := 𝓡 (2 * 0))
  obtain ⟨Ω, -, hΩ⟩ := FurtherTheory.ChernWeil.exists_baseForm hΘ chernForm
  have h2 := D.chainIntegral_eq 0 chernForm o (.const F idLoop) ((𝓡 3).prod (𝓡 (2 * 0)))
    (hopfBundle F) (isSmooth_hopfBundle F _) _ Ω z y (singularCocycleMap ℝ ℝ 0 (.const F idLoop) φ)
    isGluedAlong_hopfBundle hΘ hΩ hz hy (by rw [← hφ]; rfl)
  rw [chainIntegral_eq_sum_degree isGluedAlong_hopfBundle hΘ hΩ hz hy] at h2
  have h3 : φ.1 (SingularSimplex.vertexAt idLoop) = -1 := by
    have h4 (τ : (TopCat.toSSet.obj (TopCat.of F)) _⦋0⦌) :
        (singularCocycleMap ℝ ℝ 0 (.const F idLoop) φ).1 τ =
          φ.1 (SingularSimplex.vertexAt idLoop) := rfl
    have h5 (τ : (TopCat.toSSet.obj (TopCat.of F)) _⦋0⦌) :
        (Circle.degree (ContinuousMap.const F idLoop (pointOf τ)).1 : ℝ) = 1 := by
      rw [ContinuousMap.const_apply, idLoop, Circle.degree_id, Int.cast_one]
    simp only [h4, h5, mul_one, ← Finsupp.sum_mul] at h2
    exact mul_left_cancel₀ (sum_ne_zero_of_subsingleton hy) (by rw [← h2, mul_neg, mul_one])
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun v => ?_))
  obtain ⟨γ, rfl⟩ := SingularSimplex.exists_vertexAt v
  rw [apply_vertexAt_eq h1, h3, mul_neg, mul_one]
  rfl

end ComplementaryLemmas.Clutching
