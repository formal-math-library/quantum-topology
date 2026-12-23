/-
Cycles of the cylinder over the two-sphere over fundamental cycles of its two ends.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Cylinder
import Canon.Bordism.Monoidal
import Canon.ChernSimons.Classical.Line
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.ChernSimons.EdgeCochain
import Canon.Lemmas.ChernSimons.RelativeCycles

/-!
# Cycles of the cylinder over the sphere

For the trivial group the phase of the cochain on the image of a three-chain is the exponential of
the vertex sum of its boundary. The cylinder `[0, 1] × S²`, bounded by its two ends, has a
function and two fundamental cycles over cycles of the boundary on which these vertex sums differ
by one.

## Main results

* `ChernSimons.TrivialGroup.cochainPhase_pushChain`: the phase of an image.
* `ChernSimons.TrivialGroup.exists_cylinder_cycles`: two fundamental cycles of the cylinder.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.TrivialGroup

attribute [local instance] charts lieGroup

variable {EM HM M : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]

/-- The phase of the image of a three-chain is the exponential of the vertex sum of its
boundary. -/
theorem cochainPhase_pushChain [MulAction Unit Unit] (a : ℝ) [IsManifold IM ∞ M] {f : M → ℝ}
    (hf : ContMDiff IM 𝓘(ℝ, ℝ) ∞ f) (w : Manifold.SmoothSimplex IM M 3 →₀ ℤ) :
    (data a).cochainPhase (Manifold.pushChain hf 3 w) =
      (Circle.exp (2 * Real.pi * (a * vertexSum f (Manifold.chainBoundary 2 w))) : ℂ) := by
  show ((AddCircle.toCircle ((edgeCochain a _ : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) = _
  erw [edgeCochain_eq]
  rw [Manifold.chainBoundary_pushChain hf 2, vertexSum_pushChain, AddCircle.toCircle_apply_mk,
    div_one]
  rfl


/-- The two-sphere. -/
abbrev endSphere : BordismB.ClosedOrientedManifold 2 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := Manifold.sphereOrientation 2

/-- The boundary of the cylinder: its two ends. -/
abbrev cylinderEnds : BordismB.ClosedOrientedManifold 2 :=
  endSphere.sum endSphere.reverse

/-- The cylinder over the sphere, bordism of nothing to its two ends. -/
abbrev sphereCylinder : BordismB (BordismB.ClosedOrientedManifold.empty 2) cylinderEnds :=
  (BordismB.cylinder endSphere).bendIn

/-- The inclusion of the ends is a map of the connections of the trivial group. -/
theorem outEnd_mem_connectionMaps :
    (sphereCylinder.outEnd : cylinderEnds.carrier → sphereCylinder.carrier) ∈
      PrincipalBundle.connectionMaps
      (P := bundle sphereCylinder.carrier) (Q := bundle cylinderEnds.carrier)
      (0 : ∀ p : (bundle sphereCylinder.carrier).E,
        TangentSpace (𝓡∂ 3) p →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)
      (0 : ∀ q : (bundle cylinderEnds.carrier).E,
        TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit) :=
  ⟨sphereCylinder.contMDiff_outEnd, fun _ _ => rfl,
    fun _ => ContinuousLinearMap.ext fun _ =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩

/-- A smooth function on the cylinder and two of its fundamental cycles over fundamental cycles
of the ends, whose vertex sums differ by one. -/
theorem exists_cylinder_cycles :
    ∃ (g : sphereCylinder.carrier → ℝ) (_ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g)
      (y₀ y₁ : Manifold.SmoothFundamentalCycle cylinderEnds.orientation 2)
      (x₀ x₁ : Manifold.SmoothFundamentalCycle sphereCylinder.orientation 3),
      Manifold.chainBoundary 2 x₀.chain =
          Manifold.pushChain sphereCylinder.contMDiff_outEnd 2 y₀.chain ∧
        Manifold.chainBoundary 2 x₁.chain =
          Manifold.pushChain sphereCylinder.contMDiff_outEnd 2 y₁.chain ∧
        vertexSum (g ∘ sphereCylinder.outEnd) y₁.chain =
          vertexSum (g ∘ sphereCylinder.outEnd) y₀.chain - 1 := by
  have : IsManifold (𝓡 2) 1 cylinderEnds.carrier := IsManifold.of_le (n := ∞) (by decide)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨c⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface cylinderEnds.orientation
  obtain ⟨τ₀, h0, h1⟩ := Manifold.exists_smoothSimplex_antipodal
  let τ : Manifold.SmoothSimplex (𝓡 2) cylinderEnds.carrier 3 :=
    τ₀.map (f := (Sum.inl : endSphere.carrier → cylinderEnds.carrier)) ContMDiff.inl
  let g : sphereCylinder.carrier → ℝ := fun p =>
    (BordismB.cylinderDiffeomorph endSphere p).2.1 0 / 2
  have hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g :=
    ((EuclideanSpace.proj (0 : Fin 3)).contDiff.div_const 2).contMDiff.comp
      ((contMDiff_coe_sphere (n := 2)).comp
        (contMDiff_snd.comp (BordismB.cylinderDiffeomorph endSphere).contMDiff))
  let y₁ : Manifold.SmoothFundamentalCycle cylinderEnds.orientation 2 :=
    ⟨c.chain + Manifold.chainBoundary 2 (Finsupp.single τ 1),
      Manifold.isFundamentalCycle_add_chainBoundary (n := 1) c.isFundamentalCycle _⟩
  have hb := sphereCylinder.isBoundary_outEnd
  obtain ⟨x₀, hx₀⟩ := c.exists_chainBoundary_eq_push sphereCylinder.contMDiff_outEnd hb
  obtain ⟨x₁, hx₁⟩ := y₁.exists_chainBoundary_eq_push sphereCylinder.contMDiff_outEnd hb
  refine ⟨g, hg, c, y₁, x₀, x₁, hx₀, hx₁, ?_⟩
  have hv : ∀ i : Fin 4, (τ.comap i.succAbove).1 (stdSimplex.vertex 0) =
      τ.1 (stdSimplex.vertex (i.succAbove 0)) := fun i =>
    congrArg τ.1 (stdSimplex.map_vertex _ _)
  have hval : ∀ v, (g ∘ sphereCylinder.outEnd) (τ.1 v) = (τ₀.1 v).1 0 / 2 := fun _ => rfl
  show vertexSum _ (c.chain + _) = vertexSum _ c.chain - 1
  rw [map_add, Manifold.chainBoundary_single]
  simp only [map_sum, map_smul, Finsupp.linearCombination_single, one_smul, hv, hval]
  simp [Fin.succAbove, Fin.sum_univ_succ, h0, h1]
  ring

end ChernSimons.TrivialGroup
