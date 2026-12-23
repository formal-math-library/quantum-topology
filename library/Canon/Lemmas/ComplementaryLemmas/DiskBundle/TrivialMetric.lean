import Canon.Lemmas.ComplementaryLemmas.DiskBundle.Trivial
import Canon.Lemmas.ComplementaryLemmas.Manifold.Pi
import Canon.Lemmas.Manifold.InducedMetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Tangent vectors of the trivial disk bundle

The tangent vectors of the total space of the trivial disk bundle are pairs of a tangent vector of
the base and a vector of the fibre. The second component is smooth on the tangent bundle, and the
total space has a Riemannian metric that is the standard one on every fibre.

## Main results

* `ComplementaryLemmas.DiskBundle.contMDiff_verticalPart`: the vertical part of a tangent vector is smooth.
* `ComplementaryLemmas.DiskBundle.exists_metric`: a metric which is the standard one on every fibre.
* `ComplementaryLemmas.cubeCoord`: the coordinates of a manifold diffeomorphic to a cube, an immersion.
-/

open Set Function Manifold Bundle
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace ComplementaryLemmas

section LeftInverse

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' H H' : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H]
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E H} {J' : ModelWithCorners 𝕜 E' H'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']

/-- The derivative of a map is injective if the map has a differentiable left inverse on a set
which contains its values. -/
theorem injective_mfderiv_of_leftInverse {f : M → M'} {g : M' → M} {s : Set M'} {x : M}
    (hf : MDifferentiableAt J J' f x) (hg : MDifferentiableWithinAt J' J g s (f x))
    (hs : ∀ y, f y ∈ s) (h : ∀ y, g (f y) = y) : Injective (mfderiv J J' f x) := by
  have h1 := hg.hasMFDerivWithinAt.comp x (hasMFDerivWithinAt_univ.2 hf.hasMFDerivAt) fun y _ ↦ hs y
  have h2 := hasMFDerivAt_unique (hasMFDerivWithinAt_univ.1 h1)
    ((hasMFDerivAt_id x).congr_of_eventuallyEq (Filter.Eventually.of_forall h))
  exact LeftInverse.injective fun v ↦ congrArg (fun L ↦ L v) h2

end LeftInverse

section Cube

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {J : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {k : ℕ}
  (cube : Diffeomorph J (ModelWithCorners.pi fun _ : Fin k ↦ 𝓡∂ 1) B (I^(Fin k)) ∞)

/-- The coordinates of a point in a manifold diffeomorphic to a cube. -/
def cubeCoord (b : B) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i ↦ (cube b i : ℝ)

/-- The coordinates are smooth. -/
theorem contMDiff_cubeCoord : ContMDiff J (𝓡 k) ∞ (cubeCoord cube) := by
  have h : ContMDiff J 𝓘(ℝ, Fin k → ℝ) ∞ fun b i ↦ (cube b i : ℝ) :=
    contMDiff_pi_space.2 fun i ↦
      contMDiff_subtypeVal_Icc.comp ((contMDiff_eval i).comp cube.contMDiff)
  exact (PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2)).contMDiff.comp h

/-- The coordinates are an immersion. -/
theorem injective_mfderiv_cubeCoord (b : B) : Injective (mfderiv J (𝓡 k) (cubeCoord cube) b) := by
  let s : Set (EuclideanSpace ℝ (Fin k)) := {y | ∀ i, y i ∈ Icc (0 : ℝ) 1}
  let g : EuclideanSpace ℝ (Fin k) → B := fun y ↦ cube.symm fun i ↦ projIcc 0 1 zero_le_one (y i)
  have hg : ContMDiffOn (𝓡 k) J ∞ g s := fun y hy ↦ by
    refine cube.symm.contMDiff.contMDiffAt.comp_contMDiffWithinAt y
      (contMDiffWithinAt_pi.2 fun i ↦ ?_)
    have h1 : ContMDiff (𝓡 k) 𝓘(ℝ) ∞ fun y : EuclideanSpace ℝ (Fin k) ↦ y i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff
    exact ContMDiffWithinAt.comp (s := s) (t := Icc (0 : ℝ) 1) y (contMDiffOn_projIcc (y i) (hy i))
      h1.contMDiffAt.contMDiffWithinAt fun z hz ↦ hz i
  refine injective_mfderiv_of_leftInverse (g := g) (s := s)
    ((contMDiff_cubeCoord cube).mdifferentiableAt (by simp))
    ((hg _ fun i ↦ (cube b i).2).mdifferentiableWithinAt (by simp)) (fun y i ↦ (cube y i).2)
    fun y ↦ ?_
  have h : (fun i ↦ projIcc 0 1 zero_le_one (cubeCoord cube y i)) = cube y :=
    funext fun i ↦ projIcc_val zero_le_one (cube y i)
  exact (congrArg cube.symm h).trans (cube.symm_apply_apply y)

end Cube

namespace DiskBundle

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {J : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {d : ℕ}

/-- In the charts of the trivial bundle, the identification of the total space with `B × ℝ^d` has
the identity as its derivative. -/
theorem hasMFDerivAt_trivialDiffeomorph_symm (x : (trivial J B d).toFiberBundleCore.TotalSpace) :
    HasMFDerivAt (J.prod (𝓡 d)) (J.prod (𝓡 d)) (trivialDiffeomorph J B d).symm x
      (ContinuousLinearMap.id ℝ (EB × EuclideanSpace ℝ (Fin d))) := by
  refine ⟨(trivialDiffeomorph J B d).symm.continuous.continuousAt, ?_⟩
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [show (extChartAt (J.prod (𝓡 d)) x).target ∈ _ from
      extChartAt_target_mem_nhdsWithin x] with y hy
    exact (extChartAt (J.prod (𝓡 d)) x).right_inv hy
  · exact (extChartAt (J.prod (𝓡 d)) x).right_inv (mem_extChartAt_target x)

/-- The derivative of the projection of the trivial bundle is the first coordinate. -/
theorem hasMFDerivAt_proj (x : (trivial J B d).toFiberBundleCore.TotalSpace) :
    HasMFDerivAt (J.prod (𝓡 d)) J
      (fun y : (trivial J B d).toFiberBundleCore.TotalSpace ↦ y.proj) x
      (ContinuousLinearMap.fst ℝ EB (EuclideanSpace ℝ (Fin d))) :=
  (hasMFDerivAt_fst (trivialDiffeomorph J B d |>.symm x)).comp x
    (hasMFDerivAt_trivialDiffeomorph_symm x)

/-- The derivative of the coordinate of the trivial bundle along the fibres is the second
coordinate. -/
theorem hasMFDerivAt_snd (x : (trivial J B d).toFiberBundleCore.TotalSpace) :
    HasMFDerivAt (J.prod (𝓡 d)) (𝓡 d)
      (fun y : (trivial J B d).toFiberBundleCore.TotalSpace ↦
        (show EuclideanSpace ℝ (Fin d) from y.2)) x
      (ContinuousLinearMap.snd ℝ EB (EuclideanSpace ℝ (Fin d))) :=
  (_root_.hasMFDerivAt_snd (trivialDiffeomorph J B d |>.symm x)).comp x
    (hasMFDerivAt_trivialDiffeomorph_symm x)

variable [IsManifold J ∞ B]

variable (J B d) in
/-- The vertical part of a tangent vector of the trivial bundle is smooth. -/
theorem contMDiff_verticalPart : ContMDiff (J.prod (𝓡 d)).tangent (𝓡 d) ∞
    fun w : TangentBundle (J.prod (𝓡 d)) (trivial J B d).toFiberBundleCore.TotalSpace ↦ w.2.2 := by
  have h : ContMDiff (J.prod (𝓡 d)) (𝓡 d) ∞
      fun y : (trivial J B d).toFiberBundleCore.TotalSpace ↦
        (show EuclideanSpace ℝ (Fin d) from y.2) :=
    contMDiff_snd.comp (trivialDiffeomorph J B d).symm.contMDiff
  refine ((contMDiff_snd_tangentBundle_modelSpace _ _).comp
    (h.contMDiff_tangentMap (m := ∞) le_rfl)).congr fun w ↦ ?_
  exact (congrArg (fun L ↦ L w.2) (hasMFDerivAt_snd w.proj).mfderiv).symm

/-- An immersion of the base into Euclidean space gives a Riemannian metric on the total space of
the trivial bundle which is the standard one on every fibre. -/
theorem exists_metric [FiniteDimensional ℝ EB] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {a : B → V} (ha : ContMDiff J 𝓘(ℝ, V) ∞ a)
    (hi : ∀ b, Injective (mfderiv J 𝓘(ℝ, V) a b)) :
    ∃ g : ContMDiffRiemannianMetric (J.prod (𝓡 d)) ∞ (EB × EuclideanSpace ℝ (Fin d))
      fun x : (trivial J B d).toFiberBundleCore.TotalSpace ↦ TangentSpace (J.prod (𝓡 d)) x,
      ∀ x (ξ : EuclideanSpace ℝ (Fin d)), g.inner x (0, ξ) (0, ξ) = ‖ξ‖ ^ 2 := by
  let F := EuclideanSpace ℝ (Fin d)
  let f : (trivial J B d).toFiberBundleCore.TotalSpace → V × F := fun x ↦ (a x.proj, x.2)
  have hf1 : ContMDiff (J.prod (𝓡 d)) 𝓘(ℝ, V × F) ∞ f :=
    ((ha.comp contMDiff_fst).comp (trivialDiffeomorph J B d).symm.contMDiff).prodMk_space
      (contMDiff_snd.comp (trivialDiffeomorph J B d).symm.contMDiff)
  have hf2 (x) (v : EB × F) : mfderiv (J.prod (𝓡 d)) 𝓘(ℝ, V × F) f x v =
      (mfderiv J 𝓘(ℝ, V) a x.proj v.1, v.2) := by
    have h1 := ((ha.mdifferentiableAt (by simp)).hasMFDerivAt (x := x.proj)).comp x
      (hasMFDerivAt_proj x)
    have h2 := hasMFDerivAt_snd x
    have h3 : HasMFDerivAt (J.prod (𝓡 d)) 𝓘(ℝ, V × F) f x _ := ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
    rw [h3.mfderiv]
    rfl
  have hf3 (x) : Injective (mfderiv (J.prod (𝓡 d)) 𝓘(ℝ, V × F) f x) := fun v w h ↦ by
    have h' := ((hf2 x v).symm.trans h).trans (hf2 x w)
    exact Prod.ext (hi _ (congrArg (fun p : V × F ↦ p.1) h')) (congrArg (fun p : V × F ↦ p.2) h')
  let β : V × F →L[ℝ] V × F →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (ContinuousLinearMap.fst ℝ V F) (ContinuousLinearMap.fst ℝ V F) +
      (innerSL ℝ).bilinearComp (ContinuousLinearMap.snd ℝ V F) (ContinuousLinearMap.snd ℝ V F)
  have hβ (v w : V × F) : β v w = inner ℝ v.1 w.1 + inner ℝ v.2 w.2 := rfl
  obtain ⟨g, hg⟩ := exists_inducedMetric (β := β)
    (fun v w ↦ by rw [hβ, hβ, real_inner_comm, real_inner_comm w.2]) (fun v hv ↦ by
      rw [hβ, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      rcases not_and_or.1 (fun h ↦ hv (Prod.ext h.1 h.2)) with h | h
      · have := norm_pos_iff.2 h
        positivity
      · have := norm_pos_iff.2 h
        positivity) hf1 hf3
  refine ⟨g, fun x ξ ↦ ?_⟩
  have h0 : mfderiv (J.prod (𝓡 d)) 𝓘(ℝ, V × F) f x ((0 : EB), ξ) = ((0 : V), ξ) :=
    (hf2 x (0, ξ)).trans (Prod.ext (map_zero _) rfl)
  refine ((hg x _ _).trans (congrArg₂ (fun p q : V × F ↦ β p q) h0 h0)).trans ?_
  rw [hβ, inner_zero_left, zero_add, real_inner_self_eq_norm_sq]

end DiskBundle

end ComplementaryLemmas
