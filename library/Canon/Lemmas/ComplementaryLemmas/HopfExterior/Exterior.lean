/-
The exterior of a great circle of the 3-sphere as a solid torus.
-/
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.Wrap
import Canon.Lemmas.EulerStructure.TorusFieldHomology
import Canon.Topology.ThreeManifold.SphereOrientation

/-!
# The exterior of a great circle of the 3-sphere as a solid torus

The solid torus is embedded in the 3-sphere as the closed tube of the great circle `z₁ = 0`, which
is the exterior of the tube of the great circle `z₂ = 0`.

## Main definitions and results

* `ComplementaryLemmas.HopfExterior.exteriorMap`: the embedding.
* `ComplementaryLemmas.HopfExterior.isEmbedding_exteriorMap`,
  `ComplementaryLemmas.HopfExterior.contMDiff_exteriorMap`,
  `ComplementaryLemmas.HopfExterior.injective_mfderiv_exteriorMap`,
  `ComplementaryLemmas.HopfExterior.range_exteriorMap`: it is a smooth embedding onto the exterior.
* `ComplementaryLemmas.HopfExterior.mfderiv_exteriorMap_solidField`: the images of the fields of the solid
  torus that are invariant under its rotations.
-/

open Set Metric Topology Manifold.FlatTorus Function Knot.SphereTube
open ThreeSphere (S3)
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.HopfExterior

/-- The tube of the great circle `z₁ = 0` of the 3-sphere, as a map of the solid cylinder. -/
def exteriorTube (p : ℝ × ℂ) : S3 := Kirby.swapDiffeomorph (tube 0 0 p)

/-- The tube has period `2π`. -/
theorem exteriorTube_add (t : ℝ) (w : ℂ) :
    exteriorTube (t + 2 * Real.pi, w) = exteriorTube (t, w) :=
  congrArg Kirby.swapDiffeomorph (tubeMap_add_two_pi 0 t w)

/-- The tube is smooth. -/
theorem contMDiff_exteriorTube : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ exteriorTube :=
  Kirby.swapDiffeomorph.contMDiff.comp (contMDiff_tubeMap 0)

/-- The differential of the tube. -/
theorem mfderiv_exteriorTube (p : ℝ × ℂ) (v : ℝ × ℂ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) exteriorTube p v =
      mfderiv (𝓡 3) (𝓡 3) Kirby.swapDiffeomorph (tube 0 0 p)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) p v) :=
  congrArg (fun L => L v) (mfderiv_comp p (Kirby.swapDiffeomorph.mdifferentiable (by simp) _)
    ((contMDiff_tubeMap 0).mdifferentiable (by simp) p))

/-- The embedding of the solid torus in the 3-sphere as the exterior of a great circle. -/
def exteriorMap : SolidTorus → S3 := wrap exteriorTube

/-- The embedding is smooth. -/
theorem contMDiff_exteriorMap : ContMDiff solidModel (𝓡 3) ∞ exteriorMap :=
  contMDiff_wrap exteriorTube_add contMDiff_exteriorTube

/-- The differential of the embedding. -/
theorem mfderiv_exteriorMap (x : SolidTorus) (v : TangentSpace solidModel x) :
    mfderiv solidModel (𝓡 3) exteriorMap x v =
      mfderiv (𝓡 3) (𝓡 3) Kirby.swapDiffeomorph (tube 0 0 (2 * Real.pi * liftAngle x.1, x.2))
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) (2 * Real.pi * liftAngle x.1, x.2)
          ((2 * Real.pi * (v.1 : EuclideanSpace ℝ (Fin 1)) 0, v.2) : ℝ × ℂ)) :=
  (mfderiv_wrap exteriorTube_add contMDiff_exteriorTube x v).trans (mfderiv_exteriorTube _ _)

/-- The differential of the embedding is injective. -/
theorem injective_mfderiv_exteriorMap (x : SolidTorus) :
    Injective (mfderiv solidModel (𝓡 3) exteriorMap x) := by
  intro v v' h
  rw [mfderiv_exteriorMap, mfderiv_exteriorMap] at h
  have hswap := Kirby.swapDiffeomorph.isLocalDiffeomorph
  have h1 := mfderiv_tubeMap_injective 0 _
    ((hswap.mfderivToContinuousLinearEquiv (by simp) _).injective h)
  have h2 : 2 * Real.pi * (v.1 : EuclideanSpace ℝ (Fin 1)) 0 =
      2 * Real.pi * (v'.1 : EuclideanSpace ℝ (Fin 1)) 0 := congrArg Prod.fst h1
  have h3 : (v.2 : ℂ) = v'.2 := (Prod.mk.inj h1).2
  refine Prod.ext (PiLp.ext fun i => ?_) h3
  rw [Subsingleton.elim i 0]
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h2

/-- The embedding is a topological embedding. -/
theorem isEmbedding_exteriorMap : IsEmbedding exteriorMap := by
  refine (contMDiff_exteriorMap.continuous.isClosedEmbedding fun x y h => ?_).isEmbedding
  obtain ⟨h1, m, hm⟩ := tubeMap_injective 0 (Kirby.swapDiffeomorph.injective h)
  refine Prod.ext ?_ (Subtype.ext h1)
  rw [← angle_liftAngle x.1, ← angle_liftAngle y.1]
  refine (angle_eq_angle_iff.2 ⟨m, ?_⟩).symm
  have h2 : 2 * Real.pi * liftAngle x.1 - 2 * Real.pi * liftAngle y.1 = m * (2 * Real.pi) := hm
  have h3 : (2 * Real.pi) * (liftAngle x.1 - liftAngle y.1 - m) = 0 := by linarith
  linarith [(mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- The square of the modulus of the second coordinate at a point of the exterior. -/
theorem sndSq_exteriorMap (x : SolidTorus) :
    sndSq (exteriorMap x : S3) = 1 - ‖(x.2 : ℂ)‖ ^ 2 / (1 + ‖(x.2 : ℂ)‖ ^ 2) :=
  (sndSq_swap _).trans (congrArg (1 - ·) (sndSq_tube 0 _))

/-- The image of the embedding is the exterior of the tube of the great circle. -/
theorem range_exteriorMap : range exteriorMap = (tube 0).exterior := by
  ext y
  rw [mem_exterior_tube_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have h : ‖(x.2 : ℂ)‖ ^ 2 ≤ 1 := by
      have := mem_closedBall_zero_iff.1 x.2.2
      nlinarith [norm_nonneg (x.2 : ℂ)]
    have h1 : ‖(x.2 : ℂ)‖ ^ 2 / (1 + ‖(x.2 : ℂ)‖ ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    rw [sndSq_exteriorMap]
    linarith
  · intro h
    obtain ⟨x, rfl⟩ := Kirby.swapDiffeomorph.surjective y
    have h1 : (1 / 2 : ℝ) ≤ 1 - sndSq x := h.trans_eq (sndSq_swap x)
    have h2 : sndSq x ≤ 1 / 2 := by linarith
    have hx : x ∈ (tube 0).closedTube := (mem_closedTube_tube_iff 0 x).2 h2
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    refine ⟨(angle (t / (2 * Real.pi)), ⟨w, hw⟩), (wrap_angle exteriorTube_add _ _).trans ?_⟩
    rw [mul_div_cancel₀ t (mul_ne_zero two_ne_zero Real.pi_ne_zero), Subsingleton.elim i 0]
    rfl

/-- The image of a field of the solid torus that is invariant under its rotations. -/
theorem mfderiv_exteriorMap_solidField (A C : ℝ → ℝ) (x : SolidTorus) :
    mfderiv solidModel (𝓡 3) exteriorMap x
        (solidField (fun y => C (sndSq (exteriorMap y)) / (2 * Real.pi))
          (fun y => (A (sndSq (exteriorMap y)) : ℂ) * Complex.I * y.2) x) =
      torusField A (fun _ => 0) C (exteriorMap x) := by
  set p : ℝ × ℂ := (2 * Real.pi * liftAngle x.1, x.2)
  have hs : sndSq (exteriorMap x : S3) = 1 - ‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2) := sndSq_exteriorMap x
  have h1 := torusField_tube (fun q => C (1 - q)) (fun _ => 0) (fun q => A (1 - q)) 0 p
  have h2 := mfderiv_swap_torusField (fun q => C (1 - q)) (fun _ => 0) (fun q => A (1 - q))
    (tube 0 0 p)
  simp only [sub_sub_cancel, neg_zero] at h2
  refine (mfderiv_exteriorMap x _).trans (Eq.trans ?_ h2)
  rw [h1]
  refine congrArg (fun v => mfderiv (𝓡 3) (𝓡 3) Kirby.swapDiffeomorph (tube 0 0 p)
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) p v)) (Prod.ext ?_ ?_)
  · show 2 * Real.pi * (C (sndSq (exteriorMap x)) / (2 * Real.pi) * 1) = C _
    rw [hs, mul_one, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  · show (A (sndSq (exteriorMap x)) : ℂ) * Complex.I * p.2 = _
    rw [hs]
    simp

end ComplementaryLemmas.HopfExterior
