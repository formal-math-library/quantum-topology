import Canon.Lemmas.ComplementaryLemmas.DiskBundle.Iterate
import Canon.Lemmas.ComplementaryLemmas.DiskBundle.TrivialMetric

/-!
# The trivial disk bundle over a cube

The trivial disk bundle over a cube is every iterate of itself. It has a standard trivialisation of
the vertical tangent bundle, and the product `D^d × I^k × I` is a cobordism from it to
`D^d × I^k`.

## Main definitions

* `ComplementaryLemmas.DiskBundle.framedTrivialization`: the standard trivialisation of the trivial bundle.
* `ComplementaryLemmas.DiskBundle.trivialMetric`: a metric on the trivial bundle, standard on every fibre.
* `ComplementaryLemmas.DiskBundle.framedCobordism`: the product as a cobordism.
* `ComplementaryLemmas.DiskBundle.iteratedCobordism`: the same cobordism, ending in an iterate.

## Main results

* `ComplementaryLemmas.DiskBundle.isIteratedFraming_trivial`: its standard framing is its own iterate.
* `ComplementaryLemmas.DiskBundle.nonempty_trivializingCobordism`: the trivial `(D⁴, ∂)`-bundle has a
  trivialising cobordism if the exponents of the groups in question are not zero.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace ComplementaryLemmas

namespace DiskBundle

variable {k d : ℕ} [NeZero k] {B : Type*} [TopologicalSpace B]
  [ChartedSpace (EuclideanQuadrant k) B]
  (cube : Diffeomorph (modelWithCornersEuclideanQuadrant k)
    (ModelWithCorners.pi fun _ : Fin k ↦ 𝓡∂ 1) B (I^(Fin k)) ∞)

variable (d) in
/-- The trivial bundle over the cube, mapped to its part over the `j`-th of `N` slabs. -/
def slabMap (N : ℕ) (j : Fin N)
    (x : (trivial (modelWithCornersEuclideanQuadrant k) B d).toFiberBundleCore.TotalSpace) :
    (trivial (modelWithCornersEuclideanQuadrant k) B d).toFiberBundleCore.TotalSpace :=
  ⟨cube.symm (DiskBundle.cubeSlab N j (cube x.proj)), x.2⟩

/-- The standard trivialisation of the vertical tangent bundle of the trivial bundle is the iterate
of itself. -/
theorem isIteratedFraming_trivial (N : ℕ) :
    IsIteratedFraming (slabMap d cube N) (fun _ ↦ ContinuousLinearEquiv.refl ℝ _)
      fun _ ↦ ContinuousLinearEquiv.refl ℝ _ := fun j w ξ ↦ by
  have h := ((isIteration_trivial (d := d) (cube := cube) j.pos).isDiskBundleMap j).contMDiff
  have h1 := (hasMFDerivAt_snd (slabMap d cube N j w)).comp w
    (h.mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun L ↦ L (0, ξ)) (hasMFDerivAt_unique h1 (hasMFDerivAt_snd w))

variable [IsManifold (modelWithCornersEuclideanQuadrant k) ∞ B]

variable (d) in
/-- The standard trivialisation of the trivial bundle and of its vertical tangent bundle. -/
def framedTrivialization :
    FramedTrivialization cube (trivial (modelWithCornersEuclideanQuadrant k) B d) where
  iota x := ⟨x.2, x.1⟩
  isDiffeomorph := ⟨(Diffeomorph.prodComm (𝓡 d) (modelWithCornersEuclideanQuadrant k)
    (EuclideanSpace ℝ (Fin d)) B ∞).trans (trivialDiffeomorph _ B d), rfl⟩
  iota_rel _ _ _ := rfl
  frame _ := ContinuousLinearEquiv.refl ℝ _
  isVerticalFraming := (contMDiff_verticalPart _ B d).contMDiffOn
  frame_rel _ _ _ := rfl

variable (d) in
/-- A metric on the trivial bundle that is the standard one on every fibre. -/
def trivialMetric : DiskBundleMetric (trivial (modelWithCornersEuclideanQuadrant k) B d) where
  toContMDiffRiemannianMetric :=
    (exists_metric (contMDiff_cubeCoord cube) (injective_mfderiv_cubeCoord cube)).choose
  eventually_eq _ _ _ := Filter.Eventually.of_forall
    (exists_metric (contMDiff_cubeCoord cube) (injective_mfderiv_cubeCoord cube)).choose_spec

variable (d) in
/-- The product `D^d × I^k × I` as a cobordism from the trivial bundle to `D^d × I^k`. -/
def framedCobordism :
    FramedCobordism cube (trivial (modelWithCornersEuclideanQuadrant k) B d)
      (trivialMetric d cube) where
  toFramedTrivialization := framedTrivialization d cube
  gauge _ := ContinuousLinearEquiv.refl ℝ _
  contMDiff_gauge := ⟨fun _ ↦ ContinuousLinearMap.id ℝ _, contMDiff_const, fun _ ↦ rfl⟩
  gauge_bottom _ _ := rfl
  gauge_top _ _ ξ := ((exists_metric (contMDiff_cubeCoord cube)
    (injective_mfderiv_cubeCoord cube)).choose_spec _ ξ).symm
  gauge_side _ _ _ := rfl

variable (d) in
/-- The product as a cobordism to an iterate of the trivial bundle. -/
def iteratedCobordism {l m n : ℕ} (hl : l ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) :
    IteratedCobordism cube l m n (trivial (modelWithCornersEuclideanQuadrant k) B d) where
  block := trivial _ B d
  isIterate_block := ⟨_, isIteration_trivial (Nat.pos_of_ne_zero hl)⟩
  inner := trivial _ B d
  trivialization := framedTrivialization d cube
  isIteration_inner :=
    ⟨_, _, isIteration_trivial (Nat.pos_of_ne_zero hm), isIteratedFraming_trivial cube _⟩
  iterate := trivial _ B d
  metric := trivialMetric d cube
  cobordism := framedCobordism d cube
  isIteration := ⟨_, isIteration_trivial (Nat.pos_of_ne_zero hn), fun _ _ _ ↦ rfl,
    isIteratedFraming_trivial cube _⟩

/-- The trivial `(D⁴, ∂)`-bundle over the cube has a trivialising cobordism, if the exponents of the
groups in question are not zero. -/
theorem nonempty_trivializingCobordism (h : DiskBundle.cobordismOrder k ≠ 0) :
    Nonempty (DiskBundle.TrivializingCobordism cube
      (trivial (modelWithCornersEuclideanQuadrant k) B 4)) := by
  simp only [DiskBundle.cobordismOrder, DiskBundle.iterationOrder, ne_eq, mul_eq_zero,
    not_or] at h
  exact ⟨iteratedCobordism 4 cube (mul_ne_zero h.2.1.1 h.2.2) h.2.1.2 h.1⟩

end DiskBundle

end ComplementaryLemmas
