/-
Lemmas only: pictures of links near a node.
-/
import Canon.Lemmas.BareCurves.AxisCube
import Canon.Lemmas.BareCurves.NodeBoxes
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# Cubes near a node

A linear map puts the standard cube into coordinates of three-space near a node.  The pictures of
links in this cube are those of their parts near the node.

## Main results

* `BareCurves.IsNodeBox.isChartIn`: the cube.
* `BareCurves.IsNodeBox.showsPicture`, `BareCurves.agreeOff_nodeChart`: the pictures.
-/

open Homfly Set Skein Topology
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A map of space preserves the orientation where its derivative has a positive determinant. -/
private theorem preservesAt_iff_det {f : R3 → R3} {x : R3} :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) f x ↔
      0 < (fderiv ℝ f x).det := by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  exact iff_of_eq (congrArg _
    (Manifold.Orientation.basisFun_det_apply_single (fderiv ℝ f x : R3 →ₗ[ℝ] R3)))

/-- The determinant of a linear map of space. -/
theorem det_eq_det_apply_single (A : R3 →L[ℝ] R3) :
    A.det = Matrix.det (Matrix.of fun i j => A (EuclideanSpace.single j (1 : ℝ)) i) := by
  refine (Manifold.Orientation.basisFun_det_apply_single (A : R3 →ₗ[ℝ] R3)).symm.trans ?_
  rw [Module.Basis.det_apply]
  exact congrArg Matrix.det (Matrix.ext fun i j => by simp [Module.Basis.toMatrix_apply])

variable {e : ℤˣ} {O : Set R3} {ψ : R3 → R3} {A : R3 →L[ℝ] R3}

/-- The cube is open. -/
theorem isOpen_nodeCube : IsOpen nodeCube := by
  simp only [nodeCube, ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const

/-- A linear map with a determinant is injective. -/
private theorem injective_of_det (hA : 0 < (e : ℝ) * A.det) : Function.Injective A :=
  (LinearMap.equivOfDetNeZero (A : R3 →ₗ[ℝ] R3) fun h => by
    rw [show A.det = 0 from h, mul_zero] at hA
    exact hA.false).injective

/-- The cube lies in the larger cube. -/
private theorem mem_nodeCube_of_mem (hA' : ∀ p : R3, (∀ k, |p k| < 4) → A p ∈ nodeCube) {p : R3}
    (hp : p ∈ A '' standardBall) : p ∈ nodeCube := by
  obtain ⟨p, hp, rfl⟩ := hp
  exact hA' p fun k => (hp k).trans_lt (by norm_num)

/-- The image of the cube. -/
private theorem image_eq :
    (fun p => ψ (A (ballCompress 1 p))) '' standardBall = ψ '' (A '' standardBall) := by
  rw [image_image]
  exact image_congr fun p hp => by rw [ballCompress_of_mem_standardBall one_pos hp]

/-- **Cubes near a node.** -/
theorem IsNodeBox.isChartIn (hψ : IsNodeBox e O ψ) (hA : 0 < (e : ℝ) * A.det)
    (hA' : ∀ p : R3, (∀ k, |p k| < 4) → A p ∈ nodeCube) :
    IsChartIn O fun p => ψ (A (ballCompress 1 p)) := by
  have h0 (p : R3) : A (ballCompress 1 p) ∈ nodeCube := hA' _ fun k =>
    (abs_ballCompress_lt one_pos p k).trans_eq (by norm_num)
  have h1 (p : R3) : DifferentiableAt ℝ (ballCompress 1) p :=
    (contDiff_ballCompress 1).differentiable (by simp) p
  refine ⟨⟨?_, fun x => preservesAt_iff_det.2 ?_, fun p hp q hq h => ?_⟩, ?_⟩
  · exact (hψ.contDiffOn.comp_contDiff (A.contDiff.comp (contDiff_ballCompress 1)) h0).contMDiff
  · have h2 : fderiv ℝ (fun p => ψ (A (ballCompress 1 p))) x =
        (fderiv ℝ ψ (A (ballCompress 1 x))).comp (A.comp (fderiv ℝ (ballCompress 1) x)) :=
      (((hψ.contDiffOn.contDiffAt (isOpen_nodeCube.mem_nhds (h0 x))).differentiableAt
        (by simp)).hasFDerivAt.comp x (A.hasFDerivAt.comp x (h1 x).hasFDerivAt)).fderiv
    have h3 := hψ.det_pos _ (h0 x)
    have h4 := preservesAt_iff_det.1 (preserves_ballCompress one_pos x)
    have h5 (B C : R3 →L[ℝ] R3) : (B.comp (A.comp C)).det = B.det * (A.det * C.det) :=
      (LinearMap.det_comp _ _).trans (congrArg _ (LinearMap.det_comp _ _))
    have h6 := mul_pos (mul_pos h3 hA) h4
    rw [h2, h5]
    rcases Int.units_eq_one_or e with rfl | rfl
    · simpa [mul_assoc] using h6
    · simpa [mul_assoc] using h6
  · rw [← ballCompress_of_mem_standardBall one_pos hp,
      ← ballCompress_of_mem_standardBall one_pos hq]
    exact injective_of_det hA (hψ.injOn (h0 p) (h0 q) h)
  · rintro _ ⟨p, -, rfl⟩
    exact hψ.mapsTo (h0 p)

/-- The map on framed points. -/
private theorem pushPoints_eq (hψ : IsNodeBox e O ψ)
    (hA' : ∀ p : R3, (∀ k, |p k| < 4) → A p ∈ nodeCube) {q : R3 × R3 × R3}
    (hq : q.1 ∈ standardBall) :
    pushPoints (fun p => ψ (A (ballCompress 1 p))) q = pushPoints ψ (pushPoints A q) := by
  have h0 : ballCompress 1 q.1 = q.1 := ballCompress_of_mem_standardBall one_pos hq
  have h1 : DifferentiableAt ℝ ψ (A q.1) := (hψ.contDiffOn.contDiffAt (isOpen_nodeCube.mem_nhds
    (mem_nodeCube_of_mem hA' ⟨_, hq, rfl⟩))).differentiableAt (by simp)
  have h2 : fderiv ℝ (fun p => ψ (A (ballCompress 1 p))) q.1 =
      (fderiv ℝ ψ (A q.1)).comp (A.comp (fderiv ℝ (ballCompress 1) q.1)) := by
    refine (HasFDerivAt.comp q.1 ?_ (A.hasFDerivAt.comp q.1
      ((contDiff_ballCompress 1).differentiable (by simp) q.1).hasFDerivAt)).fderiv
    rw [Function.comp_apply, h0]
    exact h1.hasFDerivAt
  simp only [pushPoints, h0, h2, A.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_ballCompress_of_mem hq]

/-- **The picture in the cube** of a link with the part `N` near the node. -/
theorem IsNodeBox.showsPicture (hψ : IsNodeBox e O ψ) (hA : 0 < (e : ℝ) * A.det)
    (hA' : ∀ p : R3, (∀ k, |p k| < 4) → A p ∈ nodeCube) {Q N P : Set (R3 × R3 × R3)}
    {T : FramedCurves} (hQ : ∀ q ∈ Q, q.1 ∉ ψ '' nodeCube) (hT : T.points = Q ∪ pushPoints ψ '' N)
    (hN : ∀ q ∈ N, q.1 ∈ nodeCube) (hP : N ∩ Prod.fst ⁻¹' (A '' standardBall) =
      pushPoints A '' P ∩ Prod.fst ⁻¹' (A '' standardBall)) :
    ShowsPicture (fun p => ψ (A (ballCompress 1 p))) P T := by
  have hK {p : R3} (hp : p ∈ A '' standardBall) := mem_nodeCube_of_mem hA' hp
  rw [ShowsPicture, image_eq, hT]
  refine Subset.antisymm ?_ ?_
  · rintro q ⟨hq | ⟨n, hn, rfl⟩, p, hp, hpq⟩
    · exact (hQ q hq ⟨p, hK hp, hpq⟩).elim
    · obtain rfl : p = n.1 := hψ.injOn (hK hp) (hN n hn) hpq
      obtain ⟨⟨x, hx, rfl⟩, y, hy, h⟩ := hP.le ⟨hn, hp⟩
      obtain rfl : y = x.1 := injective_of_det hA h
      exact ⟨x, ⟨hx, hy⟩, pushPoints_eq hψ hA' hy⟩
  · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    have h1 := (hP.ge ⟨⟨x, hx, rfl⟩, x.1, hx', rfl⟩).1
    exact ⟨.inr ⟨_, h1, (pushPoints_eq hψ hA' hx').symm⟩, A x.1, ⟨x.1, hx', rfl⟩,
      congrArg ψ (congrArg A (ballCompress_of_mem_standardBall one_pos hx').symm)⟩

/-- **Links that agree off the cube.** -/
theorem agreeOff_nodeChart {Q N N' : Set (R3 × R3 × R3)} {T T' : FramedCurves}
    (hT : T.points = Q ∪ pushPoints ψ '' N) (hT' : T'.points = Q ∪ pushPoints ψ '' N')
    (hN : ∀ q ∈ N, q.1 ∉ A '' standardBall → q ∈ N')
    (hN' : ∀ q ∈ N', q.1 ∉ A '' standardBall → q ∈ N) :
    AgreeOff (fun p => ψ (A (ballCompress 1 p))) T T' := by
  have key {T T' : FramedCurves} {N N' : Set (R3 × R3 × R3)} (hT : T.points = Q ∪ pushPoints ψ '' N)
      (hT' : T'.points = Q ∪ pushPoints ψ '' N')
      (hN : ∀ q ∈ N, q.1 ∉ A '' standardBall → q ∈ N') :
      T.points \ Prod.fst ⁻¹' (ψ '' (A '' standardBall)) ⊆
        T'.points \ Prod.fst ⁻¹' (ψ '' (A '' standardBall)) := by
    rw [hT, hT']
    rintro q ⟨hq | ⟨n, hn, rfl⟩, h⟩
    · exact ⟨.inl hq, h⟩
    · exact ⟨.inr ⟨n, hN n hn fun h' => h ⟨n.1, h', rfl⟩, rfl⟩, h⟩
  rw [AgreeOff, image_eq]
  exact (key hT hT' hN).antisymm (key hT' hT hN')

end BareCurves
