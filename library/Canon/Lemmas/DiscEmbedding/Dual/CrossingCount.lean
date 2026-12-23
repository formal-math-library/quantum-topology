/-
Intersection numbers of thickened discs with spheres as sums over their crossings.
-/
import Canon.Lemmas.DiscEmbedding.Dual.DualPosition
import Canon.Lemmas.DiscEmbedding.Dual.SignChart
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere

/-!
# Counting the crossings of discs with spheres

The intersection number of an open disc, read in the plane, with a sphere is the sum of the signs
of their crossings, each of which is `1` or `-1` when the crossings are simple.

## Main results

* `DiscEmbedding.intersectionSign_univUnitBall`: reading the open disc in the plane keeps signs.
* `DiscEmbedding.HasSimpleCrossings.intersectionSign_eq`: the signs are `1` or `-1`.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {ι κ : Type*}

/-- The coordinates of the open disc preserve the orientation of the plane. -/
theorem preservesAt_univUnitBall (p : (EuclideanSpace ℝ (Fin 2))) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))) p := by
  set u := (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)))
  have hu : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univUnitBall
  have hne : ∀ x, (fderiv ℝ u x).det ≠ 0 := fun x h => by
    have hx : u x ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1 := u.map_source (mem_univ x)
    have hs : DifferentiableAt ℝ u.symm (u x) :=
      ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := (⊤ : ℕ∞))).contDiffAt
        (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    have hc := fderiv_comp x hs (hu.differentiable (by simp) x)
    rw [show u.symm ∘ u = id from funext fun z => u.left_inv (mem_univ z), fderiv_id] at hc
    have hd := congrArg (fun T : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) =>
        LinearMap.det (T : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)))) hc
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at hd
    rw [show LinearMap.det (fderiv ℝ u x : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2))) = 0 from h, mul_zero] at hd
    exact one_ne_zero ((LinearMap.det_id (A := ℝ) (M := (EuclideanSpace ℝ (Fin 2)))).symm.trans hd)
  have h0 : (fderiv ℝ u 0).det = 1 := by
    have hg : (u : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) = fun x =>
        (√(1 + ‖x‖ ^ 2))⁻¹ • x :=
      funext fun x => OpenPartialHomeomorph.univUnitBall_apply x
    have hc : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin 2)) => (√(1 + ‖x‖ ^ 2))⁻¹)
        (fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin 2)) => (√(1 + ‖x‖ ^ 2))⁻¹) 0) 0 :=
      ((((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity).inv
        fun x => by positivity).differentiable (n := ∞) (by simp) 0).hasFDerivAt
    have hd : HasFDerivAt u (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
      rw [hg]
      exact (hc.smul (hasFDerivAt_id (0 : (EuclideanSpace ℝ (Fin 2))))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp)
    rw [hd.fderiv]
    exact LinearMap.det_id
  have hcont : Continuous fun x => (fderiv ℝ u x).det :=
    ContinuousLinearMap.continuous_det.comp (hu.continuous_fderiv (by simp))
  have hpos : 0 < (fderiv ℝ u p).det := by
    by_contra hn
    obtain ⟨x, hx⟩ := intermediate_value_univ p 0 hcont
      (show (0 : ℝ) ∈ Icc ((fderiv ℝ u p).det) ((fderiv ℝ u 0).det) from
        ⟨not_lt.1 hn, h0 ▸ zero_le_one⟩)
    exact hne x hx
  exact Orientation.preservesAt_ofModel_of_det_pos _ hpos

/-- Reading the open disc in the plane keeps the signs. -/
theorem intersectionSign_univUnitBall (o : Manifold.Orientation (𝓡∂ 4) M)
    {f : (EuclideanSpace ℝ (Fin 2)) → M}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} {p : (EuclideanSpace ℝ (Fin 2))}
    {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : MDifferentiableAt (𝓡 2) (𝓡∂ 4) f (OpenPartialHomeomorph.univUnitBall p))
    (hg : MDifferentiableAt (𝓡 2) (𝓡∂ 4) g y) :
    intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
        (f ∘ OpenPartialHomeomorph.univUnitBall) g p y =
      intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o f g
        (OpenPartialHomeomorph.univUnitBall p) y :=
  intersectionSign_comp o (τ := id) (preservesAt_univUnitBall p)
    ((sphereOrientation 2).preservesAt_id y)
    ((OpenPartialHomeomorph.contDiff_univUnitBall (n := (⊤ :
        ℕ∞))).contMDiff.contMDiffAt.mdifferentiableAt
      (by simp))
    mdifferentiableAt_id hf hg

variable {f f₀ : ι → (EuclideanSpace ℝ (Fin 2)) → M} {g g₀ : κ → sphere
    (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- The crossings of one disc with one sphere in the coordinates of the open disc. -/
theorem HasSimpleCrossings.finite_cell (hc : HasSimpleCrossings f g) (a : ι) (b : κ) :
    {p : (EuclideanSpace ℝ (Fin 2)) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ((a, OpenPartialHomeomorph.univUnitBall p.1), (b, p.2)) ∈ crossings f g}.Finite :=
  hc.finite.preimage fun p _ p' _ h =>
    Prod.ext (OpenPartialHomeomorph.univUnitBall.injOn (mem_univ p.1) (mem_univ p'.1)
      (congrArg (fun c => c.1.2) h)) (congrArg (fun c => c.2.2) h)

/-- At a simple crossing the sign is `1` or `-1`. -/
theorem HasSimpleCrossings.intersectionSign_eq (hc : HasSimpleCrossings f g)
    (o : Manifold.Orientation (𝓡∂ 4) M) {c : (ι × (EuclideanSpace ℝ (Fin 2))) × κ × sphere
        (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : c ∈ crossings f g) :
    intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
        (f c.1.1) (g c.2.1) c.1.2 c.2.2 = 1 ∨
      intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
        (f c.1.1) (g c.2.1) c.1.2 c.2.2 = -1 := by
  have hne : intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
      (f c.1.1) (g c.2.1) c.1.2 c.2.2 ≠ 0 :=
    intersectionSign_ne_zero_iff.2 ⟨h.2, ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp)).2 (hc.transverse c h), hc.transverse c h⟩⟩
  rcases intersectionSign_mem (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
      (f c.1.1) (g c.2.1) c.1.2 c.2.2 with h' | h' | h'
  exacts [Or.inl h', Or.inr h', absurd h' hne]

end DiscEmbedding
