import Canon.Geometry.Manifold.RiemannianManifold
import Canon.Lemmas.Manifold.BilinearFormSection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic

/-!
# Tests for Riemannian manifolds

A Riemannian manifold is the same as a smooth manifold, Hausdorff with a countable basis,
together with a smooth Riemannian metric of Mathlib on its tangent bundle
(`toContMDiffRiemannianMetric`, `ofContMDiffRiemannianMetric`). Examples: Euclidean space, whose
metric has the coefficients `g_{ij} = δ_{ij}`, and the plane with the metric of the round sphere
in stereographic coordinates, which is not flat at the origin. The metric is determined by its
quadratic form, is definite and nondegenerate, satisfies the inequality of Cauchy and Schwarz,
is given by its coefficients `g_{ij} = g(e_i, e_j)`, and its values on smooth vector fields are
smooth functions. The Lorentz form, the zero form, a negative definite form and a positive
definite form that is not symmetric are not metrics of Riemannian manifolds.
-/

noncomputable section

namespace RiemannianManifoldSanity

open scoped Manifold ContDiff RealInnerProductSpace
open Bundle

universe u

variable {n : ℕ}

/-! ### Riemannian manifolds and the smooth Riemannian metrics of Mathlib -/

set_option backward.isDefEq.respectTransparency false in
/-- The metric of a Riemannian manifold, as a smooth Riemannian metric of Mathlib on the tangent
bundle. -/
def toContMDiffRiemannianMetric (M : RiemannianManifold.{u} n) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun p : M.carrier => TangentSpace (𝓡 n) p) where
  inner := M.metric
  symm := M.metric_symm
  pos := M.metric_pos
  isVonNBounded p :=
    isVonNBounded_setOf_posDef_lt_one (F := EuclideanSpace ℝ (Fin n)) (M.metric p) (M.metric_pos p)
  contMDiff := by
    obtain ⟨g, hg⟩ := M.contMDiff_metric
    have h : M.metric = g := funext fun p => (hg p).symm
    rw [h]
    exact g.contMDiff

/-- A smooth manifold of dimension `n` with a smooth Riemannian metric of Mathlib on its tangent
bundle, as a Riemannian manifold. -/
def ofContMDiffRiemannianMetric (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun p : M => TangentSpace (𝓡 n) p)) : RiemannianManifold.{u} n where
  carrier := M
  metric := g.inner
  metric_symm := g.symm
  metric_pos := g.pos
  contMDiff_metric := ⟨⟨g.inner, g.contMDiff⟩, fun _ => rfl⟩

/-- The Riemannian metric of Mathlib obtained from a Riemannian manifold has the metric of the
manifold as its inner products. -/
theorem toContMDiffRiemannianMetric_inner (M : RiemannianManifold.{u} n) :
    (toContMDiffRiemannianMetric M).inner = M.metric :=
  rfl

/-- A Riemannian manifold is its manifold with the Riemannian metric of Mathlib obtained from
it. -/
theorem ofContMDiffRiemannianMetric_toContMDiffRiemannianMetric (M : RiemannianManifold.{u} n) :
    ofContMDiffRiemannianMetric M.carrier (toContMDiffRiemannianMetric M) = M :=
  rfl

/-- Every smooth Riemannian metric of Mathlib on the tangent bundle of a smooth manifold of
dimension `n` is the metric of a Riemannian manifold on this manifold. -/
theorem toContMDiffRiemannianMetric_ofContMDiffRiemannianMetric (M : Type u) [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun p : M => TangentSpace (𝓡 n) p)) :
    toContMDiffRiemannianMetric (ofContMDiffRiemannianMetric M g) = g :=
  rfl


/-! ### Riemannian metrics on `ℝⁿ` -/

set_option backward.isDefEq.respectTransparency false in
/-- A smooth family `G` of symmetric positive definite bilinear forms on `ℝⁿ`, indexed by the
points of `ℝⁿ`, makes `ℝⁿ` a Riemannian manifold. -/
def ofFamily (n : ℕ)
    (G : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hsymm : ∀ p v w, G p v w = G p w v) (hpos : ∀ p v, v ≠ 0 → 0 < G p v v)
    (hsmooth : ContDiff ℝ ∞ G) : RiemannianManifold.{0} n where
  carrier := EuclideanSpace ℝ (Fin n)
  metric := G
  metric_symm := hsymm
  metric_pos := hpos
  contMDiff_metric := ⟨⟨G, (contMDiff_bilinearFormSection_iff G).2 hsmooth⟩, fun _ => rfl⟩

/-- Euclidean space `ℝⁿ` with the inner product on each tangent space. -/
def euclidean (n : ℕ) : RiemannianManifold.{0} n :=
  ofFamily n (fun _ => innerSL ℝ) (fun _ v w => real_inner_comm w v)
    (fun _ _ hv => real_inner_self_pos.2 hv) contDiff_const

/-- The metric of Euclidean space is the inner product. -/
theorem euclidean_metric (n : ℕ) (p v w : EuclideanSpace ℝ (Fin n)) :
    (euclidean n).metric p v w = ⟪v, w⟫ :=
  rfl

/-- In every dimension there is a Riemannian manifold with a point. -/
theorem exists_nonempty_carrier (n : ℕ) : ∃ M : RiemannianManifold.{0} n, Nonempty M.carrier :=
  ⟨euclidean n, ⟨(0 : EuclideanSpace ℝ (Fin n))⟩⟩

/-- The coefficients `g_{ij}` of the metric of Euclidean space are `1` for `i = j` and `0`
otherwise. -/
theorem euclidean_metric_single (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    (euclidean n).metric p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      if i = j then 1 else 0 := by
  rw [euclidean_metric, EuclideanSpace.inner_single_left]
  simp [PiLp.single_apply]

/-- The plane with the metric `4 (dx² + dy²) / (1 + x² + y²)²`, the metric of the round sphere
of radius `1` without a point, in the coordinates of the stereographic projection. -/
def roundPlane : RiemannianManifold.{0} 2 :=
  ofFamily 2 (fun p => (4 / (1 + ‖p‖ ^ 2) ^ 2) • innerSL ℝ)
    (fun p v w => by
      show 4 / (1 + ‖p‖ ^ 2) ^ 2 * ⟪v, w⟫ = 4 / (1 + ‖p‖ ^ 2) ^ 2 * ⟪w, v⟫
      rw [real_inner_comm])
    (fun p v hv => by
      show 0 < 4 / (1 + ‖p‖ ^ 2) ^ 2 * ⟪v, v⟫
      exact mul_pos (by positivity) (real_inner_self_pos.2 hv))
    (contDiff_smul_bilinearForm
      (contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 2) fun p => by
        show (1 + ‖p‖ ^ 2) ^ 2 ≠ 0
        positivity)
      (innerSL ℝ))

/-- At the origin the metric of `roundPlane` is four times the inner product, and it is not
the metric of the Euclidean plane. -/
theorem roundPlane_metric_zero (v w : EuclideanSpace ℝ (Fin 2)) :
    roundPlane.metric (0 : EuclideanSpace ℝ (Fin 2)) v w = 4 * ⟪v, w⟫ := by
  show ((4 / (1 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ^ 2) • innerSL ℝ) v w = 4 * ⟪v, w⟫
  simp

/-- Far from the origin the metric of `roundPlane` is small: at a point of norm `1` it is the
inner product. -/
theorem roundPlane_metric_single (v w : EuclideanSpace ℝ (Fin 2)) :
    roundPlane.metric (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) v w = ⟪v, w⟫ := by
  show ((4 / (1 + ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2) ^ 2) • innerSL ℝ) v w = ⟪v, w⟫
  simp
  norm_num


/-! ### Properties of the metric -/

/-- The metric is determined by its values on pairs of equal vectors. -/
theorem metric_eq_polarization {n : ℕ} (M : RiemannianManifold.{u} n) (p : M.carrier)
    (v w : TangentSpace (𝓡 n) p) :
    M.metric p v w =
      (M.metric p (v + w) (v + w) - M.metric p v v - M.metric p w w) / 2 := by
  have h := M.metric_symm p v w
  simp only [map_add, add_apply]
  linarith

/-- The metric is definite: a tangent vector `v` with `g(v, v) = 0` is zero. -/
theorem metric_self_eq_zero_iff {n : ℕ} (M : RiemannianManifold.{u} n) (p : M.carrier)
    (v : TangentSpace (𝓡 n) p) : M.metric p v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    exact (M.metric_pos p v hv).ne' h
  · rintro rfl
    simp

/-- The metric is nondegenerate: a tangent vector orthogonal to all tangent vectors is zero. -/
theorem eq_zero_of_forall_metric_eq_zero {n : ℕ} (M : RiemannianManifold.{u} n) (p : M.carrier)
    (v : TangentSpace (𝓡 n) p) (h : ∀ w, M.metric p v w = 0) : v = 0 :=
  (metric_self_eq_zero_iff M p v).1 (h v)

/-- The inequality of Cauchy and Schwarz for the metric. -/
theorem metric_sq_le {n : ℕ} (M : RiemannianManifold.{u} n) (p : M.carrier)
    (v w : TangentSpace (𝓡 n) p) :
    M.metric p v w ^ 2 ≤ M.metric p v v * M.metric p w w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have ha := M.metric_pos p w hw
  have hq : 0 ≤ M.metric p (M.metric p w w • v - M.metric p v w • w)
      (M.metric p w w • v - M.metric p v w • w) := by
    rcases eq_or_ne (M.metric p w w • v - M.metric p v w • w) 0 with h0 | h0
    · rw [h0]
      simp
    · exact (M.metric_pos p _ h0).le
  have hexp : M.metric p (M.metric p w w • v - M.metric p v w • w)
      (M.metric p w w • v - M.metric p v w • w) =
        M.metric p w w * (M.metric p v v * M.metric p w w - M.metric p v w ^ 2) := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [M.metric_symm p w v]
    ring
  rw [hexp] at hq
  linarith [(mul_nonneg_iff_of_pos_left ha).1 hq]

set_option backward.isDefEq.respectTransparency false in
/-- In the coordinates that the tangent space has as a copy of `ℝⁿ`, the metric is
`g(v, w) = ∑ g_{ij} vⁱ wʲ` with the coefficients `g_{ij} = g(e_i, e_j)`. -/
theorem metric_eq_sum {n : ℕ} (M : RiemannianManifold.{u} n) (p : M.carrier)
    (v w : EuclideanSpace ℝ (Fin n)) :
    M.metric p v w =
      ∑ i, ∑ j, v i * w j * M.metric p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  bilinearForm_eq_sum_single (M.metric p) v w

/-- The metric depends smoothly on the point: for smooth vector fields `X` and `Y` the function
`p ↦ g_p(X_p, Y_p)` is smooth. -/
theorem contMDiff_metric_apply {n : ℕ} (M : RiemannianManifold.{0} n)
    (X Y : ∀ p : M.carrier, TangentSpace (𝓡 n) p)
    (hX : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p (X p)))
    (hY : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p (Y p))) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun p => M.metric p (X p) (Y p)) := by
  have h : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun p => TotalSpace.mk' ℝ (E := Bundle.Trivial M.carrier ℝ) p (M.metric p (X p) (Y p))) :=
    ContMDiff.clm_bundle_apply₂ (F₁ := EuclideanSpace ℝ (Fin n)) (F₂ := EuclideanSpace ℝ (Fin n))
      (toContMDiffRiemannianMetric M).contMDiff hX hY
  intro x
  have hx := h x
  simp only [contMDiffAt_totalSpace] at hx
  exact hx.2

/-! ### Families of bilinear forms that are not Riemannian metrics -/

/-- No tangent space of a Riemannian manifold of dimension `2` carries the Lorentz form
`v₀ w₀ - v₁ w₁`, which is symmetric and nondegenerate but not positive definite. -/
theorem not_exists_metric_eq_lorentz :
    ¬ ∃ (M : RiemannianManifold.{0} 2) (p : M.carrier), ∀ v w : EuclideanSpace ℝ (Fin 2),
      M.metric p v w = v 0 * w 0 - v 1 * w 1 := by
  rintro ⟨M, p, h⟩
  have h1 := M.metric_pos p (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) fun h0 => by
    have h2 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h0
    simp at h2
  rw [h] at h1
  simp at h1
  linarith

/-- No tangent space of a Riemannian manifold of dimension `1` carries the zero form, which is
symmetric but degenerate. -/
theorem not_exists_metric_eq_zero :
    ¬ ∃ (M : RiemannianManifold.{0} 1) (p : M.carrier), ∀ v w : EuclideanSpace ℝ (Fin 1),
      M.metric p v w = 0 := by
  rintro ⟨M, p, h⟩
  have h1 := M.metric_pos p (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) fun h0 => by
    have h2 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h0
    simp at h2
  rw [h] at h1
  exact lt_irrefl _ h1

/-- No tangent space of a Riemannian manifold of dimension `1` carries the form `-v₀ w₀`, which
is symmetric and negative definite. -/
theorem not_exists_metric_eq_neg :
    ¬ ∃ (M : RiemannianManifold.{0} 1) (p : M.carrier), ∀ v w : EuclideanSpace ℝ (Fin 1),
      M.metric p v w = -(v 0 * w 0) := by
  rintro ⟨M, p, h⟩
  have h1 := M.metric_pos p (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) fun h0 => by
    have h2 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h0
    simp at h2
  rw [h] at h1
  simp at h1
  linarith

/-- No tangent space of a Riemannian manifold of dimension `2` carries the form
`v₀ w₀ + v₁ w₁ + v₀ w₁`, which is positive definite but not symmetric. -/
theorem not_exists_metric_eq_nonsymm :
    ¬ ∃ (M : RiemannianManifold.{0} 2) (p : M.carrier), ∀ v w : EuclideanSpace ℝ (Fin 2),
      M.metric p v w = v 0 * w 0 + v 1 * w 1 + v 0 * w 1 := by
  rintro ⟨M, p, h⟩
  have h1 := M.metric_symm p (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  rw [h, h] at h1
  simp at h1

end RiemannianManifoldSanity

end
