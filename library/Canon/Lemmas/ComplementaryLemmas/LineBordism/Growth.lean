/-
Functions that grow along a directed line.
-/
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Direction
import Canon.Geometry.Manifold.Bordism.Reflection

/-!
# Functions that grow along a directed line

The rate at which a function grows along the chosen vectors of a directed line.  A map between two
directed lines is the projection of a cylinder when height and time grow at the same time.

## Main results

* `ComplementaryLemmas.LineBordism.growth_pos_iff`: on a connected set a function without critical points
  grows everywhere or falls everywhere.
* `ComplementaryLemmas.LineBordism.isCylinderLift`: projections of cylinders.
-/

open Set Function Topology Manifold Module Bordism
open scoped ContDiff HnManifold Bundle

noncomputable section

namespace ComplementaryLemmas.LineBordism

variable {G : Type} [Group G] [TopologicalSpace G] [Subsingleton G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ}

section Growth

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1)) H}
  (X : HnManifold.{0} I ρ) {f : X.carrier → ℝ} {x : X.carrier}

/-- The rate at which a function grows along the chosen vectors. -/
def growth (f : X.carrier → ℝ) (x : X.carrier) : ℝ := mfderiv I 𝓘(ℝ, ℝ) f x (direction X x)

theorem mfderiv_smul_direction (c : ℝ) :
    @id ℝ (mfderiv I 𝓘(ℝ, ℝ) f x (c • direction X x)) = c * growth X f x :=
  map_smul (mfderiv I 𝓘(ℝ, ℝ) f x) c (direction X x)

/-- Every tangent vector is a multiple of the chosen one. -/
theorem exists_smul_direction (v : TangentSpace I x) : ∃ c : ℝ, c • direction X x = v :=
  exists_smul_eq_of_finrank_eq_one (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
    (direction_ne_zero X x) v

/-- Where the differential does not vanish, the function grows or falls. -/
theorem growth_ne_zero (h : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) : growth X f x ≠ 0 := fun h0 ↦ h <| by
  ext v
  obtain ⟨c, rfl⟩ := exists_smul_direction X v
  exact (mfderiv_smul_direction X c).trans ((congrArg (c * ·) h0).trans (mul_zero c))

/-- The rate is continuous. -/
theorem continuous_growth (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : Continuous (growth X f) :=
  ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
    ((hf.continuous_tangentMap (by simp)).comp (continuous_direction X))).snd

/-- On a connected set a function without critical points grows everywhere or falls everywhere. -/
theorem growth_pos_iff (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (h : ∀ x, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    {A : Set X.carrier} (hA : IsPreconnected A) {x y : X.carrier} (hx : x ∈ A) (hy : y ∈ A) :
    0 < growth X f x ↔ 0 < growth X f y := by
  have key : ∀ {x y}, x ∈ A → y ∈ A → 0 < growth X f x → 0 < growth X f y := fun {x y} hx hy h0 ↦ by
    by_contra h1
    obtain ⟨z, -, hz⟩ := hA.intermediate_value hy hx (continuous_growth X hf).continuousOn
      ⟨not_lt.1 h1, h0.le⟩
    exact growth_ne_zero X (h z) hz
  exact ⟨key hx hy, key hy hx⟩

end Growth

/-- The projection of a cylinder to a directed line respects the structures when height and time
grow along the chosen vectors at the same time. -/
theorem isCylinderLift {W : HnManifold.{0} (𝓡∂ 1) ρ} {Z : HnManifold.{0} (𝓡 1) ρ}
    {t : Z.carrier → ℝ} {τ : W.carrier → ℝ} {q : W.carrier → Z.carrier}
    (ht : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ t) (hτ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ τ)
    (hq : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ q) (h : ∀ x, 0 < growth W τ x * growth Z t (q x)) :
    W.IsCylinderLift Z t τ q fun p ↦ lift Z (q (W.hnStructure.bundle.proj p)) where
  contMDiff_time := ht
  contMDiff_height := hτ
  contMDiff_projection := hq
  continuous_lift := (continuous_lift Z).comp (hq.continuous.comp (continuous_proj W))
  proj_lift p := proj_lift Z _
  lift_smul p g := (bijective_proj Z).injective <| by
    rw [proj_lift, Z.hnStructure.bundle.proj_smul, proj_lift, W.hnStructure.bundle.proj_smul]
  exists_frame x e p k hθ := by
    obtain ⟨hp, he⟩ := (θ_eq_iff W).1 hθ
    have h0 : growth Z t (q x) ≠ 0 := fun h0 ↦ (h x).ne' (by rw [h0, mul_zero])
    let c : ℝ := growth W τ x / growth Z t (q x)
    have hc : 0 < c := (div_pos_iff.2 ((mul_pos_iff.1 (h x))))
    let b : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 1) (q x)) :=
      ((⟨q x, frame Z (q x)⟩ : OrthonormalFrameBundle (𝓡 1) Z.carrier).smul k).frame
    have hb : b 0 = (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 • direction Z (q x) :=
      smul_frame_apply ⟨q x, frame Z (q x)⟩ k
    refine ⟨fun _ ↦ c • b 0, b, fun j ↦ ⟨?_, fun w hw ↦ ?_⟩,
      OrthonormalBasis.posDef_toMatrix_of_smul _ hc fun j ↦ by rw [Subsingleton.elim j 0],
      (θ_eq_iff Z).2 ⟨by rw [proj_lift, hp], hb⟩⟩
    · rw [Subsingleton.elim j 0, he, hb, smul_smul]
      refine (mfderiv_smul_direction Z _).trans (Eq.trans ?_ (mfderiv_smul_direction W _).symm)
      rw [mul_right_comm, div_mul_cancel₀ _ h0, mul_comm]
    · obtain ⟨s, rfl⟩ := exists_smul_direction Z w
      have := (mul_eq_zero.1 ((mfderiv_smul_direction Z s).symm.trans hw)).resolve_right h0
      rw [this, zero_smul, inner_zero_right]

/-- At a point where a function is smallest it does not fall in the inward direction. -/
theorem mfderiv_nonneg {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) f x) (h : ∀ y, f x ≤ f y)
    {v : EuclideanSpace ℝ (Fin 1)} (hv : 0 ≤ v 0) :
    0 ≤ @id ℝ (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) f x v) := by
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) x f
  have hd : HasFDerivWithinAt F (fderivWithin ℝ F (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) x x))
      (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) x x) :=
    ((mdifferentiableAt_iff _ _).1 hf).2.hasFDerivWithinAt
  have hr : extChartAt (𝓡∂ 1) x x + v ∈ range (𝓡∂ 1) := by
    have h1 : extChartAt (𝓡∂ 1) x x ∈ range (𝓡∂ 1) := mem_range_self _
    rw [range_modelWithCornersEuclideanHalfSpace] at h1 ⊢
    exact add_nonneg h1 hv
  have hmin : IsLocalMinOn F (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) x x) := .of_forall fun y ↦ by
    change f ((extChartAt (𝓡∂ 1) x).symm (extChartAt (𝓡∂ 1) x x)) ≤ _
    rw [extChartAt_to_inv]
    exact h _
  rw [hf.mfderiv]
  exact hmin.hasFDerivWithinAt_nonneg hd (mem_posTangentConeAt_of_segment_subset
    ((𝓡∂ 1).convex_range.segment_subset (mem_range_self _) hr))

/-- At a point where the height of a cylinder is smallest it grows along the chosen vector exactly
if that vector goes inward. -/
theorem growth_pos_iff_of_forall_le {W : HnManifold.{0} (𝓡∂ 1) ρ} {τ : W.carrier → ℝ}
    (hτ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ τ) {x : W.carrier} (h : ∀ y, τ x ≤ τ y)
    (h0 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) τ x ≠ 0) :
    0 < growth W τ x ↔ 0 < WithLp.ofLp (direction W x) 0 := by
  have hd := (hτ x).mdifferentiableAt (by simp)
  constructor
  · intro h1
    by_contra h2
    have h3 := mfderiv_nonneg hd h (v := -direction W x) (neg_nonneg.2 (not_lt.1 h2))
    have h4 := mfderiv_smul_direction W (f := τ) (x := x) (-1)
    rw [neg_one_smul] at h4
    linarith [h4.symm.trans_ge h3]
  · exact fun h1 ↦ lt_of_le_of_ne (mfderiv_nonneg hd h h1.le) (growth_ne_zero W h0).symm

end ComplementaryLemmas.LineBordism
