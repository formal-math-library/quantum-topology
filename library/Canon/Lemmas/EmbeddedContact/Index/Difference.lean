/-
Common points of surfaces in a symplectisation as zeros of a map.
-/
import Canon.Lemmas.EmbeddedContact.Index.Basic
import Canon.Lemmas.EmbeddedContact.Index.PositiveFrame
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.ImmersionConnection
import Canon.Lemmas.Manifold.SignedZeros.Product
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Common points as zeros

Let `M` be a compact framed contact manifold.  An embedding of `M` in a vector space gives a map `Δ`
from pairs of points of `ℝ × M` to the plane squared that measures their difference: the common
points of two surfaces are zeros of the difference of the surfaces, and the sign of an intersection
is that of the Jacobian determinant there.

## Main definitions

* `EmbeddedContact.IsDifference α Δ`: the map `Δ` measures the difference of points of `ℝ × M`.
* `EmbeddedContact.pairChart`: the charts of a product of two surfaces.

## Main results

* `EmbeddedContact.exists_isDifference`: there is such a map.
* `EmbeddedContact.IsDifference.jacobianSign_eq`: the sign of an intersection is that of a zero.
-/

open Filter Manifold3 Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D']

/-- Two signs do not change a volume. -/
theorem volume_neg_neg (x : M) (a b c d : ℝ × EuclideanSpace ℝ (Fin 3)) :
    volume α x ![-a, -b, c, d] = volume α x ![a, b, c, d] := by
  have h := (volumeForm α x).toAlternatingMap.toMultilinearMap.map_smul_univ
    (![-1, -1, 1, 1] : Fin 4 → ℝ) ![a, b, c, d]
  have h1 : (fun i => (![-1, -1, 1, 1] : Fin 4 → ℝ) i • (![a, b, c, d] : Fin 4 → _) i) =
      ![-a, -b, c, d] := by
    funext i; fin_cases i <;> simp
  rw [h1, Fin.prod_univ_four] at h
  rw [← volumeForm_apply, ← volumeForm_apply]
  refine h.trans ?_
  simp

/-- The derivative of an inner product with a difference, at a point where this is zero. -/
theorem hasStrictFDerivAt_inner_sub {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {N u : X → F} {u' : Y → F} {a : X} {b : Y} {N' U : X →L[ℝ] F} {U' : Y →L[ℝ] F}
    (hN : HasStrictFDerivAt N N' a) (hu : HasStrictFDerivAt u U a)
    (hu' : HasStrictFDerivAt u' U' b) (h : u a = u' b) :
    HasStrictFDerivAt (fun p : X × Y => inner ℝ (N p.1) (u' p.2 - u p.1))
      ((innerSL ℝ (N a)).comp (U'.comp (ContinuousLinearMap.snd ℝ X Y) -
        U.comp (ContinuousLinearMap.fst ℝ X Y))) (a, b) := by
  have h1 : HasStrictFDerivAt (fun p : X × Y => u' p.2 - u p.1)
      (U'.comp (ContinuousLinearMap.snd ℝ X Y) - U.comp (ContinuousLinearMap.fst ℝ X Y)) (a, b) :=
    (hu'.comp (f := Prod.snd) (a, b) hasStrictFDerivAt_snd).sub
      (hu.comp (f := Prod.fst) (a, b) hasStrictFDerivAt_fst)
  have h2 := (hN.comp (f := Prod.fst) (a, b) hasStrictFDerivAt_fst).inner ℝ h1
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
  simp [h, inner_sub_right]

/-- The derivative of the coordinates of a difference, at a point where this is zero. -/
theorem hasFDerivAt_frameDifference {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {δ : EuclideanSpace ℝ (Fin 3) →L[ℝ] F} {a a' : ℂ → ℝ} {u u' : ℂ → F} {N : Fin 3 → ℂ → F}
    {N' : Fin 3 → ℂ →L[ℝ] F} {σ σ' : ℂ →L[ℝ] ℝ} {γ γ' : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {z w : ℂ} (ha : HasStrictFDerivAt a σ z) (ha' : HasStrictFDerivAt a' σ' w)
    (hu : HasStrictFDerivAt u (δ.comp γ) z) (hu' : HasStrictFDerivAt u' (δ.comp γ') w)
    (hN : ∀ i, HasStrictFDerivAt (N i) (N' i) z) (h : u z = u' w) :
    HasFDerivAt (fun p : ℂ × ℂ => pairBasis.equivFun.symm
        (Fin.cons (a' p.2 - a p.1) fun i => inner ℝ (N i p.1) (u' p.2 - u p.1)))
      ((pairBasis.equivFunL.symm : (Fin 4 → ℝ) →L[ℝ] ℂ × ℂ).comp
        (frameDifference δ (fun i => N i z) (σ.prod γ) (σ'.prod γ'))) (z, w) := by
  have hL : HasStrictFDerivAt (fun p : ℂ × ℂ => (Fin.cons (a' p.2 - a p.1)
      fun i => inner ℝ (N i p.1) (u' p.2 - u p.1) : Fin 4 → ℝ))
      (frameDifference δ (fun i => N i z) (σ.prod γ) (σ'.prod γ')) (z, w) := by
    refine hasStrictFDerivAt_pi'.2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (ha'.comp (f := Prod.snd) (z, w) hasStrictFDerivAt_snd).sub
        (ha.comp (f := Prod.fst) (z, w) hasStrictFDerivAt_fst)
    · exact hasStrictFDerivAt_inner_sub (hN i) hu hu' h
  exact pairBasis.equivFunL.symm.hasFDerivAt.comp (z, w) hL.hasFDerivAt

/-- The sign of the Jacobian determinant of the coordinates of a difference. -/
theorem sign_det_fderiv_frameDifference (hα : IsContactForm o α) {x : M}
    {f : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < volume α x ![(1, 0), (0, f 0), (0, f 1), (0, f 2)]) {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {δ : EuclideanSpace ℝ (Fin 3) →L[ℝ] F}
    (hδ : Function.Injective δ) {a a' : ℂ → ℝ} {u u' : ℂ → F} {N : Fin 3 → ℂ → F}
    {N' : Fin 3 → ℂ →L[ℝ] F} {σ σ' : ℂ →L[ℝ] ℝ} {γ γ' : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {z w : ℂ} (ha : HasStrictFDerivAt a σ z) (ha' : HasStrictFDerivAt a' σ' w)
    (hu : HasStrictFDerivAt u (δ.comp γ) z) (hu' : HasStrictFDerivAt u' (δ.comp γ') w)
    (hN : ∀ i, HasStrictFDerivAt (N i) (N' i) z) (h : u z = u' w) (hNf : ∀ i, N i z = δ (f i)) :
    SignType.sign (fderiv ℝ (fun p : ℂ × ℂ => pairBasis.equivFun.symm
        (Fin.cons (a' p.2 - a p.1) fun i => inner ℝ (N i p.1) (u' p.2 - u p.1))) (z, w)).det =
      SignType.sign (volume α x ![(σ 1, γ 1), (σ Complex.I, γ Complex.I), (σ' 1, γ' 1),
        (σ' Complex.I, γ' Complex.I)]) := by
  rw [(hasFDerivAt_frameDifference ha ha' hu hu' hN h).fderiv, det_frameDifference, funext hNf,
    sign_det_frameMap hα hf hδ, volume_neg_neg]
  rfl

/-- The differential of a map of `M` to a vector space. -/
def mapDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : M → F) (x : M) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] F :=
  mfderiv (𝓡 3) 𝓘(ℝ, F) u x

/-- In the chart at `x₀` the strict derivative of a smooth map to a vector space is its
differential. -/
theorem hasStrictFDerivAt_mapDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : M → F} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ u) (x₀ : M) :
    HasStrictFDerivAt (u ∘ (extChartAt (𝓡 3) x₀).symm) (mapDeriv u x₀)
      (extChartAt (𝓡 3) x₀ x₀) := by
  have h1 : ContDiffAt ℝ ∞ (u ∘ (extChartAt (𝓡 3) x₀).symm) (extChartAt (𝓡 3) x₀ x₀) :=
    (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contMDiffAt
      (extChartAt_target_mem_nhds x₀) |>.contDiffAt
  have h2 := ((hu.mdifferentiable (by simp)) x₀).hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ] at h2
  have h3 : HasFDerivAt (u ∘ (extChartAt (𝓡 3) x₀).symm) (mapDeriv u x₀)
      (extChartAt (𝓡 3) x₀ x₀) := hasFDerivWithinAt_univ.1 h2
  rw [← h3.fderiv]
  exact h1.hasStrictFDerivAt (by simp)

/-- The differential of a map from the plane to `ℝ × M`. -/
def planeDeriv (g : ℂ → ℝ × M) (z : ℂ) : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun ζ => (g ζ).1) z).prod
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun ζ => (g ζ).2) z)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of the height of a map from the plane. -/
theorem hasStrictFDerivAt_height {g : ℂ → ℝ × M} {z : ℂ}
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g z) :
    HasStrictFDerivAt (fun ζ => (g ζ).1) ((ContinuousLinearMap.fst ℝ _ _).comp (planeDeriv g z))
      z := by
  have h1 : ContDiffAt ℝ 1 (fun ζ => (g ζ).1) z := (contMDiffAt_fst.comp z hg).contDiffAt
  rw [show (ContinuousLinearMap.fst ℝ _ _).comp (planeDeriv g z) = fderiv ℝ (fun ζ => (g ζ).1) z
    from mfderiv_eq_fderiv]
  exact h1.hasStrictFDerivAt one_ne_zero

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a function of `M` along a map from the plane. -/
theorem hasStrictFDerivAt_comp_proj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : M → F} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ u) {g : ℂ → ℝ × M} {z : ℂ}
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g z) :
    HasStrictFDerivAt (fun ζ => u (g ζ).2) ((mapDeriv u (g z).2).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (planeDeriv g z))) z := by
  have h1 : ContDiffAt ℝ 1 (fun ζ => u (g ζ).2) z :=
    ((hu.contMDiffAt.of_le (by simp)).comp z (contMDiffAt_snd.comp z hg)).contDiffAt
  have h2 : fderiv ℝ (fun ζ => u (g ζ).2) z = (mapDeriv u (g z).2).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (planeDeriv g z)) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp z ((hu.mdifferentiable (by simp)) (g z).2)
      ((contMDiffAt_snd.comp z hg).mdifferentiableAt one_ne_zero)
  rw [← h2]
  exact h1.hasStrictFDerivAt one_ne_zero

/-- Two points near `x₀` agree when the difference of their images is orthogonal to vectors that
span the tangent space at the first. -/
theorem eventually_eq_of_inner_eq_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : M → F} {x₀ : M} {δ : EuclideanSpace ℝ (Fin 3) →L[ℝ] F}
    (hι : HasStrictFDerivAt (ι ∘ (extChartAt (𝓡 3) x₀).symm) δ (extChartAt (𝓡 3) x₀ x₀))
    {ν : Fin 3 → M → F} (hν : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ (ν i))
    (hinj : ∀ v, (∀ i, inner ℝ (ν i x₀) (δ v) = 0) → v = 0) :
    ∀ᶠ r in 𝓝 (x₀, x₀), (∀ i, inner ℝ (ν i r.1) (ι r.2 - ι r.1) = 0) → r.1 = r.2 := by
  set φ := extChartAt (𝓡 3) x₀
  have hx : φ.symm (φ x₀) = x₀ := extChartAt_to_inv x₀
  have hs : x₀ ∈ φ.source := mem_extChartAt_source x₀
  let Θ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun p i =>
    inner ℝ (ν i (φ.symm p.1)) (ι (φ.symm p.2) - ι (φ.symm p.1))
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ :=
    ContinuousLinearMap.pi fun i => (innerSL ℝ (ν i x₀)).comp δ
  have hΘ : HasStrictFDerivAt Θ (ContinuousLinearMap.pi fun i =>
      (innerSL ℝ (ν i x₀)).comp (δ.comp (ContinuousLinearMap.snd ℝ _ _) -
        δ.comp (ContinuousLinearMap.fst ℝ _ _))) (φ x₀, φ x₀) := by
    refine hasStrictFDerivAt_pi'.2 fun i => ?_
    have h2 := hasStrictFDerivAt_inner_sub (hasStrictFDerivAt_mapDeriv (hν i) x₀)
      hι hι rfl
    rwa [Function.comp_apply, hx] at h2
  obtain ⟨C, hC, hB⟩ := LinearMap.exists_antilipschitzWith B.toLinearMap
    (LinearMap.ker_eq_bot'.2 fun v (hv : B v = 0) => hinj v fun i => congrFun hv i)
  have hcont : Tendsto (fun r : M × M => ((φ r.1, φ r.2), (φ r.1, φ r.1))) (𝓝 (x₀, x₀))
      (𝓝 ((φ x₀, φ x₀), (φ x₀, φ x₀))) := by
    have h1 : ContinuousAt (fun r : M × M => φ r.1) (x₀, x₀) :=
      (continuousAt_extChartAt x₀).comp (f := Prod.fst) continuousAt_fst
    have h2 : ContinuousAt (fun r : M × M => φ r.2) (x₀, x₀) :=
      (continuousAt_extChartAt x₀).comp (f := Prod.snd) continuousAt_snd
    exact (h1.prodMk h2).prodMk (h1.prodMk h1)
  have hC' : (0 : ℝ) < C := hC
  have hsrc : φ.source ×ˢ φ.source ∈ 𝓝 (x₀, x₀) :=
    prod_mem_nhds (extChartAt_source_mem_nhds x₀) (extChartAt_source_mem_nhds x₀)
  filter_upwards [hsrc, hcont.eventually (hΘ.isLittleO.def (c := (2 * (C : ℝ))⁻¹) (by positivity))]
    with r hr h h0
  have h1 : Θ (φ r.1, φ r.2) = 0 := funext fun i => by
    simp only [Θ, φ.left_inv hr.1, φ.left_inv hr.2]
    exact h0 i
  have h2 : Θ (φ r.1, φ r.1) = 0 := funext fun i => by simp [Θ]
  have h3 : ‖B (φ r.2 - φ r.1)‖ ≤ (2 * (C : ℝ))⁻¹ * ‖φ r.2 - φ r.1‖ := by
    rw [h1, h2, sub_self, zero_sub, norm_neg] at h
    refine (le_of_eq ?_).trans (h.trans_eq ?_)
    · congr 1
      funext i
      simp [B]
    · simp [Prod.norm_def]
  have h4 : ‖φ r.2 - φ r.1‖ ≤ C * ‖B (φ r.2 - φ r.1)‖ := by
    have h := hB.le_mul_dist (φ r.2) (φ r.1)
    rw [dist_eq_norm, dist_eq_norm] at h
    simpa using h
  have h5 : ‖φ r.2 - φ r.1‖ = 0 := by
    have h6 := h4.trans (mul_le_mul_of_nonneg_left h3 hC'.le)
    rw [← mul_assoc, show (C : ℝ) * (2 * (C : ℝ))⁻¹ = 1 / 2 by field_simp] at h6
    linarith [norm_nonneg (φ r.2 - φ r.1)]
  exact φ.injOn hr.1 hr.2 (sub_eq_zero.1 (norm_eq_zero.1 h5)).symm

variable (α) in
/-- The map `Δ` measures the difference of points of `ℝ × M`: it is smooth, near the diagonal it
vanishes just there, and where two surfaces meet it gives the sign of the intersection. -/
structure IsDifference (Δ : ℝ × M → ℝ × M → ℂ × ℂ) : Prop where
  contMDiff : ContMDiff ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ × ℂ) ∞
    fun r : (ℝ × M) × ℝ × M => Δ r.1 r.2
  self (q : ℝ × M) : Δ q q = 0
  eventually_eq : ∀ᶠ r in 𝓝ˢ (diagonal (ℝ × M)), Δ r.1 r.2 = 0 → r.1 = r.2
  sign_det {g g' : ℂ → ℝ × M} {z w : ℂ} :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g z →
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g' w → g z = g' w →
    (SignType.sign (fderiv ℝ (fun p : ℂ × ℂ => Δ (g p.1) (g' p.2)) (z, w)).det : ℤ) =
      intersectionSign α g g' z w

section Coordinates

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : M → F}
  {ν : Fin 3 → M → F} {f : Fin 3 → M → EuclideanSpace ℝ (Fin 3)}

/-- The coordinates of the difference of two points of `ℝ × M`, seen by a map `ι` of `M` to an inner
product space and vectors `ν` there. -/
def difference (ι : M → F) (ν : Fin 3 → M → F) (q q' : ℝ × M) : ℂ × ℂ :=
  pairBasis.equivFun.symm (Fin.cons (q'.1 - q.1) fun i => inner ℝ (ν i q.2) (ι q'.2 - ι q.2))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The difference is smooth. -/
theorem contMDiff_difference (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι)
    (hν : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ (ν i)) :
    ContMDiff ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ × ℂ) ∞
      fun r : (ℝ × M) × ℝ × M => difference ι ν r.1 r.2 := by
  have h1 : ContMDiff ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 4 → ℝ) ∞
      fun r : (ℝ × M) × ℝ × M => (Fin.cons (r.2.1 - r.1.1)
        fun i => inner ℝ (ν i r.1.2) (ι r.2.2 - ι r.1.2) : Fin 4 → ℝ) := by
    refine contMDiff_pi_space.2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (contMDiff_fst.comp contMDiff_snd).sub (contMDiff_fst.comp contMDiff_fst)
    · exact contDiff_inner.comp_contMDiff (((hν i).comp (contMDiff_snd.comp
        contMDiff_fst)).prodMk_space ((hι.comp (contMDiff_snd.comp contMDiff_snd)).sub
          (hι.comp (contMDiff_snd.comp contMDiff_fst))))
  exact pairBasis.equivFunL.symm.contDiff.comp_contMDiff h1

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The difference is zero exactly when all coordinates are. -/
theorem difference_eq_zero_iff {q q' : ℝ × M} : difference ι ν q q' = 0 ↔
    q'.1 - q.1 = 0 ∧ ∀ i, inner ℝ (ν i q.2) (ι q'.2 - ι q.2) = 0 := by
  rw [difference, LinearEquiv.map_eq_zero_iff]
  exact ⟨fun h => ⟨congrFun h 0, fun i => congrFun h i.succ⟩,
    fun h => funext fun i => Fin.cases h.1 h.2 i⟩

/-- The sign of the difference of two surfaces at a common point. -/
theorem sign_det_difference (hα : IsContactForm o α) (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι)
    (hν : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ (ν i)) (hf : ∀ i x, ν i x = mapDeriv ι x (f i x))
    {g g' : ℂ → ℝ × M} {z w : ℂ} (hinj : Function.Injective (mapDeriv ι (g z).2))
    (hpos : 0 < volume α (g z).2 ![(1, 0), (0, f 0 (g z).2), (0, f 1 (g z).2), (0, f 2 (g z).2)])
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g z)
    (hg' : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g' w) (hzw : g z = g' w) :
    (SignType.sign (fderiv ℝ (fun p : ℂ × ℂ => difference ι ν (g p.1) (g' p.2)) (z, w)).det : ℤ) =
      intersectionSign α g g' z w := by
  have h1 := hasStrictFDerivAt_comp_proj hι hg'
  rw [← hzw] at h1
  have h2 := sign_det_fderiv_frameDifference hα (f := fun i => f i (g z).2) hpos hinj
    (N := fun i ζ => ν i (g ζ).2) (hasStrictFDerivAt_height hg) (hasStrictFDerivAt_height hg')
    (hasStrictFDerivAt_comp_proj hι hg) h1 (fun i => hasStrictFDerivAt_comp_proj (hν i) hg)
    (congrArg (fun q : ℝ × M => ι q.2) hzw) fun i => hf i _
  exact congrArg SignType.cast h2

end Coordinates

section Surfaces

/-- The differential of a surface at a point is that of the surface in the chart there. -/
theorem mfderiv_comp_chartAt_symm {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {f : D → N} {z : D} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) I f z)
    (hf' : MDifferentiableAt 𝓘(ℝ, ℂ) I (f ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)) :
    (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) I (f ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)) =
      show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) I f z := by
  have hz : (chartAt ℂ z).symm (chartAt ℂ z z) = z := (chartAt ℂ z).left_inv (mem_chart_source ℂ z)
  rw [hf.mfderiv, hf'.mfderiv]
  simp [writtenInExtChartAt, hz, Function.comp_def]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth surface is smooth in the charts of its domain. -/
theorem contMDiffAt_comp_chartAt_symm [IsManifold 𝓘(ℂ) ω D] {g : D → ℝ × M} {z : D} {n : ℕ∞}
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) n g z) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) n (g ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) := by
  have hz : (chartAt ℂ z).symm (chartAt ℂ z z) = z := (chartAt ℂ z).left_inv (mem_chart_source ℂ z)
  have : IsManifold 𝓘(ℝ, ℂ) n D := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  refine ContMDiffAt.comp (chartAt ℂ z z) (by rwa [hz]) ?_
  exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z)).contMDiffAt
    ((chartAt ℂ z).open_target.mem_nhds (mem_chart_target ℂ z))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The function `pairDeriv` may be read in the chart. -/
theorem pairDeriv_comp_chartAt_symm [IsManifold 𝓘(ℂ) ω D] {g : D → ℝ × M} {z : D}
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g z) :
    pairDeriv (g ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) = pairDeriv g z := by
  have hg' := contMDiffAt_comp_chartAt_symm (n := 1) hg
  funext h
  refine Prod.ext ?_ ?_
  · exact DFunLike.congr_fun (mfderiv_comp_chartAt_symm (f := fun z => (g z).1)
      ((contMDiffAt_fst.comp z hg).mdifferentiableAt one_ne_zero)
      ((contMDiffAt_fst.comp _ hg').mdifferentiableAt one_ne_zero)) h
  · exact DFunLike.congr_fun (mfderiv_comp_chartAt_symm (f := fun z => (g z).2)
      ((contMDiffAt_snd.comp z hg).mdifferentiableAt one_ne_zero)
      ((contMDiffAt_snd.comp _ hg').mdifferentiableAt one_ne_zero)) h

/-- The charts of a product of two surfaces. -/
def pairChart (r : D × D') : OpenPartialHomeomorph (D × D') (ℂ × ℂ) :=
  (chartAt ℂ r.1).prod (chartAt ℂ r.2)

/-- **The sign of an intersection** is that of the difference of the surfaces as a zero. -/
theorem IsDifference.jacobianSign_eq [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω D']
    {Δ : ℝ × M → ℝ × M → ℂ × ℂ} (hΔ : IsDifference α Δ) {g : D → ℝ × M} {g' : D' → ℝ × M}
    {r : D × D'} (hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g r.1)
    (hg' : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g' r.2) (h : g r.1 = g' r.2) :
    SignedZeros.jacobianSign pairChart (fun r : D × D' => Δ (g r.1) (g' r.2)) r =
      intersectionSign α g g' r.1 r.2 := by
  have h1 : (chartAt ℂ r.1).symm (chartAt ℂ r.1 r.1) = r.1 :=
    (chartAt ℂ r.1).left_inv (mem_chart_source ℂ r.1)
  have h2 : (chartAt ℂ r.2).symm (chartAt ℂ r.2 r.2) = r.2 :=
    (chartAt ℂ r.2).left_inv (mem_chart_source ℂ r.2)
  have h3 := hΔ.sign_det (contMDiffAt_comp_chartAt_symm (n := 1) hg)
    (contMDiffAt_comp_chartAt_symm (n := 1) hg')
    (by rw [Function.comp_apply, Function.comp_apply, h1, h2, h])
  refine h3.trans ?_
  rw [intersectionSign, pairDeriv_comp_chartAt_symm hg, pairDeriv_comp_chartAt_symm hg',
    Function.comp_apply, h1]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth function of the points of two smooth surfaces is smooth. -/
theorem smoothAt_pair [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω D'] {Δ : ℝ × M → ℝ × M → ℂ × ℂ}
    {g : D → ℝ × M} {g' : D' → ℝ × M} {r : D × D'}
    (hΔ : ContMDiffAt ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q : (ℝ × M) × ℝ × M => Δ q.1 q.2) (g r.1, g' r.2))
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g r.1)
    (hg' : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g' r.2) :
    SignedZeros.SmoothAt pairChart (fun r : D × D' => Δ (g r.1) (g' r.2)) r := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun p : ℂ × ℂ =>
      g ((chartAt ℂ r.1).symm p.1)) (pairChart r r) :=
    ContMDiffAt.comp (f := Prod.fst) (pairChart r r) (contMDiffAt_comp_chartAt_symm (n := ⊤) hg)
      contDiffAt_fst.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun p : ℂ × ℂ =>
      g' ((chartAt ℂ r.2).symm p.2)) (pairChart r r) :=
    ContMDiffAt.comp (f := Prod.snd) (pairChart r r) (contMDiffAt_comp_chartAt_symm (n := ⊤) hg')
      contDiffAt_snd.contMDiffAt
  have h3 : (chartAt ℂ r.1).symm (chartAt ℂ r.1 r.1) = r.1 :=
    (chartAt ℂ r.1).left_inv (mem_chart_source ℂ r.1)
  have h4 : (chartAt ℂ r.2).symm (chartAt ℂ r.2 r.2) = r.2 :=
    (chartAt ℂ r.2).left_inv (mem_chart_source ℂ r.2)
  rw [← h3, ← h4] at hΔ
  exact (hΔ.comp (pairChart r r) (h1.prodMk h2)).contDiffAt

end Surfaces

/-- A framed contact manifold has a map that measures differences. -/
theorem exists_isDifference [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ Δ : ℝ × M → ℝ × M → ℂ × ℂ, IsDifference α Δ := by
  obtain ⟨f, hf, hpos⟩ := exists_positive_frame hα he
  obtain ⟨n, ι, hι, -, hιi⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  let ν : Fin 3 → M → EuclideanSpace ℝ (Fin n) := fun i x => mapDeriv ι x (f i x)
  have hν : ∀ i, ContMDiff (𝓡 3) (𝓡 n) ∞ (ν i) := fun i =>
    Manifold.contMDiff_mvfderiv_section hι (hf i)
  refine ⟨difference ι ν, contMDiff_difference hι hν, fun q => ?_, ?_, fun hg hg' hzw =>
    sign_det_difference hα hι hν (fun _ _ => rfl) (hιi _) (hpos _) hg hg' hzw⟩
  · exact difference_eq_zero_iff.2 ⟨sub_self _, fun i => by rw [sub_self, inner_zero_right]⟩
  · refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨q, q'⟩ hq
    obtain rfl : q = q' := hq
    have h1 := eventually_eq_of_inner_eq_zero (hasStrictFDerivAt_mapDeriv hι q.2) hν fun v hv =>
      eq_zero_of_inner_eq_zero (δ := mapDeriv ι q.2) (f := fun i => f i q.2) (hιi q.2)
        (linearIndependent_of_volume_pos hα (hpos q.2)) hv
    have h2 : Tendsto (fun r : (ℝ × M) × ℝ × M => (r.1.2, r.2.2)) (𝓝 (q, q)) (𝓝 (q.2, q.2)) :=
      Continuous.tendsto (by fun_prop) _
    filter_upwards [h2.eventually h1] with r hr h0
    have h3 := difference_eq_zero_iff.1 h0
    exact Prod.ext (sub_eq_zero.1 h3.1).symm (hr h3.2)

end EmbeddedContact
