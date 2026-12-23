/-
Vector fields on the interior of a manifold with boundary, seen on a manifold without boundary.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Flow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Sutured.Diagram
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# The interior of a manifold with boundary as a manifold without boundary

Through a local diffeomorphism onto the interior, a vector field of a manifold with
boundary gives one on a manifold without boundary, and a field with compact support there extends
by zero.  When the field is tangent to the boundary its flow keeps the interior, so the field on
the interior has a flow for all times, smooth in time and point.

## Main definitions

* `Sutured.EndFlow.IsInteriorModel ι`: `ι` identifies a manifold with the interior.
* `Sutured.EndFlow.pullField ι v`: the field on the model.
* `Sutured.EndFlow.extendField ι Z`: the extension by zero of a field of the model.

## Main results

* `Sutured.EndFlow.exists_interiorModel`: there is an interior model.
* `Sutured.EndFlow.IsInteriorModel.exists_flow`: the two flows of a tangent field.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.EndFlow

universe u

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  {P : Type u} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] {ι : P → M}

/-- The map `ι` identifies the manifold `P` with the interior of `M`. -/
structure IsInteriorModel (ι : P → M) : Prop where
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 n) (𝓡∂ n) ∞ ι
  /-- It is an open embedding. -/
  isOpenEmbedding : Topology.IsOpenEmbedding ι
  /-- Its image is the interior. -/
  range_eq : range ι = (𝓡∂ n).interior M

/-- A vector field of `M`, read on the model of the interior. -/
def pullField (ι : P → M) (v : M → EuclideanSpace ℝ (Fin n)) (y : P) : EuclideanSpace ℝ (Fin n) :=
  VectorField.mpullback (𝓡 n) (𝓡∂ n) ι (fun q => v q) y

/-- A vector field of the model, as a field of `M` that is zero outside the interior. -/
def extendField (ι : P → M) (Z : P → EuclideanSpace ℝ (Fin n)) : M → EuclideanSpace ℝ (Fin n) :=
  Function.extend ι (fun y => mfderiv (𝓡 n) (𝓡∂ n) ι y (Z y)) 0

/-- Every three-manifold with boundary has an interior model. -/
theorem exists_interiorModel (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] :
    ∃ (P : Type u) (_ : TopologicalSpace P) (_ : T2Space P)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) P) (_ : IsManifold (𝓡 3) ∞ P) (ι : P → M),
      IsInteriorModel (n := 3) ι := by
  obtain ⟨P, h₁, h₂, h₃, h₄, ι, h₅, h₆, h₇⟩ := Canon.exists_interiorManifold (𝓡∂ 3) M
  exact ⟨P, h₁, h₂, h₃, h₄, ι, h₅, h₆, h₇⟩

namespace IsInteriorModel

variable (hι : IsInteriorModel (n := n) ι)
include hι

/-- The points of the model are interior points. -/
theorem mem_interior (y : P) : ι y ∈ (𝓡∂ n).interior M := hι.range_eq ▸ mem_range_self y

/-- The model map is smooth. -/
theorem contMDiff : ContMDiff (𝓡 n) (𝓡∂ n) ∞ ι := hι.isLocalDiffeomorph.contMDiff

/-- The differential of the model map at a point, as an equivalence. -/
def derivEquiv (y : P) : TangentSpace (𝓡 n) y ≃L[ℝ] TangentSpace (𝓡∂ n) (ι y) :=
  hι.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) y

/-- The equivalence is the differential. -/
theorem derivEquiv_coe (y : P) :
    (hι.derivEquiv y : TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡∂ n) (ι y)) =
      mfderiv (𝓡 n) (𝓡∂ n) ι y := rfl

/-- The differential of the model map carries the pulled field to the field. -/
theorem mfderiv_pullField (v : M → EuclideanSpace ℝ (Fin n)) (y : P) :
    mfderiv (𝓡 n) (𝓡∂ n) ι y (pullField ι v y) = v (ι y) := by
  show mfderiv (𝓡 n) (𝓡∂ n) ι y ((mfderiv (𝓡 n) (𝓡∂ n) ι y).inverse (v (ι y))) = v (ι y)
  rw [← hι.derivEquiv_coe y, ContinuousLinearMap.inverse_equiv]
  exact (hι.derivEquiv y).apply_symm_apply _

/-- The differential of the model map is injective. -/
theorem injective_mfderiv (y : P) : Injective (mfderiv (𝓡 n) (𝓡∂ n) ι y) :=
  (hι.derivEquiv y).injective

/-- The pulled field vanishes where the field does. -/
theorem pullField_eq_zero_iff (v : M → EuclideanSpace ℝ (Fin n)) (y : P) :
    pullField ι v y = 0 ↔ v (ι y) = 0 := by
  constructor
  · intro h
    rw [← hι.mfderiv_pullField v y, h]
    exact map_zero _
  · intro h
    refine hι.injective_mfderiv y ?_
    rw [hι.mfderiv_pullField v y, h]
    exact (map_zero _).symm

/-- Pulling back is additive. -/
theorem pullField_add (v w : M → EuclideanSpace ℝ (Fin n)) (y : P) :
    pullField ι (fun q => v q + w q) y = pullField ι v y + pullField ι w y := by
  refine hι.injective_mfderiv y ?_
  rw [hι.mfderiv_pullField]
  refine Eq.trans ?_ (map_add _ _ _).symm
  rw [hι.mfderiv_pullField, hι.mfderiv_pullField]
  rfl

/-- Pulling back commutes with the opposite field. -/
theorem pullField_neg (v : M → EuclideanSpace ℝ (Fin n)) (y : P) :
    pullField ι (fun q => -v q) y = -pullField ι v y := by
  refine hι.injective_mfderiv y ?_
  rw [hι.mfderiv_pullField]
  refine Eq.trans ?_ (map_neg _ _).symm
  rw [hι.mfderiv_pullField]
  rfl

/-- Two fields that agree at a point agree there on the model. -/
theorem pullField_congr {v w : M → EuclideanSpace ℝ (Fin n)} {y : P} (h : v (ι y) = w (ι y)) :
    pullField ι v y = pullField ι w y :=
  hι.injective_mfderiv y (by rw [hι.mfderiv_pullField, hι.mfderiv_pullField, h])

/-- The extension at a point of the model. -/
theorem extendField_apply (Z : P → EuclideanSpace ℝ (Fin n)) (y : P) :
    extendField ι Z (ι y) = mfderiv (𝓡 n) (𝓡∂ n) ι y (Z y) :=
  hι.isOpenEmbedding.injective.extend_apply _ _ y

/-- Pulling back an extension gives the field. -/
theorem pullField_extendField (Z : P → EuclideanSpace ℝ (Fin n)) (y : P) :
    pullField ι (extendField ι Z) y = Z y :=
  hι.injective_mfderiv y (by rw [hι.mfderiv_pullField, hι.extendField_apply])

/-- The extension is zero off the image of any set off which the field is zero. -/
theorem extendField_eq_zero {Z : P → EuclideanSpace ℝ (Fin n)} {K : Set P}
    (hZ : ∀ y ∉ K, Z y = 0) {q : M} (hq : q ∉ ι '' K) : extendField ι Z q = 0 := by
  by_cases h : q ∈ range ι
  · obtain ⟨y, rfl⟩ := h
    rw [hι.extendField_apply, hZ y fun hy => hq (mem_image_of_mem ι hy)]
    exact map_zero _
  · exact Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => h ⟨y, hy⟩

variable [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡 n) ∞ P]

/-- The extension of a smooth field with compact support is smooth. -/
theorem contMDiff_extendField [T2Space M] {Z : P → EuclideanSpace ℝ (Fin n)} {K : Set P}
    (hZ : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) P))
    (hK : IsCompact K) (hZK : ∀ y ∉ K, Z y = 0) :
    ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
      fun q => (⟨q, extendField ι Z q⟩ : TangentBundle (𝓡∂ n) M) := by
  intro q
  by_cases hq : q ∈ ι '' K
  · obtain ⟨y, -, rfl⟩ := hq
    have hl := hι.isLocalDiffeomorph y
    have hT : ContMDiff (𝓡 n) (𝓡∂ n).tangent ∞
        fun z => tangentMap (𝓡 n) (𝓡∂ n) ι ⟨z, Z z⟩ :=
      (hι.contMDiff.contMDiff_tangentMap le_rfl).comp hZ
    refine ((hT _).comp (ι y) hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with z hz
    have hz' : ι (hl.localInverse z) = z := hl.localInverse_right_inv hz
    show _ = tangentMap (𝓡 n) (𝓡∂ n) ι ⟨hl.localInverse z, Z (hl.localInverse z)⟩
    conv_lhs => rw [← hz']
    simp only [tangentMap, hι.extendField_apply]
  · refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ n) (M := M)) q).congr_of_eventuallyEq
      ?_
    filter_upwards [((hK.image hι.contMDiff.continuous).isClosed.isOpen_compl).mem_nhds hq]
      with z hz
    show (⟨z, _⟩ : TangentBundle (𝓡∂ n) M) = _
    rw [hι.extendField_eq_zero hZK hz]
    rfl

/-- The pulled field of a smooth field is smooth. -/
theorem contMDiff_pullField {v : M → EuclideanSpace ℝ (Fin n)}
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ n) M)) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun y => (⟨y, pullField ι v y⟩ : TangentBundle (𝓡 n) P) :=
  ContMDiff.mpullback_vectorField hv hι.contMDiff
    (fun y => ⟨hι.derivEquiv y, hι.derivEquiv_coe y⟩) (by simp)

/-- A field tangent to the boundary has a flow on the manifold and one on the model, which the
model map carries into each other. -/
theorem exists_flow [T2Space M] [T2Space P] [CompactSpace M] {v : M → EuclideanSpace ℝ (Fin n)}
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ n) M))
    (htan : ∀ q, (𝓡∂ n).IsBoundaryPoint q → v q 0 = 0) :
    ∃ (Θ : Flow ℝ M) (φ : ℝ → P → P),
      (∀ q, IsMIntegralCurve (I := 𝓡∂ n) (fun t => Θ t q) fun q => v q) ∧
      Canon.IsFlowOf φ (pullField ι v) ∧ ∀ t y, ι (φ t y) = Θ t (ι y) := by
  obtain ⟨Θ, hc, h0, hint, hadd⟩ :=
    Manifold.exists_continuous_flow_of_tangent (v := fun q => v q) (hv.of_le (by simp)) htan
  let Θ' : Flow ℝ M := ⟨Θ, hc, hadd, h0⟩
  have hin : ∀ t y, Θ t (ι y) ∈ range ι := fun t y => by
    rw [hι.range_eq, ← Brouwer.image_interior_of_homeomorph (𝓡∂ n) (𝓡∂ n) (Θ'.toHomeomorph t)]
    exact mem_image_of_mem (Θ'.toHomeomorph t) (hι.mem_interior y)
  choose φ hφ using hin
  have hinj := hι.isOpenEmbedding.injective
  have hφ0 : ∀ y, φ 0 y = y := fun y => hinj (by rw [hφ, h0])
  have hφadd : ∀ s t y, φ (s + t) y = φ s (φ t y) := fun s t y =>
    hinj (by rw [hφ, hφ, hφ, hadd])
  have hφc : Continuous fun p : ℝ × P => φ p.1 p.2 := by
    rw [hι.isOpenEmbedding.isEmbedding.continuous_iff]
    refine (hc.comp (continuous_fst.prodMk (hι.contMDiff.continuous.comp continuous_snd))).congr
      fun p => ?_
    simp [hφ]
  have hcurve : ∀ y, IsMIntegralCurve (I := 𝓡 n) (fun t => φ t y) fun z => pullField ι v z := by
    intro y t
    have hl := hι.isLocalDiffeomorph (φ t y)
    have hct : Continuous fun s => φ s y := hφc.comp (continuous_id.prodMk continuous_const)
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ n) (fun s => ι (φ s y)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (ι (φ t y)))) := by
      rw [show (fun s => ι (φ s y)) = fun s => Θ s (ι y) from funext fun s => hφ s y, hφ t y]
      exact hint (ι y) t
    have hl' : HasMFDerivAt (𝓡∂ n) (𝓡 n) hl.localInverse (ι (φ t y))
        (mfderiv (𝓡∂ n) (𝓡 n) hl.localInverse (ι (φ t y))) :=
      (hl.localInverse_mdifferentiableAt (by simp)).hasMFDerivAt
    refine ((hl'.comp t hd).congr_of_eventuallyEq ?_).congr_mfderiv ?_
    · filter_upwards [hct.continuousAt.eventually hl.localInverse_eventuallyEq_left] with s hs
      exact hs.symm
    · refine ContinuousLinearMap.ext_ring ?_
      refine hι.injective_mfderiv (φ t y) ?_
      show mfderiv (𝓡 n) (𝓡∂ n) ι (φ t y)
          (mfderiv (𝓡∂ n) (𝓡 n) hl.localInverse (ι (φ t y)) ((1 : ℝ) • v (ι (φ t y)))) =
        mfderiv (𝓡 n) (𝓡∂ n) ι (φ t y) ((1 : ℝ) • pullField ι v (φ t y))
      simp only [one_smul]
      rw [hι.mfderiv_pullField]
      exact (hl.mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply _
  refine ⟨Θ', φ, hint, ⟨?_, hφ0, hφadd, hcurve⟩, hφ⟩
  have hX := hι.contMDiff_pullField hv
  have hnear := Canon.eventually_contMDiffAt_flow hX hφ0 hcurve
  -- the times at which the flow is smooth at a given point
  rintro ⟨a, x⟩
  set A : Set ℝ := {b | ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
    (fun p : ℝ × P => φ p.1 p.2) (b, x)}
  suffices h : A = univ from h.ge (mem_univ a)
  have hstep : ∀ b, ∃ δ > 0, ∀ a₀, |a₀ - b| < δ → a₀ ∈ A → ∀ a₁, |a₁ - b| < δ → a₁ ∈ A := by
    intro b
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 (hnear (φ b x))
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.1
      ((hφc.comp (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
        (x := b) hW)
    refine ⟨min (ε / 2) η, lt_min (half_pos hε) hη, fun a₀ ha₀ hA a₁ ha₁ => ?_⟩
    have hW₀ : φ a₀ x ∈ W := hηW (by
      rw [Metric.mem_ball, Real.dist_eq]; exact ha₀.trans_le (min_le_right _ _))
    have hU₁ : a₁ - a₀ ∈ U := hεU (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      have := abs_sub_le a₁ b a₀
      rw [abs_sub_comm b a₀] at this
      linarith [ha₀.trans_le (min_le_left (ε / 2) η), ha₁.trans_le (min_le_left (ε / 2) η)])
    have hsplit : (fun p : ℝ × P => φ p.1 p.2) = fun p => φ (p.1 - a₀) (φ a₀ p.2) :=
      funext fun p => by rw [← hφadd, sub_add_cancel]
    show ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun p : ℝ × P => φ p.1 p.2) (a₁, x)
    rw [hsplit]
    have hin₁ : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun p : ℝ × P => φ a₀ p.2) (a₁, x) := by
      refine ContMDiffAt.comp (a₁, x) (g := fun p : ℝ × P => φ p.1 p.2)
        (f := fun p : ℝ × P => (a₀, p.2)) hA (contMDiffAt_const.prodMk contMDiffAt_snd)
    refine ContMDiffAt.comp (a₁, x) (g := fun p : ℝ × P => φ p.1 p.2)
      (f := fun p : ℝ × P => (p.1 - a₀, φ a₀ p.2)) (hUW ⟨hU₁, hW₀⟩)
      ((ContMDiffAt.comp (a₁, x) (g := fun s : ℝ => s - a₀)
        (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt contMDiffAt_fst).prodMk hin₁)
  have h0A : (0 : ℝ) ∈ A := (hnear x).self_of_nhds
  refine IsClopen.eq_univ ⟨isClosed_of_closure_subset fun b hb => ?_,
    isOpen_iff_mem_nhds.2 fun b hb => ?_⟩ ⟨0, h0A⟩
  · obtain ⟨δ, hδ, h⟩ := hstep b
    obtain ⟨a₀, ha₀, hd⟩ := Metric.mem_closure_iff.1 hb δ hδ
    exact h a₀ (by rwa [abs_sub_comm, ← Real.dist_eq]) ha₀ b (by simpa using hδ)
  · obtain ⟨δ, hδ, h⟩ := hstep b
    filter_upwards [Metric.ball_mem_nhds b hδ] with c hc
    exact h b (by simpa using hδ) hb c (by rwa [← Real.dist_eq])

end IsInteriorModel

end Sutured.EndFlow
