/-
The topology of the normal sphere bundle in coordinates around the submanifold.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.Hausdorff
import Canon.Lemmas.Manifold.NormalBundleSlice

/-!
# The normal sphere bundle in normal coordinates

Coordinates `Φ` of a manifold around a submanifold `Y` identify its normal sphere bundle with the
product of `Y` and a unit sphere, over the points of `Y` where they are defined.

## Main results

* `ComplementaryLemmas.RealBlowUp.IsNormalAt.normalEquiv`: the normal space at a point.
* `Manifold.RealBlowUp.rayHomeomorph`: the normal sphere bundle.
-/

open Set Metric Module Filter Manifold Topology ComplementaryLemmas ComplementaryLemmas.RealBlowUp Bundle
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.RealBlowUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {K : ModelWithCorners ℝ F G} {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] {k : ℕ}
  {ι : Y → X} {Φ : Y × 𝔼 k → X} {y : Y}

namespace IsNormalAt

/-- The class of the image of a vector under the derivative of the coordinates. -/
theorem mkQ_deriv (h : IsNormalAt I K ι Φ y) (v : F × 𝔼 k) :
    (tangentImage I K ι y).mkQ (deriv I (normalModel K k) Φ (y, 0) v) =
      normalDir I K ι Φ y v.2 := by
  have h1 : deriv I (normalModel K k) Φ (y, 0) v = deriv I K ι y v.1 +
      (1 : ℝ) • deriv I (normalModel K k) Φ (y, 0) (0, v.2) := by
    rw [h.deriv_zero, one_smul, ← map_add]
    exact congrArg _ (Prod.ext (add_zero _).symm (zero_add _).symm)
  exact (mkQ_eq_smul (S := tangentImage I K ι y) h1 ⟨v.1, rfl⟩).trans (one_smul ℝ _)

/-- Every tangent vector is the image of a vector under the derivative of the coordinates. -/
theorem exists_deriv_eq (h : IsNormalAt I K ι Φ y) (w : E) :
    ∃ v : F × 𝔼 k, deriv I (normalModel K k) Φ (y, 0) v = w :=
  (h.isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (by simp)).surjective w

/-- Every normal vector is assigned to a vector by the coordinates. -/
theorem normalDir_surjective (h : IsNormalAt I K ι Φ y) :
    Function.Surjective (normalDir I K ι Φ y) := by
  intro q
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨v, rfl⟩ := h.exists_deriv_eq w
  exact ⟨v.2, (h.mkQ_deriv v).symm⟩

/-- The normal space at a point, in coordinates around the submanifold. -/
def normalEquiv (h : IsNormalAt I K ι Φ y) :
    𝔼 k ≃ₗ[ℝ] TangentSpace I (ι y) ⧸ tangentImage I K ι y :=
  LinearEquiv.ofBijective _ ⟨h.normalDir_injective, h.normalDir_surjective⟩

end IsNormalAt

end ComplementaryLemmas.RealBlowUp

namespace Manifold.RealBlowUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
  [TopologicalSpace G] {K : ModelWithCorners ℝ F G} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace G Y] [IsManifold K ∞ Y] {k : ℕ} {ι : Y → X}

/-- The vector of the normal bundle that the coordinates `Φ` assign to a vector, over the points
where they are coordinates around the submanifold. -/
def normalVector (Φ : Y × 𝔼 k → X) (p : {z // IsNormalAt I K ι Φ z} × 𝔼 k) :
    quotientNormalBundle.Space I ι (quotientNormalBundle K I ι).1 :=
  ⟨p.1, normalDir I K ι Φ p.1 p.2⟩

/-- The normal vector assigned to a vector depends continuously on the point and the vector. -/
theorem continuous_normalVector (Φ : Y × 𝔼 k → X) :
    Continuous (normalVector (I := I) (K := K) (ι := ι) Φ) := by
  refine continuous_iff_continuousAt.2 fun ⟨⟨y, h⟩, u⟩ => ?_
  obtain ⟨e, hy, he⟩ := h.isLocalDiffeomorphAt
  let g (p : {z // IsNormalAt I K ι Φ z} × 𝔼 k) :
      TotalSpace E (ι *ᵖ (TangentSpace I : X → Type _)) :=
    ⟨p.1, deriv I (normalModel K k) Φ (p.1, 0) (0, p.2)⟩
  have hg : ContinuousAt g (⟨y, h⟩, u) := by
    rw [(inducing_pullbackTotalSpaceEmbedding E (TangentSpace I : X → Type _) ι).continuousAt_iff]
    refine (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk ?_
    have hT : ContinuousOn (tangentMapWithin (normalModel K k) I Φ e.source)
        (TotalSpace.proj ⁻¹' e.source) :=
      (e.contMDiffOn.congr he).continuousOn_tangentMapWithin (by simp) e.open_source.uniqueMDiffOn
    let s (p : {z // IsNormalAt I K ι Φ z} × 𝔼 k) : TangentBundle (normalModel K k) (Y × 𝔼 k) :=
      ⟨(p.1, 0), (0, p.2)⟩
    have hs : Continuous s :=
      (Pullback.continuous_lift _ _ _).comp
        ((NormalBundleSlice.contMDiff_sliceMk K Y 𝓘(ℝ, 𝔼 k) (0 : 𝔼 k)).continuous.comp
          (continuous_subtype_val.prodMap continuous_id))
    have ho := e.open_source.preimage (FiberBundle.continuous_proj (F × 𝔼 k)
      (TangentSpace (normalModel K k) : Y × 𝔼 k → Type _))
    refine ((hT.continuousAt (ho.mem_nhds hy)).comp (f := s) hs.continuousAt).congr ?_
    filter_upwards [hs.continuousAt.preimage_mem_nhds (ho.mem_nhds hy)] with p hp
    have h1 := mfderivWithin_of_isOpen (I := normalModel K k) (I' := I) (f := Φ) e.open_source hp
    exact (congrArg (fun L : F × 𝔼 k →L[ℝ] E => (⟨Φ (p.1, 0), L (0, p.2)⟩ : TangentBundle I X))
      h1).trans (congrArg (fun x => (⟨x, deriv I (normalModel K k) Φ (p.1, 0) (0, p.2)⟩ :
        TangentBundle I X)) p.1.2.eventually_eq.self_of_nhds)
  exact (continuous_coinduced_rng (f := quotientNormalBundle.ofPullback I ι
    (quotientNormalBundle K I ι).1)).continuousAt.comp hg

omit [IsManifold I ∞ X] [IsManifold K ∞ Y] in
/-- The second component of a local inverse of the coordinates computes the vector to which a normal
vector is assigned. -/
theorem deriv_apply_eq {Φ : Y × 𝔼 k → X} {z : Y} (h : IsNormalAt I K ι Φ z) {σ : X → 𝔼 k}
    (hσ : MDifferentiableAt I 𝓘(ℝ, 𝔼 k) σ (ι z)) (hσΦ : ∀ᶠ x in 𝓝 (z, (0 : 𝔼 k)), σ (Φ x) = x.2)
    (w : E) : deriv 𝓘(ℝ, 𝔼 k) I σ (ι z) w =
      h.normalEquiv.symm ((tangentImage I K ι z).mkQ w) := by
  have h0 : Φ (z, 0) = ι z := h.eventually_eq.self_of_nhds
  have h1 : ∀ v : F × 𝔼 k, deriv 𝓘(ℝ, 𝔼 k) I σ (ι z) (deriv I (normalModel K k) Φ (z, 0) v) =
      v.2 := fun v => by
    have h2 : MDifferentiableAt I 𝓘(ℝ, 𝔼 k) σ (Φ (z, 0)) := h0 ▸ hσ
    have h3 := (h2.hasMFDerivAt.comp (z, (0 : 𝔼 k))
      (h.isLocalDiffeomorphAt.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h4 : σ ∘ Φ =ᶠ[𝓝 (z, (0 : 𝔼 k))] Prod.snd := hσΦ
    rw [h4.mfderiv_eq, mfderiv_snd] at h3
    rw [← h0]
    exact (congrArg (fun L : F × 𝔼 k →L[ℝ] 𝔼 k => L v) h3).symm
  obtain ⟨v, rfl⟩ := h.exists_deriv_eq w
  rw [h1, h.mkQ_deriv]
  exact (h.normalEquiv.symm_apply_apply v.2).symm

omit [IsManifold I ∞ X] [IsManifold K ∞ Y] in
/-- Coordinates around the submanifold are so near the points of an open set. -/
theorem isOpen_isNormalAt (Φ : Y × 𝔼 k → X) : IsOpen {z | IsNormalAt I K ι Φ z} :=
  isOpen_iff_mem_nhds.2 fun _ h => h.eventually

/-- The vector to which the coordinates assign a vector of the normal bundle. -/
def normalCoord (Φ : Y × 𝔼 k → X) (v : {v : quotientNormalBundle.Space I ι
    (quotientNormalBundle K I ι).1 // IsNormalAt I K ι Φ v.1}) : 𝔼 k :=
  v.2.normalEquiv.symm v.1.2

omit [IsManifold K ∞ Y] in
/-- The vector to which the coordinates assign a normal vector depends continuously on it. -/
theorem continuous_normalCoord (Φ : Y × 𝔼 k → X) :
    Continuous (normalCoord (I := I) (K := K) (ι := ι) Φ) := by
  have ho : IsOpen {v : quotientNormalBundle.Space I ι (quotientNormalBundle K I ι).1 |
      IsNormalAt I K ι Φ v.1} :=
    (isOpen_isNormalAt Φ).preimage (quotientNormalBundle K I ι).2.continuous
  have hq : IsQuotientMap (quotientNormalBundle.ofPullback I ι (quotientNormalBundle K I ι).1) :=
    ⟨⟨rfl⟩, fun ⟨z, q⟩ => (Submodule.Quotient.mk_surjective _ q).elim fun w hw =>
      ⟨⟨z, w⟩, Sigma.ext rfl (heq_of_eq hw)⟩⟩
  refine (hq.restrictPreimage_isOpen ho).continuous_iff.2
    (continuous_iff_continuousAt.2 fun ⟨⟨y, w⟩, (h : IsNormalAt I K ι Φ y)⟩ => ?_)
  obtain ⟨e, hy, he⟩ := h.isLocalDiffeomorphAt
  have hm : ∀ {z}, IsNormalAt I K ι Φ z → (z, 0) ∈ e.source → ι z ∈ e.target := fun h hz => by
    rw [← h.eventually_eq.self_of_nhds, he hz]
    exact e.map_source hz
  let σ : X → 𝔼 k := fun x => (e.symm x).2
  have hσ : ContMDiffOn I 𝓘(ℝ, 𝔼 k) ∞ σ e.target :=
    contMDiff_snd.comp_contMDiffOn e.contMDiffOn_invFun
  have hT := (hσ.continuousOn_tangentMapWithin (by simp) e.open_target.uniqueMDiffOn).continuousAt
    (x := (⟨ι y, w⟩ : TangentBundle I X)) ((e.open_target.preimage (FiberBundle.continuous_proj E
      (TangentSpace I : X → Type _))).mem_nhds (hm h hy))
  have hp : Continuous fun v : quotientNormalBundle.ofPullback I ι
      (quotientNormalBundle K I ι).1 ⁻¹' {v | IsNormalAt I K ι Φ v.1} =>
        (⟨ι v.1.1, v.1.2⟩ : TangentBundle I X) :=
    (Pullback.continuous_lift _ _ ι).comp continuous_subtype_val
  refine ContinuousAt.congr (((contMDiff_snd_tangentBundle_modelSpace (n := 0) (𝔼 k)
    𝓘(ℝ, 𝔼 k)).continuous.continuousAt.comp hT).comp_of_eq hp.continuousAt rfl) ?_
  have hc : Continuous fun v : quotientNormalBundle.ofPullback I ι
      (quotientNormalBundle K I ι).1 ⁻¹' {v | IsNormalAt I K ι Φ v.1} => (v.1.1, (0 : 𝔼 k)) :=
    ((Pullback.continuous_proj E (TangentSpace I : X → Type _) ι).comp
      continuous_subtype_val).prodMk continuous_const
  filter_upwards [hc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hy)] with v hv
  have hz := hm v.2 hv
  refine (congrArg (fun L : E →L[ℝ] 𝔼 k => L v.1.2)
    (mfderivWithin_of_isOpen e.open_target hz)).trans (deriv_apply_eq v.2
      ((hσ.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)) ?_ _)
  filter_upwards [e.open_source.mem_nhds hv] with x hx
  exact congrArg Prod.snd ((congrArg e.symm (he hx)).trans (e.left_inv hx))

/-- The unit vector with a given ray, in coordinates around the submanifold. -/
def rayVector (Φ : Y × 𝔼 (k + 1) → X)
    (s : {s : NormalSphereBundle I K ι // IsNormalAt I K ι Φ s.1}) : 𝕊 k :=
  (Equiv.ofBijective _ (bijective_rayOfNeZero s.2.normalEquiv)).symm s.1.2

omit [IsManifold K ∞ Y] in
/-- The projection of the normal sphere bundle is continuous. -/
theorem continuous_fst_normalSphereBundle :
    Continuous fun s : NormalSphereBundle I K ι => s.1 :=
  continuous_coinduced_dom.2
    ((quotientNormalBundle K I ι).2.continuous.comp continuous_subtype_val)

omit [IsManifold K ∞ Y] in
/-- The unit vector with a given ray depends continuously on the ray. -/
theorem continuous_rayVector (Φ : Y × 𝔼 (k + 1) → X) :
    Continuous (rayVector (I := I) (K := K) (ι := ι) Φ) := by
  have ho : IsOpen {s : NormalSphereBundle I K ι | IsNormalAt I K ι Φ s.1} :=
    (isOpen_isNormalAt Φ).preimage continuous_fst_normalSphereBundle
  have hq : IsQuotientMap (NormalSphereBundle.ofVector I K ι) := ⟨⟨rfl⟩, fun ⟨z, r⟩ => by
    induction r using Module.Ray.ind with | h v hv => exact ⟨⟨⟨z, v⟩, hv⟩, rfl⟩⟩
  refine (hq.restrictPreimage_isOpen ho).continuous_iff.2
    (continuous_iff_continuousAt.2 fun v => ?_)
  let w (v : NormalSphereBundle.ofVector I K ι ⁻¹' {s | IsNormalAt I K ι Φ s.1}) : 𝔼 (k + 1) :=
    normalCoord Φ ⟨v.1.1, v.2⟩
  have hw : Continuous w := (continuous_normalCoord Φ).comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have hw0 : ∀ v, w v ≠ 0 := fun v => (map_ne_zero_iff _ (LinearEquiv.injective _)).2 v.1.2
  refine ((contMDiffAt_sphereRetraction (hw0 v)).continuousAt.comp (f := w) hw.continuousAt).congr
    (.of_forall fun v => ?_)
  have h : IsNormalAt I K ι Φ v.1.1.1 := v.2
  have h1 : h.normalEquiv (w v) = v.1.1.2 := h.normalEquiv.apply_symm_apply _
  have h2 : SameRay ℝ v.1.1.2
      (h.normalEquiv (Schoenflies.sphereRetraction k (w v) : 𝔼 (k + 1))) := by
    rw [Schoenflies.coe_sphereRetraction (hw0 v), map_smul, h1]
    exact SameRay.sameRay_pos_smul_right _ (inv_pos.2 (norm_pos_iff.2 (hw0 v)))
  exact ((Equiv.symm_apply_eq _).2 ((ray_eq_iff _ _).2 h2)).symm

/-- **The normal sphere bundle** is the product of the submanifold and a sphere, where there are
coordinates around the submanifold. -/
def rayHomeomorph (Φ : Y × 𝔼 (k + 1) → X) : {z // IsNormalAt I K ι Φ z} × 𝕊 k ≃ₜ
    {s : NormalSphereBundle I K ι // IsNormalAt I K ι Φ s.1} where
  toFun p := ⟨normalRay p.1.2 p.2, p.1.2⟩
  invFun s := (⟨s.1.1, s.2⟩, rayVector Φ s)
  left_inv p := Prod.ext rfl (Equiv.ofBijective_symm_apply_apply _ _ _)
  right_inv s := Subtype.ext (Sigma.ext rfl (heq_of_eq
    ((Equiv.ofBijective _ (bijective_rayOfNeZero s.2.normalEquiv)).apply_symm_apply s.1.2)))
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_coinduced_rng
      (f := NormalSphereBundle.ofVector I K ι)).comp (Continuous.subtype_mk
        ((continuous_normalVector Φ).comp (continuous_id.prodMap continuous_subtype_val))
          fun p => ?_)) _
    exact (map_ne_zero_iff _ p.1.2.normalDir_injective).2 (ne_zero_of_mem_unit_sphere p.2)
  continuous_invFun := ((continuous_fst_normalSphereBundle.comp
    continuous_subtype_val).subtype_mk _).prodMk (continuous_rayVector Φ)

/-- The rays of the unit vectors form an open part of the normal sphere bundle. -/
theorem isOpenEmbedding_normalRay (Φ : Y × 𝔼 (k + 1) → X) : IsOpenEmbedding
    fun p : {z // IsNormalAt I K ι Φ z} × 𝕊 k => normalRay p.1.2 p.2 :=
  ((isOpen_isNormalAt Φ).preimage continuous_fst_normalSphereBundle).isOpenEmbedding_subtypeVal.comp
    (rayHomeomorph Φ).isOpenEmbedding

end Manifold.RealBlowUp

end
