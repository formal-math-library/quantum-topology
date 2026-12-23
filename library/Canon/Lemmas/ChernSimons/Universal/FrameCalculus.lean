/-
The polar normalisation of frames and the form it defines.
-/
import Canon.Lemmas.ChernSimons.Universal.InvSqrt
import Canon.Lemmas.ChernSimons.Universal.Space
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The calculus of frames

The polar normalisation is smooth on the frames, has Gram operator one, commutes with unitary
maps of the source and with isometries of the Hilbert space.  So the form of a projection is
read on isometric frames as `p (F^* dF)`, it is equivariant and it is vertical.

## Main results

* `ChernSimons.Universal.contDiffOn_normalise`, `ChernSimons.Universal.gram_normalise`,
  `ChernSimons.Universal.normalise_comp_unitary`, `ChernSimons.Universal.normalise_isometry_comp`.
* `ChernSimons.Universal.frameForm_mfderiv`, `ChernSimons.Universal.frameForm_mfderiv_of_gram_eq_one`.
* `ChernSimons.Universal.frameForm_comp_unitary`, `ChernSimons.Universal.frameForm_vertical`,
  `ChernSimons.Universal.contDiffOn_frameForm`.
-/

open ContinuousLinearMap
open scoped Manifold ContDiff Topology

noncomputable section

namespace ChernSimons.Universal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {K' : Type} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

variable (V K) in
/-- The adjoint, as a real linear map. -/
def adjointCLM : (V →L[ℂ] K) →L[ℝ] (K →L[ℂ] V) :=
  { toFun := fun F => adjoint F
    map_add' := fun F G => map_add _ F G
    map_smul' := fun c F => by
      rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
      rfl
    cont := (adjoint (𝕜 := ℂ) (E := V) (F := K)).continuous }

variable (V K) in
/-- The pairing `(F, G) ↦ F^* G`, as a real bilinear map. -/
def adjointComp : (V →L[ℂ] K) →L[ℝ] (V →L[ℂ] K) →L[ℝ] (V →L[ℂ] V) :=
  ((ContinuousLinearMap.compL ℂ V K V).bilinearRestrictScalars ℝ).comp (adjointCLM V K)

theorem adjointComp_apply (F G : V →L[ℂ] K) : adjointComp V K F G = adjoint F ∘L G := rfl

/-- The Gram operator is self-adjoint. -/
theorem isSelfAdjoint_gram (F : V →L[ℂ] K) : IsSelfAdjoint (gram F) := by
  rw [IsSelfAdjoint, star_eq_adjoint, gram, adjoint_comp, adjoint_adjoint]

theorem gram_nonneg (F : V →L[ℂ] K) : 0 ≤ gram F :=
  (nonneg_iff_isPositive _).2 (isPositive_adjoint_comp_self F)

theorem isStrictlyPositive_gram {F : V →L[ℂ] K} (hF : F ∈ frames V K) :
    IsStrictlyPositive (gram F) :=
  IsUnit.isStrictlyPositive hF (gram_nonneg F)

/-- The Gram operator is smooth. -/
theorem contDiff_gram : ContDiff ℝ ∞ (gram : (V →L[ℂ] K) → V →L[ℂ] V) :=
  ((adjointComp V K).contDiff.clm_apply contDiff_id : ContDiff ℝ ∞
    fun F : V →L[ℂ] K => adjointComp V K F F)

/-- The Gram operator of `F` after an operator. -/
theorem gram_comp (F : V →L[ℂ] K) (u : V →L[ℂ] V) : gram (F ∘L u) = star u * gram F * u := by
  rw [gram, adjoint_comp, star_eq_adjoint]
  rfl

/-- The Gram operator is unchanged by an isometry of the Hilbert space. -/
theorem gram_isometry_comp (j : K →L[ℂ] K') (hj : adjoint j ∘L j = 1) (F : V →L[ℂ] K) :
    gram (j ∘L F) = gram F := by
  rw [gram, adjoint_comp, gram, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (adjoint j), hj, one_def, id_comp]

/-- The frames after an invertible operator. -/
theorem comp_mem_frames {F : V →L[ℂ] K} (hF : F ∈ frames V K) {u : V →L[ℂ] V} (hu : IsUnit u) :
    F ∘L u ∈ frames V K := by
  show IsUnit (gram (F ∘L u))
  rw [gram_comp]
  exact ((IsUnit.star hu).mul hF).mul hu

theorem isometric_mem_frames {F : V →L[ℂ] K} (hF : gram F = 1) : F ∈ frames V K :=
  show IsUnit (gram F) from hF ▸ isUnit_one

set_option backward.isDefEq.respectTransparency false in
/-- The polar normalisation is smooth at a frame. -/
theorem contDiffAt_normalise {F : V →L[ℂ] K} (hF : F ∈ frames V K) :
    ContDiffAt ℝ ∞ (normalise : (V →L[ℂ] K) → V →L[ℂ] K) F := by
  let A := V →L[ℂ] V
  obtain ⟨P, hP⟩ := (selfAdjoint.submodule ℝ A).exists_isCompl
  let π : A →L[ℝ] selfAdjoint.submodule ℝ A :=
    ((selfAdjoint.submodule ℝ A).projectionOnto P hP).toContinuousLinearMap
  have hπ : ∀ F' : V →L[ℂ] K, ((π (gram F') : selfAdjoint.submodule ℝ A) : A) = gram F' :=
    fun F' => congrArg Subtype.val
      (Submodule.projectionOnto_apply_left hP ⟨gram F', isSelfAdjoint_gram F'⟩)
  have hpos : IsStrictlyPositive ((π (gram F) : selfAdjoint.submodule ℝ A) : A) := by
    rw [hπ]
    exact isStrictlyPositive_gram hF
  have hsq : ContDiffAt ℝ ∞ (fun F' : V →L[ℂ] K => CFC.sqrt (gram F')) F := by
    have hin : ContDiff ℝ ∞ fun F' : V →L[ℂ] K => π (gram F') :=
      contDiff_gram.continuousLinearMap_comp π
    refine ((contDiffAt_sqrt hpos).comp F (f := fun F' => π (gram F'))
      hin.contDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun F' => ?_)
    show CFC.sqrt (gram F') = CFC.sqrt ((π (gram F') : selfAdjoint.submodule ℝ A) : A)
    rw [hπ]
  obtain ⟨u, hu⟩ := (isStrictlyPositive_gram hF).sqrt.isUnit
  have hri : ContDiffAt ℝ ∞ (Ring.inverse : A → A) (CFC.sqrt (gram F)) :=
    hu ▸ contDiffAt_ringInverse ℝ u
  have hinv : ContDiffAt ℝ ∞ (fun F' : V →L[ℂ] K => Ring.inverse (CFC.sqrt (gram F'))) F :=
    hri.comp (f := fun F' : V →L[ℂ] K => CFC.sqrt (gram F')) F hsq
  exact (((ContinuousLinearMap.compL ℂ V V K).bilinearRestrictScalars ℝ).contDiff.contDiffAt.comp F
    contDiffAt_id).clm_apply hinv

theorem contDiffOn_normalise :
    ContDiffOn ℝ ∞ (normalise : (V →L[ℂ] K) → V →L[ℂ] K) (frames V K) := fun _ hF =>
  (contDiffAt_normalise hF).contDiffWithinAt

/-- The normalised frame is isometric. -/
theorem gram_normalise {F : V →L[ℂ] K} (hF : F ∈ frames V K) : gram (normalise F) = 1 := by
  obtain ⟨u, hu⟩ := (isStrictlyPositive_gram hF).sqrt.isUnit
  have hsa : IsSelfAdjoint (↑u : V →L[ℂ] V) := hu ▸ (CFC.sqrt_nonneg _).isSelfAdjoint
  have hi : star (↑u⁻¹ : V →L[ℂ] V) = ↑u⁻¹ := by
    have h := congrArg star (u.mul_inv)
    rw [star_mul, hsa.star_eq, star_one] at h
    exact (Units.eq_inv_of_mul_eq_one_right h)
  rw [normalise, gram_comp, ← hu, Ring.inverse_unit, hi, ← CFC.sqrt_mul_sqrt_self _
    (gram_nonneg F), ← hu]
  simp

theorem normalise_mem_frames {F : V →L[ℂ] K} (hF : F ∈ frames V K) : normalise F ∈ frames V K :=
  isometric_mem_frames (gram_normalise hF)

/-- An isometric frame is its own normalisation. -/
theorem normalise_of_gram_eq_one {F : V →L[ℂ] K} (hF : gram F = 1) : normalise F = F := by
  rw [normalise, hF, CFC.sqrt_one, Ring.inverse_one, one_def, comp_id]

/-- The normalisation commutes with unitary maps of the source. -/
theorem normalise_comp_unitary (F : V →L[ℂ] K) (hF : F ∈ frames V K) {u : V →L[ℂ] V}
    (hu : u ∈ unitary (V →L[ℂ] V)) : normalise (F ∘L u) = normalise F ∘L u := by
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 hu
  obtain ⟨s, hs⟩ := (isStrictlyPositive_gram hF).sqrt.isUnit
  have hsqrt : CFC.sqrt (gram (F ∘L u)) = star u * CFC.sqrt (gram F) * u := by
    refine CFC.sqrt_unique ?_ (star_left_conjugate_nonneg (CFC.sqrt_nonneg _) u)
    rw [gram_comp]
    calc star u * CFC.sqrt (gram F) * u * (star u * CFC.sqrt (gram F) * u)
        = star u * CFC.sqrt (gram F) * (u * star u) * CFC.sqrt (gram F) * u := by
          simp only [mul_assoc]
      _ = star u * gram F * u := by
          rw [h2, mul_one, mul_assoc (star u), CFC.sqrt_mul_sqrt_self _ (gram_nonneg F)]
  let w : (V →L[ℂ] V)ˣ := ⟨star u * ↑s * u, star u * ↑s⁻¹ * u, by
    calc star u * ↑s * u * (star u * ↑s⁻¹ * u) = star u * (↑s * (u * star u) * ↑s⁻¹) * u := by
          simp only [mul_assoc]
      _ = 1 := by simp [h2, h1], by
    calc star u * ↑s⁻¹ * u * (star u * ↑s * u) = star u * (↑s⁻¹ * (u * star u) * ↑s) * u := by
          simp only [mul_assoc]
      _ = 1 := by simp [h2, h1]⟩
  rw [normalise, normalise, hsqrt, ← hs, show star u * ↑s * u = (w : V →L[ℂ] V) from rfl,
    Ring.inverse_unit, Ring.inverse_unit]
  show (F ∘L u) ∘L (star u * (↑s⁻¹ : V →L[ℂ] V) * u) = (F ∘L (↑s⁻¹ : V →L[ℂ] V)) ∘L u
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    show u ∘L (star u * (↑s⁻¹ : V →L[ℂ] V) * u) = u * (star u * ↑s⁻¹ * u) from rfl,
    ← mul_assoc, ← mul_assoc, h2, one_mul]
  rfl

/-- The normalisation commutes with isometries of the Hilbert space. -/
theorem normalise_isometry_comp (j : K →L[ℂ] K') (hj : adjoint j ∘L j = 1) (F : V →L[ℂ] K) :
    normalise (j ∘L F) = j ∘L normalise F := by
  rw [normalise, normalise, gram_isometry_comp j hj, ContinuousLinearMap.comp_assoc]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : (V →L[ℂ] V) →L[ℝ] E)

/-- The form is smooth in the frame and the vector. -/
theorem contDiffOn_frameForm :
    ContDiffOn ℝ ∞ (fun z : (V →L[ℂ] K) × (V →L[ℂ] K) => frameForm p z.1 z.2)
      {z | z.1 ∈ frames V K} := by
  intro z hz
  refine (p.contDiff.contDiffAt.comp z (ContDiffAt.clm_apply
    (((adjointComp V K).contDiff.contDiffAt.comp z
      ((contDiffAt_normalise hz).comp z contDiffAt_fst))) ?_)).contDiffWithinAt
  exact (((contDiffAt_normalise hz).fderiv_right (m := ∞) le_rfl).comp z contDiffAt_fst).clm_apply
    contDiffAt_snd

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The form pulled back by a map is read on the normalised map. -/
theorem frameForm_mfderiv {f : M → V →L[ℂ] K} {m : M} (hf : f m ∈ frames V K)
    (hd : MDifferentiableAt IM 𝓘(ℝ, V →L[ℂ] K) f m) (v : TangentSpace IM m) :
    frameForm p (f m) (mfderiv IM 𝓘(ℝ, V →L[ℂ] K) f m v) =
      p (adjoint (normalise (f m)) ∘L
        mfderiv IM 𝓘(ℝ, V →L[ℂ] K) (fun x => normalise (f x)) m v) := by
  have hn : DifferentiableAt ℝ (normalise : (V →L[ℂ] K) → V →L[ℂ] K) (f m) :=
    (contDiffAt_normalise hf).differentiableAt (by simp)
  have h := (hn.hasFDerivAt.hasMFDerivAt.comp m hd.hasMFDerivAt).mfderiv
  rw [show (fun x => normalise (f x)) = normalise ∘ f from rfl, h]
  rfl

/-- On isometric frames the form is `p (F^* dF)`. -/
theorem frameForm_mfderiv_of_gram_eq_one {f : M → V →L[ℂ] K} (hf : ∀ x, gram (f x) = 1) {m : M}
    (hd : MDifferentiableAt IM 𝓘(ℝ, V →L[ℂ] K) f m) (v : TangentSpace IM m) :
    frameForm p (f m) (mfderiv IM 𝓘(ℝ, V →L[ℂ] K) f m v) =
      p (adjoint (f m) ∘L mfderiv IM 𝓘(ℝ, V →L[ℂ] K) f m v) := by
  rw [frameForm_mfderiv p (isometric_mem_frames (hf m)) hd v,
    show (fun x => normalise (f x)) = f from funext fun x => normalise_of_gram_eq_one (hf x),
    normalise_of_gram_eq_one (hf m)]

/-- The derivative of the normalisation commutes with unitary maps of the source. -/
theorem fderiv_normalise_comp_unitary {F : V →L[ℂ] K} (hF : F ∈ frames V K) {u : V →L[ℂ] V}
    (hu : u ∈ unitary (V →L[ℂ] V)) (v : V →L[ℂ] K) :
    fderiv ℝ normalise (F ∘L u) (v ∘L u) = fderiv ℝ normalise F v ∘L u := by
  let R : (V →L[ℂ] K) →L[ℝ] (V →L[ℂ] K) :=
    ((ContinuousLinearMap.compL ℂ V V K).flip u).restrictScalars ℝ
  have h1 : HasFDerivAt (normalise ∘ R) ((fderiv ℝ normalise (R F)).comp R) F :=
    (((contDiffAt_normalise (comp_mem_frames hF (Unitary.isUnit_coe (U := ⟨u, hu⟩)))
      ).differentiableAt (by simp)).hasFDerivAt).comp F R.hasFDerivAt
  have h2 : HasFDerivAt (R ∘ normalise) (R.comp (fderiv ℝ normalise F)) F :=
    R.hasFDerivAt.comp F ((contDiffAt_normalise hF).differentiableAt (by simp)).hasFDerivAt
  have he : (normalise ∘ R) =ᶠ[𝓝 F] R ∘ normalise := by
    filter_upwards [(frames V K).isOpen.mem_nhds hF] with F' hF'
    exact normalise_comp_unitary F' hF' hu
  exact congr($(h1.unique (h2.congr_of_eventuallyEq he)) v)

/-- The form transforms by conjugation under unitary maps of the source. -/
theorem frameForm_comp_unitary {F : V →L[ℂ] K} (hF : F ∈ frames V K) {u : V →L[ℂ] V}
    (hu : u ∈ unitary (V →L[ℂ] V)) (v : V →L[ℂ] K) :
    frameForm p (F ∘L u) (v ∘L u) =
      p (star u * (adjoint (normalise F) ∘L fderiv ℝ normalise F v) * u) := by
  rw [frameForm, fderiv_normalise_comp_unitary hF hu, normalise_comp_unitary F hF hu,
    adjoint_comp, star_eq_adjoint]
  rfl

section Group

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (R : FrameRep I G)

/-- The values of a framing representation are unitary. -/
theorem FrameRep.rep_mem_unitary (g : G) :
    R.rep g ∈ unitary (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) :=
  Unitary.mem_iff.2 ⟨R.star_mul_self g, by
    have h : R.rep g * R.rep g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [left_inv_eq_right_inv (R.star_mul_self g) h, h]⟩

/-- The differential takes skew-adjoint values. -/
theorem FrameRep.star_deriv (ξ : GroupLieAlgebra I G) : star (R.deriv ξ) = -R.deriv ξ := by
  let V' := EuclideanSpace ℂ (Fin R.n)
  let B := adjointComp V' V'
  have hb : HasFDerivAt (fun a : V' →L[ℂ] V' => B a a)
      (B (R.rep 1) + B.flip (R.rep 1)) (R.rep 1) :=
    ((B.hasFDerivAt).clm_apply (hasFDerivAt_id (R.rep 1))).congr_fderiv
      (ContinuousLinearMap.ext fun a => rfl)
  have h1 := hb.hasMFDerivAt.comp (1 : G) R.hasMFDerivAt_rep
  have h2 : (fun a : V' →L[ℂ] V' => B a a) ∘ R.rep = fun _ => (1 : V' →L[ℂ] V') :=
    funext fun g => R.star_mul_self g
  rw [h2] at h1
  have h4 : B (R.rep 1) (R.deriv ξ) + B (R.deriv ξ) (R.rep 1) = 0 :=
    congr($(h1.mfderiv.symm.trans mfderiv_const) ξ)
  rw [map_one, adjointComp_apply, adjointComp_apply, ← star_eq_adjoint, star_one, one_def,
    id_comp, comp_id, ← star_eq_adjoint] at h4
  exact eq_neg_of_add_eq_zero_right h4

/-- The form is equivariant under a framing representation. -/
theorem frameForm_comp_rep {F : EuclideanSpace ℂ (Fin R.n) →L[ℂ] K}
    (hF : F ∈ frames (EuclideanSpace ℂ (Fin R.n)) K) (g : G)
    (v : EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :
    frameForm R.proj (F ∘L R.rep g) (v ∘L R.rep g) =
      LieGroup.adjoint I G g⁻¹ (@id E (frameForm R.proj F v)) := by
  rw [frameForm_comp_unitary _ hF (R.rep_mem_unitary g), R.star_rep]
  refine Eq.trans ?_ (R.proj_conj g⁻¹ _)
  rw [inv_inv]

/-- The form sends the velocity of the action to its element of the Lie algebra. -/
theorem frameForm_vertical {F : EuclideanSpace ℂ (Fin R.n) →L[ℂ] K}
    (hF : F ∈ frames (EuclideanSpace ℂ (Fin R.n)) K) (ξ : GroupLieAlgebra I G) :
    frameForm R.proj F (F ∘L R.deriv ξ) = ξ := by
  let V' := EuclideanSpace ℂ (Fin R.n)
  let L : (V' →L[ℂ] K) → ((V' →L[ℂ] V') →L[ℝ] (V' →L[ℂ] K)) := fun F' =>
    (ContinuousLinearMap.compL ℂ V' V' K F').restrictScalars ℝ
  have hd : MDifferentiableAt I 𝓘(ℝ, V' →L[ℂ] K) (fun g => L F (R.rep g)) 1 :=
    ((L F).hasFDerivAt.hasMFDerivAt.comp (1 : G) R.hasMFDerivAt_rep).mdifferentiableAt
  have h1 : F ∘L R.rep 1 = F := by rw [map_one, one_def, comp_id]
  have h := frameForm_mfderiv (IM := I) R.proj (f := fun g => L F (R.rep g)) (m := (1 : G))
    (show F ∘L R.rep 1 ∈ frames V' K by rwa [h1]) hd ξ
  have hv : mfderiv I 𝓘(ℝ, V' →L[ℂ] K) (fun g => L F (R.rep g)) 1 ξ = F ∘L R.deriv ξ :=
    congr($(((L F).hasFDerivAt.hasMFDerivAt.comp (1 : G) R.hasMFDerivAt_rep).mfderiv) ξ)
  have he : (fun g => normalise (L F (R.rep g))) = fun g => L (normalise F) (R.rep g) :=
    funext fun g => normalise_comp_unitary F hF (R.rep_mem_unitary g)
  have hv' : mfderiv I 𝓘(ℝ, V' →L[ℂ] K) (fun g => normalise (L F (R.rep g))) 1 ξ =
      normalise F ∘L R.deriv ξ := by
    rw [he]
    exact congr($(((L (normalise F)).hasFDerivAt.hasMFDerivAt.comp (1 : G)
      R.hasMFDerivAt_rep).mfderiv) ξ)
  rw [hv, hv'] at h
  change frameForm R.proj (F ∘L R.rep 1) (F ∘L R.deriv ξ) =
    R.proj (adjoint (normalise (F ∘L R.rep 1)) ∘L (normalise F ∘L R.deriv ξ)) at h
  rw [h1] at h
  rw [h, ← ContinuousLinearMap.comp_assoc, show adjoint (normalise F) ∘L normalise F = 1 from
    gram_normalise hF, one_def, id_comp, R.proj_deriv]

end Group

end ChernSimons.Universal
