/-
The sign of the disc on the toric brane.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign
import Canon.Lemmas.Manifold.ModelSpace
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Boundary
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Operator
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Tame

/-!
# The sign of the disc on the toric brane

For the almost complex structure with the parameter `c ≥ 0` the disc has the sign of `1 - c`.

## Main results

* `SkeinCount.ToricDisc.isNormalEquation_normalOperator`: the normal operators of the disc.
* `SkeinCount.ToricDisc.hasIndexSign_disc`: the orientation of its index.
* `SkeinCount.ToricDisc.hasSign_disc`: the sign for `c ≠ 1`.
* `SkeinCount.ToricDisc.not_hasSign_disc`: there is none for `c = 1`.
-/

open Metric Set Filter SkeinsOnBranes Canon.Models.CayleyDisc SingularInstanton Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace SkeinCount.ToricDisc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fields along a map to a vector space are smooth when they are smooth as functions. -/
theorem isSmoothAlong_iff {u : Surface → F} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, F) ∞ u) {w : Surface → F} :
    IsSmoothAlong u w ↔ ContMDiff (𝓡∂ 2) 𝓘(ℝ, F) ∞ w := by
  rw [IsSmoothAlong, ← contMDiffOn_univ, contMDiffOn_tangent_iff, contMDiffOn_univ,
    contMDiffOn_univ, and_iff_right hu]

/-- The quarter turn of the plane in coordinates. -/
theorem turn_eq (v : EuclideanSpace ℝ (Fin 2)) : turn v = !₂[v 1, -v 0] := by
  ext k
  fin_cases k <;> simp [turn]

/-! ### The normal operator -/

/-- On a vector space all changes of coordinates are trivial. -/
theorem tangentCoordChange_vectorSpace (x y z : F) :
    tangentCoordChange 𝓘(ℝ, F) x y z = ContinuousLinearMap.id ℝ F :=
  tangentBundleCore_coordChange_model_space x y z

/-- The part of the almost complex structure that depends on the point. -/
def coupling (c : ℝ) : ℂ × ℂ × ℂ →ₗ[ℝ] ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ where
  toFun w := structureMap c w.2.2 - structureMap c 0
  map_add' v w := by
    ext <;> simp [structureMap_apply]
    ring
  map_smul' r w := by
    ext <;> simp [structureMap_apply]
    ring

/-- The part of the structure that depends on the point, in coordinates. -/
theorem coupling_apply (c : ℝ) (w v : ℂ × ℂ × ℂ) :
    coupling c w v = (0, -(2 * c * Complex.I * w.2.2 * conj v.1), 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [coupling, structureMap_apply]

/-- In the chart the structure is a constant and a linear part. -/
theorem structureInChart_acs (c : ℝ) (x₀ : ℂ × ℂ × ℂ) :
    structureInChart (acs c) x₀ = fun y => structureMap c 0 + coupling c y := by
  funext y
  simp only [structureInChart, tangentCoordChange_vectorSpace]
  show structureMap c y.2.2 = structureMap c 0 + (structureMap c y.2.2 - structureMap c 0)
  rw [add_sub_cancel]

/-- The derivative of the structure in the chart is its linear part. -/
theorem fderiv_structureInChart (c : ℝ) (x₀ y w : ℂ × ℂ × ℂ) :
    fderiv ℝ (structureInChart (acs c) x₀) y w = coupling c w := by
  rw [structureInChart_acs, fderiv_const_add]
  exact congrArg (fun L => L w) (coupling c).toContinuousLinearMap.hasFDerivAt.fderiv

/-- The derivative of the disc. -/
theorem curveDeriv_disc (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := ℂ × ℂ × ℂ) disc p v = (velocity p v, 0, 0) :=
  mfderiv_disc p v

/-- Derivatives of fields along the disc are usual derivatives. -/
theorem alongDeriv_disc (w : Surface → ℂ × ℂ × ℂ) (p : Surface) :
    alongDeriv disc w p = fieldDeriv w p := by
  have h : (fun q => tangentCoordChange 𝓘(ℝ, ℂ × ℂ × ℂ) (disc q) (disc p) (disc q) (w q)) = w :=
    funext fun q => by rw [tangentCoordChange_vectorSpace]; rfl
  rw [alongDeriv, h]
  rfl

/-- The linearised equation of the disc. -/
theorem linearisedEquation_disc (c : ℝ) (w : Surface → ℂ × ℂ × ℂ) (p : Surface)
    (v : EuclideanSpace ℝ (Fin 2)) :
    linearisedEquation (acs c) disc w p v = fieldDeriv w p v +
      Complex.I • fieldDeriv w p (turn v) - (0, 2 * c * (w p).2.2 * conj (velocity p v), 0) := by
  have h : coupling c (w p) (curveDeriv (E := ℂ × ℂ × ℂ) disc p (turn v)) =
      -(0, 2 * c * (w p).2.2 * conj (velocity p v), 0) := by
    rw [coupling_apply, curveDeriv_disc, turn_eq, velocity_turned, map_mul, Complex.conj_I]
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    simp only [Prod.snd_neg, Prod.fst_neg, neg_inj]
    linear_combination -(2 * c * (w p).2.2 * conj (velocity p v)) * Complex.I_mul_I
  have h1 : structureMap c 0 (fieldDeriv w p (turn v)) = Complex.I • fieldDeriv w p (turn v) := by
    rw [structureMap_apply]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp
  rw [sub_eq_add_neg, ← h, ← h1, ← fderiv_structureInChart c (disc p) (disc p), linearisedEquation,
    alongDeriv_disc]
  rfl

/-- The rotation is constant along the disc, so it commutes with the derivative. -/
theorem fieldDeriv_rotation {w : Surface → ℂ × ℂ × ℂ} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ w)
    (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    fieldDeriv (fun q => rotation q (w q)) p v = rotation p (fieldDeriv w p v) := by
  have h := mfderiv_comp p (g := rotation p) (f := w)
    (rotation p).differentiableAt.mdifferentiableAt (hw.mdifferentiable (by simp) p)
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact DFunLike.congr_fun h v

/-- The normal operator of the disc and its deformation. -/
theorem isNormalEquation_normalOperator (c r : ℝ) :
    IsNormalEquation (c * (1 - r)) (normalOperator (acs c) disc rotation r) := by
  intro w hw p v
  have h : normalOperator (acs c) disc rotation r w p v =
      -rotation p ((1 - r / 2) • rotation p (linearisedEquation (acs c) disc w p v) +
        (r / 2) • linearisedEquation (acs c) disc (fun q => rotation q (w q)) p v) := rfl
  rw [h, linearisedEquation_disc, linearisedEquation_disc, fieldDeriv_rotation hw,
    fieldDeriv_rotation hw, turn_eq]
  generalize hA : fieldDeriv w p v = A
  generalize hB : fieldDeriv w p !₂[v 1, -v 0] = B
  simp only [rotation_apply]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · simp only [Prod.snd_neg, Prod.fst_neg, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      Prod.snd_sub, Prod.fst_sub, Complex.real_smul, smul_eq_mul]
    push_cast
    linear_combination (-((1 - r / 2) * (A.2.1 + Complex.I * B.2.1 -
      2 * c * (w p).2.2 * conj (velocity p v)) + r / 2 * (A.2.1 + Complex.I * B.2.1 +
      2 * c * (w p).2.2 * conj (velocity p v)))) * Complex.I_mul_I
  · simp only [Prod.snd_neg, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, sub_zero,
      Complex.real_smul, smul_eq_mul]
    push_cast
    linear_combination (-(A.2.2 + Complex.I * B.2.2)) * Complex.I_mul_I

/-! ### The spaces -/

/-- Along the disc the structure is multiplication by `i`. -/
theorem structureAt_disc (c : ℝ) (p : Surface) (v : ℂ × ℂ × ℂ) :
    structureAt (acs c) (disc p) v = Complex.I • v := by
  have h : structureAt (acs c) (disc p) v = structureMap c 0 v := rfl
  rw [h, structureMap_apply]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  simp

/-- The square of the rotation is `-1` on the normal planes. -/
theorem rotation_rotation (p : Surface) (v : ℂ × ℂ × ℂ) :
    rotation p (rotation p v) = (0, -v.2.1, -v.2.2) := by
  simp only [rotation_apply, neg_mul, ← mul_assoc, Complex.I_mul_I]
  simp [← mul_assoc]

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}

/-- The derivative of the brane, as a map of the threefold. -/
theorem threefoldDeriv_brane (x : U) : threefoldDeriv (brane U) x = braneDeriv x := rfl

/-- The normal fields of the disc with the boundary condition of the brane. -/
theorem normalSections_disc (hU : IsTube U) :
    normalSections disc (brane U) rotation = sections := by
  ext w
  have h1 : (∀ p, rotation p (rotation p (w p)) = -w p) ↔ ∀ p, (w p).1 = 0 :=
    forall_congr' fun p => by
      rw [rotation_rotation]
      exact ⟨fun h => by simpa using (congrArg Prod.fst h).symm,
        fun h => Prod.ext (by simp [h]) rfl⟩
  refine and_congr (isSmoothAlong_iff contMDiff_disc) (Iff.trans (and_congr_left fun _ => h1)
    (and_congr_right fun h0 => forall₂_congr fun p hp => ?_))
  constructor
  · rintro ⟨x, hx, v, hv⟩
    rw [hv, threefoldDeriv_brane, rotation_rotation]
    simpa using snd_braneDeriv hU hx v
  · intro h
    obtain ⟨x, hx, v, hv⟩ := exists_braneDeriv hU ((mem_boundary_iff p).1 hp) (w p).2.1
    refine ⟨x, hx, v, ?_⟩
    rw [threefoldDeriv_brane, hv, rotation_rotation]
    exact Prod.ext (by simpa using h0 p) (Prod.ext (neg_neg _).symm (h.trans (neg_neg _).symm))

/-- The antilinear forms with normal values that vanish near the boundary. -/
theorem normalForms_disc (c : ℝ) : normalForms (acs c) disc rotation = forms := by
  ext f
  refine Iff.trans (and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun p v => ?_)
    mem_forms_iff.symm
  rw [rotation_rotation, structureAt_disc, turn_eq]
  refine and_congr_left fun _ => ⟨fun h => by simpa using (congrArg Prod.fst h).symm,
    fun h => Prod.ext (by simp [h]) rfl⟩

/-! ### Rotation and frames -/

/-- The rotation of the normal planes is a normal rotation. -/
theorem isNormalRotation_rotation (c : ℝ) : IsNormalRotation (acs c) disc rotation := by
  refine ⟨fun w hw => ?_, fun p e => ⟨?_, ?_, ?_⟩⟩
  · rw [isSmoothAlong_iff contMDiff_disc] at hw ⊢
    exact (rotation Disc.middle).contDiff.contMDiff.comp hw
  · constructor
    · intro h
      refine ⟨vectorOf p e.1, ?_⟩
      rw [curveDeriv_disc, velocity_vectorOf]
      have h1 : Complex.I * e.2.1 = 0 := congrArg (fun v : ℂ × ℂ × ℂ => v.2.1) h
      have h2 : -Complex.I * e.2.2 = 0 := congrArg (fun v : ℂ × ℂ × ℂ => v.2.2) h
      simp only [neg_mul, neg_eq_zero, mul_eq_zero, Complex.I_ne_zero, false_or] at h1 h2
      exact Prod.ext rfl (Prod.ext h1.symm h2.symm)
    · rintro ⟨v, rfl⟩
      rw [curveDeriv_disc, rotation_apply]
      simp
  · rw [rotation_rotation, rotation_apply]
    simp
  · rw [structureAt_disc, structureAt_disc, rotation_apply, rotation_apply]
    refine Prod.ext (by simp) (Prod.ext rfl ?_)
    simp

/-- The direction of the boundary of the disc is the positive direction of the circle. -/
theorem curveDeriv_disc_boundary {p : Surface} (hp : ‖val p‖ = 1) :
    ∃ r > 0, curveDeriv (E := ℂ × ℂ × ℂ) disc p (EuclideanSpace.single 1 r) =
      (Complex.I * val p, 0, 0) := by
  obtain ⟨a, ha, h⟩ := exists_velocity_eq hp
  refine ⟨a⁻¹, inv_pos.2 ha, ?_⟩
  rw [curveDeriv_disc, h, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

variable {o : Orientation (𝓡 3) U} {f : C((𝓡∂ 2).boundary Surface, OrientedFrameBundle o)}

/-- The rotation is adapted to the frames that end with the vertical and the radial direction. -/
theorem isAdapted_rotation (c : ℝ)
    (h1 : ∀ p, frameVector (brane U) (f p) 1 = ((0, 1, conj (val p.1)) : ℂ × ℂ × ℂ))
    (h2 : ∀ p, frameVector (brane U) (f p) 2 =
      ((0, Complex.I, -Complex.I * conj (val p.1)) : ℂ × ℂ × ℂ)) :
    IsAdapted (acs c) disc (brane U) rotation f := by
  refine ⟨fun p hp => absurd hp (not_disjoint_boundary p), fun p => ?_, fun _ => (0, 2, 0), ?_,
    fun p => ⟨?_, ?_⟩, fun p => ?_⟩
  · rw [h1, h2, rotation_rotation, rotation_apply]
    simp
  · exact (isSmoothAlong_iff contMDiff_disc).2 contMDiff_const
  · simp
  · rw [structureAt_disc, rotation_apply]
    simp
  · rw [h1, h2, structureAt_disc, rotation_rotation]
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · simp
      norm_num
    · simp [← mul_assoc]

/-! ### The tame structures -/

/-- Along the disc the tame structure is the same. -/
theorem structureAt_tamed (c : ℝ) (p : Surface) :
    structureAt (tamed c) (disc p) = structureAt (acs c) (disc p) :=
  congrArg (structureMap c) (by simp [damp, disc])

/-- To first order along the disc the tame structure is the same. -/
theorem linearisedEquation_tamed (c : ℝ) :
    linearisedEquation (tamed c) disc = linearisedEquation (acs c) disc := by
  funext w p
  have h1 : structureInChart (tamed c) (disc p) =
      fun y => structureMap c 0 + coupling c (0, 0, damp c y.2.2) := by
    funext y
    simp only [structureInChart, tangentCoordChange_vectorSpace]
    exact (add_sub_cancel (structureMap c 0) (structureMap c (damp c y.2.2))).symm
  have h2 := HasFDerivAt.comp (disc p) (hasFDerivAt_damp c)
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))).hasFDerivAt
  have h3 : fderiv ℝ (structureInChart (tamed c) (disc p)) (disc p) (w p) = coupling c (w p) := by
    rw [h1, fderiv_const_add]
    exact congrArg (fun L => L (w p))
      ((coupling c).toContinuousLinearMap.hasFDerivAt.comp (disc p)
        ((hasFDerivAt_const 0 _).prodMk ((hasFDerivAt_const 0 _).prodMk h2))).fderiv
  rw [linearisedEquation, linearisedEquation, structureAt_tamed]
  exact congrArg (fun L : ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ => _ + L.comp _)
    (h3.trans (fderiv_structureInChart c (disc p) (disc p) (w p)).symm)

/-- The normal operators of the disc are the same. -/
theorem normalOperator_tamed (c : ℝ) (I : Surface → ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ) :
    normalOperator (tamed c) disc I = normalOperator (acs c) disc I := by
  funext r w p
  rw [normalOperator, normalOperator, linearisedEquation_tamed]

/-- The right-hand sides of the normal equation are the same. -/
theorem normalForms_tamed (c : ℝ) (I : Surface → ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ) :
    normalForms (tamed c) disc I = normalForms (acs c) disc I := by
  simp only [normalForms, structureAt_tamed]

/-! ### The parameter `c = 1` -/

/-- The solution of the linearised equation for `c = 1`. -/
def kernelField : Surface → ℂ × ℂ × ℂ := onDisc (fun z => conj z) fun _ => 1

/-- The solution of the linearised equation for `c = 1` is smooth. -/
theorem contMDiff_kernelField : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ kernelField :=
  contMDiff_const.prodMk_space ((Complex.conjCLE.contDiff.contMDiff.comp
    Disc.contMDiff_val).prodMk_space contMDiff_const)

/-- The derivative of the normal part of a field. -/
theorem snd_fieldDeriv {w : Surface → ℂ × ℂ × ℂ} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ w)
    (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    (fieldDeriv w p v).2 = curveDeriv (E := ℂ × ℂ) (fun q => (w q).2) p v := by
  have h := mfderiv_comp p (g := ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)) (f := w)
    (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).differentiableAt.mdifferentiableAt
    (hw.mdifferentiable (by simp) p)
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact (DFunLike.congr_fun h v).symm

/-- A field with the normal part of the solution solves the equation up to tangent vectors. -/
theorem linearisedEquation_kernelField {w : Surface → ℂ × ℂ × ℂ}
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ w) (h : ∀ p, (w p).2 = (kernelField p).2) (p : Surface)
    (v : EuclideanSpace ℝ (Fin 2)) : (linearisedEquation (acs 1) disc w p v).2 = 0 := by
  have h1 : ∀ v, (fieldDeriv w p v).2 = (conj (velocity p v), 0) := fun v => by
    rw [snd_fieldDeriv hw, funext h, ← snd_fieldDeriv contMDiff_kernelField, kernelField,
      fieldDeriv_onDisc (W₁ := fun z => conj z) Complex.conjCLE.differentiableAt
        (differentiableAt_const _)]
    refine Prod.ext ?_ ?_
    · exact congrArg (fun L => L (velocity p v)) (Complex.conjCLE : ℂ →L[ℝ] ℂ).fderiv
    · simp
  have h2 : (w p).2.2 = 1 := congrArg Prod.snd (h p)
  rw [linearisedEquation_disc]
  refine Prod.ext ?_ ?_
  · show (fieldDeriv w p v).2.1 + Complex.I * (fieldDeriv w p (turn v)).2.1 - _ = (0 : ℂ)
    rw [h1, h1, h2, turn_eq, velocity_turned]
    simp
    linear_combination -conj (velocity p v) * Complex.I_mul_I
  · show (fieldDeriv w p v).2.2 + Complex.I * (fieldDeriv w p (turn v)).2.2 - 0 = (0 : ℂ)
    rw [h1, h1]
    simp

/-! ### The sign -/

variable {p₀ : OrientedFrameBundle o} [ConnectedSpace U] {s : SpinStructureB o p₀}

/-- The border `b` of the normal operator of the disc has the sign opposite to that by which it
differs from the border of the normal equations. -/
theorem hasIndexSign_disc (hU : IsTube U) {c : ℝ} (hc : 0 ≤ c)
    {b : Border (Surface → ℂ × ℂ × ℂ) (Surface → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ × ℂ)}
    {σ : ℤˣ} (hσ : relSign (normalOperator (acs c) disc rotation 0)
      (sections : Set (Surface → ℂ × ℂ × ℂ)) forms valueForms b border = -σ)
    (hf : IsBoundaryFrame (E := ℂ × ℂ × ℂ) disc (brane U) s f)
    (hA : IsAdapted (acs c) disc (brane U) rotation f) :
    Supplements.HasIndexSign (tamed c) disc (brane U) s
      (fun p => -(rotation p).comp (rotation p)) b σ := by
  refine ⟨isAlmostComplexStructure_tamed c,
    ⟨symplectic, isTamed_tamed c, isLagrangianEmbedding_brane hU⟩, inferInstance, fun p v => ?_,
    rotation, f, noBorder, fun p => (neg_neg _).symm, ?_, hf, ?_, ?_, ?_⟩
  · rw [structureAt_tamed, structureAt_disc, curveDeriv_disc, curveDeriv_disc, turn_eq,
      velocity_turned]
    simp
  · simpa only [IsNormalRotation, structureAt_tamed] using isNormalRotation_rotation c
  · simpa only [IsAdapted, structureAt_tamed] using hA
  · rw [normalOperator_tamed, normalForms_tamed, normalSections_disc hU, normalForms_disc]
    exact isComplexFraming_noBorder ((isNormalEquation_normalOperator c 1).isFraming_noBorder
      (by simp) (by simp))
  · rw [normalOperator_tamed, normalForms_tamed, normalSections_disc hU, normalForms_disc]
    have h := transportSign_equations hc (fun r _ => isNormalEquation_normalOperator c r) b noBorder
    rw [hσ, (isNormalEquation_normalOperator c 1).relSign_border (by simp) (by simp)] at h
    simp only [sub_self, mul_zero, sub_zero, sign_one, SignType.coe_one, mul_neg, mul_one,
      neg_neg] at h
    exact h

/-- The disc has the sign of `1 - c`. -/
theorem hasSign_disc (hU : IsTube U) {c : ℝ} (hc : 0 ≤ c) {σ : ℤˣ}
    (hσ : (σ : ℤ) = SignType.sign (1 - c))
    (hf : IsBoundaryFrame (E := ℂ × ℂ × ℂ) disc (brane U) s f)
    (hA : IsAdapted (acs c) disc (brane U) rotation f) : HasSign (tamed c) disc (brane U) s σ := by
  refine ⟨_, hasIndexSign_disc hU hc ?_ hf hA⟩
  have h := isNormalEquation_normalOperator c 0
  rw [sub_zero, mul_one] at h
  refine (relSign_comm h.isLinearMap).trans ((h.relSign_border hc ?_).trans (by rw [hσ]))
  rintro rfl
  simp at hσ

/-- For `c = 1` the disc is not cut out transversally. -/
theorem not_hasSign_disc (hU : IsTube U) (σ : ℤˣ) : ¬HasSign (tamed 1) disc (brane U) s σ := by
  rintro ⟨-, -, -, -, -, I, f, b, -, hI, -, -, -, ht⟩
  rw [normalOperator_tamed, normalForms_tamed] at ht
  obtain ⟨hl, N, r, g, -, -, -, -, -, hp⟩ := ht
  obtain ⟨⟨E, hE, hlin⟩, F, hF⟩ := hl 0 ⟨le_rfl, zero_le_one⟩
  have h0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hp.trans_ne σ.ne_zero))
  have h1 := isFraming_noBorder_iff.1 (isFraming_of_relSign_ne_zero h0).1 0 (hF ▸ F.zero_mem)
  have hs : ∀ w : Surface → ℂ × ℂ × ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ w →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ fun p => I p (w p) := fun w hw =>
    (isSmoothAlong_iff contMDiff_disc).1 (hI.1 w ((isSmoothAlong_iff contMDiff_disc).2 hw))
  set w : Surface → ℂ × ℂ × ℂ := fun p => -I p (I p (kernelField p)) with hw
  have hws : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ w := (hs _ (hs _ contMDiff_kernelField)).neg
  have hsnd : ∀ p (e : ℂ × ℂ × ℂ), I p e = 0 ↔ e.2 = 0 := fun p e => by
    rw [(hI.2 p e).1]
    constructor
    · rintro ⟨v, rfl⟩
      rw [curveDeriv_disc]
      rfl
    · intro h
      refine ⟨vectorOf p e.1, ?_⟩
      rw [curveDeriv_disc, velocity_vectorOf]
      exact Prod.ext rfl h.symm
  have hwk : ∀ p, (w p).2 = (kernelField p).2 := fun p => by
    have h2 : I p (w p - kernelField p) = 0 := by
      rw [map_sub, hw, map_neg, (hI.2 p _).2.1, neg_neg, sub_self]
    exact sub_eq_zero.1 ((hsnd p _).1 h2)
  have hw1 : w ∈ normalSections disc (brane U) I := by
    refine ⟨(isSmoothAlong_iff contMDiff_disc).2 hws, fun p => ?_, fun p hp => ?_⟩
    · show I p (I p (-I p (I p (kernelField p)))) = - -I p (I p (kernelField p))
      rw [map_neg, map_neg, (hI.2 p _).2.1]
    · have hp' : ‖val p‖ = 1 := (mem_boundary_iff p).1 hp
      obtain ⟨x, hx, v, hv⟩ := exists_braneDeriv hU hp' (conj (val p))
      refine ⟨x, hx, v, ?_⟩
      have h2 : val p * conj (val p) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp']
        norm_num
      rw [threefoldDeriv_brane, hv, h2, map_one]
      rfl
  have hw2 : normalOperator (acs 1) disc I 0 w = 0 := by
    funext p
    ext1 v
    have h2 : I p (linearisedEquation (acs 1) disc w p v) = 0 :=
      (hsnd p _).2 (linearisedEquation_kernelField hws hwk p v)
    show -I p ((1 - (0 : ℝ) / 2) • I p (linearisedEquation (acs 1) disc w p v) +
      ((0 : ℝ) / 2) • linearisedEquation (acs 1) disc (fun q => I q (w q)) p v) = 0
    rw [h2, smul_zero, zero_div, zero_smul, add_zero, map_zero, neg_zero]
  have h2 : w = 0 := h1.unique ⟨hw1, hw2⟩ ⟨hE ▸ E.zero_mem, hlin.map_zero⟩
  have h3 := hwk (ofPlane 0)
  rw [h2] at h3
  exact zero_ne_one (congrArg Prod.snd h3)

end SkeinCount.ToricDisc
