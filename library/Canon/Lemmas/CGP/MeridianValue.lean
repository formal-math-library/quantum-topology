/-
The value of a class on a positive loop around a point does not depend on the disc.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.CGP.PuncturedDisc
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Manifold.Orientation.Euclidean

/-!
# The value of a class on a positive loop around a point

A positive loop around a point `x` of a closed oriented surface runs once, in the positive sense,
along the boundary of a disc around `x` which meets a set `P` only at `x`.  Two such loops, given
by two discs, are freely homotopic in the complement of `P`: a small disc of the first, read in
the second, is an orientation-preserving map of the plane fixing the origin, so its boundary
winds once around the origin.  Hence every class of degree one of the complement of `P` takes
the same value on the two loops.

## Main results

* `CGP.evalLoop_eq_of_positive_loops`: the value of a class on a positive loop around a point
  does not depend on the disc.
-/

universe v

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB

noncomputable section

namespace CGP

section Transition

variable {S : ClosedOrientedManifold 2} {e e' : EuclideanSpace ℝ (Fin 2) → S.carrier}
  {k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- The change of discs preserves orientation at the centre.  Let `e` and `e'` be smooth maps of
the plane into an oriented surface, with the same value at the origin and preserving
orientation there, `e'` being injective, and let `k` be a map of the plane with `e' ∘ k = e`
near the origin.  Then `k` is differentiable at the origin, with a derivative of positive
determinant. -/
theorem transition_det_pos (hi' : Function.Injective e')
    (hes' : ContMDiff (𝓡 2) (𝓡 2) ∞ e')
    (heo' : (Manifold.Orientation.euclidean 2).PreservesAt S.orientation e' 0)
    (hes : ContMDiff (𝓡 2) (𝓡 2) ∞ e)
    (heo : (Manifold.Orientation.euclidean 2).PreservesAt S.orientation e 0)
    (h0 : e 0 = e' 0) (hk : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), e' (k v) = e v) :
    DifferentiableAt ℝ k 0 ∧
      0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        fun j => fderiv ℝ k 0 (EuclideanSpace.single j (1 : ℝ)) := by
  have hbij : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) e' 0) := by
    obtain ⟨B, hB, -⟩ := heo'
    have h1 : ⇑(mfderiv (𝓡 2) (𝓡 2) e' 0) = ⇑B := funext fun v => (hB v).symm
    rw [h1]
    exact B.bijective
  have hloc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e' 0 :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 2)) (Filter.Eventually.of_forall fun y => hes' y)
      hbij
  have hLd : MDifferentiableAt (𝓡 2) (𝓡 2) hloc.localInverse (e' 0) :=
    hloc.localInverse_mdifferentiableAt (by simp)
  have hid : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      (hloc.localInverse ∘ e') 0 :=
    (Manifold.Orientation.preservesAt_id _ 0).congr_of_eventuallyEq
      hloc.localInverse_eventuallyEq_left.symm
  have hL : S.orientation.PreservesAt (Manifold.Orientation.euclidean 2) hloc.localInverse
      (e' 0) :=
    Manifold.Orientation.PreservesAt.of_comp_right heo' hid hLd
      (hes'.mdifferentiableAt (by simp))
  have hG : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      (hloc.localInverse ∘ e) 0 :=
    Manifold.Orientation.PreservesAt.comp (h0 ▸ hL) heo (h0 ▸ hLd)
      (hes.mdifferentiableAt (by simp))
  have hGd : MDifferentiableAt (𝓡 2) (𝓡 2) (hloc.localInverse ∘ e) 0 :=
    MDifferentiableAt.comp 0 (h0 ▸ hLd) (hes.mdifferentiableAt (by simp))
  have hkG : (hloc.localInverse ∘ e) =ᶠ[𝓝 0] k := by
    have hsrc : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), e v ∈ hloc.localInverse.source := by
      refine hes.continuous.continuousAt.eventually_mem
        (hloc.localInverse_open_source.mem_nhds ?_)
      rw [h0]
      exact hloc.localInverse_mem_source
    filter_upwards [hsrc, hk] with v hv hkv
    exact hi' ((hloc.localInverse_right_inv hv).trans hkv.symm)
  refine ⟨?_, Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1
    (hG.congr_of_eventuallyEq hkG)⟩
  exact (mdifferentiableAt_iff_differentiableAt.1 hGd).congr_of_eventuallyEq hkG.symm

end Transition

section Clamp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The retraction of a normed space onto its closed ball of radius `ρ` around the origin, along
the rays from the origin. -/
def clampBall (ρ : ℝ) (v : E) : E := (ρ / max ρ ‖v‖) • v

theorem continuous_clampBall {ρ : ℝ} (hρ : 0 < ρ) : Continuous (clampBall ρ : E → E) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun _ => (lt_max_of_lt_left hρ).ne')).smul continuous_id

theorem clampBall_of_norm_le {ρ : ℝ} (hρ : 0 < ρ) {v : E} (hv : ‖v‖ ≤ ρ) :
    clampBall ρ v = v := by
  rw [clampBall, max_eq_left hv, div_self hρ.ne', one_smul]

theorem norm_clampBall_le {ρ : ℝ} (hρ : 0 < ρ) (v : E) : ‖clampBall ρ v‖ ≤ ρ := by
  rw [clampBall, norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le (le_max_of_le_left hρ.le)),
    div_mul_eq_mul_div, div_le_iff₀ (lt_max_of_lt_left hρ)]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le

end Clamp

section Main

variable {S : ClosedOrientedManifold 2} {P : Set S.carrier} {x : S.carrier}

/-- The points of a disc which meets `P` only at its centre, other than the centre, are not in
`P`. -/
theorem disc_mem_compl {e : EuclideanSpace ℝ (Fin 2) → S.carrier} (hi : Function.Injective e)
    (he0 : e 0 = x) (heP : e '' Metric.closedBall 0 1 ∩ P = {x})
    (v : EuclideanSpace ℝ (Fin 2)) (hv0 : v ≠ 0) (hv1 : ‖v‖ ≤ 1) : e v ∈ Pᶜ := by
  intro hP
  have h : e v ∈ e '' Metric.closedBall 0 1 ∩ P :=
    ⟨⟨v, mem_closedBall_zero_iff.2 hv1, rfl⟩, hP⟩
  rw [heP] at h
  exact hv0 (hi ((Set.mem_singleton_iff.1 h).trans he0.symm))

/-- **The value of a class on a positive loop around a point does not depend on the disc.**
Let `γ` and `γ'` be loops of the complement of a set `P` in a closed oriented surface, each of
which runs once, in the positive sense, along the boundary of a disc around the point `x` that
meets `P` only at `x`.  Then every class of degree one of the complement of `P`, relative to any
subset, takes the same value on `γ` and on `γ'`. -/
theorem evalLoop_eq_of_positive_loops {y y' : ↥Pᶜ} {γ : Path y y} {γ' : Path y' y'}
    (hγ : ∃ e : EuclideanSpace ℝ (Fin 2) → S.carrier,
      Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧
      (Manifold.Orientation.euclidean 2).Preserves S.orientation e ∧ e 0 = x ∧
      e '' Metric.closedBall 0 1 ∩ P = {x} ∧
      ∀ t : unitInterval, (γ t : S.carrier) =
        e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
    (hγ' : ∃ e : EuclideanSpace ℝ (Fin 2) → S.carrier,
      Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧
      (Manifold.Orientation.euclidean 2).Preserves S.orientation e ∧ e 0 = x ∧
      e '' Metric.closedBall 0 1 ∩ P = {x} ∧
      ∀ t : unitInterval, (γ' t : S.carrier) =
        e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
    {A : Type v} [AddCommGroup A] (T : Set ↥Pᶜ) (c : relativeCohomology ℤ ↥Pᶜ A T 1) :
    relativeCohomology.evalLoop ℤ A T γ c = relativeCohomology.evalLoop ℤ A T γ' c := by
  obtain ⟨e, he, hes, heo, he0, heP, heγ⟩ := hγ
  obtain ⟨e', he', hes', heo', he0', heP', heγ'⟩ := hγ'
  have hmem := disc_mem_compl he.injective he0 heP
  have hmem' := disc_mem_compl he'.injective he0' heP'
  -- a small disc of `e` lies in the open unit disc of `e'`
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ ρ → e v ∈ e' '' Metric.ball 0 1 := by
    have hopen : IsOpen (e ⁻¹' (e' '' Metric.ball 0 1)) :=
      (he'.isOpenMap _ Metric.isOpen_ball).preimage he.continuous
    have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ e ⁻¹' (e' '' Metric.ball 0 1) :=
      ⟨0, Metric.mem_ball_self one_pos, he0'.trans he0.symm⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0mem
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _, fun v hv => hball ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (hv.trans (min_le_left _ _)) (half_lt_self hε)
  -- the small disc of `e` read in the disc `e'`
  have hrange : ∀ v : EuclideanSpace ℝ (Fin 2), e (clampBall ρ v) ∈ Set.range e' := fun v =>
    Set.image_subset_range _ _ (hρ _ (norm_clampBall_le hρ0 v))
  let k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    he'.isEmbedding.toHomeomorph.symm ⟨e (clampBall ρ v), hrange v⟩
  have hk : ∀ v, e' (k v) = e (clampBall ρ v) := fun v =>
    congrArg Subtype.val
      (he'.isEmbedding.toHomeomorph.apply_symm_apply ⟨e (clampBall ρ v), hrange v⟩)
  have hkc : Continuous k := he'.isEmbedding.toHomeomorph.symm.continuous.comp
    ((he.continuous.comp (continuous_clampBall hρ0)).subtype_mk _)
  have hk0 : k 0 = 0 := he'.injective (by
    rw [hk, clampBall_of_norm_le hρ0 (by rw [norm_zero]; exact hρ0.le), he0, he0'])
  have hk1 : ∀ v, ‖k v‖ < 1 := by
    intro v
    obtain ⟨u, hu, huv⟩ := hρ _ (norm_clampBall_le hρ0 v)
    rw [← he'.injective (huv.trans (hk v).symm)]
    exact mem_ball_zero_iff.1 hu
  have hkne : ∀ v, v ≠ 0 → ‖v‖ ≤ ρ → k v ≠ 0 := by
    intro v hv hvρ h0
    have h1 := hk v
    rw [h0, he0', ← he0, clampBall_of_norm_le hρ0 hvρ] at h1
    exact hv (he.injective h1).symm
  obtain ⟨hkd, hkdet⟩ := transition_det_pos (k := k) he'.injective hes' (heo' 0) hes (heo 0)
    (he0.trans he0'.symm) (by
      filter_upwards [Metric.ball_mem_nhds 0 hρ0] with v hv
      rw [hk, clampBall_of_norm_le hρ0 (mem_ball_zero_iff.1 hv).le])
  -- the same map on the complex line, with the small disc rescaled to the unit disc
  have hsmul : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖ρ • toPlane w‖ ≤ ρ := by
    intro w hw
    rw [norm_smul, norm_toPlane, Real.norm_of_nonneg hρ0.le]
    nlinarith
  let h : ℂ → ℂ := fun w => toPlane.symm (k (ρ • toPlane w))
  have hc : Continuous h :=
    toPlane.symm.continuous.comp (hkc.comp (toPlane.continuous.const_smul ρ))
  have h0 : h 0 = 0 := by
    change toPlane.symm (k (ρ • toPlane 0)) = 0
    rw [map_zero, smul_zero, hk0, map_zero]
  have hne : ∀ w, w ≠ 0 → ‖w‖ ≤ 1 → h w ≠ 0 := by
    intro w hw hw1 hh
    have h1 : k (ρ • toPlane w) = 0 := by
      have h2 := congrArg toPlane hh
      change toPlane (toPlane.symm (k (ρ • toPlane w))) = toPlane 0 at h2
      rwa [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h2
    refine hkne _ (smul_ne_zero hρ0.ne' ?_) (hsmul w hw1) h1
    exact fun h3 => hw (toPlane.injective (h3.trans (map_zero toPlane).symm))
  have hle : ∀ w, ‖h w‖ ≤ 1 := fun w => by
    rw [← norm_toPlane]
    change ‖toPlane (toPlane.symm (k (ρ • toPlane w)))‖ ≤ 1
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (hk1 _).le
  have hspec : ∀ w, ‖w‖ ≤ 1 → e' (toPlane (h w)) = e (ρ • toPlane w) := by
    intro w hw
    change e' (toPlane (toPlane.symm (k (ρ • toPlane w)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, hk, clampBall_of_norm_le hρ0 (hsmul w hw)]
  have hA : HasFDerivAt h ((toPlane.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
      ((fderiv ℝ k 0).comp (ρ • (toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))))) 0 := by
    have h1 : HasFDerivAt (fun w : ℂ => ρ • toPlane w)
        (ρ • (toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) 0 :=
      toPlane.hasFDerivAt.const_smul ρ
    have h2 : HasFDerivAt k (fderiv ℝ k 0) (ρ • toPlane (0 : ℂ)) := by
      rw [map_zero, smul_zero]
      exact hkd.hasFDerivAt
    have h3 : HasFDerivAt (fun w : ℂ => k (ρ • toPlane w))
        ((fderiv ℝ k 0).comp (ρ • (toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)))) 0 :=
      HasFDerivAt.comp (g := k) (0 : ℂ) h2 h1
    exact HasFDerivAt.comp (g := toPlane.symm) (0 : ℂ) toPlane.symm.hasFDerivAt h3
  have hdet : 0 < (((toPlane.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
        ((fderiv ℝ k 0).comp (ρ • (toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))))) 1).re *
      (((toPlane.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
        ((fderiv ℝ k 0).comp (ρ • (toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)))))
          Complex.I).im -
      (((toPlane.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
        ((fderiv ℝ k 0).comp (ρ • (toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))))) 1).im *
      (((toPlane.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
        ((fderiv ℝ k 0).comp (ρ • (toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)))))
          Complex.I).re := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two] at hkdet
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr] at hkdet
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearEquiv.coe_coe, toPlane_one, toPlane_I, map_smul, toPlane_symm_apply,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    have h3 := mul_pos (mul_pos hρ0 hρ0) hkdet
    nlinarith [h3]
  -- the two loops of the punctured disc
  let b : ↥puncturedDisc := ⟨h 1, hne 1 one_ne_zero (by rw [norm_one]), hle 1⟩
  let β : Path b b :=
    { toFun := fun s => ⟨h (Complex.exp (2 * Real.pi * s * Complex.I)),
        hne _ (Complex.exp_ne_zero _) (norm_exp_two_pi s).le, hle _⟩
      continuous_toFun := Continuous.subtype_mk (hc.comp (by fun_prop)) _
      source' := Subtype.ext (by
        change h (Complex.exp (2 * Real.pi * ((0 : unitInterval) : ℝ) * Complex.I)) = h 1
        simp)
      target' := Subtype.ext (by
        change h (Complex.exp (2 * Real.pi * ((1 : unitInterval) : ℝ) * Complex.I)) = h 1
        simp [Complex.exp_two_pi_mul_I]) }
  have hwβ : Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (β.map puncturedDisc.direction.continuous))) =
        Multiplicative.ofAdd 1 :=
    Circle.winding_of_hasFDerivAt_pos hc h0 hne hA hdet _ fun s =>
      ⟨‖h (Complex.exp (2 * Real.pi * s * Complex.I))‖,
        norm_pos_iff.2 (hne _ (Complex.exp_ne_zero _) (norm_exp_two_pi s).le),
        Circle.norm_mul_unitVector _ (hne _ (Complex.exp_ne_zero _) (norm_exp_two_pi s).le)⟩
  -- the disc `e'` as a map of the punctured disc into the complement of `P`
  let j : C(↥puncturedDisc, ↥Pᶜ) :=
    ⟨fun w => ⟨e' (toPlane (w : ℂ)),
        hmem' _ (fun h3 => w.2.1 (toPlane.injective (h3.trans (map_zero toPlane).symm)))
          (by rw [norm_toPlane]; exact w.2.2)⟩,
      Continuous.subtype_mk (he'.continuous.comp (toPlane.continuous.comp continuous_subtype_val))
        _⟩
  have hβυ := puncturedDisc.evalLoop_map_eq_of_winding_eq T j β puncturedDisc.unitLoop
    (hwβ.trans puncturedDisc.winding_unitLoop.symm) c
  have hγ'υ : relativeCohomology.evalLoop ℤ A T γ' c =
      relativeCohomology.evalLoop ℤ A T (puncturedDisc.unitLoop.map j.continuous) c :=
    relativeCohomology.evalLoop_congr T _ _ (fun s => Subtype.ext (by
      rw [heγ' s]
      change _ = e' (toPlane (Complex.exp (2 * Real.pi * s * Complex.I)))
      rw [toPlane_exp])) c
  -- the radial homotopy in the disc `e`, from its boundary to the boundary of the small disc
  have hfac : ∀ r : unitInterval, 0 < (1 - (r : ℝ)) + r * ρ ∧ (1 - (r : ℝ)) + r * ρ ≤ 1 := by
    intro r
    constructor <;> nlinarith [r.2.1, r.2.2]
  have hK : ∀ p : unitInterval × unitInterval,
      e (((1 - (p.1 : ℝ)) + p.1 * ρ) • toPlane (Complex.exp (2 * Real.pi * p.2 * Complex.I))) ∈
        Pᶜ := by
    intro p
    refine hmem _ (smul_ne_zero (hfac p.1).1.ne' fun h3 => Complex.exp_ne_zero _
      (toPlane.injective (h3.trans (map_zero toPlane).symm))) ?_
    rw [norm_smul, norm_toPlane, norm_exp_two_pi, mul_one, Real.norm_of_nonneg (hfac p.1).1.le]
    exact (hfac p.1).2
  have hγβ : relativeCohomology.evalLoop ℤ A T γ c =
      relativeCohomology.evalLoop ℤ A T (β.map j.continuous) c := by
    refine relativeCohomology.evalLoop_eq_of_freeHomotopy T
      ⟨fun p => ⟨_, hK p⟩, Continuous.subtype_mk (he.continuous.comp (by fun_prop)) _⟩
      (fun r => Subtype.ext ?_) _ _ (fun s => Subtype.ext ?_) (fun s => Subtype.ext ?_) c
    · change e (((1 - (r : ℝ)) + r * ρ) • toPlane (Complex.exp
        (2 * Real.pi * ((0 : unitInterval) : ℝ) * Complex.I))) =
        e (((1 - (r : ℝ)) + r * ρ) • toPlane (Complex.exp
          (2 * Real.pi * ((1 : unitInterval) : ℝ) * Complex.I)))
      simp [Complex.exp_two_pi_mul_I]
    · change (γ s : S.carrier) = e (((1 - ((0 : unitInterval) : ℝ)) + (0 : unitInterval) * ρ) •
        toPlane (Complex.exp (2 * Real.pi * s * Complex.I)))
      rw [heγ s, toPlane_exp]
      simp
    · change e' (toPlane (h (Complex.exp (2 * Real.pi * s * Complex.I)))) =
        e (((1 - ((1 : unitInterval) : ℝ)) + (1 : unitInterval) * ρ) •
          toPlane (Complex.exp (2 * Real.pi * s * Complex.I)))
      rw [hspec _ (norm_exp_two_pi s).le]
      simp
  rw [hγβ, hβυ, hγ'υ]

end Main

end CGP
