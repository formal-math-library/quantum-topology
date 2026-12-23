import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller.Slice
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeBridge
import Canon.Lemmas.ComplementaryLemmas.Slice.Circle

/-!
# Slices of the finite subgroups of the circle

For the subgroup `μ_s` of the `s`-th roots of unity in the circle, the tangent space of the quotient
is the line with trivial action, and a slice is the arc `l ↦ exp(i l / s)`.

## Main definitions

* `ComplementaryLemmas.TransferMaps.rootsTangent`: the tangent representation.
* `ComplementaryLemmas.TransferMaps.rootsSlice`: the slice.
-/

open Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.TransferMaps

open SliceExample

/-- The subgroup `μ_s` of the `s`-th roots of unity in the circle. -/
abbrev rootsOfUnity (s : ℕ+) : Subgroup Circle := (powMonoidHom (s : ℕ)).ker

section Exponential

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : F →L[ℝ] ℝ)

theorem contMDiff_exp_comp : ContMDiff 𝓘(ℝ, F) (𝓡 1) ∞ fun x => Circle.exp (φ x) :=
  contMDiff_circleExp.comp φ.contDiff.contMDiff

theorem exp_inv_mul (l : F) : (fun x => (Circle.exp (φ l))⁻¹ * Circle.exp (φ x)) =
    fun x => Circle.exp (φ (x - l)) := by
  funext x
  rw [← Circle.exp_neg, ← Circle.exp_add, map_sub, neg_add_eq_sub]

theorem mdifferentiable_exp_sub (l : F) :
    MDifferentiable 𝓘(ℝ, F) (𝓡 1) fun x => Circle.exp (φ (x - l)) :=
  ((contMDiff_exp_comp φ).comp (contDiff_id.sub contDiff_const).contMDiff).mdifferentiable (by simp)

/-- The velocity of `exp(i φ(x))`, moved to the point `1` of the circle. -/
theorem imaginaryPart_mfderiv_exp_comp (l v : F) :
    imaginaryPart (mfderiv 𝓘(ℝ, F) (𝓡 1)
      (fun x => (Circle.exp (φ l))⁻¹ * Circle.exp (φ x)) l v) = φ v := by
  rw [exp_inv_mul]
  let D : F →L[ℝ] ℝ :=
    imaginaryPart.comp (mfderiv 𝓘(ℝ, F) (𝓡 1) (fun x => Circle.exp (φ (x - l))) l)
  have h : HasFDerivAt (fun x => (Circle.exp (φ (x - l)) : ℂ).im) D l := hasFDerivAt_im
    (by rw [sub_self, map_zero, Circle.exp_zero]) (mdifferentiable_exp_sub φ l l)
  have h' : HasFDerivAt (fun x => (Circle.exp (φ (x - l)) : ℂ).im) φ l := by
    have h1 : HasFDerivAt (fun x => φ (x - l)) φ l :=
      φ.hasFDerivAt.comp l ((hasFDerivAt_id l).sub_const l)
    refine (h1.sin.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · rw [sub_self, map_zero, Real.cos_zero, one_smul]
    · exact Complex.exp_ofReal_mul_I_im _
  exact DFunLike.congr_fun (h.unique h') v

end Exponential

variable (s : ℕ+)

/-- A map to the circle with values in `μ_s` is constant near a point where it is continuous. -/
theorem eventuallyEq_of_mem {X : Type*} [TopologicalSpace X] {f : X → Circle} {x : X}
    (hf : ContinuousAt f x) (h : ∀ y, f y ∈ rootsOfUnity s) : f =ᶠ[𝓝 x] fun _ => f x := by
  have hfin : (rootsOfUnity s : Set Circle).Finite := by
    refine ((Polynomial.nthRootsFinset (s : ℕ) (1 : ℂ)).finite_toSet.preimage
      Circle.coe_injective.injOn).subset fun z hz => ?_
    rw [Set.mem_preimage, Finset.mem_coe, Polynomial.mem_nthRootsFinset s.pos]
    exact (Circle.coe_pow z s).symm.trans ((congrArg (fun w : Circle => (w : ℂ)) hz).trans
      Circle.coe_one)
  filter_upwards [hf.eventually ((hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds
    (show f x ∈ ((rootsOfUnity s : Set Circle) \ {f x})ᶜ from fun h => h.2 rfl))] with y hy
  by_contra hne
  exact hy ⟨h y, hne⟩

/-- The number `l / s`. -/
def rootsAngle : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans (.funUnique (Fin 1) ℝ ℝ)).trans
    (LinearEquiv.smulOfNeZero ℝ ℝ (s : ℝ)⁻¹ (by simp)).toContinuousLinearEquiv

theorem rootsAngle_apply (l : EuclideanSpace ℝ (Fin 1)) : rootsAngle s l = (s : ℝ)⁻¹ * l 0 := rfl

/-- The tangent representation of `μ_s`: the line with trivial action, in which the arc
`l ↦ exp(i l / s)` has velocity `1`. -/
def rootsTangent : TangentRepresentation (𝓡 1)
    (CoordinateFreeOrthogonalSpectrum.isometryForm
      (1 : rootsOfUnity s →* Matrix.orthogonalGroup (Fin 1) ℝ)) where
  proj := (rootsAngle s).symm.toContinuousLinearMap.comp imaginaryPart
  surjective_proj := (rootsAngle s).symm.surjective.comp bijective_imaginaryPart.2
  proj_eq_zero_iff X := by
    refine ((rootsAngle s).symm.map_eq_zero_iff.trans
      (map_eq_zero_iff _ bijective_imaginaryPart.1)).trans ⟨?_, ?_⟩
    · rintro rfl
      refine ⟨fun _ => 1, fun _ => one_mem _, rfl, ?_⟩
      have h0 : ContinuousLinearMap.toSpanSingleton ℝ (0 : EuclideanSpace ℝ (Fin 1)) = 0 :=
        ContinuousLinearMap.ext fun x => smul_zero x
      exact h0 ▸ hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) (1 : Circle) (0 : ℝ)
    · rintro ⟨γ, hγ, h0, h⟩
      have e := eventuallyEq_of_mem s h.continuousAt hγ
      rw [h0] at e
      have h1 := hasMFDerivAt_unique h ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1)
        (1 : Circle) (0 : ℝ)).congr_of_eventuallyEq e)
      have := congrArg (fun f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => f 1) h1
      exact (one_smul ℝ (X : EuclideanSpace ℝ (Fin 1))).symm.trans this
  proj_adjoint h X := by
    have e : (fun z : Circle => (h : Circle) * z * (h : Circle)⁻¹) = id := funext fun z => by
      rw [mul_comm (h : Circle) z, mul_inv_cancel_right]; rfl
    have e' : LieGroup.adjoint (𝓡 1) Circle (h : Circle) X = X := by
      change mfderiv (𝓡 1) (𝓡 1) (fun z : Circle => (h : Circle) * z * (h : Circle)⁻¹) 1 X = X
      rw [e, mfderiv_id]
      rfl
    rw [e', CoordinateFreeOrthogonalSpectrum.isometryForm]
    simp

theorem abs_mul_rootsAngle_le {l : EuclideanSpace ℝ (Fin 1)} (hl : ‖l‖ ≤ 1) :
    |(s : ℝ) * rootsAngle s l| ≤ 1 := by
  rw [rootsAngle_apply, mul_inv_cancel_left₀ (by simp)]
  exact (PiLp.norm_apply_le l 0).trans hl

/-- The arc meets each coset of `μ_s` at most once. -/
theorem rootsArc_mul_injective {l l' : EuclideanSpace ℝ (Fin 1)} {h h' : rootsOfUnity s}
    (hl : ‖l‖ ≤ 1) (hl' : ‖l'‖ ≤ 1)
    (e : Circle.exp (rootsAngle s l) * h = Circle.exp (rootsAngle s l') * h') :
    l = l' ∧ h = h' := by
  have hpow : ∀ (l : EuclideanSpace ℝ (Fin 1)) (h : rootsOfUnity s),
      (Circle.exp (rootsAngle s l) * h) ^ (s : ℕ) = arc 1 ((s : ℝ) * rootsAngle s l) := by
    intro l h
    have hh : (h : Circle) ^ (s : ℕ) = 1 := h.2
    rw [mul_pow, hh, mul_one, arc, one_mul, ← Circle.exp_nsmul, nsmul_eq_mul]
  have h1 := arc_injective abs_one (abs_mul_rootsAngle_le s hl) (abs_mul_rootsAngle_le s hl')
    ((hpow l h).symm.trans ((congrArg (· ^ (s : ℕ)) e).trans (hpow l' h')))
  obtain rfl := (rootsAngle s).injective (mul_left_cancel₀ (by simp) h1)
  exact ⟨rfl, Subtype.ext (mul_left_cancel e)⟩

/-- The slice `l ↦ exp(i l / s)` of `μ_s`. -/
def rootsSlice : (rootsOfUnity s).Slice (rootsTangent s) where
  s l := Circle.exp (rootsAngle s l)
  contMDiffOn_s := (contMDiff_exp_comp (rootsAngle s).toContinuousLinearMap).contMDiffOn
  s_zero := by rw [map_zero, Circle.exp_zero]
  proj_mfderiv l := by
    have h := imaginaryPart_mfderiv_exp_comp (rootsAngle s).toContinuousLinearMap 0 l
    have e : (fun x => (Circle.exp (rootsAngle s 0))⁻¹ * Circle.exp (rootsAngle s x)) =
        fun x => Circle.exp (rootsAngle s x) := funext fun x => by
      rw [map_zero, Circle.exp_zero, inv_one, one_mul]
    exact (congrArg (rootsAngle s).symm (e ▸ h)).trans ((rootsAngle s).symm_apply_apply l)
  s_conj h l _ := by
    rw [mul_comm (h : Circle), mul_inv_cancel_right, CoordinateFreeOrthogonalSpectrum.isometryForm]
    simp
  s_neg l _ := by rw [map_neg, Circle.exp_neg]
  injective _ _ _ _ := rootsArc_mul_injective s
  immersion l hl := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (Metric.closedBall 0 1) l :=
      (uniqueDiffOn_convex (convex_closedBall 0 1)
        ((interior_closedBall (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero).symm ▸
          ⟨0, Metric.mem_ball_self one_pos⟩) l (mem_closedBall_zero_iff.2 hl)).uniqueMDiffWithinAt
    have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1)
        (fun x => (Circle.exp (rootsAngle s l))⁻¹ * Circle.exp (rootsAngle s x)) l :=
      exp_inv_mul (rootsAngle s).toContinuousLinearMap l ▸ mdifferentiable_exp_sub _ l l
    rw [mfderivWithin_eq_mfderiv hu hd]
    exact Function.LeftInverse.injective (g := id) fun v =>
      (congrArg (rootsAngle s).symm (imaginaryPart_mfderiv_exp_comp
        (rootsAngle s).toContinuousLinearMap l v)).trans ((rootsAngle s).symm_apply_apply v)
  isOpen_tube := by
    have e : {g : Circle | ∃ q : EuclideanSpace ℝ (Fin 1) × rootsOfUnity s,
        ‖q.1‖ < 1 ∧ g = Circle.exp (rootsAngle s q.1) * q.2} =
          ⋃ h : rootsOfUnity s, (fun g => g * (h : Circle)) ''
            (Circle.exp '' (rootsAngle s '' Metric.ball 0 1)) := by
      ext g
      simp only [Set.mem_iUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_ofPred_eq,
        Prod.exists, Metric.mem_ball, dist_zero_right]
      exact ⟨fun ⟨l, h, hl, e⟩ => ⟨h, l, hl, e.symm⟩, fun ⟨h, l, hl, e⟩ => ⟨l, h, hl, e.symm⟩⟩
    rw [e]
    exact isOpen_iUnion fun h => isOpenMap_mul_right (h : Circle) _
      (isLocalHomeomorph_circleExp.isOpenMap _
        ((rootsAngle s).toHomeomorph.isOpenMap _ Metric.isOpen_ball))

end ComplementaryLemmas.TransferMaps
