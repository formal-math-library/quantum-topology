/-
Solutions of a moving equation as weak solutions in an order of the scale.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingOrder
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFieldMap

/-!
# The equation of a moving piece

A solution of the equation of a path of frames and gradients, read as fields of the first frame,
solves weakly in every order the equation of the moving Hessian with the field `Φ` and the forcing
by gauge fixing.  With a constant path of frames this is the equation of a trajectory, so both
sides of a glued end have the same shape.

## Main results

* `FarTopology.InstantonClosed.hasDerivAt_movingPiece_at`: the velocity at a time.
* `FarTopology.InstantonClosed.hasDerivAt_movingPiece`: the velocity point by point.
* `FarTopology.InstantonClosed.isWeakPath_movingPiece`: the equation in an order.
-/

open Set UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {F : ℝ → OrientedFrame o}
  {G : ℝ → Form M → Form M} {A : ℝ → Form M}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  (hG : ∀ t b, IsConnection b → IsConnection (G t b)) (hA : ∀ t, IsConnection (A t))
  (hs : IsSmoothPath A)

include hF hs

/-- The fields of a path in the moving frame are smooth in time and point. -/
theorem isSmoothFamily_movingPiece :
    IsSmoothFamily fun t => ⇑(frameFields e (F t) (formField (F t) (A t) (hA t))) := by
  have h : IsSmoothFamily fun t x => pairVec ((0 : M → ℍ[ℝ]), A t) x :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
      (Fin 4 → ℍ[ℝ]) →L[ℝ] PairValue).contMDiff.comp (contMDiff_pi_space.2 fun k => by
        fin_cases k
        · exact contMDiff_const
        · exact hs 0
        · exact hs 1
        · exact hs 2)
  refine ContMDiff.smul (isSmoothFamily_rootDensity F hF) ?_
  refine (imaginaryValues.orthogonalProjectionOnto.contMDiff.comp h).congr fun p => ?_
  dsimp only [Function.comp_apply]
  rw [← toPair_formField (e := F p.1) (hA p.1), pairVec_toPair]
  exact (imaginaryValues.orthogonalProjectionOnto_mem_subspace_eq_self _).symm

/-- **The velocity point by point where the equation holds**: at a time at which a path solves the
equation its velocity is the form part of the moving Hessian and the field. -/
theorem hasDerivAt_movingPiece_at {t : ℝ}
    (hd : ∀ a x, deriv (fun s => A s a x) t = pathField e F G t (A t) a x) (x : M) :
    HasDerivAt (fun s => frameFields e (F s) (formField (F s) (A s) (hA s)) x)
      ((formPart (frameHessian e (F t) (frameFields e (F t) (formField (F t) (A t) (hA t)))) +
        movingTerm e F hF hG t (frameFields e (F t) (formField (F t) (A t) (hA t)))) x) t := by
  have hf := isSmoothFamily_movingPiece hF hA hs
  have hD := ((contDiff_time hf x).differentiable (by simp) t).hasDerivAt
  refine hD.congr_deriv ?_
  set V := formPart (frameHessian e (F t) (frameFields e (F t) (formField (F t) (A t) (hA t)))) +
    movingTerm e F hF hG t (frameFields e (F t) (formField (F t) (A t) (hA t)))
  have hV : toPair V = ((0 : M → ℍ[ℝ]), fun a y =>
      deriv (fun s => rootDensity e (F s) y) t • A t a y +
        rootDensity e (F t) y • pathField e F G t (A t) a y) :=
    toPair_formPart_frameHessian_add_movingTerm F hF hG t (hA t)
  refine Subtype.ext (PiLp.ext fun k => ?_)
  let L : imaginaryValues →L[ℝ] ℍ[ℝ] :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k).comp imaginaryValues.subtypeL
  have hL : HasDerivAt (fun s => rootDensity e (F s) x • pairVec ((0 : M → ℍ[ℝ]), A s) x k)
      (L (deriv (fun s => frameFields e (F s) (formField (F s) (A s) (hA s)) x) t)) t := by
    refine (L.hasFDerivAt.comp_hasDerivAt t hD).congr_of_eventuallyEq (.of_forall fun s => ?_)
    show rootDensity e (F s) x • pairVec ((0 : M → ℍ[ℝ]), A s) x k =
      ((frameFields e (F s) (formField (F s) (A s) (hA s)) x : imaginaryValues) : PairValue) k
    rw [← toPair_formField (e := F s) (hA s), pairVec_toPair]
    rfl
  have hr := ((contDiff_time (isSmoothFamily_rootDensity F hF) x).differentiable (by simp)
    t).hasDerivAt
  have hk : HasDerivAt (fun s => rootDensity e (F s) x • pairVec ((0 : M → ℍ[ℝ]), A s) x k)
      (pairVec (toPair V) x k) t := by
    rw [hV]
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [pairVec] using hasDerivAt_const t (0 : ℍ[ℝ])
    · refine (hr.fun_smul ((contDiff_time (hs a) x).differentiable (by simp)
        t).hasDerivAt).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun s => ?_)
      · rw [hd]
        fin_cases a <;> simp [pairVec, add_comm]
      · fin_cases a <;> rfl
  exact (hL.unique hk).trans (congrArg (fun v : PairValue => v k) (pairVec_toPair V x))

variable (hd : ∀ t a x, deriv (fun s => A s a x) t = pathField e F G t (A t) a x)

include hd

/-- **The velocity of a solution point by point** is the form part of the moving Hessian and the
field. -/
theorem hasDerivAt_movingPiece (t : ℝ) (x : M) :
    HasDerivAt (fun s => frameFields e (F s) (formField (F s) (A s) (hA s)) x)
      ((formPart (frameHessian e (F t) (frameFields e (F t) (formField (F t) (A t) (hA t)))) +
        movingTerm e F hF hG t (frameFields e (F t) (formField (F t) (A t) (hA t)))) x) t :=
  hasDerivAt_movingPiece_at hF hG hA hs (hd t) x

variable [T2Space M]

/-- **The equation of a solution** in an order: tested against smooth fields it solves the equation
of the moving Hessian with the field `Φ` and the forcing by gauge fixing. -/
theorem isWeakPath_movingPiece (n : ℕ)
    {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    (hΦ : ∀ t u, Φ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingTerm e F hF hG t u)) :
    IsWeakPath toCompletion (movingOrderHessian e F n) 0
      (fun t => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (formPart (frameHessian e (F t) (frameFields e (F t) (formField (F t) (A t) (hA t)))) -
            frameHessian e (F t) (frameFields e (F t) (formField (F t) (A t) (hA t)))) -
        -Φ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (frameFields e (F t) (formField (F t) (A t) (hA t)))))
      fun t => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (frameFields e (F t) (formField (F t) (A t) (hA t))) := fun ψ t => by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  set φ := (hT.shiftEquiv ^ n) ψ with hφdef
  have hpair : ∀ u : PairFields e,
      ⟪hT.embed n u, toCompletion ψ⟫ = ⟪u, φ⟫ := fun u => by
    rw [toCompletion_apply, SolvableOperator.embed_apply, Completion.inner_coe,
      hT.inner_shiftEquiv_pow, hφdef]
  have hhess : ∀ u : PairFields e,
      ⟪hT.embed n u, movingOrderHessian e F n t ψ⟫ = -⟪frameHessian e (F t) u, φ⟫ := fun u => by
    rw [movingOrderHessian, orderOperator_apply, SolvableOperator.embed_apply,
      Completion.inner_coe, hT.inner_shiftEquiv_pow, LinearEquiv.apply_symm_apply,
      LinearMap.neg_apply, inner_neg_right, inner_frameHessian, hφdef]
  have hf : IsSmoothFamily fun s x =>
      ⟪frameFields e (F s) (formField (F s) (A s) (hA s)) x, φ x⟫ :=
    (contDiff_inner (𝕜 := ℝ)).comp_contMDiff
      ((isSmoothFamily_movingPiece hF hA hs).prodMk_space (φ.contMDiff.comp contMDiff_snd))
  have h := hasDerivAt_integral_family (e := e)
    (fun s => (contMDiff_slice hf s).continuous) (contMDiff_timeDeriv hf).continuous
    (fun s x => ((contDiff_time hf x).differentiable (by simp) s).hasDerivAt) t
  simp only [((hasDerivAt_movingPiece hF hG hA hs hd _ _).inner ℝ (hasDerivAt_const _ (φ _))).deriv,
    inner_zero_right, zero_add, ← FrameFields.inner_def] at h
  simp only [hΦ, hpair, hhess, Pi.zero_apply, zero_apply, inner_zero_left, sub_zero,
    sub_neg_eq_add, ← map_add]
  refine h.congr_deriv ?_
  rw [← inner_add_left]
  congr 1
  abel

end FarTopology.InstantonClosed

end
