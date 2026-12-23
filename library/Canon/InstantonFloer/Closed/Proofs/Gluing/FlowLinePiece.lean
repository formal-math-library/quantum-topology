/-
Trajectories as pieces for gluing in every order of the scale.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.FieldMap
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SectionTransfer
import Canon.Lemmas.InstantonFloer.Closed.LoopPullbackNorm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FlowLinePaths
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedFamily.Neck

/-!
# Trajectories as pieces for gluing

In every order of the scale at a connection `β` a trajectory less `β`, like any path with the ends
of one, is a piece for gluing at either of its ends.  The trajectory solves weakly the equation of
the field `Φ` with the forcing by the row of gauge fixing, which is again such a piece.

## Main results

* `FarTopology.InstantonClosed.exists_isDecayingPiece_of_ends`: the pieces of a path with ends.
* `FarTopology.InstantonClosed.exists_isDecayingPiece_flowLine`: the pieces.
* `FarTopology.InstantonClosed.isWeakPath_flowLine`: the equation.
* `FarTopology.InstantonClosed.exists_gaugeRowMap`: the forcing from the piece one order higher.
-/

open Set UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Normed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {p d : ℝ → X} {b : X} {C δ : ℝ}

/-- A piece with a larger bound and a smaller rate. -/
theorem IsDecayingPiece.mono (h : IsDecayingPiece p d b C δ) {C' δ' : ℝ} (hC : C ≤ C')
    (hδ : δ' ≤ δ) : IsDecayingPiece p d b C' δ' := by
  have hexp : ∀ s, 0 ≤ s → C * Real.exp (-δ * s) ≤ C' * Real.exp (-δ' * s) := fun s hs =>
    mul_le_mul hC (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (h.nonneg.trans hC)
  exact ⟨h.hasDerivAt, fun s => (h.norm_le s).trans hC, fun s => (h.norm_velocity_le s).trans hC,
    fun s hs => (h.norm_sub_le s hs).trans (hexp s hs),
    fun s hs => (h.norm_velocity_le_exp s hs).trans (hexp s hs)⟩

/-- The image of a piece under a bounded linear map is a piece. -/
theorem IsDecayingPiece.map (h : IsDecayingPiece p d b C δ) (L : X →L[ℝ] Y) :
    IsDecayingPiece (fun s => L (p s)) (fun s => L (d s)) (L b) (‖L‖ * C) δ where
  hasDerivAt s := L.hasFDerivAt.comp_hasDerivAt s (h.hasDerivAt s)
  norm_le s := L.le_opNorm_of_le (h.norm_le s)
  norm_velocity_le s := L.le_opNorm_of_le (h.norm_velocity_le s)
  norm_sub_le s hs := by
    rw [← map_sub, mul_assoc]
    exact L.le_opNorm_of_le (h.norm_sub_le s hs)
  norm_velocity_le_exp s hs := by
    rw [mul_assoc]
    exact L.le_opNorm_of_le (h.norm_velocity_le_exp s hs)

/-- A weight which keeps the distance from a point bounded with its derivative bounds the
velocity too. -/
theorem exists_norm_le_exp_of_weight {φ φ' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : IsBddSmooth 0 φ') (hp : ∀ t, HasDerivAt p (d t) t)
    (hw : IsBddSmooth 1 fun t => Real.exp (φ t) • (p t - b)) :
    ∃ C, ∀ t, ‖p t - b‖ ≤ C * Real.exp (-φ t) ∧ ‖d t‖ ≤ C * Real.exp (-φ t) := by
  obtain ⟨⟨C, hC⟩, u', hu', -, D, hD⟩ := hw
  obtain ⟨-, R, hR⟩ := hφ'
  refine ⟨C + |R| * C + D, fun t => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD t)
  have hv := hC t
  rw [norm_smul, Real.norm_eq_abs, Real.abs_exp] at hv
  have hd : u' t = Real.exp (φ t) • d t + (Real.exp (φ t) * φ' t) • (p t - b) :=
    (hu' t).unique (((hφ t).exp).smul ((hp t).sub_const b))
  have hdt : Real.exp (φ t) * ‖d t‖ ≤ D + |R| * C := by
    rw [← Real.abs_exp, ← Real.norm_eq_abs, ← norm_smul, ← sub_eq_iff_eq_add.2 hd]
    refine (norm_sub_le _ _).trans (add_le_add (hD t) ?_)
    rw [mul_comm, mul_smul, norm_smul]
    exact mul_le_mul ((hR t).trans (le_abs_self R)) (hC t) (norm_nonneg _) (abs_nonneg _)
  have h0 : 0 ≤ |R| * C := mul_nonneg (abs_nonneg R) hC0
  simp only [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact ⟨by linarith, by linarith⟩

/-- A bounded smooth path kept near points at both ends by exponential weights is a piece at
either end. -/
theorem exists_isDecayingPiece_of_weights {bm bp : X} (hδ : 0 ≤ δ)
    (hp : ∀ t, HasDerivAt p (d t) t) (hb : IsBddSmooth 1 p)
    (hm : IsBddSmooth 1 fun t => Real.exp (weightExponent (-δ) 0 t) • (p t - bm))
    (hpl : IsBddSmooth 1 fun t => Real.exp (weightExponent 0 δ t) • (p t - bp)) :
    ∃ C, IsDecayingPiece p d bp C δ ∧
      IsDecayingPiece (fun s => p (-s)) (fun s => -d (-s)) bm C δ := by
  have hφ : ∀ a b t, HasDerivAt (weightExponent a b) (deriv (weightExponent a b) t) t :=
    fun a b t => ((contDiff_weightExponent a b).differentiable (by simp) t).hasDerivAt
  obtain ⟨Cm, hCm⟩ := exists_norm_le_exp_of_weight (hφ (-δ) 0)
    (isBddSmooth_deriv_weightExponent _ _ 0) hp hm
  obtain ⟨Cp, hCp⟩ := exists_norm_le_exp_of_weight (hφ 0 δ)
    (isBddSmooth_deriv_weightExponent _ _ 0) hp hpl
  obtain ⟨⟨R, hR⟩, p', hp', -, R', hR'⟩ := hb
  have hd : ∀ t, ‖d t‖ ≤ R' := fun t => (hp t).unique (hp' t) ▸ hR' t
  set K := max R R' + (|Cm| + |Cp|) * Real.exp δ with hK
  have hmax : 0 ≤ max R R' := le_max_of_le_left ((norm_nonneg _).trans (hR 0))
  have hm0 : 0 ≤ |Cm| * Real.exp δ := by positivity
  have hp0 : 0 ≤ |Cp| * Real.exp δ := by positivity
  have hRK : R ≤ K ∧ R' ≤ K := by
    constructor <;> nlinarith [le_max_left R R', le_max_right R R']
  have key : ∀ {c w v s : ℝ}, v ≤ c * Real.exp (-w) → |w - δ * s| ≤ |δ| →
      |c| * Real.exp δ ≤ K → v ≤ K * Real.exp (-δ * s) := fun {c w v s} hv hw hc => by
    rw [abs_of_nonneg hδ, abs_le] at hw
    refine (hv.trans (mul_le_mul (le_abs_self c) (Real.exp_le_exp.2
      (show -w ≤ δ + -δ * s by linarith [hw.1])) (Real.exp_pos _).le (abs_nonneg c))).trans ?_
    rw [Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  have hp1 : ∀ s, 0 ≤ s → |weightExponent 0 δ s - δ * s| ≤ |δ| := fun s hs =>
    abs_weightExponent_sub_le_of_nonneg hs
  have hm1 : ∀ s, 0 ≤ s → |weightExponent (-δ) 0 (-s) - δ * s| ≤ |δ| := fun s hs => by
    simpa using abs_weightExponent_sub_le_of_nonpos (a := -δ) (b := 0) (neg_nonpos.2 hs)
  refine ⟨K, ⟨hp, fun s => (hR s).trans hRK.1, fun s => (hd s).trans hRK.2,
    fun s hs => key (hCp s).1 (hp1 s hs) (by linarith),
    fun s hs => key (hCp s).2 (hp1 s hs) (by linarith)⟩,
    fun s => ((hp (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp),
    fun s => (hR _).trans hRK.1, fun s => by simpa using (hd (-s)).trans hRK.2,
    fun s hs => key (hCm (-s)).1 (hm1 s hs) (by linarith), fun s hs => ?_⟩
  rw [norm_neg]
  exact key (hCm (-s)).2 (hm1 s hs) (by linarith)

end Normed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {α β γ : Form M} {A : ℝ → Form M}

omit [T2Space M] [CompactSpace M] in
/-- A connection less another one is one. -/
theorem IsFlowLine.isConnection_sub (h : IsFlowLine P π α γ A) (hβ : IsConnection β) (t : ℝ) :
    IsConnection (A t - β) := by
  simpa [sub_eq_add_neg] using (h.1 t).add (hβ.smul (-1))

/-- **The velocity of a trajectory in every order** is the vector field. -/
theorem hasDerivAt_flowLine (h : IsFlowLine P π α γ A) (hα : IsConnection α) (hγ : IsConnection γ)
    (hβ : IsConnection β) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (solvableOperator_extendedHessianEnd hβ).embed n
        (formField e (A s - β) (IsFlowLine.isConnection_sub h hβ s)))
      ((solvableOperator_extendedHessianEnd hβ).embed n (formField e (vectorField P π (A t))
        (isConnection_vectorField P π (h.1 t)))) t := by
  have hu := isBddPairPath_sub_of_isFlowLine h hα hγ hβ
  refine (hu.hasDerivAt_fieldPath hβ n t).congr_deriv (congrArg _ (toPair_injective ?_))
  rw [IsBddPairPath.toPair_fieldPath, toPair_formField]
  refine Prod.ext (funext fun x => by simp [timeDeriv]) (funext fun a => funext fun x => ?_)
  simp [timeDeriv, deriv_sub_const, h.2.2.1]

/-- **A path with ends is a piece at either end in every order**, with one rate. -/
theorem exists_isDecayingPiece_of_ends (hA : ∀ t, IsConnection (A t)) (hs : IsSmoothPath A)
    (hm : IsExpSmall e (Iic 0) fun t => (0, A t - α))
    (hp : IsExpSmall e (Ici 0) fun t => (0, A t - γ)) (hα : IsConnection α)
    (hγ : IsConnection γ) (hβ : IsConnection β) (hαβ : IsConnection (α - β))
    (hγβ : IsConnection (γ - β)) :
    ∃ δ > 0, ∀ n, ∃ (C : ℝ) (d : ℝ → Completion (PairFields e)),
      IsDecayingPiece (fun s => (solvableOperator_extendedHessianEnd hβ).embed n
          (formField e (A s - β) ((hA s).sub hβ))) d
        ((solvableOperator_extendedHessianEnd hβ).embed n (formField e (γ - β) hγβ)) C δ ∧
      IsDecayingPiece (fun s => (solvableOperator_extendedHessianEnd hβ).embed n
          (formField e (A (-s) - β) ((hA (-s)).sub hβ)))
        (fun s => -d (-s))
        ((solvableOperator_extendedHessianEnd hβ).embed n (formField e (α - β) hαβ)) C δ := by
  obtain ⟨δ, hδ, hwm, hwp⟩ := exists_weight_sub_of_ends hA hs hm hp hα hγ
  refine ⟨δ, hδ, fun n => ?_⟩
  set E := (solvableOperator_extendedHessianEnd (e := e) hβ).embed n
  have hu := isBddPairPath_sub_of_ends hA hs hm hp hα hγ hβ
  have heqp : (fun s => E (formField e (A s - β) ((hA s).sub hβ))) =
      fun s => E (hu.fieldPath s) := funext fun s => congrArg E <| toPair_injective <| by
    rw [IsBddPairPath.toPair_fieldPath, toPair_formField]
  have hw : ∀ {c : Form M} (hcβ : IsConnection (c - β)) {φ : ℝ → ℝ}
      (hb : IsBddPairPath e fun t => Real.exp (φ t) • ((0 : M → ℍ[ℝ]), A t - c)),
      IsBddSmooth 1 fun t => Real.exp (φ t) •
        (E (formField e (A t - β) ((hA t).sub hβ)) -
          E (formField e (c - β) hcβ)) := fun {c} hcβ {φ} hb => by
    have heq : (fun t => Real.exp (φ t) •
        (E (formField e (A t - β) ((hA t).sub hβ)) -
          E (formField e (c - β) hcβ))) = fun t => E (hb.fieldPath t) := funext fun t => by
      rw [← map_sub, ← map_smul]
      refine congrArg _ (toPair_injective ?_)
      rw [map_smul, map_sub, toPair_formField, toPair_formField, IsBddPairPath.toPair_fieldPath,
        Prod.mk_sub_mk, sub_sub_sub_cancel_right, sub_zero]
    rw [heq]
    exact hb.isBddFieldPath_fieldPath hβ n 1
  have hd : ∀ t, HasDerivAt (fun s => E (formField e (A s - β)
      ((hA s).sub hβ))) (E (hu.timeDeriv.fieldPath t)) t := by
    rw [heqp]
    exact hu.hasDerivAt_fieldPath hβ n
  obtain ⟨C, hC⟩ := exists_isDecayingPiece_of_weights hδ.le hd
    (heqp ▸ hu.isBddFieldPath_fieldPath hβ n 1) (hw hαβ hwm) (hw hγβ hwp)
  exact ⟨C, _, hC⟩

/-- **A trajectory is a piece at either end in every order**, with one rate. -/
theorem exists_isDecayingPiece_flowLine (h : IsFlowLine P π α γ A) (hα : IsConnection α)
    (hγ : IsConnection γ) (hβ : IsConnection β) (hαβ : IsConnection (α - β))
    (hγβ : IsConnection (γ - β)) :
    ∃ δ > 0, ∀ n, ∃ C,
      IsDecayingPiece (fun s => (solvableOperator_extendedHessianEnd hβ).embed n
          (formField e (A s - β) (IsFlowLine.isConnection_sub h hβ s)))
        (fun s => (solvableOperator_extendedHessianEnd hβ).embed n
          (formField e (vectorField P π (A s)) (isConnection_vectorField P π (h.1 s))))
        ((solvableOperator_extendedHessianEnd hβ).embed n (formField e (γ - β) hγβ)) C δ ∧
      IsDecayingPiece (fun s => (solvableOperator_extendedHessianEnd hβ).embed n
          (formField e (A (-s) - β) (IsFlowLine.isConnection_sub h hβ (-s))))
        (fun s => -(solvableOperator_extendedHessianEnd hβ).embed n
          (formField e (vectorField P π (A (-s))) (isConnection_vectorField P π (h.1 (-s)))))
        ((solvableOperator_extendedHessianEnd hβ).embed n (formField e (α - β) hαβ)) C δ := by
  obtain ⟨δ, hδ, hC⟩ :=
    exists_isDecayingPiece_of_ends h.1 h.2.1 h.2.2.2.1 h.2.2.2.2 hα hγ hβ hαβ hγβ
  refine ⟨δ, hδ, fun n => ?_⟩
  obtain ⟨C, d, hp, hm⟩ := hC n
  obtain rfl : d = fun s => (solvableOperator_extendedHessianEnd hβ).embed n
      (formField e (vectorField P π (A s)) (isConnection_vectorField P π (h.1 s))) :=
    funext fun s => (hp.hasDerivAt s).unique (hasDerivAt_flowLine h hα hγ hβ n s)
  exact ⟨C, hp, hm⟩

/-- **The forcing by gauge fixing** is a linear image of the piece one order higher. -/
theorem exists_gaugeRowMap (hβ : IsConnection β) {n : ℕ} (hn : 2 ≤ n) :
    ∃ L : Completion (PairFields e) →L[ℝ] Completion (PairFields e), ∀ u,
      L ((solvableOperator_extendedHessianEnd hβ).embed (n + 1) u) =
        (solvableOperator_extendedHessianEnd hβ).embed n
          (formPart (extendedHessianEnd hβ u) - extendedHessianEnd hβ u) := by
  refine ⟨(SolvableOperator.scaleMap ((isJetBounded_formPart (e := e)).isScaleBounded hβ hn) -
    1).comp (SolvableOperator.scaleMap
      ((solvableOperator_extendedHessianEnd hβ).isScaleBounded_self n)), fun u => ?_⟩
  rw [ContinuousLinearMap.comp_apply, SolvableOperator.scaleMap_embed, sub_apply,
    SolvableOperator.scaleMap_embed, map_sub]
  rfl

/-- **The equation of a trajectory**: tested against smooth fields it solves the equation of the
extended Hessian at `β` with the field `Φ` and the forcing by gauge fixing. -/
theorem isWeakPath_flowLine (h : IsFlowLine P π α γ A) (hα : IsConnection α)
    (hγ : IsConnection γ) (hβ : IsConnection β) (n : ℕ)
    {Φ : Completion (PairFields e) → Completion (PairFields e)}
    (hΦ : ∀ u, Φ ((solvableOperator_extendedHessianEnd hβ).embed n u) =
      (solvableOperator_extendedHessianEnd hβ).embed n (fieldTerm P π hβ u)) :
    IsWeakPath toCompletion (fun _ => -(toCompletion ∘ₗ extendedHessianEnd hβ)) 0
      (fun s => (solvableOperator_extendedHessianEnd hβ).embed n
          (formPart (extendedHessianEnd hβ
              (formField e (A s - β) (IsFlowLine.isConnection_sub h hβ s))) -
            extendedHessianEnd hβ (formField e (A s - β) (IsFlowLine.isConnection_sub h hβ s))) -
        -Φ ((solvableOperator_extendedHessianEnd hβ).embed n
          (formField e (A s - β) (IsFlowLine.isConnection_sub h hβ s))))
      fun s => (solvableOperator_extendedHessianEnd hβ).embed n
        (formField e (A s - β) (IsFlowLine.isConnection_sub h hβ s)) := fun ψ t => by
  set hT := solvableOperator_extendedHessianEnd (e := e) hβ
  set q := formField e (A t - β) (IsFlowLine.isConnection_sub h hβ t)
  refine ((hasDerivAt_flowLine h hα hγ hβ n t).inner ℝ
    (hasDerivAt_const t (toCompletion ψ))).congr_deriv ?_
  have hv : formField e (vectorField P π (A t)) (isConnection_vectorField P π (h.1 t)) =
      formPart (extendedHessianEnd hβ q) - extendedHessianEnd hβ q +
        (extendedHessianEnd hβ q + fieldTerm P π hβ q) := toPair_injective <| by
    rw [map_add, map_sub, toPair_formPart, toPair_extendedHessianEnd_add_fieldTerm,
      toPair_extendedHessianEnd, toPair_formField, toPair_formField, add_sub_cancel]
    refine Prod.ext (by simp) (funext fun a => funext fun x => ?_)
    simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact add_zero (0 : ℍ[ℝ])
  have hsym : ⟪hT.embed n q, (-(toCompletion ∘ₗ extendedHessianEnd hβ)) ψ⟫ =
      -⟪hT.embed n (extendedHessianEnd hβ q), toCompletion ψ⟫ := by
    show ⟪hT.embed n q, -((extendedHessianEnd hβ ψ : PairFields e) : Completion (PairFields e))⟫ =
      -⟪hT.embed n (extendedHessianEnd hβ q), ((ψ : PairFields e) : Completion (PairFields e))⟫
    rw [inner_neg_right, SolvableOperator.embed_apply, SolvableOperator.embed_apply,
      Completion.inner_coe, Completion.inner_coe, ← hT.isSymmetric, hT.apply_shiftEquiv_pow]
  simp only [inner_zero_right, zero_add, Pi.zero_apply, zero_apply, inner_zero_left, sub_zero,
    sub_neg_eq_add, hΦ, ← map_add, hv]
  rw [eq_comm]
  refine (congrArg₂ (· - ·) rfl hsym).trans ?_
  rw [sub_neg_eq_add, ← inner_add_left, ← map_add]
  refine congrArg (fun z : PairFields e => ⟪hT.embed n z, toCompletion ψ⟫) ?_
  abel

end FarTopology.InstantonClosed

end
