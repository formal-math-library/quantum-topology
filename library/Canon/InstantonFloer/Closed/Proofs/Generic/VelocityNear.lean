/-
Near classes of trajectories are read by near points of the model.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.SliceNear
import Canon.InstantonFloer.Closed.Proofs.Generic.TrajectoryPieces
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityZero

/-!
# Near trajectories in the model

The distance of two points of the model which read trajectories is bounded by the distance of the
early ends with two derivatives and, with the weight, that of the velocities and their derivatives
in the time with three.  A trajectory of a piece for a near perturbation whose class is near that
of `u` is near `u` with weights in a gauge; a small further gauge moves its early end into the
slice at that of `u`, and then it is read by a point near that reading `u`.

## Main results

* `FarTopology.InstantonClosed.VelocityModel.exists_norm_sub_reads_le`: the distance of readings.
* `FarTopology.InstantonClosed.exists_nhds_trajectoryClass_reads`: near classes give near zeros.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π q : P.Element} {α β : Form M} {A u v : ℝ → Form M} {k : ℕ}

omit [ConnectedSpace M] in
/-- An order of the field of a form is bounded by the jets of its components. -/
theorem exists_norm_embed_formField_le (hα : IsConnection α) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Form M) (hb : IsConnection b),
      ‖(solvableOperator_extendedHessianEnd hα).embed n (formField e b hb)‖ ≤
        C * ∑ a, jetNorm e.toFun n (b a) := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hα
  obtain ⟨B, hB, hle⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hY hD
    (solvableOperator_extendedHessianEnd hα) n
  set L := ∑ i : Fin 4, ‖componentInclusion i‖
  refine ⟨B * L, by positivity, fun b hb => ?_⟩
  rw [SolvableOperator.norm_embed, mul_assoc]
  refine (hle _).trans (mul_le_mul_of_nonneg_left ?_ hB)
  have hc : ∀ i a, jetNorm e.toFun n (fun x => componentInclusion i (b a x)) ≤
      L * jetNorm e.toFun n (b a) := fun i a =>
    (jetNorm_clm_le e.isFrame _ n (hb a).1).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i : Fin 4 => ‖componentInclusion i‖)
        (fun i _ => norm_nonneg _) (Finset.mem_univ i)) (jetNorm_nonneg _ _))
  have hs : ∀ i a, ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues) ∞ fun x =>
      componentInclusion i (b a x) := fun i a => (componentInclusion i).contMDiff.comp (hb a).1
  rw [coe_formField, Fin.sum_univ_three, mul_add, mul_add]
  exact (jetNorm_add_le (F := imaginaryValues) e.isFrame n ((hs 1 0).add (hs 2 1)) (hs 3 2)).trans
    (add_le_add ((jetNorm_add_le (F := imaginaryValues) e.isFrame n (hs 1 0) (hs 2 1)).trans
      (add_le_add (hc 1 0) (hc 2 1))) (hc 3 2))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The iterated velocities of a path of connections are connections. -/
theorem isConnection_formVelocity_iterate (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t))
    (j : ℕ) (t : ℝ) : IsConnection (formVelocity^[j] A t) := by
  induction j generalizing t with
  | zero => exact hA' t
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact isConnection_formVelocity (isSmoothPath_formVelocity_iterate hA j) ih t

omit [ConnectedSpace M] in
/-- Along a trajectory the Hessian moves the velocity to the second velocity. -/
theorem hessianEnd_vectorField (h : IsFlowLine P π α β A) (t : ℝ) :
    hessianEnd P π (h.1 t) (formField e (vectorField P π (A t))
        (isConnection_vectorField P π (h.1 t))) =
      formField e (formVelocity^[2] A t)
        (isConnection_formVelocity_iterate (isSmoothPath_of_isFlowLine h) h.1 2 t) := by
  refine toPair_injective ?_
  have hv : velocity A = fun s => ((0 : M → ℍ[ℝ]), vectorField P π (A s)) := funext fun s =>
    Prod.ext rfl (formVelocity_of_isFlowLine h s)
  have hlin := congrFun (linearizedOperator_velocity h) t
  rw [linearizedOperator, hv, Pi.zero_apply, sub_eq_zero] at hlin
  rw [toPair_hessianEnd, toPair_formField, toPair_formField, ← hlin]
  refine Prod.ext (funext fun x => deriv_const _ _) (funext fun a => funext fun x => ?_)
  show deriv (fun s => vectorField P π (A s) a x) t = deriv (fun s => formVelocity A s a x) t
  simp only [formVelocity_of_isFlowLine h]

/-- The velocities of a trajectory of a piece decay with all derivatives in every gauge. -/
theorem exists_velocity_decay_of_piece (hv : v ∈ trajectoryPiece P k q) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t a x, ∀ w : List (Fin 3), w.length ≤ n →
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (fun r => gaugeTransform e g (v r)) t a) x‖ ≤
        C * Real.exp (-(12 * (k + 1) : ℝ)⁻¹ * |t|) := by
  obtain ⟨D, C, hDC⟩ := exists_gauge_decay_of_piece P k ‖q‖
  obtain ⟨g₀, hg₀, -, hC⟩ := hDC q le_rfl v hv
  obtain ⟨_, -, _, -, hl, -⟩ := hv
  have hh := mul_mem_gaugeGroup (star_mem_gaugeGroup hg₀) hg
  obtain ⟨U, hU, hconj⟩ := exists_norm_iteratedDeriv_mul_le e n _ _ (star_mem_gaugeGroup hh).1 hh.1
  set W := (List.finite_length_le (Fin 3) n).toFinset
  refine ⟨U * ∑ w ∈ W, |C j w|, by positivity, fun t a x w hw => ?_⟩
  have hs := isSmoothPath_of_isFlowLine hl
  have hs₀ := (isSmoothPath_gaugeTransform (e := e) hs hg₀).1
  rw [show formVelocity^[j + 1] (fun r => gaugeTransform e g (v r)) t a = fun y =>
      star (star (g₀ y) * g y) *
        formVelocity^[j + 1] (fun r => gaugeTransform e g₀ (v r)) t a y *
          (star (g₀ y) * g y) from by
    funext y
    rw [formVelocity_iterate_gaugeTransform hs hg, formVelocity_iterate_gaugeTransform hs hg₀]
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (g₀ y) (star (g₀ y)), mul_star_of_mem_gaugeGroup hg₀, one_mul,
      ← mul_assoc (g₀ y) (star (g₀ y)), mul_star_of_mem_gaugeGroup hg₀, one_mul], mul_assoc U]
  refine hconj _ _ (contMDiff_slice (isSmoothPath_formVelocity_iterate hs₀ (j + 1) a) t)
    (by positivity) (fun w' hw' y => (hC j w' t a y).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun w => |C j w|)
        (fun _ _ => abs_nonneg _) ((List.finite_length_le (Fin 3) n).mem_toFinset.2 hw')))
      (Real.exp_pos _).le)) w hw x

/-- A trajectory of a piece has in every gauge weighted bounded velocity at the piece's rate. -/
theorem isBddPairPath_weight_vectorField_of_piece (hv : v ∈ trajectoryPiece P k q) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hα : IsConnection α) (hβ : IsConnection β)
    (h : IsFlowLine P q α β fun t => gaugeTransform e g (v t)) :
    IsBddPairPath e fun t => Real.exp (weightExponent (-(12 * (k + 1) : ℝ)⁻¹)
      (12 * (k + 1) : ℝ)⁻¹ t) •
        ((0 : M → ℍ[ℝ]), vectorField P q (gaugeTransform e g (v t))) := by
  set δ : ℝ := (12 * (k + 1) : ℝ)⁻¹
  have hδ : 0 < δ := by positivity
  have hu := (isBddPairPath_sub_of_isFlowLine h hα hβ hα).timeDeriv
  have heq : timeDeriv (fun r => ((0 : M → ℍ[ℝ]), gaugeTransform e g (v r) - α)) =
      fun t => ((0 : M → ℍ[ℝ]), vectorField P q (gaugeTransform e g (v t))) :=
    (timeDeriv_iterate_sub _ α 0).trans (funext fun t => by
      rw [zero_add, Function.iterate_one, formVelocity_of_isFlowLine h])
  rw [isBddPairPath_exp_smul_iff]
  have h2 := isBddPairPath_iff.1 hu
  rw [heq] at h2
  refine ⟨h2.1, h2.2.1, fun j w => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_velocity_decay_of_piece hv hg j w.length
  refine ⟨C * Real.exp δ, fun t _ x => ?_⟩
  rw [← heq, ← Function.iterate_succ_apply, timeDeriv_iterate_sub]
  have hle : C * Real.exp (-δ * |t|) ≤
      C * Real.exp δ * Real.exp (-weightExponent (-δ) δ t) := by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
    rcases le_total t 0 with ht | ht
    · have := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -δ) (b := δ) ht)
      rw [abs_of_nonpos ht, abs_neg, abs_of_pos hδ] at *
      linarith
    · have := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := -δ) (b := δ) ht)
      rw [abs_of_nonneg ht, abs_of_pos hδ] at *
      linarith
  refine ⟨?_, fun a => (hC t a x w le_rfl).trans hle⟩
  show ‖e.iteratedDeriv w (0 : M → ℍ[ℝ]) x‖ ≤ _
  rw [iteratedDeriv_zero_apply, Pi.zero_apply, norm_zero]
  positivity

/-- A gauge near one moves a form little. -/
theorem exists_norm_gaugeTransform_one_add_le (e : OrientedFrame o) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ y : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ y →
      (fun x => 1 + y x) ∈ gaugeGroup M → ∀ (B : Form M) (a : Fin 3) (x : M),
        ‖gaugeTransform e (fun x => 1 + y x) B a x - B a x‖ ≤
          S * jetNorm e.toFun 3 y * (2 * ‖B a x‖ + 1) := by
  obtain ⟨S, hS, hSb⟩ :=
    exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  refine ⟨S, hS, fun y hy hg B a x => ?_⟩
  have hu : ‖y x‖ ≤ S * jetNorm e.toFun 3 y :=
    (hSb _ hy x).trans (mul_le_mul_of_nonneg_left (jetNorm_mono (by norm_num) _) hS)
  have hd : ‖e.deriv a y x‖ ≤ S * jetNorm e.toFun 3 y :=
    (hSb _ (e.contMDiff_deriv a hy) x).trans
      (mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le 2 _ a) hS)
  have hder : e.deriv a (fun x => 1 + y x) x = e.deriv a y x := by
    rw [e.deriv_fun_add a mdifferentiableAt_const (hy.mdifferentiableAt (by simp))]
    simp [OrientedFrame.deriv, Manifold.frameDeriv_fun_const]
  have h1 : star (1 + y x) * (1 + y x) = 1 := star_mul_of_mem_gaugeGroup hg x
  have hn : ‖star (1 + y x)‖ = 1 := by rw [norm_star]; exact hg.2 x
  rw [show gaugeTransform e (fun x => 1 + y x) B a x - B a x =
      star (1 + y x) * (B a x * y x - y x * B a x) + star (1 + y x) * e.deriv a y x by
    simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, hder]
    rw [show B a x * y x - y x * B a x = B a x * (1 + y x) - (1 + y x) * B a x by noncomm_ring,
      mul_sub, ← mul_assoc _ (1 + y x) (B a x), h1, one_mul, mul_assoc]
    abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hn, one_mul, one_mul]
  have := norm_sub_le (B a x * y x) (y x * B a x)
  simp only [norm_mul] at this
  nlinarith [mul_le_mul_of_nonneg_left hu (norm_nonneg (B a x))]

namespace VelocityModel

variable {hα : IsConnection α} {r : ℝ}

omit [ConnectedSpace M] in
/-- **The distance of two readings of trajectories** is bounded by those of the early ends and of
the weighted velocities. -/
theorem exists_norm_sub_reads_le (m : VelocityModel P hα r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q q' : P.Element} {α' β' α'' β'' : Form M} {A A' : ℝ → Form M}
      (h : IsFlowLine P q α' β' A) (h' : IsFlowLine P q' α'' β'' A'),
      IsConnection α' → IsConnection β' → IsConnection α'' → IsConnection β'' →
      ∀ w w', m.Reads A h.1 w → m.Reads A' h'.1 w' → ∀ E : ℝ, 0 ≤ E →
        (∀ a, jetNorm e.toFun 2 ((α'' - α') a) ≤ E) →
        (∀ j < 2, ∀ t a, Real.exp (weightLog r t) * jetNorm e.toFun 3
          (formVelocity^[j + 1] A' t a - formVelocity^[j + 1] A t a) ≤ E) →
        ‖w' - w‖ ≤ K * E := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_embed_formField_le (e := e) hα 2
  obtain ⟨C₃, hC₃, h₃⟩ := exists_norm_embed_formField_le (e := e) hα 3
  set L := SolvableOperator.scaleMap (hT.isScaleBounded_self 2)
  refine ⟨3 * C₂ * (|r| + |m.σ| + 1) + 3 * (‖L‖ * C₃), by positivity,
    fun {q q' α' β' α'' β'' A A'} h h' hα' hβ' hα'' hβ'' w w' hw hw' E hE hends hvel => ?_⟩
  have hsum : ∀ {f : Fin 3 → ℝ}, (∀ a, f a ≤ E) → ∑ a, f a ≤ 3 * E := fun hf =>
    (Finset.sum_le_sum fun a _ => hf a).trans_eq (by simp)
  rw [Prod.norm_def]
  refine max_le ?_ ((BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_)
  · rw [Prod.fst_sub, hw'.fst_eq h' hα'' hβ'', hw.fst_eq h hα' hβ', ← map_sub,
      show formField e (α'' - α) (hα''.sub hα) - formField e (α' - α) (hα'.sub hα) =
        formField e (α'' - α') (hα''.sub hα') from toPair_injective (by
          simp only [map_sub, toPair_formField, Prod.mk_sub_mk, sub_self,
            sub_sub_sub_cancel_right])]
    refine (h₂ _ _).trans ((mul_le_mul_of_nonneg_left (hsum hends) hC₂).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hC₂ hE) (add_nonneg (abs_nonneg r) (abs_nonneg m.σ)),
      mul_nonneg (mul_nonneg (norm_nonneg L) hC₃) hE]
  · have hc := isConnection_formVelocity_iterate (isSmoothPath_of_isFlowLine h) h.1
    have hc' := isConnection_formVelocity_iterate (isSmoothPath_of_isFlowLine h') h'.1
    have hv : ∀ {p : P.Element} {γ γ' : Form M} {B : ℝ → Form M} (hB : IsFlowLine P p γ γ' B),
        formField e (vectorField P p (B t)) (isConnection_vectorField P p (hB.1 t)) =
          formField e (formVelocity^[1] B t)
            (isConnection_formVelocity_iterate (isSmoothPath_of_isFlowLine hB) hB.1 1 t) :=
      fun hB => toPair_injective (by
        simp only [toPair_formField, Function.iterate_one, formVelocity_of_isFlowLine hB])
    rw [Prod.snd_sub, BoundedContinuousFunction.sub_apply, hw'.snd_eq h' hα'' hβ'',
      hw.snd_eq h hα' hβ', hessianEnd_vectorField h', hessianEnd_vectorField h, hv h', hv h,
      ← smul_sub, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    set c := r * Real.tanh t - m.σ
    set D₁ := formField e (formVelocity^[1] A' t - formVelocity^[1] A t)
      ((hc' 1 t).sub (hc 1 t))
    set D₂ := formField e (formVelocity^[2] A' t - formVelocity^[2] A t)
      ((hc' 2 t).sub (hc 2 t))
    have hd : ∀ (j : ℕ) (hj : IsConnection (formVelocity^[j] A' t - formVelocity^[j] A t)),
        formField e (formVelocity^[j] A' t) (hc' j t) -
          formField e (formVelocity^[j] A t) (hc j t) = formField e _ hj := fun j hj =>
      toPair_injective (by simp only [map_sub, toPair_formField, Prod.mk_sub_mk, sub_self])
    rw [← map_sub, show ∀ X X' Y Y' : PairFields e, c • X' + Y' - extendedHessianEnd hα X' -
      (c • X + Y - extendedHessianEnd hα X) =
        c • (X' - X) + (Y' - Y) - extendedHessianEnd hα (X' - X) from fun X X' Y Y' => by
        rw [map_sub, smul_sub]; abel, hd 1 ((hc' 1 t).sub (hc 1 t)),
      hd 2 ((hc' 2 t).sub (hc 2 t))]
    simp only [map_add, map_sub, map_smul]
    rw [← SolvableOperator.scaleMap_embed (hT.isScaleBounded_self 2) D₁]
    set x := Real.exp (weightLog r t)
    have hx : 0 ≤ x := (Real.exp_pos _).le
    have hj₁ : x * ∑ a, jetNorm e.toFun 3 (formVelocity^[1] A' t a - formVelocity^[1] A t a) ≤
        3 * E := by
      rw [Finset.mul_sum]
      exact hsum fun a => hvel 0 (by norm_num) t a
    have hj₂ : x * ∑ a, jetNorm e.toFun 3 (formVelocity^[2] A' t a - formVelocity^[2] A t a) ≤
        3 * E := by
      rw [Finset.mul_sum]
      exact hsum fun a => hvel 1 (by norm_num) t a
    have hn₁ : ‖hT.embed 2 D₁‖ ≤
        C₂ * ∑ a, jetNorm e.toFun 3 (formVelocity^[1] A' t a - formVelocity^[1] A t a) :=
      (h₂ _ _).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a _ => jetNorm_mono (by norm_num) _) hC₂)
    have hn₂ : ‖hT.embed 2 D₂‖ ≤
        C₂ * ∑ a, jetNorm e.toFun 3 (formVelocity^[2] A' t a - formVelocity^[2] A t a) :=
      (h₂ _ _).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a _ => jetNorm_mono (by norm_num) _) hC₂)
    have hn₃ : ‖L (hT.embed (2 + 1) D₁)‖ ≤
        ‖L‖ * (C₃ * ∑ a, jetNorm e.toFun 3 (formVelocity^[1] A' t a - formVelocity^[1] A t a)) :=
      L.le_opNorm_of_le (h₃ _ _)
    have hc0 : |c| ≤ |r| + |m.σ| := (abs_sub _ _).trans (add_le_add (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_tanh_lt_one t).le) le_rfl)
    calc x * ‖c • hT.embed 2 D₁ + hT.embed 2 D₂ - L (hT.embed (2 + 1) D₁)‖
        ≤ x * (|c| * ‖hT.embed 2 D₁‖ + ‖hT.embed 2 D₂‖ + ‖L (hT.embed (2 + 1) D₁)‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (le_of_eq ?_) le_rfl)) le_rfl)) hx
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (|r| + |m.σ|) * (C₂ * (3 * E)) + C₂ * (3 * E) + ‖L‖ * (C₃ * (3 * E)) := by
          rw [mul_add, mul_add]
          refine add_le_add (add_le_add ?_ ?_) ?_
          · rw [mul_left_comm]
            refine mul_le_mul hc0 ((mul_le_mul_of_nonneg_left hn₁ hx).trans ?_) (by positivity)
              (by positivity)
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left hj₁ hC₂
          · refine (mul_le_mul_of_nonneg_left hn₂ hx).trans ?_
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left hj₂ hC₂
          · refine (mul_le_mul_of_nonneg_left hn₃ hx).trans ?_
            rw [mul_left_comm, mul_left_comm x]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj₁ hC₃) (norm_nonneg L)
      _ = (3 * C₂ * (|r| + |m.σ| + 1) + 3 * (‖L‖ * C₃)) * E := by ring

end VelocityModel

/-- **Near classes give near zeros.**  For a small weight a trajectory of the piece for a near
perturbation whose class is near that of `u` starts, in a gauge, in the slice at the early end of
`u`, is read by a point of the model near that reading `u`, and is uniformly near `u`. -/
theorem exists_nhds_trajectoryClass_reads (hu : u ∈ trajectoryPiece P k π)
    (h : IsFlowLine P π α β u) (hα : IsConnection α) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → ∀ (m : VelocityModel P hα r) w, m.Reads u h.1 w →
      ∀ O ∈ 𝓝 (π, w), ∀ ε > 0, ∃ N ∈ 𝓝 (trajectoryClass e u), ∀ᶠ q in 𝓝 π,
        ∀ v ∈ trajectoryPiece P k q, trajectoryClass e v ∈ N →
          ∃ g ∈ gaugeGroup M, ∃ α' ∈ criticalSet P q, ∃ β' ∈ criticalSet P q,
            ∃ (h' : IsFlowLine P q α' β' fun t => gaugeTransform e g (v t))
              (w' : Completion (PairFields e) × VelocityPaths e),
              covAdjoint e α (α' - α) = 0 ∧ (q, w') ∈ O ∧ m.Reads _ h'.1 w' ∧
                ∀ t a x, ‖gaugeTransform e g (v t) a x - u t a x‖ < ε := by
  obtain ⟨α₀, hα₀, β₀, hβ₀, hl, -⟩ := id hu
  obtain ⟨rfl, rfl⟩ := ends_eq_of_isFlowLine hl h
  obtain ⟨ρ, hρ, hclose⟩ := exists_nhds_trajectoryClass_close k hu
  set δ : ℝ := (12 * (k + 1) : ℝ)⁻¹ with hδdef
  have hδ : 0 < δ := by positivity
  refine ⟨min ρ δ, lt_min hρ hδ, fun r hr hr₀ m w hw O hO ε hε => ?_⟩
  have hrρ : r < ρ := hr₀.trans_le (min_le_left _ _)
  have hrδ : r < δ := hr₀.trans_le (min_le_right _ _)
  -- the constants
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨K, hK, hdist⟩ := m.exists_norm_sub_reads_le
  obtain ⟨S, hS, hmove⟩ := exists_norm_gaugeTransform_one_add_le e
  have hone : ∀ t, gaugeTransform e (fun _ => 1) (u t) = u t := fun t => gaugeTransform_const_one _
  obtain ⟨V, hV, hsup⟩ := exists_jetNorm_le_of_sup (e := e) 3
  obtain ⟨C₁, hC₁, hdec₁⟩ := exists_velocity_decay_of_piece hu one_mem_gaugeGroup 0 3
  obtain ⟨C₂, hC₂, hdec₂⟩ := exists_velocity_decay_of_piece hu one_mem_gaugeGroup 1 3
  simp only [hone] at hdec₁ hdec₂
  have hU : ∀ j < 2, ∀ t a, Real.exp (weightLog r t) *
      jetNorm e.toFun 3 (formVelocity^[j + 1] u t a) ≤ V * (C₁ + C₂) := by
    intro j hj t a
    have hdec : ∀ w : List (Fin 3), w.length ≤ 3 → ∀ x,
        ‖e.iteratedDeriv w (formVelocity^[j + 1] u t a) x‖ ≤
          (C₁ + C₂) * Real.exp (-δ * |t|) := fun w hw x => by
      interval_cases j
      · exact (hdec₁ t a x w hw).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hC₂) (Real.exp_pos _).le)
      · exact (hdec₂ t a x w hw).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hC₁) (Real.exp_pos _).le)
    refine (mul_le_mul_of_nonneg_left (hsup _ _ (by positivity) hdec) (Real.exp_pos _).le).trans ?_
    calc Real.exp (weightLog r t) * (V * ((C₁ + C₂) * Real.exp (-δ * |t|)))
        = V * (C₁ + C₂) * (Real.exp (weightLog r t) * Real.exp (-δ * |t|)) := by ring
      _ ≤ V * (C₁ + C₂) :=
          mul_le_of_le_one_right (by positivity) (exp_weightLog_mul_exp_le hr.le hrδ.le t)
  obtain ⟨U₀, hU₀⟩ := (isBddPairPath_sub_of_isFlowLine h hα hβ₀.1
    (c := 0) fun _ => ⟨contMDiff_const, fun _ => rfl⟩).exists_bound 0 []
  have hsize : ∀ t a x, ‖u t a x‖ ≤ |U₀| := fun t a x => by
    simpa [OrientedFrame.iteratedDeriv] using ((hU₀ t x).2 a).trans (le_abs_self U₀)
  set E := min (η / (K + 1)) (ε / (3 * (S * (2 * (|U₀| + 1) + 1) + 1)))
  have hE : 0 < E := lt_min (by positivity) (by positivity)
  obtain ⟨ε₀, hε₀, hgauge⟩ := exists_gauge_slice_near hα₀ (isEndPath_of_isFlowLine h) hr.le hrρ.le
    (by positivity) hU hE
  obtain ⟨N, hN, hNb⟩ := hclose 3 (min ε₀ (min 1 (ε / 2))) (by positivity)
  refine ⟨N, hN, ?_⟩
  filter_upwards [hNb, Metric.ball_mem_nhds π hη] with q hq hqπ v hv hvN
  obtain ⟨g₁, hg₁, hg₁b⟩ := hq v hv hvN
  obtain ⟨αv, hαv, βv, hβv, hlv, -⟩ := id hv
  have h₁ := isFlowLine_gaugeTransform hg₁ hαv.1 hβv.1 hlv
  have hα₁ := gaugeTransform_mem_criticalSet P q hg₁ hαv
  obtain ⟨y, hy, hg₂, hy3, hco, hyb, hyv⟩ := hgauge (isEndPath_of_isFlowLine h₁) hα₁.1
    fun t i x l hl => ⟨fun j hj => ((hg₁b t i x l hl).1 j hj).trans (min_le_left _ _),
      (hg₁b t i x l hl).2.trans (min_le_left _ _)⟩
  have hg := mul_mem_gaugeGroup hg₁ hg₂
  have hmul : ∀ B, gaugeTransform e (fun x => g₁ x * (1 + y x)) B =
      gaugeTransform e (fun x => 1 + y x) (gaugeTransform e g₁ B) :=
    gaugeTransform_mul e hg₁ hg₂
  have hα' := gaugeTransform_mem_criticalSet P q hg₂ hα₁
  have hβ' := gaugeTransform_mem_criticalSet P q hg₂ (gaugeTransform_mem_criticalSet P q hg₁ hβv)
  have h' : IsFlowLine P q (gaugeTransform e (fun x => 1 + y x) (gaugeTransform e g₁ αv))
      (gaugeTransform e (fun x => 1 + y x) (gaugeTransform e g₁ βv))
      fun t => gaugeTransform e (fun x => g₁ x * (1 + y x)) (v t) := by
    simp only [hmul]
    exact isFlowLine_gaugeTransform hg₂ hα₁.1 (gaugeTransform_mem_criticalSet P q hg₁ hβv).1 h₁
  obtain ⟨w', hw'⟩ := m.exists_reads h' hα'.1 hβ'.1 hr.le hrδ
    (isBddPairPath_weight_vectorField_of_piece hv hg hα'.1 hβ'.1 h')
  refine ⟨_, hg, _, hα', _, hβ', h', w', hco, hball ?_, hw', fun t a x => ?_⟩
  · -- the readings are near
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt (by simpa using hqπ) ?_
    rw [dist_eq_norm]
    refine (hdist h h' hα hβ₀.1 hα'.1 hβ'.1 w w' hw hw' E hE.le
      (fun a => (jetNorm_mono (by norm_num) _).trans (hyb a)) fun j hj t a => ?_).trans_lt ?_
    · simp only [hmul]
      exact hyv j hj t a
    · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hK).trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
  · -- the trajectories are uniformly near
    rw [hmul]
    have h1 := hmove y hy hg₂ (gaugeTransform e g₁ (v t)) a x
    have h2 : ‖gaugeTransform e g₁ (v t) a x - u t a x‖ ≤ min ε₀ (min 1 (ε / 2)) :=
      (hg₁b t a x [] (Nat.zero_le 3)).2
    have h3 : min ε₀ (min 1 (ε / 2)) ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h4 : E ≤ ε / (3 * (S * (2 * (|U₀| + 1) + 1) + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h4
    have h6 : min ε₀ (min 1 (ε / 2)) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h5 : ‖gaugeTransform e g₁ (v t) a x‖ ≤ |U₀| + 1 := by
      linarith [norm_le_norm_add_norm_sub' (gaugeTransform e g₁ (v t) a x) (u t a x), hsize t a x]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (gaugeTransform e g₁ (v t) a x) _).trans_lt ?_
    nlinarith [h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hy3 hS)
      (by linarith : 2 * ‖gaugeTransform e g₁ (v t) a x‖ + 1 ≤ 2 * (|U₀| + 1) + 1)
      (by positivity) (by positivity))]

end FarTopology.InstantonClosed

end
