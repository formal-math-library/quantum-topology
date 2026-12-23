/-
Coclosed forms with small perturbed curl are near forms bounded in every order.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingFields
import Canon.InstantonFloer.Closed.Proofs.Trajectory.FrameInterior
import Canon.Lemmas.InstantonFloer.Closed.LoopPullbackNorm

/-!
# Smooth companions of coclosed forms

Let `B` be a coclosed form, bounded in square mean, and `π` a bounded perturbation.  Above a high
window of the signature operator the gradient is a contraction in square mean, so finitely many
steps of the fixed point iteration, started at the projection of `B` to the window, come as near
to `B` as `* dB + grad π B` is small.  The steps are bounded in every order: the first order grows
like the root of the second, and from the second order on the elliptic estimate applies.

* `FarTopology.InstantonClosed.exists_windowSplit`: the split along a window.
* `FarTopology.InstantonClosed.exists_jetNorm_iterate_le`: the steps are bounded in every order.
* `FarTopology.InstantonClosed.exists_smoothCompanion`: the companions.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Window

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- **The split along a window**: every vector lies in the window up to the inverse of `T` off
the window, which is at most `1 / s`, applied to its image. -/
theorem exists_windowSplit (hT : SpectralFlow.SolvableOperator T) {s : ℝ} (hs : 0 < s) :
    ∃ (W : Submodule ℝ S) (Q : End ℝ S), FiniteDimensional ℝ W ∧
      (∀ y, y - T (Q y) ∈ W ∧ ‖y - T (Q y)‖ ≤ ‖y‖) ∧ (∀ y, s * ‖Q y‖ ≤ ‖y‖) ∧
      ∀ u, u - Q (T u) ∈ W ∧ ‖u - Q (T u)‖ ≤ ‖u‖ := by
  obtain ⟨W, Q, hW, hTW, hsym, hperp, hdiff, hQ⟩ := exists_windowInverse hT 0 hs
  have hmem : ∀ y, y - T (Q y) ∈ W := fun y => by
    simpa using W.neg_mem (hdiff y)
  have hTperp : ∀ y, T (Q y) ∈ Wᗮ := fun y w hw => by
    rw [← hT.isSymmetric w (Q y)]
    exact Submodule.inner_right_of_mem_orthogonal (hTW w hw) (hperp y)
  have hle : ∀ a ∈ W, ∀ b ∈ Wᗮ, ‖a‖ ≤ ‖a + b‖ := fun a ha b hb => by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [norm_add_sq_real, Submodule.inner_right_of_mem_orthogonal ha hb]
    nlinarith [sq_nonneg ‖b‖]
  have hmem' : ∀ u, u - Q (T u) ∈ W := fun u => by
    rw [← W.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro v hv
    have hTQ : T (Q v) = v := (sub_eq_zero.1 (inner_self_eq_zero.1
      (Submodule.inner_right_of_mem_orthogonal (hmem v) (sub_mem hv (hTperp v))))).symm
    rw [inner_sub_right, ← hsym, ← hT.isSymmetric, hTQ, sub_self]
  refine ⟨W, Q, hW, fun y => ⟨hmem y, ?_⟩, fun y => ?_, fun u => ⟨hmem' u, ?_⟩⟩
  · simpa using hle _ (hmem y) _ (hTperp y)
  · have h := hQ 0 y
    rw [pow_zero, ← div_eq_inv_mul, le_div_iff₀ hs] at h
    simpa [mul_comm] using h
  · simpa using hle _ (hmem' u) _ (hperp (T u))

end Window

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [T2Space M] in
/-- On a finite dimensional space of fields every jet norm of a linear image is bounded by the
square mean. -/
theorem exists_jetNorm_map_le (W : Submodule ℝ (PairFields e)) [FiniteDimensional ℝ W]
    (L : PairFields e →ₗ[ℝ] PairFields e) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ W, jetNorm e.toFun j ⇑(L w) ≤ C * ‖w‖ := by
  set b := stdOrthonormalBasis ℝ W
  set c := fun i => jetNorm e.toFun j ⇑(L (b i))
  refine ⟨∑ i, c i, Finset.sum_nonneg fun _ _ => jetNorm_nonneg _ _, fun w hw => ?_⟩
  have hsum : ∀ (s : Finset (Fin (finrank ℝ W))) (r : Fin (finrank ℝ W) → ℝ),
      jetNorm e.toFun j ⇑(∑ i ∈ s, r i • L (b i)) ≤ ∑ i ∈ s, |r i| * c i := fun s r => by
    induction s using Finset.induction with
    | empty =>
      have h0 := jetNorm_const_smul (0 : ℝ) j (FrameFields.contMDiff (L w)) e.isFrame
      rw [zero_smul, abs_zero, zero_mul] at h0
      simpa using h0.le
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, FrameFields.coe_add]
      refine (jetNorm_add_le e.isFrame j (r a • L (b a)).contMDiff
        (FrameFields.contMDiff _)).trans (add_le_add (le_of_eq ?_) ih)
      rw [FrameFields.coe_smul, jetNorm_const_smul _ j (FrameFields.contMDiff _) e.isFrame]
  have hrep : w = ∑ i, ⟪b i, (⟨w, hw⟩ : W)⟫ • (b i : PairFields e) := by
    conv_lhs => rw [show w = ((⟨w, hw⟩ : W) : PairFields e) from rfl,
      ← b.sum_repr' ⟨w, hw⟩]
    simp
  rw [Finset.sum_mul]
  conv_lhs => rw [hrep, map_sum]
  simp only [map_smul]
  refine (hsum _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_comm (c i)]
  refine mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans_eq ?_) (jetNorm_nonneg _ _)
  rw [b.orthonormal.1 i, one_mul]
  rfl

omit [T2Space M] in
/-- The form of a field is bounded by the field in every order. -/
theorem exists_formJet_toPair_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PairFields e,
    formJet e m (toPair v).2 ≤ C * jetNorm e.toFun m ⇑v := by
  set pr : Fin 3 → imaginaryValues →L[ℝ] ℍ[ℝ] := fun a =>
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) a.succ).comp imaginaryValues.subtypeL
  refine ⟨∑ a, ‖pr a‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun v => ?_⟩
  rw [formJet, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => jetNorm_clm_le e.isFrame (pr a) m v.contMDiff

variable (P : PerturbationFamily e)

/-- The field of the gradient at the form of a field. -/
abbrev formPointField (π : P.Element) (v : PairFields e) : PairFields e :=
  formField e (P.gradient π (toPair v).2)
    (P.isConnection_gradient π (isSmoothPair_toPair v).2.2)

omit [T2Space M] in
/-- The gradient is bounded in square mean by a constant of the family and the perturbation. -/
theorem exists_norm_gradientField_le {N : ℝ} (hN : 0 ≤ N) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ π : P.Element, P.norm π ≤ N → ∀ A (hA : IsConnection A),
      ‖formField e (P.gradient π A) (P.isConnection_gradient π hA)‖ ≤ C := by
  obtain ⟨K, hK⟩ := P.exists_norm_gradient_le
  obtain ⟨Cv, hCv, hCvb⟩ := exists_norm_formField_apply_le (e := e)
  refine ⟨Cv * (|K| * N) * meanNorm e.toFun (fun _ : M => (1 : ℝ)),
    mul_nonneg (by positivity) ENNReal.toReal_nonneg, fun π hπ A hA => ?_⟩
  rw [FrameFields.norm_eq]
  refine meanNorm_le_mul e.isFrame continuous_const (by positivity) fun x => ?_
  rw [norm_one, mul_one]
  refine hCvb _ _ _ (fun a x => ?_) x
  exact ((hK π A hA a x).trans (mul_le_mul_of_nonneg_right (le_abs_self K)
    (tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)))).trans
      (mul_le_mul_of_nonneg_left hπ (abs_nonneg K))

/-- The elliptic estimate along one step of the iteration. -/
theorem exists_jetNorm_step_le {W : Submodule ℝ (PairFields e)} [FiniteDimensional ℝ W]
    {Q : End ℝ (PairFields e)}
    (hp : ∀ y, y - extendedHessianEnd (isConnection_trivial (M := M)) (Q y) ∈ W ∧
      ‖y - extendedHessianEnd (isConnection_trivial (M := M)) (Q y)‖ ≤ ‖y‖)
    {R Gm : ℝ} (hR : 0 ≤ R) (hGm : 0 ≤ Gm) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v₀ ∈ W, ‖v₀‖ ≤ R → ∀ b (hb : IsConnection b),
      ‖formField e b hb‖ ≤ Gm → jetNorm e.toFun (j + 1) ⇑(v₀ - Q (formField e b hb)) ≤
        C * (1 + formJet e j b + jetNorm e.toFun j ⇑(v₀ - Q (formField e b hb))) := by
  set h0 : IsConnection (0 : Form M) := isConnection_trivial
  set T := extendedHessianEnd (e := e) h0
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) h0
  obtain ⟨C, hC, hCb⟩ :=
    jetNorm_succ_le_of_diracType e.isFrame inner_imaginarySymbol imaginarySymbol_clifford hY j
  obtain ⟨c₁, hc₁, hc₁b⟩ := exists_jetNorm_map_le W T j
  obtain ⟨c₂, hc₂, hc₂b⟩ := exists_jetNorm_map_le W LinearMap.id j
  obtain ⟨F, hF, hFb⟩ := exists_jetNorm_formField_le_formJet (e := e) j
  refine ⟨C * (1 + c₁ * R + c₂ * Gm + F), by positivity, fun v₀ hv₀ hvR b hb hgm => ?_⟩
  set g := formField e b hb
  set w := v₀ - Q g
  refine (hCb _ w.contMDiff).trans ?_
  rw [← hD, show extendedHessianEnd h0 w = T v₀ + ((g - T (Q g)) - g) by
    show T w = _
    simp only [w, map_sub]
    abel, FrameFields.coe_add, FrameFields.coe_sub (g - T (Q g)) g, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have ha : 0 ≤ formJet e j b := formJet_nonneg _ _
  have hw : 0 ≤ jetNorm e.toFun j ⇑w := jetNorm_nonneg _ _
  have h1 : jetNorm e.toFun j ⇑(T v₀) ≤ c₁ * R :=
    (hc₁b v₀ hv₀).trans (mul_le_mul_of_nonneg_left hvR hc₁)
  have h2 : jetNorm e.toFun j ⇑(g - T (Q g)) ≤ c₂ * Gm :=
    (hc₂b (g - T (Q g)) (hp g).1).trans (mul_le_mul_of_nonneg_left ((hp g).2.trans hgm) hc₂)
  have h3 : jetNorm e.toFun j ⇑g ≤ F * formJet e j b := hFb b hb
  have h4 : jetNorm e.toFun j (⇑(T v₀) + (⇑(g - T (Q g)) - ⇑g)) ≤
      c₁ * R + (c₂ * Gm + F * formJet e j b) :=
    (jetNorm_add_le e.isFrame j (T v₀).contMDiff
      ((g - T (Q g)).contMDiff.sub g.contMDiff)).trans (add_le_add h1
        ((jetNorm_sub_le e.isFrame j (g - T (Q g)).contMDiff g.contMDiff).trans (add_le_add h2 h3)))
  have h5 : 0 ≤ (c₁ * R + c₂ * Gm) * (formJet e j b + jetNorm e.toFun j ⇑w) := by positivity
  have h6 : 0 ≤ F * (1 + jetNorm e.toFun j ⇑w) := by positivity
  nlinarith [h4, h5, h6, ha, hw]

/-- **The steps of the iteration are bounded in every order.** -/
theorem exists_jetNorm_iterate_le {W : Submodule ℝ (PairFields e)} [FiniteDimensional ℝ W]
    {Q : End ℝ (PairFields e)}
    (hp : ∀ y, y - extendedHessianEnd (isConnection_trivial (M := M)) (Q y) ∈ W ∧
      ‖y - extendedHessianEnd (isConnection_trivial (M := M)) (Q y)‖ ≤ ‖y‖)
    (hQ : ∀ y, ‖Q y‖ ≤ ‖y‖) {N R : ℝ} (hN : 0 ≤ N) (hR : 0 ≤ R) (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ π : P.Element, P.norm π ≤ N → ∀ v : ℕ → PairFields e,
      v 0 ∈ W → ‖v 0‖ ≤ R → (∀ k, v (k + 1) = v 0 - Q (formPointField P π (v k))) → ∀ k,
        jetNorm e.toFun j ⇑(v k) ≤ D := by
  obtain ⟨Gm, hGm, hGmb⟩ := exists_norm_gradientField_le P hN
  have hJ0 : ∀ u : PairFields e, jetNorm e.toFun 0 ⇑u = ‖u‖ := fun u =>
    (FrameFields.norm_eq u).symm
  obtain ⟨E, hE, hEb⟩ : ∃ E : ℝ, 0 ≤ E ∧ ∀ v ∈ W, ‖v‖ ≤ R → jetNorm e.toFun j ⇑v ≤ E := by
    obtain ⟨c, hc, hcb⟩ := exists_jetNorm_map_le W LinearMap.id j
    exact ⟨c * R, mul_nonneg hc hR,
      fun v hv hvR => (hcb v hv).trans (mul_le_mul_of_nonneg_left hvR hc)⟩
  induction j using Nat.strong_induction_on generalizing E with
  | _ j ih =>
  have hprev : ∀ i, i < j → ∃ D : ℝ, 0 ≤ D ∧ ∀ π : P.Element, P.norm π ≤ N →
      ∀ v : ℕ → PairFields e, v 0 ∈ W → ‖v 0‖ ≤ R →
        (∀ k, v (k + 1) = v 0 - Q (formPointField P π (v k))) → ∀ k, jetNorm e.toFun i ⇑(v k) ≤ D :=
    fun i hi => by
      obtain ⟨c, hc, hcb⟩ := exists_jetNorm_map_le W LinearMap.id i
      exact ih i hi (c * R) (mul_nonneg hc hR)
        fun v hv hvR => (hcb v hv).trans (mul_le_mul_of_nonneg_left hvR hc)
  match j with
  | 0 =>
    refine ⟨R + Gm, by positivity, fun π hπ v hv hvR hrec k => ?_⟩
    rw [hJ0]
    cases k with
    | zero => exact hvR.trans (le_add_of_nonneg_right hGm)
    | succ k =>
      rw [hrec]
      exact (norm_sub_le _ _).trans (add_le_add hvR ((hQ _).trans (hGmb π hπ _ (isSmoothPair_toPair (v k)).2.2)))
  | 1 =>
    obtain ⟨C, hC, hCb⟩ := exists_jetNorm_step_le hp hR hGm 0
    obtain ⟨D, hD0, hDb⟩ := hprev 0 (by omega)
    obtain ⟨V, hV, hVb⟩ := exists_formJet_le_jetNorm_formField (e := e) 0
    refine ⟨E + C * (1 + V * Gm + D), by positivity, fun π hπ v hv hvR hrec k => ?_⟩
    cases k with
    | zero => exact (hEb _ hv hvR).trans (le_add_of_nonneg_right (by positivity))
    | succ k =>
      have hstep := hCb _ hv hvR _ _ (hGmb π hπ (toPair (v k)).2 (isSmoothPair_toPair (v k)).2.2)
      rw [← hrec k] at hstep
      refine hstep.trans (le_add_of_nonneg_of_le hE ?_)
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_)
        (hDb π hπ v hv hvR hrec _)) hC
      refine (hVb _ (P.isConnection_gradient π (isSmoothPair_toPair (v k)).2.2)).trans
        (mul_le_mul_of_nonneg_left ?_ hV)
      rw [hJ0]
      exact hGmb π hπ _ (isSmoothPair_toPair (v k)).2.2
  | 2 =>
    obtain ⟨C, hC, hCb⟩ := exists_jetNorm_step_le hp hR hGm 1
    obtain ⟨D, hD0, hDb⟩ := hprev 1 (by omega)
    obtain ⟨A, hA, hAb⟩ := exists_formJet_one_gradient_le P
    obtain ⟨f₁, hf₁, hf₁b⟩ := exists_formJet_toPair_le (e := e) 1
    obtain ⟨f₂, hf₂, hf₂b⟩ := exists_formJet_toPair_le (e := e) 2
    set a := C * (1 + A * N + D) with ha
    set b := C * (A * N * √(f₁ * D * f₂)) with hb
    refine ⟨max E (2 * a + b ^ 2), hE.trans (le_max_left _ _),
      fun π hπ v hv hvR hrec k => ?_⟩
    induction k with
    | zero => exact (hEb _ hv hvR).trans (le_max_left _ _)
    | succ k ihk =>
      set X := max E (2 * a + b ^ 2)
      have hX : 0 ≤ X := hE.trans (le_max_left _ _)
      have hnA : IsConnection (toPair (v k)).2 := (isSmoothPair_toPair (v k)).2.2
      have hgr : formJet e 1 (P.gradient π (toPair (v k)).2) ≤
          A * N * (1 + √(f₁ * D * f₂) * √X) := by
        refine (hAb π _ hnA).trans (mul_le_mul (mul_le_mul_of_nonneg_left hπ hA)
          (add_le_add le_rfl ?_) (by positivity) (by positivity))
        rw [← Real.sqrt_mul (by positivity), mul_assoc (f₁ * D)]
        exact Real.sqrt_le_sqrt (mul_le_mul ((hf₁b _).trans (mul_le_mul_of_nonneg_left
          (hDb π hπ v hv hvR hrec k) hf₁)) ((hf₂b _).trans (mul_le_mul_of_nonneg_left ihk hf₂))
          (formJet_nonneg _ _) (by positivity))
      have hstep := hCb _ hv hvR _ _ (hGmb π hπ (toPair (v k)).2 hnA)
      rw [← hrec k] at hstep
      refine hstep.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl (1 : ℝ)) hgr)
        (hDb π hπ v hv hvR hrec (k + 1))) hC).trans ?_)
      have hab : C * (1 + A * N * (1 + √(f₁ * D * f₂) * √X) + D) = a + b * √X := by
        rw [ha, hb]; ring
      rw [hab]
      nlinarith [sq_nonneg (b - √X), Real.sq_sqrt hX, le_max_right E (2 * a + b ^ 2)]
  | j + 3 =>
    obtain ⟨C, hC, hCb⟩ := exists_jetNorm_step_le hp hR hGm (j + 2)
    obtain ⟨D, hD0, hDb⟩ := hprev (j + 2) (by omega)
    obtain ⟨A, hA, hAb⟩ := exists_formJet_gradient_le P (m := j + 2) (by omega)
    obtain ⟨f, hf, hfb⟩ := exists_formJet_toPair_le (e := e) (j + 2)
    refine ⟨E + C * (1 + A * N * (1 + f * D) ^ (j + 2) + D), by positivity,
      fun π hπ v hv hvR hrec k => ?_⟩
    cases k with
    | zero => exact (hEb _ hv hvR).trans (le_add_of_nonneg_right (by positivity))
    | succ k =>
      have hnA : IsConnection (toPair (v k)).2 := (isSmoothPair_toPair (v k)).2.2
      have hstep := hCb _ hv hvR _ _ (hGmb π hπ (toPair (v k)).2 hnA)
      rw [← hrec k] at hstep
      refine hstep.trans (le_add_of_nonneg_of_le hE ?_)
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_)
        (hDb π hπ v hv hvR hrec _)) hC
      have hJ := formJet_nonneg (e := e) (j + 2) (toPair (v k)).2
      refine (hAb π _ hnA).trans (mul_le_mul (mul_le_mul_of_nonneg_left hπ hA) ?_
        (pow_nonneg (by linarith) _) (by positivity))
      exact pow_le_pow_left₀ (by linarith) (add_le_add le_rfl ((hfb _).trans
        (mul_le_mul_of_nonneg_left (hDb π hπ v hv hvR hrec k) hf))) _

omit [T2Space M] in
/-- The square mean of a form is the norm of its field. -/
theorem norm_formField_eq_sqrt {b : Form M} (hb : IsConnection b) :
    ‖formField e b hb‖ = √(l2Inner e b b) := by
  rw [norm_eq_sqrt_real_inner, inner_formField hb]
  congr 2
  exact congrArg Prod.snd (toPair_ofPair _ _)

omit [T2Space M] in
/-- A form is nearer to the form of a field than its field to the field. -/
theorem norm_formField_sub_le {B : Form M} (hB : IsConnection B) (v : PairFields e) :
    ‖formField e (B - (toPair v).2) (hB.sub (isSmoothPair_toPair v).2.2)‖ ≤
      ‖formField e B hB - v‖ := by
  set d := formField e (B - (toPair v).2) (hB.sub (isSmoothPair_toPair v).2.2)
  have h := real_inner_le_norm d (formField e B hB - v)
  have h2 : ⟪d, formField e B hB - v⟫ = ‖d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_formField, inner_formField]
    refine congrArg _ (Eq.trans ?_ (congrArg Prod.snd (toPair_ofPair _ _)).symm)
    rw [map_sub, Prod.snd_sub]
    exact congrArg (· - _) (congrArg Prod.snd (toPair_ofPair _ _))
  rw [h2, sq] at h
  rcases (norm_nonneg d).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h h0

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The extended Hessian at the trivial connection on a coclosed form is its curl. -/
theorem extendedHessianEnd_formField_of_coclosed {B : Form M} (hB : IsConnection B)
    (hco : covAdjoint e 0 B = 0) :
    extendedHessianEnd (isConnection_trivial (M := M)) (formField e B hB) =
      formField e _ (isConnection_starCovCurl_zero (e := e) hB) := by
  refine toPair_injective ?_
  rw [toPair_extendedHessianEnd, toPair_formField, toPair_formField]
  exact Prod.ext hco (snd_extendedHessian_zero B)

/-- **Smooth companions.**  A coclosed form that is bounded in square mean is as near to forms
bounded in every order as its perturbed curl is small. -/
theorem exists_smoothCompanion {N R : ℝ} (hN : 0 ≤ N) (hR : 0 ≤ R) :
    ∃ D : ℕ → ℝ, ∀ π : P.Element, P.norm π ≤ N → ∀ B : Form M, IsConnection B →
      l2Inner e B B ≤ R ^ 2 → covAdjoint e 0 B = 0 → ∀ k : ℕ, ∃ w : Form M, IsConnection w ∧
        (∀ j, formJet e j w ≤ D j) ∧ √(l2Inner e (B - w) (B - w)) ≤
          2 * √(l2Inner e (starCovCurl e 0 B + P.gradient π B)
            (starCovCurl e 0 B + P.gradient π B)) + (1 / 2) ^ k * (2 * R) := by
  set h0 : IsConnection (0 : Form M) := isConnection_trivial
  set T := extendedHessianEnd (e := e) h0
  obtain ⟨L, hL0, hL⟩ := exists_l2_lipschitz P
  obtain ⟨W, Q, hW, hp, hQ, hv⟩ := exists_windowSplit
    (solvableOperator_extendedHessianEnd (e := e) h0) (s := max 1 (2 * L * N)) (by positivity)
  have hQ1 : ∀ y, ‖Q y‖ ≤ ‖y‖ := fun y =>
    (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)).trans (hQ y)
  choose D₀ hD₀ hDb using fun j => exists_jetNorm_iterate_le P hp hQ1 hN hR j
  choose f hf hfb using fun j => exists_formJet_toPair_le (e := e) j
  refine ⟨fun j => f j * D₀ j, fun π hπ B hB hBR hco k => ?_⟩
  set u := formField e B hB with hu
  have huR : ‖u‖ ≤ R := by
    rw [hu, norm_formField_eq_sqrt]
    exact (Real.sqrt_le_left hR).2 hBR
  obtain ⟨v, hv0, hrec⟩ : ∃ v : ℕ → PairFields e, v 0 = u - Q (T u) ∧
      ∀ k, v (k + 1) = v 0 - Q (formPointField P π (v k)) :=
    ⟨fun k => Nat.rec (u - Q (T u)) (fun _ w => (u - Q (T u)) - Q (formPointField P π w)) k,
      rfl, fun _ => rfl⟩
  refine ⟨_, (isSmoothPair_toPair (v k)).2.2, fun j => (hfb j _).trans (mul_le_mul_of_nonneg_left
    (hDb j π hπ v (hv0 ▸ (hv u).1) (hv0 ▸ (hv u).2.trans huR) hrec k) (hf j)), ?_⟩
  -- the equation of `B`
  have hG0 : IsConnection (P.gradient π B) := P.isConnection_gradient π hB
  set c := starCovCurl e 0 B + P.gradient π B with hcdef
  have hc : IsConnection c := (isConnection_starCovCurl_zero (e := e) hB).add hG0
  have hfp := fun (b : Form M) (hb : IsConnection b) => toPair_formField (e := e) hb
  have hTu : T u = formField e c hc - formField e (P.gradient π B) hG0 := by
    refine toPair_injective ?_
    rw [hu, extendedHessianEnd_formField_of_coclosed hB hco, map_sub, hfp, hfp, hfp]
    exact Prod.ext (sub_zero _).symm (add_sub_cancel_right _ _).symm
  have hlip : ∀ w, ‖formField e (P.gradient π B) hG0 - formPointField P π w‖ ≤ L * N * ‖u - w‖ :=
    fun w => by
    have hb : IsConnection (toPair w).2 := (isSmoothPair_toPair w).2.2
    have hd : formField e (P.gradient π B) hG0 - formPointField P π w =
        formField e (P.gradient π B - P.gradient π (toPair w).2)
          (hG0.sub (P.isConnection_gradient π hb)) :=
      toPair_injective (by rw [map_sub, hfp, hfp, hfp]; exact Prod.ext (sub_zero _) rfl)
    have hN0 : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
    have hl : l2Inner e (P.gradient π B - P.gradient π (toPair w).2)
        (P.gradient π B - P.gradient π (toPair w).2) ≤
          (L * P.norm π) ^ 2 * l2Inner e (B - (toPair w).2) (B - (toPair w).2) := by
      simpa only [l2Inner, real_inner_self_eq_norm_sq] using hL π B _ hB hb
    rw [hd, norm_formField_eq_sqrt]
    refine (Real.sqrt_le_sqrt hl).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hL0 hN0),
      ← norm_formField_eq_sqrt (hB.sub hb)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hπ hL0) (norm_formField_sub_le hB w)
      (norm_nonneg _) (by positivity)
  have hiter : ∀ k, ‖u - v k‖ ≤ 2 * ‖formField e c hc‖ + (1 / 2) ^ k * (2 * R) := by
    intro k
    induction k with
    | zero =>
      refine (norm_sub_le _ _).trans ?_
      rw [hv0]
      linarith [norm_nonneg (formField e c hc), (hv u).2]
    | succ k ih =>
      have hd : u - v (k + 1) = Q (formField e c hc) -
          Q (formField e (P.gradient π B) hG0 - formPointField P π (v k)) := by
        simp only [hrec, hv0, hTu, map_sub]
        abel
      rw [hd]
      refine (norm_sub_le _ _).trans ((add_le_add (hQ1 _) (?_ : _ ≤ ‖u - v k‖ / 2)).trans ?_)
      · have h1 := hQ (formField e (P.gradient π B) hG0 - formPointField P π (v k))
        have h2 := hlip (v k)
        have h3 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 * L * N))
          (norm_nonneg (Q (formField e (P.gradient π B) hG0 - formPointField P π (v k))))
        by_cases hLN : L * N = 0
        · rw [hLN, zero_mul] at h2
          linarith [hQ1 (formField e (P.gradient π B) hG0 - formPointField P π (v k)),
            norm_nonneg (u - v k)]
        · have hpos : 0 < L * N := lt_of_le_of_ne (mul_nonneg hL0 hN) (Ne.symm hLN)
          refine le_of_mul_le_mul_left ?_ hpos
          linarith
      · rw [pow_succ]
        linarith
  rw [← norm_formField_eq_sqrt (hB.sub (isSmoothPair_toPair (v k)).2.2),
    ← norm_formField_eq_sqrt hc]
  exact (norm_formField_sub_le hB (v k)).trans (hiter k)

end FarTopology.InstantonClosed

end
