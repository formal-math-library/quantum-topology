/-
A trajectory followed by a trajectory, glued in an order of the scale at constant data.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.EndWeightExponent
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFieldsAfter
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPieces
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedEnd

/-!
# A trajectory followed by a trajectory, glued

For constant data the field is that of one time and both pieces of a glued end may be regular
trajectories of index one, each bordered by a function which is `1` on its velocity and looks at a
bounded interval of times.  With smooth weights of a slope small against the rate of the pieces all
long spliced paths have exactly one small weighted correction in the kernel of both functions, the
second moved to the second trajectory, and the linearisations bordered by both are bounded below
and solvable with one bound.

## Main results

* `FarTopology.InstantonClosed.eq_of_constantData`: maps with the values of the field of constant
  data do not move.
* `FarTopology.InstantonClosed.exists_gluedPair_field`: a glued pair of a field with smooth
  weights.
* `FarTopology.InstantonClosed.exists_gluedPairFields`: the pair of trajectories.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction NNReal

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Field

variable {S X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] {i : S →ₗ[ℝ] X} {A₁ : S →ₗ[ℝ] X} {Φ : X → X} {Λ : X →L[ℝ] X →L[ℝ] X}
  {p p' d d' g g' : ℝ → X} {b : X}

/-- **A glued pair of a field with smooth weights.**  Two trajectories of a field `Φ` with brackets
`Λ`, each with a bordered linearised equation, glue with the smooth weights of some rate `δ` with
`2 δ < μ`. -/
theorem exists_gluedPair_field
    (hpieces : ∃ μ C : ℝ, 0 < μ ∧ IsDecayingPiece p d b C μ ∧
      IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C μ)
    (hΦd : Differentiable ℝ Φ) (hΦD : Continuous (fderiv ℝ Φ))
    (hΦb : ∀ r, ∃ k, 0 ≤ k ∧ ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ x - Φ y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ ≤ k * ‖x - y‖)
    (hwp : IsWeakPath i (fun _ => A₁) 0 (fun s => g s - -Φ (p s)) p)
    (hwp' : IsWeakPath i (fun _ => A₁) 0 (fun s => g' s - -Φ (p' s)) p')
    {P' gs : ℝ → ℝ → X} (hP : ∀ T, 2 ≤ T → ∀ s, preglue b p p' T (s - T) = P' T s)
    (hg : ∀ T, 2 ≤ T → ∀ s, preglue 0 g g' T (s - T) = gs T s)
    (h₀ : ∃ B₀ : ℝ →ᵇ (X →L[ℝ] X), (∀ s, B₀ s = -(fderiv ℝ Φ (p s) + Λ (p s))) ∧
      (∀ f : ℝ →ᵇ X, ∃ v : ℝ →ᵇ X, IsWeak i A₁ B₀ f v) ∧
      ∃ k : ℝ →ᵇ X, k ≠ 0 ∧ (∀ s, k s = d s) ∧ IsWeak i A₁ B₀ 0 k ∧
        ∀ v : ℝ →ᵇ X, IsWeak i A₁ B₀ 0 v → ∃ c : ℝ, v = c • k)
    (h₁ : ∃ B₁ : ℝ →ᵇ (X →L[ℝ] X), (∀ s, B₁ s = -(fderiv ℝ Φ (p' s) + Λ (p' s))) ∧
      (∀ f : ℝ →ᵇ X, ∃ v : ℝ →ᵇ X, IsWeak i A₁ B₁ f v) ∧
      ∃ k : ℝ →ᵇ X, k ≠ 0 ∧ (∀ s, k s = d' s) ∧ IsWeak i A₁ B₁ 0 k ∧
        ∀ v : ℝ →ᵇ X, IsWeak i A₁ B₁ 0 v → ∃ c : ℝ, v = c • k) :
    ∃ (δ μ r q : ℝ) (Q₀ Q₁ : (ℝ →ᵇ X) →L[ℝ] ℝ) (k₀ k₁ : ℝ →ᵇ X) (w v P₀ : ℝ → ℝ →ᵇ X)
      (T₀ C c ρ : ℝ), 0 < δ ∧ 2 * δ < μ ∧
      Q₀ k₀ = 1 ∧ (∀ s, k₀ s = d s) ∧ Q₁ k₁ = 1 ∧ (∀ s, k₁ s = d' s) ∧
      (∀ u u' : ℝ →ᵇ X, (∀ s, |s| ≤ r → u s = u' s) → Q₀ u = Q₀ u' ∧ Q₁ u = Q₁ u') ∧
      (∀ h u, ‖Q₁ (shiftPath h u) - Q₁ u‖ ≤ q * |h| * ‖u‖) ∧
      0 < ρ ∧ 2 ≤ T₀ ∧
      ContinuousOn (fun T => P₀ T + v T) (Ici T₀) ∧ InjOn (fun T => P₀ T + v T) (Ici T₀) ∧
      ∀ T, T₀ ≤ T → (∀ s, P₀ T s = P' T s) ∧
        (∀ s, v T s = Real.exp (-(weightExponent (-δ) 0 s + weightExponent 0 δ (s - 2 * T))) •
          w T s) ∧
        IsWeakPath i (fun _ => A₁) 0 (fun s => gs T s + Φ (P₀ T s + v T s) +
          Λ (P₀ T s) (v T s)) (fun s => P₀ T s + v T s) ∧
        ‖w T‖ ≤ C * Real.exp (-μ * T) ∧ Q₀ (w T) = 0 ∧ Q₁ (shiftPath (2 * T) (w T)) = 0 ∧
        (∀ T', T ≤ T' → ‖w T - w T'‖ ≤ C * Real.exp (-μ * T) * |T - T'| ∧
          ‖v T - v T'‖ ≤ C * Real.exp (-μ * T) * |T - T'|) ∧
        (∀ u : ℝ →ᵇ X, ‖u‖ ≤ ρ → IsWeakPath i (fun _ => A₁) 0
            (fun s => gs T s +
              Φ (P₀ T s + Real.exp (-(weightExponent (-δ) 0 s +
                weightExponent 0 δ (s - 2 * T))) • u s) +
              Λ (P₀ T s) (Real.exp (-(weightExponent (-δ) 0 s +
                weightExponent 0 δ (s - 2 * T))) • u s))
            (fun s => P₀ T s + Real.exp (-(weightExponent (-δ) 0 s +
              weightExponent 0 δ (s - 2 * T))) • u s) →
          Q₀ u = 0 → Q₁ (shiftPath (2 * T) u) = 0 → u = w T) ∧
        ∀ (x : ℝ → X) (B : ℝ →ᵇ (X →L[ℝ] X)), (∀ s, ‖x s‖ ≤ ρ) →
          (∀ s, B s = -(fderiv ℝ Φ (P₀ T s + x s) + Λ (P₀ T s + x s)) -
            (deriv (weightExponent (-δ) 0) s + deriv (weightExponent 0 δ) (s - 2 * T)) •
              ContinuousLinearMap.id ℝ X) →
          (∀ f u : ℝ →ᵇ X, IsWeakPath i (fun _ => A₁) B f u →
            ‖u‖ ≤ c * (‖f‖ + ‖(Q₀ u, Q₁ (shiftPath (2 * T) u))‖)) ∧
          ∀ (f : ℝ →ᵇ X) (y : ℝ × ℝ), ∃ u : ℝ →ᵇ X, IsWeakPath i (fun _ => A₁) B f u ∧
            (Q₀ u, Q₁ (shiftPath (2 * T) u)) = y := by
  obtain ⟨μ, C, hμ, hp, hp'⟩ := hpieces
  obtain ⟨B₀, hB₀, honto₀, k₀, hk₀, hkd₀, hkw₀, hker₀⟩ := h₀
  obtain ⟨B₁, hB₁, honto₁, k₁, hk₁, hkd₁, hkw₁, hker₁⟩ := h₁
  obtain ⟨Q₀, r₀, -, R₀, -, hQk₀, hQr₀, -, hR₀⟩ := exists_borderedPiece honto₀ hkw₀ hk₀ hker₀
  obtain ⟨Q₁, r₁, q, R₁, hq, hQk₁, hQr₁, hQq, hR₁⟩ :=
    exists_borderedPiece honto₁ hkw₁ hk₁ hker₁
  have hmove : ∃ s, d' s ≠ 0 := by
    by_contra h
    refine hk₁ (BoundedContinuousFunction.ext fun s => ?_)
    rw [hkd₁]
    exact not_not.1 (not_exists.1 h s)
  obtain ⟨D, hD, hwb⟩ := exists_weightExponent_end_bounds
  set K := ‖R₀‖ + ‖R₁‖ + 1
  obtain ⟨δ, hδ, hδμ, hsmall⟩ : ∃ δ, 0 < δ ∧ 2 * δ < μ ∧ D * δ * K ≤ 1 / 2 := by
    refine ⟨min (μ / 4) (1 / (2 * ((D + 1) * K))), lt_min (by linarith) (by positivity),
      by linarith [min_le_left (μ / 4) (1 / (2 * ((D + 1) * K)))], ?_⟩
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hD)
      (by positivity)).trans ?_
    rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [show 0 ≤ K by positivity]
  have hdc : ∀ a b : ℝ, Continuous (deriv (weightExponent a b)) := fun a b =>
    (contDiff_infty_iff_deriv.1 (contDiff_weightExponent a b)).2.continuous
  obtain ⟨B₀', R₀', hB₀', hR₀'⟩ := exists_weightedPiece hR₀ (hdc (-δ) 0)
    (fun s => (hwb δ hδ.le s).1.2.2.2.1) ((mul_le_mul_of_nonneg_left
      (show ‖R₀‖ ≤ K by linarith [norm_nonneg R₁]) (by positivity)).trans hsmall)
  obtain ⟨B₁', R₁', hB₁', hR₁'⟩ := exists_weightedPiece hR₁ (hdc 0 δ)
    (fun s => (hwb δ hδ.le s).2.1.2.2.2.1) ((mul_le_mul_of_nonneg_left
      (show ‖R₁‖ ≤ K by linarith [norm_nonneg R₀]) (by positivity)).trans hsmall)
  obtain ⟨k, hk, hk'⟩ := hΦb (C + 1)
  have hneg : ∀ x, fderiv ℝ (fun y => -Φ y) x = -fderiv ℝ Φ x := fun x => fderiv_fun_neg
  have hkΛ : ∀ x y, ‖Λ x - Λ y‖ ≤ ‖Λ‖ * ‖x - y‖ := fun x y => by
    rw [← map_sub]
    exact Λ.le_opNorm _
  obtain ⟨w, v, P₀, T₀, C', c, ρ, hρ, hT₀, hcont, hinj, hall⟩ := exists_gluedPair
    (G := fun _ x => -Φ x) (G₁ := fun x => -Φ x) (K := k.toNNReal)
    (E := fun _ x => -Λ x) (E₁ := fun x => -Λ x) (k := k + ‖Λ‖) (B₀ := B₀') (B₁ := B₁')
    (φ₀ := weightExponent (-δ) 0) (φ₁ := weightExponent 0 δ)
    hp hp' hμ hmove (fun _ _ => rfl) (fun _ _ => rfl)
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hk, neg_sub_neg, norm_sub_rev x y]
      rw [mem_closedBall_zero_iff] at hx hy
      exact (hk' y x (hy.trans (le_add_of_nonneg_right zero_le_one))
        (hx.trans (le_add_of_nonneg_right zero_le_one))).1)
    (fun _ _ => rfl) (fun _ => hΦd.neg) (hΦd.continuous.comp continuous_snd).neg
    (by simpa only [hneg, Function.uncurry_def, Pi.neg_def, Function.comp_def] using
      (hΦD.comp continuous_snd).neg)
    (Λ.continuous.comp continuous_snd).neg (by positivity)
    (fun s x y hx hy => by
      simp only [hneg, neg_sub_neg]
      rw [norm_sub_rev x y, add_mul]
      exact ⟨(hk' y x hy hx).2.trans (le_add_of_nonneg_right (by positivity)),
        (hkΛ y x).trans (le_add_of_nonneg_left (by positivity))⟩)
    (mul_nonneg hD hδ.le) (fun s => ⟨(hwb δ hδ.le s).1.1, (hwb δ hδ.le s).1.2.1⟩)
    (fun s => ⟨(hwb δ hδ.le s).2.1.1, (hwb δ hδ.le s).2.1.2.1, (hwb δ hδ.le s).2.1.2.2.2.1⟩)
    (fun s t => (hwb δ hδ.le s).2.2 t) (hdc _ _)
    (fun s hs => (hwb δ hδ.le s).1.2.2.2.2 (by linarith))
    (fun s hs => (hwb δ hδ.le s).2.1.2.2.2.2 (by linarith)) hwp hwp'
    (fun s => by rw [hB₀', hB₀, hneg, neg_add]) (fun s => by rw [hB₁', hB₁, hneg, neg_add])
    hR₀' hQr₀ hR₁' hQr₁ hq hQq
  refine ⟨δ, μ, max r₀ r₁, q, Q₀, Q₁, k₀, k₁, w, v, P₀, T₀, C', c, ρ, hδ, hδμ, hQk₀, hkd₀, hQk₁,
    hkd₁, fun u u' h => ⟨hQr₀ u u' fun s hs => h s (hs.trans (le_max_left _ _)),
      hQr₁ u u' fun s hs => h s (hs.trans (le_max_right _ _))⟩, hQq, hρ, hT₀, hcont, hinj,
    fun T hT => ?_⟩
  obtain ⟨hP', hv, heq, hw, hQw₀, hQw₁, hlip, huniq, hlin⟩ := hall T hT
  have hT2 := hT₀.trans hT
  have hg' := hg T hT2
  refine ⟨fun s => (hP' s).trans (hP T hT2 s), hv, ?_, hw, hQw₀, hQw₁, hlip,
    fun u hu hu' h1 h2 => huniq u hu ?_ h1 h2, fun x B hx hB => hlin x B hx fun s => ?_⟩
  · simpa only [hg', sub_neg_eq_add, neg_apply] using heq
  · simpa only [hg', sub_neg_eq_add, neg_apply] using hu'
  · simp only [hB, hneg, neg_add]

end Field

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {H : Homotopy P π P π}

omit [CompactSpace M] [T2Space M] in
/-- The gradient in the first frame of constant data is that of the perturbation. -/
theorem baseGradient_constantData (hc : ∀ t, H.coeff t = 0) (t : ℝ) :
    H.baseGradient t = P.gradient π := by
  funext A a x
  simp [Homotopy.baseGradient, hc, transition_self_eq_one, matForm_one, ← add_smul]

/-- **Maps with the values of the field and of the brackets of constant data do not move.** -/
theorem eq_of_constantData (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0) {n : ℕ}
    {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΦc : ∀ t, Continuous (Φ t))
    (hΦ : ∀ t u, Φ t ((trivialScale e).embed n u) = (trivialScale e).embed n
      (movingTerm e H.frame H.smooth_frame (fun s _ hb => isConnection_baseGradient H s hb) t u))
    (hΛ : ∀ t u v, Λ t ((trivialScale e).embed n u) ((trivialScale e).embed n v) =
      (trivialScale e).embed n
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.1 t)
          (bracketMap u v - formPart (bracketMap u v)))) (s t : ℝ) : Φ s = Φ t ∧ Λ s = Λ t := by
  have hFs : H.frame s = H.frame t := (hf s).trans (hf t).symm
  have hd : ∀ r, driftTerm e H.frame r = 0 := fun r =>
    driftTerm_eq_zero _ (.of_forall fun u => (hf u).trans (hf r).symm)
  refine ⟨DenseRange.equalizer ((trivialScale e).denseRange_embed n) (hΦc s) (hΦc t) <|
    funext fun u => ?_, SolvableOperator.ext_embed (hT := trivialScale e) (m := n) fun u =>
      SolvableOperator.ext_embed (hT := trivialScale e) (m := n) fun v => ?_⟩
  · simp only [Function.comp_apply, hΦ]
    rw [movingTerm_congr _ _ _ _ ((hd s).trans (hd t).symm) hFs
      ((baseGradient_constantData hc s).trans (baseGradient_constantData hc t).symm)]
  · rw [hΛ, hΛ]
    simp only [(frameMultipliers_congr H.frame hFs).1]

variable [ConnectedSpace M] {α η γ : Form M} {L L' : ℝ → Form M}

omit [ConnectedSpace M] in
/-- Two trajectories meeting at an end as the pieces of a glued pair, with one rate and one
bound. -/
theorem exists_isDecayingPieces_pair (hL : IsFlowLine P π α η L) (hL' : IsFlowLine P π η γ L')
    (hα : IsConnection α) (hη : IsConnection η) (hγ : IsConnection γ) (n : ℕ) :
    ∃ μ C : ℝ, 0 < μ ∧
    IsDecayingPiece (fun s => (trivialScale e).embed n (frameFields e e (formField e (L s)
        (hL.1 s))))
      (fun s => (trivialScale e).embed n (frameFields e e (formField e (vectorField P π (L s))
        (isConnection_vectorField P π (hL.1 s)))))
      ((trivialScale e).embed n (frameFields e e (formField e η hη))) C μ ∧
    IsDecayingPiece (fun s => (trivialScale e).embed n (frameFields e e (formField e (L' (-s))
        (hL'.1 (-s)))))
      (fun s => -(trivialScale e).embed n (frameFields e e (formField e
        (vectorField P π (L' (-s))) (isConnection_vectorField P π (hL'.1 (-s))))))
      ((trivialScale e).embed n (frameFields e e (formField e η hη))) C μ := by
  obtain ⟨μ₁, hμ₁, h₁⟩ := exists_isDecayingPiece_frameTrajectory (e := e) hL hα hη
  obtain ⟨C₁, hp₁, -⟩ := h₁ n
  obtain ⟨μ₂, hμ₂, h₂⟩ := exists_isDecayingPiece_frameTrajectory (e := e) hL' hη hγ
  obtain ⟨C₂, -, hp₂⟩ := h₂ n
  exact ⟨min μ₁ μ₂, max C₁ C₂, lt_min hμ₁ hμ₂,
    hp₁.mono (le_max_left C₁ C₂) (min_le_left μ₁ μ₂),
    hp₂.mono (le_max_right C₁ C₂) (min_le_right μ₁ μ₂)⟩

/-- **A trajectory followed by a trajectory, glued on the fields of the frame.**  For constant data
let maps of an order from the second have the values of the field and of the brackets on smooth
fields and the derivative of the linearised equation, and let both trajectories be regular of
index one between ends with injective Hessians.  Then for a rate `μ` of the pieces and weights of
the rate `δ` with `2 δ < μ` long spliced paths have small corrections: solutions, unique in the
kernel of both functions, slowly moving and with linearisations bordered by both. -/
theorem exists_gluedPairFields (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0)
    (hL : IsFlowLine P π α η L) (hL' : IsFlowLine P π η γ L') (hα : IsConnection α)
    (hη : IsConnection η) (hγ : IsConnection γ) (hreg : IsRegular P π L)
    (hidx : HasIndexOne P π L) (hreg' : IsRegular P π L') (hidx' : HasIndexOne P π L')
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjη : Function.Injective (hessianEnd P π hη))
    (hinjγ : Function.Injective (hessianEnd P π hγ)) {n : ℕ} (hn : 2 ≤ n)
    {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΦd : ∀ t, Differentiable ℝ (Φ t))
    (hΦD : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t)))
    (hΦb : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖)
    (hΦ : ∀ t u, Φ t ((trivialScale e).embed n u) = (trivialScale e).embed n
      (movingTerm e H.frame H.smooth_frame (fun s _ hb => isConnection_baseGradient H s hb) t u))
    (hΛ : ∀ t u v, Λ t ((trivialScale e).embed n u) ((trivialScale e).embed n v) =
      (trivialScale e).embed n
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.1 t)
          (bracketMap u v - formPart (bracketMap u v))))
    (hdΦ : ∀ t (b : Form M) (hb : IsConnection b) (v : PairFields e),
      fderiv ℝ (Φ t)
          ((trivialScale e).embed n (frameFields e (H.frame t) (formField (H.frame t) b hb)))
          ((trivialScale e).embed n v) +
        Λ t ((trivialScale e).embed n (frameFields e (H.frame t) (formField (H.frame t) b hb)))
          ((trivialScale e).embed n v) =
      -(trivialScale e).embed n (homotopyTerm H t hb v)) :
    ∃ (δ μ r q : ℝ) (Q₀ Q₁ : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ)
      (k₀ k₁ : ℝ →ᵇ Completion (PairFields e)) (w v P₀ : ℝ → ℝ →ᵇ Completion (PairFields e))
      (T₀ C c ρ : ℝ),
      0 < δ ∧ 2 * δ < μ ∧
      Q₀ k₀ = 1 ∧ (∀ s, k₀ s = (trivialScale e).embed n (frameFields e e (formField e
        (vectorField P π (L s)) (isConnection_vectorField P π (hL.1 s))))) ∧
      Q₁ k₁ = 1 ∧ (∀ s, k₁ s = (trivialScale e).embed n (frameFields e e (formField e
        (vectorField P π (L' s)) (isConnection_vectorField P π (hL'.1 s))))) ∧
      (∀ u u' : ℝ →ᵇ Completion (PairFields e), (∀ s, |s| ≤ r → u s = u' s) →
        Q₀ u = Q₀ u' ∧ Q₁ u = Q₁ u') ∧
      (∀ h u, ‖Q₁ (shiftPath h u) - Q₁ u‖ ≤ q * |h| * ‖u‖) ∧
      0 < ρ ∧ 2 ≤ T₀ ∧ ContinuousOn (fun T => P₀ T + v T) (Ici T₀) ∧
      InjOn (fun T => P₀ T + v T) (Ici T₀) ∧
      ∀ T, T₀ ≤ T →
        (∀ s, P₀ T s = (trivialScale e).embed n (frameFields e (H.frame s) (formField (H.frame s)
          (preglue η L L' T (s - T)) (isConnection_preglue hη hL.1 hL'.1 T _)))) ∧
        (∀ s, v T s = Real.exp (-(weightExponent (-δ) 0 s + weightExponent 0 δ (s - 2 * T))) •
          w T s) ∧
        IsWeakPath toCompletion (movingOrderHessian e H.frame n) 0
          (fun s => preglue 0
              (fun u => (trivialScale e).embed n
                (formPart (frameHessian e (H.frame u)
                    (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL.1 u)))) -
                  frameHessian e (H.frame u)
                    (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL.1 u)))))
              (fun u => (trivialScale e).embed n
                (formPart (frameHessian e e (frameFields e e (formField e (L' u) (hL'.1 u)))) -
                  frameHessian e e (frameFields e e (formField e (L' u) (hL'.1 u))))) T (s - T) +
            Φ s (P₀ T s + v T s) + Λ s (P₀ T s) (v T s))
          (fun s => P₀ T s + v T s) ∧
        ‖w T‖ ≤ C * Real.exp (-μ * T) ∧ Q₀ (w T) = 0 ∧ Q₁ (shiftPath (2 * T) (w T)) = 0 ∧
        (∀ T', T ≤ T' → ‖w T - w T'‖ ≤ C * Real.exp (-μ * T) * |T - T'| ∧
          ‖v T - v T'‖ ≤ C * Real.exp (-μ * T) * |T - T'|) ∧
        (∀ u : ℝ →ᵇ Completion (PairFields e), ‖u‖ ≤ ρ →
          IsWeakPath toCompletion (movingOrderHessian e H.frame n) 0
            (fun s => preglue 0
                (fun u => (trivialScale e).embed n
                  (formPart (frameHessian e (H.frame u)
                      (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL.1 u)))) -
                    frameHessian e (H.frame u)
                      (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL.1 u)))))
                (fun u => (trivialScale e).embed n
                  (formPart (frameHessian e e (frameFields e e (formField e (L' u) (hL'.1 u)))) -
                    frameHessian e e (frameFields e e (formField e (L' u) (hL'.1 u))))) T (s - T) +
              Φ s (P₀ T s + Real.exp (-(weightExponent (-δ) 0 s +
                weightExponent 0 δ (s - 2 * T))) • u s) +
              Λ s (P₀ T s) (Real.exp (-(weightExponent (-δ) 0 s +
                weightExponent 0 δ (s - 2 * T))) • u s))
            (fun s => P₀ T s + Real.exp (-(weightExponent (-δ) 0 s +
              weightExponent 0 δ (s - 2 * T))) • u s) →
          Q₀ u = 0 → Q₁ (shiftPath (2 * T) u) = 0 → u = w T) ∧
        ∀ (x : ℝ → Completion (PairFields e))
          (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
          (∀ s, ‖x s‖ ≤ ρ) →
          (∀ s, B s = -(fderiv ℝ (Φ s) (P₀ T s + x s) + Λ s (P₀ T s + x s)) -
            (deriv (weightExponent (-δ) 0) s + deriv (weightExponent 0 δ) (s - 2 * T)) •
              ContinuousLinearMap.id ℝ (Completion (PairFields e))) →
          (∀ f u : ℝ →ᵇ Completion (PairFields e),
            IsWeakPath toCompletion (movingOrderHessian e H.frame n) B f u →
            ‖u‖ ≤ c * (‖f‖ + ‖(Q₀ u, Q₁ (shiftPath (2 * T) u))‖)) ∧
          ∀ (f : ℝ →ᵇ Completion (PairFields e)) (y : ℝ × ℝ),
            ∃ u : ℝ →ᵇ Completion (PairFields e),
              IsWeakPath toCompletion (movingOrderHessian e H.frame n) B f u ∧
              (Q₀ u, Q₁ (shiftPath (2 * T) u)) = y := by
  have hconst := fun s => eq_of_constantData hf hc (fun t => (hΦd t).continuous) hΦ hΛ s 1
  have hA : movingOrderHessian e H.frame n =
      fun _ : ℝ => orderOperator (trivialScale e) n (-frameHessian e e) := by
    funext s
    simp only [movingOrderHessian, hf]
  have hd := linearTerm_late H hdΦ
  have hΦb' : ∀ r, ∃ k, 0 ≤ k ∧ ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ 1 x - Φ 1 y‖ ≤ k * ‖x - y‖ ∧
        ‖fderiv ℝ (Φ 1) x - fderiv ℝ (Φ 1) y‖ ≤ k * ‖x - y‖ := fun r =>
    (hΦb r).imp fun k hk => ⟨hk.1, fun x y hx hy =>
      ⟨(hk.2 1 x y hx hy).1, (hk.2 1 x y hx hy).2.1⟩⟩
  have hfield : ∀ u (b : Form M) (hb : IsConnection b),
      frameFields e (H.frame u) (formField (H.frame u) b hb) =
        frameFields e e (formField e b hb) := fun u => by
    generalize H.frame u = f, hf u = hfu
    subst hfu
    exact fun _ _ => rfl
  have hhess : ∀ u x, frameHessian e (H.frame u) x = frameHessian e e x := fun u x => by rw [hf]
  have hw₁ := isWeakPath_lateTrajectory (n := n) H hΦ hL
  have hw₂ := isWeakPath_lateTrajectory (n := n) H hΦ hL'
  have hpiece₁ := exists_frameTrajectoryPiece hL hα hη hreg hidx hinjα hinjη hn hd
  have hpiece₂ := exists_frameTrajectoryPiece hL' hη hγ hreg' hidx' hinjη hinjγ hn hd
  have hpieces := exists_isDecayingPieces_pair (e := e) hL hL' hα hη hγ n
  have hΦD₁ : Continuous (fderiv ℝ (Φ 1)) := hΦD.comp (Continuous.prodMk_right 1)
  have hΦt : ∀ s, Φ s = Φ 1 := fun s => (hconst s).1
  have hΛt : ∀ s, Λ s = Λ 1 := fun s => (hconst s).2
  simp only [hA, hΦt, hΛt]
  exact exists_gluedPair_field
    (i := toCompletion) (A₁ := orderOperator (trivialScale e) n (-frameHessian e e))
    (Φ := Φ 1) (Λ := Λ 1) (b := (trivialScale e).embed n (frameFields e e (formField e η hη)))
    (p := fun s => (trivialScale e).embed n (frameFields e e (formField e (L s) (hL.1 s))))
    (p' := fun s => (trivialScale e).embed n (frameFields e e (formField e (L' s) (hL'.1 s))))
    (d := fun s => (trivialScale e).embed n (frameFields e e
      (formField e (vectorField P π (L s)) (isConnection_vectorField P π (hL.1 s)))))
    (d' := fun s => (trivialScale e).embed n (frameFields e e
      (formField e (vectorField P π (L' s)) (isConnection_vectorField P π (hL'.1 s)))))
    (P' := fun T s => (trivialScale e).embed n (frameFields e (H.frame s) (formField (H.frame s)
      (preglue η L L' T (s - T)) (isConnection_preglue hη hL.1 hL'.1 T _))))
    (gs := fun T s => preglue 0
      (fun u => (trivialScale e).embed n
        (formPart (frameHessian e (H.frame u)
            (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL.1 u)))) -
          frameHessian e (H.frame u)
            (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL.1 u)))))
      (fun u => (trivialScale e).embed n
        (formPart (frameHessian e e (frameFields e e (formField e (L' u) (hL'.1 u)))) -
          frameHessian e e (frameFields e e (formField e (L' u) (hL'.1 u))))) T (s - T))
    hpieces (hΦd 1) hΦD₁ hΦb'
    hw₁ hw₂
    (fun T hT s => by
      refine Eq.trans ?_ (map_fields_rightPreglue ((trivialScale e).embed n) H hη hL.1 hL'.1
        ((trivialScale e).embed n (frameFields e e (formField e η hη))) hT s).symm
      simp only [hfield])
    (fun T _ s => by simp only [hfield, hhess])
    hpiece₁ hpiece₂

end FarTopology.InstantonClosed

end
