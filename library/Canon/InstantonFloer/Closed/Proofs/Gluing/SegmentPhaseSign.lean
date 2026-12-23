/-
The sign of the phase along the glued half-lines of a segment.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingPathLift
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentFieldMaps
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentHalfLineData
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentLine
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentMovedEnd
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentPointJets
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentSplicedSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.NearParameterLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PhaseVelocity

/-!
# The sign of the phase along the half-lines of a segment

Along a regular contraction at fixed frames let a trajectory of index one and an exceptional
solution glue to a half-line of points, and let the kernel with the parameter at these points
concentrate on the velocity of the trajectory on its moved window.  The points come near the two
pieces in every order and their columns near that of the exceptional solution, so a moved
evaluation which is positive on the velocity gives borders of the parameter which have at the
points the sign they have along the spliced paths.  So along curves with positive tangents the
phase on this window moves with the product of the two signs.

## Main results

* `FarTopology.InstantonClosed.eventually_norm_parameterColumn_sub_le`: the column moves little.
* `FarTopology.InstantonClosed.eventually_phaseDirection_of_spliced`: points near spliced paths.
* `FarTopology.InstantonClosed.IsSegmentHalfLine.eventually_phaseDirection_before`,
  `FarTopology.InstantonClosed.IsSegmentHalfLine.eventually_phaseDirection_after`: the phase.
-/

open Set Filter Topology UniformSpace MeasureTheory InstantonFloer.Closed
open SingularInstanton (Border relSign)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M]
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {F : ℝ → OrientedFrame o} {T : ℝ}
  {σ : ℝ × ℝ → P.Element}

/-- **The column of the parameter moves little**: it vanishes far out, and along paths near one
path on a window, at nearby parameters, it is near the column there. -/
theorem eventually_norm_parameterColumn_sub_le (hT : 1 ≤ T) (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e) (hσ : ContDiff ℝ ∞ σ)
    (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) :
    (∀ r (A : ℝ → Form M) t, IsConnection (A t) → T + 1 < |t| →
      parameterColumn e (fun _ => F) (contractionGradient H K T fun r t => (σ (r, t)).1) r A t =
        0) ∧
    ∀ {X : Type} (l : Filter X) (r : X → ℝ) (r₀ : ℝ) (p : X → ℝ → Form M) (α β : Form M)
      (B : ℝ → Form M), IsConnection α → IsConnection β → IsEndPath e α β B →
      Tendsto r l (𝓝 r₀) → (∀ᶠ x in l, ∀ t, IsConnection (p x t)) →
      (∀ ε > 0, ∀ᶠ x in l, ∀ t, |t| ≤ T + 2 → ∀ (h : IsConnection (p x t))
        (h' : IsConnection (B t)), ‖(trivialScale e).embed 3 (formField e (p x t) h) -
          (trivialScale e).embed 3 (formField e (B t) h')‖ ≤ ε) →
      ∀ ε > 0, ∀ᶠ x in l, ∀ u : smoothPaths M, (u : PairPath M) =
        parameterColumn e (fun _ => F) (contractionGradient H K T fun r t => (σ (r, t)).1) (r x)
          (p x) -
        parameterColumn e (fun _ => F) (contractionGradient H K T fun r t => (σ (r, t)).1) r₀ B →
        ∀ t, ‖(trivialScale e).embed 3 (pathPairFields e F u t)‖ ≤ ε := by
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hout, -⟩ :=
    exists_contraction_coefficients (H := H) (K := K) hT hσ hσout
  set D : ℝ × ℝ → P.Element × P'.Element := fun q => (fderiv ℝ Φ q (1, 0), fderiv ℝ Φ' q (1, 0))
  have hd : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ψ : ℝ × ℝ → Z},
      ContDiff ℝ ∞ Ψ → ∀ r t, HasDerivAt (fun s => Ψ (s, t)) (fderiv ℝ Ψ (r, t) (1, 0)) r :=
    fun hΨ r t => (hΨ.differentiable (by simp) (r, t)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
  have hD : Continuous D :=
    ((hΦ.continuous_fderiv (by simp)).clm_apply continuous_const).prodMk
      ((hΦ'.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hD0 : ∀ r t, T + 1 < |t| → D (r, t) = 0 := fun r t ht => Prod.ext
    ((hd hΦ r t).unique ((hasDerivAt_const r π).congr_of_eventuallyEq
      (.of_forall fun s => (hout s t ht).1)))
    ((hd hΦ' r t).unique ((hasDerivAt_const r (0 : P'.Element)).congr_of_eventuallyEq
      (.of_forall fun s => (hout s t ht).2)))
  set Y : ℝ → ℝ → Form M → Form M := fun r t C => matForm (cofactorField e (F t))
    (P.gradient (D (r, t)).1 (matForm ((F t).transition e) C) + matForm (cofactorField e' e)
      (P'.gradient (D (r, t)).2 (matForm (e.transition e') (matForm ((F t).transition e) C))))
  set col := parameterColumn e (fun _ => F) (contractionGradient H K T fun r t => (σ (r, t)).1)
  have hcol : ∀ r (A : ℝ → Form M) t, IsConnection (A t) →
      col r A t = -((0, Y r t (A t)) : Pair M) :=
    fun r A t hA => congrArg Neg.neg (Prod.ext rfl
      ((deriv_pathField_twoSegment hΦ hΦ' hG t r hA).trans
        (by rw [(hd hΦ r t).deriv, (hd hΦ' r t).deriv])))
  have hzero : ∀ r (A : ℝ → Form M) t, IsConnection (A t) → T + 1 < |t| → col r A t = 0 :=
    fun r A t hA ht => by
      rw [hcol r A t hA]
      refine Prod.ext (by simp) (funext fun i => funext fun x => ?_)
      simp [Y, hD0 r t ht, matForm, PerturbationFamily.gradient,
        show ((0 : P.Element).1 : ℕ → ℝ) = 0 from rfl,
        show ((0 : P'.Element).1 : ℕ → ℝ) = 0 from rfl]
  refine ⟨hzero, fun {X} l r r₀ p α β B hα hβ hB hr hpc hnear ε hε => ?_⟩
  obtain ⟨Γ, Λ, -, hΛ, hlip⟩ := exists_movingPathTermLift P P' (R := T + 1) hF.smooth
    (fun t ht => by
      rw [hFe t (le_abs.2 (.inr (le_neg.1 ht))), hFe _ (by rw [abs_neg]; exact le_abs_self _)])
    (fun t ht => by rw [hFe t (ht.trans (le_abs_self t)), hFe _ (le_abs_self _)]) (n := 3)
    (by norm_num)
  obtain ⟨CB, -, -, -, -, hCB⟩ := exists_bound_connectionEmbed isConnection_trivial hB hα hβ 3
  simp only [connectionEmbed_trivial] at hCB
  obtain ⟨CD, hCD⟩ := (isCompact_Icc (a := -(T + 2)) (b := T + 2)).exists_bound_of_continuousOn
    (hD.comp (continuous_const.prodMk continuous_id) : Continuous fun t => D (r₀, t)).continuousOn
  obtain ⟨L, hL, hLb⟩ := hlip (max CB CD + 1)
  set ε' := min 1 (ε / (2 * (L + 1)))
  have hε' : 0 < ε' := lt_min one_pos (by positivity)
  filter_upwards [hpc, hnear ε' hε',
    hr.eventually (eventually_norm_sub_le_of_rest hD hD0 r₀ hε')] with x hx hnx hDx u hu t
  rcases lt_or_ge (T + 2) |t| with ht | ht
  · have h0 : (u : PairPath M) t = 0 := by
      rw [hu, Pi.sub_apply, hzero _ _ _ (hx t) (by linarith), hzero _ _ _ (hB.1 t) (by linarith),
        sub_zero]
    have hf : pathPairFields e F u t = 0 := toPair_injective (by
      rw [show pathPairFields e F u t = frameFields e (F t) (smoothField (F t) u t) from rfl,
        toPair_frameFields, toPair_smoothField, h0, map_zero]
      exact Prod.ext (funext fun x => smul_zero _) (funext fun a => funext fun x => smul_zero _))
    simpa [hf] using hε.le
  · have hY : ∀ r {C : Form M}, IsConnection C → IsConnection (Y r t C) := fun r C hC =>
      isConnection_matForm_cofactor e _
        (isConnection_twoGradient P P' _ _ (isConnection_matForm (F t) e hC))
    have hu' : pathPairFields e F u t = frameFields e (F t) (formField (F t) _ (hY r₀ (hB.1 t))) -
        frameFields e (F t) (formField (F t) _ (hY (r x) (hx t))) := by
      rw [← map_sub, show pathPairFields e F u t = frameFields e (F t) (smoothField (F t) u t)
        from rfl]
      refine congrArg _ (toPair_injective ?_)
      rw [map_sub, toPair_smoothField, toPair_formField, toPair_formField, hu, Pi.sub_apply,
        hcol _ _ _ (hx t), hcol _ _ _ (hB.1 t), neg_sub_neg]
    rw [hu', map_sub, ← hΛ _ _ t (hB.1 t), ← hΛ _ _ t (hx t)]
    have hCt : ‖D (r₀, t)‖ ≤ max CB CD := (hCD t (abs_le.1 ht)).trans (le_max_right _ _)
    have hBt := (hCB t).trans (le_max_left CB CD)
    have h1 : ε' ≤ 1 := min_le_left _ _
    refine ((norm_sub_rev _ _).trans_le (hLb t (D (r x, t)) (D (r₀, t)) _ _
      ((norm_le_norm_sub_add _ (D (r₀, t))).trans (by linarith [hDx t])) (by linarith)
      ((norm_le_norm_sub_add _ _).trans (add_le_add (hnx t ht (hx t) (hB.1 t)) le_rfl) |>.trans
        (by linarith)) (by linarith)).2).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add (hDx t) (hnx t ht (hx t) (hB.1 t))) hL).trans ?_
    calc L * (ε' + ε') ≤ (L + 1) * (2 * (ε / (2 * (L + 1)))) := by
          nlinarith [min_le_right 1 (ε / (2 * (L + 1)))]
      _ = ε := by field_simp

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A moved evaluation is an evaluation. -/
theorem evalForms_comp_shift {q : PairPath M → ℝ} (hq : q ∈ evalForms M) (c : ℝ) :
    (fun u => q (shift c u)) ∈ evalForms M := by
  obtain ⟨p, w, rfl⟩ := hq
  exact ⟨(p.1 - c, p.2), w, rfl⟩

omit [ConnectedSpace M] [T2Space M] in
/-- **The vector field on a window about a piece**: where paths come near those of a piece with one
derivative their vector fields come near its vector field. -/
theorem eventually_norm_vectorField_window_sub_le {L : ℝ → Form M} (hL : IsSmoothPath L)
    (hLc : ∀ s, IsConnection (L s)) {Z : ℝ → ℝ → Form M} (hZc : ∀ τ t, IsConnection (Z τ t))
    {κ R : ℝ} (hclose : ∀ w : List (Fin 3), ∀ ε > 0, ∀ᶠ τ in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖e.iteratedDeriv w (Z τ (κ * τ + s) i) x - e.iteratedDeriv w (L s i) x‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ τ in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖vectorField P π (Z τ (κ * τ + s)) i x - vectorField P π (L s) i x‖ ≤ ε := by
  intro ε hε
  choose C hC using fun a => ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hL a).continuous.continuousOn
  set B := ∑ a, |C a|
  have hB : ∀ s ∈ Icc (-R) R, ∀ a x, ‖L s a x‖ ≤ B := fun s hs a x =>
    (hC a (s, x) ⟨hs, mem_univ x⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ a)))
  obtain ⟨K, hK, hKb⟩ := exists_norm_vectorField_sub_le_of_bound P π (B + 1)
  set ε' := min 1 (ε / (K + 1))
  have hε' : 0 < ε' := lt_min one_pos (by positivity)
  filter_upwards [hclose [] ε' hε',
    eventually_all.2 fun c : Fin 3 => hclose [c] ε' hε'] with τ h0 h1 s hs i x
  refine (hKb (Z τ (κ * τ + s)) (L s) ε' (hZc _ _) (hLc s) hε' (fun a y => h0 s hs a y)
    (fun c a y => h1 c s hs a y) (fun a y => ?_)
    (fun a y => (hB s hs a y).trans (le_add_of_nonneg_right zero_le_one)) i x).trans ?_
  · exact (norm_le_norm_sub_add _ (L s a y)).trans (by
      linarith [show ‖Z τ (κ * τ + s) a y - L s a y‖ ≤ ε' from h0 s hs a y, hB s hs a y,
        min_le_left 1 (ε / (K + 1))])
  · refine (mul_le_mul_of_nonneg_left (min_le_right 1 (ε / (K + 1))) hK).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

section Spliced

variable (hπ : IsAdmissible P π) (hT : 1 ≤ T) (hF : IsSmoothFramePath e F)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e) (hσ : ContDiff ℝ ∞ σ)
  (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0)
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}
  {G : parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z → ℝ →
    parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z}
  (hG : AreSegmentTangentsPositive G)

include hπ hT hF hFe hσ hσout hG

/-- **The direction of the phase at points near spliced paths.**  Let borders of the parameter with
a moved evaluation, positive on a velocity, have one sign along spliced paths and frame along all
families near their pieces.  Where points come near the spliced paths and their kernels with the
parameter concentrate on the velocity on the moved window, the phase moves along curves with
positive tangents with this sign, reversed for a window put late. -/
theorem eventually_phaseDirection_of_spliced {r₀ : ℝ} {η : Form M} (hη : IsConnection η)
    {g₀ : M → ℍ[ℝ]} (hg₀ : g₀ ∈ gaugeGroup M) {A₁ B₁ L : ℝ → Form M}
    (hB₁ : IsEndPath e η (gaugeTransform e g₀ (d.rep z)) B₁) {S : ℝ → ℝ → Form M}
    (hS : ∀ τ, IsEndPath e (d.rep a) (gaugeTransform e g₀ (d.rep z)) (S τ)) {a' b' : ℝ → ℝ}
    (hSn : IsNearPieces e atTop a' b' A₁ B₁ S)
    {E : ℝ → parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z}
    (hnear : ∀ ε > 0, ∀ᶠ τ in atTop, ∀ t i y, ‖(E τ).1.2 (t, y) i - S τ t i y‖ ≤ ε)
    (hEn : IsNearPieces e atTop a' b' A₁ B₁ fun τ => pathForm (E τ).1.2)
    (hl : Tendsto (fun τ => (E τ).1.1) atTop (𝓝 r₀))
    {α' β' : Form M} {Bc : ℝ → Form M} (hα' : IsConnection α') (hβ' : IsConnection β')
    (hBc : IsEndPath e α' β' Bc)
    (hEc : ∀ ε > 0, ∀ᶠ τ in atTop, ∀ t, |t| ≤ T + 2 →
      ∀ (h : IsConnection (pathForm (E τ).1.2 t)) (h' : IsConnection (Bc t)),
        ‖(trivialScale e).embed 3 (formField e (pathForm (E τ).1.2 t) h) -
          (trivialScale e).embed 3 (formField e (Bc t) h')‖ ≤ ε)
    {κ : ℝ} (hκ : κ ≠ 0) {R : ℝ} (hL : IsSmoothPath L) (hLc : ∀ s, IsConnection (L s))
    (hEL : ∀ w : List (Fin 3), ∀ ε > 0, ∀ᶠ τ in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖e.iteratedDeriv w (pathForm (E τ).1.2 (κ * τ + s) i) x - e.iteratedDeriv w (L s i) x‖ ≤ ε)
    {q : PairPath M → ℝ} (hq : q ∈ evalForms M)
    (hqv : 0 < q fun t => ((0 : M → ℍ[ℝ]), vectorField P π (L t))) {ρ : ℤ}
    (hsp : ∀ (ψ : ℝ → PairPath M) (R' : ℝ), (∀ᶠ τ in atTop, ψ τ ∈ orientationSubmodule e) →
      (∀ᶠ τ in atTop, ∀ t, R' < |t| → ψ τ t = parameterColumn e (fun _ => F)
        (contractionGradient H K T fun r t => (σ (r, t)).1) r₀ Bc t) →
      (∀ ε > 0, ∀ᶠ τ in atTop, ∀ u : smoothPaths M, (u : PairPath M) = ψ τ -
          parameterColumn e (fun _ => F) (contractionGradient H K T fun r t => (σ (r, t)).1) r₀
            Bc →
        ∀ t, ‖(trivialScale e).embed 3 (pathPairFields e F u t)‖ ≤ ε) →
      (∀ (p : ℝ → ℝ → Form M) (r : ℝ → ℝ), (∀ᶠ τ in atTop, IsEndPath e (d.rep a)
          (gaugeTransform e g₀ (d.rep z)) (p τ)) →
        IsNearPieces e atTop a' b' A₁ B₁ p → Tendsto r atTop (𝓝 r₀) →
        ∀ᶠ τ in atTop, IsPathFraming e (fun t => pathOperatorAt e F
            (contractionGradient H K T (fun r t => (σ (r, t)).1) (r τ)) t (p τ t))
          (parameterBorder (ψ τ) (fun u (_ : Fin 1) => q (shift (-(κ * τ)) u)) 0)) ∧
      ∀ᶠ τ in atTop, IsPathSign e (fun t => pathOperatorAt e F
          (contractionGradient H K T (fun r t => (σ (r, t)).1) r₀) t (S τ t))
        (parameterBorder (ψ τ) (fun u (_ : Fin 1) => q (shift (-(κ * τ)) u)) 0) (d.framing a)
        (pointFraming d (gaugeTransform e g₀ (d.rep z))) ρ)
    (hconc : ∀ r, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ (μ : ℝ), ∀ k ∈ sections e, (μ ≠ 0 ∨ k ≠ 0) →
      parametrisedLinearization e (fun _ => F)
          (contractionGradient H K T fun r t => (σ (r, t)).1) (E τ).1.1 (pathForm (E τ).1.2) μ
          k = 0 →
        ∃ l : ℝ, l ≠ 0 ∧ ∀ s ∈ Icc (-r) r, ∀ y, ‖(k (κ * τ + s)).1 y‖ ≤ ε * |l| ∧
          ∀ i, ‖(k (κ * τ + s)).2 i y - l • vectorField P π (L s) i y‖ ≤ ε * |l|)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : ∀ t, R < |t| → χ t = 0)
    (hpos : 0 < ∫ t, χ t * l2Inner e (vectorField P π (L t)) (vectorField P π (L t)))
    {V : ℝ → ℝ → Form M} (hV : ∀ τ i, Continuous fun p : ℝ × M => V τ p.1 i p.2) {τ₃ : ℝ}
    (hVE : ∀ τ, τ₃ ≤ τ → ∀ t, T + 1 ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t))
    {s : ℤ} (hs : κ < 0 ∧ s = ρ ∨ 0 < κ ∧ s = -ρ) :
    ∀ᶠ τ in atTop, ∃ p, HasDerivAt (fun r => neckPhase e χ κ V τ (G (E τ) r).1.2) p 0 ∧
      (s = 1 ∧ 0 < p ∨ s = -1 ∧ p < 0) := by
  set Gr := contractionGradient H K T fun r t => (σ (r, t)).1
  set γ := gaugeTransform e g₀ (d.rep z)
  have hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A :=
    fun A hA' _ => hπ.2.1 A hA'
  have hmsw := hasMovingSwitchTheory_contraction H K hT hF hFe hσ hσout hnd
  obtain ⟨Φ, Φ', -, -, hGΦ, hout, hb, hb', -, -⟩ :=
    exists_contraction_coefficients (H := H) (K := K) hT hσ hσout
  have hγ := gaugeTransform_mem_criticalSet P π hg₀ (rep_mem_criticalSet d z)
  have hγi := isIrreducible_gaugeTransform (isIrreducible_rep d z) hg₀
  have hend : IsEndFraming P π (d.rep a) (d.framing a) := by
    rw [← pointFraming_rep d a]
    exact isEndFraming_pointFraming d (rep_mem_criticalSet d a) (isIrreducible_rep d a)
  obtain ⟨ε₀, hε₀, hzero⟩ := exists_radius_isPathFraming_rep d hnd z hg₀
  -- the points
  have hE : ∀ τ, ∃ g ∈ gaugeGroup M, IsPathSolution e F (Gr (E τ).1.1) (d.rep a)
      (gaugeTransform e g (d.rep z)) (pathForm (E τ).1.2) := fun τ => by
    obtain ⟨-, B, g, hg, hB, -, hEB⟩ := (E τ).2
    rw [show pathForm (E τ).1.2 = B from
      funext fun t => funext fun i => funext fun y => hEB t y i]
    exact ⟨g, hg, hB⟩
  choose gE hgE hEs using hE
  have hEend : ∀ τ, IsEndPath e (d.rep a) (gaugeTransform e (gE τ) (d.rep z))
      (pathForm (E τ).1.2) := fun τ => ⟨(hEs τ).1, (hEs τ).2.1, (hEs τ).2.2.2⟩
  -- their columns
  set ψ : ℝ → PairPath M := fun τ =>
    parameterColumn e (fun _ => F) Gr (E τ).1.1 (pathForm (E τ).1.2)
  have hψ : ∀ τ, ψ τ ∈ orientationSubmodule e := fun τ =>
    sectionsSubmodule_le_orientationSubmodule (by
      rw [← SetLike.mem_coe, coe_sectionsSubmodule]
      exact (parameterColumn_contraction_mem_sections hF.smooth hT hσ (fun _ _ _ => rfl) hσout
        hFe (hEs τ) (isConnection_rep d a)
        (isConnection_gaugeTransform e (hgE τ) (isConnection_rep d z))).1)
  obtain ⟨hcol0, hcolc⟩ :=
    eventually_norm_parameterColumn_sub_le (H := H) (K := K) hT hF hFe hσ hσout
  obtain ⟨hframe, hkey⟩ := hsp ψ (T + 1) (.of_forall hψ)
    (.of_forall fun τ t ht => by
      exact (hcol0 _ _ _ ((hEs τ).1 t) ht).trans (hcol0 _ _ _ (hBc.1 t) ht).symm)
    (hcolc atTop _ r₀ _ α' β' Bc hα' hβ' hBc hl (.of_forall fun τ => (hEs τ).1) hEc)
  -- the sign at the points, where the borders frame
  have hmoved := eventually_isPathSign_parameter_moved_end
    (hasSwitchTheory_of_isAdmissible hπ) hmsw d hend hγ hγi hε₀
    (fun p hp p' hp' C hC hn => hzero p hp p' hp' C hC hn)
    (.of_forall fun r => hasSplicedSwitchTheory_pathOperatorAt hF.smooth
      (by linarith : (0 : ℝ) ≤ T + 1) hFe (hb r) (hb' r)
      (fun t ht => (hout r t ht).1) (fun t ht => (hout r t ht).2) (hGΦ r) hnd
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL hmx hm hα hβ hγ hx₁ hx₂ hc₁ hc₂ =>
        ⟨isGluedPiece_of_models_left hmx hm hx₂, isGluedPiece_of_models_right hmx hm hc₁,
          exists_spliced_of_models hL hmx hm hα hβ hγ hx₁ hx₂ hc₁ hc₂⟩) (hmsw.switchable r))
    hη hB₁ hl (E := fun τ => pathForm (E τ).1.2)
    (q := fun τ => gaugeTransform e (gE τ) (d.rep z))
    (.of_forall fun τ => ⟨fun y => star (g₀ y) * gE τ y,
      mul_mem_gaugeGroup (star_mem_gaugeGroup hg₀) (hgE τ), by
        rw [← gaugeTransform_mul e hg₀ (mul_mem_gaugeGroup (star_mem_gaugeGroup hg₀) (hgE τ))]
        congr 1
        funext y
        rw [← mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hg₀.2 y]
        simp, hEend τ⟩)
    (fun ε hε => (hnear ε hε).mono fun τ hτ i y => le_of_tendsto'
      (((tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop (hEend τ).2.2.2 i y).sub
        (tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
          (hS τ).2.2.2 i y)).norm) fun t => hτ t i y)
    hEn hS hSn hframe hkey
  -- the windows
  obtain ⟨Rq, εq, hεq, hqsign⟩ := exists_pos_mul_evalForm hq hqv
  have hVv : ∀ ε > 0, ∀ᶠ τ in atTop, ∀ t ∈ Icc (-R) R, ∀ i y,
      ‖V τ (κ * τ + t) i y - vectorField P π (L t) i y‖ ≤ ε := fun ε hε => by
    filter_upwards [eventually_norm_vectorField_window_sub_le hL hLc
      (fun τ t => (hEs τ).1 t) hEL ε hε, eventually_ge_atTop τ₃,
      (tendsto_id.const_mul_atTop (abs_pos.2 hκ)).eventually_ge_atTop (T + 1 + R),
      eventually_ge_atTop 0] with τ h hτ₃ hfar hτ0 t ht i y
    have hfar' : T + 1 + R ≤ |κ * τ| := by
      rw [abs_mul, abs_of_nonneg hτ0]
      exact hfar
    rw [hVE τ hτ₃ _ (by linarith [abs_sub_abs_le_abs_add (κ * τ) t, abs_le.2 ht])]
    exact h t ht i y
  obtain ⟨εw, hεw, hwin⟩ := exists_pos_mul_windowProduct hχ hχs hV
    (fun i => continuous_vectorField_path P π hL hLc i) hpos hVv
  filter_upwards [hmoved, hconc (max Rq R) (min εq εw) (lt_min hεq hεw), hwin,
    eventually_ge_atTop τ₃, (tendsto_id.const_mul_atTop (abs_pos.2 hκ)).eventually_ge_atTop
      (T + 1 + R), eventually_ge_atTop 0] with τ hmv hc hw hτ₃ hfar hτ0
  obtain ⟨μ, k, hks, hker, hsign, hphase⟩ := hG (E τ)
  have hps := hsign (gE τ) (hgE τ) (hEs τ)
  have hko : k ∈ orientationSubmodule e := sectionsSubmodule_le_orientationSubmodule (by
    rw [← SetLike.mem_coe, coe_sectionsSubmodule]
    exact hks)
  set L' := fun t => pathOperatorAt e F (Gr (E τ).1.1) t (pathForm (E τ).1.2 t)
  have hk : pathOperator L' (fun _ => 0) k + μ • ψ τ = 0 := by
    rw [pathOperator_pathOperatorAt_zero, ← parametrisedLinearization_eq_add_column]
    exact hker
  have hfE : IsEndFraming P π (gaugeTransform e (gE τ) (d.rep z))
      ((d.framing z).transport (gaugeConj (gE τ)) (gaugeConj (gE τ)⁻¹)) := by
    rw [← pointFraming_rep_gauge d z (hgE τ)]
    exact isEndFraming_pointFraming d
      (gaugeTransform_mem_criticalSet P π (hgE τ) (rep_mem_criticalSet d z))
      (isIrreducible_gaugeTransform (isIrreducible_rep d z) (hgE τ))
  have hswE := hmsw.switchable (E τ).1.1 _ _ _ _ _ hend hfE (hEend τ)
  obtain ⟨Q, m, hQb, hQpos, -⟩ := id hps
  have hne : μ ≠ 0 ∨ k ≠ 0 := by
    by_contra hcon
    obtain ⟨rfl, rfl⟩ : μ = 0 ∧ k = 0 := by simpa [not_or] using hcon
    have hQ0 : Q 0 0 = 0 := by
      exact (isLinearMap_evalForms (orientationSubmodule e) (hQb.2.2.1 (1 : Fin 2))).map_zero
    simp [hQ0] at hQpos
  obtain ⟨l, hl, hkl⟩ := hc μ k hks hne hker
  have hle : ∀ {r : ℝ}, r ≤ max Rq R → ∀ t ∈ Icc (-r) r, t ∈ Icc (-max Rq R) (max Rq R) :=
    fun hr t ht => ⟨(neg_le_neg hr).trans ht.1, ht.2.trans hr⟩
  have hlq : 0 < l * q (shift (-(κ * τ)) k) := hqsign _ l hl fun t ht y => by
    have hsh : shift (-(κ * τ)) k t = k (κ * τ + t) := by
      simp only [shift]; congr 1; ring
    obtain ⟨h₁, h₂⟩ := hkl t (hle (le_max_left _ _) t ht) y
    rw [hsh]
    exact ⟨by simpa using h₁.trans (by gcongr; exact min_le_left _ _),
      fun i => (h₂ i).trans (by gcongr; exact min_le_left _ _)⟩
  have hlI := hw (fun t => (k t).2) l hl (fun i => (hks.2.1 i).continuous) fun t ht i y =>
    ((hkl t (hle (le_max_right _ _) t ht) y).2 i).trans (by gcongr; exact min_le_right _ _)
  have hfr : IsPathFraming e L'
      (parameterBorder (ψ τ) (fun u (_ : Fin 1) => q (shift (-(κ * τ)) u)) 0) :=
    isPathFraming_parameterBorder_of_ne hswE.linear hQb hko hk hQpos.ne'
      (evalForms_comp_shift hq _) (by simpa using (right_ne_zero_of_mul hlq.ne'))
  have hρs := hmv hfr
  rw [pointFraming_rep_gauge d z (hgE τ)] at hρs
  have hsgn := hps.sign_apply hswE hko hk hfr hρs
  simp only [Pi.zero_apply, zero_mul, add_zero] at hsgn
  refine ⟨_, hphase e χ R κ V τ hχ hχs (hV τ) fun t ht => ?_, ?_⟩
  · have hfar' : T + 1 + R ≤ |κ * τ| := by
      rw [abs_mul, abs_of_nonneg hτ0]
      exact hfar
    have ht' : T + 1 ≤ |κ * τ + t| := by linarith [abs_sub_abs_le_abs_add (κ * τ) t]
    rw [hVE τ hτ₃ _ ht', hFe _ ht']
    exact ⟨isConnection_vectorField P π ((hEs τ).1 _),
      fun φ hφ => l2Inner_covDeriv_vectorField π ((hEs τ).1 _) hφ⟩
  rcases hsgn with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · have hl' : 0 < l := pos_of_mul_pos_left hlq hp.le
    have hI := pos_of_mul_pos_right hlI hl'.le
    rcases hs with ⟨hκ, rfl⟩ | ⟨hκ, rfl⟩
    · exact .inl ⟨rfl, mul_pos (neg_pos.2 hκ) hI⟩
    · exact .inr ⟨rfl, mul_neg_of_neg_of_pos (neg_neg_of_pos hκ) hI⟩
  · have hl' : l < 0 := neg_of_mul_pos_left hlq hp.le
    have hI := neg_of_mul_pos_right hlI hl'.le
    rcases hs with ⟨hκ, rfl⟩ | ⟨hκ, rfl⟩
    · exact .inr ⟨rfl, mul_neg_of_pos_of_neg (neg_pos.2 hκ) hI⟩
    · exact .inl ⟨neg_neg 1, mul_pos_of_neg_of_neg (neg_neg_of_pos hκ) hI⟩

end Spliced

variable {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π) (hT : 1 ≤ T)
  (hF : IsSmoothFramePath e F) (hFe : ∀ t, T + 1 ≤ |t| → F t = e) (hσ : ContDiff ℝ ∞ σ)
  (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0)
  (hreg : IsRegularContraction H K T (fun r t => (σ (r, t)).1) fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => σ (s, t)) r = 0)
  (hdec : ∀ u : ℕ → parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z,
    ∀ r₀ ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w
        (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
          C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ((∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
        ∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))))
  {G : parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z → ℝ →
    parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z}
  (hG : AreSegmentTangentsPositive G)
  {b : IrreducibleCriticalClass P π} {x : ℝ × (ℝ → Form M)} {g : M → ℍ[ℝ]}
  (hg : g ∈ gaugeGroup M)

omit [ConnectedSpace M] [T2Space M] [CompactSpace M] in
/-- A point of the moduli space of a contraction is a smooth path with its early end. -/
theorem isSmoothPath_parametrisedPoint
    (p : parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z) :
    IsSmoothPath (pathForm p.1.2) ∧ (∀ t, IsConnection (pathForm p.1.2 t)) ∧
      IsExpSmall e (Iic 0) fun t => ((0 : M → ℍ[ℝ]), pathForm p.1.2 t - d.rep a) := by
  obtain ⟨-, B₀, g, -, hB₀, -, hEB⟩ := p.2
  rw [show pathForm p.1.2 = B₀ from funext fun t => funext fun i => funext fun y => hEB t y i]
  exact ⟨hB₀.2.1, hB₀.1, hB₀.2.2.2.1⟩

include hM hπ hT hF hFe hσ hσout hreg hrest hdec hG hg

/-- **The sign of the phase before**: along the half-line glued from a trajectory and an
exceptional solution the phase moves along positive tangents with the product of the two signs. -/
theorem IsSegmentHalfLine.eventually_phaseDirection_before
    (hx : x ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b z)
    (hxs : IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) x.1) (d.rep b)
      (gaugeTransform e g (d.rep z)) x.2) {w : ℤ}
    (hw : IsExceptionalSign H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b z x w)
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a b) {s : ℤ}
    (hs : IsTrajectorySign P π (d.framing a)
      ((d.framing b).transport (gaugeConj h) (gaugeConj h⁻¹)) A s)
    {δ₁ τ₁ : ℝ} {ρ l : ℝ → ℝ} {v : ℝ → PairPath M}
    {E : ℝ → parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z}
    {u : ℝ → ℝ → M → ℍ[ℝ]}
    (hE : IsSegmentHalfLine x.1 (fun τ t => preglue (gaugeTransform e h (d.rep b)) A
      (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) δ₁ τ₁ ρ l v E u)
    (hconc : ∀ r, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ (μ : ℝ), ∀ k ∈ sections e, (μ ≠ 0 ∨ k ≠ 0) →
      parametrisedLinearization e (fun _ => F)
          (contractionGradient H K T fun r t => (σ (r, t)).1) (E τ).1.1 (pathForm (E τ).1.2) μ
          k = 0 →
        ∃ l : ℝ, l ≠ 0 ∧ ∀ r' ∈ Icc (-r) r, ∀ y, ‖(k (-2 * τ + r')).1 y‖ ≤ ε * |l| ∧
          ∀ i, ‖(k (-2 * τ + r')).2 i y - l • vectorField P π (A r') i y‖ ≤ ε * |l|)
    (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (τ₃ : ℝ) (hχ : Continuous χ)
    (hχs : ∀ t, R < |t| → χ t = 0)
    (hpos : 0 < ∫ t, χ t * l2Inner e (vectorField P π (A t)) (vectorField P π (A t)))
    (hV : ∀ τ i, Continuous fun q : ℝ × M => V τ q.1 i q.2)
    (hVE : ∀ τ, τ₃ ≤ τ → ∀ t, T + 1 ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t)) :
    ∀ᶠ τ in atTop, ∃ q, HasDerivAt (fun r => neckPhase e χ (-2) V τ (G (E τ) r).1.2) q 0 ∧
      (s * w = 1 ∧ 0 < q ∨ s * w = -1 ∧ q < 0) := by
  have hb := isConnection_rep d b
  have hgz := isConnection_gaugeTransform e hg (isConnection_rep d z)
  have hη := isConnection_gaugeTransform e hA.1 hb
  have hγe := gaugeTransform_mul e hg hA.1 (d.rep z)
  have hA' := isEndPath_of_isFlowLine hA.2.1
  have hxh := isPathSolution_gaugeTransform hF.smooth hFe hA.1
    (fun t _ hB => contractionGradient_gaugeTransform H K T (fun r t => (σ (r, t)).1) hA.1 x.1 t hB)
    hb hgz hxs
  have hxh' : IsEndPath e (gaugeTransform e h (d.rep b))
      (gaugeTransform e (fun y => g y * h y) (d.rep z))
      (fun r => gaugeTransform (F r) h (x.2 r)) := hγe ▸ ⟨hxh.1, hxh.2.1, hxh.2.2.2⟩
  have hγc := isConnection_gaugeTransform e hA.1 hgz
  rw [← hγe] at hγc
  obtain ⟨hclose, hEn⟩ := isNearPieces_of_subseq_decay (isConnection_rep d a) hη hγc hA' hxh'
    (Z := fun τ => pathForm (E τ).1.2) (σ := 1) (fun τ => isSmoothPath_parametrisedPoint (E τ))
    (fun S hS => exists_subseq_velocity_decay hdec hx.1 hE.tendsto_fst hS)
    (fun ε hε => (hE.near ε hε).mono fun τ h' t i y => by rw [one_mul]; exact h' t i y)
  obtain ⟨q, hq, hqv, hsp⟩ := eventually_parameterSign_spliced_before hM hπ hT hF hFe hσ hσout
    hreg hrest hg hx hxs hw hA hs
  rw [← hγe] at hsp
  refine eventually_phaseDirection_of_spliced hπ hT hF hFe hσ hσout hG hη
    (mul_mem_gaugeGroup hg hA.1) (L := A) hxh'
    (fun τ => (isEndPath_preglue (isConnection_rep d a) hγc hη hA'.1 hA'.2.1 hxh'.1 hxh'.2.1
      hA'.2.2.1 hxh'.2.2.2 τ).comp_add_time (isConnection_rep d a) hγc τ)
    (isNearPieces_of_close (σ := 1) (isConnection_rep d a) hη hγc hA' hxh'
      fun _ ε hε => .of_forall fun τ t i y => by simpa using hε.le)
    hE.near hEn hE.tendsto_fst hη hγc hxh' (fun ε hε => ?_) (by norm_num) (R := R) hA'.2.1
    hA'.1 (fun v ε hε => ?_) hq hqv hsp hconc hχ hχs hpos hV hVE (.inl ⟨by norm_num, rfl⟩)
  · filter_upwards [hEn 3 0 ε hε, eventually_ge_atTop (T + 2)] with τ hτ hτT t ht hp hp'
    have hz : ∀ r : ℝ, r - 1 * r = 0 := fun r => by ring
    have := hτ.2 t (by linarith [(abs_le.1 ht).1]) hp (by simpa only [hz, sub_zero] using hp')
    simpa only [hz, sub_zero] using this
  · filter_upwards [hclose v ε hε, eventually_ge_atTop (R + 1)] with τ hτ hτR r hr i y
    have := hτ (-2 * τ + r) i y
    rwa [preglue_of_le _ _ _ _ (by linarith [hr.2]), show -2 * τ + r + 1 * τ + τ = r by ring]
      at this

/-- **The sign of the phase after**: along the half-line glued from an exceptional solution and a
trajectory the phase moves along positive tangents with the product of the two signs. -/
theorem IsSegmentHalfLine.eventually_phaseDirection_after
    (hx : x ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a b)
    (hxs : IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) x.1) (d.rep a)
      (gaugeTransform e g (d.rep b)) x.2) {w : ℤ}
    (hw : IsExceptionalSign H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a b x w)
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d b z) {s : ℤ}
    (hs : IsTrajectorySign P π (d.framing b)
      ((d.framing z).transport (gaugeConj h) (gaugeConj h⁻¹)) A s)
    {δ₁ τ₁ : ℝ} {ρ l : ℝ → ℝ} {v : ℝ → PairPath M}
    {E : ℝ → parametrisedModuli H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z}
    {u : ℝ → ℝ → M → ℍ[ℝ]}
    (hE : IsSegmentHalfLine x.1 (fun τ t => preglue (gaugeTransform e g (d.rep b)) x.2
      (fun r => gaugeTransform e g (A r)) τ (t - τ)) δ₁ τ₁ ρ l v E u)
    (hconc : ∀ r, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ (μ : ℝ), ∀ k ∈ sections e, (μ ≠ 0 ∨ k ≠ 0) →
      parametrisedLinearization e (fun _ => F)
          (contractionGradient H K T fun r t => (σ (r, t)).1) (E τ).1.1 (pathForm (E τ).1.2) μ
          k = 0 →
        ∃ l : ℝ, l ≠ 0 ∧ ∀ r' ∈ Icc (-r) r, ∀ y, ‖(k (2 * τ + r')).1 y‖ ≤ ε * |l| ∧
          ∀ i, ‖(k (2 * τ + r')).2 i y -
            l • vectorField P π (gaugeTransform e g (A r')) i y‖ ≤ ε * |l|)
    (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (τ₃ : ℝ) (hχ : Continuous χ)
    (hχs : ∀ t, R < |t| → χ t = 0)
    (hpos : 0 < ∫ t, χ t * l2Inner e (vectorField P π (gaugeTransform e g (A t)))
      (vectorField P π (gaugeTransform e g (A t))))
    (hV : ∀ τ i, Continuous fun q : ℝ × M => V τ q.1 i q.2)
    (hVE : ∀ τ, τ₃ ≤ τ → ∀ t, T + 1 ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t)) :
    ∀ᶠ τ in atTop, ∃ q, HasDerivAt (fun r => neckPhase e χ 2 V τ (G (E τ) r).1.2) q 0 ∧
      (w * s = 1 ∧ 0 < q ∨ w * s = -1 ∧ q < 0) := by
  have hb := isConnection_rep d b
  have hhz := isConnection_gaugeTransform e hA.1 (isConnection_rep d z)
  have hη := isConnection_gaugeTransform e hg hb
  have hγe := gaugeTransform_mul e hA.1 hg (d.rep z)
  have hxs' : IsEndPath e (d.rep a) (gaugeTransform e g (d.rep b)) x.2 :=
    ⟨hxs.1, hxs.2.1, hxs.2.2.2⟩
  have hAg : IsEndPath e (gaugeTransform e g (d.rep b))
      (gaugeTransform e (fun y => h y * g y) (d.rep z)) (fun r => gaugeTransform e g (A r)) :=
    hγe ▸ isEndPath_of_isFlowLine (isFlowLine_gaugeTransform hg hb hhz hA.2.1)
  have hγc := isConnection_gaugeTransform e hg hhz
  rw [← hγe] at hγc
  obtain ⟨hclose, hEn⟩ := isNearPieces_of_subseq_decay (isConnection_rep d a) hη hγc hxs' hAg
    (Z := fun τ => pathForm (E τ).1.2) (σ := -1) (fun τ => isSmoothPath_parametrisedPoint (E τ))
    (fun S hS => exists_subseq_velocity_decay hdec hx.1 hE.tendsto_fst hS)
    (fun ε hε => (hE.near ε hε).mono fun τ h' t i y => by
      rw [neg_one_mul, ← sub_eq_add_neg]
      exact h' t i y)
  obtain ⟨q, hq, hqv, hsp⟩ := eventually_parameterSign_spliced_after hM hπ hT hF hFe hσ hσout
    hreg hrest hg hx hxs hw hA hs
  rw [← hγe] at hsp
  refine eventually_phaseDirection_of_spliced hπ hT hF hFe hσ hσout hG hη
    (mul_mem_gaugeGroup hA.1 hg) (L := fun r => gaugeTransform e g (A r)) hAg
    (fun τ => by
      simpa [sub_eq_add_neg] using (isEndPath_preglue (isConnection_rep d a) hγc hη hxs'.1 hxs'.2.1
        hAg.1 hAg.2.1 hxs'.2.2.1 hAg.2.2.2 τ).comp_add_time (isConnection_rep d a) hγc (-τ))
    (isNearPieces_of_close (σ := -1) (isConnection_rep d a) hη hγc hxs' hAg
      fun _ ε hε => .of_forall fun τ t i y => by simpa [sub_eq_add_neg] using hε.le)
    hE.near hEn hE.tendsto_fst (isConnection_rep d a) hη hxs' (fun ε hε => ?_) (by norm_num)
    (R := R) hAg.2.1 hAg.1 (fun v ε hε => ?_) hq hqv hsp hconc hχ hχs hpos hV hVE
    (.inr ⟨by norm_num, (neg_neg _).symm⟩)
  · filter_upwards [hEn 3 0 ε hε, eventually_ge_atTop (T + 2)] with τ hτ hτT t ht hp hp'
    have hz : ∀ r : ℝ, -r - -1 * r = 0 := fun r => by ring
    have := hτ.1 t (by linarith [(abs_le.1 ht).2]) hp (by simpa only [hz, sub_zero] using hp')
    simpa only [hz, sub_zero] using this
  · filter_upwards [hclose v ε hε, eventually_ge_atTop (R + 1)] with τ hτ hτR r hr i y
    have := hτ (2 * τ + r) i y
    rwa [preglue_of_ge _ _ _ _ (by linarith [hr.1]), show 2 * τ + r + -1 * τ - τ = r by ring]
      at this

end FarTopology.InstantonClosed

end
