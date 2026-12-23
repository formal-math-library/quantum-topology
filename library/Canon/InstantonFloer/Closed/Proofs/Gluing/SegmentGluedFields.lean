/-
A trajectory and a solution along a segment glued at slowly moving parameters.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.AuxiliaryPair
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFieldsAfter
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentGluedPieces
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentHalfLineData

/-!
# Gluing along a segment

A regular trajectory of index one between ends with injective Hessians and a solution along a
segment without kernel with the parameter, spliced at each large length, have small decaying
sections at parameters near that of the solution which solve the equations there and move slowly
with the length.

## Main results

* `FarTopology.InstantonClosed.exists_twoSegmentCorrection_before`: the trajectory first.
* `FarTopology.InstantonClosed.exists_twoSegmentCorrection_after`: the solution first.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {F : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {R : ℝ} (hR : 0 ≤ R) (hFe : ∀ t, R ≤ |t| → F t = e)
  {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ) (hσR : ∀ r t, R ≤ |t| → σ (r, t) = π)
  {σ' : ℝ × ℝ → P'.Element} (hσ' : ContDiff ℝ ∞ σ') (hσ'R : ∀ r t, R ≤ |t| → σ' (r, t) = 0)
  {G : ℝ → ℝ → Form M → Form M}
  (hGσ : ∀ r t B, IsConnection B → G r t B = P.gradient (σ (r, t)) B +
    matForm (cofactorField e' e) (P'.gradient (σ' (r, t)) (matForm (e.transition e') B)))
  (hGπ : ∀ r t, R ≤ |t| → G r t = P.gradient π)
  {δ : ℝ} (hδ : IsShift P π δ) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  {α η γ : Form M} {r₀ : ℝ} {L L' : ℝ → Form M}

include hF hR hFe hσ hσR hσ' hσ'R hGσ hGπ hδ hM

-- the fields on the completions unfold slowly
set_option maxHeartbeats 1600000 in
/-- **A trajectory glued before a solution on a segment.**  At all large lengths decaying sections
correct the spliced paths to solutions at parameters near that of the solution; they are small,
move slowly with the length and their forms decay uniformly in the length. -/
theorem exists_twoSegmentCorrection_before (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hη : η ∈ criticalSet P π ∧ IsIrreducible e η) (hγ : γ ∈ criticalSet P π ∧ IsIrreducible e γ)
    (hnd : ∀ c ∈ criticalSet P π, IsIrreducible e c → IsNondegenerate P π c)
    (hL : InstantonFloer.Closed.IsFlowLine P π α η L) (hregL : IsRegular P π L)
    (hidx : HasIndexOne P π L) (hL' : IsPathSolution e F (G r₀) η γ L')
    (hreg : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (parametrisedLinearization e (fun _ => F) G r₀ L' τ u t).2 = (w t).2)
    (hker : ∀ τ, ∀ u ∈ sections e,
      parametrisedLinearization e (fun _ => F) G r₀ L' τ u = 0 → τ = 0 ∧ u = 0) :
    ∃ (δ τ₁ : ℝ) (ρ l : ℝ → ℝ) (v : ℝ → PairPath M),
      IsSegmentCorrection e F G r₀ (fun τ t => preglue η L L' τ (t + τ)) δ τ₁ ρ l v := by
  have hG : ∀ r t b, IsConnection b → IsConnection (G r t b) := fun r t b hb =>
    hGσ r t b hb ▸ isConnection_twoGradient P P' _ _ hb
  obtain ⟨Φ, Λ, hd⟩ := exists_twoSegmentFieldData hF hσ hσ' hGσ hG hFe hσR hσ'R
  obtain ⟨hΦ, hΦv, hΛs, hΛv, -, -, -, -, hdΦ, hcolΦ⟩ := hd 3 (by norm_num)
  obtain ⟨hΦd, hΦD, hLip⟩ := exists_lipschitz_segmentMaps hΦ (hΛs 0)
  set a₁ : ℝ := R + 1
  have ha : ∀ s, s ≤ -a₁ → R < |s| := fun s hs => by linarith [neg_le_abs s]
  have hb : ∀ s, a₁ ≤ s → R < |s| := fun s hs => by linarith [le_abs_self s]
  have hFa : F (-a₁) = e := hFe _ (ha _ le_rfl).le
  have hΦeq := fun {s t : ℝ} (hs : R < |s|) (ht : R < |t|) =>
    eq_of_segment_values hF hG hFe hGπ hΦv hΦ.contDiff.continuous hs ht
  have hΛeq : ∀ s, R ≤ |s| → Λ 3 s = Λ 3 (-a₁) := fun s hs =>
    SolvableOperator.ext_embed (hT := (trivialScale e)) (m := 3) fun u =>
      SolvableOperator.ext_embed (hT := (trivialScale e)) (m := 3) fun v => by
        rw [hΛv, hΛv]
        simp only [(frameMultipliers_congr F ((hFe s hs).trans hFa.symm)).1]
  -- the pieces
  obtain ⟨μ₁, hμ₁, h₁⟩ := exists_isDecayingPiece_frameTrajectory (e := e) hL hα.1.1 hη.1.1
  obtain ⟨C₁, hp₁, -⟩ := h₁ 3
  obtain ⟨μ₂, hμ₂, h₂⟩ := exists_isDecayingPiece_rests hF (e₀ := e) (e₁ := e) (r₀ := -R) (r₁ := R)
    (fun t ht => hFe t ((le_neg.2 ht).trans (neg_le_abs t)))
    (fun t ht => hFe t (ht.trans (le_abs_self t)))
    ⟨hL'.1, hL'.2.1, hL'.2.2.2.1, hL'.2.2.2.2⟩ hη.1.1 hγ.1.1
  obtain ⟨C₂, d', -, hp₂⟩ := h₂ 3
  simp only [frameFields_self] at hp₁ hp₂
  -- the glued fields
  obtain ⟨δ', μ, C, c, T₀, sp, w, v, P₀, Q, hδ', -, hδμ, hT₀, hall⟩ :=
    exists_gluedParameter_before (i := toCompletion) (A := movingOrderHessian e F 3)
      (A₁ := movingOrderHessian e F 3 (-a₁)) (Φ := fun s q => Φ 3 (s, q)) (Λ := Λ 3) (r₀ := r₀)
      (p := fun s => (trivialScale e).embed 3 (formField e (L s) (hL.1 s)))
      (d := fun s => (trivialScale e).embed 3
        (formField e (vectorField P π (L s)) (isConnection_vectorField P π (hL.1 s))))
      (p' := fun s => (trivialScale e).embed 3
        (frameFields e (F s) (formField (F s) (L' s) (hL'.1 s))))
      (g := fun u => (trivialScale e).embed 3
        (formPart (extendedHessianEnd isConnection_trivial (formField e (L u) (hL.1 u))) -
          extendedHessianEnd isConnection_trivial (formField e (L u) (hL.1 u))))
      (g' := fun u => (trivialScale e).embed 3
        (formPart (frameHessian e (F u) (frameFields e (F u) (formField (F u) (L' u) (hL'.1 u)))) -
          frameHessian e (F u) (frameFields e (F u) (formField (F u) (L' u) (hL'.1 u)))))
      (b := (trivialScale e).embed 3 (formField e η hη.1.1)) (a₀ := -a₁) (a₁ := a₁)
      ⟨min μ₁ μ₂, max C₁ C₂, d', lt_min hμ₁ hμ₂, hp₁.mono (le_max_left _ _) (min_le_left _ _),
        hp₂.mono (le_max_right _ _) (min_le_right _ _)⟩
      (fun s hs => by simp only [movingOrderHessian, (hFe s (ha s hs).le).trans hFa.symm])
      ⟨fun s hs => funext fun q => hΦeq (hb s hs) (hb _ le_rfl) q.1 q.1 q.2,
        fun s hs => funext fun q => hΦeq (ha s hs) (ha _ le_rfl) q.1 q.1 q.2⟩
      (fun s hs r x => hs.elim (fun h => hΦeq (ha s h) (ha s h) r r₀ x)
        fun h => hΦeq (hb s h) (hb s h) r r₀ x)
      (fun s hs => hΛeq s (ha s hs).le) hΦd hΦ.contDiff.continuous hΦD
      (contDiff_of_forall_isBddSmooth hΛs).continuous hLip
      (isWeakPath_segmentTrajectory hF hG hFe hGπ hΦv (ha _ le_rfl) hL r₀)
      (isWeakPath_movingPiece hF (hG r₀) hL'.1 hL'.2.1 hL'.2.2.1 3
        (Φ := fun t x => Φ 3 (t, (r₀, x))) fun t u => hΦv t r₀ u)
      (fun B' col hB' hcol => exists_segmentSolutionPiece hF hFe hR hσ hσR hσ' hσ'R hGσ
        (hΦ.contDiff.differentiable (by simp)) hdΦ hcolΦ hδ hM hη hγ hL' hreg hker (fun t => rfl)
        B' col hB' hcol)
      (by
        obtain ⟨B₁, hB₁, honto, k, hk0, hk, hkw, hker₁⟩ := exists_frameTrajectoryPiece (e := e) hL
          hα.1.1 hη.1.1 hregL hidx
          (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2 (hnd _ hα.1 hα.2))
          (injective_hessianEnd_of_isNondegenerate hη.1.1 hη.2 (hnd _ hη.1 hη.2))
          (n := 3) (by norm_num) (Φ := fun x => Φ 3 (-a₁, (r₀, x))) (Λ := Λ 3 (-a₁))
          fun b hb' u => by
            have h := hdΦ (-a₁) r₀ hb' u
            rw [movingPathTerm_eq_of_rest (hFt := (continuous_abs.continuousAt.eventually
              (lt_mem_nhds (ha _ le_rfl))).mono fun s hs => hFe s hs.le)
              (hη' := hσ'R r₀ _ (ha _ le_rfl).le), hσR r₀ _ (ha _ le_rfl).le, LinearMap.sub_apply,
              neg_sub] at h
            rw [hFa] at h
            simpa only [frameFields_self] using h
        have hA₁ : orderOperator (trivialScale e) 3 (-frameHessian e e) =
            movingOrderHessian e F 3 (-a₁) := by rw [movingOrderHessian, hFa]
        simp only [frameFields_self, hA₁] at hB₁ honto hk hkw hker₁
        exact ⟨B₁, fun s => by rw [hB₁, (fderiv_slice_parts
          (hΦ.contDiff.differentiable (by simp)) _ _ _).1], honto, k, hk0, hk, hkw, hker₁⟩)
  -- the sections
  set T₂ : ℝ := max T₀ (R + 1)
  have hT₂ : ∀ T, T₂ ≤ T → T₀ ≤ T ∧ R + 1 ≤ T := fun T hT =>
    ⟨(le_max_left _ _).trans hT, (le_max_right _ _).trans hT⟩
  have hFl : ∀ t, t ≤ -R → F t = e := fun t ht => hFe t ((le_neg.2 ht).trans (neg_le_abs t))
  obtain ⟨D, -, hend⟩ := exists_weightExponent_end_bounds
  have hw := fun s => hend δ' hδ'.le s
  set C₀ : ℝ := δ' + δ' * a₁
  obtain ⟨τ₁, u, ρ, hτ₁, hρ, hρK, hlc, hu⟩ := exists_parameterSections_before hF hG hFe hGπ
    (fun k hk => (hd k hk).1) (fun k hk => (hd k hk).2.1) (fun k hk => (hd k hk).2.2.2.2.1)
    (fun k hk => (hd k hk).2.2.1) (fun k hk => (hd k hk).2.2.2.1)
    (fun k hk => (hd k hk).2.2.2.2.2.1) hα.1.1 hη.1.1 hγ.1.1 hL hL' (n := 3) le_rfl
    (φ₀ := fun s => weightExponent 0 δ' (s - -a₁))
    (d₀ := fun s => deriv (weightExponent 0 δ') (s - -a₁))
    (φ₁ := fun s => weightExponent (-δ') 0 (s + -a₁))
    (d₁ := fun s => deriv (weightExponent (-δ') 0) (s + -a₁))
    (δ := δ') (C₀ := C₀) (μ := μ) (C := C) (T₀ := T₂) hδ' hδμ
    (le_max_of_le_left (by linarith))
    (fun s => ⟨(hw _).2.1.1.comp_sub_const s (-a₁), (hw _).2.1.2.1, by
      nlinarith [(hw (s - -a₁)).2.1.2.2.1, mul_nonneg hδ'.le (show 0 ≤ a₁ by linarith)]⟩)
    (fun s => ⟨(hw _).1.1.comp_add_const s (-a₁), (hw _).1.2.1, by
      nlinarith [(hw (s + -a₁)).1.2.2.1, mul_nonneg hδ'.le (show 0 ≤ a₁ by linarith)]⟩)
    (fun j => (isBddSmooth_deriv_weightExponent 0 δ' j).comp_sub_const (-a₁))
    (fun j => by
      simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using
        (isBddSmooth_deriv_weightExponent (-δ') 0 j).comp_sub_const a₁)
    (sp := sp) (w := w) (v := v) (P₀ := P₀)
    (fun T hT => ⟨fun s => by
        rw [(hall T (hT₂ T hT).1).1 s]
        exact (map_fields_preglue_before ((trivialScale e).embed 3) hFl hη.1.1 hL.1 hL'.1 _
          (hT₂ T hT).2 s).symm,
      fun s => by rw [(hall T (hT₂ T hT).1).2.1 s, add_right_comm s (-a₁) (2 * T)],
      (hall T (hT₂ T hT).1).2.2.1⟩)
    (fun T hT => (hall T (hT₂ T hT).1).2.2.2.1)
    (fun T hT => (hall T (hT₂ T hT).1).2.2.2.2.1)
    (fun T T' hT hTT => ((hall T (hT₂ T hT).1).2.2.2.2.2.1 T' hTT).imp id fun h => h.1)
  obtain ⟨D', hdec⟩ := exists_segmentCorrection_decay hF hFe (n := 3) le_rfl (δ := δ') (C₀ := C₀)
    hδμ.le (T₁ := τ₁) (φ := fun T t => weightExponent 0 δ' (t - -a₁) +
      weightExponent (-δ') 0 (t + 2 * T + -a₁))
    (le_trans (le_max_of_le_left (by linarith)) hτ₁) (fun T hT t => by
      obtain ⟨-, h1, h2, -⟩ := (hw (t - -a₁)).2.1
      obtain ⟨-, h3, h4, -⟩ := (hw (t + 2 * T + -a₁)).1
      rcases abs_choice t with h | h <;> rw [h] <;>
        nlinarith [mul_nonneg hδ'.le hT, mul_nonneg hδ'.le (show 0 ≤ a₁ by linarith)])
    (u := u) (w := w) (fun T hT t => (hu T hT).2.2.1 t)
    fun T hT => (hall T (hT₂ T (hτ₁.trans hT)).1).2.2.2.2.1
  exact ⟨δ', τ₁, ρ, fun T => r₀ + sp T, fun T => (u T : PairPath M),
    { pos := hδ'
      tendsto := hρ
      bounded := hρK
      parameter := fun T hT => (hu T hT).1
      continuousOn_parameter := hlc
      equation := fun T hT => ⟨(hu T hT).2.1, (hu T hT).2.2.2.1⟩
      bound := fun T hT => (hu T hT).2.2.2.2.1
      speed := fun T hT => (hu T hT).2.2.2.2.2
      decay := ⟨D', hdec⟩ }⟩

-- the fields on the completions unfold slowly
set_option maxHeartbeats 1600000 in
/-- **A trajectory glued after a solution on a segment.**  At all large lengths decaying sections
correct the spliced paths to solutions at parameters near that of the solution; they are small,
move slowly with the length and their forms decay uniformly in the length. -/
theorem exists_twoSegmentCorrection_after (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hη : η ∈ criticalSet P π ∧ IsIrreducible e η) (hγ : γ ∈ criticalSet P π ∧ IsIrreducible e γ)
    (hnd : ∀ c ∈ criticalSet P π, IsIrreducible e c → IsNondegenerate P π c)
    (hL : IsPathSolution e F (G r₀) α η L)
    (hreg : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (parametrisedLinearization e (fun _ => F) G r₀ L τ u t).2 = (w t).2)
    (hker : ∀ τ, ∀ u ∈ sections e,
      parametrisedLinearization e (fun _ => F) G r₀ L τ u = 0 → τ = 0 ∧ u = 0)
    (hL' : InstantonFloer.Closed.IsFlowLine P π η γ L') (hregL : IsRegular P π L')
    (hidx : HasIndexOne P π L') :
    ∃ (δ τ₁ : ℝ) (ρ l : ℝ → ℝ) (v : ℝ → PairPath M),
      IsSegmentCorrection e F G r₀ (fun τ t => preglue η L L' τ (t - τ)) δ τ₁ ρ l v := by
  have hG : ∀ r t b, IsConnection b → IsConnection (G r t b) := fun r t b hb =>
    hGσ r t b hb ▸ isConnection_twoGradient P P' _ _ hb
  obtain ⟨Φ, Λ, hd⟩ := exists_twoSegmentFieldData hF hσ hσ' hGσ hG hFe hσR hσ'R
  obtain ⟨hΦ, hΦv, hΛs, hΛv, -, -, -, -, hdΦ, hcolΦ⟩ := hd 3 (by norm_num)
  obtain ⟨hΦd, hΦD, hLip⟩ := exists_lipschitz_segmentMaps hΦ (hΛs 0)
  set a₁ : ℝ := R + 1
  have ha : ∀ s, s ≤ -a₁ → R < |s| := fun s hs => by linarith [neg_le_abs s]
  have hb : ∀ s, a₁ ≤ s → R < |s| := fun s hs => by linarith [le_abs_self s]
  have hFa : F a₁ = e := hFe _ (hb _ le_rfl).le
  have hΦeq := fun {s t : ℝ} (hs : R < |s|) (ht : R < |t|) =>
    eq_of_segment_values hF hG hFe hGπ hΦv hΦ.contDiff.continuous hs ht
  have hΛeq : ∀ s, R ≤ |s| → Λ 3 s = Λ 3 a₁ := fun s hs =>
    SolvableOperator.ext_embed (hT := (trivialScale e)) (m := 3) fun u =>
      SolvableOperator.ext_embed (hT := (trivialScale e)) (m := 3) fun v => by
        rw [hΛv, hΛv]
        simp only [(frameMultipliers_congr F ((hFe s hs).trans hFa.symm)).1]
  have hFr : ∀ t, R ≤ t → F t = e := fun t ht => hFe t (ht.trans (le_abs_self t))
  -- the pieces
  obtain ⟨μ₁, hμ₁, h₁⟩ := exists_isDecayingPiece_rests hF (e₀ := e) (e₁ := e) (r₀ := -R) (r₁ := R)
    (fun t ht => hFe t ((le_neg.2 ht).trans (neg_le_abs t))) hFr
    ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩ hα.1.1 hη.1.1
  obtain ⟨C₁, d₀, hp₁, -⟩ := h₁ 3
  obtain ⟨μ₂, hμ₂, h₂⟩ := exists_isDecayingPiece_frameTrajectory (e := e) hL' hη.1.1 hγ.1.1
  obtain ⟨C₂, -, hp₂⟩ := h₂ 3
  simp only [frameFields_self] at hp₁ hp₂
  -- the glued fields
  obtain ⟨δ', μ, C, c, T₀, sp, w, v, P₀, Q, hδ', -, hδμ, hT₀, hall⟩ :=
    exists_gluedParameter_after (i := toCompletion) (A := movingOrderHessian e F 3)
      (A₁ := movingOrderHessian e F 3 a₁) (Φ := fun s q => Φ 3 (s, q)) (Λ := Λ 3) (r₀ := r₀)
      (p := fun s => (trivialScale e).embed 3
        (frameFields e (F s) (formField (F s) (L s) (hL.1 s))))
      (p' := fun s => (trivialScale e).embed 3 (formField e (L' s) (hL'.1 s)))
      (d' := fun s => (trivialScale e).embed 3
        (formField e (vectorField P π (L' s)) (isConnection_vectorField P π (hL'.1 s))))
      (g := fun u => (trivialScale e).embed 3
        (formPart (frameHessian e (F u) (frameFields e (F u) (formField (F u) (L u) (hL.1 u)))) -
          frameHessian e (F u) (frameFields e (F u) (formField (F u) (L u) (hL.1 u)))))
      (g' := fun u => (trivialScale e).embed 3
        (formPart (extendedHessianEnd isConnection_trivial (formField e (L' u) (hL'.1 u))) -
          extendedHessianEnd isConnection_trivial (formField e (L' u) (hL'.1 u))))
      (b := (trivialScale e).embed 3 (formField e η hη.1.1)) (a₀ := -a₁) (a₁ := a₁)
      ⟨min μ₁ μ₂, max C₁ C₂, d₀, lt_min hμ₁ hμ₂, hp₁.mono (le_max_left _ _) (min_le_left _ _),
        hp₂.mono (le_max_right _ _) (min_le_right _ _)⟩
      (fun s hs => by simp only [movingOrderHessian, (hFe s (hb s hs).le).trans hFa.symm])
      ⟨fun s hs => funext fun q => hΦeq (hb s hs) (hb _ le_rfl) q.1 q.1 q.2,
        fun s hs => funext fun q => hΦeq (ha s hs) (ha _ le_rfl) q.1 q.1 q.2⟩
      (fun s hs r x => hs.elim (fun h => hΦeq (ha s h) (ha s h) r r₀ x)
        fun h => hΦeq (hb s h) (hb s h) r r₀ x)
      (fun s hs => hΛeq s (hb s hs).le) hΦd hΦ.contDiff.continuous hΦD
      (contDiff_of_forall_isBddSmooth hΛs).continuous hLip
      (isWeakPath_movingPiece hF (hG r₀) hL.1 hL.2.1 hL.2.2.1 3
        (Φ := fun t x => Φ 3 (t, (r₀, x))) fun t u => hΦv t r₀ u)
      (isWeakPath_segmentTrajectory hF hG hFe hGπ hΦv (hb _ le_rfl) hL' r₀)
      (fun B' col hB' hcol => exists_segmentSolutionPiece hF hFe hR hσ hσR hσ' hσ'R hGσ
        (hΦ.contDiff.differentiable (by simp)) hdΦ hcolΦ hδ hM hα hη hL hreg hker (fun t => rfl)
        B' col hB' hcol)
      (by
        obtain ⟨B₁, hB₁, honto, k, hk0, hk, hkw, hker₁⟩ := exists_frameTrajectoryPiece (e := e) hL'
          hη.1.1 hγ.1.1 hregL hidx
          (injective_hessianEnd_of_isNondegenerate hη.1.1 hη.2 (hnd _ hη.1 hη.2))
          (injective_hessianEnd_of_isNondegenerate hγ.1.1 hγ.2 (hnd _ hγ.1 hγ.2))
          (n := 3) (by norm_num) (Φ := fun x => Φ 3 (a₁, (r₀, x))) (Λ := Λ 3 a₁)
          fun b hb' u => by
            have h := hdΦ a₁ r₀ hb' u
            rw [movingPathTerm_eq_of_rest (hFt := (continuous_abs.continuousAt.eventually
              (lt_mem_nhds (hb _ le_rfl))).mono fun s hs => hFe s hs.le)
              (hη' := hσ'R r₀ _ (hb _ le_rfl).le), hσR r₀ _ (hb _ le_rfl).le, LinearMap.sub_apply,
              neg_sub] at h
            rw [hFa] at h
            simpa only [frameFields_self] using h
        have hA₁ : orderOperator (trivialScale e) 3 (-frameHessian e e) =
            movingOrderHessian e F 3 a₁ := by rw [movingOrderHessian, hFa]
        simp only [frameFields_self, hA₁] at hB₁ honto hk hkw hker₁
        exact ⟨B₁, fun s => by rw [hB₁, (fderiv_slice_parts
          (hΦ.contDiff.differentiable (by simp)) _ _ _).1], honto, k, hk0, hk, hkw, hker₁⟩)
  -- the sections
  set T₂ : ℝ := max T₀ (R + 1)
  have hT₂ : ∀ T, T₂ ≤ T → T₀ ≤ T ∧ R + 1 ≤ T := fun T hT =>
    ⟨(le_max_left _ _).trans hT, (le_max_right _ _).trans hT⟩
  obtain ⟨D, -, hend⟩ := exists_weightExponent_end_bounds
  have hw := fun s => hend δ' hδ'.le s
  set C₀ : ℝ := δ' + δ' * a₁
  obtain ⟨τ₁, u, ρ, hτ₁, hρ, hρK, hlc, hu⟩ := exists_parameterSections_after hF hG hFe hGπ
    (fun k hk => (hd k hk).1) (fun k hk => (hd k hk).2.1) (fun k hk => (hd k hk).2.2.2.2.1)
    (fun k hk => (hd k hk).2.2.1) (fun k hk => (hd k hk).2.2.2.1)
    (fun k hk => (hd k hk).2.2.2.2.2.1) hα.1.1 hη.1.1 hγ.1.1 hL hL' (n := 3) le_rfl
    (φ₀ := fun s => weightExponent (-δ') 0 (s - a₁))
    (d₀ := fun s => deriv (weightExponent (-δ') 0) (s - a₁))
    (φ₁ := fun s => weightExponent 0 δ' (s + a₁))
    (d₁ := fun s => deriv (weightExponent 0 δ') (s + a₁))
    (δ := δ') (C₀ := C₀) (μ := μ) (C := C) (T₀ := T₂) hδ' hδμ
    (le_max_of_le_left (by linarith))
    (fun s => ⟨(hw _).1.1.comp_sub_const s a₁, (hw _).1.2.1, by
      nlinarith [(hw (s - a₁)).1.2.2.1, mul_nonneg hδ'.le (show 0 ≤ a₁ by linarith)]⟩)
    (fun s => ⟨(hw _).2.1.1.comp_add_const s a₁, (hw _).2.1.2.1, by
      nlinarith [(hw (s + a₁)).2.1.2.2.1, mul_nonneg hδ'.le (show 0 ≤ a₁ by linarith)]⟩)
    (fun j => (isBddSmooth_deriv_weightExponent (-δ') 0 j).comp_sub_const a₁)
    (fun j => by
      simpa only [sub_neg_eq_add] using
        (isBddSmooth_deriv_weightExponent 0 δ' j).comp_sub_const (-a₁))
    (sp := sp) (w := w) (v := v) (P₀ := P₀)
    (fun T hT => ⟨fun s => by
        rw [(hall T (hT₂ T hT).1).1 s]
        exact (map_fields_preglue_after ((trivialScale e).embed 3) hFr hη.1.1 hL.1 hL'.1 _
          (hT₂ T hT).2 s).symm,
      fun s => by
        rw [(hall T (hT₂ T hT).1).2.1 s, show s + a₁ - 2 * T = s - 2 * T + a₁ by ring],
      (hall T (hT₂ T hT).1).2.2.1⟩)
    (fun T hT => (hall T (hT₂ T hT).1).2.2.2.1)
    (fun T hT => (hall T (hT₂ T hT).1).2.2.2.2.1)
    (fun T T' hT hTT => ((hall T (hT₂ T hT).1).2.2.2.2.2.1 T' hTT).imp id fun h => h.1)
  obtain ⟨D', hdec⟩ := exists_segmentCorrection_decay hF hFe (n := 3) le_rfl (δ := δ') (C₀ := C₀)
    hδμ.le (T₁ := τ₁) (φ := fun T t => weightExponent (-δ') 0 (t - a₁) +
      weightExponent 0 δ' (t - 2 * T + a₁))
    (le_trans (le_max_of_le_left (by linarith)) hτ₁) (fun T hT t => by
      obtain ⟨-, h1, h2, -⟩ := (hw (t - a₁)).1
      obtain ⟨-, h3, h4, -⟩ := (hw (t - 2 * T + a₁)).2.1
      rcases abs_choice t with h | h <;> rw [h] <;>
        nlinarith [mul_nonneg hδ'.le hT, mul_nonneg hδ'.le (show 0 ≤ a₁ by linarith)])
    (u := u) (w := w) (fun T hT t => (hu T hT).2.2.1 t)
    fun T hT => (hall T (hT₂ T (hτ₁.trans hT)).1).2.2.2.2.1
  exact ⟨δ', τ₁, ρ, fun T => r₀ + sp T, fun T => (u T : PairPath M),
    { pos := hδ'
      tendsto := hρ
      bounded := hρK
      parameter := fun T hT => (hu T hT).1
      continuousOn_parameter := hlc
      equation := fun T hT => ⟨(hu T hT).2.1, (hu T hT).2.2.2.1⟩
      bound := fun T hT => (hu T hT).2.2.2.2.1
      speed := fun T hT => (hu T hT).2.2.2.2.2
      decay := ⟨D', hdec⟩ }⟩

end FarTopology.InstantonClosed

end
