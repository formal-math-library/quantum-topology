/-
The gauge action is bounded below near the spliced paths of a broken solution.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.IrreducibleOpen
import Canon.InstantonFloer.Closed.Proofs.Gluing.GaugePoincare
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSliceFields
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.ReducibleSolution
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformEndDecay

/-!
# The gauge action near spliced paths

The gauge action of a frame is that of the first frame at the components there, up to a factor
bounded with the matrices between the two.  A trajectory and a solution of interpolating data with
irreducible ends are irreducible at all times, and their spliced paths are each of them away from
the neck and near the common end on it.  So for large lengths the connections near a spliced path
have one lower bound of the gauge action, at all times.

## Main results

* `FarTopology.InstantonClosed.exists_mul_norm_le_frameGauge_near`,
  `FarTopology.InstantonClosed.exists_mul_norm_le_frameGauge_path`: near a path with ends.
* `FarTopology.InstantonClosed.exists_mul_norm_le_frameGauge_before`,
  `FarTopology.InstantonClosed.exists_mul_norm_le_frameGauge_after`: near the spliced paths of a
  broken solution, uniformly in the length.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [T2Space M] in
/-- A lower bound of the gauge action at the components in the first frame gives one in the
frame. -/
theorem mul_norm_le_frameGauge {f : OrientedFrame o} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x a k, |f.transition e x a k| ≤ C) {B : Form M} (hB : IsConnection B) {κ : ℝ}
    {ψ : functionFields e} (h : κ * ‖ψ‖ ≤ ‖gaugeEnd (isConnection_matForm f e hB) ψ‖) :
    κ / (3 * C + 1) * ‖ψ‖ ≤ ‖frameGauge f hB ψ‖ := by
  have hb := (isSmoothPair_toPair (frameGauge f hB ψ : PairFields e)).2.2
  have h₁ : toFormFields e _ hb = frameGauge f hB ψ := formFields_ext (by simp)
  have h₂ : gaugeEnd (isConnection_matForm f e hB) ψ =
      toFormFields e _ (isConnection_matForm f e hb) := formFields_ext <| by
    rw [toPair_gaugeEnd, toPair_toFormFields, toPair_frameGauge, covDeriv_matForm]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine (h.trans ?_).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  rw [h₂]
  exact (norm_toFormFields_matForm_le (isConnection_matForm f e hb) hb hC hf).trans_eq
    (by rw [h₁]; ring)

variable [ConnectedSpace M]

/-- **Near a path with ends the gauge action of bounded frames is bounded below**, where the frames
of the path rest at both ends and the path and its ends are irreducible: at each time in any frame
with the bound in which the components of a connection are near those of the path in its frame. -/
theorem exists_mul_norm_le_frameGauge_near {F : ℝ → OrientedFrame o} {f f' : OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {C : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ t x a k, |(F t).transition e x a k| ≤ C) (hf : ∀ᶠ t in atBot, F t = f)
    (hf' : ∀ᶠ t in atTop, F t = f') {α β : Form M} {A : ℝ → Form M} (hA : IsEndPath e α β A)
    (hα : IsConnection α) (hβ : IsConnection β) (hirr : ∀ t, IsIrreducible (F t) (A t))
    (hαi : IsIrreducible f α) (hβi : IsIrreducible f' β) :
    ∃ κ > 0, ∃ r > 0, ∀ t (g : OrientedFrame o) (B : Form M) (hB : IsConnection B),
      (∀ x a k, |g.transition e x a k| ≤ C) →
      (∀ a x, ‖matForm (g.transition e) B a x - matForm ((F t).transition e) (A t) a x‖ ≤ r) →
        ∀ ψ : functionFields e, κ * ‖ψ‖ ≤ ‖frameGauge g hB ψ‖ := by
  set Z : ℝ → Form M := fun t => matForm ((F t).transition e) (A t)
  have hZc : ∀ t, IsConnection (Z t) := fun t => isConnection_matForm (F t) e (hA.1 t)
  have hsub : ∀ {g : OrientedFrame o} {c c' : Form M} {t : ℝ}, F t = g → ∀ {ε : ℝ},
      (∀ a x, ‖c' a x - c a x‖ ≤ ε) → ∀ a x, ‖matForm ((F t).transition e) c' a x -
        matForm (g.transition e) c a x‖ ≤ 3 * C * ε := fun {g c c' t} hg {ε} h a x => by
    rw [← hg, ← Pi.sub_apply, ← Pi.sub_apply, ← matForm_sub]
    exact norm_matForm_apply_le hC (fun x a k => hCb t x a k) (fun a x => h a x) a x
  have hend : ∀ {g : OrientedFrame o} {γ : Form M} {l : Filter ℝ}, (∀ᶠ t in l, F t = g) →
      (∀ ε > 0, ∀ᶠ t in l, ∀ a x, ‖A t a x - γ a x‖ ≤ ε) →
      ∀ ε > 0, ∀ᶠ t in l, ∀ a x, ‖Z t a x - matForm (g.transition e) γ a x‖ ≤ ε :=
    fun {g γ l} hg h ε hε => by
      filter_upwards [hg, h (ε / (3 * C + 1)) (by positivity)] with t ht hd a x
      refine (hsub ht hd a x).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
  obtain ⟨κ, hκ, hk⟩ := exists_mul_norm_le_gaugeEnd_path (e := e) hZc
    (fun a => (isSmoothPath_matForm (contMDiff_transition_path_inv hF) hA.2.1 a).continuous)
    (isConnection_matForm f e hα) (isConnection_matForm f' e hβ)
    (hend hf fun _ hε => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0)
      tendsto_abs_atBot_atTop hA.2.2.1 hε)
    (hend hf' fun _ hε => eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop hA.2.2.2 hε)
    (fun t => (isIrreducible_matForm_iff (F t) _).2 (hirr t))
    ((isIrreducible_matForm_iff f α).2 hαi) ((isIrreducible_matForm_iff f' β).2 hβi)
  exact ⟨κ / 2 / (3 * C + 1), by positivity, κ / (4 * ‖hessianBracket‖ + 1), by positivity,
    fun t g B hB hg hd ψ => mul_norm_le_frameGauge hC hg hB (half_mul_norm_le_gaugeEnd (hZc t)
      (isConnection_matForm g e hB) hκ hd ψ (hk t ψ))⟩

/-- **Near a path with ends the gauge action of moving frames is bounded below**, where the frames
rest at both ends and the path and its ends are irreducible. -/
theorem exists_mul_norm_le_frameGauge_path {F : ℝ → OrientedFrame o} {f f' : OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {C : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ t x a k, |(F t).transition e x a k| ≤ C) (hf : ∀ᶠ t in atBot, F t = f)
    (hf' : ∀ᶠ t in atTop, F t = f') {α β : Form M} {A : ℝ → Form M} (hA : IsEndPath e α β A)
    (hα : IsConnection α) (hβ : IsConnection β) (hirr : ∀ t, IsIrreducible (F t) (A t))
    (hαi : IsIrreducible f α) (hβi : IsIrreducible f' β) :
    ∃ κ > 0, ∃ r > 0, ∀ t (B : Form M) (hB : IsConnection B),
      (∀ a x, ‖B a x - A t a x‖ ≤ r) →
        ∀ ψ : functionFields e, κ * ‖ψ‖ ≤ ‖frameGauge (F t) hB ψ‖ := by
  obtain ⟨κ, hκ, r, hr, h⟩ :=
    exists_mul_norm_le_frameGauge_near hF hC hCb hf hf' hA hα hβ hirr hαi hβi
  refine ⟨κ, hκ, r / (3 * C + 1), by positivity, fun t B hB hd =>
    h t (F t) B hB (hCb t) fun a x => ?_⟩
  rw [← Pi.sub_apply, ← Pi.sub_apply, ← matForm_sub]
  refine (norm_matForm_apply_le hC (fun x a k => hCb t x a k) (fun a x => hd a x) a x).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- **Near an irreducible connection the gauge action of a frame is bounded below.** -/
theorem exists_mul_norm_le_frameGauge (e f : OrientedFrame o) {A : Form M} (hA : IsConnection A)
    (hirr : IsIrreducible f A) :
    ∃ κ > 0, ∃ r > 0, ∀ (B : Form M) (hB : IsConnection B), (∀ a x, ‖B a x - A a x‖ ≤ r) →
      ∀ ψ : functionFields e, κ * ‖ψ‖ ≤ ‖frameGauge f hB ψ‖ := by
  obtain ⟨C, hC, hCb⟩ := exists_abs_entry_le (T := f.transition e)
    fun a b => (contMDiff_transition f e a b).continuous
  have hA' := isConnection_matForm f e hA
  obtain ⟨κ, hκ, hk⟩ :=
    exists_mul_norm_le_gaugeEnd hA' ((isIrreducible_matForm_iff f A).2 hirr)
  refine ⟨κ / 2 / (3 * C + 1), by positivity,
    κ / (4 * ‖hessianBracket‖ + 1) / (3 * C + 1), by positivity, fun B hB hd ψ =>
      mul_norm_le_frameGauge hC hCb hB (half_mul_norm_le_gaugeEnd hA'
        (isConnection_matForm f e hB) hκ (fun a x => ?_) ψ (hk ψ))⟩
  rw [← Pi.sub_apply, ← Pi.sub_apply, ← matForm_sub]
  refine (norm_matForm_apply_le hC hCb (fun a x => hd a x) a x).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  have : 0 < κ / (4 * ‖hessianBracket‖ + 1) := by positivity
  nlinarith

variable {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  {α η γ : Form M} {A L : ℝ → Form M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- The spliced path on the neck is near the common end. -/
theorem exists_norm_preglue_neck_sub_le (η : Form M) {A A' : ℝ → Form M}
    (hA : ∀ ε > 0, ∀ᶠ t in atTop, ∀ a x, ‖A t a x - η a x‖ ≤ ε)
    (hA' : ∀ ε > 0, ∀ᶠ t in atBot, ∀ a x, ‖A' t a x - η a x‖ ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₁, ∀ T, T₁ ≤ T → ∀ s, |s| ≤ 1 → ∀ a x, ‖preglue η A A' T s a x - η a x‖ ≤ ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hA _ (half_pos hε))
  obtain ⟨R', hR'⟩ := eventually_atBot.1 (hA' _ (half_pos hε))
  refine ⟨max R (-R') + 1, fun T hT s hs a x => ?_⟩
  obtain ⟨hs₁, hs₂⟩ := abs_le.1 hs
  have h₁ := hR (s + T) (by linarith [le_max_left R (-R')]) a x
  have h₂ := hR' (s - T) (by linarith [le_max_right R (-R')]) a x
  obtain ⟨h0, h1⟩ := spliceCutOff_mem s
  simp only [preglue, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
    abs_of_nonneg (sub_nonneg.2 h1)]
  nlinarith

/-- The gauge action near the spliced paths of a trajectory followed by a solution. -/
theorem exists_mul_norm_le_frameGauge_leftPreglue {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {D : ℝ} (hD : 0 ≤ D)
    (hDb : ∀ t x a k, |(F t).transition e x a k| ≤ D) {a₀ : ℝ} (hl : ∀ t ≤ a₀, F t = e)
    (hr : ∀ᶠ t in atTop, F t = e') (hA : IsEndPath e α η A)
    (hL : IsEndPath e η γ L) (hα : IsConnection α) (hη : IsConnection η) (hγ : IsConnection γ)
    (hAi : ∀ t, IsIrreducible e (A t)) (hLi : ∀ t, IsIrreducible (F t) (L t))
    (hαi : IsIrreducible e α) (hηi : IsIrreducible e η) (hγi : IsIrreducible e' γ) :
    ∃ κ > 0, ∃ r > 0, ∃ T₁, ∀ T, T₁ ≤ T → ∀ t (B : Form M) (hB : IsConnection B),
      (∀ a x, ‖B a x - preglue η A L T (t + T) a x‖ ≤ r) →
        ∀ ψ : functionFields e, κ * ‖ψ‖ ≤ ‖frameGauge (F t) hB ψ‖ := by
  obtain ⟨C, hC, hCb⟩ := exists_abs_entry_le (T := e.transition e)
    fun a b => (contMDiff_transition e e a b).continuous
  obtain ⟨κ₁, hκ₁, r₁, hr₁, h₁⟩ := exists_mul_norm_le_frameGauge_path (F := fun _ => e)
    (fun a b => (contMDiff_transition e e a b).comp contMDiff_snd) hC (fun _ => hCb)
    (.of_forall fun _ => rfl) (.of_forall fun _ => rfl) hA hα hη hAi hαi hηi
  obtain ⟨κ₂, hκ₂, r₂, hr₂, h₂⟩ := exists_mul_norm_le_frameGauge_path hF hD hDb
    ((eventually_le_atBot a₀).mono hl) hr hL hη hγ hLi hηi hγi
  obtain ⟨κ₃, hκ₃, r₃, hr₃, h₃⟩ := exists_mul_norm_le_frameGauge e e hη hηi
  obtain ⟨T₀, hT₀⟩ := exists_norm_preglue_neck_sub_le η
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
      hA.2.2.2 hε)
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
      hL.2.2.1 hε) (half_pos hr₃)
  refine ⟨min κ₁ (min κ₂ κ₃), by positivity, min r₁ (min r₂ (r₃ / 2)), by positivity, max T₀ (max 1 (1 - a₀)),
    fun T hT t B hB hd ψ => ?_⟩
  have hT1 : max 1 (1 - a₀) ≤ T := (le_max_right _ _).trans hT
  rw [max_le_iff] at hT1
  rcases le_or_gt (t + T) (-1) with hs | hs
  · simp only [hl t (by linarith)]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
      (h₁ (t + T + T) B hB (fun a x => ?_) ψ)
    exact preglue_of_le η A L T hs ▸ (hd a x).trans (min_le_left _ _)
  rcases le_or_gt 1 (t + T) with hs' | hs'
  · refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (norm_nonneg _)).trans (h₂ t B hB (fun a x => ?_) ψ)
    have h := preglue_of_ge η A L T hs'
    rw [add_sub_cancel_right] at h
    exact h ▸ (hd a x).trans ((min_le_right _ _).trans (min_le_left _ _))
  simp only [hl t (by linarith)]
  refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
    (norm_nonneg _)).trans (h₃ B hB (fun a x => ?_) ψ)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (preglue η A L T (t + T) a x) _).trans ?_
  linarith [(hd a x).trans ((min_le_right _ _).trans (min_le_right _ _)),
    hT₀ T ((le_max_left _ _).trans hT) (t + T) (abs_le.2 ⟨hs.le, hs'.le⟩) a x]

/-- The gauge action near the spliced paths of a solution followed by a trajectory. -/
theorem exists_mul_norm_le_frameGauge_rightPreglue {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {D : ℝ} (hD : 0 ≤ D)
    (hDb : ∀ t x a k, |(F t).transition e x a k| ≤ D) {b₀ : ℝ} (hl : ∀ᶠ t in atBot, F t = e)
    (hr : ∀ t, b₀ ≤ t → F t = e') (hL : IsEndPath e α η L)
    (hA : IsEndPath e η γ A) (hα : IsConnection α) (hη : IsConnection η) (hγ : IsConnection γ)
    (hLi : ∀ t, IsIrreducible (F t) (L t)) (hAi : ∀ t, IsIrreducible e' (A t))
    (hαi : IsIrreducible e α) (hηi : IsIrreducible e' η) (hγi : IsIrreducible e' γ) :
    ∃ κ > 0, ∃ r > 0, ∃ T₁, ∀ T, T₁ ≤ T → ∀ t (B : Form M) (hB : IsConnection B),
      (∀ a x, ‖B a x - preglue η L A T (t - T) a x‖ ≤ r) →
        ∀ ψ : functionFields e, κ * ‖ψ‖ ≤ ‖frameGauge (F t) hB ψ‖ := by
  obtain ⟨C, hC, hCb⟩ := exists_abs_entry_le (T := e'.transition e)
    fun a b => (contMDiff_transition e' e a b).continuous
  obtain ⟨κ₁, hκ₁, r₁, hr₁, h₁⟩ := exists_mul_norm_le_frameGauge_path (F := fun _ => e')
    (fun a b => (contMDiff_transition e e' a b).comp contMDiff_snd) hC (fun _ => hCb)
    (.of_forall fun _ => rfl) (.of_forall fun _ => rfl) hA hη hγ hAi hηi hγi
  obtain ⟨κ₂, hκ₂, r₂, hr₂, h₂⟩ := exists_mul_norm_le_frameGauge_path hF hD hDb hl
    ((eventually_ge_atTop b₀).mono hr) hL hα hη hLi hαi hηi
  obtain ⟨κ₃, hκ₃, r₃, hr₃, h₃⟩ := exists_mul_norm_le_frameGauge e e' hη hηi
  obtain ⟨T₀, hT₀⟩ := exists_norm_preglue_neck_sub_le η
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
      hL.2.2.2 hε)
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
      hA.2.2.1 hε) (half_pos hr₃)
  refine ⟨min κ₁ (min κ₂ κ₃), by positivity, min r₁ (min r₂ (r₃ / 2)), by positivity, max T₀ (b₀ + 1),
    fun T hT t B hB hd ψ => ?_⟩
  have hT2 : b₀ + 1 ≤ T := (le_max_right _ _).trans hT
  rcases le_or_gt (t - T) (-1) with hs | hs
  · refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (norm_nonneg _)).trans (h₂ t B hB (fun a x => ?_) ψ)
    have h := preglue_of_le η L A T hs
    rw [sub_add_cancel] at h
    exact h ▸ (hd a x).trans ((min_le_right _ _).trans (min_le_left _ _))
  simp only [hr t (by linarith)]
  rcases le_or_gt 1 (t - T) with hs' | hs'
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
      (h₁ (t - T - T) B hB (fun a x => ?_) ψ)
    exact preglue_of_ge η L A T hs' ▸ (hd a x).trans (min_le_left _ _)
  refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
    (norm_nonneg _)).trans (h₃ B hB (fun a x => ?_) ψ)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (preglue η L A T (t - T) a x) _).trans ?_
  linarith [(hd a x).trans ((min_le_right _ _).trans (min_le_right _ _)),
    hT₀ T ((le_max_left _ _).trans hT) (t - T) (abs_le.2 ⟨hs.le, hs'.le⟩) a x]

omit [ConnectedSpace M] in
/-- A trajectory from an irreducible connection is irreducible at all times. -/
theorem isIrreducible_flowLine_of_start (h : IsFlowLine P π α γ A) (hα : IsConnection α)
    (hγ : IsConnection γ) (hαi : IsIrreducible e α) (t : ℝ) : IsIrreducible e (A t) :=
  fun k hk heq => hαi k hk (gaugeTransform_line_eq h hα hγ hk heq).2.1

omit [ConnectedSpace M] in
/-- A solution from an irreducible connection is irreducible at all times. -/
theorem isIrreducible_solution_of_start (h : H.IsFlowLine α γ L) (hα : IsConnection α)
    (hγ : IsConnection γ) (hαi : IsIrreducible e α) (t : ℝ) : IsIrreducible (H.frame t) (L t) :=
  fun k hk heq => hαi k hk (homotopy_fixed_of_fixed H h hα hγ hk heq).2.1

variable {H} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}

/-- **Near the spliced paths before** the gauge action is bounded below, uniformly in the
length. -/
theorem exists_mul_norm_le_frameGauge_before (p : brokenBefore H d d' a c) {A : ℝ → Form M}
    {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a p.1.1) :
    ∃ κ > 0, ∃ r > 0, ∃ T₁, ∀ T, T₁ ≤ T → ∀ t (B : Form M) (hB : IsConnection B),
      (∀ i x, ‖B i x - preglue (gaugeTransform e h (d.rep p.1.1)) A
        (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T) i x‖ ≤ r) →
        ∀ ψ : functionFields e, κ * ‖ψ‖ ≤ ‖frameGauge (H.frame t) hB ψ‖ := by
  obtain ⟨-, ⟨⟨A', k₀⟩, hk, hA'⟩⟩ := p.2
  have hb := isConnection_rep d p.1.1
  have hη := isConnection_gaugeTransform e hA.1 hb
  have hc := isConnection_rep d' c
  have hq : H.IsFlowLine (d.rep p.1.1) (gaugeTransform e' k₀ (d'.rep c)) p.1.2.2 := by
    rw [← hA']; exact hk.2.1
  have hL := homotopy_isFlowLine_gaugeTransform H hA.1 hb
    (isConnection_gaugeTransform e' hk.1 hc) hq
  rw [← gaugeTransform_mul e' hk.1 hA.1] at hL
  have hg₀ := mul_mem_gaugeGroup hk.1 hA.1
  have hend := isConnection_gaugeTransform e' hg₀ hc
  have hηi := isIrreducible_gaugeTransform (isIrreducible_rep d p.1.1) hA.1
  obtain ⟨D, hD, hDb⟩ := exists_isFramePathBounded_homotopy H
  exact exists_mul_norm_le_frameGauge_leftPreglue H.smooth_frame hD
    (fun t x a k => (hDb.entries t x a k).2.1) H.frame_left
    ((eventually_ge_atTop 1).mono H.frame_right) (isEndPath_of_isFlowLine hA.2.1)
    (L := fun s => gaugeTransform (H.frame s) h (p.1.2.2 s))
    ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩ (isConnection_rep d a) hη hend
    (isIrreducible_flowLine_of_start hA.2.1 (isConnection_rep d a) hη (isIrreducible_rep d a))
    (isIrreducible_solution_of_start H hL hη hend hηi) (isIrreducible_rep d a) hηi
    (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hg₀)

/-- **Near the spliced paths after** the gauge action is bounded below, uniformly in the
length. -/
theorem exists_mul_norm_le_frameGauge_after (p : brokenAfter H d d' a c) {A : ℝ → Form M}
    {h k₀ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c)
    (hk₀ : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1) :
    ∃ κ > 0, ∃ r > 0, ∃ T₁, ∀ T, T₁ ≤ T → ∀ t (B : Form M) (hB : IsConnection B),
      (∀ i x, ‖B i x - preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
        (fun s => gaugeTransform e' k₀ (A s)) T (t - T) i x‖ ≤ r) →
        ∀ ψ : functionFields e, κ * ‖ψ‖ ≤ ‖frameGauge (H.frame t) hB ψ‖ := by
  have hb := isConnection_rep d' p.1.1
  have hη := isConnection_gaugeTransform e' hk₀.1 hb
  have hc := isConnection_rep d' c
  have hA₂ := isFlowLine_gaugeTransform hk₀.1 hb (isConnection_gaugeTransform e' hA.1 hc) hA.2.1
  rw [← gaugeTransform_mul e' hA.1 hk₀.1] at hA₂
  have hg₀ := mul_mem_gaugeGroup hA.1 hk₀.1
  have hend := isConnection_gaugeTransform e' hg₀ hc
  have hηi := isIrreducible_gaugeTransform (isIrreducible_rep d' p.1.1) hk₀.1
  obtain ⟨D, hD, hDb⟩ := exists_isFramePathBounded_homotopy H
  exact exists_mul_norm_le_frameGauge_rightPreglue H.smooth_frame hD
    (fun t x a k => (hDb.entries t x a k).2.1) ((eventually_le_atBot 0).mono H.frame_left)
    H.frame_right (L := p.1.2.1)
    ⟨hk₀.2.1.1, hk₀.2.1.2.1, hk₀.2.1.2.2.2.1, hk₀.2.1.2.2.2.2⟩
    (A := fun s => gaugeTransform e' k₀ (A s))
    ⟨hA₂.1, hA₂.2.1, isExpSmall_frame e hA₂.2.1 hη hA₂.2.2.2.1,
      isExpSmall_frame e hA₂.2.1 hend hA₂.2.2.2.2⟩ (isConnection_rep d a) hη hend
    (isIrreducible_solution_of_start H hk₀.2.1 (isConnection_rep d a) hη (isIrreducible_rep d a))
    (isIrreducible_flowLine_of_start hA₂ hη hend hηi) (isIrreducible_rep d a) hηi
    (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hg₀)

end FarTopology.InstantonClosed

end
