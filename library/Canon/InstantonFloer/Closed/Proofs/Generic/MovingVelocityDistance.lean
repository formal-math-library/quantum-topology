/-
Weighted bounds between the readings of near paths.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTerm
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityReading
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.WeightedProduct
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.FrameBounds

/-!
# The distance of readings in the moving model

In moving frames the fields of the components times the root of the density are those of the
components in the first frame under a path of operators that rests outside a compact interval.
So bounds of the early end and, with the weight, of the velocities in the first frame bound the
fields which the model reads.  Such bounds give a reading point, and bound the distance of two.

## Main results

* `FarTopology.InstantonClosed.exists_densityLift`: the operators.
* `FarTopology.InstantonClosed.IsEndPath.fixedComponents_ends`: the ends in the first frame.
* `FarTopology.InstantonClosed.MovingVelocityModel.exists_norm_sub_reads_le`: the distance.
* `FarTopology.InstantonClosed.MovingVelocityModel.exists_reads_of_bounds`: the reading point.
-/

open Set Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {F : ℝ → OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A path with ends in the components of frames which rest at both ends is one with the late end
moved in the components of the first frame. -/
theorem IsEndPath.fixedComponents_ends
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {r₀ r₁ : ℝ}
    (hl : ∀ t, t ≤ r₀ → F t = e) (hr : ∀ t, r₁ ≤ t → F t = e') {α β : Form M}
    {A : ℝ → Form M} (h : IsEndPath e α β A) (hα : IsConnection α) (hβ : IsConnection β) :
    IsEndPath e α (matForm (e'.transition e) β) (fixedComponents e F A) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hs : IsSmoothPath (fixedComponents e F A) :=
    isSmoothPath_fixedComponents (isSmoothFramePath_of_smooth hF) h2
  refine ⟨isConnection_fixedComponents h1, hs, ?_, ?_⟩
  · refine isExpSmall_of_eqOn (v := fun t => ((0 : M → ℍ[ℝ]), A t - α))
      (isSmoothPairPath_sub hs hα) (O := Iio r₀) isOpen_Iio
      (isCompact_Icc (a := r₀ - 1) (b := (0 : ℝ))) (fun t ht => ?_) (fun t ht => ?_) ?_
    · rcases lt_or_ge t r₀ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by linarith, ht⟩
    · refine congrArg (fun B => ((0 : M → ℍ[ℝ]), B - α)) ?_
      rw [fixedComponents, symmMatrix, hl t (le_of_lt ht), transition_self_eq_one]
      exact matForm_one _
    · obtain ⟨δ, hδ, hC⟩ := h3
      exact ⟨δ, hδ, fun j w => (hC j w).imp fun C hC t ht => hC t ht.1⟩
  · refine isExpSmall_of_eqOn
      (v := fun t => turnPair (e'.transition e) ((0 : M → ℍ[ℝ]), A t - β))
      (isSmoothPairPath_sub hs (isConnection_matForm e' e hβ)) (O := Ioi r₁) isOpen_Ioi
      (isCompact_Icc (a := (0 : ℝ)) (b := r₁ + 1)) (fun t ht => ?_) (fun t ht => ?_) ?_
    · rcases lt_or_ge r₁ t with h | h
      · exact Or.inl h
      · exact Or.inr ⟨ht, by linarith⟩
    · refine Prod.ext rfl (funext fun a => funext fun x => ?_)
      simp [hr t (le_of_lt ht), fixedComponents, symmMatrix, turnPair, matForm, smul_sub]
    · obtain ⟨δ, hδ, hC⟩ := isExpSmall_turnPair (e' := e)
        (fun a b => contMDiff_transition e' e a b) (isSmoothPairPath_sub h2 hβ) h4
      exact ⟨δ, hδ, fun j w => (hC j w).imp fun C hC t ht => hC t ht.1⟩

/-- **Bounds pass from a chain to the chain moved by a resting path of operators**: bounds of the
early limit and of the first two derivatives with the weight. -/
theorem exists_weighted_chain_le {Y H : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup H] [NormedSpace ℝ H] {T : ℝ → Y →L[ℝ] H}
    (hT : IsBddSmooth 2 T) {R : ℝ} (hrest : ∀ t, R < |t| → ∀ᶠ s in 𝓝 t, T s = T t) {r : ℝ}
    (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : ℕ → ℝ → Y) (b : ℕ → ℝ → H),
      (∀ j t, HasDerivAt (a j) (a (j + 1) t) t) → (∀ j t, HasDerivAt (b j) (b (j + 1) t) t) →
      (∀ t, b 0 t = T t (a 0 t)) → ∀ x, Tendsto (a 0) atBot (𝓝 x) → ∀ E : ℝ, ‖x‖ ≤ E →
      (∀ j < 2, ∀ t, Real.exp (weightLog r t) * ‖a (j + 1) t‖ ≤ E) →
        (∀ t, ‖b 0 t‖ ≤ K * E) ∧
          ∀ j < 2, ∀ t, Real.exp (weightLog r t) * ‖b (j + 1) t‖ ≤ K * E := by
  have hc : Continuous fun t => Real.exp (weightLog r t) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_weightLog r t).exp.continuousAt
  obtain ⟨K, hK, h⟩ := exists_weighted_apply_le hT hrest hc fun t => (Real.exp_pos _).le
  set I := ∫ t, Real.exp (-weightLog r t)
  have hI : 0 ≤ I := integral_nonneg fun t => (Real.exp_pos _).le
  refine ⟨K * (1 + I), by positivity, fun a b ha hb hab x hx E hxE hE => ?_⟩
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hxE
  have hw : ∀ t, ‖a 1 t‖ ≤ E * Real.exp (-weightLog r t) := fun t => by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
    exact hE 0 two_pos t
  have hsup : ∀ t, ‖a 0 t‖ ≤ (1 + I) * E := fun t => by
    have h1 := norm_sub_le_mul_integral hE0 (ha 0)
      (continuous_iff_continuousAt.2 fun t => (ha 1 t).continuousAt) hw
      (integrable_exp_neg_weightLog hr) (fun t => (Real.exp_pos _).le) hx t
    linarith [norm_le_norm_add_norm_sub' (a 0 t) x]
  have hle : E ≤ (1 + I) * E := le_mul_of_one_le_left hE0 (le_add_of_nonneg_right hI)
  obtain ⟨h0, h1⟩ := h a b ha hb hab _ hsup fun j hj t => (hE j hj t).trans hle
  exact ⟨fun t => (h0 t).trans_eq (mul_assoc _ _ _).symm,
    fun j hj t => (h1 j hj t).trans_eq (mul_assoc _ _ _).symm⟩

/-- The weighted value of the principal part at two pairs of near vectors. -/
theorem norm_smul_value_sub_le {Y H : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (ι N : Y →L[ℝ] H) {x c S L E : ℝ} (hx : 0 ≤ x)
    (hc : |c| ≤ S) (hN : ‖N‖ ≤ L) {a a' b b' : Y} (ha : x * ‖a' - a‖ ≤ E)
    (hb : x * ‖b' - b‖ ≤ E) :
    ‖x • (c • ι a' + ι b' - N a') - x • (c • ι a + ι b - N a)‖ ≤
      ((S + 1) * ‖ι‖ + L) * E := by
  rw [show x • (c • ι a' + ι b' - N a') - x • (c • ι a + ι b - N a) =
      x • (c • ι (a' - a) + ι (b' - b) - N (a' - a)) by simp only [map_sub]; module,
    norm_smul, Real.norm_of_nonneg hx]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_smul c _).trans_le
      (mul_le_mul hc (ι.le_opNorm _) (norm_nonneg _) ((abs_nonneg c).trans hc)))
      (ι.le_opNorm _))) (N.le_of_opNorm_le hN _))) hx).trans ?_
  have hS : 0 ≤ S := (abs_nonneg c).trans hc
  have hL : 0 ≤ L := (norm_nonneg _).trans hN
  calc x * (S * (‖ι‖ * ‖a' - a‖) + ‖ι‖ * ‖b' - b‖ + L * ‖a' - a‖)
      = (S * ‖ι‖ + L) * (x * ‖a' - a‖) + ‖ι‖ * (x * ‖b' - b‖) := by ring
    _ ≤ (S * ‖ι‖ + L) * E + ‖ι‖ * E := by gcongr
    _ = ((S + 1) * ‖ι‖ + L) * E := by ring

/-- The value of the principal part through the third order. -/
theorem embed_value_eq (c : ℝ) (f : OrientedFrame o) (u v : PairFields e) :
    (trivialScale e).embed 2 (c • u + v - frameHessian e f u) =
      c • (trivialScale e).inclusion ((trivialScale e).embed 3 u) +
        (trivialScale e).inclusion ((trivialScale e).embed 3 v) -
        orderHessian e f 2 ((trivialScale e).embed 3 u) := by
  rw [(trivialScale e).inclusion_embed 2, (trivialScale e).inclusion_embed 2,
    orderHessian_embed, map_sub, map_add, map_smul]

variable [ConnectedSpace M]

/-- **The operators from the components in the first frame to the components times the root**, on
an order: bounded smooth, resting where the frames rest. -/
theorem exists_densityLift (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    {R : ℝ} (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ T : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ j, IsBddSmooth j T) ∧ (∀ t, R < |t| → ∀ᶠ s in 𝓝 t, T s = T t) ∧
      ∀ A t (hc : IsConnection (fixedComponents e F A t))
        (hC : IsConnection (densityComponents e F A t)),
        T t ((trivialScale e).embed n (formField e (fixedComponents e F A t) hc)) =
          (trivialScale e).embed n (formField e (densityComponents e F A t) hC) := by
  set Z := fun t (x : M) => componentMap 0 (rootDensity e (F t) x • e.transition (F t) x)
  have hZ : IsSmoothFamily Z := isSmoothFamily_componentMap contMDiff_const fun a b =>
    (isSmoothFamily_rootDensity F hF).mul (hF a b)
  have hZc : ∀ {s t}, F s = F t → Z s = Z t := fun h => by simp only [Z, h]
  obtain ⟨T, hT, hTv⟩ := exists_smooth_multiplier_lifts (e := e) hn hZ
    (fun t ht => hZc (hl t ht)) fun t ht => hZc (hr t ht)
  refine ⟨T, hT, fun t ht => (eventually_eq_outside hl hr ht).mono fun s hs =>
    SolvableOperator.ext_embed (hT := trivialScale e) (m := n) fun u => ?_,
    fun A t hc hC => ?_⟩
  · rw [hTv, hTv]
    exact congrArg _ (FrameFields.ext' (funext fun x => by simp [hZc hs]))
  · have hm : matForm (fun x => rootDensity e (F t) x • e.transition (F t) x)
        (fixedComponents e F A t) = densityComponents e F A t := by
      funext a x
      show _ = rootDensity e (F t) x • A t a x
      rw [← congrFun (congrFun (fixedComponents_symm (e := e) (F := F) A t) a) x]
      simp [matForm, Finset.smul_sum, smul_smul]
    rw [hTv, mulField_componentMap_formField hc _ (hm.symm ▸ hC)]
    simp only [hm]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
  {G : X → ℝ → Form M → Form M} {hG : ∀ q t b, IsConnection b → IsConnection (G q t b)}
  {α : Form M} {hα : IsConnection α} {r R : ℝ}

omit [ConnectedSpace M] in
/-- The norm of an unknown is that of the largest of its three paths. -/
theorem norm_velocityPairs_le {J : FieldPaths e →L[ℝ] FieldPaths e} {p : velocityPairs e F J}
    {K : ℝ} (hK : 0 ≤ K) (h₁ : ∀ t, ‖pairRhs e F J p t‖ ≤ K)
    (h₂ : ∀ t, ‖pairVelocity e F J p t‖ ≤ K) (h₃ : ∀ t, ‖pairPrimitive e F J p t‖ ≤ K) :
    ‖p‖ ≤ K :=
  max_le (max_le ((BoundedContinuousFunction.norm_le hK).2 h₁)
    ((BoundedContinuousFunction.norm_le hK).2 h₂)) ((BoundedContinuousFunction.norm_le hK).2 h₃)

omit [ConnectedSpace M] in
/-- The distance of two points from that of their starts and of their three paths. -/
theorem norm_sub_point_le {J : FieldPaths e →L[ℝ] FieldPaths e}
    {w w' : Completion (PairFields e) × velocityPairs e F J} {K : ℝ} (h₀ : ‖w'.1 - w.1‖ ≤ K)
    (h₁ : ∀ t, ‖pairRhs e F J w'.2 t - pairRhs e F J w.2 t‖ ≤ K)
    (h₂ : ∀ t, ‖pairVelocity e F J w'.2 t - pairVelocity e F J w.2 t‖ ≤ K)
    (h₃ : ∀ t, ‖pairPrimitive e F J w'.2 t - pairPrimitive e F J w.2 t‖ ≤ K) :
    ‖w' - w‖ ≤ K := by
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  refine max_le h₀ (norm_velocityPairs_le ((norm_nonneg _).trans h₀) ?_ ?_ ?_) <;>
    simp only [map_sub, BoundedContinuousFunction.sub_apply] <;> assumption

namespace MovingVelocityModel

variable {α' β' α'' β'' : Form M} {C C' : ℝ → Form M}
  {m : MovingVelocityModel e F hF G hG hα r R}
  {w w' : Completion (PairFields e) × velocityPairs e F m.primitive}

omit [ConnectedSpace M] in
/-- The distance of the starts of two readings. -/
theorem Reads.norm_sub_fst_le (h : IsEndPath e α' β' C) (h' : IsEndPath e α'' β'' C')
    (hα' : IsConnection α') (hβ' : IsConnection β') (hα'' : IsConnection α'')
    (hβ'' : IsConnection β'') (hw : m.Reads C h.1 w) (hw' : m.Reads C' h'.1 w') {E : ℝ}
    (hsup : ∀ t, ‖(trivialScale e).embed 3 (formField e (C' t) (h'.1 t)) -
      (trivialScale e).embed 3 (formField e (C t) (h.1 t))‖ ≤ E) : ‖w'.1 - w.1‖ ≤ E := by
  rw [hw'.fst_eq h' hα'' hβ'', hw.fst_eq h hα' hβ']
  exact le_of_tendsto' ((tendsto_embed_formField_atBot h' hα'' hβ'' 3).sub
    (tendsto_embed_formField_atBot h hα' hβ' 3)).norm hsup

omit [ConnectedSpace M] in
/-- The distance of the values of the principal part at two readings. -/
theorem Reads.norm_sub_rhs_le (h : IsEndPath e α' β' C) (h' : IsEndPath e α'' β'' C')
    (hα' : IsConnection α') (hβ' : IsConnection β') (hα'' : IsConnection α'')
    (hβ'' : IsConnection β'') (hw : m.Reads C h.1 w) (hw' : m.Reads C' h'.1 w') {E L : ℝ} {t : ℝ}
    (hL : ‖orderHessian e (F t) 2‖ ≤ L)
    (hvel : ∀ j < 2, Real.exp (weightLog r t) * ‖(trivialScale e).embed 3
        (formField e (formVelocity^[j + 1] C' t)
          (isConnection_formVelocity_iterate h'.2.1 h'.1 (j + 1) t)) -
      (trivialScale e).embed 3 (formField e (formVelocity^[j + 1] C t)
        (isConnection_formVelocity_iterate h.2.1 h.1 (j + 1) t))‖ ≤ E) :
    ‖pairRhs e F m.primitive w'.2 t - pairRhs e F m.primitive w.2 t‖ ≤
      ((|r| + 1) * ‖(trivialScale e).inclusion‖ + L) * E := by
  rw [hw'.rhs_eq h' hα'' hβ'', hw.rhs_eq h hα' hβ']
  rw [embed_value_eq, embed_value_eq]
  exact norm_smul_value_sub_le (trivialScale e).inclusion (orderHessian e (F t) 2)
    (Real.exp_pos _).le (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_tanh_lt_one t).le) hL
    (hvel 0 two_pos) (hvel 1 one_lt_two)

omit [ConnectedSpace M] in
/-- The distance of the weighted velocities of two readings. -/
theorem Reads.norm_sub_velocity_le (h : IsEndPath e α' β' C) (h' : IsEndPath e α'' β'' C')
    (hα' : IsConnection α') (hβ' : IsConnection β') (hα'' : IsConnection α'')
    (hβ'' : IsConnection β'') (hw : m.Reads C h.1 w) (hw' : m.Reads C' h'.1 w') {E : ℝ} {t : ℝ}
    (hvel : Real.exp (weightLog r t) * ‖(trivialScale e).embed 3
        (formField e (formVelocity C' t) (isConnection_formVelocity_iterate h'.2.1 h'.1 1 t)) -
      (trivialScale e).embed 3 (formField e (formVelocity C t)
        (isConnection_formVelocity_iterate h.2.1 h.1 1 t))‖ ≤ E) :
    ‖pairVelocity e F m.primitive w'.2 t - pairVelocity e F m.primitive w.2 t‖ ≤
      ‖(trivialScale e).inclusion‖ * E := by
  rw [hw'.velocity_eq h' hα'' hβ'', hw.velocity_eq h hα' hβ', ← smul_sub,
    ← (trivialScale e).inclusion_embed 2, ← (trivialScale e).inclusion_embed 2, ← map_sub,
    norm_smul, Real.norm_eq_abs, Real.abs_exp]
  refine (mul_le_mul_of_nonneg_left ((trivialScale e).inclusion.le_opNorm _)
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hvel (norm_nonneg _)

omit [ConnectedSpace M] in
/-- The distance of the primitives of two readings. -/
theorem Reads.norm_sub_primitive_le {hC : ∀ t, IsConnection (C t)}
    {hC' : ∀ t, IsConnection (C' t)} (hw : m.Reads C hC w) (hw' : m.Reads C' hC' w') {E : ℝ}
    {t : ℝ} (hsup : ‖(trivialScale e).embed 3 (formField e (C' t) (hC' t)) -
      (trivialScale e).embed 3 (formField e (C t) (hC t))‖ ≤ E) (hfst : ‖w'.1 - w.1‖ ≤ E) :
    ‖pairPrimitive e F m.primitive w'.2 t - pairPrimitive e F m.primitive w.2 t‖ ≤ 2 * E := by
  rw [eq_sub_of_add_eq' (hw t), eq_sub_of_add_eq' (hw' t), sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hsup hfst).trans_eq (two_mul E).symm)

omit [ConnectedSpace M] in
/-- **The distance of two readings** is bounded by that of the paths in the third order and, with
the weight, that of their first two derivatives. -/
theorem exists_norm_sub_reads_le (m : MovingVelocityModel e F hF G hG hα r R)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α' β' α'' β'' : Form M} {C C' : ℝ → Form M}
      (h : IsEndPath e α' β' C) (h' : IsEndPath e α'' β'' C'),
      IsConnection α' → IsConnection β' → IsConnection α'' → IsConnection β'' →
      ∀ w w', m.Reads C h.1 w → m.Reads C' h'.1 w' → ∀ E : ℝ,
        (∀ t, ‖(trivialScale e).embed 3 (formField e (C' t) (h'.1 t)) -
          (trivialScale e).embed 3 (formField e (C t) (h.1 t))‖ ≤ E) →
        (∀ j < 2, ∀ t, Real.exp (weightLog r t) * ‖(trivialScale e).embed 3
            (formField e (formVelocity^[j + 1] C' t)
              (isConnection_formVelocity_iterate h'.2.1 h'.1 (j + 1) t)) -
          (trivialScale e).embed 3 (formField e (formVelocity^[j + 1] C t)
            (isConnection_formVelocity_iterate h.2.1 h.1 (j + 1) t))‖ ≤ E) →
        ‖w' - w‖ ≤ K * E := by
  obtain ⟨L, hL⟩ := (isBddSmooth_orderHessian F hF hl hr 2 0).exists_bound
  refine ⟨(|r| + 1) * ‖(trivialScale e).inclusion‖ + |L| + 2, by positivity,
    fun h h' hα' hβ' hα'' hβ'' w w' hw hw' E hsup hvel => ?_⟩
  have hE : 0 ≤ E := (norm_nonneg _).trans (hsup 0)
  have hfst := hw.norm_sub_fst_le h h' hα' hβ' hα'' hβ'' hw' hsup
  refine norm_sub_point_le (hfst.trans (le_mul_of_one_le_left hE ?_))
    (fun t => ?_) (fun t => ?_) fun t => ?_
  · exact one_le_two.trans (le_add_of_nonneg_left (by positivity))
  · exact (hw.norm_sub_rhs_le h h' hα' hβ' hα'' hβ'' hw'
      ((hL t).trans (le_abs_self L)) fun j hj => hvel j hj t).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right two_pos.le) hE)
  · refine (hw.norm_sub_velocity_le h h' hα' hβ' hα'' hβ'' hw' (hvel 0 two_pos t)).trans
      (mul_le_mul_of_nonneg_right ?_ hE)
    nlinarith [mul_nonneg (abs_nonneg r) (norm_nonneg (trivialScale e).inclusion), abs_nonneg L]
  · exact (hw.norm_sub_primitive_le hw' (hsup t) hfst).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hE)

omit [ConnectedSpace M] in
/-- **A path with ends whose first two derivatives are bounded with the weight in the third order
is read by some point.** -/
theorem exists_reads_of_bounds (m : MovingVelocityModel e F hF G hG hα r R) {α' β' : Form M}
    {C : ℝ → Form M} (h : IsEndPath e α' β' C) (hα' : IsConnection α') (hβ' : IsConnection β')
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) {E : ℝ}
    (hE : ∀ j < 2, ∀ t, Real.exp (weightLog r t) * ‖(trivialScale e).embed 3
      (formField e (formVelocity^[j + 1] C t)
        (isConnection_formVelocity_iterate h.2.1 h.1 (j + 1) t))‖ ≤ E) :
    ∃ w, m.Reads C h.1 w := by
  set ι := (trivialScale e).inclusion
  set a := fun j t => Real.exp (weightLog r t) • (trivialScale e).embed 3
    (formField e (formVelocity^[j + 1] C t)
      (isConnection_formVelocity_iterate h.2.1 h.1 (j + 1) t))
  have ha : ∀ j < 2, IsBddSmooth 0 (a j) := fun j hj => by
    refine ⟨continuous_iff_continuousAt.2 fun t => ((hasDerivAt_weightLog r t).exp.smul
      (hasDerivAt_embed_formVelocity h hα' hβ' (j + 1) 3 t)).continuousAt, E, fun t => ?_⟩
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact hE j hj t
  have h2 : IsBddSmooth 1 fun t => Real.exp (weightLog r t) • (trivialScale e).embed 2
      (formField e (formVelocity C t) (isConnection_formVelocity_iterate h.2.1 h.1 1 t)) := by
    obtain ⟨B, hB⟩ := ((ha 0 two_pos).map ι).exists_bound
    refine ⟨⟨B, fun t => ?_⟩, fun t => (r * Real.tanh t) • ι (a 0 t) + ι (a 1 t), fun t => ?_,
      ((((isBddSmooth_tanh 0).map (ContinuousLinearMap.mul ℝ ℝ r)).bilinear
        ((ha 0 two_pos).map ι) (ContinuousLinearMap.lsmul ℝ ℝ)).add
          ((ha 1 one_lt_two).map ι))⟩
    · refine Eq.trans_le ?_ (hB t)
      simp only [a, map_smul, ι, (trivialScale e).inclusion_embed 2]
      rfl
    · refine (((hasDerivAt_weightLog r t).exp).smul
        (hasDerivAt_embed_formVelocity h hα' hβ' 1 2 t)).congr_deriv ?_
      simp only [a, map_smul, ι, (trivialScale e).inclusion_embed 2, smul_smul,
        mul_comm (Real.exp _)]
      exact add_comm _ _
  obtain ⟨z, v, hweak, hv⟩ := exists_weakPath_of_weightedFields hF hl hr
    (p := fun t => formField e (formVelocity C t)
      (isConnection_formVelocity_iterate h.2.1 h.1 1 t)) h2 (ha 0 two_pos)
  obtain ⟨η, hη⟩ := exists_fields_sub_of_endPath h hα' hβ' 3
  obtain ⟨p, hp⟩ := exists_velocityPairs_of_paths (F := F) (J := m.primitive)
    (x := (trivialScale e).embed 3 (formField e α' hα'))
    (c := fun t => (trivialScale e).embed 3 (formField e (C t) (h.1 t)))
    ⟨z, v, η, hweak, inclusion_fields_sub_eq h hα' hβ' hη hv (m.hasDerivAt_primitive v)
      (m.tendsto_primitive_atBot v), fun t => by rw [hη, add_sub_cancel]⟩
  exact ⟨((trivialScale e).embed 3 (formField e α' hα'), p), hp⟩

end MovingVelocityModel

end FarTopology.InstantonClosed

end
