/-
Near classes of solutions of moving equations are read by near points of the model.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityDistance
import Canon.InstantonFloer.Closed.Proofs.Generic.PathPieces
import Canon.InstantonFloer.Closed.Proofs.Generic.SliceNear
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionPieces

/-!
# Near classes in the moving model

A solution of a piece for a near parameter whose class is near that of a solution `u` is near `u`
in a gauge, with weights; a small further gauge moves its early end into the slice at that of `u`.
For a small weight the path which the model reads is then read by a point near that reading `u`.

## Main results

* `FarTopology.InstantonClosed.exists_gauge_reads_near`: near paths give near readings.
* `FarTopology.InstantonClosed.exists_nhds_pathClass_reads`: for families of gradients.
* `FarTopology.InstantonClosed.exists_nhds_solutionClass_reads`: for interpolating data.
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
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The difference of two fields in the third order is bounded by the jets of that of the forms,
also with a weight. -/
theorem exists_mul_norm_embed_sub_le (e : OrientedFrame o) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : Form M} (ha : IsConnection a) (hb : IsConnection b) {x E : ℝ},
      0 ≤ x → (∀ i, x * jetNorm e.toFun 3 (a i - b i) ≤ E) →
      x * ‖(trivialScale e).embed 3 (formField e a ha) -
        (trivialScale e).embed 3 (formField e b hb)‖ ≤ C * E := by
  obtain ⟨C, hC, h⟩ := exists_norm_embed_formField_le (e := e) (isConnection_trivial (M := M)) 3
  refine ⟨C * 3, by positivity, fun {a b} ha hb {x E} hx hE => ?_⟩
  rw [← map_sub, show formField e a ha - formField e b hb = formField e (a - b) (ha.sub hb) from
    toPair_injective (by simp only [map_sub, toPair_formField, Prod.mk_sub_mk, sub_self])]
  refine (mul_le_mul_of_nonneg_left (h _ (ha.sub hb)) hx).trans ?_
  rw [mul_left_comm, Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => hE i).trans_eq (by simp)) hC

variable (e) in
/-- The fields of the velocities of all orders of a path with ends, in the third order. -/
abbrev velocityFields {α β : Form M} {C : ℝ → Form M} (h : IsEndPath e α β C) (j : ℕ) (t : ℝ) :
    Completion (PairFields e) :=
  (trivialScale e).embed 3 (formField e (formVelocity^[j] C t)
    (isConnection_formVelocity_iterate h.2.1 h.1 j t))

/-- Each of them has the next as derivative. -/
theorem hasDerivAt_velocityFields {α β : Form M} {C : ℝ → Form M} (h : IsEndPath e α β C)
    (hα : IsConnection α) (hβ : IsConnection β) (j : ℕ) (t : ℝ) :
    HasDerivAt (velocityFields e h j) (velocityFields e h (j + 1) t) t :=
  hasDerivAt_embed_formVelocity h hα hβ j 3 t

/-- They start at the fields of the early end. -/
theorem tendsto_velocityFields_atBot {α β : Form M} {C : ℝ → Form M} (h : IsEndPath e α β C)
    (hα : IsConnection α) (hβ : IsConnection β) :
    Tendsto (velocityFields e h 0) atBot
      (𝓝 ((trivialScale e).embed 3 (formField e α hα))) :=
  tendsto_embed_formField_atBot h hα hβ 3

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- A point near in both factors lies in the ball of the product. -/
theorem mem_ball_prod {V W : Type*} [PseudoMetricSpace V] [SeminormedAddCommGroup W] {x x₀ : V}
    {w w₀ : W} {η : ℝ} (hx : x ∈ Metric.ball x₀ η) (hw : ‖w - w₀‖ < η) :
    (x, w) ∈ Metric.ball (x₀, w₀) η := by
  rw [← ball_prod_same]
  exact ⟨hx, mem_ball_iff_norm.2 hw⟩

variable [ConnectedSpace M] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : ℝ → OrientedFrame o} {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
  {G : X → ℝ → Form M → Form M} {hG : ∀ q t b, IsConnection b → IsConnection (G q t b)}
  {α : Form M} {hα : IsConnection α} {r R : ℝ}

/-- Bounds in the first frame bound the fields of the components times the root, for a path and
for two. -/
theorem exists_velocityFields_bounds
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr' : ∀ t, R ≤ t → F t = F R) (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α β γ : Form M} {u : ℝ → Form M}
      (hc : IsEndPath e α β (fixedComponents e F u))
      (hC : IsEndPath e α γ (densityComponents e F u)) (hα : IsConnection α),
      IsConnection β → IsConnection γ →
      (∀ E : ℝ, ‖(trivialScale e).embed 3 (formField e α hα)‖ ≤ E →
        (∀ j < 2, ∀ t, Real.exp (weightLog r t) * ‖velocityFields e hc (j + 1) t‖ ≤ E) →
          ∀ j < 2, ∀ t, Real.exp (weightLog r t) * ‖velocityFields e hC (j + 1) t‖ ≤ K * E) ∧
      ∀ {α' β' γ' : Form M} {v : ℝ → Form M}
        (hc' : IsEndPath e α' β' (fixedComponents e F v))
        (hC' : IsEndPath e α' γ' (densityComponents e F v)) (hα' : IsConnection α'),
        IsConnection β' → IsConnection γ' → ∀ E : ℝ,
        ‖(trivialScale e).embed 3 (formField e α' hα') -
          (trivialScale e).embed 3 (formField e α hα)‖ ≤ E →
        (∀ j < 2, ∀ t, Real.exp (weightLog r t) *
          ‖velocityFields e hc' (j + 1) t - velocityFields e hc (j + 1) t‖ ≤ E) →
          (∀ t, ‖velocityFields e hC' 0 t - velocityFields e hC 0 t‖ ≤ K * E) ∧
          ∀ j < 2, ∀ t, Real.exp (weightLog r t) *
            ‖velocityFields e hC' (j + 1) t - velocityFields e hC (j + 1) t‖ ≤ K * E := by
  obtain ⟨T, hT, hrest, hTv⟩ := exists_densityLift hF hl hr' (n := 3) (by norm_num)
  obtain ⟨K, hK, h⟩ := exists_weighted_chain_le (hT 2) hrest hr
  refine ⟨K, hK, fun {α β γ u} hc hC hα hβ hγ => ⟨fun E h0 h1 => ?_,
    fun {α' β' γ' v} hc' hC' hα' hβ' hγ' E h0 h1 => ?_⟩⟩
  · exact (h _ _ (hasDerivAt_velocityFields hc hα hβ) (hasDerivAt_velocityFields hC hα hγ)
      (fun t => (hTv u t (hc.1 t) (hC.1 t)).symm) _ (tendsto_velocityFields_atBot hc hα hβ) E h0
      h1).2
  · exact h (fun j t => velocityFields e hc' j t - velocityFields e hc j t)
      (fun j t => velocityFields e hC' j t - velocityFields e hC j t)
      (fun j t => (hasDerivAt_velocityFields hc' hα' hβ' j t).sub
        (hasDerivAt_velocityFields hc hα hβ j t))
      (fun j t => (hasDerivAt_velocityFields hC' hα' hγ' j t).sub
        (hasDerivAt_velocityFields hC hα hγ j t))
      (fun t => ((map_sub (T t) _ _).trans (congrArg₂ (· - ·) (hTv v t (hc'.1 t) (hC'.1 t))
        (hTv u t (hc.1 t) (hC.1 t)))).symm)
      _ ((tendsto_velocityFields_atBot hc' hα' hβ').sub (tendsto_velocityFields_atBot hc hα hβ))
      E h0 h1

omit [ConnectedSpace M] in
/-- A form is bounded in the third order by its jets, also with a weight. -/
theorem exists_mul_norm_embed_le (e : OrientedFrame o) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : Form M} (ha : IsConnection a) {x E : ℝ}, 0 ≤ x →
      (∀ i, x * jetNorm e.toFun 3 (a i) ≤ E) →
      x * ‖(trivialScale e).embed 3 (formField e a ha)‖ ≤ C * E := by
  obtain ⟨C, hC, h⟩ := exists_norm_embed_formField_le (e := e) (isConnection_trivial (M := M)) 3
  refine ⟨C * 3, by positivity, fun {a} ha {x E} hx hE => ?_⟩
  refine (mul_le_mul_of_nonneg_left (h _ ha) hx).trans ?_
  rw [mul_left_comm, Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => hE i).trans_eq (by simp)) hC

/-- A product with a small factor stays small. -/
theorem mul_div_add_one_lt {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) : K * (η / (K + 1)) < η := by
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

omit [ConnectedSpace M] in
/-- **A path near one which is read is read by a near point.** -/
theorem exists_reads_near_fields (m : MovingVelocityModel e F hF G hG hα r R)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr' : ∀ t, R ≤ t → F t = F R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a b a' b' : Form M} {C C' : ℝ → Form M} (h : IsEndPath e a b C)
      (h' : IsEndPath e a' b' C'), IsConnection a → IsConnection b → IsConnection a' →
      IsConnection b' → ∀ w, m.Reads C h.1 w → ∀ V E : ℝ,
      (∀ j < 2, ∀ t, Real.exp (weightLog r t) * ‖velocityFields e h (j + 1) t‖ ≤ V) →
      (∀ t, ‖velocityFields e h' 0 t - velocityFields e h 0 t‖ ≤ E) →
      (∀ j < 2, ∀ t, Real.exp (weightLog r t) *
        ‖velocityFields e h' (j + 1) t - velocityFields e h (j + 1) t‖ ≤ E) →
        ∃ w', m.Reads C' h'.1 w' ∧ ‖w' - w‖ ≤ K * E := by
  refine (m.exists_norm_sub_reads_le hl hr').imp fun K hK => ⟨hK.1,
    fun h h' ha hb ha' hb' w hw V E hV hsup hvel => ?_⟩
  exact (m.exists_reads_of_bounds h' ha' hb' hl hr' (E := E + V) fun j hj t =>
    (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) (Real.exp_pos _).le).trans
      ((mul_add _ _ _).trans_le (add_le_add (hvel j hj t) (hV j hj t)))).imp fun w' hw' =>
        ⟨hw', hK.2 h h' ha hb ha' hb' w w' hw hw' E hsup hvel⟩

/-- Bounds in the jets of the first frame bound the fields of the components times the root. -/
theorem exists_velocityFields_jet_bounds
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr' : ∀ t, R ≤ t → F t = F R) (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α β γ : Form M} {u : ℝ → Form M}
      (_ : IsEndPath e α β (fixedComponents e F u))
      (hC : IsEndPath e α γ (densityComponents e F u)) (_ : IsConnection α),
      IsConnection β → IsConnection γ →
      (∀ U : ℝ, (∀ j < 2, ∀ t a, Real.exp (weightLog r t) *
          jetNorm e.toFun 3 (formVelocity^[j + 1] (fixedComponents e F u) t a) ≤ U) →
        ∃ V : ℝ, ∀ j < 2, ∀ t,
          Real.exp (weightLog r t) * ‖velocityFields e hC (j + 1) t‖ ≤ V) ∧
      ∀ {α' β' γ' : Form M} {v : ℝ → Form M}
        (_ : IsEndPath e α' β' (fixedComponents e F v))
        (hC' : IsEndPath e α' γ' (densityComponents e F v)),
        IsConnection α' → IsConnection β' → IsConnection γ' → ∀ E : ℝ,
        (∀ a, jetNorm e.toFun 3 (α' a - α a) ≤ E) →
        (∀ j < 2, ∀ t a, Real.exp (weightLog r t) * jetNorm e.toFun 3
          (formVelocity^[j + 1] (fixedComponents e F v) t a -
            formVelocity^[j + 1] (fixedComponents e F u) t a) ≤ E) →
          (∀ t, ‖velocityFields e hC' 0 t - velocityFields e hC 0 t‖ ≤ K * E) ∧
          ∀ j < 2, ∀ t, Real.exp (weightLog r t) *
            ‖velocityFields e hC' (j + 1) t - velocityFields e hC (j + 1) t‖ ≤ K * E := by
  obtain ⟨K, hK, hKb⟩ := exists_velocityFields_bounds hF hl hr' hr
  obtain ⟨Q, hQ, hQb⟩ := exists_mul_norm_embed_sub_le e
  obtain ⟨Q', -, hQb'⟩ := exists_mul_norm_embed_le e
  refine ⟨K * Q, mul_nonneg hK hQ, fun {α β γ u} hc hC hα hβ hγ => ⟨fun U hU => ?_,
    fun {α' β' γ' v} hc' hC' hα' hβ' hγ' E hend hvel => ?_⟩⟩
  · exact ⟨_, (hKb hc hC hα hβ hγ).1 (‖(trivialScale e).embed 3 (formField e α hα)‖ + |Q' * U|)
      (le_add_of_nonneg_right (abs_nonneg _)) fun j hj t =>
        (hQb' _ (Real.exp_pos _).le fun i => hU j hj t i).trans
          ((le_abs_self (Q' * U)).trans (le_add_of_nonneg_left (norm_nonneg _)))⟩
  · rw [mul_assoc]
    have h0 := hQb hα' hα zero_le_one fun i => (one_mul _).trans_le (hend i)
    rw [one_mul] at h0
    exact (hKb hc hC hα hβ hγ).2 hc' hC' hα' hβ' hγ' (Q * E) h0
      fun j hj t => hQb _ _ (Real.exp_pos _).le fun i => hvel j hj t i

/-- **Weighted nearness in the first frame gives near readings.** -/
theorem exists_reads_near (m : MovingVelocityModel e F hF G hG hα r R) (hr0 : 0 < r)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr' : ∀ t, R ≤ t → F t = F R)
    {β γ : Form M} {u : ℝ → Form M} (hc : IsEndPath e α β (fixedComponents e F u))
    (hC : IsEndPath e α γ (densityComponents e F u)) (hβ : IsConnection β) (hγ : IsConnection γ)
    {w : Completion (PairFields e) × velocityPairs e F m.primitive} (hw : m.Reads _ hC.1 w)
    {U : ℝ} (hU : ∀ j < 2, ∀ t a, Real.exp (weightLog r t) *
      jetNorm e.toFun 3 (formVelocity^[j + 1] (fixedComponents e F u) t a) ≤ U)
    {η : ℝ} (hη : 0 < η) :
    ∃ E : ℝ, 0 < E ∧ ∀ {α' β' γ' : Form M} {v : ℝ → Form M}, IsConnection α' → IsConnection β' →
      IsConnection γ' → IsEndPath e α' β' (fixedComponents e F v) →
      ∀ hC' : IsEndPath e α' γ' (densityComponents e F v),
      (∀ a, jetNorm e.toFun 3 (α' a - α a) ≤ E) →
      (∀ j < 2, ∀ t a, Real.exp (weightLog r t) * jetNorm e.toFun 3
        (formVelocity^[j + 1] (fixedComponents e F v) t a -
          formVelocity^[j + 1] (fixedComponents e F u) t a) ≤ E) →
      ∃ w', ‖w' - w‖ < η ∧ m.Reads _ hC'.1 w' := by
  refine (exists_velocityFields_jet_bounds hF hl hr' hr0).elim fun K hK =>
    (exists_reads_near_fields m hl hr').elim fun K' hK' =>
      ((hK.2 hc hC hα hβ hγ).1 U hU).elim fun Vu hVu =>
        ⟨η / (K' * K + 1), div_pos hη (add_pos_of_nonneg_of_pos (mul_nonneg hK'.1 hK.1) one_pos),
          fun hα' hβ' hγ' hc' hC' hend hvel => ?_⟩
  have h := (hK.2 hc hC hα hβ hγ).2 hc' hC' hα' hβ' hγ' _ hend hvel
  exact (hK'.2 hC hC' hα hγ hα' hγ' w hw Vu _ hVu h.1 h.2).imp fun w' hw' =>
    ⟨hw'.2.trans_lt ((mul_assoc _ _ _).symm.trans_lt
      (mul_div_add_one_lt (mul_nonneg hK'.1 hK.1) hη)), hw'.1⟩

variable {P : PerturbationFamily e} {π : P.Element}

/-- **A near path is, in a small gauge, read by a near point** with its early end in the slice. -/
theorem exists_gauge_reads_near (m : MovingVelocityModel e F hF G hG hα r R) (hr0 : 0 < r)
    (hαc : α ∈ criticalSet P π) (hl : ∀ t, t ≤ -R → F t = F (-R))
    (hr' : ∀ t, R ≤ t → F t = F R) {β γ : Form M} {u : ℝ → Form M}
    (hc : IsEndPath e α β (fixedComponents e F u))
    (hC : IsEndPath e α γ (densityComponents e F u)) (hβ : IsConnection β) (hγ : IsConnection γ)
    {w : Completion (PairFields e) × velocityPairs e F m.primitive} (hw : m.Reads _ hC.1 w)
    {ρ : ℝ} (hrρ : r ≤ ρ) {U : ℝ} (hU0 : 0 ≤ U) (hU : ∀ j < 2, ∀ t a, Real.exp (weightLog r t) *
      jetNorm e.toFun 3 (formVelocity^[j + 1] (fixedComponents e F u) t a) ≤ U)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {α₁ β₁ : Form M} {v : ℝ → Form M}, IsConnection α₁ → IsConnection β₁ →
      IsEndPath e α₁ β₁ (fixedComponents e F v) →
      (∀ t i x, ∀ w : List (Fin 3), w.length ≤ 3 →
        (∀ j ≤ 3, Real.exp (ρ * |t|) *
          ‖e.iteratedDeriv w (formVelocity^[j + 1] (fixedComponents e F v) t i) x -
            e.iteratedDeriv w (formVelocity^[j + 1] (fixedComponents e F u) t i) x‖ ≤ ε) ∧
        ‖e.iteratedDeriv w (fixedComponents e F v t i) x -
          e.iteratedDeriv w (fixedComponents e F u t i) x‖ ≤ ε) →
      ∃ g ∈ gaugeGroup M, covAdjoint e α (gaugeTransform e g α₁ - α) = 0 ∧
        ∀ {γ' : Form M} (hC' : IsEndPath e (gaugeTransform e g α₁) γ'
          (densityComponents e F fun t => gaugeTransform (F t) g (v t))), IsConnection γ' →
          ∃ w', ‖w' - w‖ < η ∧ m.Reads _ hC'.1 w' := by
  refine (exists_reads_near m hr0 hl hr' hc hC hβ hγ hw hU hη).elim fun E hE => ?_
  refine (exists_gauge_slice_near hαc hc hr0.le hrρ hU0 hU hE.1).imp fun ε hε => ⟨hε.1,
    fun {α₁ β₁ v} hα₁ hβ₁ hv hnear => (hε.2 hv hα₁ hnear).elim fun y hy => ?_⟩
  refine ⟨fun x => 1 + y x, hy.2.1, hy.2.2.2.1, fun {γ'} hC' hγ' => ?_⟩
  have heq : (fun t => gaugeTransform e (fun x => 1 + y x) (fixedComponents e F v t)) =
      fixedComponents e F fun t => gaugeTransform (F t) (fun x => 1 + y x) (v t) :=
    funext fun t => gaugeTransform_matForm (F t) e (fun x => 1 + y x) (v t)
  exact hE.2 (isConnection_gaugeTransform e hy.2.1 hα₁) (isConnection_gaugeTransform e hy.2.1 hβ₁)
    hγ' (heq ▸ hv.gaugeTransform hα₁ hβ₁ hy.2.1) hC' hy.2.2.2.2.1 (heq ▸ hy.2.2.2.2.2)

omit [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A solution for frames which are `e` outside an interval has ends in the first frame, as has
the path of its components times the root. -/
theorem endPaths_of_isPathSolution {G : ℝ → Form M → Form M} (hFs : IsSmoothFramePath e F)
    (hFe : ∀ t, R ≤ |t| → F t = e) {a b : Form M} (ha : IsConnection a) (hb : IsConnection b)
    {A : ℝ → Form M} (h : IsPathSolution e F G a b A) :
    IsEndPath e a b (fixedComponents e F A) ∧ IsEndPath e a b (densityComponents e F A) := by
  have hA : IsEndPath e a b A := ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  refine ⟨?_, hA.densityComponents hFs.smooth hFe ha hb⟩
  have h := hA.fixedComponents_ends hFs.smooth (r₀ := -|R|) (r₁ := |R|) (e' := e)
    (fun t ht => hFe t ((le_abs_self R).trans (by linarith [neg_le_abs t])))
    (fun t ht => hFe t ((le_abs_self R).trans (ht.trans (le_abs_self t)))) ha hb
  rwa [transition_self_eq_one, show matForm (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) b = b
    from matForm_one _] at h

omit [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Nearness of the transformed components is that of the components of the transformed path. -/
theorem isClose_fixedComponents_gaugeTransform {g : M → ℍ[ℝ]} {u v : ℝ → Form M} {ρ ε : ℝ}
    (h : ∀ t i x, ∀ w : List (Fin 3), w.length ≤ 3 →
      (∀ j ≤ 3, Real.exp (ρ * |t|) * ‖e.iteratedDeriv w (formVelocity^[j + 1]
          (fun r => gaugeTransform e g (fixedComponents e F v r)) t i) x -
        e.iteratedDeriv w (formVelocity^[j + 1] (fixedComponents e F u) t i) x‖ ≤ ε) ∧
      ‖e.iteratedDeriv w (gaugeTransform e g (fixedComponents e F v t) i) x -
        e.iteratedDeriv w (fixedComponents e F u t i) x‖ ≤ ε) :
    ∀ t i x, ∀ w : List (Fin 3), w.length ≤ 3 →
      (∀ j ≤ 3, Real.exp (ρ * |t|) * ‖e.iteratedDeriv w (formVelocity^[j + 1]
          (fixedComponents e F fun r => gaugeTransform (F r) g (v r)) t i) x -
        e.iteratedDeriv w (formVelocity^[j + 1] (fixedComponents e F u) t i) x‖ ≤ ε) ∧
      ‖e.iteratedDeriv w (fixedComponents e F (fun r => gaugeTransform (F r) g (v r)) t i) x -
        e.iteratedDeriv w (fixedComponents e F u t i) x‖ ≤ ε := by
  rw [show fixedComponents e F (fun r => gaugeTransform (F r) g (v r)) =
    fun r => gaugeTransform e g (fixedComponents e F v r) from
    funext fun r => (gaugeTransform_matForm (F r) e g (v r)).symm]
  exact h

/-- **Near classes give near zeros.**  For a small weight a solution of the piece for a near
member whose class is near that of `u` starts, in a gauge, in the slice at the early end of `u`,
and the path which the model reads is read by a point near that reading `u`. -/
theorem exists_nhds_pathClass_reads (hfam : IsGradientFamily P π R G)
    (hFs : IsSmoothFramePath e F) (hFe : ∀ t, R ≤ |t| → F t = e) {S : Set X} {x₀ : X}
    (hS : S ∈ 𝓝 x₀) (hjet : HasUniformPathJetBounds e F fun x : S => G x.1) {k : ℕ}
    {β : Form M} (hαc : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P π) {u : ℝ → Form M}
    (hu : u ∈ pathPiece P π F (G x₀) k) (hl : ∀ t, t ≤ -R → F t = F (-R))
    (hr' : ∀ t, R ≤ t → F t = F R) (h : IsPathSolution e F (G x₀) α β u) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → ∀ (m : MovingVelocityModel e F hF G hG hα r R)
      (hC : ∀ t, IsConnection (densityComponents e F u t)) w, m.Reads _ hC w →
      ∀ O ∈ 𝓝 (x₀, w), ∃ N ∈ 𝓝 (pathClass e F u), ∀ᶠ x in 𝓝 x₀,
        ∀ v ∈ pathPiece P π F (G x) k, pathClass e F v ∈ N →
          ∃ g ∈ gaugeGroup M, ∃ α' ∈ criticalSet P π, ∃ β' ∈ criticalSet P π,
            IsPathSolution e F (G x) α' β' (fun t => gaugeTransform (F t) g (v t)) ∧
            covAdjoint e α (α' - α) = 0 ∧
            ∃ (hC' : ∀ t, IsConnection
                (densityComponents e F (fun s => gaugeTransform (F s) g (v s)) t)) (w' : _),
              (x, w') ∈ O ∧ m.Reads _ hC' w' := by
  have hc := (endPaths_of_isPathSolution hFs hFe hαc.1 hβ.1 h).1
  have hC := (endPaths_of_isPathSolution hFs hFe hαc.1 hβ.1 h).2
  refine (exists_nhds_pathClass_close hfam hFs hFe hS hjet k hu).elim fun ρ hρ => ?_
  refine (exists_weighted_jetNorm_velocity_le hc).elim fun δ hδ => ?_
  refine ⟨min ρ δ, lt_min hρ.1 hδ.1, fun r hr hr₀ m hC₀ w hw O hO => ?_⟩
  refine (hδ.2 r hr.le (hr₀.le.trans (min_le_right _ _))).elim fun U hU => ?_
  refine (Metric.mem_nhds_iff.1 hO).elim fun η hη' => ?_
  have hη := hη'.1
  have hball := hη'.2
  refine (exists_gauge_reads_near m hr hαc hl hr' hc hC hβ.1 hβ.1 hw
    (hr₀.le.trans (min_le_left _ _)) hU.1 hU.2 hη).elim fun ε hε => ?_
  refine (hρ.2 3 ε hε.1).imp fun N hN => ⟨hN.1, ?_⟩
  filter_upwards [hN.2, Metric.ball_mem_nhds x₀ hη] with x hx hxd v hv hvN
  refine (hx v hv hvN).elim fun g₁ hg₁ => ?_
  refine hv.1.elim fun αv hv₁ => hv₁.2.elim fun βv hv₂ => ?_
  have hαv := hv₁.1
  have hβv := hv₂.1
  have hlv := hv₂.2
  have hα₁ := isConnection_gaugeTransform e hg₁.1 hαv.1
  have hβ₁ := isConnection_gaugeTransform e hg₁.1 hβv.1
  have hcov : ∀ g ∈ gaugeGroup M, ∀ s B, IsConnection B →
      G x s (gaugeTransform e g B) = fun a y => star (g y) * G x s B a y * g y :=
    fun g hg s B hB => hfam.covariant x g hg s B hB
  have hs₁ := isPathSolution_gaugeTransform hFs.smooth hFe hg₁.1 (hcov g₁ hg₁.1) hαv.1 hβv.1 hlv
  refine (hε.2 hα₁ hβ₁ (endPaths_of_isPathSolution hFs hFe hα₁ hβ₁ hs₁).1
    (isClose_fixedComponents_gaugeTransform hg₁.2)).elim fun g₂ hg₂ => ?_
  have hg := mul_mem_gaugeGroup hg₁.1 hg₂.1
  have hv' : (fun t => gaugeTransform (F t) g₂ (gaugeTransform (F t) g₁ (v t))) =
      fun t => gaugeTransform (F t) (fun y => g₁ y * g₂ y) (v t) :=
    funext fun t => (gaugeTransform_mul (F t) hg₁.1 hg₂.1 (v t)).symm
  have hs₂ := isPathSolution_gaugeTransform hFs.smooth hFe hg₂.1 (hcov g₂ hg₂.1) hα₁ hβ₁ hs₁
  have hC' := (endPaths_of_isPathSolution hFs hFe (isConnection_gaugeTransform e hg₂.1 hα₁)
    (isConnection_gaugeTransform e hg₂.1 hβ₁) hs₂).2
  refine (hg₂.2.2 hC' (isConnection_gaugeTransform e hg₂.1 hβ₁)).elim fun w' hw' => ?_
  refine ⟨_, hg, _, gaugeTransform_mem_criticalSet P π hg₂.1
    (gaugeTransform_mem_criticalSet P π hg₁.1 hαv), _, gaugeTransform_mem_criticalSet P π hg₂.1
    (gaugeTransform_mem_criticalSet P π hg₁.1 hβv), ?_⟩
  rw [← hv']
  exact ⟨hs₂, hg₂.2.1, hC'.1, w', hball (mem_ball_prod hxd hw'.1), hw'.2⟩

section Homotopy

variable {e' : OrientedFrame o} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'}

omit [ConnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- A solution between frames which rest at both ends has ends in the first frame, as has the path
of its components times the root. -/
theorem endPaths_of_frameRests {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hl : ∀ t, t ≤ 0 → F t = e) (hr : ∀ t, 1 ≤ t → F t = e') {G : ℝ → Form M → Form M}
    {a b : Form M} (ha : IsConnection a) (hb : IsConnection b) {A : ℝ → Form M}
    (h : IsPathSolution e F G a b A) :
    IsEndPath e a (matForm (e'.transition e) b) (fixedComponents e F A) ∧
      IsEndPath e a (fun i x => rootDensity e e' x • b i x) (densityComponents e F A) :=
  have hA : IsEndPath e a b A := ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  ⟨hA.fixedComponents_ends hF hl hr ha hb, hA.rootDensity_smul_ends hF hl hr ha hb⟩

/-- **Near classes of solutions give near zeros**, for interpolating data and sequences of
perturbations. -/
theorem exists_nhds_solutionClass_reads
    {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (H.frame t) x a b}
    {hG : ∀ q t b, IsConnection b → IsConnection ((withPath H q).baseGradient t b)}
    (hjet : HasUniformSolutionJetBounds H) {k : ℕ} {a : lp (fun _ : ℕ => P.Element) 1}
    {β : Form M} (hαc : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P' π') {u : ℝ → Form M}
    (hu : u ∈ solutionPiece H k a) (hl : ∀ t, t ≤ -R → H.frame t = H.frame (-R))
    (hr' : ∀ t, R ≤ t → H.frame t = H.frame R) (h : (withPath H a).IsFlowLine α β u) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → ∀ (m : MovingVelocityModel e H.frame hF
        (fun q => (withPath H q).baseGradient) hG hα r R)
      (hC : ∀ t, IsConnection (densityComponents e H.frame u t)) w, m.Reads _ hC w →
      ∀ O ∈ 𝓝 (a, w), ∃ N ∈ 𝓝 (trajectoryClass e u), ∀ᶠ q in 𝓝 a,
        ∀ v ∈ solutionPiece H k q, trajectoryClass e v ∈ N →
          ∃ g ∈ gaugeGroup M, ∃ α' ∈ criticalSet P π, ∃ β' ∈ criticalSet P' π',
            (withPath H q).IsFlowLine α' β' (fun t => gaugeTransform (H.frame t) g (v t)) ∧
            covAdjoint e α (α' - α) = 0 ∧
            ∃ (hC' : ∀ t, IsConnection
                (densityComponents e H.frame (fun s => gaugeTransform (H.frame s) g (v s)) t))
              (w' : _), (q, w') ∈ O ∧ m.Reads _ hC' w' := by
  have hends : ∀ {q : lp (fun _ : ℕ => P.Element) 1} {a b : Form M} {A : ℝ → Form M},
      IsConnection a → IsConnection b → (withPath H q).IsFlowLine a b A →
      IsEndPath e a (matForm (e'.transition e) b) (fixedComponents e H.frame A) ∧
        IsEndPath e a (fun i x => rootDensity e e' x • b i x)
          (densityComponents e H.frame A) :=
    fun {q a b A} ha hb hA =>
      endPaths_of_frameRests H.smooth_frame H.frame_left H.frame_right (G := _) ha hb
        ((isPathSolution_homotopy (withPath H q) a b A).2 hA)
  have hc := (hends hαc.1 hβ.1 h).1
  have hC := (hends hαc.1 hβ.1 h).2
  refine (exists_nhds_solutionClass_close hjet k hu).elim fun ρ hρ => ?_
  refine (exists_weighted_jetNorm_velocity_le hc).elim fun δ hδ => ?_
  refine ⟨min ρ δ, lt_min hρ.1 hδ.1, fun r hr hr₀ m hC₀ w hw O hO => ?_⟩
  refine (hδ.2 r hr.le (hr₀.le.trans (min_le_right _ _))).elim fun U hU => ?_
  refine (Metric.mem_nhds_iff.1 hO).elim fun η hη => ?_
  refine (exists_gauge_reads_near m hr hαc hl hr' hc hC (isConnection_matForm e' e hβ.1)
    (isConnection_rootDensity_smul e' hβ.1) hw
    (hr₀.le.trans (min_le_left _ _)) hU.1 hU.2 hη.1).elim fun ε hε => ?_
  refine (hρ.2 3 ε hε.1).imp fun N hN => ⟨hN.1, ?_⟩
  filter_upwards [hN.2, Metric.ball_mem_nhds a hη.1] with q hq hqd v hv hvN
  refine (hq v hv hvN).elim fun g₁ hg₁ => ?_
  refine hv.elim fun αv hv₁ => hv₁.2.elim fun βv hv₂ => ?_
  have hα₁ := isConnection_gaugeTransform e hg₁.1 hv₁.1.1
  have hβ₁ := isConnection_gaugeTransform e' hg₁.1 hv₂.1.1
  have hs₁ := homotopy_isFlowLine_gaugeTransform (withPath H q) hg₁.1 hv₁.1.1 hv₂.1.1 hv₂.2.1
  refine (hε.2 hα₁ (isConnection_matForm e' e hβ₁) (hends hα₁ hβ₁ hs₁).1
    (isClose_fixedComponents_gaugeTransform hg₁.2)).elim fun g₂ hg₂ => ?_
  have hβ₂ := isConnection_gaugeTransform e' hg₂.1 hβ₁
  have hs₂ := homotopy_isFlowLine_gaugeTransform (withPath H q) hg₂.1 hα₁ hβ₁ hs₁
  have hC' := (hends (isConnection_gaugeTransform e hg₂.1 hα₁) hβ₂ hs₂).2
  have hv' : (fun t => gaugeTransform (H.frame t) g₂ (gaugeTransform (H.frame t) g₁ (v t))) =
      fun t => gaugeTransform (H.frame t) (fun y => g₁ y * g₂ y) (v t) :=
    funext fun t => (gaugeTransform_mul (H.frame t) hg₁.1 hg₂.1 (v t)).symm
  refine (hg₂.2.2 hC' (isConnection_rootDensity_smul e' hβ₂)).elim fun w' hw' => ?_
  refine ⟨_, mul_mem_gaugeGroup hg₁.1 hg₂.1, _, gaugeTransform_mem_criticalSet P π hg₂.1
    (gaugeTransform_mem_criticalSet P π hg₁.1 hv₁.1), _, gaugeTransform_mem_criticalSet P' π'
    hg₂.1 (gaugeTransform_mem_criticalSet P' π' hg₁.1 hv₂.1), ?_⟩
  rw [← hv']
  exact ⟨hs₂, hg₂.2.1, hC'.1, w', hη.2 (mem_ball_prod hqd hw'.1), hw'.2⟩

end Homotopy

end FarTopology.InstantonClosed

end
