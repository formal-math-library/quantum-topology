/-
Compact pieces of the irreducible solutions of families of gradients.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.IrreducibleOpen
import Canon.InstantonFloer.Closed.Proofs.Generic.TrajectoryPieces
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GradientFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDecay

/-!
# The pieces of the irreducible solutions of a family of gradients

For a path of frames, the solutions of a path of gradients between critical points with velocity
in the components of the first frame at most `(k + 1) exp (-|t| / (k + 1))` and class at the time
zero at distance at least `1 / (k + 1)` from every reducible class form the piece `k`.  The pieces
cover the solutions irreducible at one time.  With bounds of all derivatives in local gauges,
solutions of one piece for converging members of a family subconverge in gauges constant in time
to a solution of the piece: a piece is compact on classes, and solutions with near classes are
near in a gauge, with weights.

## Main definitions

* `FarTopology.InstantonClosed.pathPiece`: the pieces.
* `FarTopology.InstantonClosed.pathClass`: the point at the time zero.

## Main results

* `FarTopology.InstantonClosed.exists_mem_pathPiece`: the pieces cover.
* `FarTopology.InstantonClosed.isIrreducible_of_mem_pathPiece`: they hold irreducible solutions.
* `FarTopology.InstantonClosed.exists_subseq_pathClass`: they are compact on classes.
* `FarTopology.InstantonClosed.exists_nhds_pathClass_close`: near classes give near paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element}

/-- The class at the time zero of the components in the first frame. -/
def pathClass (e : OrientedFrame o) (F : ℝ → OrientedFrame o) (A : ℝ → Form M) :
    SeparationQuotient (GaugeSpace e) :=
  trajectoryClass e (fixedComponents e F A)

/-- The solutions between critical points with velocity in the components of the first frame at
most `(k + 1) exp (-|t| / (k + 1))` and class at least `1 / (k + 1)` from the reducible ones. -/
def pathPiece (P : PerturbationFamily e) (π : P.Element) (F : ℝ → OrientedFrame o)
    (G : ℝ → Form M → Form M) (k : ℕ) : Set (ℝ → Form M) :=
  {A | (∃ α ∈ criticalSet P π, ∃ β ∈ criticalSet P π, IsPathSolution e F G α β A) ∧
    (∀ t i x, ‖formVelocity (fixedComponents e F A) t i x‖ ≤
      (k + 1) * Real.exp (-|t| / (k + 1))) ∧
    ∀ B (hB : IsConnection B), ¬IsIrreducible e B →
      1 / (k + 1 : ℝ) ≤ dist (pathClass e F A) (GaugeSpace.point B hB)}

/-- Bounds of all derivatives in a gauge from a bound of the velocity along solutions in the
components of the first frame, uniform in the members of a family. -/
def HasUniformPathJetBounds {ι : Type*} (e : OrientedFrame o) (F : ℝ → OrientedFrame o)
    (G : ι → ℝ → Form M → Form M) : Prop :=
  HasUniformJetBounds e fun n => componentsField e F (G n)

variable {X : Type*} [TopologicalSpace X] {R : ℝ} {G : X → ℝ → Form M → Form M}
  {F : ℝ → OrientedFrame o}

omit [TopologicalSpace X] in
/-- A piece is one of solutions of the field in fixed components. -/
theorem formVelocity_of_mem_pathPiece (hF : IsSmoothFramePath e F) {x : X}
    {k : ℕ} {A : ℝ → Form M} (hA : A ∈ pathPiece P π F (G x) k) (t : ℝ) :
    formVelocity (fixedComponents e F A) t =
      componentsField e F (G x) t (fixedComponents e F A t) := by
  obtain ⟨⟨α, -, β, -, h⟩, -⟩ := hA
  exact (formVelocity_eq_componentsField_iff hF h.2.1 h.1 t).2
    (funext fun a => funext fun y => h.2.2.1 t a y)

omit [TopologicalSpace X] in
/-- The pieces grow. -/
theorem pathPiece_mono {x : X} {k k' : ℕ} (h : k ≤ k') :
    pathPiece P π F (G x) k ⊆ pathPiece P π F (G x) k' := by
  rintro A ⟨hsol, hv, hfar⟩
  have hk : (k : ℝ) + 1 ≤ k' + 1 := by simpa using (Nat.cast_le (α := ℝ)).2 h
  refine ⟨hsol, fun t i y => (hv t i y).trans (mul_le_mul hk (Real.exp_le_exp.2 ?_)
    (Real.exp_pos _).le (by positivity)), fun B hB hred =>
      (one_div_le_one_div_of_le (by positivity) hk).trans (hfar B hB hred)⟩
  rw [neg_div, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (abs_nonneg t) (by positivity) hk)

variable [T2Space M] [ConnectedSpace M]

/-- **The pieces cover** the solutions irreducible at one time. -/
theorem exists_mem_pathPiece (hG : IsGradientFamily P π R G) (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, R ≤ |t| → F t = e) {x : X} {α β : Form M} (hα : α ∈ criticalSet P π)
    (hβ : β ∈ criticalSet P π) {A : ℝ → Form M} (h : IsPathSolution e F (G x) α β A)
    (hirr : ∃ t, IsIrreducible (F t) (A t)) : ∃ k, A ∈ pathPiece P π F (G x) k := by
  obtain ⟨t₀, ht₀⟩ := hirr
  have h0 : IsIrreducible e (fixedComponents e F A 0) :=
    (isIrreducible_matForm_iff (F 0) (A 0)).2
      (hG.isIrreducible hF hFe hα.1 hβ.1 h ht₀ 0)
  obtain ⟨ρ, hρ, hρ'⟩ := exists_radius_isIrreducible (isConnection_fixedComponents h.1 0) h0
  obtain ⟨δ, hδ, C, hb⟩ := exists_norm_velocity_fixedComponents_le hFe hF h
  obtain ⟨k, hk⟩ := exists_nat_ge (max C (max (1 / δ) (1 / ρ)))
  simp only [max_le_iff] at hk
  refine ⟨k, ⟨α, hα, β, hβ, h⟩, fun t i y => (hb t i y).trans
    (mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)),
    fun B hB hred => ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have := (div_le_iff₀ hδ).1 hk.2.1
    nlinarith [abs_nonneg t, mul_nonneg hδ.le (abs_nonneg t)]
  · rw [pathClass, trajectoryClass_eq (isConnection_fixedComponents h.1 0), dist_comm]
    have h1 : 1 / (k + 1 : ℝ) ≤ ρ := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ hρ).1 hk.2.2
      nlinarith
    exact h1.trans (not_lt.1 fun hd => hred (hρ' B hB hd))

omit [ConnectedSpace M] in
/-- **The solutions of the pieces are irreducible** at every time. -/
theorem isIrreducible_of_mem_pathPiece (hG : IsGradientFamily P π R G)
    (hF : IsSmoothFramePath e F) (hFe : ∀ t, R ≤ |t| → F t = e) {x : X} {k : ℕ}
    {A : ℝ → Form M} (hA : A ∈ pathPiece P π F (G x) k) (t : ℝ) : IsIrreducible (F t) (A t) := by
  obtain ⟨⟨α, hα, β, hβ, h⟩, -, hfar⟩ := hA
  refine hG.isIrreducible hF hFe hα.1 hβ.1 h
    ((isIrreducible_matForm_iff (e := e) (F 0) (A 0)).1 ?_) t
  by_contra hred
  have hd := hfar _ (isConnection_fixedComponents h.1 0) hred
  rw [pathClass, trajectoryClass_eq (isConnection_fixedComponents h.1 0), dist_self] at hd
  linarith [show (0 : ℝ) < 1 / (k + 1) by positivity]

/-- **Solutions of a piece subconverge** in gauges constant in time, with all derivatives
uniformly on the line and with differences of the velocities decaying at one rate. -/
theorem exists_subseq_of_pathPieces (hG : IsGradientFamily P π R G) (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, R ≤ |t| → F t = e) {k : ℕ} {x₀ : X} {q : ℕ → X} (hq : Tendsto q atTop (𝓝 x₀))
    (hjet : HasUniformPathJetBounds e F fun n => G (q n)) {A : ℕ → ℝ → Form M}
    (hA : ∀ n, A n ∈ pathPiece P π F (G (q n)) k) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → M → ℍ[ℝ]) (L : ℝ → Form M), StrictMono φ ∧
      (∀ n, g n ∈ gaugeGroup M) ∧ L ∈ pathPiece P π F (G x₀) k ∧
      Tendsto (fun n => pathClass e F (A (φ n))) atTop (𝓝 (pathClass e F L)) ∧
      (∀ j w, ∀ η > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv w (formVelocity^[j]
          (fun s => gaugeTransform e (g n) (fixedComponents e F (A (φ n)) s)) t i) y -
        e.iteratedDeriv w (formVelocity^[j] (fixedComponents e F L) t i) y‖ ≤ η) ∧
      ∀ j w, ∃ C, ∀ n t i y, ‖e.iteratedDeriv w (formVelocity^[j + 1]
          (fun s => gaugeTransform e (g n) (fixedComponents e F (A (φ n)) s)) t i) y -
        e.iteratedDeriv w (formVelocity^[j + 1] (fixedComponents e F L) t i) y‖ ≤
          C * Real.exp (-(12 * (k + 1) : ℝ)⁻¹ * |t|) := by
  obtain ⟨B, hB⟩ := hjet (k + 1) 3 1 one_pos
  obtain ⟨C, hC⟩ := exists_gauge_decay_of_windows e B (V := (k + 1 : ℝ)) (r := (k + 1 : ℝ)⁻¹)
    (by positivity) (by positivity)
  have hflow' := fun n => formVelocity_of_mem_pathPiece hF (hA n)
  choose hsol hv hfar using hA
  choose α hα β hβ hl using hsol
  have hc : ∀ n, IsSmoothPath (fixedComponents e F (A n)) := fun n =>
    isSmoothPath_fixedComponents hF (hl n).2.1
  have hc' : ∀ n t, IsConnection (fixedComponents e F (A n) t) := fun n =>
    isConnection_fixedComponents (hl n).1
  have hv' : ∀ n t i y, ‖formVelocity (fixedComponents e F (A n)) t i y‖ ≤
      (k + 1) * Real.exp (-(k + 1 : ℝ)⁻¹ * |t|) := fun n t i y => by
    rw [neg_mul, inv_mul_eq_div, ← neg_div]
    exact hv n t i y
  have hgauge : ∀ n, ∃ g ∈ gaugeGroup M,
      (∀ w i y, ‖e.iteratedDeriv w (gaugeTransform e g (fixedComponents e F (A n) 0) i) y‖ ≤
        B 0 w) ∧
      ∀ j w t i y, ‖e.iteratedDeriv w (formVelocity^[j + 1]
        (fun s => gaugeTransform e g (fixedComponents e F (A n) s)) t i) y‖ ≤
          C j w * Real.exp (-(12 * (k + 1) : ℝ)⁻¹ * |t|) := fun n => by
    rw [show (12 * (k + 1) : ℝ)⁻¹ = (k + 1 : ℝ)⁻¹ / 12 by rw [mul_inv]; ring]
    refine hC _ (hc n) (hc' n) (hv' n) fun t => ?_
    obtain ⟨h, hh, hb⟩ := hB n _ (hc n) (hc' n) (t - 1) (t + 2) (by linarith)
      (fun s _ => hflow' n s) fun s _ i y =>
        (hv' n s i y).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
          (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (abs_nonneg s))))
    exact ⟨h, hh, fun s hs => hb s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  choose g hg hD hdec using hgauge
  set δ : ℝ := (12 * (k + 1) : ℝ)⁻¹
  have hδ : 0 < δ := by positivity
  set c := fun n s => gaugeTransform e (g n) (fixedComponents e F (A n) s)
  have hcg : ∀ n, IsSmoothPath (c n) := fun n => (isSmoothPath_gaugeTransform (hc n) (hg n)).1
  have hcg' : ∀ n t, IsConnection (c n t) := fun n t =>
    isConnection_gaugeTransform e (hg n) (hc' n t)
  have hflow : ∀ n t, formVelocity (c n) t = componentsField e F (G (q n)) t (c n t) :=
      fun n t => by
    rw [componentsField_gaugeTransform (hg n) t (hc' n t)
      (hG.covariant (q n) _ (hg n) t _ (hc' n t)), ← hflow' n t]
    exact funext fun i => funext fun y => (isSmoothPath_gaugeTransform (hc n) (hg n)).2 t i y
  have hvc : ∀ n t i y, ‖formVelocity (c n) t i y‖ ≤ (k + 1) * Real.exp (-|t| / (k + 1)) :=
    fun n t i y => by
      rw [(isSmoothPath_gaugeTransform (hc n) (hg n)).2, norm_star_mul_mul (hg n)]
      exact hv n t i y
  obtain ⟨φ, L, -, -, hφ, hL, hL', -, -, -, -, hpt, hunif⟩ :=
    exists_subseq_limit_of_decay hcg hcg' (I := fun _ => univ) (fun _ => ordConnected_univ)
      (fun K => .of_forall fun _ => subset_univ _) (fun _ => trivial) hδ
      (fun n j w t _ => hdec n j w t) fun w => ⟨B 0 w, fun n => hD n w⟩
  have hLdec : ∀ j w t i y, ‖e.iteratedDeriv w (formVelocity^[j + 1] L t i) y‖ ≤
      C j w * Real.exp (-δ * |t|) := fun j w t i y =>
    le_of_tendsto' (hpt (j + 1) w t i y).norm fun n => hdec (φ n) j w t i y
  have hvel : ∀ t i y, Tendsto (fun n => formVelocity (c (φ n)) t i y) atTop
      (𝓝 (formVelocity L t i y)) := fun t i y => hpt 1 [] t i y
  have hu0 : ∀ t i, TendstoUniformly (fun n => c (φ n) t i) (L t i) atTop := fun t i =>
    Metric.tendstoUniformly_iff.2 fun ε hε => (hunif 0 [] ε hε).mono fun n hn y => by
      rw [dist_comm]
      exact hn t trivial i y
  -- the limit solves the equation of the limit
  have hLflow : ∀ t, formVelocity L t = componentsField e F (G x₀) t (L t) := fun t => by
    funext i y
    refine tendsto_nhds_unique (hvel t i y) (Tendsto.congr (fun n => by rw [hflow]) ?_)
    exact tendsto_componentsField t y (fun a => hpt 0 [] t a y) (fun b a => hpt 0 [b] t a y)
      (fun a => hG.tendsto (q ∘ φ) x₀ (hq.comp hφ.tendsto_atTop) t _ _ (fun n => hcg' (φ n) t)
        (hL' t) (hu0 t) a y) i
  obtain ⟨γ, hγ, γ', hγ', hLl⟩ :=
    exists_isPathSolution_of_decay hFe (hG.outside x₀) hF hL hL' hLflow hδ hLdec
  set L₁ := fun t => matForm (pathMatrix e F t) (L t)
  have hcomp : fixedComponents e F L₁ = L := funext fun t =>
    matForm_transition_symm e (F t) (L t)
  have hclass : Tendsto (fun n => pathClass e F (A (φ n))) atTop (𝓝 (pathClass e F L₁)) := by
    rw [pathClass, hcomp, trajectoryClass_eq (hL' 0), Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hunif 0 [] (ε / 2) (half_pos hε)] with n hn
    rw [pathClass, trajectoryClass_eq (hc' (φ n) 0),
      ← GaugeSpace.point_gaugeTransform (hc' (φ n) 0) (hg (φ n))]
    refine (GaugeSpace.dist_point_le _ _ (half_pos hε).le fun i y => ?_).trans_lt (half_lt_self hε)
    rw [← dist_eq_norm]
    exact (hn 0 trivial i y).le
  refine ⟨φ, fun n => g (φ n), L₁, hφ, fun n => hg _,
    ⟨⟨γ, hγ, γ', hγ', hLl⟩, fun t i y => ?_, fun B₀ hB₀ hred => ?_⟩, hclass, ?_, ?_⟩
  · rw [hcomp]
    exact le_of_tendsto' (hvel t i y).norm fun n => hvc (φ n) t i y
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds (hclass.dist tendsto_const_nhds)
      (.of_forall fun n => hfar (φ n) B₀ hB₀ hred)
  · intro j w η hη
    filter_upwards [hunif j w η hη] with n hn t i y
    rw [hcomp, ← dist_eq_norm]
    exact (hn t trivial i y).le
  · exact fun j w => ⟨2 * C j w, fun n t i y => by
      rw [hcomp]
      exact (norm_sub_le _ _).trans
        ((add_le_add (hdec (φ n) j w t i y) (hLdec j w t i y)).trans_eq (by ring))⟩

/-- **The pieces are compact on classes.** -/
theorem exists_subseq_pathClass (hG : IsGradientFamily P π R G) (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, R ≤ |t| → F t = e) {k : ℕ} {x₀ : X} {q : ℕ → X} (hq : Tendsto q atTop (𝓝 x₀))
    (hjet : HasUniformPathJetBounds e F fun n => G (q n)) {A : ℕ → ℝ → Form M}
    (hA : ∀ n, A n ∈ pathPiece P π F (G (q n)) k) :
    ∃ (φ : ℕ → ℕ) (A₀ : ℝ → Form M), StrictMono φ ∧ A₀ ∈ pathPiece P π F (G x₀) k ∧
      Tendsto (fun n => pathClass e F (A (φ n))) atTop (𝓝 (pathClass e F A₀)) := by
  obtain ⟨φ, -, L, hφ, -, hL, hcls, -⟩ := exists_subseq_of_pathPieces hG hF hFe hq hjet hA
  exact ⟨φ, L, hφ, hL, hcls⟩

/-- **Near classes give near paths.**  A solution of the piece for a near member whose class is
near that of `u` is, in a gauge constant in time, near `u` in the components of the first frame
with all derivatives up to any order, those of the velocity with an exponential weight. -/
theorem exists_nhds_pathClass_close [FirstCountableTopology X] (hG : IsGradientFamily P π R G)
    (hF : IsSmoothFramePath e F) (hFe : ∀ t, R ≤ |t| → F t = e) {S : Set X} {x₀ : X}
    (hS : S ∈ 𝓝 x₀) (hjet : HasUniformPathJetBounds e F fun x : S => G x.1) (k : ℕ)
    {u : ℝ → Form M} (hu : u ∈ pathPiece P π F (G x₀) k) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ N ∈ 𝓝 (pathClass e F u),
      ∀ᶠ x in 𝓝 x₀, ∀ v ∈ pathPiece P π F (G x) k, pathClass e F v ∈ N →
        ∃ g ∈ gaugeGroup M, ∀ t i y, ∀ w : List (Fin 3), w.length ≤ m →
          (∀ j ≤ m, Real.exp (ρ * |t|) * ‖e.iteratedDeriv w (formVelocity^[j + 1]
              (fun r => gaugeTransform e g (fixedComponents e F v r)) t i) y -
            e.iteratedDeriv w (formVelocity^[j + 1] (fixedComponents e F u) t i) y‖ ≤ ε) ∧
          ‖e.iteratedDeriv w (gaugeTransform e g (fixedComponents e F v t) i) y -
            e.iteratedDeriv w (fixedComponents e F u t i) y‖ ≤ ε := by
  set δ : ℝ := (12 * (k + 1) : ℝ)⁻¹
  refine ⟨δ / 2, by positivity, fun m ε hε => by_contra fun hcon => ?_⟩
  obtain ⟨U, hU⟩ := (𝓝 x₀).exists_antitone_basis
  have hex : ∀ n : ℕ, ∃ x, (x ∈ U n ∧ x ∈ S) ∧
      ∃ v ∈ pathPiece P π F (G x) k, dist (pathClass e F v) (pathClass e F u) < 1 / (n + 1) ∧
      ∀ g ∈ gaugeGroup M, ¬∀ t i y, ∀ w : List (Fin 3), w.length ≤ m →
          (∀ j ≤ m, Real.exp (δ / 2 * |t|) * ‖e.iteratedDeriv w (formVelocity^[j + 1]
              (fun r => gaugeTransform e g (fixedComponents e F v r)) t i) y -
            e.iteratedDeriv w (formVelocity^[j + 1] (fixedComponents e F u) t i) y‖ ≤ ε) ∧
          ‖e.iteratedDeriv w (gaugeTransform e g (fixedComponents e F v t) i) y -
            e.iteratedDeriv w (fixedComponents e F u t i) y‖ ≤ ε := fun n =>
    by_contra fun h' => hcon ⟨Metric.ball (pathClass e F u) (1 / (n + 1)),
      Metric.ball_mem_nhds _ (by positivity), by
      filter_upwards [hU.mem n, hS] with x hx hxS v hv hvN
      exact by_contra fun h'' =>
        h' ⟨x, ⟨hx, hxS⟩, v, hv, hvN, fun g hg hg' => h'' ⟨g, hg, hg'⟩⟩⟩
  choose q hqS v hv hvN hbad using hex
  have hq' : Tendsto q atTop (𝓝 x₀) := hU.tendsto fun n => (hqS n).1
  have hjetq : HasUniformPathJetBounds e F fun n => G (q n) := fun V L d hd =>
    (hjet V L d hd).imp fun B hB n => hB ⟨q n, (hqS n).2⟩
  obtain ⟨φ, g, L, hφ, hg, hL, hcls, hunif, hdec⟩ :=
    exists_subseq_of_pathPieces hG hF hFe hq' hjetq hv
  have heq : pathClass e F L = pathClass e F u := tendsto_nhds_unique hcls
    ((tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => (hvN n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)).comp hφ.tendsto_atTop)
  choose hvsol hvv hvfar using hv
  choose αn hαn βn hβn hvl using hvsol
  obtain ⟨⟨αL, hαL, βL, hβL, hLl⟩, -⟩ := hL
  obtain ⟨⟨αu, -, βu, -, hul⟩, -⟩ := hu
  rw [pathClass, pathClass, trajectoryClass_eq (isConnection_fixedComponents hLl.1 0),
    trajectoryClass_eq (isConnection_fixedComponents hul.1 0)] at heq
  obtain ⟨h, hh, hh0⟩ := exists_gauge_of_point_eq _ _ heq
  have hg₁ := isPathSolution_gaugeTransform hF.smooth hFe hh
    (fun s B hB => hG.covariant x₀ h hh s B hB) hαL.1 hβL.1 hLl
  have hsol : ∀ {α β : Form M} {Z : ℝ → Form M}, IsPathSolution e F (G x₀) α β Z →
      IsMovingSolution e F (G x₀) Z := fun h =>
    isMovingSolution_of_pathField hF h.2.1 h.1
      fun s => funext fun a => funext fun y => h.2.2.1 s a y
  obtain ⟨C₀, hC₀⟩ := hG.lipschitz x₀
  have hgc : ∀ t, fixedComponents e F (fun r => gaugeTransform (F r) h (L r)) t =
      gaugeTransform e h (fixedComponents e F L t) := fun t =>
    (gaugeTransform_matForm (F t) e h (L t)).symm
  have h0 : gaugeTransform (F 0) h (L 0) = u 0 := by
    rw [← fixedComponents_symm u 0, ← hh0, ← hgc 0, fixedComponents_symm]
  have hu' : (fun r => gaugeTransform (F r) h (L r)) = u :=
    eq_of_movingSolution_of_eq hF (fun s B hB => hG.continuous x₀ s B hB) hC₀ (hsol hg₁) (hsol hul)
      h0
  have hcu : fixedComponents e F u = fun r => gaugeTransform e h (fixedComponents e F L r) := by
    rw [← hu']
    exact funext hgc
  choose C hC using hdec
  obtain ⟨n, hn⟩ := (exists_weighted_close_gaugeTransform (C := C) (δ := δ) hh
    (fun n => (isSmoothPath_gaugeTransform
      (isSmoothPath_fixedComponents hF (hvl (φ n)).2.1) (hg n)).1)
    (fun n t => isConnection_gaugeTransform e (hg n) (isConnection_fixedComponents (hvl (φ n)).1 t))
    (isSmoothPath_fixedComponents hF hLl.2.1) (isConnection_fixedComponents hLl.1)
    hunif (fun j w n => hC j w n) m hε).exists
  refine hbad (φ n) _ (mul_mem_gaugeGroup (hg n) hh) fun t i y w hw => ?_
  simp only [gaugeTransform_mul e (hg n) hh, hcu]
  exact hn t i y w hw

end FarTopology.InstantonClosed

end
