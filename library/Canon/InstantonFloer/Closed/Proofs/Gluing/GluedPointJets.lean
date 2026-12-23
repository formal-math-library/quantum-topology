/-
The glued points come near their pieces in every order.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedHalfLine
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedVelocity
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedNear
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationJets

/-!
# The glued points near their pieces

The curvature and gradient term of the points of a glued half-line decays about the two centres,
since the forms of the corrections decay and the term is covariant.  So every derivative of the
points is bounded uniformly, and as they are uniformly near the spliced paths they are so with
every derivative, hence near the two pieces in every order.

* `FarTopology.InstantonClosed.exists_norm_iteratedDeriv_le_of_moverForm`: the derivatives of
  solutions whose term decays about two centres.
* `FarTopology.InstantonClosed.eventually_norm_iteratedDeriv_sub_le_of_bounds`: interpolation.
* `FarTopology.InstantonClosed.isNearPieces_of_close`: from all derivatives to every order.
* `FarTopology.InstantonClosed.IsGluedHalfLine.isNearPieces_before`,
  `FarTopology.InstantonClosed.IsGluedHalfLine.isNearPieces_after`: the points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- **The derivatives of solutions from the decay of their term.**  Solutions from a fixed
connection of bounded size whose curvature and gradient term decays about two centres have every
derivative along the frame bounded independently of the centres. -/
theorem exists_norm_iteratedDeriv_le_of_moverForm {α : Form M} (hα : IsConnection α)
    (L₀ C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : List (Fin 3) → ℝ, ∀ (Z : ℝ → Form M) (γ : Form M) (c : ℝ), H.IsFlowLine α γ Z →
      (∀ t i x, ‖Z t i x‖ ≤ L₀) →
      (∀ t i x, ‖moverForm e H.frame H.baseGradient t (Z t) i x‖ ≤
        C * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + c|))) →
      ∀ w t i x, ‖e.iteratedDeriv w (Z t i) x‖ ≤ G w := by
  obtain ⟨S, hS0, hS⟩ := exists_isFramePathBounded_homotopy H
  set K := S * (3 * |C|)
  obtain ⟨B, hB⟩ := hasFieldJetBounds_continuationField H (K * 2) 3 1 one_pos
  obtain ⟨D, hD⟩ := exists_jets_decay_of_fixedComponents (e := e) (isSmoothFramePath_homotopy H)
    (R₀ := 1) (fun t ht => H.frame_left t (by linarith)) (fun t ht => H.frame_right t ht.le)
    hα B hδ K
  choose Gα hGα using exists_norm_iteratedDeriv_connection_le e hα
  refine ⟨fun w => Gα w + 16 * D 0 w / (δ / 12), fun Z γ c hZ hsz hmv => ?_⟩
  have hexp : ∀ r : ℝ, Real.exp (-δ * |r|) ≤ 1 := fun r =>
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) (abs_nonneg r))
  have hv : ∀ t i x, ‖formVelocity (fixedComponents e H.frame Z) t i x‖ ≤
      K * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + c|)) := fun t i x => by
    have hm : movingVelocity e H.frame Z t = moverForm e H.frame H.baseGradient t (Z t) := by
      have h1 := formVelocity_eq_of_components H hZ.2.1 t
      rw [formVelocity_eq (hZ := hZ) (t := t)] at h1
      exact (add_left_cancel h1).symm
    rw [formVelocity_fixedComponents, hm]
    refine (norm_matForm_le (fun k l => (hS.entries t x k l).2.1) _ i).trans
      ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (hmv t k x).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) hS0).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K]
    push_cast
    ring
  have hconn : ∀ t, IsConnection (fixedComponents e H.frame Z t) := fun t =>
    isConnection_fixedComponents hZ.1 t
  have hwin : ∀ t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
      (formVelocity^[k] (fun r => gaugeTransform e h (fixedComponents e H.frame Z r)) s i) x‖ ≤
        B k u := fun t => by
    obtain ⟨h, hh, hhB⟩ := hB (fixedComponents e H.frame Z)
      (isSmoothPath_fixedComponents (isSmoothFramePath_homotopy H) hZ.2.1) hconn (t - 1) (t + 2)
      (by linarith)
      (fun s _ => (formVelocity_fixedComponents_eq_iff H isOpen_univ
        (fun i => (hZ.2.1 i).contMDiffOn) (fun r _ => hZ.1 r) (mem_univ s)).2
        (funext fun i => funext fun x => hZ.2.2.1 s i x))
      fun s _ i x => (hv s i x).trans (mul_le_mul_of_nonneg_left
        ((add_le_add (hexp _) (hexp _)).trans_eq one_add_one_eq_two) (by positivity))
    exact ⟨h, hh, fun s hs => hhB s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  -- the derivatives of the velocity decay, so those of the solution vary boundedly
  obtain ⟨p, q, hpq, h0, hpair⟩ : ∃ p q : ℝ, p ≤ q ∧ (p = 0 ∨ q = 0) ∧ ∀ k t : ℝ,
      Real.exp (-k * |t|) + Real.exp (-k * |t + c|) =
        Real.exp (-k * |t - p|) + Real.exp (-k * |t - q|) := by
    rcases le_total 0 c with h | h
    · exact ⟨-c, 0, by linarith, .inr rfl, fun k t => by rw [sub_zero, sub_neg_eq_add, add_comm]⟩
    · exact ⟨0, -c, by linarith, .inl rfl, fun k t => by rw [sub_zero, sub_neg_eq_add]⟩
  have hjet := hD Z hZ.2.1 hZ.1 hZ.2.2.2.1 hwin p q hpq h0
    fun t i x => (hv t i x).trans_eq (by rw [hpair])
  intro w t i x
  have hlim := tendsto_iteratedDeriv_of_isExpSmall (fun t i => (hZ.1 t i).1) hα (S := Iic 0)
    (s := id) (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hZ.2.2.2.1 w i x
  have hvar : ‖e.iteratedDeriv w (Z t i) x - e.iteratedDeriv w (α i) x‖ ≤
      16 * D 0 w / (δ / 12) :=
    le_of_tendsto ((tendsto_const_nhds.sub hlim).norm) (Eventually.of_forall fun s =>
      norm_sub_le_of_two_centres' (by positivity) hpq
        (fun u => hasDerivAt_iteratedDeriv_family e (hZ.2.1 i) w u x)
        (fun u => hjet 0 w u i x) s t)
  linarith [norm_le_norm_add_norm_sub' (e.iteratedDeriv w (Z t i) x)
    (e.iteratedDeriv w (α i) x), hGα w i x]

/-- **Interpolation.**  Families near each other in the supremum with all derivatives bounded are
near each other with all derivatives. -/
theorem eventually_norm_iteratedDeriv_sub_le_of_bounds {X ι : Type*} {l : Filter X}
    {f g : X → ι → M → ℍ[ℝ]} {G : List (Fin 3) → ℝ}
    (hf : ∀ᶠ T in l, ∀ s, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f T s) ∧
      ∀ w x, ‖e.iteratedDeriv w (f T s) x‖ ≤ G w)
    (hg : ∀ᶠ T in l, ∀ s, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (g T s) ∧
      ∀ w x, ‖e.iteratedDeriv w (g T s) x‖ ≤ G w)
    (hnear : ∀ ε > 0, ∀ᶠ T in l, ∀ s x, ‖f T s x - g T s x‖ ≤ ε)
    (w : List (Fin 3)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in l, ∀ s x,
      ‖e.iteratedDeriv w (f T s) x - e.iteratedDeriv w (g T s) x‖ ≤ ε := by
  obtain ⟨K, hK, hK'⟩ := exists_norm_iteratedDeriv_pow_le e (fun u => 2 * G u) w
  set V := (Manifold.frameVolume e.toFun).real univ
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, K * (η ^ 2 * V) ≤ ε ^ 12 := by
    have h : Tendsto (fun η : ℝ => K * (η ^ 2 * V)) (𝓝[>] 0) (𝓝 (K * ((0 : ℝ) ^ 2 * V))) :=
      ((continuous_pow 2).mul continuous_const).const_smul K |>.tendsto' 0 _ rfl |>.mono_left
        nhdsWithin_le_nhds
    exact ((h.eventually (eventually_le_nhds (by simp; positivity))).and
      self_mem_nhdsWithin).exists.imp fun η h => ⟨h.2, h.1⟩
  filter_upwards [hf, hg, hnear η hη] with T hfT hgT hT s x
  have hd : ∀ u, e.iteratedDeriv u (f T s - g T s) =
      e.iteratedDeriv u (f T s) - e.iteratedDeriv u (g T s) := fun u =>
    iteratedDeriv_frame_sub u (hfT s).1 (hgT s).1
  have h := hK' (f T s - g T s) ((hfT s).1.sub (hgT s).1) (fun u y => by
    rw [hd, Pi.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith [(hfT s).2 u y, (hgT s).2 u y])) x
  rw [hd, Pi.sub_apply] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le (by norm_num : 12 ≠ 0)).1
    (h.trans ((mul_le_mul_of_nonneg_left ?_ hK).trans hηε))
  have := SeibergWitten.isFiniteMeasure_frameVolume (e := e.toFun) e.isFrame
  refine (Real.le_norm_self _).trans
    ((norm_integral_le_of_norm_le_const (ae_of_all _ fun y => ?_)).trans_eq rfl)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hT s y) 2

omit [ConnectedSpace M] in
/-- Paths near spliced paths with all derivatives are near the pieces in every order. -/
theorem isNearPieces_of_close {α η γ : Form M} {A B : ℝ → Form M} {Z : ℝ → ℝ → Form M} {σ : ℝ}
    (hα : IsConnection α) (hη : IsConnection η) (hγ : IsConnection γ)
    (hA : IsEndPath e α η A) (hB : IsEndPath e η γ B)
    (hclose : ∀ w, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x, ‖e.iteratedDeriv w (Z T t i) x -
      e.iteratedDeriv w (preglue η A B T (t + σ * T) i) x‖ ≤ ε) :
    IsNearPieces e atTop (fun T => -T - σ * T) (fun T => T - σ * T) A B Z := fun n ρ ε hε => by
  obtain ⟨K, hK, hKle⟩ := exists_norm_embed_formField_le_sup (e := e) n
  have hw : ∀ᶠ T in atTop, ∀ w ∈ {w : List (Fin 3) | w.length ≤ n}, ∀ t i x,
      ‖e.iteratedDeriv w (Z T t i) x - e.iteratedDeriv w (preglue η A B T (t + σ * T) i) x‖ ≤
        ε / 2 / (K + 1) :=
    (List.finite_length_le (Fin 3) n).eventually_all.2 fun w _ => hclose w _ (by positivity)
  filter_upwards [hw, isNearPieces_preglue hA hB hα hη hγ σ n ρ (ε / 2) (half_pos hε)] with T hw hT
  have hdiff : ∀ t (hp : IsConnection (Z T t)), ∀ hq : IsConnection (preglue η A B T (t + σ * T)),
      ‖(trivialScale e).embed n (formField e (Z T t) hp) -
        (trivialScale e).embed n (formField e (preglue η A B T (t + σ * T)) hq)‖ ≤ ε / 2 :=
    fun t hp hq => by
    have hd : IsConnection (Z T t - preglue η A B T (t + σ * T)) := isConnection_sub_base hp hq
    rw [← map_sub, show formField e (Z T t) hp -
        formField e (preglue η A B T (t + σ * T)) hq = formField e _ hd from toPair_injective (by
      rw [map_sub, toPair_formField, toPair_formField, toPair_formField, Prod.mk_sub_mk,
        sub_zero])]
    refine (hKle _ hd (ε / 2 / (K + 1)) (by positivity) fun u hu i x => ?_).trans ?_
    · rw [Pi.sub_apply, iteratedDeriv_frame_sub u (hp i).1 (hq i).1, Pi.sub_apply]
      exact hw u hu t i x
    · rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
  have hq : ∀ t, IsConnection (preglue η A B T (t + σ * T)) := fun t =>
    isConnection_preglue hη hA.1 hB.1 T _
  exact ⟨fun t ht hp hc => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (hdiff t hp (hq t)) (hT.1 t ht (hq t) hc)).trans (add_halves ε).le),
    fun t ht hp hc => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (hdiff t hp (hq t)) (hT.2 t ht (hq t) hc)).trans (add_halves ε).le)⟩

/-- Solutions uniformly near spliced paths whose term decays about the centres are near the
pieces in every order. -/
theorem isNearPieces_of_moverForm {α η γ : Form M} {A B : ℝ → Form M} {Z : ℝ → ℝ → Form M}
    {σ L₀ C δ : ℝ} (hα : IsConnection α) (hη : IsConnection η) (hγ : IsConnection γ)
    (hA : IsEndPath e α η A) (hB : IsEndPath e η γ B) (hδ : 0 < δ)
    (hZ : ∀ᶠ T in atTop, ∃ β, H.IsFlowLine α β (Z T))
    (hsz : ∀ᶠ T in atTop, ∀ t i x, ‖Z T t i x‖ ≤ L₀)
    (hmv : ∀ᶠ T in atTop, ∀ t i x, ‖moverForm e H.frame H.baseGradient t (Z T t) i x‖ ≤
      C * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + 2 * σ * T|)))
    (hnear : ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x,
      ‖Z T t i x - preglue η A B T (t + σ * T) i x‖ ≤ ε) :
    (∀ w, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x, ‖e.iteratedDeriv w (Z T t i) x -
      e.iteratedDeriv w (preglue η A B T (t + σ * T) i) x‖ ≤ ε) ∧
    IsNearPieces e atTop (fun T => -T - σ * T) (fun T => T - σ * T) A B Z := by
  obtain ⟨G, hG⟩ := exists_norm_iteratedDeriv_le_of_moverForm H hα L₀ C hδ
  choose G' hG' using exists_jet_bound_preglue hα hη hγ hA hB 0
  have hclose : ∀ w, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x, ‖e.iteratedDeriv w (Z T t i) x -
      e.iteratedDeriv w (preglue η A B T (t + σ * T) i) x‖ ≤ ε := fun w ε hε => by
    refine (eventually_norm_iteratedDeriv_sub_le_of_bounds (ι := ℝ × Fin 3)
      (f := fun T s => Z T s.1 s.2) (g := fun T s => preglue η A B T (s.1 + σ * T) s.2)
      (G := fun u => |G u| + |G' u|) ?_ ?_ (fun ε' hε' => ?_) w hε).mono
        fun T h t i x => h (t, i) x
    · filter_upwards [hZ, hsz, hmv] with T ⟨β, hβ⟩ hs hm s
      exact ⟨(hβ.1 s.1 s.2).1, fun u y => (hG _ β _ hβ hs hm u s.1 s.2 y).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩
    · exact Eventually.of_forall fun T s => ⟨(isConnection_preglue hη hA.1 hB.1 T _ s.2).1,
        fun u y => (hG' u T _ s.2 y).trans
          ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
    · exact (hnear ε' hε').mono fun T h s => h s.1 s.2
  exact ⟨hclose, isNearPieces_of_close hα hη hγ hA hB hclose⟩

variable {H} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}
  {δ T₁ : ℝ} {ρ : ℝ → ℝ} {v : ℝ → PairPath M} {E : ℝ → moduliSpace H d d' a c}
  {u : ℝ → ℝ → M → ℍ[ℝ]}

/-- **The points before are near their pieces** in every order. -/
theorem IsGluedHalfLine.isNearPieces_before (p : brokenBefore H d d' a c) {A : ℝ → Form M}
    {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a p.1.1)
    (hE : IsGluedHalfLine (fun T t => preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T)) δ T₁ ρ v E u) :
    (∀ w, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x, ‖e.iteratedDeriv w (pathForm (E T).1 t i) x -
      e.iteratedDeriv w (preglue (gaugeTransform e h (d.rep p.1.1)) A
        (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T) i) x‖ ≤ ε) ∧
    IsNearPieces e atTop (fun T => -T - 1 * T) (fun T => T - 1 * T) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) fun T => pathForm (E T).1 := by
  obtain ⟨-, ⟨⟨A', k⟩, hk, hA'⟩⟩ := p.2
  obtain rfl : A' = p.1.2.2 := hA'
  have hb := isConnection_rep d p.1.1
  have hc := isConnection_gaugeTransform e' hk.1 (isConnection_rep d' c)
  have hγ := isConnection_gaugeTransform e' hA.1 hc
  have hηc := gaugeTransform_mem_criticalSet P π hA.1 (rep_mem_criticalSet d p.1.1)
  have hL := homotopy_isFlowLine_gaugeTransform H hA.1 hb hc hk.2.1
  have hα := isConnection_rep d a
  obtain ⟨C, δ₁, L₀, hC, hδ₁, hsz, hmv⟩ :=
    exists_norm_moverForm_leftPreglue_le H hα hηc hγ hA.2.1 hL
  obtain ⟨R, hR⟩ := hE.decay
  obtain ⟨K, hK, hcor⟩ := exists_norm_moverForm_corrected_le H C L₀ |R|
    (δ := min δ₁ δ) (le_min hδ₁.le hE.pos.le)
  have hmono : ∀ {k : ℝ}, min δ₁ δ ≤ k → ∀ r : ℝ,
      Real.exp (-k * |r|) ≤ Real.exp (-min δ₁ δ * |r|) := fun hk r =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hk) (abs_nonneg r))
  have h := isNearPieces_of_moverForm (Z := fun T => pathForm (E T).1) (σ := 1) (L₀ := L₀ + 1)
    (C := K) (δ := min δ₁ δ) H hα hηc.1 hγ (isEndPath_of_isFlowLine hA.2.1)
    ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩ (lt_min hδ₁ hE.pos)
    (Eventually.of_forall fun T => ?_) ?_ ?_
    (fun ε hε => (hE.near ε hε).mono fun T hT t i x => by rw [one_mul]; exact hT t i x)
  · simpa only [one_mul] using h
  · obtain ⟨B, g, -, hB, hEB⟩ := (E T).2
    rw [show pathForm (E T).1 = B from funext fun t => funext fun i => funext fun x => hEB t x i]
    exact ⟨_, hB.1⟩
  · filter_upwards [hE.near 1 one_pos] with T hT t i x
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hsz T t i x) (hT t i x))
  · filter_upwards [eventually_ge_atTop (max T₁ 3)] with T hT t i x
    have hT₁ := (le_max_left _ _).trans hT
    rw [show pathForm (E T).1 t = _ from funext fun j => funext fun z => hE.eq T hT₁ t z j,
      mul_one]
    refine hcor (2 * T) _ (fun s => (v T s).2) (u T)
      (fun s => isConnection_preglue hηc.1 hA.2.1.1 hL.1 T _)
      (fun s => (isSmoothPair_of_mem_sections (hE.equation T hT₁).1 s).2.2)
      (hE.gauge T hT₁).2.2.2.1 (hsz T) (fun s j y => ?_) (fun s j y => ?_) t i x
    · exact (hmv T ((le_max_right _ _).trans hT) s j y).trans (mul_le_mul_of_nonneg_left
        (add_le_add (hmono (min_le_left _ _) _) (hmono (min_le_left _ _) _)) hC)
    · obtain ⟨h1, h2⟩ := hR T hT₁ s j y
      have hle : ∀ {z : ℝ}, z ≤ R * Real.exp (-δ * |s|) →
          z ≤ |R| * Real.exp (-min δ₁ δ * |s|) := fun hz => hz.trans
        (mul_le_mul (le_abs_self R) (hmono (min_le_right _ _) _) (Real.exp_pos _).le (abs_nonneg R))
      exact ⟨hle h1, fun k => hle (h2 k)⟩

/-- **The points after are near their pieces** in every order. -/
theorem IsGluedHalfLine.isNearPieces_after (p : brokenAfter H d d' a c) {A : ℝ → Form M}
    {h k₀ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c)
    (hk₀ : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1)
    (hE : IsGluedHalfLine (fun T t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
      (fun s => gaugeTransform e' k₀ (A s)) T (t - T)) δ T₁ ρ v E u) :
    (∀ w, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x, ‖e.iteratedDeriv w (pathForm (E T).1 t i) x -
      e.iteratedDeriv w (preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
        (fun s => gaugeTransform e' k₀ (A s)) T (t - T) i) x‖ ≤ ε) ∧
    IsNearPieces e atTop (fun T => -T - -1 * T) (fun T => T - -1 * T) p.1.2.1
      (fun s => gaugeTransform e' k₀ (A s)) fun T => pathForm (E T).1 := by
  have hb := isConnection_rep d' p.1.1
  have hc := isConnection_gaugeTransform e' hA.1 (isConnection_rep d' c)
  have hγ := isConnection_gaugeTransform e' hk₀.1 hc
  have hηc := gaugeTransform_mem_criticalSet P' π' hk₀.1 (rep_mem_criticalSet d' p.1.1)
  have hA₂ := isFlowLine_gaugeTransform hk₀.1 hb hc hA.2.1
  have hα := isConnection_rep d a
  obtain ⟨C, δ₁, L₀, hC, hδ₁, hsz, hmv⟩ :=
    exists_norm_moverForm_rightPreglue_le H hα hηc hγ hk₀.2.1 hA₂
  obtain ⟨R, hR⟩ := hE.decay
  obtain ⟨K, hK, hcor⟩ := exists_norm_moverForm_corrected_le H C L₀ |R|
    (δ := min δ₁ δ) (le_min hδ₁.le hE.pos.le)
  have hmono : ∀ {k : ℝ}, min δ₁ δ ≤ k → ∀ r : ℝ,
      Real.exp (-k * |r|) ≤ Real.exp (-min δ₁ δ * |r|) := fun hk r =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hk) (abs_nonneg r))
  have h := isNearPieces_of_moverForm (Z := fun T => pathForm (E T).1) (σ := -1) (L₀ := L₀ + 1)
    (C := K) (δ := min δ₁ δ) H hα hηc.1 hγ
    ⟨hk₀.2.1.1, hk₀.2.1.2.1, hk₀.2.1.2.2.2.1, hk₀.2.1.2.2.2.2⟩
    ⟨hA₂.1, hA₂.2.1, isExpSmall_frame e hA₂.2.1 hηc.1 hA₂.2.2.2.1,
      isExpSmall_frame e hA₂.2.1 hγ hA₂.2.2.2.2⟩ (lt_min hδ₁ hE.pos)
    (Eventually.of_forall fun T => ?_) ?_ ?_
    (fun ε hε => (hE.near ε hε).mono fun T hT t i x => by
      rw [neg_one_mul, ← sub_eq_add_neg]; exact hT t i x)
  · simpa only [neg_one_mul, ← sub_eq_add_neg] using h
  · obtain ⟨B, g, -, hB, hEB⟩ := (E T).2
    rw [show pathForm (E T).1 = B from funext fun t => funext fun i => funext fun x => hEB t x i]
    exact ⟨_, hB.1⟩
  · filter_upwards [hE.near 1 one_pos] with T hT t i x
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hsz T t i x) (hT t i x))
  · filter_upwards [eventually_ge_atTop (max T₁ 3)] with T hT t i x
    have hT₁ := (le_max_left _ _).trans hT
    rw [show pathForm (E T).1 t = _ from funext fun j => funext fun z => hE.eq T hT₁ t z j]
    refine hcor (2 * -1 * T) _ (fun s => (v T s).2) (u T)
      (fun s => isConnection_preglue hηc.1 hk₀.2.1.1 hA₂.1 T _)
      (fun s => (isSmoothPair_of_mem_sections (hE.equation T hT₁).1 s).2.2)
      (hE.gauge T hT₁).2.2.2.1 (hsz T) (fun s j y => ?_) (fun s j y => ?_) t i x
    · refine (hmv T ((le_max_right _ _).trans hT) s j y).trans (mul_le_mul_of_nonneg_left
        ((add_le_add (hmono (min_le_left _ _) _) (hmono (min_le_left _ _) _)).trans_eq ?_) hC)
      ring_nf
    · obtain ⟨h1, h2⟩ := hR T hT₁ s j y
      have hle : ∀ {z : ℝ}, z ≤ R * Real.exp (-δ * |s|) →
          z ≤ |R| * Real.exp (-min δ₁ δ * |s|) := fun hz => hz.trans
        (mul_le_mul (le_abs_self R) (hmono (min_le_right _ _) _) (Real.exp_pos _).le (abs_nonneg R))
      exact ⟨hle h1, fun k => hle (h2 k)⟩

end FarTopology.InstantonClosed

end
