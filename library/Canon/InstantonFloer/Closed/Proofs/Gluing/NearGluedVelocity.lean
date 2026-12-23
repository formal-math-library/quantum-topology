/-
The velocity of solutions near long spliced paths.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyOperator
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingDynamics
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryIsolation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrivialBreaking
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.TwoCentreDecay

/-!
# The velocity of solutions near spliced broken ones

Solutions of interpolating data which come near long spliced paths with all derivatives are slow
away from the two centres of the spliced paths and have uniformly bounded derivatives, so when the
critical points have gaps their velocities decay exponentially about the two centres, with
constants independent of the length.  Hence they and the velocity of the frames lie below
continuous rates whose primitives take values in one bounded interval.

## Main results

* `FarTopology.InstantonClosed.exists_velocity_preglue_le`: the velocity of spliced paths.
* `FarTopology.InstantonClosed.exists_velocity_decay_near_preglue`: that of solutions near them.
* `FarTopology.InstantonClosed.exists_velocity_primitive_near_preglue`: the common primitive.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- The derivatives of a spliced curve, from those of its pieces at the same time. -/
theorem exists_norm_iteratedDeriv_spliced_sub_le (j : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (b : V) {u u' : ℝ → V},
      ContDiff ℝ ∞ u → ContDiff ℝ ∞ u' → ∀ t R : ℝ,
      (∀ i ≤ j, ‖iteratedDeriv i u t‖ ≤ R ∧ ‖iteratedDeriv i u' t‖ ≤ R) →
      ‖iteratedDeriv j (fun s => b + (spliceCutOff s • u s + (1 - spliceCutOff s) • u' s)) t -
        iteratedDeriv j (fun _ => b) t‖ ≤ S * R := by
  choose D hD using exists_bound_iteratedDeriv_spliceCutOff
  set S := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |D i|
  refine ⟨1 + 2 * S, by positivity, fun {V} _ _ b {u u'} hu hu' t R hR => ?_⟩
  have hle : ∀ {k : ℕ}, (k : ℕ∞ω) ≤ ∞ := fun {k} => by exact_mod_cast le_top
  have hd : ContDiff ℝ ∞ fun s => spliceCutOff s • (u - u') s :=
    contDiff_spliceCutOff.smul (hu.sub hu')
  have hsum : (fun s => b + (spliceCutOff s • u s + (1 - spliceCutOff s) • u' s)) =
      (fun _ => b) + (u' + fun s => spliceCutOff s • (u - u') s) := by
    funext s
    simp only [Pi.add_apply, Pi.sub_apply]
    module
  rw [hsum, _root_.iteratedDeriv_add (f := fun _ => b)
      (g := u' + fun s => spliceCutOff s • (u - u') s) contDiffAt_const
      ((hu'.add hd).of_le hle).contDiffAt, add_sub_cancel_left,
    _root_.iteratedDeriv_add (hu'.of_le hle).contDiffAt (hd.of_le hle).contDiffAt, add_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add (hR j le_rfl).2 ?_)
  have h := norm_iteratedFDeriv_smul_le (n := j) contDiff_spliceCutOff (hu.sub hu') t hle
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  refine h.trans ((Finset.sum_le_sum fun i hi => ?_).trans_eq
    (show ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |D i| * (2 * R) = 2 * S * R by
      rw [← Finset.sum_mul]; ring))
  refine mul_le_mul (mul_le_mul_of_nonneg_left ((hD i t).trans (le_abs_self _))
    (Nat.cast_nonneg _)) ?_ (norm_nonneg _) (by positivity)
  have hji : j - i ≤ j := Nat.sub_le j i
  rw [iteratedDeriv_fun_sub (hu.of_le hle).contDiffAt (hu'.of_le hle).contDiffAt]
  exact (norm_sub_le _ _).trans (by linarith [hR _ hji])

/-- Decay about two centres lies below a continuous rate with a primitive bounded independently
of the centres. -/
theorem exists_primitive_bound_two_centres {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) :
    ∃ K : ℝ, ∀ c : ℝ, ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 K) ∧
      ∀ t, C * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + c|)) ≤ ν t := by
  obtain ⟨ν, n, K, hν, hν0, hn, hK, hle⟩ := exists_primitive_bound hδ hC
  refine ⟨K + K, fun c => ⟨fun t => ν t + ν (t + c), fun t => n t + n (t + c),
    hν.add (hν.comp (continuous_add_const c)), fun t => add_nonneg (hν0 t) (hν0 _),
    fun t => (hn t).add ((hn (t + c)).comp_add_const t c),
    fun t => ⟨add_nonneg (hK t).1 (hK _).1, add_le_add (hK t).2 (hK _).2⟩, fun t => ?_⟩⟩
  rw [mul_add]
  exact add_le_add (hle t) (hle (t + c))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

section Paths

variable [CompactSpace M] {e : OrientedFrame o} {α η β : Form M} {A L L' : ℝ → Form M}

/-- A path with ends has bounded derivatives. -/
theorem exists_jet_bound_isEndPath (h : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (j : ℕ) (w : List (Fin 3)) :
    ∃ C : ℝ, ∀ t i x, ‖e.iteratedDeriv w (formVelocity^[j] A t i) x‖ ≤ C := by
  obtain ⟨δ, hδ, hl⟩ := h.2.2.1
  obtain ⟨δ', hδ', hr⟩ := h.2.2.2
  obtain ⟨C, hC⟩ := hl j w
  obtain ⟨D, hD⟩ := hr j w
  obtain ⟨Gα, hGα⟩ := exists_norm_iteratedDeriv_connection_le e hα w
  obtain ⟨Gβ, hGβ⟩ := exists_norm_iteratedDeriv_connection_le e hβ w
  refine ⟨|C| + |D| + |Gα| + |Gβ|, fun t i x => ?_⟩
  have key : ∀ {γ : Form M} {k G c : ℝ}, IsConnection γ → 0 < k →
      (∀ i x, ‖e.iteratedDeriv w (γ i) x‖ ≤ G) →
      ‖e.iteratedDeriv w ((timeDeriv^[j] (fun s => ((0 : M → ℍ[ℝ]), A s - γ)) t).2 i) x‖ ≤
        c * Real.exp (-k * |t|) →
      ‖e.iteratedDeriv w (formVelocity^[j] A t i) x‖ ≤ |c| + |G| := by
    intro γ k G c hγ hk hG hc
    have hc' := hc.trans ((mul_le_mul_of_nonneg_right (le_abs_self c) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg c)
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))))
    cases j with
    | zero =>
      have h' : ‖e.iteratedDeriv w (A t i - γ i) x‖ ≤ |c| := hc'
      rw [iteratedDeriv_frame_sub w (contMDiff_slice (h.2.1 i) t) (hγ i).1, Pi.sub_apply] at h'
      show ‖e.iteratedDeriv w (A t i) x‖ ≤ |c| + |G|
      linarith [norm_le_norm_add_norm_sub' (e.iteratedDeriv w (A t i) x)
        (e.iteratedDeriv w (γ i) x), hG i x, le_abs_self G]
    | succ j =>
      rw [timeDeriv_iterate_sub] at hc'
      exact hc'.trans (le_add_of_nonneg_right (abs_nonneg G))
  rcases le_total t 0 with ht | ht
  · exact (key hα hδ hGα ((hC t ht x).2 i)).trans (by linarith [abs_nonneg D, abs_nonneg Gβ])
  · exact (key hβ hδ' hGβ ((hD t ht x).2 i)).trans (by linarith [abs_nonneg C, abs_nonneg Gα])

omit [CompactSpace M] in
/-- The velocity of a path with ends decays exponentially. -/
theorem exists_norm_velocity_isEndPath_le (h : IsEndPath e α β A) :
    ∃ δ > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ t i x, ‖formVelocity A t i x‖ ≤ K * Real.exp (-δ * |t|) := by
  obtain ⟨δ, hδ, hl⟩ := h.2.2.1
  obtain ⟨δ', hδ', hr⟩ := h.2.2.2
  obtain ⟨C, hC⟩ := hl 1 []
  obtain ⟨D, hD⟩ := hr 1 []
  rw [timeDeriv_iterate_sub] at hC hD
  refine ⟨min δ δ', lt_min hδ hδ', |C| + |D|, by positivity, fun t i x => ?_⟩
  have key : ∀ {k c : ℝ}, min δ δ' ≤ k → ‖formVelocity A t i x‖ ≤ c * Real.exp (-k * |t|) →
      |c| ≤ |C| + |D| → ‖formVelocity A t i x‖ ≤ (|C| + |D|) * Real.exp (-min δ δ' * |t|) :=
    fun hk hc hle => hc.trans (mul_le_mul ((le_abs_self _).trans hle) (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (neg_le_neg hk) (abs_nonneg t))) (Real.exp_pos _).le
      (by positivity))
  rcases le_total t 0 with ht | ht
  · exact key (min_le_left _ _) ((hC t ht x).2 i) (le_add_of_nonneg_right (abs_nonneg D))
  · exact key (min_le_right _ _) ((hD t ht x).2 i) (le_add_of_nonneg_left (abs_nonneg C))

variable {γ : Form M}

/-- The spliced paths have derivatives bounded independently of the length. -/
theorem exists_jet_bound_preglue (hα : IsConnection α) (hη : IsConnection η)
    (hγ : IsConnection γ) (hL : IsEndPath e α η L) (hL' : IsEndPath e η γ L') (j : ℕ)
    (w : List (Fin 3)) : ∃ C : ℝ, ∀ T t i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (fun s => preglue η L L' T s) t i) x‖ ≤ C := by
  obtain ⟨S, hS, hsplit⟩ := exists_norm_iteratedDeriv_spliced_sub_le j
  obtain ⟨G, hG⟩ := exists_norm_iteratedDeriv_connection_le e hη w
  choose C hC using fun k => exists_jet_bound_isEndPath hL hα hη k w
  choose C' hC' using fun k => exists_jet_bound_isEndPath hL' hη hγ k w
  set R := |G| + ∑ k ∈ Finset.range (j + 1), (|C k| + |C' k|)
  refine ⟨|G| + S * R, fun T t i x => ?_⟩
  set b := e.iteratedDeriv w (η i) x
  have hb : ‖b‖ ≤ |G| := (hG i x).trans (le_abs_self G)
  have hcd : ∀ {F : ℝ → Form M}, IsSmoothPath F → ∀ c : ℝ,
      ContDiff ℝ ∞ fun s => e.iteratedDeriv w (F (s + c) i) x := fun hF c =>
    (contDiff_time (contMDiff_iteratedDeriv_family e (hF i) w) x).comp
      (contDiff_id.add contDiff_const)
  have hk : ∀ {F : ℝ → Form M} {D : ℕ → ℝ}, IsSmoothPath F →
      (∀ k t i x, ‖e.iteratedDeriv w (formVelocity^[k] F t i) x‖ ≤ D k) → ∀ c : ℝ, ∀ k,
      ‖_root_.iteratedDeriv k (fun s => e.iteratedDeriv w (F (s + c) i) x - b) t‖ ≤
        |D k| + |G| := fun {F D} hF hD c k => by
    rw [show (fun s => e.iteratedDeriv w (F (s + c) i) x - b) =
        (fun s => e.iteratedDeriv w (F (s + c) i) x) - fun _ => b from rfl,
      _root_.iteratedDeriv_sub ((hcd hF c).of_le (by exact_mod_cast le_top)).contDiffAt
        contDiffAt_const,
      iteratedDeriv_comp_add_const (f := fun s => e.iteratedDeriv w (F s i) x),
      iteratedDeriv_const]
    dsimp only
    rw [iteratedDeriv_slice_eq hF]
    refine (norm_sub_le _ _).trans (add_le_add ((hD k _ i x).trans (le_abs_self _)) ?_)
    split_ifs
    · exact hb
    · simp
  rw [← iteratedDeriv_slice_eq (isSmoothPath_preglue hη hL.2.1 hL'.2.1 T),
    show (fun s => e.iteratedDeriv w (preglue η L L' T s i) x) = _ from funext fun s =>
      iteratedDeriv_preglue hη hL.2.1 hL'.2.1 T s w i x]
  have h := hsplit b (u := fun s => e.iteratedDeriv w (L (s + T) i) x - b)
    (u' := fun s => e.iteratedDeriv w (L' (s - T) i) x - b) ((hcd hL.2.1 T).sub contDiff_const)
    (by simpa only [← sub_eq_add_neg] using (hcd hL'.2.1 (-T)).sub contDiff_const) t R
    fun k hkj => by
      have hle := Finset.single_le_sum (f := fun k => |C k| + |C' k|)
        (fun k _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hkj))
      refine ⟨(hk hL.2.1 hC T k).trans (by simp only [R]; linarith [abs_nonneg (C' k)]), ?_⟩
      have h' := hk hL'.2.1 hC' (-T) k
      simp only [← sub_eq_add_neg] at h'
      exact h'.trans (by simp only [R]; linarith [abs_nonneg (C k)])
  refine (norm_le_norm_add_norm_sub' _ (_root_.iteratedDeriv j (fun _ : ℝ => b) t)).trans
    (add_le_add ?_ h)
  rw [iteratedDeriv_const]
  split_ifs
  · exact hb
  · simp

omit [CompactSpace M] in
/-- **The velocity of a long spliced path decays about the two centres.** -/
theorem exists_velocity_preglue_le (hL : IsEndPath e α η L)
    (hL' : IsEndPath e η γ L') : ∃ δ > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ T, 1 ≤ T → ∀ t i x,
      ‖formVelocity (fun s => preglue η L L' T s) t i x‖ ≤
        K * (Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|)) := by
  obtain ⟨d₁, hd₁, K₁, hK₁, hv₁⟩ := exists_norm_velocity_isEndPath_le hL
  obtain ⟨d₂, hd₂, K₂, hK₂, hv₂⟩ := exists_norm_velocity_isEndPath_le hL'
  obtain ⟨d₃, hd₃, hr⟩ := hL.2.2.2
  obtain ⟨d₄, hd₄, hl⟩ := hL'.2.2.1
  obtain ⟨C₃, hC₃⟩ := hr 0 []
  obtain ⟨C₄, hC₄⟩ := hl 0 []
  obtain ⟨S, hS, hsplit⟩ := exists_norm_iteratedDeriv_spliced_sub_le 1
  set δ := min (min d₁ d₂) (min d₃ d₄)
  have hd : δ ≤ d₁ ∧ δ ≤ d₂ ∧ δ ≤ d₃ ∧ δ ≤ d₄ :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  set Q := K₁ + K₂ + |C₃| + |C₄|
  refine ⟨δ, lt_min (lt_min hd₁ hd₂) (lt_min hd₃ hd₄), Q + S * Q, by positivity,
    fun T hT t i x => ?_⟩
  set a := Real.exp (-δ * |t + T|)
  set c := Real.exp (-δ * |t - T|)
  have hmono : ∀ {k D r : ℝ}, δ ≤ k → D ≤ Q → D * Real.exp (-k * |r|) ≤
      Q * Real.exp (-δ * |r|) := fun hk hD =>
    mul_le_mul hD (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hk) (abs_nonneg _)))
      (Real.exp_pos _).le (by positivity)
  have hQ : K₁ ≤ Q ∧ K₂ ≤ Q ∧ C₃ ≤ Q ∧ C₄ ≤ Q := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Q] <;>
      linarith [le_abs_self C₃, le_abs_self C₄, abs_nonneg C₃, abs_nonneg C₄]
  have ha : Q * a ≤ (Q + S * Q) * (a + c) :=
    mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right
      (Real.exp_pos _).le) (Real.exp_pos _).le (by positivity)
  have hc : Q * c ≤ (Q + S * Q) * (a + c) :=
    mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left
      (Real.exp_pos _).le) (Real.exp_pos _).le (by positivity)
  show ‖deriv (fun s => preglue η L L' T s i x) t‖ ≤ _
  rcases lt_or_ge t (-1) with ht | ht
  · rw [Filter.EventuallyEq.deriv_eq (f := fun s => L (s + T) i x)
      ((eventually_lt_nhds ht).mono fun s hs => congrFun (congrFun
        (preglue_of_le η L L' T hs.le) i) x), deriv_comp_add_const (fun s => L s i x)]
    exact ((hv₁ _ i x).trans (hmono hd.1 hQ.1)).trans ha
  rcases lt_or_ge 1 t with ht' | ht'
  · rw [Filter.EventuallyEq.deriv_eq (f := fun s => L' (s - T) i x)
      ((eventually_gt_nhds ht').mono fun s hs => congrFun (congrFun
        (preglue_of_ge η L L' T hs.le) i) x), deriv_comp_sub_const (fun s => L' s i x)]
    exact ((hv₂ _ i x).trans (hmono hd.2.1 hQ.2.1)).trans hc
  have h := hsplit (η i x) (u := fun s => L (s + T) i x - η i x)
    (u' := fun s => L' (s - T) i x - η i x)
    (((contDiff_time (hL.2.1 i) x).comp (contDiff_id.add contDiff_const)).sub contDiff_const)
    (((contDiff_time (hL'.2.1 i) x).comp (contDiff_id.sub contDiff_const)).sub contDiff_const)
    t (Q * (a + c)) fun k hk => by
      have h3 := (hC₃ (t + T) (mem_Ici.2 (by linarith)) x).2 i
      have h4 := (hC₄ (t - T) (mem_Iic.2 (by linarith)) x).2 i
      rw [Function.iterate_zero] at h3 h4
      have hQa : Q * a ≤ Q * (a + c) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)
      have hQc : Q * c ≤ Q * (a + c) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.exp_pos _).le) (by positivity)
      match k, hk with
      | 0, _ =>
        simp only [iteratedDeriv_zero]
        exact ⟨(h3.trans (hmono hd.2.2.1 hQ.2.2.1)).trans hQa,
          (h4.trans (hmono hd.2.2.2 hQ.2.2.2)).trans hQc⟩
      | 1, _ =>
        simp only [iteratedDeriv_one, deriv_sub_const, deriv_comp_add_const (fun s => L s i x),
          deriv_comp_sub_const (fun s => L' s i x)]
        exact ⟨((hv₁ _ i x).trans (hmono hd.1 hQ.1)).trans hQa,
          ((hv₂ _ i x).trans (hmono hd.2.1 hQ.2.1)).trans hQc⟩
  simp only [iteratedDeriv_one, deriv_const, sub_zero] at h
  refine (le_of_eq_of_le ?_ h).trans ?_
  · simp [preglue]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- Bounds of all derivatives of the components pass to the fixed components along a path of
frames which is constant outside an interval. -/
theorem exists_jet_bound_fixedComponents {e' : OrientedFrame o} {F : ℝ → OrientedFrame o}
    (hF : IsSmoothFramePath e F) {R₀ : ℝ} (hFl : ∀ t < -R₀, F t = e) (hFr : ∀ t > R₀, F t = e')
    (U : ℕ → List (Fin 3) → ℝ) (j : ℕ) (w : List (Fin 3)) :
    ∃ C : ℝ, ∀ A : ℝ → Form M, IsSmoothPath A →
      (∀ k v t i x, ‖e.iteratedDeriv v (formVelocity^[k] A t i) x‖ ≤ U k v) →
      ∀ t i x, ‖e.iteratedDeriv w (formVelocity^[j] (fixedComponents e F A) t i) x‖ ≤ C := by
  have hT : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => symmMatrix e F p.1.2 p.2 a b := fun a b =>
    (hF.smooth_symm a b).comp (f := fun p : (ℝ × ℝ) × M => (p.1.2, p.2))
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨Km, hKm, hKm'⟩ := exists_norm_iteratedDeriv_velocity_matForm_le e
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_Icc (a := -R₀ - 1) (b := R₀ + 1)) w.length j
    (fun _ => symmMatrix e F) hT
  obtain ⟨Kl, hKl, hKl'⟩ :=
    exists_norm_iteratedDeriv_matForm_le e e (contMDiff_transition e e) w.length
  obtain ⟨Kr, hKr, hKr'⟩ :=
    exists_norm_iteratedDeriv_matForm_le e e (contMDiff_transition e' e) w.length
  set W := fun k => ∑ v ∈ (List.finite_length_le (Fin 3) w.length).toFinset, |U k v|
  have hW : ∀ k, 0 ≤ W k := fun k => Finset.sum_nonneg fun v _ => abs_nonneg _
  set R := ∑ k ∈ Finset.range (j + 1), W k
  refine ⟨(Km + Kl + Kr) * R, fun A hA hU t i x => ?_⟩
  have hR : ∀ k ≤ j, ∀ v : List (Fin 3), v.length ≤ w.length → ∀ s a y,
      ‖e.iteratedDeriv v (formVelocity^[k] A s a) y‖ ≤ R := fun k hk v hv s a y =>
    ((hU k v s a y).trans (le_sum_of_length_le (U k) hv)).trans
      (Finset.single_le_sum (f := W) (fun k _ => hW k) (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun k _ => hW k
  have hout : ∀ (f : OrientedFrame o) (K : ℝ), (∀ᶠ r in 𝓝 t, F r = f) →
      (∀ b : Form M, (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b k)) → ∀ (y : M) (R : ℝ),
        (∀ v : List (Fin 3), v.length ≤ w.length → ∀ k, ‖e.iteratedDeriv v (b k) y‖ ≤ R) →
          ∀ u : List (Fin 3), u.length ≤ w.length → ∀ a,
            ‖e.iteratedDeriv u (matForm (f.transition e) b a) y‖ ≤ K * R) →
      K ≤ Km + Kl + Kr →
      ‖e.iteratedDeriv w (formVelocity^[j] (fixedComponents e F A) t i) x‖ ≤
        (Km + Kl + Kr) * R := by
    intro f K hev hK hKle
    rw [(eventually_formVelocity_iterate_eq (A := fun r => matForm (f.transition e) (A r))
      (hev.mono fun r hr => by rw [fixedComponents, symmMatrix, hr]) j).self_of_nhds,
      formVelocity_iterate_matForm _ hA]
    exact (hK _ (fun k => contMDiff_slice (isSmoothPath_formVelocity_iterate hA j k) t) x R
      (fun v hv k => hR j le_rfl v hv t k x) w le_rfl i).trans
        (mul_le_mul_of_nonneg_right hKle hR0)
  rcases lt_or_ge t (-R₀ - 1) with ht | ht
  · exact hout e Kl ((eventually_lt_nhds (show t < -R₀ by linarith)).mono hFl) hKl'
      (by linarith)
  rcases le_or_gt t (R₀ + 1) with ht' | ht'
  · exact (hKm' 0 rfl A hA t ⟨ht, ht'⟩ R (fun k hk v hv a y => hR k hk v hv t a y) w le_rfl
      i x).trans (mul_le_mul_of_nonneg_right (by linarith) hR0)
  · exact hout e' Kr ((eventually_gt_nhds (show R₀ < t by linarith)).mono hFr) hKr'
      (by linarith)

end Paths

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} [Finite (CriticalClass P π)]
  [Finite (CriticalClass P' π')]
  (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
    ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ * ∫ x,
      pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
  (hgap' : ∀ γ ∈ criticalSet P' π', ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
    ∫ x, pairInner u u x ∂Manifold.frameVolume e'.toFun ≤ C₀ * ∫ x,
      pairInner (hessian P' π' γ u) (hessian P' π' γ u) x ∂Manifold.frameVolume e'.toFun)
  (H : Homotopy P π P' π') {α η β γ : Form M} {L L' : ℝ → Form M} {B : ℕ → ℝ → Form M}
  {γB : ℕ → Form M} {S : ℕ → ℝ} {σ : ℝ}

include hgap hgap'

/-- **The velocity of solutions near spliced paths decays about the two centres**, the trajectory
being before (`σ = 1`) or after (`σ = -1`) the solution. -/
theorem exists_velocity_decay_near_preglue (hα : IsConnection α) (hβ : IsConnection β)
    (hη : IsConnection η) (hγ : IsConnection γ) (hL : IsEndPath e β η L)
    (hL' : IsEndPath e η γ L') (hγB : ∀ n, IsConnection (γB n))
    (hB : ∀ n, H.IsFlowLine α (γB n) (B n)) (hS : Tendsto S atTop atTop)
    (hσ : σ = 1 ∨ σ = -1)
    (hclose : ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x - e.iteratedDeriv w
        (formVelocity^[j] (fun s => preglue η L L' (S n) (s + σ * S n)) t i) x‖ ≤ ε) :
    ∃ δ > 0, ∃ (K : ℝ) (C : ℕ → List (Fin 3) → ℝ), ∀ᶠ n in atTop, ∀ t i x,
      ‖formVelocity (fixedComponents e H.frame (B n)) t i x‖ ≤
        K * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + 2 * σ * S n|)) ∧
      ∀ j w, ‖e.iteratedDeriv w (formVelocity^[j + 1] (B n) t i) x‖ ≤
        C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + 2 * σ * S n|)) := by
  have hF : IsSmoothFramePath e H.frame := isSmoothFramePath_homotopy H
  have hFl : ∀ t < -(1 : ℝ), H.frame t = e := fun t ht => H.frame_left t (by linarith)
  have hFr : ∀ t > (1 : ℝ), H.frame t = e' := fun t ht => H.frame_right t ht.le
  -- the derivatives are bounded
  have hraw : ∀ j w, ∃ U : ℝ, ∀ n t i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x‖ ≤ U := fun j w => by
    obtain ⟨G, hG⟩ := exists_jet_bound_preglue hβ hη hγ hL hL' j w
    choose D hD using fun n => exists_jet_bound_isEndPath (e := e)
      (⟨(hB n).1, (hB n).2.1, (hB n).2.2.2.1, (hB n).2.2.2.2⟩ : IsEndPath e α (γB n) (B n))
      hα (hγB n) j w
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hclose j w 1 one_pos)
    refine ⟨|G| + 1 + ∑ n ∈ Finset.range N, |D n|, fun n t i x => ?_⟩
    have hsum : 0 ≤ ∑ n ∈ Finset.range N, |D n| := Finset.sum_nonneg fun n _ => abs_nonneg _
    rcases lt_or_ge n N with hn | hn
    · linarith [(hD n t i x).trans (le_abs_self _), abs_nonneg G,
        Finset.single_le_sum (f := fun n => |D n|) (fun n _ => abs_nonneg _)
          (Finset.mem_range.2 hn)]
    · have h1 := hN n hn t i x
      have h2 := hG (S n) (t + σ * S n) i x
      rw [iterate_formVelocity_comp_add (fun s => preglue η L L' (S n) s)] at h1
      linarith [norm_le_norm_add_norm_sub' (e.iteratedDeriv w (formVelocity^[j] (B n) t i) x)
        (e.iteratedDeriv w (formVelocity^[j] (fun s => preglue η L L' (S n) s)
          (t + σ * S n) i) x), le_abs_self G]
  choose U hU using hraw
  choose B' hB' using exists_jet_bound_fixedComponents hF hFl hFr U
  have hwin : ∀ n t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
      (formVelocity^[k] (fun r => gaugeTransform e h (fixedComponents e H.frame (B n) r)) s i) x‖ ≤
        B' k u := fun n t => ⟨fun _ => 1, ⟨contMDiff_const, fun _ => norm_one⟩,
    fun s _ k u i x => by
      simpa only [gaugeTransform_const_one] using
        hB' k u (B n) (hB n).2.1 (fun k v t i x => hU k v n t i x) s i x⟩
  -- and the velocity is small outside windows about the centres
  obtain ⟨δ, hδ, ε, hε, hK⟩ := exists_velocity_le_of_slow_outside hgap hgap' hF hFl hFr B'
  obtain ⟨d, hd, Kp, hKp, hvel⟩ := exists_velocity_preglue_le hL hL'
  obtain ⟨R, hR, hR2⟩ := (((Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hd))).eventually
      (eventually_le_nhds (show (0 : ℝ) < ε / (4 * (Kp + 1)) by positivity))).and
        (eventually_ge_atTop (2 : ℝ))).exists
  simp only [Function.comp_apply, id_eq] at hR
  obtain ⟨K, hK⟩ := hK R
  obtain ⟨C, hC⟩ := exists_jets_decay_of_fixedComponents hF hFl hFr hα B' hδ |K|
  refine ⟨δ / 12, by positivity, |K|, C, ?_⟩
  filter_upwards [hclose 1 [] (ε / 2) (half_pos hε), hS.eventually_ge_atTop 1] with n hn hSn
  have hcentres : ∀ (d t : ℝ), Real.exp (-d * |t + σ * S n + S n|) +
      Real.exp (-d * |t + σ * S n - S n|) =
      Real.exp (-d * |t|) + Real.exp (-d * |t + 2 * σ * S n|) := fun d t => by
    rcases hσ with rfl | rfl <;> ring_nf
  have hsmall : ∀ t, R ≤ |t| → R ≤ |t + 2 * σ * S n| → ∀ i x,
      ‖formVelocity (B n) t i x‖ ≤ ε := fun t ht htc i x => by
    have h1 : ‖formVelocity (B n) t i x -
        formVelocity (fun s => preglue η L L' (S n) (s + σ * S n)) t i x‖ ≤ ε / 2 := hn t i x
    have h2 := hvel (S n) hSn (t + σ * S n) i x
    rw [hcentres] at h2
    have h3 : formVelocity (fun s => preglue η L L' (S n) (s + σ * S n)) t i x =
        formVelocity (fun s => preglue η L L' (S n) s) (t + σ * S n) i x :=
      congrFun (congrFun (congrFun
        (iterate_formVelocity_comp_add (fun s => preglue η L L' (S n) s) (σ * S n) 1) t) i) x
    have hexp : ∀ r : ℝ, R ≤ |r| → Real.exp (-d * |r|) ≤ ε / (4 * (Kp + 1)) := fun r hr =>
      le_trans (Real.exp_le_exp.2 (by nlinarith)) hR
    have h4 : Kp * (Real.exp (-d * |t|) + Real.exp (-d * |t + 2 * σ * S n|)) ≤ ε / 2 := by
      refine (mul_le_mul (le_add_of_nonneg_right zero_le_one : Kp ≤ Kp + 1)
        (add_le_add (hexp t ht) (hexp _ htc)) (by positivity) (by linarith)).trans_eq ?_
      field_simp
      ring
    linarith [norm_le_norm_add_norm_sub' (formVelocity (B n) t i x)
      (formVelocity (fun s => preglue η L L' (S n) (s + σ * S n)) t i x),
      h3 ▸ h2.trans h4]
  have hout := continuation_flow_outside H (hB n)
  have hneg : ∀ t, t - -(2 * σ * S n) = t + 2 * σ * S n := fun t => sub_neg_eq_add t _
  have hv : ∀ t i x, ‖formVelocity (fixedComponents e H.frame (B n)) t i x‖ ≤
      |K| * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + 2 * σ * S n|)) := fun t i x => by
    refine le_trans ((hK (B n) α (γB n) (isEndedSolution_of_isFlowLine H (hB n) (hγB n)) (hwin n)
      (-(2 * σ * S n)) (fun s hs hsc j y => ?_) (fun s hs hsc j y => ?_) t i x).trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))
      (le_of_eq (by rw [hneg, add_comm]))
    · rw [← hout.1 s (by linarith)]
      exact hsmall s (le_trans (by linarith) (neg_le_abs s)) (hneg s ▸ hsc) j y
    · rw [← hout.2 s (by linarith)]
      exact hsmall s (le_trans hs (le_abs_self s)) (hneg s ▸ hsc) j y
  have hj : ∀ j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (B n) t i) x‖ ≤
      C j w * (Real.exp (-(δ / 12) * |t|) + Real.exp (-(δ / 12) * |t + 2 * σ * S n|)) := by
    intro j w t i x
    rcases hσ with rfl | rfl
    · have h := hC (B n) (hB n).2.1 (hB n).1 (hB n).2.2.2.1 (hwin n) (-(2 * 1 * S n)) 0
        (by linarith) (Or.inr rfl) (fun s a y => (hv s a y).trans_eq (by
          rw [hneg, sub_zero, add_comm])) j w t i x
      rw [hneg, sub_zero] at h
      exact h.trans_eq (by rw [add_comm (Real.exp _)])
    · have h := hC (B n) (hB n).2.1 (hB n).1 (hB n).2.2.2.1 (hwin n) 0 (-(2 * -1 * S n))
        (by linarith) (Or.inl rfl) (fun s a y => (hv s a y).trans_eq (by
          rw [hneg, sub_zero])) j w t i x
      rwa [hneg, sub_zero] at h
  exact fun t i x => ⟨(hv t i x).trans (mul_le_mul_of_nonneg_left (add_le_add
    (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t]))
    (Real.exp_le_exp.2 (by nlinarith [abs_nonneg (t + 2 * σ * S n)]))) (abs_nonneg K)),
    fun j w => hj j w t i x⟩

/-- **The rate of uniqueness near spliced paths**: the velocity of the frames, the velocities in
the moving and in the fixed components and the curvature and gradient term lie below continuous
rates whose primitives take values in one interval. -/
theorem exists_velocity_primitive_near_preglue (hα : IsConnection α) (hβ : IsConnection β)
    (hη : IsConnection η) (hγ : IsConnection γ) (hL : IsEndPath e β η L)
    (hL' : IsEndPath e η γ L') (hγB : ∀ n, IsConnection (γB n))
    (hB : ∀ n, H.IsFlowLine α (γB n) (B n)) (hS : Tendsto S atTop atTop)
    (hσ : σ = 1 ∨ σ = -1)
    (hclose : ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x - e.iteratedDeriv w
        (formVelocity^[j] (fun s => preglue η L L' (S n) (s + σ * S n)) t i) x‖ ≤ ε) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∃ ν N : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt N (ν t) t) ∧ (∀ t, N t ∈ Icc 0 K) ∧
      (∀ t x i j, |pathVelocity e H.frame t x i j| ≤ ν t) ∧ ∀ t i x,
        ‖moverForm e H.frame H.baseGradient t (B n t) i x‖ ≤ ν t ∧
        ‖formVelocity (B n) t i x‖ ≤ ν t ∧
        ‖formVelocity (fixedComponents e H.frame (B n)) t i x‖ ≤ ν t := by
  obtain ⟨δ, hδ, K, C, h⟩ :=
    exists_velocity_decay_near_preglue hgap hgap' H hα hβ hη hγ hL hL' hγB hB hS hσ hclose
  obtain ⟨G, hG⟩ := exists_jet_bound_preglue hβ hη hγ hL hL' 0 []
  -- the frames move on a bounded interval at a bounded speed
  choose V hV using fun p : Fin 3 × Fin 3 => ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (Cylinder.isSmoothFamily_frameVelocity H p.1 p.2).continuous.continuousOn
  set V₀ := ∑ p, |V p|
  have hV₀ : 0 ≤ V₀ := Finset.sum_nonneg fun p _ => abs_nonneg _
  have hV' : ∀ t x i j, t ∈ Icc (0 : ℝ) 1 → |pathVelocity e H.frame t x i j| ≤ V₀ :=
    fun t x i j ht => ((hV (i, j) (t, x) ⟨ht, mem_univ x⟩).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun p => |V p|) (fun p _ => abs_nonneg _)
        (Finset.mem_univ (i, j)))
  have hout : ∀ t, t ∉ Icc (0 : ℝ) 1 → pathVelocity e H.frame t = fun _ => 0 := fun t ht =>
    frameVelocity_eq_zero_of_notMem H ht
  set R := |G| + 1
  set Q := max |K| |C 0 []|
  set Q' := Q + (V₀ + 3 * V₀ * R) * Real.exp δ
  have hQ : 0 ≤ Q := (abs_nonneg K).trans (le_max_left _ _)
  have hVR : 0 ≤ V₀ + 3 * V₀ * R := by positivity
  obtain ⟨Kν, hν⟩ := exists_primitive_bound_two_centres hδ (show 0 ≤ Q' by positivity)
  refine ⟨Kν, (h.and (hclose 0 [] 1 one_pos)).mono fun n ⟨hn, hn0⟩ => ?_⟩
  obtain ⟨ν, N, h1, h2, h3, h4, h5⟩ := hν (2 * σ * S n)
  set E := fun t => Real.exp (-δ * |t|) + Real.exp (-δ * |t + 2 * σ * S n|)
  have hE : ∀ t, 0 ≤ E t := fun t => by positivity
  have hwindow : ∀ t ∈ Icc (0 : ℝ) 1, V₀ + 3 * V₀ * R ≤ (V₀ + 3 * V₀ * R) * Real.exp δ * E t :=
    fun t ht => by
      refine (le_mul_of_one_le_right hVR ?_).trans_eq (mul_assoc _ _ _).symm
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le)
      rw [← Real.exp_add]
      exact Real.one_le_exp (by rw [abs_of_nonneg ht.1]; nlinarith [ht.2])
  have hvel : ∀ t i x, ‖formVelocity (B n) t i x‖ ≤ Q * E t ∧
      ‖formVelocity (fixedComponents e H.frame (B n)) t i x‖ ≤ Q * E t := fun t i x =>
    ⟨((hn t i x).2 0 []).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_max_right _ _)) (hE t)),
    (hn t i x).1.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_max_left |K| _)) (hE t))⟩
  have hrate : ∀ t, Q * E t ≤ ν t := fun t => le_trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hE t)) (h5 t)
  refine ⟨ν, N, h1, h2, h3, h4, fun t x i j => ?_, fun t i x =>
    ⟨?_, (hvel t i x).1.trans (hrate t), (hvel t i x).2.trans (hrate t)⟩⟩
  · by_cases ht : t ∈ Icc (0 : ℝ) 1
    · refine le_trans ?_ (h5 t)
      have h6 := (hV' t x i j ht).trans (le_add_of_nonneg_right (by positivity : 0 ≤ 3 * V₀ * R))
      exact (h6.trans (hwindow t ht)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hQ) (hE t))
    · simp only [hout t ht, Matrix.zero_apply, abs_zero]
      exact h2 t
  · have hmove := congrFun (congrFun (formVelocity_eq (hZ := hB n) (t := t)) i) x
    simp only [Pi.add_apply] at hmove
    have hnorm : ‖moverForm e H.frame H.baseGradient t (B n t) i x‖ ≤
        ‖formVelocity (B n) t i x‖ + ‖matForm (pathVelocity e H.frame t) (B n t) i x‖ := by
      rw [hmove]
      exact norm_le_add_norm_add' _ _
    refine hnorm.trans (le_trans ?_ (h5 t))
    rw [show Q' * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + 2 * σ * S n|)) =
      Q * E t + (V₀ + 3 * V₀ * R) * Real.exp δ * E t by simp only [Q', E]; ring]
    refine add_le_add (hvel t i x).1 ?_
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · refine le_trans ?_ (hwindow t ht)
      refine (norm_sum_le_of_le _ (n := fun _ => V₀ * R) fun b _ => ?_).trans
        (le_of_eq_of_le (by simp; ring) (le_add_of_nonneg_left hV₀))
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (hV' t x i b ht) ?_ (norm_nonneg _) hV₀
      have e1 : ‖B n t b x - preglue η L L' (S n) (t + σ * S n) b x‖ ≤ 1 := hn0 t b x
      have e2 : ‖preglue η L L' (S n) (t + σ * S n) b x‖ ≤ G := hG (S n) (t + σ * S n) b x
      linarith [norm_le_norm_add_norm_sub' (B n t b x)
        (preglue η L L' (S n) (t + σ * S n) b x), le_abs_self G]
    · simp only [hout t ht, matForm_zero]
      simpa using mul_nonneg (mul_nonneg hVR (Real.exp_pos δ).le) (hE t)

end FarTopology.InstantonClosed

end
