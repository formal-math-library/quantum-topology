/-
All derivatives along the frame of a moving solution are bounded up to a time across which it is
glued.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.MovingCrossingLimits
import Canon.InstantonFloer.Closed.Proofs.Trajectory.MovingCrossingRounds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis

/-!
# Jets across a time along moving frames

A solution along a path of frames and gradients with bounded velocity off a time, whose limits
there are carried into each other by a uniform limit of gauge transformations that also glues the
pairings of the velocity, has all derivatives along the frame bounded up to the time.  In the
model of the frame of the time the velocity gains one order at a time on both sides at once, and
the gauge limit then gains approximants of one order more.

## Main results

* `FarTopology.InstantonClosed.exists_formJet_bound_of_movingCrossing`: the bounds in every order.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e f : OrientedFrame o}
  {F : ℝ → OrientedFrame o} (hF : IsSmoothFramePath e F) {R : ℝ} (hR : 0 ≤ R)
  (hFR : ∀ t, F t = F (max (-R) (min R t))) {G G' : ℝ → Form M → Form M}
  {D : ℝ → Form M → Form M → Form M} {K : ℕ → ℝ} (hG : IsGaugeGradientPath e G G' D K)
  {B : ℝ → Form M} {a b t₀ : ℝ} (hc : IsMovingCrossing e F G B a b t₀)
  {g : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]} {η : Fin 3 → M → ℍ[ℝ]} (hg : IsGaugeLimit f g φ η)
  {Gl : PairFields f →L[ℝ] Completion (PairFields f)} (hGl : hg.HasLimitMap Gl)
  (hiso : ∀ z, ‖Gl z‖ = ‖z‖) {ι : Type*} {bas : HilbertBasis ι ℝ (Completion (PairFields f))}
  {ek : ι → PairFields f} {lam : ι → ℝ} (hek : ∀ k, (ek k : Completion (PairFields f)) = bas k)
  (heig : ∀ k, zeroHessian f (ek k) = lam k • ek k)

namespace IsMovingCrossing

include hF hR hFR hG hc hg hGl hiso hek heig

/-- **The data of one gauge limit in an order from one on**: its gluing map is bounded in the order
and its forcing dominated, by approximants of one order more. -/
theorem exists_order_bound_and_force {n : ℕ} (h1 : 1 ≤ n)
    (hn : HasOrderAcross (differenceField f 0 (crossingPath e f F B)) a b t₀ n) {C : ℝ}
    {χ : ℕ → M → ℍ[ℝ]} (hχ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ k)) {w : ℕ → Form M}
    (hw : ∀ k i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w k i))
    (hχn : ∀ k, jetNorm f.toFun (n + 1) (χ k) ≤ C) (hχS : ∀ k x, ‖χ k x‖ ≤ C)
    (hwn : ∀ k, formJet f n (w k) ≤ C) (hwS : ∀ k i x, ‖w k i x‖ ≤ C)
    (hχlim : Tendsto (fun k => meanNorm f.toFun (χ k - g k)) atTop (𝓝 0))
    (hwlim : ∀ i, Tendsto
      (fun k => meanNorm f.toFun (w k i - fun x => star (φ x) * η i x)) atTop (𝓝 0)) :
    (∃ C', ∀ (S : Finset ι) z, ∑ k ∈ S, (lam k ^ n * ⟪bas k, Gl z⟫) ^ 2 ≤
      C' * powerSum (zeroHessian f) n z ^ 2) ∧
    IsForceBounded bas ek lam F Gl (differenceField f 0 (crossingPath e f F B))
      (velocityField f (crossingPath e f F B)) a b t₀ n := by
  rcases h1.eq_or_lt with rfl | h2
  · obtain ⟨C', -, hC'⟩ := hg.exists_sum_sq_one_le hek heig hGl
    exact ⟨⟨C', fun S z => by simpa only [pow_one] using hC' S z⟩,
      isForceBounded_first hF hG hc hR hFR hg hGl hek heig hiso hn hχ hw hχS hχn hwS hwn hχlim
        hwlim⟩
  · obtain ⟨C', hC'⟩ := hg.exists_sum_sq_pow_le hek heig h2 hGl hχ hχn hχlim
    exact ⟨⟨C', fun S z => (hC' S z).1⟩,
      isForceBounded_pow hF hG hc hg hGl hek heig h2 hn hχ hw hχn hwn hχlim hwlim⟩

end IsMovingCrossing

include hF hR hFR hG hc in
/-- **Bounds in every order across a time**: a solution along a path of frames and gradients with
bounded velocity on a punctured interval, whose limits are glued by a uniform limit of gauge
transformations with the pairings of the velocity, has all derivatives along the frame bounded. -/
theorem exists_formJet_bound_of_movingCrossing {β' β : Form M}
    (hlim' : ∀ i, TendstoUniformly (fun t => B t i) (β' i) (𝓝[<] t₀))
    (hlim : ∀ i, TendstoUniformly (fun t => B t i) (β i) (𝓝[>] t₀))
    {φs : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]} (hφs : ∀ k, φs k ∈ gaugeGroup M)
    (hlimφ : TendstoUniformly φs φ atTop)
    (hdφ : ∀ i, TendstoUniformly (fun k => e.deriv i (φs k))
      (fun x => φ x * β' i x - β i x * φ x) atTop)
    (hmode : ∀ ψ, IsConnection ψ →
      (∃ ℓ, Tendsto (fun s => l2Inner e ψ (formVelocity B s)) (𝓝[<] t₀) (𝓝 ℓ) ∧
        Tendsto (fun t => l2Inner e ψ fun i x => star (φ x) * formVelocity B t i x * φ x)
          (𝓝[>] t₀) (𝓝 ℓ)) ∧
      ∃ ℓ, Tendsto (fun t => l2Inner e ψ (formVelocity B t)) (𝓝[>] t₀) (𝓝 ℓ) ∧
        Tendsto (fun s => l2Inner e ψ fun i x => φ x * formVelocity B s i x * star (φ x))
          (𝓝[<] t₀) (𝓝 ℓ))
    {a' b' : ℝ} (ha' : a < a') (hat : a' < t₀) (htb : t₀ < b') (hb' : b' < b) (m : ℕ) :
    ∃ C, ∀ t ∈ Ioo a' b', t ≠ t₀ → formJet e m (B t) ≤ C := by
  set f := F t₀ with hf
  set u := differenceField f 0 (crossingPath e f F B)
  -- the basis and the gluing maps
  obtain ⟨ι, bas, ek, lam, hek, heig, hwin⟩ := Cylinder.exists_eigenBasis
    (solvableOperator_extendedHessianEnd (e := f) isConnection_trivial).toRegularOperator
  have : Countable ι := countable_of_finite_windows hwin
  have hgl := isGaugeLimit_frame f hφs hlimφ hdφ
  obtain ⟨Gl, hGl, hGiso, -⟩ := hgl.exists_sideMap hek heig
  obtain ⟨H, hH, hHiso, -⟩ := hgl.star.exists_sideMap hek heig
  have hone := hasLimitMap_one (e := f)
  have hiso : ∀ z : PairFields f,
      ‖(Completion.toComplL : PairFields f →L[ℝ] _) z‖ = ‖z‖ := fun z => by simp
  obtain ⟨hlimG, hlimH⟩ :=
    hc.exists_pairing_limits f hF hgl hlimφ.tendsto_at hGl hH hek hmode
  have hp := IsMovingCrossing.isFieldPath f hF hG hc
  have hT := hF.isSmoothFamily_transition f
  -- the order one
  have h1 : HasOrderAcross u a b t₀ 1 := by
    have hzero : ∀ {Γ : PairFields f →L[ℝ] Completion (PairFields f)}, (∀ z, ‖Γ z‖ = ‖z‖) →
        ∃ C, ∀ (S : Finset ι) z, ∑ k ∈ S, (lam k ^ 0 * ⟪bas k, Γ z⟫) ^ 2 ≤
          C * powerSum (zeroHessian f) 0 z ^ 2 := fun {Γ} hΓ =>
      ⟨1, fun S z => by simpa [powerSum, hΓ] using sum_sq_coeff_le (b := bas) S (Γ z)⟩
    exact hp.hasOrderAcross_succ hek heig hT hf.symm hc.lt_left hc.lt_right hp.hasOrderAcross_zero
      hGiso hHiso (hzero hGiso) (hzero hHiso)
      (IsMovingCrossing.isForceBounded_zero hF hG hc isGaugeLimit_one hone hek hiso)
      (IsMovingCrossing.isForceBounded_zero hF hG hc hgl hGl hek hGiso)
      (IsMovingCrossing.isForceBounded_zero hF hG hc hgl.star hH hek hHiso) hlimG hlimH
  -- one order more
  have hsucc : ∀ n, 1 ≤ n → HasOrderAcross u a b t₀ n → HasOrderAcross u a b t₀ (n + 1) := by
    intro n hn1 hn
    obtain ⟨C, χ, wl, wr, hχ, hw, hχb, hwb, hχlim, hwlim⟩ := hc.exists_crossingApproximants f
      hlim' hlim hφs hlimφ hdφ hn1
      fun a' b' ha hat htb hb => IsMovingCrossing.exists_formJet_le hF hc hn ha hat htb hb
    obtain ⟨hGn, hfG⟩ := IsMovingCrossing.exists_order_bound_and_force hF hR hFR hG hc hgl hGl
      hGiso hek heig hn1 hn hχ (fun k i => (hw k i).1) (fun k => (hχb k).1) (fun k => (hχb k).2)
      (fun k => (hwb k).1) (fun k i x => ((hwb k).2.2 i x).1) hχlim fun i => (hwlim i).1
    have : StarModule ℝ ℍ[ℝ] :=
      ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
    set T := ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    set C' := (1 + ‖T‖) * |C|
    have hCC : C ≤ C' :=
      (le_abs_self C).trans
        (le_mul_of_one_le_left (abs_nonneg C) (le_add_of_nonneg_right (norm_nonneg T)))
    have hstar : Tendsto (fun k => meanNorm f.toFun
        ((fun x => T (χ k x)) - fun x => star (φs k x))) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => ENNReal.toReal_nonneg) (fun k => ?_) hχlim
      exact (meanNorm_le_mul f.isFrame ((hχ k).continuous.sub (hφs k).1.continuous) zero_le_one
        fun x => by simp [T, ← star_sub]).trans_eq (one_mul _)
    obtain ⟨hHn, hfH⟩ := IsMovingCrossing.exists_order_bound_and_force hF hR hFR hG hc hgl.star hH
      hHiso hek heig hn1 hn (C := C') (χ := fun k x => T (χ k x)) (fun k => T.contMDiff.comp (hχ k))
      (fun k i => (hw k i).2)
      (fun k => (jetNorm_clm_le f.isFrame T (n + 1) (hχ k)).trans (mul_le_mul
        (le_add_of_nonneg_left zero_le_one) ((hχb k).1.trans (le_abs_self C))
          (jetNorm_nonneg _ _) (by positivity)))
      (fun k x => by
        simpa [T] using ((hχb k).2 x).trans hCC)
      (fun k => (hwb k).2.1.trans hCC) (fun k i x => ((hwb k).2.2 i x).2.trans hCC) hstar
      fun i => (hwlim i).2
    set N := jetNorm f.toFun (n + 1) (fun _ : M => (1 : ℍ[ℝ])) + formJet f n (0 : Form M) + 1
    have hN : 0 ≤ jetNorm f.toFun (n + 1) (fun _ : M => (1 : ℍ[ℝ])) ∧
        0 ≤ formJet f n (0 : Form M) :=
      ⟨jetNorm_nonneg _ _, formJet_nonneg _ _⟩
    obtain ⟨-, hfid⟩ := IsMovingCrossing.exists_order_bound_and_force hF hR hFR hG hc
      isGaugeLimit_one hone hiso hek heig hn1 hn (C := N) (χ := fun _ _ => (1 : ℍ[ℝ]))
      (fun _ => contMDiff_const) (w := fun _ => 0) (fun _ _ => contMDiff_const)
      (fun _ => by simp only [N]; linarith) (fun _ _ => by simp only [N, norm_one]; linarith)
      (fun _ => by simp only [N]; linarith)
      (fun _ _ _ => by simp only [N, Pi.zero_apply, norm_zero]; linarith)
      (by simp [meanNorm]) fun i => by simp [meanNorm, Pi.zero_def]
    exact hp.hasOrderAcross_succ hek heig hT hf.symm hc.lt_left hc.lt_right hn hGiso hHiso hGn hHn
      hfid hfG hfH hlimG hlimH
  have hall : ∀ n, HasOrderAcross u a b t₀ (n + 1) := fun n => by
    induction n with
    | zero => exact h1
    | succ n ih => exact hsucc (n + 1) (Nat.le_add_left 1 n) ih
  obtain ⟨C, hC⟩ := IsMovingCrossing.exists_formJet_le hF hc (hall m) ha' hat htb hb'
  exact ⟨C, fun t ht hne => (formJet_mono m.le_succ _).trans (hC t ⟨ht, hne⟩)⟩

end FarTopology.InstantonClosed
