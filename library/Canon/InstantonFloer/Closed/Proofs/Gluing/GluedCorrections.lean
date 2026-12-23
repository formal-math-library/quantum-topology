/-
The corrections of glued solutions as decaying sections solving the equation near the spliced path.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameOrders
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedRegular
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFieldSmooth
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingRays
import Canon.InstantonFloer.Closed.Proofs.Gluing.SectionEquation
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedOrders
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedPaths

/-!
# The corrections of glued solutions

In an order of the scale let the fields of a path with ends plus a weighted path solve the equation
of the field `Φ` of frames which rest at both ends and of gradients, with the gauge fixing at the
path, and let the path solve the equation outside a bounded interval.  Then the weighted path is
that of the fields of a decaying section, which solves the equation near the path.  The frames of
interpolating data are such frames and spliced paths such paths, so the corrections of glued
solutions are sections as the half-line of points needs.

## Main results

* `FarTopology.InstantonClosed.exists_correctionSection`: the section of one weighted path.
* `FarTopology.InstantonClosed.exists_correctionSections_after`: along a solution and a trajectory.
* `FarTopology.InstantonClosed.exists_correctionSections_before`: along a trajectory and a
  solution.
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
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A field less its form part has no form part. -/
theorem formPart_sub_formPart (y : PairFields e) : formPart (formPart y - y) = 0 :=
  toPair_injective <| by rw [map_sub, map_sub, toPair_formPart, toPair_formPart, sub_self, map_zero]

section Frames

variable {F : ℝ → OrientedFrame o}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {G : ℝ → Form M → Form M} (hG : ∀ t b, IsConnection b → IsConnection (G t b)) {R : ℝ}
  (hl : ∀ t, t ≤ -R → F t = e) (hr : ∀ t, R ≤ t → F t = e')
  {Φ : ℕ → ℝ × Completion (PairFields e) → Completion (PairFields e)}
  {Λ : ℕ → ℝ → Completion (PairFields e) →L[ℝ]
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  (hΦc : ∀ k, 2 ≤ k → ContDiff ℝ ∞ (Φ k))
  (hΦb : ∀ k, 2 ≤ k → ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Completion (PairFields e), ‖z.2‖ ≤ r →
    ‖iteratedFDeriv ℝ l (Φ k) z‖ ≤ C)
  (hΦ : ∀ k, 2 ≤ k → ∀ t u,
    Φ k (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed k u) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
        (movingTerm e F hF hG t u))
  (hΦR : ∀ k, 2 ≤ k → ∀ t x,
    (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion (Φ (k + 1) (t, x)) =
      Φ k (t, (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion x))
  (hΛs : ∀ k, 2 ≤ k → ∀ j, IsBddSmooth j (Λ k))
  (hΛ : ∀ k, 2 ≤ k → ∀ t u v,
    Λ k t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k u)
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k v) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
          (bracketMap u v - formPart (bracketMap u v))))
  (hΛR : ∀ k, 2 ≤ k → ∀ t x y,
    (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion (Λ (k + 1) t x y) =
      Λ k t ((solvableOperator_extendedHessianEnd isConnection_trivial).inclusion x)
        ((solvableOperator_extendedHessianEnd isConnection_trivial).inclusion y))

include hl hr hΦc hΦb hΦ hΦR hΛs hΛR in
/-- **The fields of one weighted path**: they are the fields of a decaying section. -/
theorem exists_correctionFields {α γ : Form M} {A : ℝ → Form M} (h : IsEndPath e α γ A)
    (hα : IsConnection α) (hγ : IsConnection γ) {r : ℝ}
    (heq : ∀ t, r ≤ |t| → ∀ a x,
      deriv (fun s => A s a x) t = pathField e F G t (A t) a x)
    {n : ℕ} (hn : 3 ≤ n) {φ d : ℝ → ℝ} {δ c : ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t)
    (hd : ∀ j, IsBddSmooth j d) (hδ : 0 < δ) (hφδ : ∀ t, δ * |t| - c ≤ φ t)
    {u₀ : ℝ →ᵇ Completion (PairFields e)} {Pn gn v : ℝ → Completion (PairFields e)}
    (hPn : ∀ t, Pn t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (frameFields e (F t) (formField (F t) (A t) (h.1 t))))
    (hgn : ∀ t, gn t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (formPart (frameHessian e (F t)
          (frameFields e (F t) (formField (F t) (A t) (h.1 t)))) -
        frameHessian e (F t)
          (frameFields e (F t) (formField (F t) (A t) (h.1 t)))))
    (hu₀ : ∀ t, u₀ t = Pn t + v t) (hv : ∃ C, ∀ t, Real.exp (φ t) * ‖v t‖ ≤ C)
    (hw : IsWeakPath toCompletion (movingOrderHessian e F n) 0
      (fun t => gn t - -Φ n (t, Pn t + v t) - -Λ n t (Pn t) (v t)) fun t => Pn t + v t) :
    ∃ p : ℝ → PairFields e, (fun t => toPair (p t)) ∈ sections e ∧
      ∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n (p t) = v t := by
  obtain ⟨k₀, rfl⟩ : ∃ k₀, n = k₀ + 1 := ⟨n - 1, by omega⟩
  have hk₀ : 2 ≤ k₀ := by omega
  have hFc : ∀ t, F t = F (max (-R) (min R t)) := fun t => by
    rcases le_total t (-R) with h | h
    · rw [hl t h, hl _ (max_le le_rfl ((min_le_right _ _).trans h))]
    rcases le_total R t with h1 | h1
    · rw [hr t h1, hr _ (le_max_of_le_right (le_min le_rfl h1))]
    · rw [min_eq_right h1, max_eq_right h]
  obtain ⟨As, hAs, hAsb, -⟩ := exists_orderPaths (e := e) F hF hFc
  obtain ⟨g, P₀, hP₀, hg, hP₀b, hgb, hP₀R, hgR, hsol⟩ :=
    exists_endPathOrders_frames hF hl hr hG h hα hγ hAs hAsb
  have hk2 : ∀ {k}, k₀ ≤ k → 2 ≤ k := fun hk => hk₀.trans hk
  -- the residual of the path
  obtain ⟨a, hPd, ha⟩ := exists_residual (k₀ := k₀) (G := fun k => -Φ k) (r := r) hφ hd
    (fun k _ => hAsb k) (fun k hk => hgb k (hk2 hk)) (fun k hk => (hΦc k (hk2 hk)).neg)
    (fun k hk l R => by
      simpa only [iteratedFDeriv_neg, Pi.neg_apply, norm_neg] using hΦb k (hk2 hk) l R)
    (fun k _ => hP₀b k) fun k hk t ht => hsol k (Φ k) (hΦ k (hk2 hk)) t (heq t ht)
  have hP : ∀ t, P₀ (k₀ + 1) t = Pn t := fun t => (hP₀ _ t).trans (hPn t).symm
  have hgP : ∀ t, g (k₀ + 1) t = gn t := fun t => (hg _ t).trans (hgn t).symm
  have hsub : ∀ t, u₀ t - P₀ (k₀ + 1) t = v t := fun t => by
    rw [hP, hu₀, add_sub_cancel_left]
  -- the fields of the difference
  obtain ⟨p, hp, hps, -⟩ := exists_mem_sections_gluedRegular F hF hFc
    (k₀ := k₀) (by omega) (g := g) (P := P₀) (a := a)
    (G := fun k => -Φ k) (E := fun k t => -Λ k t (P₀ k t)) (u₀ := u₀) hAs hAsb
    (fun k hk => hgb k (hk2 hk)) (fun k _ => hgR k) (fun k hk => (hΦc k (hk2 hk)).neg)
    (fun k hk l R => by
      simpa only [iteratedFDeriv_neg, Pi.neg_apply, norm_neg] using hΦb k (hk2 hk) l R)
    (fun k hk t x => by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hΦR k (hk2 hk)])
    (fun k hk j => ((hΛs k (hk2 hk) j).clmApply (hP₀b k j)).map
      (-ContinuousLinearMap.id ℝ _))
    (fun k hk t x => (map_neg _ _).trans (congrArg Neg.neg
      ((hΛR k (hk2 hk) t _ x).trans (DFunLike.congr_fun (congrArg (Λ k t) (hP₀R k t)) _))))
    (fun k _ => hP₀b k) (fun k _ => hP₀R k) hPd hφ hd ha hδ hφδ
    (by
      rw [show (⇑u₀ : ℝ → Completion (PairFields e)) = fun t => Pn t + v t from funext hu₀]
      refine Eq.mp (congrArg (IsWeakPath _ _ _ · _) (funext fun t => ?_)) hw
      simp only [← hgP, ← hP, add_sub_cancel_left]
      rfl)
    (hv.imp fun C hC t => by rw [hsub]; exact hC t)
  exact ⟨p, hps, fun t => (hp t).trans (hsub t)⟩

include hl hr hΦc hΦb hΦ hΦR hΛs hΛ hΛR in
/-- **The section of one weighted path.**  Where the fields `P` of a path with ends, which solves
the equation outside an interval, plus a path `v` bounded after a growing weight solve the glued
equation in an order from the third, `v` is the path of fields of a decaying section which solves
the equation near the path. -/
theorem exists_correctionSection {α γ : Form M} {A : ℝ → Form M} (h : IsEndPath e α γ A)
    (hα : IsConnection α) (hγ : IsConnection γ) {r : ℝ}
    (heq : ∀ t, r ≤ |t| → ∀ a x,
      deriv (fun s => A s a x) t = pathField e F G t (A t) a x)
    {n : ℕ} (hn : 3 ≤ n) {φ d : ℝ → ℝ} {δ c : ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t)
    (hd : ∀ j, IsBddSmooth j d) (hδ : 0 < δ) (hφδ : ∀ t, δ * |t| - c ≤ φ t)
    {u₀ : ℝ →ᵇ Completion (PairFields e)} {Pn gn v : ℝ → Completion (PairFields e)}
    (hPn : ∀ t, Pn t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (frameFields e (F t) (formField (F t) (A t) (h.1 t))))
    (hgn : ∀ t, gn t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (formPart (frameHessian e (F t)
          (frameFields e (F t) (formField (F t) (A t) (h.1 t)))) -
        frameHessian e (F t)
          (frameFields e (F t) (formField (F t) (A t) (h.1 t)))))
    (hu₀ : ∀ t, u₀ t = Pn t + v t) (hv : ∃ C, ∀ t, Real.exp (φ t) * ‖v t‖ ≤ C)
    (hw : IsWeakPath toCompletion (movingOrderHessian e F n) 0
      (fun t => gn t - -Φ n (t, Pn t + v t) - -Λ n t (Pn t) (v t)) fun t => Pn t + v t) :
    ∃ u : smoothPaths M, (u : PairPath M) ∈ sections e ∧
      (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (pathPairFields e F u t) = v t) ∧
      ∀ t a x, deriv (fun s => A s a x) t - pathField e F G t (A t) a x +
        (pathLinearization e F G A (u : PairPath M) t).2 a x -
          (pathRemainder e F G t (A t) ((u : PairPath M) t)).2 a x = 0 := by
  obtain ⟨p, hps, hpv⟩ := exists_correctionFields hF hG hl hr hΦc hΦb hΦ hΦR hΛs hΛR h hα hγ heq
    hn hφ
    hd hδ hφδ hPn hgn hu₀ hv hw
  have hsum : ∀ t, Pn t + v t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (frameFields e (F t) (formField (F t) (A t) (h.1 t)) + p t) := fun t => by
    rw [map_add, ← hPn, hpv]
  -- its equation
  obtain ⟨u, hus, hup, hueq⟩ := exists_section_equation hF hG (R := R)
    (fun t ht => (hl t ht).trans (hl _ le_rfl).symm)
    (fun t ht => (hr t ht).trans (hr _ le_rfl).symm) h.1 h.2.1 hps
    (f := fun t => gn t - -Φ n (t, Pn t + v t) - -Λ n t (Pn t) (v t))
    (fun t => by
      let X := frameFields e (F t) (formField (F t) (A t) (h.1 t))
      refine ⟨formPart (frameHessian e (F t) X) - frameHessian e (F t) X + mulField _
        (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
          (bracketMap X (p t) - formPart (bracketMap X (p t))), ?_, ?_⟩
      swap
      · rw [hgn, hsum, hΦ _ (by omega), hPn, ← hpv, hΛ _ (by omega), sub_neg_eq_add,
          sub_neg_eq_add, ← map_add, ← map_add, add_right_comm]
      · rw [map_add, formPart_sub_formPart, formPart_mulField_sub_formPart hF t,
          add_zero])
    (by simpa only [hsum] using hw)
  refine ⟨u, hus, fun t => ?_, hueq⟩
  rw [show pathPairFields e F u t = p t from congrFun hup t]
  exact hpv t

end Frames

variable (H : Homotopy P π P' π')
  {Φ : ℕ → ℝ × Completion (PairFields e) → Completion (PairFields e)}
  {Λ : ℕ → ℝ → Completion (PairFields e) →L[ℝ]
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  (hΦc : ∀ k, 2 ≤ k → ContDiff ℝ ∞ (Φ k))
  (hΦb : ∀ k, 2 ≤ k → ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Completion (PairFields e), ‖z.2‖ ≤ r →
    ‖iteratedFDeriv ℝ l (Φ k) z‖ ≤ C)
  (hΦ : ∀ k, 2 ≤ k → ∀ t u,
    Φ k (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed k u) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
        (movingTerm e H.frame H.smooth_frame (fun s _ hb => isConnection_baseGradient H s hb) t u))
  (hΦR : ∀ k, 2 ≤ k → ∀ t x,
    (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion (Φ (k + 1) (t, x)) =
      Φ k (t, (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion x))
  (hΛs : ∀ k, 2 ≤ k → ∀ j, IsBddSmooth j (Λ k))
  (hΛ : ∀ k, 2 ≤ k → ∀ t u v,
    Λ k t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k u)
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k v) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.1 t)
          (bracketMap u v - formPart (bracketMap u v))))
  (hΛR : ∀ k, 2 ≤ k → ∀ t x y,
    (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion (Λ (k + 1) t x y) =
      Λ k t ((solvableOperator_extendedHessianEnd isConnection_trivial).inclusion x)
        ((solvableOperator_extendedHessianEnd isConnection_trivial).inclusion y))

section Spliced

variable {α β γ : Form M} {η : Form M} {L L' : ℝ → Form M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Far enough on both sides a spliced path has the velocity of its pieces. -/
theorem deriv_preglue_comp {T t σ : ℝ} (a : Fin 3) (x : M) :
    (t + σ < -1 → deriv (fun s => preglue η L L' T (s + σ) a x) t =
        deriv (fun s => L s a x) (t + σ + T)) ∧
      (1 < t + σ → deriv (fun s => preglue η L L' T (s + σ) a x) t =
        deriv (fun s => L' s a x) (t + σ - T)) := by
  have hc : ContinuousAt (fun s => s + σ) t := (continuous_add_const σ).continuousAt
  constructor <;> intro h
  · rw [add_assoc t, ← deriv_comp_add_const (f := fun s => L s a x) (σ + T) (x := t)]
    exact EventuallyEq.deriv_eq ((hc.eventually (gt_mem_nhds h)).mono fun s hs => by
      simp [preglue_of_le η L L' T hs.le, add_assoc])
  · rw [add_sub_assoc, ← deriv_comp_add_const (f := fun s => L' s a x) (σ - T) (x := t)]
    exact EventuallyEq.deriv_eq ((hc.eventually (lt_mem_nhds h)).mono fun s hs => by
      simp [preglue_of_ge η L L' T hs.le, add_sub_assoc])

variable (hη : IsConnection η) (hα : IsConnection α) (hγ : IsConnection γ) {n : ℕ} (hn : 3 ≤ n)
  {φ₀ d₀ φ₁ d₁ : ℝ → ℝ} {δ C₀ T₀ : ℝ} (hδ : 0 < δ)
  (hφ₀ : ∀ s, HasDerivAt φ₀ (d₀ s) s ∧ 0 ≤ φ₀ s)
  (hφ₁ : ∀ s, HasDerivAt φ₁ (d₁ s) s ∧ 0 ≤ φ₁ s)
  (hd₀ : ∀ j, IsBddSmooth j d₀) (hd₁ : ∀ j, IsBddSmooth j d₁) (hT₀ : 2 ≤ T₀)
  {w v P₁ : ℝ → ℝ →ᵇ Completion (PairFields e)}

include hΦc hΦb hΦ hΦR hΛs hΛ hΛR hη hα hγ hn hδ hφ₀ hφ₁ hd₀ hd₁ hT₀

/-- **The sections of a solution glued to a trajectory.**  The weighted corrections of the fields
spliced at each length, a solution first, are fields of decaying sections which solve the equation
near the spliced paths. -/
theorem exists_correctionSections_after (hL : H.IsFlowLine α β L)
    (hL' : InstantonFloer.Closed.IsFlowLine P' π' β γ L')
    (h₀ : ∀ s, -δ * s - C₀ ≤ φ₀ s) (h₁ : ∀ s, δ * s - C₀ ≤ φ₁ s)
    (hglue : ∀ T, T₀ ≤ T →
      (∀ s, P₁ T s = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (frameFields e (H.frame s) (formField (H.frame s) (preglue η L L' T (s - T))
          (isConnection_preglue hη hL.1 hL'.1 T _)))) ∧
      (∀ s, v T s = Real.exp (-(φ₀ s + φ₁ (s - 2 * T))) • w T s) ∧
      IsWeakPath toCompletion (movingOrderHessian e H.frame n) 0
        (fun s => preglue 0
            (fun u => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (formPart (frameHessian e (H.frame u)
                  (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL.1 u)))) -
                frameHessian e (H.frame u)
                  (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL.1 u)))))
            (fun u => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (formPart (frameHessian e e' (frameFields e e' (formField e' (L' u) (hL'.1 u)))) -
                frameHessian e e' (frameFields e e' (formField e' (L' u) (hL'.1 u))))) T (s - T) +
          Φ n (s, P₁ T s + v T s) + Λ n s (P₁ T s) (v T s))
        fun s => P₁ T s + v T s) :
    ∃ u : ℝ → smoothPaths M, ∀ T, T₀ ≤ T → (u T : PairPath M) ∈ sections e ∧
      (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H (u T) t) = Real.exp (-(φ₀ t + φ₁ (t - 2 * T))) • w T t) ∧
      ∀ t a x, deriv (fun s => preglue η L L' T (s - T) a x) t -
          pathField e H.frame H.baseGradient t (preglue η L L' T (t - T)) a x +
        (H.linearizedOperator (fun s => preglue η L L' T (s - T)) (u T : PairPath M) t).2 a x -
          (pathRemainder e H.frame H.baseGradient t (preglue η L L' T (t - T))
            ((u T : PairPath M) t)).2 a x = 0 := by
  have key : ∀ T, ∃ u : smoothPaths M, T₀ ≤ T → (u : PairPath M) ∈ sections e ∧
      (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H u t) = Real.exp (-(φ₀ t + φ₁ (t - 2 * T))) • w T t) ∧
      ∀ t a x, deriv (fun s => preglue η L L' T (s - T) a x) t -
          pathField e H.frame H.baseGradient t (preglue η L L' T (t - T)) a x +
        (H.linearizedOperator (fun s => preglue η L L' T (s - T)) (u : PairPath M) t).2 a x -
          (pathRemainder e H.frame H.baseGradient t (preglue η L L' T (t - T))
            ((u : PairPath M) t)).2 a x = 0 := by
    intro T
    by_cases hT : T₀ ≤ T
    swap
    · exact ⟨0, fun h => absurd h hT⟩
    obtain ⟨hP, hv, hw⟩ := hglue T hT
    have hT2 : 2 ≤ T := hT₀.trans hT
    refine (exists_correctionSection H.smooth_frame _ (R := 1)
      (fun t ht => H.frame_left t (by linarith)) H.frame_right hΦc hΦb hΦ hΦR hΛs hΛ hΛR
      (isEndPath_rightPreglue H hL hL' hα hγ hη T) hα hγ (r := 2 * T + 2) (fun t ht a x => ?_) hn
      (φ := fun s => φ₀ s + φ₁ (s - 2 * T)) (d := fun s => d₀ s + d₁ (s - 2 * T))
      (c := C₀ + δ * (2 * T))
      (fun t => (hφ₀ t).1.add ((hφ₁ _).1.comp_sub_const t (2 * T)))
      (fun j => (hd₀ j).add ((hd₁ j).comp_sub_const (2 * T))) hδ (fun t => ?_)
      (u₀ := P₁ T + v T) (Pn := P₁ T) (v := v T)
      (fun t => ?_) (fun t => ?_) (fun t => rfl) ⟨‖w T‖, fun t => ?_⟩
      (by simpa only [sub_neg_eq_add] using hw)).imp
        fun u hu _ => ⟨hu.1, fun t => (hu.2.1 t).trans (hv t), hu.2.2⟩
    · simp only [sub_eq_add_neg]
      rcases abs_choice t with h | h <;> rw [h] at ht
      · rw [(deriv_preglue_comp a x).2 (by linarith), hL'.2.2.1,
          preglue_of_ge η L L' T (by linarith), pathField_homotopy,
          flowField_of_one_lt H (by linarith)]
      · rw [(deriv_preglue_comp a x).1 (by linarith), hL.2.2.1,
          preglue_of_le η L L' T (by linarith)]
        simp only [neg_add_cancel_right]
        rfl
    · rcases abs_choice t with h | h <;> rw [h]
      · nlinarith [h₁ (t - 2 * T), (hφ₀ t).2]
      · nlinarith [h₀ t, (hφ₁ (t - 2 * T)).2]
    · exact hP t
    · exact preglue_gaugeRow_right H hη hL.1 hL'.1 hT2 t
    · rw [hv, norm_smul, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
      exact (w T).norm_coe_le_norm t
  choose u hu using key
  exact ⟨u, hu⟩

/-- **The sections of a trajectory glued to a solution.**  The weighted corrections of the fields
spliced at each length, a trajectory first, are fields of decaying sections which solve the
equation near the spliced paths. -/
theorem exists_correctionSections_before (hL : InstantonFloer.Closed.IsFlowLine P π α β L)
    (hL' : H.IsFlowLine β γ L') (h₀ : ∀ s, δ * s - C₀ ≤ φ₀ s) (h₁ : ∀ s, -δ * s - C₀ ≤ φ₁ s)
    (hglue : ∀ T, T₀ ≤ T →
      (∀ s, P₁ T s = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (frameFields e (H.frame s) (formField (H.frame s) (preglue η L L' T (s + T))
          (isConnection_preglue hη hL.1 hL'.1 T _)))) ∧
      (∀ s, v T s = Real.exp (-(φ₀ s + φ₁ (s + 2 * T))) • w T s) ∧
      IsWeakPath toCompletion (movingOrderHessian e H.frame n) 0
        (fun s => preglue 0
            (fun u => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (formPart (extendedHessianEnd isConnection_trivial (formField e (L u) (hL.1 u))) -
                extendedHessianEnd isConnection_trivial (formField e (L u) (hL.1 u))))
            (fun u => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (formPart (frameHessian e (H.frame u)
                  (frameFields e (H.frame u) (formField (H.frame u) (L' u) (hL'.1 u)))) -
                frameHessian e (H.frame u)
                  (frameFields e (H.frame u) (formField (H.frame u) (L' u) (hL'.1 u))))) T (s + T) +
          Φ n (s, P₁ T s + v T s) + Λ n s (P₁ T s) (v T s))
        fun s => P₁ T s + v T s) :
    ∃ u : ℝ → smoothPaths M, ∀ T, T₀ ≤ T → (u T : PairPath M) ∈ sections e ∧
      (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H (u T) t) = Real.exp (-(φ₀ t + φ₁ (t + 2 * T))) • w T t) ∧
      ∀ t a x, deriv (fun s => preglue η L L' T (s + T) a x) t -
          pathField e H.frame H.baseGradient t (preglue η L L' T (t + T)) a x +
        (H.linearizedOperator (fun s => preglue η L L' T (s + T)) (u T : PairPath M) t).2 a x -
          (pathRemainder e H.frame H.baseGradient t (preglue η L L' T (t + T))
            ((u T : PairPath M) t)).2 a x = 0 := by
  have key : ∀ T, ∃ u : smoothPaths M, T₀ ≤ T → (u : PairPath M) ∈ sections e ∧
      (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H u t) = Real.exp (-(φ₀ t + φ₁ (t + 2 * T))) • w T t) ∧
      ∀ t a x, deriv (fun s => preglue η L L' T (s + T) a x) t -
          pathField e H.frame H.baseGradient t (preglue η L L' T (t + T)) a x +
        (H.linearizedOperator (fun s => preglue η L L' T (s + T)) (u : PairPath M) t).2 a x -
          (pathRemainder e H.frame H.baseGradient t (preglue η L L' T (t + T))
            ((u : PairPath M) t)).2 a x = 0 := by
    intro T
    by_cases hT : T₀ ≤ T
    swap
    · exact ⟨0, fun h => absurd h hT⟩
    obtain ⟨hP, hv, hw⟩ := hglue T hT
    have hT2 : 2 ≤ T := hT₀.trans hT
    refine (exists_correctionSection H.smooth_frame _ (R := 1)
      (fun t ht => H.frame_left t (by linarith)) H.frame_right hΦc hΦb hΦ hΦR hΛs hΛ hΛR
      (isEndPath_leftPreglue H hL hL' hα hγ hη T) hα hγ (r := 2 * T + 2) (fun t ht a x => ?_) hn
      (φ := fun s => φ₀ s + φ₁ (s + 2 * T)) (d := fun s => d₀ s + d₁ (s + 2 * T))
      (c := C₀ + δ * (2 * T))
      (fun t => (hφ₀ t).1.add ((hφ₁ _).1.comp_add_const t (2 * T)))
      (fun j => (hd₀ j).add
        (by simpa only [sub_neg_eq_add] using (hd₁ j).comp_sub_const (-(2 * T))))
      hδ (fun t => ?_)
      (u₀ := P₁ T + v T) (Pn := P₁ T) (v := v T)
      (fun t => ?_) (fun t => ?_) (fun t => rfl) ⟨‖w T‖, fun t => ?_⟩
      (by simpa only [sub_neg_eq_add] using hw)).imp
        fun u hu _ => ⟨hu.1, fun t => (hu.2.1 t).trans (hv t), hu.2.2⟩
    · rcases abs_choice t with h | h <;> rw [h] at ht
      · rw [(deriv_preglue_comp a x).2 (by linarith), hL'.2.2.1,
          preglue_of_ge η L L' T (by linarith)]
        simp only [add_sub_cancel_right]
        rfl
      · rw [(deriv_preglue_comp a x).1 (by linarith), hL.2.2.1,
          preglue_of_le η L L' T (by linarith), pathField_homotopy,
          flowField_of_neg H (by linarith)]
    · rcases abs_choice t with h | h <;> rw [h]
      · nlinarith [h₀ t, (hφ₁ (t + 2 * T)).2]
      · nlinarith [h₁ (t + 2 * T), (hφ₀ t).2]
    · exact hP t
    · simpa only [frameHessian_self, frameFields_self] using
        preglue_gaugeRow_left H hη hL.1 hL'.1 (by linarith) t
    · rw [hv, norm_smul, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
      exact (w T).norm_coe_le_norm t
  choose u hu using key
  exact ⟨u, hu⟩

end Spliced

end FarTopology.InstantonClosed

end
