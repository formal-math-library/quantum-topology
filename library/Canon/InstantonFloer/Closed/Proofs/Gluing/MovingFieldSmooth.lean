/-
The field of a moving equation as maps smooth in the time and the position in every order.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFieldMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BoundedTimeMaps

/-!
# The field of a moving equation in every order

For a path of frames constant on both rays, and a gradient given on every order by a map smooth in
the time and the position with derivatives bounded while the position is bounded, so is the field
of the equation, and the brackets of the moving gauge fixing are a bounded smooth path of bilinear
maps.  Both commute with the inclusions of the orders.

## Main results

* `FarTopology.InstantonClosed.exists_smooth_movingFieldMap`: the maps in every order.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The lifts of a family of multipliers constant on both rays are bounded smooth in the time. -/
theorem exists_smooth_multiplier_lifts {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    {Z : ℝ → M → imaginaryValues →L[ℝ] imaginaryValues} (hZ : IsSmoothFamily Z)
    (hl : ∀ t, t ≤ -R → Z t = Z (-R)) (hr : ∀ t, R ≤ t → Z t = Z R) :
    ∃ L : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ j, IsBddSmooth j L) ∧ ∀ t (u : PairFields e),
        L t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (mulField _ (contMDiff_slice hZ t) u) :=
  ⟨mulLift (isConnection_trivial (M := M)) hZ n hn,
    fun j => isBddSmooth_mulLift _ hZ hl hr hn j, fun t u => mulLift_embed _ hZ hn t u⟩

/-- The field of smooth paths of multipliers and a smooth map is smooth, with derivatives bounded
while the position is bounded. -/
theorem contDiff_lowerOrderField {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L P K K' : ℝ → X →L[ℝ] X} (hL : ∀ j, IsBddSmooth j L) (hP : ∀ j, IsBddSmooth j P)
    (hK : ∀ j, IsBddSmooth j K) (hK' : ∀ j, IsBddSmooth j K') (Q : X →L[ℝ] X →L[ℝ] X)
    {Ψ : ℝ × X → X} (hΨc : ContDiff ℝ ∞ Ψ)
    (hΨb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l Ψ z‖ ≤ C) :
    ContDiff ℝ ∞ (fun z : ℝ × X => lowerOrderField L P K K' Q (fun t x => Ψ (t, x)) z.1 z.2) ∧
      ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l
        (fun z : ℝ × X => lowerOrderField L P K K' Q (fun t x => Ψ (t, x)) z.1 z.2) z‖ ≤ C := by
  have hd : ∀ {R : ℝ → X →L[ℝ] X}, (∀ j, IsBddSmooth j R) →
      ContDiff ℝ ∞ fun z : ℝ × X => R z.1 := fun hR =>
    (contDiff_of_forall_isBddSmooth hR).comp contDiff_fst
  set ap := ContinuousLinearMap.id ℝ (X →L[ℝ] X)
  have h2 : ContDiff ℝ ∞ fun z : ℝ × X => z.2 := contDiff_snd
  have hKz : ContDiff ℝ ∞ fun z : ℝ × X => K' z.1 z.2 := (hd hK').clm_apply h2
  have hQz : ContDiff ℝ ∞ fun z : ℝ × X => Q z.2 z.2 := (Q.contDiff.comp h2).clm_apply h2
  have hΨz : ContDiff ℝ ∞ fun z : ℝ × X => Ψ (z.1, K' z.1 z.2) :=
    hΨc.comp (contDiff_fst.prodMk hKz)
  have h12 := ((hd hL).clm_apply h2).add ((hd hP).clm_apply hQz)
  refine ⟨h12.add ((hd hK).clm_apply hΨz), exists_bound_timeMap_add h12
    ((hd hK).clm_apply hΨz) (exists_bound_timeMap_add ((hd hL).clm_apply h2)
      ((hd hP).clm_apply hQz)
      (exists_bound_timeMap_bilinear ap (hd hL) h2 (exists_bound_time hL) exists_bound_position)
      (exists_bound_timeMap_bilinear ap (hd hP) hQz (exists_bound_time hP)
        (exists_bound_timeMap_bilinear Q h2 h2 exists_bound_position exists_bound_position))) ?_⟩
  exact exists_bound_timeMap_bilinear ap (hd hK) hΨz (exists_bound_time hK)
    (exists_bound_timeMap_comp hΨc hKz hΨb
      (exists_bound_timeMap_bilinear ap (hd hK') h2 (exists_bound_time hK') exists_bound_position))

/-- The field and the brackets of lifted multipliers and brackets: smoothness and values. -/
theorem exists_smooth_lowerOrderField_of_lifts {X S : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [AddCommGroup S] [Module ℝ S] (E : S →ₗ[ℝ] X)
    {B : X →L[ℝ] X →L[ℝ] X} {f : X →L[ℝ] X} {q : S →ₗ[ℝ] S →ₗ[ℝ] S} {p : S →ₗ[ℝ] S}
    (hB : ∀ u v, B (E u) (E v) = E (q u v)) (hf : ∀ u, f (E u) = E (p u))
    {L P K K' : ℝ → X →L[ℝ] X} (hL : ∀ j, IsBddSmooth j L) (hP : ∀ j, IsBddSmooth j P)
    (hK : ∀ j, IsBddSmooth j K) (hK' : ∀ j, IsBddSmooth j K') {l ρ k k' : ℝ → S →ₗ[ℝ] S}
    (hLv : ∀ t u, L t (E u) = E (l t u)) (hPv : ∀ t u, P t (E u) = E (ρ t u))
    (hKv : ∀ t u, K t (E u) = E (k t u)) (hK'v : ∀ t u, K' t (E u) = E (k' t u))
    {Ψ : ℝ × X → X} (hΨc : ContDiff ℝ ∞ Ψ)
    (hΨb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l Ψ z‖ ≤ C) :
    ∃ (Φ : ℝ × X → X) (Λ : ℝ → X →L[ℝ] X →L[ℝ] X), ContDiff ℝ ∞ Φ ∧
      (∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l Φ z‖ ≤ C) ∧
      (∀ t u w, Ψ (t, E (k' t u)) = E w →
        Φ (t, E u) = E (l t u + ρ t (q (p u) (u - (1 / 2 : ℝ) • p u)) + k t w)) ∧
      (∀ j, IsBddSmooth j Λ) ∧
      ∀ t u v, Λ t (E u) (E v) = E (ρ t (q u v - p (q u v))) := by
  obtain ⟨hΦc, hΦb⟩ := contDiff_lowerOrderField hL hP hK hK' (secondBracket B f) hΨc hΨb
  refine ⟨_, fun t => (ContinuousLinearMap.compL ℝ X X X (P t)).comp (gaugeBracket B f), hΦc, hΦb,
    fun t u w hw => ?_, fun j => (hP j).map
      (((ContinuousLinearMap.compL ℝ X (X →L[ℝ] X) (X →L[ℝ] X)).flip (gaugeBracket B f)).comp
        (ContinuousLinearMap.compL ℝ X X X)), fun t u v => ?_⟩
  · exact (lowerOrderField_values (Ψ := fun t x => Ψ (t, x)) E hB hf (hLv t) (hPv t)
      (hKv t) (hK'v t) ((hΨc.comp (contDiff_prodMk_right t)).differentiable (by simp))).1 u w hw
  · show P t (B (E u) (E v) - f (B (E u) (E v))) = _
    rw [hB, hf, ← map_sub, hPv]

variable (F : ℝ → OrientedFrame o)
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {G : ℝ → Form M → Form M} (hG : ∀ t b, IsConnection b → IsConnection (G t b))

include hF in
/-- The lifts of the four multipliers of the equation, bounded smooth in the time. -/
theorem exists_smooth_equationLifts {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) :
    ∃ L P K K' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ j, IsBddSmooth j L) ∧ (∀ j, IsBddSmooth j P) ∧ (∀ j, IsBddSmooth j K) ∧
      (∀ j, IsBddSmooth j K') ∧ ∀ t (u : PairFields e),
        L t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
            (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) u) ∧
          P t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
            (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t) u) ∧
          K t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
            (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t) u) ∧
          K' t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
            (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) u) := by
  obtain ⟨hZ, hρ, hI, hJ⟩ := isSmoothFamily_multipliers F hF
  obtain ⟨L, hL, hLv⟩ := exists_smooth_multiplier_lifts (e := e) (R := R) hn hZ
    (fun t ht => ((driftTerm_eq_zero_of_ray F hF).2 hl t ht).trans
      ((driftTerm_eq_zero_of_ray F hF).2 hl _ le_rfl).symm)
    (fun t ht => ((driftTerm_eq_zero_of_ray F hF).1 hr t ht).trans
      ((driftTerm_eq_zero_of_ray F hF).1 hr _ le_rfl).symm)
  have hml := fun t ht => frameMultipliers_congr (e := e) F (hl t ht)
  have hmr := fun t ht => frameMultipliers_congr (e := e) F (hr t ht)
  obtain ⟨P, hP, hPv⟩ := exists_smooth_multiplier_lifts (e := e) (R := R) hn hρ
    (fun t ht => (hml t ht).1) fun t ht => (hmr t ht).1
  obtain ⟨K', hK', hK'v⟩ := exists_smooth_multiplier_lifts (e := e) (R := R) hn hI
    (fun t ht => (hml t ht).2.1) fun t ht => (hmr t ht).2.1
  obtain ⟨K, hK, hKv⟩ := exists_smooth_multiplier_lifts (e := e) (R := R) hn hJ
    (fun t ht => (hml t ht).2.2) fun t ht => (hmr t ht).2.2
  exact ⟨L, P, K, K', hL, hP, hK, hK', fun t u => ⟨hLv t u, hPv t u, hKv t u, hK'v t u⟩⟩

include hF hG in
/-- **The field of a moving equation in an order.** -/
theorem exists_smooth_movingFieldMap_order {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    {Ψ : ℝ × Completion (PairFields e) → Completion (PairFields e)} (hΨc : ContDiff ℝ ∞ Ψ)
    (hΨb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Completion (PairFields e), ‖z.2‖ ≤ r →
      ‖iteratedFDeriv ℝ l Ψ z‖ ≤ C)
    (hΨ : ∀ t (u : PairFields e),
      Ψ (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (formField e (G t (toPair u).2) (hG t _ (isSmoothPair_toPair u).2.2))) :
    ∃ (Φ : ℝ × Completion (PairFields e) → Completion (PairFields e))
      (Λ : ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ContDiff ℝ ∞ Φ ∧
      (∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Completion (PairFields e), ‖z.2‖ ≤ r →
        ‖iteratedFDeriv ℝ l Φ z‖ ≤ C) ∧
      (∀ t u, Φ (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (movingTerm e F hF hG t u)) ∧
      (∀ j, IsBddSmooth j Λ) ∧
      ∀ t u v, Λ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u)
          ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
            (bracketMap u v - formPart (bracketMap u v))) := by
  obtain ⟨L, P, K, K', hL, hP, hK, hK', hv⟩ := exists_smooth_equationLifts F hF hn hl hr
  obtain ⟨Φ, Λ, hΦc, hΦb, hΦv, hΛ, hΛv⟩ := exists_smooth_lowerOrderField_of_lifts
    ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n)
    (q := bracketMap) (p := formPart) (fun u v => SolvableOperator.scaleMap₂_embed
      (isScaleBounded₂_bracketMap (e := e) isConnection_trivial hn) u v)
    (fun u => SolvableOperator.scaleMap_embed
      (isJetBounded_formPart.isScaleBounded isConnection_trivial hn) u)
    hL hP hK hK' (fun t u => (hv t u).1) (fun t u => (hv t u).2.1) (fun t u => (hv t u).2.2.1)
    (fun t u => (hv t u).2.2.2) hΨc hΨb
  exact ⟨Φ, Λ, hΦc, hΦb, fun t u => hΦv t u _ (hΨ t _), hΛ, hΛv⟩

include hF hG in
/-- **The field of a moving equation in every order**, compatible with the inclusions. -/
theorem exists_smooth_movingFieldMap {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    {Ψ : ℕ → ℝ × Completion (PairFields e) → Completion (PairFields e)}
    (hΨc : ∀ k, 2 ≤ k → ContDiff ℝ ∞ (Ψ k))
    (hΨb : ∀ k, 2 ≤ k → ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Completion (PairFields e), ‖z.2‖ ≤ r →
      ‖iteratedFDeriv ℝ l (Ψ k) z‖ ≤ C)
    (hΨ : ∀ k, 2 ≤ k → ∀ t (u : PairFields e),
      Ψ k (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed k u) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
          (formField e (G t (toPair u).2) (hG t _ (isSmoothPair_toPair u).2.2))) :
    ∃ (Φ : ℕ → ℝ × Completion (PairFields e) → Completion (PairFields e))
      (Λ : ℕ → ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ∀ k, 2 ≤ k → ContDiff ℝ ∞ (Φ k) ∧
        (∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Completion (PairFields e), ‖z.2‖ ≤ r →
          ‖iteratedFDeriv ℝ l (Φ k) z‖ ≤ C) ∧
        (∀ t u, Φ k (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed k u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
            (movingTerm e F hF hG t u)) ∧
        (∀ j, IsBddSmooth j (Λ k)) ∧
        (∀ t u v, Λ k t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k u)
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k v) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
            (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
              (bracketMap u v - formPart (bracketMap u v)))) ∧
        (∀ t x, (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion
            (Φ (k + 1) (t, x)) =
          Φ k (t, (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion x)) ∧
        ∀ t x y, (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion
            (Λ (k + 1) t x y) =
          Λ k t ((solvableOperator_extendedHessianEnd isConnection_trivial).inclusion x)
            ((solvableOperator_extendedHessianEnd isConnection_trivial).inclusion y) := by
  choose Φ Λ hΦc hΦb hΦv hΛs hΛv using fun k (hk : 2 ≤ k) =>
    exists_smooth_movingFieldMap_order F hF hG hk hl hr (hΨc k hk) (hΨb k hk) (hΨ k hk)
  refine ⟨fun k => if hk : 2 ≤ k then Φ k hk else 0, fun k => if hk : 2 ≤ k then Λ k hk else 0,
    fun k hk => ?_⟩
  have hk1 : 2 ≤ k + 1 := hk.trans k.le_succ
  simp only [dif_pos hk, dif_pos hk1]
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  refine ⟨hΦc k hk, hΦb k hk, hΦv k hk, hΛs k hk, hΛv k hk, fun t x => ?_, fun t x y => ?_⟩
  · induction x using (hT.denseRange_embed (k + 1)).induction_on with
    | hp =>
      exact isClosed_eq (hT.inclusion.continuous.comp
          ((hΦc (k + 1) hk1).continuous.comp (continuous_const.prodMk continuous_id)))
        ((hΦc k hk).continuous.comp (continuous_const.prodMk hT.inclusion.continuous))
    | ih u => rw [hΦv, hT.inclusion_embed, hT.inclusion_embed, hΦv]
  · induction x using (hT.denseRange_embed (k + 1)).induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      induction y using (hT.denseRange_embed (k + 1)).induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih v =>
        rw [hΛv, hT.inclusion_embed, hT.inclusion_embed, hT.inclusion_embed, hΛv]

end FarTopology.InstantonClosed

end
