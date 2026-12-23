/-
A solution of interpolating data and a trajectory of its late data glued in the orders of a frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.EndPathPiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.EndWeightExponent
import Canon.InstantonFloer.Closed.Proofs.Gluing.FrameTrajectoryPiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingRays
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionPieceInverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPieces
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedEnd

/-!
# A solution followed by a trajectory, glued

A solution of interpolating data with a uniquely solvable linearised equation and a regular
trajectory of index one of the late data, starting at its end, give on the fields of the first
frame the two pieces of a glued end: the solution with a regular piece and the trajectory with one
bordered by a function which is `1` on its velocity, both weighted by smooth weights of a slope
small against the rate of the pieces.  So all long spliced paths, with the gauge fixing rows of the
pieces spliced as forcing, have exactly one small weighted correction in the kernel of the moved
function, exponentially small and slowly moving in the length, with bordered linearisations.

## Main results

* `FarTopology.InstantonClosed.exists_gluedEnd_field`: the glued end of a field with smooth
  weights.
* `FarTopology.InstantonClosed.exists_gluedFields_after`: the half-line of corrected fields.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction NNReal

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Term

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Φ : ℝ → X → X}
  {Λ : ℝ → X →L[ℝ] X →L[ℝ] X}

/-- The linearised field along a bounded path is a bounded path, where the field is constant on
both rays of time. -/
theorem exists_linearisedTerm (hΦD : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t)))
    (hΛc : Continuous Λ)
    (hb : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖)
    {l₀ l₁ : ℝ} (hΦr : (∀ t, l₁ ≤ t → Φ t = Φ l₁) ∧ ∀ t, t ≤ l₀ → Φ t = Φ l₀)
    {p : ℝ → X} (hp : Continuous p) {C : ℝ} (hC : ∀ s, ‖p s‖ ≤ C) :
    ∃ B : ℝ →ᵇ (X →L[ℝ] X), ∀ s, B s = -(fderiv ℝ (Φ s) (p s) + Λ s (p s)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨k, hk, hk'⟩ := hb C
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := min l₀ l₁) (b := max l₀ l₁)).exists_bound_of_continuousOn
    (f := fun t => fderiv ℝ (Φ t) 0)
    (hΦD.comp (continuous_id.prodMk (continuous_const (y := (0 : X))))).continuousOn
  have hK' : ∀ t, ‖fderiv ℝ (Φ t) 0‖ ≤ K := fun t => by
    rcases le_or_gt t l₀ with h | h
    · rw [hΦr.2 t h]
      exact hK l₀ ⟨min_le_left _ _, le_max_left _ _⟩
    rcases le_or_gt l₁ t with h' | h'
    · rw [hΦr.1 t h']
      exact hK l₁ ⟨min_le_right _ _, le_max_right _ _⟩
    · exact hK t ⟨(min_le_left _ _).trans h.le, h'.le.trans (le_max_right _ _)⟩
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s => -(fderiv ℝ (Φ s) (p s) + Λ s (p s)))
    ((hΦD.comp (continuous_id.prodMk hp)).add (hΛc.clm_apply hp)).neg
    (K + k * C + k * C) fun s => ?_, fun s => rfl⟩
  have h0 : ‖(0 : X)‖ ≤ C := by simpa using hC0
  obtain ⟨-, h1, h2⟩ := hk' s (p s) 0 (hC s) h0
  rw [sub_zero] at h1 h2
  rw [map_zero, sub_zero] at h2
  rw [norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h2.trans (mul_le_mul_of_nonneg_left (hC s) hk)))
  calc ‖fderiv ℝ (Φ s) (p s)‖ ≤ ‖fderiv ℝ (Φ s) 0‖ + ‖fderiv ℝ (Φ s) (p s) - fderiv ℝ (Φ s) 0‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ K + k * C := add_le_add (hK' s) (h1.trans (mul_le_mul_of_nonneg_left (hC s) hk))

end Term

section Field

variable {S X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] {i : S →ₗ[ℝ] X} {A : ℝ → S →ₗ[ℝ] X} {A₁ : S →ₗ[ℝ] X}
  {Φ : ℝ → X → X} {Λ : ℝ → X →L[ℝ] X →L[ℝ] X} {p p' d' g g' : ℝ → X} {b : X}

/-- **The glued end of a field with smooth weights.**  A field `Φ` with brackets `Λ`, constant
after the time `1`, a solution with a uniquely solvable linearised equation and a trajectory with a
bordered one glue, with the smooth weights of some rate `δ` with `2 δ < μ`. -/
theorem exists_gluedEnd_field
    (hpieces : ∃ (μ C : ℝ) (d : ℝ → X), 0 < μ ∧ IsDecayingPiece p d b C μ ∧
      IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C μ)
    (hA : ∀ s, 1 ≤ s → A s = A₁)
    (hΦr : (∀ s, 1 ≤ s → Φ s = Φ 1) ∧ ∀ s, s ≤ 0 → Φ s = Φ 0)
    (hΛr : ∀ s, 1 ≤ s → Λ s = Λ 1) (hΦd : ∀ s, Differentiable ℝ (Φ s))
    (hΦc : Continuous (Function.uncurry Φ))
    (hΦD : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t))) (hΛc : Continuous Λ)
    (hΦb : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖)
    (hwp : IsWeakPath i A 0 (fun s => g s - -Φ s (p s)) p)
    (hwp' : IsWeakPath i (fun _ => A₁) 0 (fun s => g' s - -Φ 1 (p' s)) p')
    {P' gs : ℝ → ℝ → X} (hP : ∀ T, 2 ≤ T → ∀ s, preglue b p p' T (s - T) = P' T s)
    (hg : ∀ T, 2 ≤ T → ∀ s, preglue 0 g g' T (s - T) = gs T s)
    (hR₀ : ∀ B' : ℝ →ᵇ (X →L[ℝ] X), (∀ s, B' s = -(fderiv ℝ (Φ s) (p s) + Λ s (p s))) →
      ∃ R₀ : (ℝ →ᵇ X) →L[ℝ] (ℝ →ᵇ X), ∀ f v : ℝ →ᵇ X, IsWeakPath i A B' f v ↔ v = R₀ f)
    (h₁ : ∃ B₁ : ℝ →ᵇ (X →L[ℝ] X), (∀ s, B₁ s = -(fderiv ℝ (Φ 1) (p' s) + Λ 1 (p' s))) ∧
      (∀ f : ℝ →ᵇ X, ∃ v : ℝ →ᵇ X, IsWeak i A₁ B₁ f v) ∧
      ∃ k : ℝ →ᵇ X, k ≠ 0 ∧ (∀ s, k s = d' s) ∧ IsWeak i A₁ B₁ 0 k ∧
        ∀ v : ℝ →ᵇ X, IsWeak i A₁ B₁ 0 v → ∃ c : ℝ, v = c • k) :
    ∃ (δ μ' r q : ℝ) (Q₁ : (ℝ →ᵇ X) →L[ℝ] ℝ) (k : ℝ →ᵇ X) (w v P₀ : ℝ → ℝ →ᵇ X)
      (T₀ C' c ρ : ℝ), 0 < δ ∧ 2 * δ < μ' ∧ Q₁ k = 1 ∧ (∀ s, k s = d' s) ∧
      (∀ u u' : ℝ →ᵇ X, (∀ s, |s| ≤ r → u s = u' s) → Q₁ u = Q₁ u') ∧
      (∀ h u, ‖Q₁ (shiftPath h u) - Q₁ u‖ ≤ q * |h| * ‖u‖) ∧
      0 < ρ ∧ 2 ≤ T₀ ∧
      ContinuousOn (fun T => P₀ T + v T) (Ici T₀) ∧ InjOn (fun T => P₀ T + v T) (Ici T₀) ∧
      ∀ T, T₀ ≤ T → (∀ s, P₀ T s = P' T s) ∧
        (∀ s, v T s = Real.exp (-(weightExponent (-δ) 0 s + weightExponent 0 δ (s - 2 * T))) •
          w T s) ∧
        IsWeakPath i A 0 (fun s => gs T s + Φ s (P₀ T s + v T s) +
          Λ s (P₀ T s) (v T s)) (fun s => P₀ T s + v T s) ∧
        ‖w T‖ ≤ C' * Real.exp (-μ' * T) ∧ Q₁ (shiftPath (2 * T) (w T)) = 0 ∧
        (∀ T', T ≤ T' → ‖w T - w T'‖ ≤ C' * Real.exp (-μ' * T) * |T - T'| ∧
          ‖v T - v T'‖ ≤ C' * Real.exp (-μ' * T) * |T - T'|) ∧
        (∀ u : ℝ →ᵇ X, ‖u‖ ≤ ρ → IsWeakPath i A 0
            (fun s => gs T s +
              Φ s (P₀ T s + Real.exp (-(weightExponent (-δ) 0 s +
                weightExponent 0 δ (s - 2 * T))) • u s) +
              Λ s (P₀ T s) (Real.exp (-(weightExponent (-δ) 0 s +
                weightExponent 0 δ (s - 2 * T))) • u s))
            (fun s => P₀ T s + Real.exp (-(weightExponent (-δ) 0 s +
              weightExponent 0 δ (s - 2 * T))) • u s) →
          Q₁ (shiftPath (2 * T) u) = 0 → u = w T) ∧
        ∀ (x : ℝ → X) (B'' : ℝ →ᵇ (X →L[ℝ] X)), (∀ s, ‖x s‖ ≤ ρ) →
          (∀ s, B'' s = -(fderiv ℝ (Φ s) (P₀ T s + x s) + Λ s (P₀ T s + x s)) -
            (deriv (weightExponent (-δ) 0) s + deriv (weightExponent 0 δ) (s - 2 * T)) •
              ContinuousLinearMap.id ℝ X) →
          (∀ f u : ℝ →ᵇ X, IsWeakPath i A B'' f u →
            ‖u‖ ≤ c * (‖f‖ + ‖Q₁ (shiftPath (2 * T) u)‖)) ∧
          ∀ (f : ℝ →ᵇ X) (y : ℝ),
            ∃ u : ℝ →ᵇ X, IsWeakPath i A B'' f u ∧ Q₁ (shiftPath (2 * T) u) = y := by
  obtain ⟨μ, C, d, hμ, hp, hp'⟩ := hpieces
  obtain ⟨B', hB'⟩ := exists_linearisedTerm hΦD hΛc hΦb hΦr hp.continuous hp.norm_le
  obtain ⟨R₀, hR₀⟩ := hR₀ B' hB'
  obtain ⟨B₁, hB₁, honto, k₁, hk0, hk₁, hkw, hker⟩ := h₁
  obtain ⟨Q₁, r, q, R₁, hq, hQk, hQr, hQq, hR₁⟩ := exists_borderedPiece honto hkw hk0 hker
  have hmove : ∃ s, d' s ≠ 0 := by
    by_contra h
    refine hk0 (BoundedContinuousFunction.ext fun s => ?_)
    rw [hk₁]
    exact not_not.1 (not_exists.1 h s)
  obtain ⟨D, hD, hwb⟩ := exists_weightExponent_end_bounds
  obtain ⟨δ, hδ, hδμ, h₀, h₁⟩ : ∃ δ, 0 < δ ∧ 2 * δ < μ ∧ D * δ * ‖R₀‖ ≤ 1 / 2 ∧
      D * δ * ‖R₁‖ ≤ 1 / 2 := by
    have hsmall : ∀ R, 0 ≤ R → R ≤ ‖R₀‖ + ‖R₁‖ + 1 →
        D * (1 / (2 * ((D + 1) * (‖R₀‖ + ‖R₁‖ + 1)))) * R ≤ 1 / 2 := fun R hR hR' => by
      rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith [mul_le_mul (show D ≤ D + 1 by linarith) hR' hR (by linarith)]
    refine ⟨min (μ / 4) (1 / (2 * ((D + 1) * (‖R₀‖ + ‖R₁‖ + 1)))), lt_min (by linarith)
      (by positivity), by linarith [min_le_left (μ / 4) (1 / (2 * ((D + 1) *
        (‖R₀‖ + ‖R₁‖ + 1))))], ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hD)
        (norm_nonneg _)).trans (hsmall _ (norm_nonneg _) (by linarith [norm_nonneg R₁]))
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hD)
        (norm_nonneg _)).trans (hsmall _ (norm_nonneg _) (by linarith [norm_nonneg R₀]))
  have hdc : ∀ a b : ℝ, Continuous (deriv (weightExponent a b)) := fun a b =>
    (contDiff_infty_iff_deriv.1 (contDiff_weightExponent a b)).2.continuous
  obtain ⟨B₀, R₀', hB₀, hR₀'⟩ := exists_weightedSolutionPiece hR₀ (hdc (-δ) 0)
    (fun s => (hwb δ hδ.le s).1.2.2.2.1) h₀
  obtain ⟨B₁', R₁', hB₁', hR₁'⟩ := exists_weightedPiece hR₁ (hdc 0 δ)
    (fun s => (hwb δ hδ.le s).2.1.2.2.2.1) h₁
  obtain ⟨k, hk, hk'⟩ := hΦb (C + 1)
  have hneg : ∀ s x, fderiv ℝ (fun y => -Φ s y) x = -fderiv ℝ (Φ s) x := fun s x => fderiv_fun_neg
  obtain ⟨w, v, P₀, T₀, C', c, ρ, hρ, hT₀, hcont, hinj, hall⟩ := exists_gluedEnd
    (G := fun s x => -Φ s x) (G₁ := fun x => -Φ 1 x) (K := k.toNNReal)
    (E := fun s x => -Λ s x) (E₁ := fun x => -Λ 1 x) (k := k) (B₀ := B₀) (B₁ := B₁')
    (φ₀ := weightExponent (-δ) 0) (φ₁ := weightExponent 0 δ)
    hp hp' hμ hmove hA (fun s hs => funext fun x => by rw [hΦr.1 s hs])
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hk, neg_sub_neg, norm_sub_rev x y]
      rw [mem_closedBall_zero_iff] at hx hy
      exact (hk' 1 y x (hy.trans (le_add_of_nonneg_right zero_le_one))
        (hx.trans (le_add_of_nonneg_right zero_le_one))).1)
    (fun s hs => funext fun x => by rw [hΛr s hs])
    (fun s => (hΦd s).neg) hΦc.neg
    (by simpa only [hneg, Function.uncurry_def, Pi.neg_def] using hΦD.neg)
    ((hΛc.comp continuous_fst).clm_apply continuous_snd).neg hk
    (fun s x y hx hy => by
      simp only [hneg, neg_sub_neg]
      rw [norm_sub_rev x y]
      exact (hk' s y x hy hx).2)
    (mul_nonneg hD hδ.le) (fun s => ⟨(hwb δ hδ.le s).1.1, (hwb δ hδ.le s).1.2.1⟩)
    (fun s => ⟨(hwb δ hδ.le s).2.1.1, (hwb δ hδ.le s).2.1.2.1, (hwb δ hδ.le s).2.1.2.2.2.1⟩)
    (fun s t => (hwb δ hδ.le s).2.2 t) (hdc _ _)
    (fun s hs => (hwb δ hδ.le s).1.2.2.2.2 (by linarith))
    (fun s hs => (hwb δ hδ.le s).2.1.2.2.2.2 (by linarith)) hwp hwp'
    (fun s => by rw [hB₀, hB', hneg, neg_add]) (fun s => by rw [hB₁', hB₁, hneg, neg_add])
    hR₀' hR₁' hQr hq hQq
  refine ⟨δ, μ, r, q, Q₁, k₁, w, v, P₀, T₀, C', c, ρ, hδ, hδμ, hQk, hk₁, hQr, hQq, hρ, hT₀,
    hcont, hinj, fun T hT => ?_⟩
  obtain ⟨hP', hv, heq, hw, hQw, hlip, huniq, hlin⟩ := hall T hT
  have hT2 := hT₀.trans hT
  have hg' := hg T hT2
  refine ⟨fun s => (hP' s).trans (hP T hT2 s), hv, ?_, hw, hQw, hlip,
    fun u hu hu' hQu => huniq u hu ?_ hQu, fun x B'' hx hB'' => hlin x B'' hx fun s => ?_⟩
  · simpa only [hg', sub_neg_eq_add, neg_apply] using heq
  · simpa only [hg', sub_neg_eq_add, neg_apply] using hu'
  · simp only [hB'', hneg, neg_add]

end Field

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {α η γ : Form M} {L L' : ℝ → Form M} (H : Homotopy P π P' π')

omit [ConnectedSpace M] in
/-- On the late ray the linearised field gives the Hessian of the second data less that of the
trivial connection. -/
theorem linearTerm_late {n : ℕ} {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hdΦ : ∀ t (b : Form M) (hb : IsConnection b) (v : PairFields e),
      fderiv ℝ (Φ t)
          ((trivialScale e).embed n (frameFields e (H.frame t) (formField (H.frame t) b hb)))
          ((trivialScale e).embed n v) +
        Λ t ((trivialScale e).embed n (frameFields e (H.frame t) (formField (H.frame t) b hb)))
          ((trivialScale e).embed n v) =
      -(trivialScale e).embed n (homotopyTerm H t hb v))
    (b : Form M) (hb : IsConnection b) (v : PairFields e') :
    fderiv ℝ (Φ 1) ((trivialScale e).embed n (frameFields e e' (formField e' b hb)))
        ((trivialScale e).embed n (frameFields e e' v)) +
      Λ 1 ((trivialScale e).embed n (frameFields e e' (formField e' b hb)))
        ((trivialScale e).embed n (frameFields e e' v)) =
    (trivialScale e).embed n (frameFields e e'
      (hessianEnd P' π' hb v - extendedHessianEnd isConnection_trivial v)) := by
  have key : ∀ f : OrientedFrame o, H.frame 1 = f → ∀ u : PairFields e,
      fderiv ℝ (Φ 1) ((trivialScale e).embed n (frameFields e f (formField f b hb)))
          ((trivialScale e).embed n u) +
        Λ 1 ((trivialScale e).embed n (frameFields e f (formField f b hb)))
          ((trivialScale e).embed n u) =
      -(trivialScale e).embed n (homotopyTerm H 1 hb u) := by
    rintro f rfl u
    exact hdΦ 1 b hb u
  rw [key e' (H.frame_right 1 le_rfl), homotopyTerm_late H le_rfl, map_neg, neg_neg]

omit [ConnectedSpace M] in
/-- A solution and a trajectory of the late data starting at its end as the pieces of a glued end,
with one rate and one bound; the velocity of the trajectory is that of its data. -/
theorem exists_isDecayingPieces_after (hL : H.IsFlowLine α η L) (hL' : IsFlowLine P' π' η γ L')
    (hα : IsConnection α) (hη : IsConnection η) (hγ : IsConnection γ) (n : ℕ) :
    ∃ (μ C : ℝ) (d : ℝ → Completion (PairFields e)), 0 < μ ∧
      IsDecayingPiece
        (fun s =>
          (trivialScale e).embed n
            (frameFields e (H.frame s) (formField (H.frame s) (L s) (hL.1 s))))
        d ((trivialScale e).embed n (frameFields e e' (formField e' η hη))) C μ ∧
      IsDecayingPiece
        (fun s => (trivialScale e).embed n (frameFields e e' (formField e' (L' (-s)) (hL'.1 (-s)))))
        (fun s => -(trivialScale e).embed n (frameFields e e' (formField e'
          (vectorField P' π' (L' (-s)))
          (isConnection_vectorField P' π' (hL'.1 (-s))))))
        ((trivialScale e).embed n (frameFields e e' (formField e' η hη))) C μ := by
  obtain ⟨μ₁, hμ₁, h₁⟩ :=
    exists_isDecayingPiece_moving H ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩ hα hη
  obtain ⟨C₁, d, hp₁, -⟩ := h₁ n
  obtain ⟨μ₂, hμ₂, h₂⟩ := exists_isDecayingPiece_frameTrajectory (e := e) hL' hη hγ
  obtain ⟨C₂, -, hp₂⟩ := h₂ n
  exact ⟨min μ₁ μ₂, max C₁ C₂, d, lt_min hμ₁ hμ₂, hp₁.mono (le_max_left _ _) (min_le_left _ _),
    hp₂.mono (le_max_right _ _) (min_le_right _ _)⟩

/-- **A solution followed by a trajectory, glued on the fields of the first frame.**  Let maps of
an order from the second have the values of the field and of the brackets on smooth fields and the
derivative of the linearised equation, let the linearised equation of the solution be uniquely
solvable in order zero, and let the trajectory be regular of index one between ends with injective
Hessians.  Then for a rate `μ` of the pieces and weights of the rate `δ` with `2 δ < μ` long
spliced paths have small corrections: solutions, unique, slowly moving and with bordered
linearisations. -/
theorem exists_gluedFields_after (hL : H.IsFlowLine α η L) (hL' : IsFlowLine P' π' η γ L')
    (hα : IsConnection α) (hη : IsConnection η) (hγ : IsConnection γ) (hreg : IsRegular P' π' L')
    (hidx : HasIndexOne P' π' L') (hinjη : Function.Injective (hessianEnd P' π' hη))
    (hinjγ : Function.Injective (hessianEnd P' π' hγ)) {n : ℕ} (hn : 2 ≤ n)
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
      (homotopyTerm H t (hL.1 t) v : Completion (PairFields e)))
    (h0 : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B f v)
    {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΦd : ∀ t, Differentiable ℝ (Φ t)) (hΦc : Continuous (Function.uncurry Φ))
    (hΦD : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t))) (hΛc : Continuous Λ)
    (hΦb : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖)
    (hΦ : ∀ t u, Φ t ((trivialScale e).embed n u) = (trivialScale e).embed n
      (movingTerm e H.frame H.smooth_frame
      (fun s _ hb => isConnection_baseGradient H s hb) t u))
    (hΛ : ∀ t u v, Λ t ((trivialScale e).embed n u) ((trivialScale e).embed n v) =
      (trivialScale e).embed n
      (mulField _ (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.1 t)
        (bracketMap u v - formPart (bracketMap u v))))
    (hdΦ : ∀ t (b : Form M) (hb : IsConnection b) (v : PairFields e),
      fderiv ℝ (Φ t)
          ((trivialScale e).embed n (frameFields e (H.frame t) (formField (H.frame t) b hb)))
          ((trivialScale e).embed n v) +
        Λ t ((trivialScale e).embed n (frameFields e (H.frame t) (formField (H.frame t) b hb)))
          ((trivialScale e).embed n v) =
      -(trivialScale e).embed n (homotopyTerm H t hb v)) :
    ∃ (δ μ r q : ℝ) (Q₁ : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ)
      (k : ℝ →ᵇ Completion (PairFields e)) (w v P₀ : ℝ → ℝ →ᵇ Completion (PairFields e))
      (T₀ C c ρ : ℝ),
      0 < δ ∧ 2 * δ < μ ∧ Q₁ k = 1 ∧
      (∀ s, k s = (trivialScale e).embed n (frameFields e e' (formField e'
        (vectorField P' π' (L' s))
        (isConnection_vectorField P' π' (hL'.1 s))))) ∧
      (∀ u u' : ℝ →ᵇ Completion (PairFields e), (∀ s, |s| ≤ r → u s = u' s) → Q₁ u = Q₁ u') ∧
      (∀ h u, ‖Q₁ (shiftPath h u) - Q₁ u‖ ≤ q * |h| * ‖u‖) ∧
      0 < ρ ∧ 2 ≤ T₀ ∧ ContinuousOn (fun T => P₀ T + v T) (Ici T₀) ∧
      InjOn (fun T => P₀ T + v T) (Ici T₀) ∧
      ∀ T, T₀ ≤ T →
        (∀ s, P₀ T s = (trivialScale e).embed n (frameFields e (H.frame s) (formField (H.frame s)
          (preglue η L L' T (s - T)) (isConnection_preglue hη hL.1 hL'.1 T _)))) ∧
        (∀ s, v T s = Real.exp (-(weightExponent (-δ) 0 s + weightExponent 0 δ (s - 2 * T))) •
          w T s) ∧
        IsWeakPath toCompletion (movingOrderHessian e H.frame n) 0
          (fun s => preglue 0
              (fun u => (trivialScale e).embed n
                (formPart (frameHessian e (H.frame u)
                    (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL.1 u)))) -
                  frameHessian e (H.frame u)
                    (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL.1 u)))))
              (fun u => (trivialScale e).embed n
                (formPart (frameHessian e e' (frameFields e e' (formField e' (L' u) (hL'.1 u)))) -
                  frameHessian e e' (frameFields e e' (formField e' (L' u) (hL'.1 u))))) T (s - T) +
            Φ s (P₀ T s + v T s) + Λ s (P₀ T s) (v T s))
          (fun s => P₀ T s + v T s) ∧
        ‖w T‖ ≤ C * Real.exp (-μ * T) ∧ Q₁ (shiftPath (2 * T) (w T)) = 0 ∧
        (∀ T', T ≤ T' → ‖w T - w T'‖ ≤ C * Real.exp (-μ * T) * |T - T'| ∧
          ‖v T - v T'‖ ≤ C * Real.exp (-μ * T) * |T - T'|) ∧
        (∀ u : ℝ →ᵇ Completion (PairFields e), ‖u‖ ≤ ρ →
          IsWeakPath toCompletion (movingOrderHessian e H.frame n) 0
            (fun s => preglue 0
                (fun u => (trivialScale e).embed n
                  (formPart (frameHessian e (H.frame u)
                      (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL.1 u)))) -
                    frameHessian e (H.frame u)
                      (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL.1 u)))))
                (fun u => (trivialScale e).embed n
                  (formPart (frameHessian e e' (frameFields e e' (formField e' (L' u) (hL'.1 u)))) -
                    frameHessian e e' (frameFields e e' (formField e' (L' u) (hL'.1 u))))) T
                  (s - T) +
              Φ s (P₀ T s + Real.exp (-(weightExponent (-δ) 0 s +
                weightExponent 0 δ (s - 2 * T))) • u s) +
              Λ s (P₀ T s) (Real.exp (-(weightExponent (-δ) 0 s +
                weightExponent 0 δ (s - 2 * T))) • u s))
            (fun s => P₀ T s + Real.exp (-(weightExponent (-δ) 0 s +
              weightExponent 0 δ (s - 2 * T))) • u s) →
          Q₁ (shiftPath (2 * T) u) = 0 → u = w T) ∧
        ∀ (x : ℝ → Completion (PairFields e))
          (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
          (∀ s, ‖x s‖ ≤ ρ) →
          (∀ s, B' s = -(fderiv ℝ (Φ s) (P₀ T s + x s) + Λ s (P₀ T s + x s)) -
            (deriv (weightExponent (-δ) 0) s + deriv (weightExponent 0 δ) (s - 2 * T)) •
              ContinuousLinearMap.id ℝ (Completion (PairFields e))) →
          (∀ f u : ℝ →ᵇ Completion (PairFields e),
            IsWeakPath toCompletion (movingOrderHessian e H.frame n) B' f u →
            ‖u‖ ≤ c * (‖f‖ + ‖Q₁ (shiftPath (2 * T) u)‖)) ∧
          ∀ (f : ℝ →ᵇ Completion (PairFields e)) (y : ℝ), ∃ u : ℝ →ᵇ Completion (PairFields e),
            IsWeakPath toCompletion (movingOrderHessian e H.frame n) B' f u ∧
              Q₁ (shiftPath (2 * T) u) = y := by
  exact exists_gluedEnd_field
    (d' := fun s => (trivialScale e).embed n (frameFields e e' (formField e'
      (vectorField P' π' (L' s))
      (isConnection_vectorField P' π' (hL'.1 s)))))
    (p' := fun s => (trivialScale e).embed n (frameFields e e' (formField e' (L' s) (hL'.1 s))))
    (exists_isDecayingPieces_after H hL hL' hα hη hγ n)
    (fun s hs => by rw [movingOrderHessian, H.frame_right s hs])
    (eq_of_movingTerm_values H hΦc hΦ) (eq_of_bracket_values H hΛ).1 hΦd hΦc hΦD hΛc hΦb
    (isWeakPath_movingPiece H.smooth_frame (fun s _ hb => isConnection_baseGradient H s hb) hL.1
      hL.2.1 (fun t a x => (hL.2.2.1 t a x).trans (by rw [pathField_homotopy])) n hΦ)
    (isWeakPath_lateTrajectory H hΦ hL')
    (fun T hT s => (map_fields_rightPreglue ((trivialScale e).embed n) H hη hL.1 hL'.1 _ hT s).symm)
    (fun _ _ _ => rfl)
    (fun B' hB' => exists_solutionOperator_homotopy H (n := n) (B' := B')
      (inclusion_pow_apply_of_embed (K := fun t => homotopyTerm H t (hL.1 t)) hB fun t u => by
        rw [hB', neg_apply, add_apply, hdΦ t (L t) (hL.1 t) u, neg_neg]) h0)
    (exists_frameTrajectoryPiece hL' hη hγ hreg hidx hinjη hinjγ hn (linearTerm_late H hdΦ))

end FarTopology.InstantonClosed

end
