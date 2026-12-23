/-
The pieces of a broken limit of solutions of index one.
-/
import Canon.InstantonFloer.Closed.Proofs.Grading.IndexOne
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.InstantonFloer.Closed.Proofs.Spectral.Grade
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ClosedIndexOne
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLines

/-!
# The pieces of a broken limit

For gauge invariant potentials the index of a piece is their difference plus eight times the drop.
The ends of solutions near a spliced pair are eventually of one value, so the indices of the pieces
of a broken limit of solutions of index one add up to one.  A moving trajectory has index at least
one, a solution at least zero, and a piece that arrives at a reducible critical point more.  So
the common end is irreducible, the trajectory has index one and the solution none.

## Main results

* `FarTopology.InstantonClosed.pieces_of_leftBroken_limit`: trajectory, then solution.
* `FarTopology.InstantonClosed.pieces_of_rightBroken_limit`: solution, then trajectory.
* `FarTopology.InstantonClosed.hasIndexOne_of_potential`: the index one from a flow potential.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

omit [CompactSpace M] [T2Space M] in
/-- An irreducible critical point is a gauge transform of the representative of its class. -/
theorem exists_rep_gauge_eq (d : OrientationData P π) {η : Form M} (hη : η ∈ criticalSet P π)
    (hirr : IsIrreducible e η) :
    ∃ b, ∃ h ∈ gaugeGroup M, η = gaugeTransform e h (d.rep b) := by
  obtain ⟨B, hB, hb⟩ :=
    (d.representative (IrreducibleCriticalClass.mk (P := P) (π := π) ⟨η, hη, hirr⟩)).2
  obtain ⟨g, hg, hgη⟩ := exists_gauge_of_mk_eq P π (B := B) (B' := ⟨η, hη, hirr⟩) hb
  exact ⟨_, g, hg, hgη.trans (congrArg (gaugeTransform e g) hB)⟩

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- A path exponentially close to a connection tends to it at every point. -/
theorem tendsto_form_of_isExpSmall {B : ℝ → Form M} (hB : ∀ t, IsConnection (B t)) {η : Form M}
    (hη : IsConnection η) {S : Set ℝ} {ι : Type} {l : Filter ι} {s : ι → ℝ}
    (hs : ∀ᶠ m in l, s m ∈ S) (habs : Tendsto (fun m => |s m|) l atTop)
    (h : IsExpSmall e S fun t => (0, B t - η)) (i : Fin 3) (x : M) :
    Tendsto (fun m => B (s m) i x) l (𝓝 (η i x)) :=
  tendsto_iteratedDeriv_of_isExpSmall (fun t i => (hB t i).1) hη hs habs h [] i x

/-- A trajectory that leaves its start loses drop. -/
theorem perturbedChernSimons_lt_of_ne_left {α β : Form M} {A : ℝ → Form M}
    (h : InstantonFloer.Closed.IsFlowLine P π α β A) (hα : IsConnection α) (hβ : IsConnection β)
    (hmove : ∃ t, A t ≠ α) : perturbedChernSimons P π β < perturbedChernSimons P π α :=
  (perturbedChernSimons_le_of_isFlowLine h hα hβ).lt_of_ne fun heq =>
    hmove.elim fun t ht => ht (eq_left_of_perturbedChernSimons_eq h hα hβ heq.symm t)

/-- A trajectory that is not always at its end loses drop. -/
theorem perturbedChernSimons_lt_of_ne_right {α β : Form M} {A : ℝ → Form M}
    (h : InstantonFloer.Closed.IsFlowLine P π α β A) (hα : IsConnection α) (hβ : IsConnection β)
    (hmove : ∃ t, A t ≠ β) : perturbedChernSimons P π β < perturbedChernSimons P π α := by
  refine (perturbedChernSimons_le_of_isFlowLine h hα hβ).lt_of_ne fun heq => ?_
  have hA := eq_left_of_perturbedChernSimons_eq h hα hβ heq.symm
  obtain ⟨t, ht⟩ := hmove
  refine ht ((hA t).trans (funext fun i => funext fun x => tendsto_nhds_unique
    (tendsto_const_nhds.congr fun r => (congrFun (congrFun (hA r) i) x).symm)
    (tendsto_form_of_isExpSmall h.1 hβ (s := id) (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
      h.2.2.2.2 i x)))

variable (H : Homotopy P π P' π') (d : OrientationData P π) (d' : OrientationData P' π')
  (a : IrreducibleCriticalClass P π) (c : IrreducibleCriticalClass P' π') {f f' : Form M → ℝ}
  (hindex : ∀ g ∈ gaugeGroup M, ∀ w,
    H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep c)) w →
      IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) w →
        f (d.rep a) - f' (d'.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
          perturbedChernSimons P' π' (gaugeTransform e' g (d'.rep c))) = 1)

include hindex in
/-- **The value at a limit of solutions of index one.**  If solutions of index one are, at large
times, near translates of a path ending at `k` applied to the representative, the value there is
one. -/
theorem index_eq_one_of_near_ends {u : ℕ → moduliSpace H d d' a c} {B : ℕ → ℝ → Form M}
    (hu : ∀ n t x i, (u n).1 (t, x) i = B n t i x) {L : ℝ → Form M} {f₀ : OrientedFrame o}
    {k : M → ℍ[ℝ]} (hk : k ∈ gaugeGroup M) (hL : ∀ t, IsConnection (L t))
    (hend : IsExpSmall f₀ (Ici 0) fun t => (0, L t - gaugeTransform e' k (d'.rep c)))
    (r : ℕ → ℝ) (hnear : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ t in atTop, ∀ i x,
      ‖B n t i x - L (t + r n) i x‖ ≤ ε) :
    f (d.rep a) - f' (d'.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P' π' (gaugeTransform e' k (d'.rep c))) = 1 := by
  obtain ⟨R, hR, heq⟩ := exists_radius_perturbedChernSimons_eq P' π'
  obtain ⟨n, hn⟩ := (hnear R hR).exists
  obtain ⟨B', g, hg, hB', hFB⟩ := (u n).2
  obtain rfl : B' = B n :=
    funext fun t => funext fun i => funext fun x => (hFB t x i).symm.trans (hu n t x i)
  rw [← heq _ (rep_mem_criticalSet d' c) g hg k hk fun i x => ?_]
  · exact hindex g hg _ hB'.1 hB'
  refine le_of_tendsto (((tendsto_form_of_isExpSmall hB'.1.1
    (isConnection_gaugeTransform e' hg (isConnection_rep d' c)) (s := id) (Ici_mem_atTop 0)
    tendsto_abs_atTop_atTop hB'.1.2.2.2.2 i x).sub
    (tendsto_form_of_isExpSmall hL (isConnection_gaugeTransform e' hk (isConnection_rep d' c))
      (l := atTop) (s := fun t : ℝ => t + r n) ?_ ?_ hend i x)).norm) (hn.mono fun t ht => ht i x)
  · exact (eventually_ge_atTop (-r n)).mono fun t ht => mem_Ici.2 (by linarith)
  · exact tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)

variable (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
  (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
    0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
  (hkernel : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P' π',
    IsIrreducible e' q → ∀ w, H.IsFlowLine p q w →
      f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q) = 0 →
        ∀ v ∈ sections e, H.linearizedOperator w v = 0 → v = 0)

include hindex hinv' hnonneg hkernel

/-- **The pieces of a limit broken before.**  For solutions of index one near a moving trajectory
spliced to a solution, the common end is of an irreducible class, the trajectory has index one and
the solution no decaying kernel: the hypothesis of `exists_halfLines` on limits broken before. -/
theorem pieces_of_leftBroken_limit
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
      InstantonFloer.Closed.IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hred : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
      ¬ IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
        2 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hindexOne : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
      IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
        f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 1 →
          HasIndexOne P π w) :
    ∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ)
      (L L' : ℝ → Form M), ∀ η ∈ criticalSet P π, ∀ k ∈ gaugeGroup M, Tendsto S atTop atTop →
      (∃ t, L t ≠ d.rep a) →
      InstantonFloer.Closed.IsFlowLine P π (d.rep a) η L →
      H.IsFlowLine η (gaugeTransform e' k (d'.rep c)) L' →
      (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
      (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
        e.iteratedDeriv w (formVelocity^[j]
          (fun s => preglue η L L' (S n / 2) (s + S n / 2)) t i) x‖ ≤ ε) →
      ∃ b, ∃ h ∈ gaugeGroup M, η = gaugeTransform e h (d.rep b) ∧ HasIndexOne P π L ∧
        ∀ v ∈ sections e, H.linearizedOperator L' v = 0 → v = 0 := by
  intro u B S L L' η hη k hk _ hmove hL hL' hu hnear
  have ha := rep_mem_criticalSet d a
  have hc := rep_mem_criticalSet d' c
  have hγ := gaugeTransform_mem_criticalSet P' π' hk hc
  have htot := index_eq_one_of_near_ends H d d' a c hindex hu hk hL'.1 hL'.2.2.2.2 (fun _ => 0)
    fun ε hε => (hnear 0 [] ε hε).mono fun n hn => by
      filter_upwards [eventually_ge_atTop (1 - S n / 2)] with t ht i x
      have hn' : ‖B n t i x - preglue η L L' (S n / 2) (t + S n / 2) i x‖ ≤ ε := hn t i x
      rw [preglue_of_ge _ _ _ _ (show 1 ≤ t + S n / 2 by linarith), add_sub_cancel_right] at hn'
      rwa [add_zero]
  rw [← hinv' k hk _ hc.1] at htot
  have hdrop := perturbedChernSimons_lt_of_ne_left hL ha.1 hη.1 hmove
  have h₁ := hone _ ha _ hη L hL hdrop
  have h₂ := hnonneg _ hη _ hγ L' hL'
  have hirr : IsIrreducible e η := by_contra fun hn => by
    linarith [hred _ ha (isIrreducible_rep d a) _ hη hn L hL]
  obtain ⟨b, h, hh, hb⟩ := exists_rep_gauge_eq d hη hirr
  exact ⟨b, h, hh, hb, hindexOne _ ha (isIrreducible_rep d a) _ hη hirr L hL (by linarith),
    hkernel _ hη hirr _ hγ (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hk) L' hL'
      (by linarith)⟩

/-- **The pieces of a limit broken after.**  For solutions of index one near a solution spliced to
a moving trajectory, the common end is of an irreducible class, the solution has no decaying
kernel and the trajectory read from the representative index one: the hypothesis of
`exists_halfLines` on limits broken after. -/
theorem pieces_of_rightBroken_limit
    (hone' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ w,
      InstantonFloer.Closed.IsFlowLine P' π' p q w →
      perturbedChernSimons P' π' q < perturbedChernSimons P' π' p →
        1 ≤ f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q))
    (hred : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P' π',
      ¬ IsIrreducible e' q → ∀ w, H.IsFlowLine p q w →
        1 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    (hindexOne : ∀ p ∈ criticalSet P' π', IsIrreducible e' p → ∀ q ∈ criticalSet P' π',
      IsIrreducible e' q → ∀ w, InstantonFloer.Closed.IsFlowLine P' π' p q w →
        f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q) = 1 →
          HasIndexOne P' π' w) :
    ∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ)
      (L L' : ℝ → Form M), ∀ η ∈ criticalSet P' π', ∀ k ∈ gaugeGroup M, Tendsto S atTop atTop →
      (∃ t, L' t ≠ gaugeTransform e' k (d'.rep c)) →
      H.IsFlowLine (d.rep a) η L →
      InstantonFloer.Closed.IsFlowLine P' π' η (gaugeTransform e' k (d'.rep c)) L' →
      (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
      (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
        e.iteratedDeriv w (formVelocity^[j]
          (fun s => preglue η L L' (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
      ∃ b, ∃ h ∈ gaugeGroup M, η = gaugeTransform e' h (d'.rep b) ∧
        (∀ v ∈ sections e, H.linearizedOperator L v = 0 → v = 0) ∧
        ∀ L₀ : ℝ → Form M, (fun t => gaugeTransform e' h (L₀ t)) = L' → HasIndexOne P' π' L₀ := by
  intro u B S L L' η hη k hk _ hmove hL hL' hu hnear
  have ha := rep_mem_criticalSet d a
  have hc := rep_mem_criticalSet d' c
  have hγ := gaugeTransform_mem_criticalSet P' π' hk hc
  have htot := index_eq_one_of_near_ends H d d' a c hindex hu hk hL'.1 hL'.2.2.2.2 (fun n => -S n)
    fun ε hε => (hnear 0 [] ε hε).mono fun n hn => by
      filter_upwards [eventually_ge_atTop (1 + S n / 2)] with t ht i x
      have hn' : ‖B n t i x - preglue η L L' (S n / 2) (t - S n / 2) i x‖ ≤ ε := hn t i x
      rw [preglue_of_ge _ _ _ _ (show 1 ≤ t - S n / 2 by linarith),
        show t - S n / 2 - S n / 2 = t + -S n by ring] at hn'
      exact hn'
  have hinvc := hinv' k hk _ hc.1
  have hdrop := perturbedChernSimons_lt_of_ne_right hL' hη.1 hγ.1 hmove
  have h₁ := hone' _ hη _ hγ L' hL' hdrop
  have h₂ := hnonneg _ ha _ hη L hL
  have hirr : IsIrreducible e' η := by_contra fun hn => by
    linarith [hred _ ha (isIrreducible_rep d a) _ hη hn L hL]
  obtain ⟨b, h, hh, rfl⟩ := exists_rep_gauge_eq d' hη hirr
  refine ⟨b, h, hh, rfl,
    hkernel _ ha (isIrreducible_rep d a) _ hη hirr L hL (by linarith), fun L₀ hL₀ => ?_⟩
  have hs := star_mem_gaugeGroup hh
  have hb := rep_mem_criticalSet d' b
  have hline := isFlowLine_gaugeTransform hs hη.1 hγ.1 hL'
  rw [gaugeTransform_star_gaugeTransform hh, ← gaugeTransform_mul e' hk hs,
    show (fun t => gaugeTransform e' (fun x => star (h x)) (L' t)) = L₀ from funext fun t => by
      rw [← congrFun hL₀ t, gaugeTransform_star_gaugeTransform hh]] at hline
  refine hindexOne _ hb (isIrreducible_rep d' b) _ (gaugeTransform_mem_criticalSet P' π'
    (mul_mem_gaugeGroup hk hs) hc) (isIrreducible_gaugeTransform (isIrreducible_rep d' c)
      (mul_mem_gaugeGroup hk hs)) L₀ hline ?_
  have e₁ := perturbedChernSimons_gaugeTransform P' π' hb.1 hh
  have e₂ := perturbedChernSimons_gaugeTransform P' π' hγ.1 hs
  have e₃ := perturbedChernSimons_gaugeTransform P' π' hη.1 hs
  have e₄ := hinv' _ hh _ hb.1
  have e₅ := hinv' _ (mul_mem_gaugeGroup hk hs) _ hc.1
  rw [← gaugeTransform_mul e' hk hs] at e₂
  rw [gaugeTransform_star_gaugeTransform hh] at e₃
  linarith

omit hindex hinv' hnonneg hkernel in
/-- **The index one from a flow potential**: where the flow plus eight times the drop is the
difference of `f`, a trajectory between irreducible critical points of value one has index one. -/
theorem hasIndexOne_of_potential [ConnectedSpace M] {δ : ℝ} (hδ : IsShift P π δ)
    (hadd : ∀ A A' B (n : ℤ), IsPath A A' B →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    {p : Form M} (hp : p ∈ criticalSet P π) (hpi : IsIrreducible e p) {q : Form M}
    (hq : q ∈ criticalSet P π) (hqi : IsIrreducible e q) {w : ℝ → Form M}
    (hw : InstantonFloer.Closed.IsFlowLine P π p q w)
    (hval : f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 1) :
    HasIndexOne P π w := by
  have hγ := isPath_segment hp.1 hq.1
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ hγ
  obtain rfl : n = -1 := by
    have := hadd _ _ _ n hγ hn
    exact_mod_cast (show (n : ℝ) = ((-1 : ℤ) : ℝ) by push_cast; linarith)
  exact (hasIndexOne_iff_isSpectralFlow P π ⟨hp, hpi⟩ ⟨hq, hqi⟩ hw hδ hγ).2 hn

end FarTopology.InstantonClosed

end
