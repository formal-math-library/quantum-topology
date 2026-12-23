/-
The pieces of a broken limit along a contraction.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BrokenPieces
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionModuli
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GoodPathGauge

/-!
# The pieces of a broken limit along a contraction

The points of the moduli spaces of a contraction have value at most zero.  A moving trajectory has value
at least one and a solution at one parameter at least minus one; a piece from an irreducible into
a reducible critical point has more.  So where points break into a moving trajectory and a
solution, the common end is irreducible, the trajectory has index one and the solution, read from
the representative, value minus one: it is exceptional.

## Main results

* `FarTopology.InstantonClosed.pieces_of_leftBroken_contraction`: trajectory, then solution.
* `FarTopology.InstantonClosed.pieces_of_rightBroken_contraction`: solution, then trajectory.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {F : ℝ → ℝ → OrientedFrame o}
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π} {f : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hindex : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ g ∈ gaugeGroup M, ∀ B,
    IsPathSolution e (F r) (contractionGradient H K T c r) (d.rep a)
        (gaugeTransform e g (d.rep z)) B →
      (∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
        parametrisedLinearization e F (contractionGradient H K T c) r B τ₀ v₀ = 0 ∧
        ∀ τ, ∀ u ∈ sections e,
          parametrisedLinearization e F (contractionGradient H K T c) r B τ u = 0 →
            ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀) →
      pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0)
  (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    InstantonFloer.Closed.IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p → 1 ≤ pathValue P π f p q)
  (hleast : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    IsPathSolution e (F r) (contractionGradient H K T c r) p q w → -1 ≤ pathValue P π f p q)
  (hindexOne : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
    IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
      pathValue P π f p q = 1 → HasIndexOne P π w)
  (hkernel : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ p ∈ criticalSet P π, IsIrreducible e p →
    ∀ q ∈ criticalSet P π, IsIrreducible e q → ∀ B,
      IsPathSolution e (F r) (contractionGradient H K T c r) p q B → pathValue P π f p q = -1 →
        ∀ τ, ∀ u ∈ sections e,
          parametrisedLinearization e F (contractionGradient H K T c) r B τ u = 0 → τ = 0 ∧ u = 0)

include hinv hindex in
/-- **The value at a limit of points is at most zero.** -/
theorem pathValue_nonpos_of_near_ends {u : ℕ → parametrisedModuli H K T c F d a z}
    {L : ℝ → Form M} {f₀ : OrientedFrame o} {k : M → ℍ[ℝ]} (hk : k ∈ gaugeGroup M)
    (hL : ∀ t, IsConnection (L t))
    (hend : IsExpSmall f₀ (Ici 0) fun t => (0, L t - gaugeTransform e k (d.rep z)))
    (r : ℕ → ℝ) (hnear : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ t in atTop, ∀ i x,
      ‖(u n).1.2 (t, x) i - L (t + r n) i x‖ ≤ ε) :
    pathValue P π f (d.rep a) (gaugeTransform e k (d.rep z)) ≤ 0 := by
  obtain ⟨R, hR, heq⟩ := exists_radius_perturbedChernSimons_eq P π
  obtain ⟨n, hn⟩ := (hnear R hR).exists
  obtain ⟨B, g, hg, hB, hline, hFB⟩ := (u n).2.2
  have hz := rep_mem_criticalSet d z
  rw [pathValue, hinv k hk _ hz.1, ← heq _ hz g hg k hk fun i x => ?_, ← hinv g hg _ hz.1]
  · exact hindex _ (u n).2.1 g hg B hB hline
  refine le_of_tendsto (((tendsto_form_of_isExpSmall hB.1
    (isConnection_gaugeTransform e hg hz.1) (s := id) (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
    hB.2.2.2.2 i x).sub
    (tendsto_form_of_isExpSmall hL (isConnection_gaugeTransform e hk hz.1)
      (l := atTop) (s := fun t : ℝ => t + r n) ?_ ?_ hend i x)).norm)
    (hn.mono fun t ht => by simpa [← hFB] using ht i x)
  · exact (eventually_ge_atTop (-r n)).mono fun t ht => mem_Ici.2 (by linarith)
  · exact tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)

include hinv hindex hone hleast hindexOne hkernel

/-- **The pieces of points broken before.**  Near a moving trajectory spliced to a solution at one
parameter the common end is of an irreducible class, the trajectory has index one and the solution
read from the representative is exceptional: the hypothesis of `exists_brokenHalfLines` on limits
broken before. -/
theorem pieces_of_leftBroken_contraction {R : ℝ}
    (hF : ∀ r a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F r p.1) p.2 a b)
    (hFT : ∀ r t, R ≤ |t| → F r t = e)
    (hred : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
      ¬ IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
        2 ≤ pathValue P π f p q)
    (u : ℕ → parametrisedModuli H K T c F d a z) (S : ℕ → ℝ) (L L' : ℝ → Form M) :
    ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ k ∈ gaugeGroup M,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
      (∃ t, L t ≠ d.rep a) → InstantonFloer.Closed.IsFlowLine P π (d.rep a) η L →
      IsPathSolution e (F r₀) (contractionGradient H K T c r₀) η
        (gaugeTransform e k (d.rep z)) L' →
      (∀ j v, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv v
        (formVelocity^[j] (fun t i y => (u n).1.2 (t, y) i) t i) y -
          e.iteratedDeriv v (formVelocity^[j]
            (fun q => preglue η L L' (S n / 2) (q + S n / 2)) t i) y‖ ≤ ε) →
      ∃ b, ∃ h ∈ gaugeGroup M, η = gaugeTransform e h (d.rep b) ∧ HasIndexOne P π L ∧
        (r₀, fun t => gaugeTransform (F r₀ t) (fun y => star (h y)) (L' t)) ∈
          exceptionalSolutions H K T c F d b z := by
  intro r₀ hr₀ η hη k hk _ _ hmove hL hL' hnear
  have ha := rep_mem_criticalSet d a
  have hz := rep_mem_criticalSet d z
  have hγ := gaugeTransform_mem_criticalSet P π hk hz
  have htot := pathValue_nonpos_of_near_ends hinv hindex hk hL'.1 hL'.2.2.2.2 (fun _ => 0)
    fun ε hε => (hnear 0 [] ε hε).mono fun n hn => by
      filter_upwards [eventually_ge_atTop (1 - S n / 2)] with t ht i x
      have hn' : ‖(u n).1.2 (t, x) i - preglue η L L' (S n / 2) (t + S n / 2) i x‖ ≤ ε := hn t i x
      rw [preglue_of_ge _ _ _ _ (show 1 ≤ t + S n / 2 by linarith), add_sub_cancel_right] at hn'
      rwa [add_zero]
  have h₁ := hone _ ha _ hη L hL (perturbedChernSimons_lt_of_ne_left hL ha.1 hη.1 hmove)
  have h₂ := hleast _ hr₀ _ hη _ hγ L' hL'
  simp only [pathValue] at htot h₁ h₂
  have hirr : IsIrreducible e η := by_contra fun hn => by
    have h := hred _ ha (isIrreducible_rep d a) _ hη hn L hL
    simp only [pathValue] at h
    linarith
  obtain ⟨b, h, hh, rfl⟩ := exists_rep_gauge_eq d hη hirr
  have hs := star_mem_gaugeGroup hh
  have hks := mul_mem_gaugeGroup hk hs
  refine ⟨b, h, hh, rfl, hindexOne _ ha (isIrreducible_rep d a) _ hη hirr L hL
    (by simp only [pathValue]; linarith), hr₀, _, hks, ?_⟩
  have hsol := isPathSolution_gaugeTransform (hF r₀) (hFT r₀) hs
    (fun t B hB => contractionGradient_gaugeTransform H K T c hs r₀ t hB) hη.1 hγ.1 hL'
  rw [gaugeTransform_star_gaugeTransform hh, ← gaugeTransform_mul e hk hs] at hsol
  refine ⟨hsol, hkernel _ hr₀ _ (rep_mem_criticalSet d b) (isIrreducible_rep d b) _
    (gaugeTransform_mem_criticalSet P π hks hz)
    (isIrreducible_gaugeTransform (isIrreducible_rep d z) hks) _ hsol ?_⟩
  rw [gaugeTransform_mul e hk hs, ← gaugeTransform_star_gaugeTransform (e := e) hh (d.rep b),
    pathValue_gaugeTransform hinv hs hη.1 hγ.1]
  simp only [pathValue]
  linarith

/-- **The pieces of points broken after.**  Near a solution at one parameter spliced to a moving
trajectory the common end is of an irreducible class, the solution is exceptional and the
trajectory read from the representative has index one: the hypothesis of `exists_brokenHalfLines`
on limits broken after. -/
theorem pieces_of_rightBroken_contraction
    (hred : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ p ∈ criticalSet P π, IsIrreducible e p →
      ∀ q ∈ criticalSet P π, ¬ IsIrreducible e q → ∀ w,
        IsPathSolution e (F r) (contractionGradient H K T c r) p q w → 0 ≤ pathValue P π f p q)
    (u : ℕ → parametrisedModuli H K T c F d a z) (S : ℕ → ℝ) (L L' : ℝ → Form M) :
    ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ k ∈ gaugeGroup M,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
      (∃ t, L' t ≠ gaugeTransform e k (d.rep z)) →
      IsPathSolution e (F r₀) (contractionGradient H K T c r₀) (d.rep a) η L →
      InstantonFloer.Closed.IsFlowLine P π η (gaugeTransform e k (d.rep z)) L' →
      (∀ j v, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv v
        (formVelocity^[j] (fun t i y => (u n).1.2 (t, y) i) t i) y -
          e.iteratedDeriv v (formVelocity^[j]
            (fun q => preglue η L L' (S n / 2) (q - S n / 2)) t i) y‖ ≤ ε) →
      ∃ b, ∃ h ∈ gaugeGroup M, η = gaugeTransform e h (d.rep b) ∧
        (r₀, L) ∈ exceptionalSolutions H K T c F d a b ∧
        HasIndexOne P π fun t => gaugeTransform e (fun y => star (h y)) (L' t) := by
  intro r₀ hr₀ η hη k hk _ _ hmove hL hL' hnear
  have ha := rep_mem_criticalSet d a
  have hz := rep_mem_criticalSet d z
  have hγ := gaugeTransform_mem_criticalSet P π hk hz
  have htot := pathValue_nonpos_of_near_ends hinv hindex hk hL'.1 hL'.2.2.2.2 (fun n => -S n)
    fun ε hε => (hnear 0 [] ε hε).mono fun n hn => by
      filter_upwards [eventually_ge_atTop (1 + S n / 2)] with t ht i x
      have hn' : ‖(u n).1.2 (t, x) i - preglue η L L' (S n / 2) (t - S n / 2) i x‖ ≤ ε := hn t i x
      rw [preglue_of_ge _ _ _ _ (show 1 ≤ t - S n / 2 by linarith),
        show t - S n / 2 - S n / 2 = t + -S n by ring] at hn'
      exact hn'
  have h₁ := hone _ hη _ hγ L' hL' (perturbedChernSimons_lt_of_ne_right hL' hη.1 hγ.1 hmove)
  have h₂ := hleast _ hr₀ _ ha _ hη L hL
  simp only [pathValue] at htot h₁ h₂
  have hirr : IsIrreducible e η := by_contra fun hn => by
    have h := hred _ hr₀ _ ha (isIrreducible_rep d a) _ hη hn L hL
    simp only [pathValue] at h
    linarith
  obtain ⟨b, h, hh, rfl⟩ := exists_rep_gauge_eq d hη hirr
  have hs := star_mem_gaugeGroup hh
  have hks := mul_mem_gaugeGroup hk hs
  refine ⟨b, h, hh, rfl, ⟨hr₀, h, hh, hL, hkernel _ hr₀ _ ha (isIrreducible_rep d a) _ hη hirr L
    hL (by simp only [pathValue]; linarith)⟩, ?_⟩
  have hline := isFlowLine_gaugeTransform hs hη.1 hγ.1 hL'
  rw [gaugeTransform_star_gaugeTransform hh, ← gaugeTransform_mul e hk hs] at hline
  refine hindexOne _ (rep_mem_criticalSet d b) (isIrreducible_rep d b) _
    (gaugeTransform_mem_criticalSet P π hks hz)
    (isIrreducible_gaugeTransform (isIrreducible_rep d z) hks) _ hline ?_
  rw [gaugeTransform_mul e hk hs, ← gaugeTransform_star_gaugeTransform (e := e) hh (d.rep b),
    pathValue_gaugeTransform hinv hs hη.1 hγ.1]
  simp only [pathValue]
  linarith

end FarTopology.InstantonClosed

end
