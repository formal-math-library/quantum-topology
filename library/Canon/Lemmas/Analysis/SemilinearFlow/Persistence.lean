/-
Bounded solutions of semilinear equations persist.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.GreenOperator
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Bounded solutions persist

Let `D` be a diagonal operator on a Hilbert space and `M` a map of bounded paths, which need not act
at each time separately.  If the linearised equation, together with finitely many conditions, has
exactly one solution for all data, then near a bounded solution of `z' + D z + M z = 0` which
satisfies the conditions there is exactly one such solution for every map near `M`.

## Main results

* `SemilinearFlow.exists_solutionOperator`: linear equations with conditions.
* `SemilinearFlow.exists_forall_existsUnique_solution`: solutions persist.
* `SemilinearFlow.exists_forall_eventually_existsUnique`: the same for maps which tend to a limit.
* `SemilinearFlow.exists_forall_existsUnique_linear`: so do the linearised equations.
-/

open Filter Function Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction NNReal

noncomputable section

namespace SemilinearFlow

variable {ι H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}
  (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {A : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
  {ℓ : (ℝ →ᵇ H) →L[ℝ] V}
  (h : ∀ (f : ℝ →ᵇ H) v₀, ∃! v : ℝ →ᵇ H, IsSolution b lam (f - A v) v ∧ ℓ v = v₀)
include hfin h

/-- **The solutions of a linear equation with conditions** depend continuously on the data. -/
theorem exists_solutionOperator : ∃ S : (ℝ →ᵇ H) × V →L[ℝ] (ℝ →ᵇ H),
    ∀ (f : ℝ →ᵇ H) v₀ v, S (f, v₀) = v ↔ IsSolution b lam (f - A v) v ∧ ℓ v = v₀ := by
  obtain ⟨m, G, hG, -⟩ := exists_green (b := b) hfin
  set T : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) × V :=
    (ContinuousLinearMap.id ℝ (ℝ →ᵇ H) - m • G + A ∘L G).prod (ℓ ∘L G)
  have hT {g : ℝ →ᵇ H} {f : ℝ →ᵇ H} {v₀ : V} (hg : T g = (f, v₀)) :
      IsSolution b lam (f - A (G g)) (G g) ∧ ℓ (G g) = v₀ := by
    have h1 : g - m • G g + A (G g) = f := congrArg Prod.fst hg
    refine ⟨?_, congrArg Prod.snd hg⟩
    convert (hG g _).2 rfl using 1
    rw [← h1]
    funext t
    simp
  have hbij : Bijective T := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun g hg => ?_, fun ⟨f, v₀⟩ => ?_⟩
    · have h1 : G g = 0 := (h 0 0).unique (hT hg) ⟨fun k t => by
        simpa using hasDerivAt_const t (0 : ℝ), map_zero ℓ⟩
      have h2 : g - m • G g + A (G g) = 0 := congrArg Prod.fst hg
      simpa [h1] using h2
    · obtain ⟨v, ⟨hv, hv₀⟩, -⟩ := h f v₀
      have h1 : G (f - A v + m • v) = v := (hG _ _).1 (by
        convert hv using 1
        funext t
        simp)
      refine ⟨f - A v + m • v, Prod.ext ?_ ?_⟩
      · show f - A v + m • v - m • G _ + A (G _) = f
        rw [h1]
        abel
      · show ℓ (G _) = v₀
        rw [h1, hv₀]
  set T' := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2)
  have h1 (f : ℝ →ᵇ H) (v₀ : V) := hT (g := T'.symm (f, v₀)) (T'.apply_symm_apply (f, v₀))
  exact ⟨G ∘L (T'.symm : (ℝ →ᵇ H) × V →L[ℝ] (ℝ →ᵇ H)), fun f v₀ v =>
    ⟨fun hv => hv ▸ h1 f v₀, fun hv => (h f v₀).unique (h1 f v₀) hv⟩⟩

/-- **Solutions persist.**  The map `M` of bounded paths has nearly the derivative `A` near the path
`z₀`, and the conditions `κ` have nearly the derivative `ℓ` there.  If `z₀` is nearly a solution,
there is exactly one solution near it. -/
theorem exists_forall_existsUnique_solution : ∃ η > 0, ∀ (z₀ g₀ : ℝ →ᵇ H) (r : ℝ)
    (M : (ℝ →ᵇ H) → (ℝ →ᵇ H)) (κ : (ℝ →ᵇ H) → V), 0 ≤ r → IsSolution b lam (-g₀) z₀ →
      (∀ z ∈ closedBall z₀ r, ∀ z' ∈ closedBall z₀ r, ‖M z - M z' - A (z - z')‖ ≤ η * ‖z - z'‖ ∧
        ‖κ z - κ z' - ℓ (z - z')‖ ≤ η * ‖z - z'‖) → ‖M z₀ - g₀‖ ≤ η * r → ‖κ z₀‖ ≤ η * r →
      ∃! z, z ∈ closedBall z₀ r ∧ IsSolution b lam (-M z) z ∧ κ z = 0 := by
  obtain ⟨S, hS⟩ := exists_solutionOperator hfin h
  refine ⟨(2 * ‖S‖ + 2)⁻¹, by positivity, fun z₀ g₀ r M κ hr hz₀ hM hM₀ hκ₀ => ?_⟩
  set η := (2 * ‖S‖ + 2)⁻¹
  have hη : ‖S‖ * η ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hz₀r : z₀ ∈ closedBall z₀ r := mem_closedBall_self hr
  -- the solutions are fixed points
  set Θ : (ℝ →ᵇ H) → (ℝ →ᵇ H) := fun z =>
    z₀ + S (-(M z - g₀ - A (z - z₀)), ℓ (z - z₀) - κ z)
  have hΘ (z : ℝ →ᵇ H) : Θ z = z ↔ IsSolution b lam (-M z) z ∧ κ z = 0 := by
    rw [← eq_sub_iff_add_eq', hS]
    refine and_congr ⟨fun h => ?_, fun h => ?_⟩ (by rw [eq_comm, sub_eq_self])
    · convert h.add hz₀ using 1
      · rw [← BoundedContinuousFunction.coe_neg, ← BoundedContinuousFunction.coe_neg,
          ← BoundedContinuousFunction.coe_sub, ← BoundedContinuousFunction.coe_add]
        congr 1
        abel
      · funext t
        simp
    · convert h.sub hz₀ using 1
      · rw [← BoundedContinuousFunction.coe_neg, ← BoundedContinuousFunction.coe_neg,
          ← BoundedContinuousFunction.coe_sub, ← BoundedContinuousFunction.coe_sub]
        congr 1
        abel
      · rw [BoundedContinuousFunction.coe_sub]
  have hS' {f f' : ℝ →ᵇ H} {v v' : V} {c : ℝ} (hf : ‖f - f'‖ ≤ η * c) (hv : ‖v - v'‖ ≤ η * c) :
      ‖S (f, v) - S (f', v')‖ ≤ 1 / 2 * c := by
    have hc : 0 ≤ c := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (by positivity)
    rw [← map_sub]
    refine (S.le_opNorm _).trans ?_
    calc ‖S‖ * ‖(f, v) - (f', v')‖ ≤ ‖S‖ * (η * c) :=
          mul_le_mul_of_nonneg_left (norm_prod_le_iff.2 ⟨hf, hv⟩) (norm_nonneg S)
      _ = ‖S‖ * η * c := (mul_assoc _ _ _).symm
      _ ≤ 1 / 2 * c := mul_le_mul_of_nonneg_right hη hc
  have hlip (z : ℝ →ᵇ H) (hz : z ∈ closedBall z₀ r) (z' : ℝ →ᵇ H) (hz' : z' ∈ closedBall z₀ r) :
      ‖Θ z - Θ z'‖ ≤ 1 / 2 * ‖z - z'‖ := by
    obtain ⟨h1, h2⟩ := hM z hz z' hz'
    rw [add_sub_add_left_eq_sub]
    have h3 : z - z' = z - z₀ - (z' - z₀) := by abel
    refine hS' (h1.trans_eq' ?_) (h2.trans_eq' ?_)
    · rw [← norm_neg, h3, map_sub]
      congr 1
      abel
    · rw [← norm_neg, h3, map_sub]
      congr 1
      abel
  have h₀ : ‖Θ z₀ - z₀‖ ≤ 1 / 2 * r := by
    have h1 := hS' (f' := 0) (v' := 0) (f := -(M z₀ - g₀)) (v := -κ z₀) (c := r)
      (by rwa [sub_zero, norm_neg]) (by rwa [sub_zero, norm_neg])
    have h2 : S (0, 0) = 0 := map_zero S
    rw [h2, sub_zero] at h1
    simpa [Θ] using h1
  have hmap : MapsTo Θ (closedBall z₀ r) (closedBall z₀ r) := fun z hz => by
    rw [mem_closedBall_iff_norm] at hz ⊢
    have h1 := hlip z (mem_closedBall_iff_norm.2 hz) z₀ hz₀r
    linarith [norm_sub_le_norm_sub_add_norm_sub (Θ z) (Θ z₀) z₀]
  have hc : ContractingWith (1 / 2) (hmap.restrict Θ (closedBall z₀ r) (closedBall z₀ r)) :=
    ⟨NNReal.half_lt_self one_ne_zero, LipschitzWith.of_dist_le_mul fun z z' => by
      simpa [Subtype.dist_eq, dist_eq_norm] using hlip z z.2 z' z'.2⟩
  obtain ⟨z, hz, hz', -⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hmap hz₀r
    (edist_ne_top _ _)
  refine ⟨z, ⟨hz, (hΘ z).1 hz'⟩, fun z' ⟨h1, h2⟩ => ?_⟩
  have h3 := hlip z' h1 z hz
  rw [(hΘ z').2 h2, hz'.eq] at h3
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  linarith

/-- **Solutions persist** when the maps of paths and the conditions change. -/
theorem exists_forall_eventually_existsUnique {ι' : Type*} {l : Filter ι'}
    {M : ι' → (ℝ →ᵇ H) → (ℝ →ᵇ H)} {κ : ι' → (ℝ →ᵇ H) → V} {y g : ℝ →ᵇ H}
    (hy : IsSolution b lam (-g) y)
    (hMy : Tendsto (fun i => M i y) l (𝓝 g)) (hκy : Tendsto (fun i => κ i y) l (𝓝 0))
    (hM : ∀ η > 0, ∃ r > 0, ∀ᶠ i in l, ∀ z ∈ closedBall y r, ∀ z' ∈ closedBall y r,
      ‖M i z - M i z' - A (z - z')‖ ≤ η * ‖z - z'‖ ∧ ‖κ i z - κ i z' - ℓ (z - z')‖ ≤ η * ‖z - z'‖) :
    ∃ r > 0, ∀ s > 0, s ≤ r → ∀ᶠ i in l,
      ∃! z, z ∈ closedBall y s ∧ IsSolution b lam (-M i z) z ∧ κ i z = 0 := by
  obtain ⟨η, hη, h1⟩ := exists_forall_existsUnique_solution hfin h
  obtain ⟨r, hr, h2⟩ := hM η hη
  refine ⟨r, hr, fun s hs hsr => ?_⟩
  have hsη : 0 < η * s := by positivity
  filter_upwards [h2, hMy.eventually (ball_mem_nhds g hsη), hκy.eventually (ball_mem_nhds 0 hsη)]
    with i hi hi₁ hi₂
  have h3 := closedBall_subset_closedBall (x := y) hsr
  exact h1 y g s (M i) (κ i) hs.le hy (fun z hz z' hz' => hi z (h3 hz) z' (h3 hz'))
    (mem_ball_iff_norm.1 hi₁).le (mem_ball_zero_iff.1 hi₂).le

/-- **Linear equations persist** if they have exactly one solution for all data. -/
theorem exists_forall_existsUnique_linear : ∃ η > 0, ∀ (A' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H))
    (ℓ' : (ℝ →ᵇ H) →L[ℝ] V), ‖A' - A‖ ≤ η → ‖ℓ' - ℓ‖ ≤ η → ∀ (f : ℝ →ᵇ H) v₀,
      ∃! v : ℝ →ᵇ H, IsSolution b lam (f - A' v) v ∧ ℓ' v = v₀ := by
  obtain ⟨η, hη, h1⟩ := exists_forall_existsUnique_solution hfin h
  refine ⟨η, hη, fun A' ℓ' hA' hℓ' f v₀ => ?_⟩
  have h2 (r : ℝ) (hf : ‖f‖ ≤ η * r) (hv₀ : ‖v₀‖ ≤ η * r) : ∃! v : ℝ →ᵇ H,
      v ∈ closedBall 0 r ∧ IsSolution b lam (f - A' v) v ∧ ℓ' v = v₀ := by
    have hr : 0 ≤ r := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) hη
    have h2 := h1 0 0 r (fun v => A' v - f) (fun v => ℓ' v - v₀) hr (fun k t => by
      simpa using hasDerivAt_const t (0 : ℝ)) (fun z _ z' _ => ⟨?_, ?_⟩) (by simpa) (by simpa)
    · simpa only [BoundedContinuousFunction.coe_sub, neg_sub, sub_eq_zero] using h2
    · rw [sub_sub_sub_cancel_right, ← map_sub, ← sub_apply]
      exact (A' - A).le_of_opNorm_le hA' _
    · rw [sub_sub_sub_cancel_right, ← map_sub, ← sub_apply]
      exact (ℓ' - ℓ).le_of_opNorm_le hℓ' _
  have h3 (r : ℝ) : ∃ r', r ≤ r' ∧ ‖f‖ ≤ η * r' ∧ ‖v₀‖ ≤ η * r' := by
    refine ⟨max r (max (‖f‖ / η) (‖v₀‖ / η)), le_max_left _ _, ?_, ?_⟩
    · rw [← div_le_iff₀' hη]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [← div_le_iff₀' hη]
      exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨r, -, hf, hv₀⟩ := h3 0
  obtain ⟨v, ⟨-, hv⟩, -⟩ := h2 r hf hv₀
  refine ⟨v, hv, fun v' hv' => ?_⟩
  obtain ⟨r, hr, hf, hv₀⟩ := h3 (max ‖v‖ ‖v'‖)
  exact (h2 r hf hv₀).unique ⟨mem_closedBall_zero_iff.2 ((le_max_right _ _).trans hr), hv'⟩
    ⟨mem_closedBall_zero_iff.2 ((le_max_left _ _).trans hr), hv⟩

end SemilinearFlow
