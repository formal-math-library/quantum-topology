import Canon.FoamCategories.Kirby.FramedTube
import Canon.Lemmas.Checks.CableSeries.FirstCoefficient
import Canon.Lemmas.Checks.CableSeries.LowestTerm
import Canon.Lemmas.Checks.CableSeries.Surgery

/-!
# The series of a plumbed knot need not have an expansion at `q = 1`

A negative definite plumbed knot has a series `½ ∑ f_m (x^{m/2} - x^{-m/2})` whose Laplace
transforms are the q-series of its surgeries.  For torus knots the `f_m` have at `q = e^h` the
expansions in powers of `h` that the coloured Jones polynomials give.  This file shows that other
plumbed knots have no such series at all: for the fibre over the second node of `cableTree`, on
paper the `(5, 36)`-cable of the trefoil, the coefficient `f_1` diverges at `q = 1`.

## Main results

* `Checks.CableSeries.exists_plumbedKnot_not_hasExpExpansion`: the knot.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Plumbing GukovManolescu Filter Topology

noncomputable section

namespace Checks.CableSeries

/-- The series `½ ∑ f_m (x^{m/2} - x^{-m/2})` has coefficients in `2^{-c} q^d ℤ((q))`, and its
Laplace transforms are the q-series of the surgeries on the fibre over `v`, whose graph framing is
`k`: the property that `GukovManolescu.exists_series_of_isPlumbedKnot` claims of some `f`. -/
def HasSurgeryFormula {s : ℕ} (Γ : Graph s) (v : Fin s) (k : ℤ) (f : ℤ → HahnSeries ℚ ℚ) : Prop :=
  (∃ (c : ℕ) (d : ℚ), ∀ m : ℤ, Odd m → 0 < m → IsTwoPowerIntegral c d (f m)) ∧
    ∀ (p : ℤ) (r : ℕ), p ≠ 0 → 0 < r → IsCoprime p (r : ℤ) →
      ∀ (n : ℕ) (w : Fin (n + 1) → ℤ), (Γ.attachChain v w).IsNegativeDefinite →
        ChernSimons.IsSurgeryChain (p - r * k) r (List.ofFn w) →
        ∃ (β : (Fin (s + (n + 1)) → ℤ) → ℚ) (ε : ℤˣ) (e₀ : ℚ),
          (∀ a, (Γ.attachChain v w).IsSpinCLabel a → ∃ i : ℤ, β a = i + ((r : ℚ) - 1) / 2) ∧
          (∀ a a', (Γ.attachChain v w).IsSpinCLabel a → (Γ.attachChain v w).IsSpinCLabel a' →
            ((∃ i : ℤ, β a - β a' = p * i) ↔ (Γ.attachChain v w).SameSpinCLabel a a')) ∧
          (∀ i : ℤ, ∃ a, (Γ.attachChain v w).IsSpinCLabel a ∧
            ∃ j : ℤ, β a = i + ((r : ℚ) - 1) / 2 + p * j) ∧
          ∀ a, (Γ.attachChain v w).IsSpinCLabel a →
            IsLaplaceDefined p r (β a) (surgerySeries r (antisymmetrization f)) ∧
            ∀ e : ℚ, (Γ.attachChain v w).zhatCoeff a e = ((ε : ℤ) : ℚ) *
              laplaceCoeff p r (β a) (surgerySeries r (antisymmetrization f)) (e - e₀)

/-- The antisymmetrization is odd. -/
theorem antisymmetrization_neg (f : ℤ → HahnSeries ℚ ℚ) (k : ℤ) :
    antisymmetrization f (-k) = -antisymmetrization f k := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · simp [antisymmetrization, h, not_lt.2 h.le]
  · simp [antisymmetrization]
  · simp [antisymmetrization, h, not_lt.2 h.le]

/-- The antisymmetrization has only odd powers of `x^{1/2}`. -/
theorem antisymmetrization_even (f : ℤ → HahnSeries ℚ ℚ) (k : ℤ) (hk : Even k) :
    antisymmetrization f k = 0 := by
  simp [antisymmetrization, Int.not_odd_iff_even.2 hk]

/-- The series of the second node has the surgery formula. -/
theorem hasSurgeryFormula_cableTree {ψ : ℤ → HahnSeries ℚ ℚ} (hψ : IsCableSeries ψ) :
    HasSurgeryFormula cableTree 4 180 fun m => (2 : ℚ) • ψ m := by
  obtain ⟨K, U, hU, hK⟩ := exists_isPlumbedKnotComplement_cable
  refine ⟨⟨9, _, fun m _ _ => Graph.isTwoPowerIntegral_two_smul isNegativeDefinite_cableTree
    isUnit_det_cableTree (Or.inl rfl) hψ m⟩, fun p r hp hr hpr n w hneg hcoef => ?_⟩
  rw [Graph.antisymmetrization_two_smul isUnit_det_cableTree hψ]
  rw [← hU] at hcoef
  exact Graph.surgery_formula isNegativeDefinite_cableTree isUnit_det_cableTree (Or.inl rfl) hψ hp
    hr hpr w hneg (hK.eq_seifertCoefficient isUnit_det_cableTree.ne_zero hr hcoef)

/-- A series with the surgery formula has the transforms of the slopes `-1 / (n + 1)`. -/
theorem HasSurgeryFormula.exists_laplaceCoeff {f : ℤ → HahnSeries ℚ ℚ}
    (hf : HasSurgeryFormula cableTree 4 180 f) (n : ℕ) : ∃ (i : ℤ) (ε : ℤˣ) (e₀ : ℚ),
      IsLaplaceDefined (-1) (n + 1) (i + (((n + 1 : ℕ) : ℚ) - 1) / 2)
        (surgerySeries (n + 1) (antisymmetrization f)) ∧
      ∀ e, (cableTree.attachChain 4 (slopeChain n)).zhatCoeff
        (fun j => ((cableTree.attachChain 4 (slopeChain n)).degree j : ℤ)) e = ((ε : ℤ) : ℚ) *
          laplaceCoeff (-1) (n + 1) (i + (((n + 1 : ℕ) : ℚ) - 1) / 2)
            (surgerySeries (n + 1) (antisymmetrization f)) (e - e₀) := by
  obtain ⟨β, ε, e₀, hβ, -, -, h⟩ := hf.2 (-1) (n + 1) (by norm_num) n.succ_pos
    isCoprime_one_left.neg_left n (slopeChain n) (isNegativeDefinite_attachChain n)
    (isSurgeryChain_slopeChain n)
  have ha : (cableTree.attachChain 4 (slopeChain n)).IsSpinCLabel
      fun j => ((cableTree.attachChain 4 (slopeChain n)).degree j : ℤ) := fun _ => Int.ModEq.refl _
  obtain ⟨i, hi⟩ := hβ _ ha
  refine ⟨i, ε, e₀, ?_⟩
  rw [← hi]
  exact h _ ha

/-- **No series with expansions.**  A series with the surgery formula for the tree of the cable has
a coefficient without an expansion in powers of `h` at `q = e^h`. -/
theorem HasSurgeryFormula.exists_not_hasExpExpansion {f : ℤ → HahnSeries ℚ ℚ}
    (hf : HasSurgeryFormula cableTree 4 180 f) :
    ∃ k, ∀ a, ¬ HasExpExpansion (antisymmetrization f k) a := by
  by_contra hcon
  obtain ⟨ψ, hψ⟩ := Graph.exists_plumbingSeries cableTree 4 isNegativeDefinite_cableTree
    isUnit_det_cableTree 1 0
  have hg := hasSurgeryFormula_cableTree hψ
  have hψf := Graph.antisymmetrization_two_smul isUnit_det_cableTree hψ
  have hψ1 : ψ 1 ≠ 0 := fun h => by
    have := coeff_cableExponent hψ 0
    rw [h, HahnSeries.coeff_zero] at this
    norm_num at this
  have hgrow : ∀ {f : ℤ → HahnSeries ℚ ℚ}, HasSurgeryFormula cableTree 4 180 f →
      ∃ C : ℚ, 0 ≤ C ∧ ∀ (k : ℤ) (e : ℚ), (antisymmetrization f k).coeff e ≠ 0 →
        -(C * (k ^ 2 + 1)) ≤ e := fun {f} hf => by
    obtain ⟨i, -, -, h, -⟩ := hf.exists_laplaceCoeff 0
    exact Disproofs.GukovManolescu.exists_growth_of_isLaplaceDefined
      (antisymmetrization_neg f) (antisymmetrization_even f) (Nat.succ_pos 0) h
  obtain ⟨C, hC, hC'⟩ := hgrow hf
  obtain ⟨D, hD, hD'⟩ := hgrow hg
  have hψo := antisymmetrization_neg fun m => (2 : ℚ) • ψ m
  have hψe := antisymmetrization_even fun m => (2 : ℚ) • ψ m
  rw [hψf] at hD' hψo hψe
  obtain ⟨m, κ, δ, h⟩ := exists_lowest_relation hC hD hC' hD' (antisymmetrization_neg f)
    (antisymmetrization_even f) hψo hψe hψ1 fun r hr => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      obtain ⟨j, ε, e₀, -, h₁⟩ := hf.exists_laplaceCoeff n
      obtain ⟨i, η, e₁, -, h₂⟩ := hg.exists_laplaceCoeff n
      rw [hψf] at h₂
      refine ⟨i, j, ((η : ℤ) : ℚ) * ((ε : ℤ) : ℚ), e₀ - e₁,
        mul_ne_zero (by exact_mod_cast η.ne_zero) (by exact_mod_cast ε.ne_zero), fun e => ?_⟩
      have h3 := (h₂ (e + e₀)).symm.trans (h₁ (e + e₀))
      have hη : ((η : ℤ) : ℚ) * ((η : ℤ) : ℚ) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
      rw [add_sub_cancel_right, add_sub_assoc] at h3
      rw [mul_assoc, ← h3, ← mul_assoc, hη, one_mul]
  obtain ⟨a, ha⟩ : ∃ a, HasExpExpansion (antisymmetrization f m) a := by
    by_contra hno
    exact hcon ⟨m, fun a ha => hno ⟨a, ha⟩⟩
  exact false_of_lowest_relation ha (fun t ht => (hasSum_first hψ ht).summable) (tendsto_first hψ) h

/-- **A plumbed knot without a series with expansions.**  There is a negative definite plumbed knot,
on paper the `(5, 36)`-cable of the trefoil, for which

* some series `½ ∑ f_m (x^{m/2} - x^{-m/2})` has the surgery formula, and its coefficient `f_1`
  diverges as `q` goes to `1` from below;
* no series with the surgery formula has expansions in powers of `h` at `q = e^h` for all its
  coefficients, so none has the boundary value that the coloured Jones polynomials give. -/
theorem exists_plumbedKnot_not_hasExpExpansion :
    ∃ (s : ℕ) (Γ : Graph s) (v : Fin s)
      (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (U : Knot.Tube K.toLink), Γ.IsNegativeDefinite ∧ K.IsFramedBy U ∧
      FurtherTheory.IsPlumbedKnotComplement (Γ.attachChain v ![0]) (Fin.last s)
        (Manifold.sphereOrientation 3) U ∧
      (∃ f, HasSurgeryFormula Γ v (K.framing 0) f ∧
        Tendsto (evalExp (f 1) : ℝ → ℝ) (𝓝[<] 0) atBot) ∧
      ∀ f, HasSurgeryFormula Γ v (K.framing 0) f →
        ∃ k, ∀ a, ¬ HasExpExpansion (antisymmetrization f k) a := by
  obtain ⟨K, U, hU, hK⟩ := exists_isPlumbedKnotComplement_cable
  obtain ⟨ψ, hψ⟩ := Graph.exists_plumbingSeries cableTree 4 isNegativeDefinite_cableTree
    isUnit_det_cableTree 1 0
  refine ⟨9, cableTree, 4, ⟨K, fun _ => 180⟩, U, isNegativeDefinite_cableTree,
    fun i => Fin.fin_one_eq_zero i ▸ hU, hK, ⟨_, hasSurgeryFormula_cableTree hψ, ?_⟩,
    fun f hf => hf.exists_not_hasExpExpansion⟩
  have e : evalExp ((2 : ℚ) • ψ 1) = fun h : ℝ => 2 * evalExp (ψ 1) h := funext fun h => by
    rw [evalExp_eq_tsum_exp, evalExp_eq_tsum_exp, ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    push_cast
    ring
  rw [e]
  exact (tendsto_first hψ).const_mul_atBot two_pos

end Checks.CableSeries

end
