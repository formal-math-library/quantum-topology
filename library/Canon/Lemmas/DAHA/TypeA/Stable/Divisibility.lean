/-
The pairings along torus words are multiples of the value of the Macdonald polynomial.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.TorusExpansion
import Canon.Lemmas.DAHA.TypeA.Stable.SymmetricWords
import Canon.Lemmas.DAHA.TypeA.Stable.TorusOperators

/-!
# Divisibility of the pairings

## Main results

* `DAHA.TypeA.eq_of_eval_rank_eq`: a polynomial in `a = t^N` is fixed by its values at large `N`.
* `DAHA.TypeA.MacdonaldData.value_mul_comm`: the duality of the values.
* `DAHA.TypeA.MacdonaldData.exists_torusExpansion_base`: the expansion of the column `(1, 0)`.
* `DAHA.TypeA.MacdonaldData.torusPairing_swap`: the symmetry of `(m, k)` and `(k, m)`.
* `DAHA.TypeA.MacdonaldData.dvd_torusPairing_base`,
  `DAHA.TypeA.MacdonaldData.dvd_torusPairing_twist`:
  the value of `P_λ` divides the pairings.
-/

noncomputable section

open Polynomial

namespace DAHA.TypeA

variable {K : Type*} [Field K]

/-- A polynomial in `a = t^N` is fixed by its values for large `N`. -/
theorem eq_of_eval_rank_eq {q v : Kˣ} (hgen : IndependentParameters q v) {P Q : K[X]}
    (n₀ : ℕ)
    (h : ∀ n, n₀ ≤ n → P.eval (((v : K) ^ 2) ^ (n + 1)) = Q.eval (((v : K) ^ 2) ^ (n + 1))) :
    P = Q :=
  rankPolynomial_ext (ℓ := n₀ + 1) hgen fun n hn => h n (by omega)

/-- A product of stable families is stable. -/
theorem IsStable.mul {A : Subring K} {v : Kˣ} {ℓ ℓ' m : ℕ} {F G : Family K}
    (hF : IsStable A v ℓ m F) (hG : IsStable A v ℓ' m G) :
    IsStable A v (max ℓ ℓ') m (F * G) := by
  obtain ⟨f, hf, hf'⟩ := hF
  obtain ⟨g, hg, hg'⟩ := hG
  refine ⟨f * g, mul_mem hf hg, fun n hn => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, hf' n (by omega), hg' n (by omega)]

/-- The empty partition has no column. -/
theorem colLen_bot : (⊥ : YoungDiagram).colLen 0 = 0 := by
  simp [YoungDiagram.colLen_eq_card, YoungDiagram.col]

namespace MacdonaldData

variable {c v : Kˣ} (D : MacdonaldData c v)

/-- The duality `P_μ(κ) P_κ(0) = P_κ(μ) P_μ(0)`. -/
theorem value_mul_comm (hgen : IndependentParameters (c ^ 2) v) (μ κ : YoungDiagram) :
    D.value κ μ * D.value ⊥ κ = D.value μ κ * D.value ⊥ μ := by
  refine eq_of_eval_rank_eq hgen (μ.card + κ.card) fun n hn => ?_
  have hμ : μ.colLen 0 ≤ n + 1 := (colLen_le_card μ).trans (by omega)
  have hκ : κ.colLen 0 ≤ n + 1 := (colLen_le_card κ).trans (by omega)
  have key : ∀ {α β : YoungDiagram}, α.colLen 0 ≤ n + 1 → β.colLen 0 ≤ n + 1 →
      scaledEvaluation n (c ^ 2) 1 v (yLaurent (D.poly α n) * scaledOfLaurent (D.poly β n)) =
        ((v ^ (-((n : ℤ) * α.card)) * v ^ (-((n : ℤ) * β.card)) : Kˣ) : K) *
          (D.value β α * D.value ⊥ β).eval (((v : K) ^ 2) ^ (n + 1)) := fun {α β} hα hβ => by
    rw [evaluation_mul_ofLaurent, D.eigen β n hβ _ (D.isMacdonald α n hα).symmetric, map_smul,
      smul_eq_mul, spectralEval_eq_mul_rowEval _ _ _ (D.degree α n hα), D.value_eq β α n hβ hα,
      D.evalRho_poly hβ, Units.val_mul, Polynomial.eval_mul]
    ring
  have h := evaluation_yLaurent_mul_ofLaurent_comm (q := c ^ 2) (e := 1) hgen.sq_ne_one
    (D.isMacdonald μ n hμ).symmetric (D.isMacdonald κ n hκ).symmetric
  rw [key hμ hκ, key hκ hμ, mul_comm (v ^ (-((n : ℤ) * κ.card)))] at h
  exact mul_left_cancel₀ (Units.ne_zero _) h

/-- The expansion of the column `(1, 0)`, and its pairings. -/
theorem exists_torusExpansion_base (hgen : IndependentParameters (c ^ 2) v)
    (lam ν : YoungDiagram) :
    ∃ θ, D.IsTorusExpansion lam 1 0 ν θ ∧ ∀ μ,
      D.torusPairing θ μ = D.value μ lam * D.value μ ν * D.value ⊥ μ := by
  obtain ⟨θ, hd, n₀, hn₀⟩ := D.expand (D.poly lam * D.poly ν) _ (lam.card + ν.card)
    ((D.stable lam).mul (D.stable ν)) fun n hn => by
      push_cast
      exact mul_mem_degreePart (D.degree lam n (by omega)) (D.degree ν n (by omega))
  refine ⟨θ, ⟨fun κ hκ => by rw [hd κ hκ, one_mul], max n₀ (lam.card + ν.card),
    fun n hn g h0 h1 => ?_⟩, fun μ => ?_⟩
  · have hlam : lam.colLen 0 ≤ n + 1 := (colLen_le_card lam).trans (by omega)
    have hg : tauWord n c v g (scaledOfLaurent (D.poly lam n)) = scaledOfLaurent (D.poly lam n) :=
      (scalarTauWord_ofLaurent_eq (h := 1)
        (by rw [mul_one, sq] : c * c * 1 = c ^ 2) (D.isMacdonald lam n hlam).symmetric
        (by simpa using h0) (by simpa using h1)).trans (by rw [map_one]; rfl)
    rw [hg, polynomialRep_ofLaurent, zero_mul, mul_zero, pow_zero, Units.val_one, one_smul]
    exact hn₀ n (le_of_max_le_left hn)
  · refine eq_of_eval_rank_eq hgen (max n₀ (lam.card + ν.card + μ.card)) fun n hn => ?_
    have hμ : μ.colLen 0 ≤ n + 1 := (colLen_le_card μ).trans (by omega)
    have hlam : lam.colLen 0 ≤ n + 1 := (colLen_le_card lam).trans (by omega)
    have hν : ν.colLen 0 ≤ n + 1 := (colLen_le_card ν).trans (by omega)
    have h := congrArg (rowEval (c ^ 2) v μ.rowLen) (hn₀ n (le_of_max_le_left hn))
    rw [Pi.mul_apply, map_mul, D.value_eq μ lam n hμ hlam, D.value_eq μ ν n hμ hν,
      Finsupp.sum, map_sum] at h
    rw [torusPairing, Finsupp.sum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_mul, h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    have hκ' : κ.colLen 0 ≤ n + 1 := (colLen_le_card κ).trans (by rw [hd κ hκ]; omega)
    rw [map_smul, D.value_eq μ κ n hμ hκ', D.value_mul_comm hgen μ κ, smul_eq_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, mul_assoc]

/-- The value of `P_λ` divides the pairings of the column `(1, 0)`. -/
theorem dvd_torusPairing_base (hgen : IndependentParameters (c ^ 2) v) (lam : YoungDiagram)
    (μ : YoungDiagram) (ν : YoungDiagram) :
    D.value ⊥ lam ∣ D.value μ lam * D.value μ ν * D.value ⊥ μ := by
  rw [mul_right_comm, D.value_mul_comm hgen lam μ]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-- Multiplication by `h_1` in the values. -/
theorem exists_mul_familySeries_one (hgen : IndependentParameters (c ^ 2) v) (μ : YoungDiagram) :
    ∃ k : YoungDiagram →₀ K, ∀ κ,
      (Polynomial.C ((1 - (v : K) ^ 2) * rowShift (c ^ 2) v κ) + (1 - Polynomial.X)) *
          (D.value κ μ * D.value ⊥ κ) =
        k.sum fun i x => Polynomial.C x * (D.value κ i * D.value ⊥ κ) := by
  obtain ⟨k, hd, n₀, hn₀⟩ := D.expand (D.poly μ * familySeries v 1) _ (μ.card + 1)
    ((D.stable μ).mul (ℓ' := 0) ⟨_, familySeries_mem ⊤ v 0 1, fun n _ => rfl⟩) fun n hn => by
      push_cast
      exact mul_mem_degreePart (D.degree μ n (by omega)) ((familySeries_mem_degreePart v 1 n))
  refine ⟨k, fun κ => eq_of_eval_rank_eq hgen (max n₀ (μ.card + 1 + κ.card)) fun n hn => ?_⟩
  have hμ : μ.colLen 0 ≤ n + 1 := (colLen_le_card μ).trans (by omega)
  have hκ : κ.colLen 0 ≤ n + 1 := (colLen_le_card κ).trans (by omega)
  have h := congrArg (rowEval (c ^ 2) v κ.rowLen) (hn₀ n (le_of_max_le_left hn))
  rw [Pi.mul_apply, map_mul, D.value_eq κ μ n hκ hμ, rowEval_familySeries_one _ _ _ hκ,
    Finsupp.sum, map_sum] at h
  simp only [Finsupp.sum, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X]
  rw [← mul_assoc, mul_comm _ ((D.value κ μ).eval _), h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i.colLen 0 ≤ n + 1 := (colLen_le_card i).trans (by rw [hd i hi]; omega)
  rw [map_smul, D.value_eq κ i n hκ hi', smul_eq_mul, mul_assoc]

/-- The twist keeps a factor of all pairings. -/
theorem dvd_torusPairing_twist (hgen : IndependentParameters (c ^ 2) v) (Z : K[X])
    {θ : YoungDiagram →₀ K} (hθ : ∀ μ, Z ∣ D.torusPairing θ μ) (γ : YoungDiagram → K)
    (μ : YoungDiagram) :
    Z ∣ D.torusPairing (θ.sum fun κ x => Finsupp.single κ (γ κ * x)) μ := by
  classical
  rw [torusPairing, Finsupp.sum_sum_index (h := fun κ x => Polynomial.C x *
    (D.value κ μ * D.value ⊥ κ)) (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul]),
    Finsupp.sum]
  have h : ∀ κ ∈ θ.support, (Finsupp.single κ (γ κ * θ κ)).sum
      (fun κ x => Polynomial.C x * (D.value κ μ * D.value ⊥ κ)) =
        Polynomial.C (γ κ * θ κ) * (D.value κ μ * D.value ⊥ κ) := fun κ _ =>
    Finsupp.sum_single_index (by simp)
  rw [Finset.sum_congr rfl h]
  refine dvd_sum_mul (pair := fun μ κ => D.value κ μ * D.value ⊥ κ) Z (1 - Polynomial.X)
    θ.support (rowShift (c ^ 2) v) (sub_ne_zero.2 hgen.sq_ne_one.symm)
    (rowShift_injective hgen).injOn (fun μ => ?_) (fun μ => hθ μ) γ μ
  obtain ⟨k, hk⟩ := D.exists_mul_familySeries_one hgen μ
  exact ⟨k, fun κ _ => hk κ⟩

/-- The pairings of `(m, k)` and of `(k, m)` with exchanged partitions agree. -/
theorem torusPairing_swap (hgen : IndependentParameters (c ^ 2) v) {lam μ ν : YoungDiagram}
    {m k : ℕ} (hm : 0 < m) (hcop : m.Coprime k) {θ θ' : YoungDiagram →₀ K}
    (hθ : D.IsTorusExpansion lam m k ν θ)
    (hθ' : D.IsTorusExpansion lam k m μ θ') :
    D.torusPairing θ μ = D.torusPairing θ' ν := by
  obtain ⟨n₁, h₁⟩ := D.evaluation_eq_torusPairing hθ μ
  obtain ⟨n₂, h₂⟩ := D.evaluation_eq_torusPairing hθ' ν
  obtain ⟨g, -, g0, g1, -⟩ := exists_word_letterProd.{0} m k hm hcop
  obtain ⟨h, h0, h1⟩ : ∃ h : FreeGroup (Fin 2),
      (modularImage h).1 0 0 = (k : ℤ) ∧ (modularImage h).1 1 0 = (m : ℤ) := by
    obtain ⟨h, hh⟩ := modularImage_surjective
      ⟨!![(k : ℤ), -(modularImage g).1 1 1; (m : ℤ), -(modularImage g).1 0 1], by
        have := (modularImage g).2
        rw [Matrix.det_fin_two, g0, g1] at this
        rw [Matrix.det_fin_two_of]
        linear_combination this⟩
    exact ⟨h, by rw [hh]; rfl, by rw [hh]; rfl⟩
  refine eq_of_eval_rank_eq hgen (max (max n₁ n₂) (lam.card + μ.card + ν.card)) fun n hn => ?_
  have hμ : μ.colLen 0 ≤ n + 1 := (colLen_le_card μ).trans (by omega)
  have hν : ν.colLen 0 ≤ n + 1 := (colLen_le_card ν).trans (by omega)
  have hlam : lam.colLen 0 ≤ n + 1 := (colLen_le_card lam).trans (by omega)
  have e : scaledEvaluation n (c ^ 2) 1 v (yLaurent (D.poly μ n) *
      tauWord n c v g (scaledOfLaurent (D.poly lam n)) * scaledOfLaurent (D.poly ν n)) =
    scaledEvaluation n (c ^ 2) 1 v (yLaurent (D.poly ν n) *
      tauWord n c v h (scaledOfLaurent (D.poly lam n)) * scaledOfLaurent (D.poly μ n)) :=
    evaluation_word_pairing_swap hgen.sq_ne_one (by rw [mul_one, sq])
      (D.isMacdonald μ n hμ).symmetric (D.isMacdonald ν n hν).symmetric
      (D.isMacdonald lam n hlam).symmetric (h0.trans g1.symm) (h1.trans g0.symm)
  rw [h₁ n (by omega) g g0 g1, h₂ n (by omega) h h0 h1,
    show -((n : ℤ) * ((k + m) * lam.card + ν.card + μ.card)) =
      -((n : ℤ) * ((m + k) * lam.card + μ.card + ν.card)) by ring] at e
  exact mul_left_cancel₀ (Units.ne_zero _) e

end MacdonaldData

end DAHA.TypeA
