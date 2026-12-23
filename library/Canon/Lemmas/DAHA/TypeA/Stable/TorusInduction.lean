/-
The induction over the first columns of torus words.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Divisibility
import Canon.Lemmas.DAHA.TypeA.Stable.InvariantBounds

/-!
# The induction over `(m, k)`

The twist leads from `(m, k)` to `(m, m + k)` and the pairing is symmetric in `(m, k)` and
`(k, m)`, so properties kept by both hold for all coprime `m ≥ 1`, `k ≥ 0` once they hold for
`(1, 0)`.

## Main results

* `DAHA.TypeA.MacdonaldData.torusPairing_congr`: the pairing does not depend on the expansion.
* `DAHA.TypeA.MacdonaldData.coprime_induction`: the induction.
* `DAHA.TypeA.MacdonaldData.dvd_torusPairing`: the value of `P_λ` divides all pairings.
-/

noncomputable section

open YoungDiagram

namespace DAHA.TypeA

namespace MacdonaldData

variable {K : Type*} [Field K] {c v : Kˣ} (D : MacdonaldData c v)

/-- The pairing of a word does not depend on the choice of the expansion. -/
theorem torusPairing_congr (hgen : IndependentParameters (c ^ 2) v) {lam ν : YoungDiagram}
    {m k : ℕ} (hm : 0 < m) (hcop : m.Coprime k) {θ θ' : YoungDiagram →₀ K}
    (hθ : D.IsTorusExpansion lam m k ν θ) (hθ' : D.IsTorusExpansion lam m k ν θ')
    (μ : YoungDiagram) : D.torusPairing θ μ = D.torusPairing θ' μ := by
  obtain ⟨g, -, g0, g1, -⟩ := exists_word_letterProd.{0} m k hm hcop
  obtain ⟨n₁, h₁⟩ := D.evaluation_eq_torusPairing hθ μ
  obtain ⟨n₂, h₂⟩ := D.evaluation_eq_torusPairing hθ' μ
  refine eq_of_eval_rank_eq hgen (max n₁ n₂) fun n hn => ?_
  have h := (h₁ n (le_of_max_le_left hn) g g0 g1).symm.trans (h₂ n (le_of_max_le_right hn) g g0 g1)
  exact mul_left_cancel₀ (Units.ne_zero _) h

/-- A property of the columns `(m, k)` that holds at `(1, 0)` and is kept by `(m, k) → (m, m + k)`
and by `(m, k) → (k, m)` holds for all coprime `m ≥ 1`, `k`. -/
theorem coprime_induction {motive : ℕ → ℕ → Prop} (base : motive 1 0)
    (twist : ∀ m k, 0 < m → m.Coprime k → motive m k → motive m (m + k))
    (swap : ∀ m k, 0 < m → 0 < k → m.Coprime k → motive k m → motive m k)
    {m k : ℕ} (hm : 0 < m) (hcop : m.Coprime k) : motive m k := by
  induction hs : m + k using Nat.strong_induction_on generalizing m k with
  | _ s ih =>
  subst hs
  have key : ∀ a b, 0 < a → a ≤ b → a + b = m + k → a.Coprime b → motive a b := by
    intro a b ha hab hsum hc
    have hc' : a.Coprime (b - a) := (Nat.coprime_sub_self_right hab).2 hc
    have := twist a (b - a) ha hc' (ih (a + (b - a)) (by omega) ha hc' rfl)
    rwa [Nat.add_sub_cancel' hab] at this
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl : m = 1 := by simpa using hcop
    exact base
  rcases le_total m k with h | h
  · exact key m k hm h rfl hcop
  · exact swap m k hm hk hcop (key k m hk h (Nat.add_comm k m) hcop.symm)

variable (hgen : IndependentParameters (c ^ 2) v) (lam : YoungDiagram)
  (hex : ∀ m k, 0 < m → m.Coprime k → ∀ ν, ∃ θ, D.IsTorusExpansion lam m k ν θ)

include hgen hex

/-- The value of `P_λ` divides all pairings. -/
theorem dvd_torusPairing {m k : ℕ} (hm : 0 < m) (hcop : m.Coprime k) :
    ∀ ν θ, D.IsTorusExpansion lam m k ν θ → ∀ μ, D.value ⊥ lam ∣ D.torusPairing θ μ := by
  refine coprime_induction (motive := fun m k => ∀ ν θ, D.IsTorusExpansion lam m k ν θ → ∀ μ,
    D.value ⊥ lam ∣ D.torusPairing θ μ) ?_ ?_ ?_ hm hcop
  · intro ν θ hθ μ
    obtain ⟨θ₁, hθ₁, h₁⟩ := D.exists_torusExpansion_base hgen lam ν
    rw [D.torusPairing_congr hgen Nat.one_pos (Nat.coprime_one_left 0) hθ hθ₁, h₁]
    exact D.dvd_torusPairing_base hgen lam μ ν
  · intro m k hm hcop ih ν θ hθ μ
    obtain ⟨θ₁, hθ₁⟩ := hex m k hm hcop ν
    rw [D.torusPairing_congr hgen hm ((Nat.coprime_self_add_right).2 hcop) hθ hθ₁.twist]
    exact D.dvd_torusPairing_twist hgen _ (ih ν θ₁ hθ₁) _ μ
  · intro m k hm hk hcop ih ν θ hθ μ
    obtain ⟨θ₁, hθ₁⟩ := hex k m hk hcop.symm μ
    rw [D.torusPairing_swap hgen hm hcop hθ hθ₁]
    exact ih μ θ₁ hθ₁ ν

variable {F : Type*} [Field F] (φ : K →+* LaurentSeries F) (w : Fˣ)
  (qBase : D.QBound φ lam 1 0) (qTwist : ∀ m k ν θ, 0 < m → D.QBound φ lam m k →
    D.IsTorusExpansion lam m k ν θ → ∀ μ i, HasOrderGE φ (qDegree lam m (m + k) μ ν)
      ((D.torusPairing (θ.sum fun κ x => Finsupp.single κ
        ((twistRatio c v κ * (twistRatio c v ν)⁻¹ : Kˣ) * x)) μ).coeff i))

include qBase qTwist

/-- The bound at `q = 0` holds for all columns. -/
theorem qBound {m k : ℕ} (hm : 0 < m) (hcop : m.Coprime k) : D.QBound φ lam m k := by
  refine coprime_induction (motive := fun m k => D.QBound φ lam m k) qBase ?_ ?_ hm hcop
  · intro m k hm hcop ih ν θ hθ μ i
    obtain ⟨θ₁, hθ₁⟩ := hex m k hm hcop ν
    rw [D.torusPairing_congr hgen hm ((Nat.coprime_self_add_right).2 hcop) hθ hθ₁.twist]
    exact qTwist m k ν θ₁ hm ih hθ₁ μ i
  · intro m k hm hk hcop ih ν θ hθ μ i
    obtain ⟨θ₁, hθ₁⟩ := hex k m hk hcop.symm μ
    rw [D.torusPairing_swap hgen hm hcop hθ hθ₁]
    refine (ih μ θ₁ hθ₁ ν i).mono (le_of_eq ?_)
    simp only [qDegree, rowDot_comm μ ν]
    ring

omit qBase qTwist

/-- The leading parts at `q = 0` of the pairings of multiples of `λ` for all columns. -/
theorem qLead (qlBase : D.QLead φ w lam 1 0) (qlTwist : ∀ m k a b θ, 0 < m → m.Coprime k →
    D.QLead φ w lam m k → D.IsTorusExpansion lam m k (scaleRows a lam) θ →
      seriesPart φ (qDegree lam m (m + k) (scaleRows b lam) (scaleRows a lam))
          (D.torusPairing (θ.sum fun κ x => Finsupp.single κ
            ((twistRatio c v κ * (twistRatio c v (scaleRows a lam))⁻¹ : Kˣ) * x))
            (scaleRows b lam)) =
        Polynomial.C ((w : F) ^ (2 * ((a + b + m + (m + k) - 1) * rowMoment lam))) *
          seriesPart φ 0 (D.value ⊥ lam))
    {m k : ℕ} (hm : 0 < m) (hcop : m.Coprime k) : D.QLead φ w lam m k := by
  refine coprime_induction (motive := fun m k => D.QLead φ w lam m k) qlBase ?_ ?_ hm hcop
  · intro m k hm hcop ih a b θ hab hθ
    obtain ⟨θ₁, hθ₁⟩ := hex m k hm hcop (scaleRows a lam)
    rw [D.torusPairing_congr hgen hm ((Nat.coprime_self_add_right).2 hcop) hθ hθ₁.twist]
    exact qlTwist m k a b θ₁ hm hcop ih hθ₁
  · intro m k hm hk hcop ih a b θ _ hθ
    obtain ⟨θ₁, hθ₁⟩ := hex k m hk hcop.symm (scaleRows b lam)
    rw [D.torusPairing_swap hgen hm hcop hθ hθ₁,
      show qDegree lam m k (scaleRows b lam) (scaleRows a lam) =
        qDegree lam k m (scaleRows a lam) (scaleRows b lam) by
        simp only [qDegree, rowDot_comm (scaleRows b lam) (scaleRows a lam)]; ring,
      show a + b + m + k - 1 = b + a + k + m - 1 by omega]
    exact ih b a θ₁ (Or.inr hm) hθ₁

/-- The bound at `t = 0` holds for all columns. -/
theorem tBound (tBase : D.TBound φ lam 1 0) (tTwist : ∀ m k ν θ, 0 < m → m.Coprime k →
    D.TBound φ lam m k → D.IsTorusExpansion lam m k ν θ → ∀ μ,
      HasOrderGE φ (2 * ((rowMoment μ : ℤ) + rowMoment ν +
          ((m : ℤ) + ((m + k : ℕ) : ℤ)) * rowMoment lam))
        ((D.torusPairing (θ.sum fun κ x => Finsupp.single κ
          ((twistRatio c v κ * (twistRatio c v ν)⁻¹ : Kˣ) * x)) μ).coeff 0))
    {m k : ℕ} (hm : 0 < m) (hcop : m.Coprime k) : D.TBound φ lam m k := by
  refine coprime_induction (motive := fun m k => D.TBound φ lam m k) tBase ?_ ?_ hm hcop
  · intro m k hm hcop ih ν θ hθ μ
    obtain ⟨θ₁, hθ₁⟩ := hex m k hm hcop ν
    rw [D.torusPairing_congr hgen hm ((Nat.coprime_self_add_right).2 hcop) hθ hθ₁.twist]
    exact tTwist m k ν θ₁ hm hcop ih hθ₁ μ
  · intro m k hm hk hcop ih ν θ hθ μ
    obtain ⟨θ₁, hθ₁⟩ := hex k m hk hcop.symm μ
    rw [D.torusPairing_swap hgen hm hcop hθ hθ₁]
    exact (ih μ θ₁ hθ₁ ν).mono (le_of_eq (by ring))

end MacdonaldData

end DAHA.TypeA
