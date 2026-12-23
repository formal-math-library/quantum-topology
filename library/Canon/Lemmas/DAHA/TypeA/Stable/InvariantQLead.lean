/-
The leading parts at `q = 0` of the pairings along torus words.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.InvariantBounds

/-!
# Leading parts at `q = 0`

At `q = 0` only the coefficient of `P_κ` for `κ = (m + a) λ` survives in the pairing of the word
`(m, k)` with `P_(a λ)` and `P_(b λ)`.  Its leading coefficient is found by pairing with that `κ`
itself, and one further `τ₋` multiplies it by the leading coefficient of the ratio of twists.

## Main results

* `DAHA.TypeA.MacdonaldData.qLead_base`: the leading parts for the word `(1, 0)`.
* `DAHA.TypeA.MacdonaldData.qLead_twist`: the step `(m, k) → (m, m + k)` keeps them.
-/

noncomputable section

open YoungDiagram Polynomial

namespace DAHA.TypeA

variable {K F : Type*} [Field K] [Field F]

/-- The part of a constant. -/
private theorem seriesPart_C_aux (φ : K →+* LaurentSeries F) (d : ℤ) (x : K) :
    seriesPart φ d (C x) = C ((φ x).coeff d) :=
  Polynomial.ext fun i => by
    rw [coeff_seriesPart, coeff_C, coeff_C]
    split_ifs <;> simp

/-- A bound of a constant. -/
private theorem hasOrderGE_coeff_C_aux {φ : K →+* LaurentSeries F} {d : ℤ} {x : K}
    (h : HasOrderGE φ d x) (i : ℕ) : HasOrderGE φ d ((C x).coeff i) := by
  rw [coeff_C]
  split_ifs
  exacts [h, hasOrderGE_zero φ d]

/-- The parts of a sum. -/
private theorem seriesPart_sum_aux {ι : Type*} (φ : K →+* LaurentSeries F) (d : ℤ)
    (s : Finset ι) (f : ι → K[X]) :
    seriesPart φ d (∑ k ∈ s, f k) = ∑ k ∈ s, seriesPart φ d (f k) :=
  Polynomial.ext fun i => by
    simp only [coeff_seriesPart, finsetSum_coeff, map_sum, HahnSeries.coeff_sum]

/-- Below its bound a polynomial has no part. -/
private theorem seriesPart_eq_zero_aux {φ : K →+* LaurentSeries F} {d e : ℤ} {P : K[X]}
    (hP : ∀ i, HasOrderGE φ e (P.coeff i)) (h : d < e) : seriesPart φ d P = 0 :=
  Polynomial.ext fun i => by rw [coeff_seriesPart, hP i d h, coeff_zero]

/-- The multiples of one diagram add. -/
private theorem addRows_scaleRows (m a : ℕ) (lam : YoungDiagram) :
    addRows (scaleRows m lam) (scaleRows a lam) = scaleRows (m + a) lam :=
  ext_rowLen fun j => by simp [rowLen_addRows, rowLen_scaleRows, add_mul]

/-- Multiples of one diagram drop at the same rows. -/
private theorem rowsRefine_scaleRows {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (lam : YoungDiagram) :
    RowsRefine (scaleRows a lam) (scaleRows b lam) := fun j hj => by
  rw [rowLen_scaleRows, rowLen_scaleRows] at hj ⊢
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_left hj) ha

/-- A multiple drops where the diagram does. -/
private theorem rowsRefine_scaleRows_self {a : ℕ} (ha : 1 ≤ a) (lam : YoungDiagram) :
    RowsRefine (scaleRows a lam) lam := fun j hj => by
  rw [rowLen_scaleRows, rowLen_scaleRows]
  exact Nat.mul_lt_mul_of_pos_left hj ha

namespace MacdonaldData

variable {c v : Kˣ} {D : MacdonaldData c v} {φ : K →+* LaurentSeries F} {w : Fˣ}

/-- The value at `t^(-ρ)` has no pole at `q = 0`. -/
private theorem hasOrderGE_value_bot (hD : D.ValueBoundsQ φ w) (κ : YoungDiagram) (i : ℕ) :
    HasOrderGE φ 0 ((D.value ⊥ κ).coeff i) := by
  refine (hD.order ⊥ κ i).mono ?_
  have : rowDot ⊥ κ = 0 := Finset.sum_eq_zero fun j _ => by simp [rowLen_bot]
  simp [this]

/-- One `κ` carries the part of a pairing in a degree that bounds all terms. -/
private theorem seriesPart_torusPairing (hD : D.ValueBoundsQ φ w) {θ : YoungDiagram →₀ K}
    {μ κ₀ : YoungDiagram} (E : YoungDiagram → ℤ) {d : ℤ}
    (hE : ∀ κ ∈ θ.support, HasOrderGE φ (E κ) (θ κ))
    (h₀ : d = E κ₀ - 2 * (rowDot κ₀ μ : ℤ))
    (hrest : ∀ κ ∈ θ.support, κ ≠ κ₀ →
      d < E κ - 2 * (rowDot κ μ : ℤ) ∨
        d = E κ - 2 * (rowDot κ μ : ℤ) ∧ (φ (θ κ)).coeff (E κ) = 0) :
    seriesPart φ d (D.torusPairing θ μ) =
      C ((φ (θ κ₀)).coeff (E κ₀)) *
        (seriesPart φ (-(2 * (rowDot κ₀ μ : ℤ))) (D.value κ₀ μ) *
          seriesPart φ 0 (D.value ⊥ κ₀)) := by
  have hE' : ∀ κ, HasOrderGE φ (E κ) (θ κ) := fun κ => by
    by_cases hκ : κ ∈ θ.support
    · exact hE κ hκ
    · rw [Finsupp.notMem_support_iff.1 hκ]; exact hasOrderGE_zero φ _
  have term : ∀ κ,
      (∀ i, HasOrderGE φ (E κ - 2 * (rowDot κ μ : ℤ))
        ((C (θ κ) * (D.value κ μ * D.value ⊥ κ)).coeff i)) ∧
      seriesPart φ (E κ - 2 * (rowDot κ μ : ℤ)) (C (θ κ) * (D.value κ μ * D.value ⊥ κ)) =
        C ((φ (θ κ)).coeff (E κ)) * (seriesPart φ (-(2 * (rowDot κ μ : ℤ))) (D.value κ μ) *
          seriesPart φ 0 (D.value ⊥ κ)) := by
    intro κ
    have h₁ := hasOrderGE_coeff_mul (hD.order κ μ) (hasOrderGE_value_bot hD κ)
    have e₁ := seriesPart_mul (hD.order κ μ) (hasOrderGE_value_bot hD κ)
    have h₂ := hasOrderGE_coeff_mul (hasOrderGE_coeff_C_aux (hE' κ)) h₁
    have e₂ := seriesPart_mul (hasOrderGE_coeff_C_aux (hE' κ)) h₁
    rw [add_zero, ← sub_eq_add_neg] at h₂ e₂
    rw [add_zero] at e₁
    exact ⟨h₂, by rw [e₂, e₁, seriesPart_C_aux]⟩
  rw [torusPairing, Finsupp.sum, seriesPart_sum_aux, Finset.sum_eq_single κ₀, h₀, (term κ₀).2]
  · intro κ hκ hne
    rcases hrest κ hκ hne with h | ⟨h, hz⟩
    · exact seriesPart_eq_zero_aux (term κ).1 h
    · rw [h, (term κ).2, hz, C_0, zero_mul]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, C_0, zero_mul]
    exact Polynomial.ext fun i => by simp [coeff_seriesPart]

/-- The leading parts for the word `(1, 0)`. -/
theorem qLead_base (hD : D.ValueBoundsQ φ w) {lam : YoungDiagram}
    (hpair : ∀ ν θ, D.IsTorusExpansion lam 1 0 ν θ → ∀ μ,
      D.torusPairing θ μ = D.value μ lam * D.value μ ν * D.value ⊥ μ) :
    D.QLead φ w lam 1 0 := by
  intro a b θ hb hθ
  replace hb : 1 ≤ b := hb.resolve_right (by omega)
  have h₁ := hasOrderGE_coeff_mul (hD.order (scaleRows b lam) lam)
    (hD.order (scaleRows b lam) (scaleRows a lam))
  have e₁ := seriesPart_mul (hD.order (scaleRows b lam) lam)
    (hD.order (scaleRows b lam) (scaleRows a lam))
  have e₂ := seriesPart_mul h₁ (hasOrderGE_value_bot hD (scaleRows b lam))
  have hd : qDegree lam 1 0 (scaleRows b lam) (scaleRows a lam) =
      -(2 * (rowDot (scaleRows b lam) lam : ℤ)) +
        -(2 * (rowDot (scaleRows b lam) (scaleRows a lam) : ℤ)) + 0 := by
    rw [qDegree, rowDot_comm lam (scaleRows b lam)]
    push_cast
    ring
  rw [hpair _ θ hθ, hd, e₂, e₁, hD.lead _ _ (rowsRefine_scaleRows_self hb lam),
    hD.lead _ _ (rowsRefine_scaleRows hb a lam), hD.bot_scale lam b hb, rowMoment_scaleRows,
    ← mul_assoc, ← C_mul, ← C_mul, ← pow_add, ← pow_add]
  congr 3
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [show a + (b + 1) + 1 + 0 - 1 = a + (b + 1) by omega, Nat.add_sub_cancel]
  ring

/-- The degree in which the coefficient of `P_κ` starts for the word `(m, k)` acting on `P_ν`. -/
private def coeffDegree (lam : YoungDiagram) (m k : ℕ) (ν κ : YoungDiagram) : ℤ :=
  (rowDot κ κ : ℤ) - rowDot (addRows (scaleRows m lam) ν) (addRows (scaleRows m lam) ν) -
    ((m : ℤ) * k * rowDot lam lam + 2 * k * rowDot lam ν)

/-- The leading coefficient at `κ = (m + a) λ`. -/
private theorem coeff_lead (hD : D.ValueBoundsQ φ w) {lam : YoungDiagram} {m k a : ℕ}
    (hm : 1 ≤ m) {θ : YoungDiagram →₀ K}
    (hθ : D.IsTorusExpansion lam m k (scaleRows a lam) θ)
    (hord : ∀ κ ∈ θ.support,
      HasOrderGE φ (coeffDegree lam m k (scaleRows a lam) κ) (θ κ))
    (hlead : D.QLead φ w lam m k) :
    (φ (θ (scaleRows (m + a) lam))).coeff
        (coeffDegree lam m k (scaleRows a lam) (scaleRows (m + a) lam)) =
      (w : F) ^ (2 * (k * rowMoment lam)) := by
  have hma : 1 ≤ m + a := by omega
  have hd : qDegree lam m k (scaleRows (m + a) lam) (scaleRows a lam) =
      coeffDegree lam m k (scaleRows a lam) (scaleRows (m + a) lam) -
        2 * (rowDot (scaleRows (m + a) lam) (scaleRows (m + a) lam) : ℤ) := by
    simp only [qDegree, coeffDegree, addRows_scaleRows,
      rowDot_comm lam (scaleRows _ lam), rowDot_scaleRows]
    push_cast
    ring
  have e := hlead a (m + a) θ (Or.inl hma) hθ
  rw [seriesPart_torusPairing hD (coeffDegree lam m k (scaleRows a lam)) hord hd
    (fun κ _ hne => Or.inl ?_), hD.lead _ _ (rowsRefine_scaleRows hma _ lam),
    hD.bot_scale lam _ hma, rowMoment_scaleRows, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul] at e
  · have h := C_injective (mul_right_cancel₀ (hD.bot_ne_zero lam) e)
    obtain ⟨p, hp⟩ : ∃ p, m + a = p + 1 := ⟨m + a - 1, by omega⟩
    rw [hp, show a + (p + 1) + m + k - 1 = a + p + m + k by omega, Nat.add_sub_cancel,
      show 2 * ((a + p + m + k) * rowMoment lam) =
        2 * (k * rowMoment lam) + (2 * ((p + 1) * rowMoment lam) + 2 * (p * rowMoment lam)) by
          rw [show a + p + m + k = k + ((p + 1) + p) by omega]; ring,
      pow_add, mul_assoc, ← pow_add] at h
    rw [hp]
    exact mul_right_cancel₀ (pow_ne_zero _ w.ne_zero) h
  · obtain ⟨hle, heq⟩ := two_mul_rowDot_le κ (scaleRows (m + a) lam)
    have hlt := lt_of_le_of_ne hle fun h => hne (heq h)
    rw [hd, coeffDegree, coeffDegree, addRows_scaleRows]
    zify at hlt
    linarith

/-- The step `(m, k) → (m, m + k)` keeps the leading parts, given that the coefficients of
`(m, k)` sit below `(m + a) λ` and start in their degrees, only that one in the least. -/
theorem qLead_twist (hc : φ (c : K) = HahnSeries.single 1 1)
    (hv : φ (v : K) = HahnSeries.single 0 (w : F)) (hD : D.ValueBoundsQ φ w)
    {lam : YoungDiagram} {m k a : ℕ} (hm : 1 ≤ m) (b : ℕ) {θ : YoungDiagram →₀ K}
    (hθ : D.IsTorusExpansion lam m k (scaleRows a lam) θ)
    (hle : ∀ κ ∈ θ.support, RowsLE κ (addRows (scaleRows m lam) (scaleRows a lam)))
    (hord : ∀ κ ∈ θ.support,
      HasOrderGE φ ((rowDot κ κ : ℤ) -
          rowDot (addRows (scaleRows m lam) (scaleRows a lam))
            (addRows (scaleRows m lam) (scaleRows a lam)) -
          ((m : ℤ) * k * rowDot lam lam + 2 * k * rowDot lam (scaleRows a lam))) (θ κ) ∧
        (κ ≠ addRows (scaleRows m lam) (scaleRows a lam) →
          (φ (θ κ)).coeff ((rowDot κ κ : ℤ) -
            rowDot (addRows (scaleRows m lam) (scaleRows a lam))
              (addRows (scaleRows m lam) (scaleRows a lam)) -
            ((m : ℤ) * k * rowDot lam lam + 2 * k * rowDot lam (scaleRows a lam))) = 0))
    (hlead : D.QLead φ w lam m k) :
    seriesPart φ (qDegree lam m (m + k) (scaleRows b lam) (scaleRows a lam))
        (D.torusPairing
          (θ.sum fun κ x => Finsupp.single κ
            ((twistRatio c v κ * (twistRatio c v (scaleRows a lam))⁻¹ : Kˣ) * x))
          (scaleRows b lam)) =
      C ((w : F) ^ (2 * ((a + b + m + (m + k) - 1) * rowMoment lam))) *
        seriesPart φ 0 (D.value ⊥ lam) := by
  classical
  have hma : 1 ≤ m + a := by omega
  set ν := scaleRows a lam with hν
  set δ : YoungDiagram → K := fun κ => ((twistRatio c v κ * (twistRatio c v ν)⁻¹ : Kˣ) : K)
  set θ' := θ.sum fun κ x => Finsupp.single κ (δ κ * x)
  have hθ' : ∀ κ, θ' κ = δ κ * θ κ := fun κ => by
    rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single κ (fun b _ hb => by simp [hb])
      (fun h => by simp [Finsupp.notMem_support_iff.1 h])]
    simp
  have hδ : ∀ κ, φ (δ κ) = HahnSeries.single (-(rowDot κ κ : ℤ) + rowDot ν ν)
      ((w : F) ^ (2 * rowMoment κ) * ((w : F) ^ (2 * rowMoment ν))⁻¹) := fun κ => by
    have hz : ∀ p : ℕ, (w : F) ^ (2 * (p : ℤ)) = (w : F) ^ (2 * p) := fun p => by
      rw [← zpow_natCast]; push_cast; rfl
    simp only [δ, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
      map_twistRatio_left hc hv, HahnSeries.inv_single, HahnSeries.single_mul_single, hz,
      neg_neg]
  have hδ' : ∀ κ, HasOrderGE φ (-(rowDot κ κ : ℤ) + rowDot ν ν) (δ κ) :=
    fun κ => hasOrderGE_of_eq_single (hδ κ)
  have hprod : ∀ κ ∈ θ.support, HasOrderGE φ
      (-(rowDot κ κ : ℤ) + rowDot ν ν + coeffDegree lam m k ν κ) (θ' κ) := fun κ hκ => by
    rw [hθ']; exact (hδ' κ).mul (hord κ hκ).1
  have hsupp : ∀ κ ∈ θ'.support, κ ∈ θ.support := fun κ hκ => by
    rw [Finsupp.mem_support_iff, hθ'] at hκ
    exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hκ)
  have hcoeff : ∀ κ ∈ θ.support,
      (φ (θ' κ)).coeff (-(rowDot κ κ : ℤ) + rowDot ν ν + coeffDegree lam m k ν κ) =
        (w : F) ^ (2 * rowMoment κ) * ((w : F) ^ (2 * rowMoment ν))⁻¹ *
          (φ (θ κ)).coeff (coeffDegree lam m k ν κ) := fun κ hκ => by
    rw [hθ', coeff_mul_of_hasOrderGE (d := -(rowDot κ κ : ℤ) + rowDot ν ν)
      (e := coeffDegree lam m k ν κ) (hδ' κ) (hord κ hκ).1, hδ, HahnSeries.coeff_single_same]
  have hlead' := coeff_lead hD hm hθ (fun κ hκ => (hord κ hκ).1) hlead
  rw [← hν] at hlead'
  have hC : scaleRows (m + a) lam ∈ θ.support := Finsupp.mem_support_iff.2 fun h => by
    rw [h, map_zero, HahnSeries.coeff_zero] at hlead'
    exact pow_ne_zero _ w.ne_zero hlead'.symm
  have hd : qDegree lam m (m + k) (scaleRows b lam) ν =
      -(rowDot (scaleRows (m + a) lam) (scaleRows (m + a) lam) : ℤ) + rowDot ν ν +
          coeffDegree lam m k ν (scaleRows (m + a) lam) -
        2 * (rowDot (scaleRows (m + a) lam) (scaleRows b lam) : ℤ) := by
    simp only [hν, qDegree, coeffDegree, addRows_scaleRows,
      rowDot_comm lam (scaleRows _ lam), rowDot_scaleRows]
    push_cast
    ring
  rw [seriesPart_torusPairing hD
    (fun κ => -(rowDot κ κ : ℤ) + rowDot ν ν + coeffDegree lam m k ν κ)
    (fun κ hκ => hprod κ (hsupp κ hκ)) hd (fun κ hκ hne => ?_),
    hcoeff _ hC, hlead', hD.lead _ _ (rowsRefine_scaleRows hma b lam), hD.bot_scale lam _ hma,
    hν, rowMoment_scaleRows, rowMoment_scaleRows, rowMoment_scaleRows, ← mul_assoc, ← mul_assoc,
    ← C_mul, ← C_mul]
  · congr 2
    have hw := pow_ne_zero (2 * (a * rowMoment lam)) w.ne_zero
    field_simp
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    obtain ⟨p, hp⟩ : ∃ p, m + a = p + 1 := ⟨m + a - 1, by omega⟩
    rw [hp, show a + b + m + (m + k) - 1 = p + b + m + k by omega, Nat.add_sub_cancel]
    rw [← hp]
    ring
  · obtain ⟨-, hzero⟩ := hord κ (hsupp κ hκ)
    have hz : (φ (θ κ)).coeff (coeffDegree lam m k ν κ) = 0 :=
      hzero (by rw [addRows_scaleRows]; exact hne)
    have hdot := rowDot_le_of_rowsLE (hle κ (hsupp κ hκ)) (scaleRows b lam)
    rw [addRows_scaleRows] at hdot
    rw [hcoeff κ (hsupp κ hκ), hz, mul_zero]
    rcases hdot.lt_or_eq with h | h
    · left
      rw [hd]
      simp only [coeffDegree, addRows_scaleRows, hν]
      zify at h
      linarith
    · right
      refine ⟨?_, rfl⟩
      rw [hd, h]
      simp only [coeffDegree, addRows_scaleRows, hν]
      ring

end MacdonaldData

end DAHA.TypeA
