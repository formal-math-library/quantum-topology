/-
The bound at q = 0 of the pairings along torus words.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.TorusInduction

/-!
# The bound at `q = 0`

The pairing of a word with first column `(m, k)` with `P_μ` begins, for well chosen `μ`, with the
term of a single `P_κ`, so its bound bounds every coefficient.  The `κ` that occur are below
`m λ + ν` in the order of partial sums, and one `τ₋` then gives the bound of `(m, m + k)`.

## Main results

* `DAHA.TypeA.MacdonaldData.qBound_base`: the words with first column `(1, 0)`.
* `DAHA.TypeA.MacdonaldData.rowsLE_of_qBound`: the partitions that occur.
* `DAHA.TypeA.MacdonaldData.coeff_of_qBound`: the bounds of the coefficients.
* `DAHA.TypeA.MacdonaldData.qBound_twist`: the step `(m, k) → (m, m + k)`.
-/

noncomputable section

open YoungDiagram

namespace DAHA.TypeA

variable {K F : Type*} [Field K] [Field F]

namespace MacdonaldData

variable {c v : Kˣ} (D : MacdonaldData c v) {φ : K →+* LaurentSeries F} {w : Fˣ}
  {lam ν : YoungDiagram} {m k : ℕ}

/-- The bound holds at `(1, 0)`. -/
theorem qBound_base (hgen : IndependentParameters (c ^ 2) v) (hD : D.ValueBoundsQ φ w) :
    D.QBound φ lam 1 0 := by
  intro ν θ hθ μ i
  obtain ⟨θ₁, hθ₁, h₁⟩ := D.exists_torusExpansion_base hgen lam ν
  rw [D.torusPairing_congr hgen Nat.one_pos (Nat.coprime_one_left 0) hθ hθ₁, h₁,
    Polynomial.coeff_mul]
  refine HasOrderGE.sum fun p _ => ?_
  rw [Polynomial.coeff_mul]
  refine ((HasOrderGE.sum fun p _ => (hD.order μ lam p.1).mul (hD.order μ ν p.2)).mul
    (hD.order ⊥ μ p.2)).mono (le_of_eq ?_)
  rw [qDegree, rowDot_comm lam μ,
    show rowDot ⊥ μ = 0 from Finset.sum_eq_zero fun j _ => by simp [rowLen_bot]]
  push_cast
  ring

/-- A degree in which only `P_κ₀` survives in the pairing with `P_μ` is not below the bound. -/
private theorem qDegree_le_aux (hgen : IndependentParameters (c ^ 2) v) (hD : D.ValueBoundsQ φ w)
    (hq : D.QBound φ lam m k) {θ : YoungDiagram →₀ K} (hθ : D.IsTorusExpansion lam m k ν θ)
    {μ κ₀ : YoungDiagram} {d : ℤ}
    (hord : ∀ κ ∈ θ.support, HasOrderGE φ (d + 2 * rowDot μ κ) (θ κ))
    (hrest : ∀ κ ∈ θ.support, κ ≠ κ₀ → (φ (θ κ)).coeff (d + 2 * rowDot μ κ) = 0)
    (h₀ : κ₀ ∈ θ.support) (hne : (φ (θ κ₀)).coeff (d + 2 * rowDot μ κ₀) ≠ 0)
    (href : RowsRefine μ κ₀) : qDegree lam m k μ ν ≤ d := by
  classical
  by_contra hlt
  set P : Polynomial K := ∑ κ ∈ θ.support, Polynomial.C (θ κ) * D.value μ κ
  have hP : D.torusPairing θ μ = P * D.value ⊥ μ := by
    rw [torusPairing, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [D.value_mul_comm hgen μ κ, mul_assoc]
  have hterm : ∀ κ ∈ θ.support, ∀ i, HasOrderGE φ d (θ κ * (D.value μ κ).coeff i) :=
    fun κ hκ i => ((hord κ hκ).mul (hD.order μ κ i)).mono (by linarith)
  have hPord : ∀ i, HasOrderGE φ d (P.coeff i) := fun i => by
    rw [Polynomial.finsetSum_coeff]
    refine HasOrderGE.sum fun κ hκ => ?_
    rw [Polynomial.coeff_C_mul]
    exact hterm κ hκ i
  have hlead : seriesPart φ d P = Polynomial.C
      ((φ (θ κ₀)).coeff (d + 2 * rowDot μ κ₀) * (w : F) ^ (2 * rowMoment κ₀)) := by
    rw [Polynomial.C_mul, ← hD.lead μ κ₀ href]
    refine Polynomial.ext fun i => ?_
    rw [coeff_seriesPart, Polynomial.finsetSum_coeff, map_sum, HahnSeries.coeff_sum,
      Polynomial.coeff_C_mul, coeff_seriesPart]
    have key : ∀ κ ∈ θ.support, (φ ((Polynomial.C (θ κ) * D.value μ κ).coeff i)).coeff d =
        (φ (θ κ)).coeff (d + 2 * rowDot μ κ) *
          (φ ((D.value μ κ).coeff i)).coeff (-(2 * (rowDot μ κ : ℤ))) := fun κ hκ => by
      rw [Polynomial.coeff_C_mul, ← coeff_mul_of_hasOrderGE (hord κ hκ) (hD.order μ κ i),
        add_neg_cancel_right]
    rw [Finset.sum_eq_single κ₀ (fun κ hκ h => by rw [key κ hκ, hrest κ hκ h, zero_mul])
      (fun h => absurd h₀ h), key κ₀ h₀]
  have hbot : ∀ i, HasOrderGE φ 0 ((D.value ⊥ μ).coeff i) := fun i =>
    (hD.order ⊥ μ i).mono (by
      simp [show rowDot ⊥ μ = 0 from Finset.sum_eq_zero fun j _ => by simp [rowLen_bot]])
  refine hD.bot_ne_zero μ (Polynomial.ext fun i => ?_)
  have h := hq ν θ hθ μ i d (not_le.1 hlt)
  rw [hP, Polynomial.coeff_mul, map_sum, HahnSeries.coeff_sum] at h
  have h' : (seriesPart φ d P * seriesPart φ 0 (D.value ⊥ μ)).coeff i = 0 := by
    rw [Polynomial.coeff_mul]
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h
    rw [coeff_seriesPart, coeff_seriesPart, ← coeff_mul_of_hasOrderGE (hPord p.1) (hbot p.2),
      add_zero]
  rw [hlead, Polynomial.coeff_C_mul] at h'
  simpa using (mul_eq_zero.1 h').resolve_left (mul_ne_zero hne (pow_ne_zero _ w.ne_zero))

/-- In a finite set some coefficient starts first, after a shift of its degrees. -/
private theorem exists_first_aux {s : Finset YoungDiagram} (hs : s.Nonempty) {f : YoungDiagram → K}
    (hf : ∀ κ ∈ s, f κ ≠ 0) (g : YoungDiagram → ℤ) :
    ∃ R : ℤ, ∃ κ₀ ∈ s, (φ (f κ₀)).coeff (R + g κ₀) ≠ 0 ∧
      ∀ κ ∈ s, HasOrderGE φ (R + g κ) (f κ) := by
  obtain ⟨κ₀, h₀, hmin⟩ := s.exists_min_image (fun κ => (φ (f κ)).order - g κ) hs
  refine ⟨(φ (f κ₀)).order - g κ₀, κ₀, h₀, ?_, fun κ hκ i hi => ?_⟩
  · rw [sub_add_cancel]
    exact HahnSeries.coeff_order_eq_zero.not.2
      ((map_ne_zero_iff φ φ.injective).2 (hf κ₀ h₀))
  · have := hmin κ hκ
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

/-- **The bound of the pairings bounds the partitions that occur.** -/
theorem rowsLE_of_qBound (hgen : IndependentParameters (c ^ 2) v) (hD : D.ValueBoundsQ φ w)
    (hq : D.QBound φ lam m k) {θ : YoungDiagram →₀ K} (hθ : D.IsTorusExpansion lam m k ν θ) :
    ∀ κ ∈ θ.support, RowsLE κ (addRows (scaleRows m lam) ν) := by
  classical
  intro κ₁ h₁
  set C := addRows (scaleRows m lam) ν with hC
  refine ⟨by rw [hθ.1 κ₁ h₁, hC, card_addRows, card_scaleRows], fun i => ?_⟩
  by_contra hlt
  set S : YoungDiagram → ℕ := fun κ => ∑ j ∈ Finset.range i, κ.rowLen j with hS
  obtain ⟨κ₂, h₂, hmax⟩ := θ.support.exists_max_image S ⟨κ₁, h₁⟩
  set s := θ.support.filter fun κ => S κ = S κ₂ with hs
  have hf : ∀ κ ∈ s, θ κ ≠ 0 := fun κ hκ =>
    Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hκ).1
  obtain ⟨R, κ₀, h₀, hne, hmin⟩ := exists_first_aux (φ := φ) (s := s) ⟨κ₂, by simp [hs, h₂]⟩
    hf fun κ => (rowDot κ κ : ℤ)
  obtain ⟨h₀, hS₀⟩ := Finset.mem_filter.1 h₀
  -- the probe adds long rows in front of those of `κ₀`
  set A : ℤ := (m : ℤ) * k * rowDot lam lam + 2 * k * rowDot lam ν
  set L : ℕ := (∑ κ ∈ θ.support, (|(φ (θ κ)).order| + rowDot κ κ) + |R| + |A| +
    2 * rowDot κ₀ C + 1).toNat with hL
  set col := ofRows i (fun _ => L) (fun _ _ _ => le_rfl) with hcol
  have hrow : ∀ j, col.rowLen j = if j < i then L else 0 := rowLen_ofRows i _ _
  set μ := addRows col κ₀
  have hμ : ∀ κ, rowDot μ κ = L * S κ + rowDot κ₀ κ := fun κ => by
    have : col.colLen 0 ≤ i := by
      by_contra h
      have := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 (not_le.1 h))
      simp [hrow] at this
    rw [rowDot_addRows, rowDot_eq_sum this, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hrow, if_pos (Finset.mem_range.1 hj)]
  have href : RowsRefine μ κ₀ := fun j hj => by
    rw [rowLen_addRows, rowLen_addRows]
    exact add_lt_add_of_le_of_lt (col.antitone_rowLen (Nat.le_succ j)) hj
  have hlarge : ∀ κ ∈ θ.support, |(φ (θ κ)).order| + rowDot κ κ + |R| + |A| +
      2 * rowDot κ₀ C + 1 ≤ (L : ℤ) := fun κ hκ => by
    have h := Finset.single_le_sum (f := fun κ => |(φ (θ κ)).order| + (rowDot κ κ : ℤ))
      (fun _ _ => by positivity) hκ
    rw [hL]
    exact le_trans (by linarith) (Int.self_le_toNat _)
  set d : ℤ := R - rowDot κ₀ κ₀ - 2 * L * S κ₀ with hd
  have hdeg : ∀ κ, d + 2 * rowDot μ κ =
      R - rowDot κ₀ κ₀ + 2 * rowDot κ₀ κ - 2 * L * ((S κ₀ : ℤ) - S κ) := fun κ => by
    rw [hμ, hd]; push_cast; ring
  have hbound : ∀ κ ∈ θ.support, HasOrderGE φ (d + 2 * rowDot μ κ) (θ κ) ∧
      (κ ≠ κ₀ → (φ (θ κ)).coeff (d + 2 * rowDot μ κ) = 0) := by
    intro κ hκ
    have hdot : (2 : ℤ) * rowDot κ₀ κ ≤ rowDot κ₀ κ₀ + rowDot κ κ := by
      exact_mod_cast (two_mul_rowDot_le κ₀ κ).1
    rcases (hmax κ hκ).lt_or_eq with h | h
    · have h2 : (1 : ℤ) ≤ (S κ₀ : ℤ) - S κ := by rw [hS₀]; omega
      have h3 := hlarge κ hκ
      have h4 := neg_abs_le (φ (θ κ)).order
      have h5 := le_abs_self R
      have h6 := mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg L)
      have hlt : d + 2 * rowDot μ κ < (φ (θ κ)).order := by
        rw [hdeg]
        have := abs_nonneg A
        have := Int.natCast_nonneg (rowDot κ₀ C)
        linarith
      exact ⟨fun j hj => HahnSeries.coeff_eq_zero_of_lt_order (hj.trans hlt),
        fun _ => HahnSeries.coeff_eq_zero_of_lt_order hlt⟩
    · have hmin' := hmin κ (Finset.mem_filter.2 ⟨hκ, h⟩)
      have he : d + 2 * rowDot μ κ = R - rowDot κ₀ κ₀ + 2 * rowDot κ₀ κ := by
        rw [hdeg, hS₀, h]; ring
      rw [he]
      refine ⟨hmin'.mono (by linarith), fun hκ₀ => hmin' _ ?_⟩
      have : 2 * rowDot κ₀ κ < rowDot κ₀ κ₀ + rowDot κ κ :=
        lt_of_le_of_ne (two_mul_rowDot_le κ₀ κ).1
          fun e => hκ₀ ((two_mul_rowDot_le κ₀ κ).2 e).symm
      omega
  have hne' : (φ (θ κ₀)).coeff (d + 2 * rowDot μ κ₀) ≠ 0 := by
    rwa [hdeg, show R - (rowDot κ₀ κ₀ : ℤ) + 2 * rowDot κ₀ κ₀ - 2 * L * ((S κ₀ : ℤ) - S κ₀) =
      R + rowDot κ₀ κ₀ by ring]
  have hle := D.qDegree_le_aux hgen hD hq hθ (fun κ hκ => (hbound κ hκ).1)
    (fun κ hκ => (hbound κ hκ).2) h₀ hne' href
  have hq' : qDegree lam m k μ ν = -A - 2 * (L * S C + rowDot κ₀ C) := by
    rw [show (L : ℤ) * S C + rowDot κ₀ C = ((rowDot μ C : ℕ) : ℤ) by rw [hμ]; push_cast; rfl,
      rowDot_comm μ C, hC, rowDot_addRows, rowDot_scaleRows, qDegree, rowDot_comm μ ν]
    push_cast
    ring
  rw [hq', hd] at hle
  have h2 : (1 : ℤ) ≤ (S κ₀ : ℤ) - S C := by
    have := hmax κ₁ h₁
    have hlt' : S C < S κ₁ := not_le.1 hlt
    rw [hS₀]; omega
  have h6 := mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg L)
  have h3 := hlarge κ₀ h₀
  have := le_abs_self R
  have := le_abs_self A
  have := abs_nonneg (φ (θ κ₀)).order
  linarith

/-- **The bound of the pairings bounds the coefficients.** -/
theorem coeff_of_qBound (hgen : IndependentParameters (c ^ 2) v) (hD : D.ValueBoundsQ φ w)
    (hq : D.QBound φ lam m k) {θ : YoungDiagram →₀ K} (hθ : D.IsTorusExpansion lam m k ν θ) :
    ∀ κ ∈ θ.support,
      HasOrderGE φ ((rowDot κ κ : ℤ) -
          rowDot (addRows (scaleRows m lam) ν) (addRows (scaleRows m lam) ν) -
          ((m : ℤ) * k * rowDot lam lam + 2 * k * rowDot lam ν)) (θ κ) ∧
        (κ ≠ addRows (scaleRows m lam) ν →
          (φ (θ κ)).coeff ((rowDot κ κ : ℤ) -
            rowDot (addRows (scaleRows m lam) ν) (addRows (scaleRows m lam) ν) -
            ((m : ℤ) * k * rowDot lam lam + 2 * k * rowDot lam ν)) = 0) := by
  classical
  set C := addRows (scaleRows m lam) ν with hC
  set A : ℤ := (m : ℤ) * k * rowDot lam lam + 2 * k * rowDot lam ν
  intro κ hκ
  have hf : ∀ κ ∈ θ.support, θ κ ≠ 0 := fun κ => Finsupp.mem_support_iff.1
  obtain ⟨R, κ₀, h₀, hne, hmin⟩ := exists_first_aux (φ := φ) (s := θ.support) ⟨κ, hκ⟩ hf
    fun κ => (rowDot κ κ : ℤ)
  -- every minimum gives the bound, and only `C` attains it
  have key : ∀ κ₀ ∈ θ.support, (φ (θ κ₀)).coeff (R + rowDot κ₀ κ₀) ≠ 0 →
      (rowDot κ₀ κ₀ : ℤ) + rowDot C C - 2 * rowDot κ₀ C ≤ R + rowDot C C + A := by
    intro κ₀ h₀ hne
    have hle := D.qDegree_le_aux hgen hD hq hθ (μ := κ₀) (d := R - rowDot κ₀ κ₀)
      (fun κ hκ => (hmin κ hκ).mono ?_) (fun κ hκ hκ₀ => hmin κ hκ _ ?_) h₀
      (by rwa [show R - (rowDot κ₀ κ₀ : ℤ) + 2 * rowDot κ₀ κ₀ = R + rowDot κ₀ κ₀ by ring])
      fun _ h => h
    · have : qDegree lam m k κ₀ ν = -A - 2 * rowDot κ₀ C := by
        rw [rowDot_comm κ₀ C, hC, rowDot_addRows, rowDot_scaleRows, qDegree, rowDot_comm κ₀ ν]
        push_cast
        ring
      rw [this] at hle
      linarith
    · have := (two_mul_rowDot_le κ₀ κ).1
      omega
    · have : 2 * rowDot κ₀ κ < rowDot κ₀ κ₀ + rowDot κ κ :=
        lt_of_le_of_ne (two_mul_rowDot_le κ₀ κ).1
          fun e => hκ₀ ((two_mul_rowDot_le κ₀ κ).2 e).symm
      omega
  have hsq : ∀ κ, (0 : ℤ) ≤ rowDot κ κ + rowDot C C - 2 * rowDot κ C := fun κ => by
    have := (two_mul_rowDot_le κ C).1
    omega
  have hR : -(rowDot C C : ℤ) - A ≤ R := by linarith [key κ₀ h₀ hne, hsq κ₀]
  refine ⟨(hmin κ hκ).mono (by linarith), fun hκC => ?_⟩
  rcases hR.lt_or_eq with h | h
  · exact hmin κ hκ _ (by linarith)
  · by_contra hne'
    rw [show (rowDot κ κ : ℤ) - rowDot C C - A = R + rowDot κ κ by linarith] at hne'
    have := key κ hκ hne'
    have h' : (rowDot κ κ : ℤ) + rowDot C C ≤ 2 * rowDot κ C := by linarith
    have := (two_mul_rowDot_le κ C).1
    exact hκC ((two_mul_rowDot_le κ C).2 (by omega))

/-- **The step of the bound.** -/
theorem qBound_twist (hgen : IndependentParameters (c ^ 2) v)
    (hc : φ (c : K) = HahnSeries.single 1 1) (hv : φ (v : K) = HahnSeries.single 0 (w : F))
    (hD : D.ValueBoundsQ φ w) (hq : D.QBound φ lam m k) {θ : YoungDiagram →₀ K}
    (hθ : D.IsTorusExpansion lam m k ν θ) (μ : YoungDiagram) (i : ℕ) :
    HasOrderGE φ (qDegree lam m (m + k) μ ν)
      ((D.torusPairing (θ.sum fun κ x =>
        Finsupp.single κ ((twistRatio c v κ * (twistRatio c v ν)⁻¹ : Kˣ) * x)) μ).coeff i) := by
  classical
  rw [torusPairing, Finsupp.sum_sum_index (fun _ => by simp)
    (fun _ _ _ => by rw [map_add, add_mul]), Finsupp.sum, Polynomial.finsetSum_coeff]
  refine HasOrderGE.sum fun κ hκ => ?_
  rw [Finsupp.sum_single_index (by simp), Polynomial.coeff_C_mul, Polynomial.coeff_mul]
  have hr := fun κ' => map_twistRatio_left hc hv κ'
  have hδ : HasOrderGE φ (-(rowDot κ κ : ℤ) + -(-(rowDot ν ν : ℤ)))
      ((twistRatio c v κ * (twistRatio c v ν)⁻¹ : Kˣ) : K) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    refine (hasOrderGE_of_eq_single (hr κ)).mul ((hasOrderGE_of_eq_single (hr ν)).inv ?_).1
    rw [hr ν, HahnSeries.coeff_single_same]
    exact zpow_ne_zero _ w.ne_zero
  have hval : HasOrderGE φ (-(2 * (rowDot κ μ : ℤ)) + -(2 * (rowDot ⊥ κ : ℤ)))
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        (D.value κ μ).coeff p.1 * (D.value ⊥ κ).coeff p.2) :=
    HasOrderGE.sum fun p _ => (hD.order κ μ p.1).mul (hD.order ⊥ κ p.2)
  refine ((hδ.mul (D.coeff_of_qBound hgen hD hq hθ κ hκ).1).mul hval).mono ?_
  rw [show rowDot ⊥ κ = 0 from Finset.sum_eq_zero fun j _ => by simp [rowLen_bot]]
  have hdot : (rowDot κ μ : ℤ) ≤ rowDot (addRows (scaleRows m lam) ν) μ := by
    exact_mod_cast rowDot_le_of_rowsLE (D.rowsLE_of_qBound hgen hD hq hθ κ hκ) μ
  have e1 : ∀ ρ, (rowDot (addRows (scaleRows m lam) ν) ρ : ℤ) =
      m * rowDot lam ρ + rowDot ν ρ := fun ρ => by
    rw [rowDot_addRows, rowDot_scaleRows]; push_cast; ring
  rw [e1] at hdot
  rw [e1, rowDot_comm lam (addRows _ _), rowDot_comm ν (addRows _ _), e1, e1, qDegree,
    rowDot_comm ν lam, rowDot_comm μ ν]
  push_cast
  linarith

end MacdonaldData

end DAHA.TypeA
