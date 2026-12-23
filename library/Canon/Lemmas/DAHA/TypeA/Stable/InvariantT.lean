/-
The bound at t = 0 of the pairings along torus words.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.TorusInduction
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The bound at `t = 0`

The bound of the pairings of a word with first column `(m, k)` gives that of `(m, m + k)`: the
leading parts of the pairings with all `P_μ` are values of independent characters, so the bound
holds for every coefficient, and one `τ₋` moves the coefficient at `P_κ` by `t^(n(κ) - n(ν))`.

## Main results

* `DAHA.TypeA.MacdonaldData.tBound_base`: the words with first column `(1, 0)`.
* `DAHA.TypeA.MacdonaldData.hasOrderGE_of_tBound`: the bounds of the coefficients.
* `DAHA.TypeA.MacdonaldData.tBound_twist`: the step `(m, k) → (m, m + k)`.
-/

noncomputable section

open YoungDiagram

namespace DAHA.TypeA

variable {K F : Type*} [Field K] [Field F]

/-- The diagram whose columns of height `i + 1` have multiplicity `g i`. -/
def diagramOfGaps {L : ℕ} (g : Fin L → ℕ) : YoungDiagram :=
  ofRows L (fun j => ∑ i : Fin L, if j ≤ i.val then g i else 0) fun a b h =>
    Finset.sum_le_sum fun i _ => by split_ifs <;> omega

/-- The rows of `diagramOfGaps`. -/
theorem rowLen_diagramOfGaps {L : ℕ} (g : Fin L → ℕ) (j : ℕ) :
    (diagramOfGaps g).rowLen j = ∑ i : Fin L, if j ≤ i.val then g i else 0 := by
  refine (rowLen_ofRows _ _ _ j).trans ?_
  split_ifs with h
  · rfl
  · exact (Finset.sum_eq_zero fun i _ => if_neg (by omega)).symm

/-- The characters `μ ↦ w^(-2 ∑ μ_j κ_j)` of distinct partitions are independent. -/
theorem eq_zero_of_sum_mul_zpow_rowDot {w : Fˣ} (hw : Function.Injective fun z : ℤ => w ^ z)
    {s : Finset YoungDiagram} {x : YoungDiagram → F}
    (h : ∀ μ, ∑ κ ∈ s, x κ * (w : F) ^ (-(2 * (rowDot κ μ : ℤ))) = 0) {κ : YoungDiagram}
    (hκ : κ ∈ s) : x κ = 0 := by
  classical
  set L := s.sup fun κ => κ.colLen 0
  have hadd : ∀ (κ : YoungDiagram) (g g' : Fin L → ℕ), rowDot κ (diagramOfGaps (g + g')) =
      rowDot κ (diagramOfGaps g) + rowDot κ (diagramOfGaps g') := fun κ g g' => by
    simp only [rowDot, ← Finset.sum_add_distrib, rowLen_diagramOfGaps, ← mul_add]
    refine Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs <;> simp
  have hzero : ∀ κ : YoungDiagram, rowDot κ (diagramOfGaps (0 : Fin L → ℕ)) = 0 := fun κ => by
    have := hadd κ 0 0
    rw [add_zero] at this
    omega
  let χ : s → Multiplicative (Fin L → ℕ) →* F := fun κ =>
    { toFun := fun g => (w : F) ^ (-(2 * (rowDot κ.1 (diagramOfGaps g.toAdd) : ℤ)))
      map_one' := by rw [toAdd_one, hzero]; simp
      map_mul' := fun g g' => by
        rw [toAdd_mul, hadd, ← zpow_add₀ w.ne_zero]
        push_cast
        ring_nf }
  have hχ : Function.Injective χ := by
    intro a b hab
    refine Subtype.ext (ext_rowLen fun j => ?_)
    have hL : ∀ c : s, c.1.colLen 0 ≤ L := fun c => Finset.le_sup (f := fun κ => κ.colLen 0) c.2
    rcases le_or_gt L j with hj | hj
    · rw [rowLen_eq_zero_of_colLen_zero_le ((hL a).trans hj),
        rowLen_eq_zero_of_colLen_zero_le ((hL b).trans hj)]
    have hsum : ∀ i, i ≤ L → ∑ l ∈ Finset.range i, a.1.rowLen l =
        ∑ l ∈ Finset.range i, b.1.rowLen l := by
      intro i hi
      rcases i with _ | i
      · simp
      have hd : ∀ c : s, rowDot c.1 (diagramOfGaps (Pi.single (⟨i, hi⟩ : Fin L) 1)) =
          ∑ l ∈ Finset.range (i + 1), c.1.rowLen l := fun c => by
        rw [rowDot_eq_sum (hL c)]
        have hrow : ∀ l, (diagramOfGaps (Pi.single (⟨i, hi⟩ : Fin L) 1)).rowLen l =
            if l < i + 1 then 1 else 0 := fun l => by
          rw [rowLen_diagramOfGaps, Finset.sum_eq_single (⟨i, hi⟩ : Fin L) (fun b _ hb => by
            simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]
          simp
        simp only [hrow, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext l
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      have he := congrArg
        (fun f : Multiplicative (Fin L → ℕ) →* F =>
          f (Multiplicative.ofAdd (Pi.single (⟨i, hi⟩ : Fin L) 1))) hab
      simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
        ← Units.val_zpow_eq_zpow_val] at he
      have := hw (Units.ext he)
      rw [← hd a, ← hd b]
      omega
    have h1 := hsum (j + 1) hj
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum j hj.le] at h1
    omega
  have hli : LinearIndependent F fun a : s => ((χ a : Multiplicative (Fin L → ℕ) →* F) :
      Multiplicative (Fin L → ℕ) → F) :=
    (linearIndependent_monoidHom (Multiplicative (Fin L → ℕ)) F).comp χ hχ
  refine Fintype.linearIndependent_iff.1 hli (fun a => x a.1) ?_ ⟨κ, hκ⟩
  funext g
  rw [Finset.sum_apply, Pi.zero_apply, ← h (diagramOfGaps g.toAdd), ← s.sum_coe_sort]
  exact Finset.sum_congr rfl fun a _ => rfl

namespace MacdonaldData

variable {c v : Kˣ} (D : MacdonaldData c v) {φ : K →+* LaurentSeries F} {w : Fˣ}
  {lam ν : YoungDiagram} {m k : ℕ}

/-- The bound holds at `(1, 0)`. -/
theorem tBound_base (hgen : IndependentParameters (c ^ 2) v) (hval : D.ValueBoundsT φ w) :
    D.TBound φ lam 1 0 := by
  intro ν θ hθ μ
  obtain ⟨θ₁, hθ₁, h₁⟩ := D.exists_torusExpansion_base hgen lam ν
  rw [D.torusPairing_congr hgen Nat.one_pos (Nat.coprime_one_left 0) hθ hθ₁, h₁,
    Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero]
  refine (((hval.order μ lam).mul (hval.order μ ν)).mul (hval.order ⊥ μ)).mono (le_of_eq ?_)
  push_cast
  ring

/-- The part free of `a` of a pairing. -/
theorem coeff_zero_torusPairing (θ : YoungDiagram →₀ K) (μ : YoungDiagram) :
    (D.torusPairing θ μ).coeff 0 =
      θ.sum fun κ x => x * ((D.value κ μ).coeff 0 * (D.value ⊥ κ).coeff 0) := by
  rw [torusPairing, Finsupp.sum, Finsupp.sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.mul_coeff_zero]

/-- **The bound of the pairings bounds the coefficients.** -/
theorem hasOrderGE_of_tBound (hval : D.ValueBoundsT φ w)
    (hw : Function.Injective fun z : ℤ => w ^ z) (hb : D.TBound φ lam m k)
    {θ : YoungDiagram →₀ K} (hθ : D.IsTorusExpansion lam m k ν θ) (κ : YoungDiagram) :
    HasOrderGE φ (2 * ((rowMoment ν : ℤ) + (m + k) * rowMoment lam) - 2 * rowMoment κ) (θ κ) := by
  classical
  set E : ℤ := 2 * ((rowMoment ν : ℤ) + (m + k) * rowMoment lam) with hE
  by_cases hκ : κ ∈ θ.support
  swap
  · rw [Finsupp.notMem_support_iff.1 hκ]
    exact hasOrderGE_zero φ _
  intro i hi
  by_contra hne
  let P : ℤ → Prop := fun d =>
    d < E ∧ ∃ κ ∈ θ.support, (φ (θ κ)).coeff (d - 2 * rowMoment κ) ≠ 0
  have hbdd : ∃ b, ∀ z, P z → b ≤ z := by
    refine ⟨-∑ κ ∈ θ.support, |(φ (θ κ)).order|, ?_⟩
    rintro z ⟨-, κ', hκ', hz⟩
    have h1 : (φ (θ κ')).order ≤ z - 2 * rowMoment κ' := HahnSeries.order_le_of_coeff_ne_zero hz
    have h2 := Finset.single_le_sum (f := fun κ => |(φ (θ κ)).order|)
      (fun _ _ => abs_nonneg _) hκ'
    have h3 := neg_abs_le (φ (θ κ')).order
    omega
  obtain ⟨d, ⟨hdE, κ₁, hκ₁, hd⟩, hmin⟩ := Int.exists_least_of_bdd hbdd
    ⟨i + 2 * rowMoment κ, by omega, κ, hκ, by rwa [add_sub_cancel_right]⟩
  have hord : ∀ κ ∈ θ.support, HasOrderGE φ (d - 2 * rowMoment κ) (θ κ) := by
    intro κ' hκ' j hj
    by_contra hj0
    have := hmin (j + 2 * rowMoment κ') ⟨by omega, κ', hκ', by rwa [add_sub_cancel_right]⟩
    omega
  refine hd (eq_zero_of_sum_mul_zpow_rowDot hw
    (x := fun κ => (φ (θ κ)).coeff (d - 2 * rowMoment κ)) (fun μ => ?_) hκ₁)
  have h0 := hb ν θ hθ μ (d + 2 * rowMoment μ) (by linarith)
  rw [coeff_zero_torusPairing, Finsupp.sum, map_sum, HahnSeries.coeff_sum] at h0
  refine Eq.trans (Finset.sum_congr rfl fun κ hκ => ?_) h0
  rw [show d + 2 * (rowMoment μ : ℤ) =
      (d - 2 * rowMoment κ) + (2 * rowMoment μ + 2 * rowMoment κ) by ring,
    coeff_mul_of_hasOrderGE (hord κ hκ) ((hval.order κ μ).mul (hval.order ⊥ κ)),
    coeff_mul_of_hasOrderGE (hval.order κ μ) (hval.order ⊥ κ), hval.lead, hval.lead]
  simp [rowDot, YoungDiagram.colLen_eq_card, YoungDiagram.col]

/-- The moment of a partition below `m λ + ν` is at least `m n(λ) + n(ν)`. -/
theorem le_rowMoment_of_rowsLE {κ : YoungDiagram}
    (h : RowsLE κ (addRows (scaleRows m lam) ν)) :
    m * rowMoment lam + rowMoment ν ≤ rowMoment κ := by
  rw [← rowMoment_scaleRows, ← rowMoment_addRows]
  set μ := addRows (scaleRows m lam) ν
  set L := max (κ.colLen 0) (μ.colLen 0)
  have hκ : κ.colLen 0 ≤ L := le_max_left _ _
  have hμ : μ.colLen 0 ≤ L := le_max_right _ _
  have h1 := (le_sum_index_mul (L := L) (b := fun j => (κ.rowLen j : ℤ))
    (c := fun j => (μ.rowLen j : ℤ)) (fun i _ => by exact_mod_cast h.2 i)
    (by rw [← Nat.cast_sum, ← Nat.cast_sum, ← card_eq_sum hκ, ← card_eq_sum hμ, h.1])).1
  rw [rowMoment_eq_sum hκ, rowMoment_eq_sum hμ]
  exact_mod_cast h1

/-- **The step of the bound.** -/
theorem tBound_twist (hv : φ (v : K) = HahnSeries.single 1 1)
    (hc : φ (c : K) = HahnSeries.single 0 (w : F)) (hval : D.ValueBoundsT φ w)
    (hw : Function.Injective fun z : ℤ => w ^ z) (hb : D.TBound φ lam m k)
    {θ : YoungDiagram →₀ K} (hθ : D.IsTorusExpansion lam m k ν θ)
    (hdom : ∀ κ ∈ θ.support, RowsLE κ (addRows (scaleRows m lam) ν)) (μ : YoungDiagram) :
    HasOrderGE φ
      (2 * ((rowMoment μ : ℤ) + rowMoment ν + (m + ((m + k : ℕ) : ℤ)) * rowMoment lam))
      ((D.torusPairing (θ.sum fun κ x =>
        Finsupp.single κ ((twistRatio c v κ * (twistRatio c v ν)⁻¹ : Kˣ) * x)) μ).coeff 0) := by
  classical
  rw [coeff_zero_torusPairing, Finsupp.sum_sum_index (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _)]
  refine HasOrderGE.sum fun κ hκ => ?_
  dsimp only
  rw [Finsupp.sum_single_index (zero_mul _)]
  have hn : (m : ℤ) * rowMoment lam + rowMoment ν ≤ rowMoment κ := by
    exact_mod_cast le_rowMoment_of_rowsLE (hdom κ hκ)
  have hr := fun κ' => map_twistRatio_right hv hc κ'
  have hδ : HasOrderGE φ (2 * (rowMoment κ : ℤ) + -(2 * (rowMoment ν : ℤ)))
      ((twistRatio c v κ * (twistRatio c v ν)⁻¹ : Kˣ) : K) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    refine (hasOrderGE_of_eq_single (hr κ)).mul
      ((hasOrderGE_of_eq_single (hr ν)).inv ?_).1
    rw [hr ν, HahnSeries.coeff_single_same]
    exact zpow_ne_zero _ w.ne_zero
  refine ((hδ.mul (D.hasOrderGE_of_tBound hval hw hb hθ κ)).mul
    ((hval.order κ μ).mul (hval.order ⊥ κ))).mono ?_
  push_cast
  linarith

end MacdonaldData

end DAHA.TypeA
