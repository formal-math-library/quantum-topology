import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Jets of functions of two variables with finite local algebra

The Taylor coefficients of a function of two variables are a function on pairs of exponents.  The
jet of order `K` of such a function is finite when, among the polynomials of degree at most `K`,
the multiples of the truncated partial derivatives span a subspace of codimension at most `K`.
Every jet becomes finite, in a higher order, by adding high powers of the two variables.

## Main definitions

* `CobordismLow.IsFiniteJet K c`: the gradient of `c` cuts out at most `K` dimensions in order `K`.

## Main results

* `CobordismLow.isFiniteJet_iff_exists_det_ne_zero`: finiteness is open in the coefficients.
* `CobordismLow.exists_isFiniteJet_extension`: higher terms make every jet finite.
-/

open Module

noncomputable section

namespace CobordismLow

/-- The pairs of exponents of the monomials of degree at most `K`. -/
abbrev JetIndex (K : ℕ) : Type := {q : Fin (K + 1) × Fin (K + 1) // (q.1 : ℕ) + q.2 ≤ K}

/-- The exponents as natural numbers. -/
def JetIndex.exponents {K : ℕ} (q : JetIndex K) : ℕ × ℕ := (q.1.1, q.1.2)

/-- The exponents determine the index. -/
theorem JetIndex.exponents_injective {K : ℕ} :
    Function.Injective (JetIndex.exponents (K := K)) := fun q q' h => by
  simp only [JetIndex.exponents, Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

/-- The index of a pair of exponents of degree at most `K`. -/
def JetIndex.mk {K : ℕ} (i j : ℕ) (h : i + j ≤ K) : JetIndex K :=
  ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩

/-- The exponents of a constructed index. -/
@[simp]
theorem JetIndex.exponents_mk {K : ℕ} (i j : ℕ) (h : i + j ≤ K) :
    (JetIndex.mk i j h).exponents = (i, j) := rfl

/-- The coefficients of the partial derivative in the first (`false`) or the second (`true`)
variable of the polynomial with coefficients `c`. -/
def gradCoeff (c : ℕ × ℕ → ℝ) : Bool → ℕ × ℕ → ℝ
  | false, q => ((q.1 : ℝ) + 1) * c (q.1 + 1, q.2)
  | true, q => ((q.2 : ℝ) + 1) * c (q.1, q.2 + 1)

/-- The product of a monomial with a partial derivative, truncated above the degree `K`. -/
def jetColumn (K : ℕ) (c : ℕ × ℕ → ℝ) (a : Bool × JetIndex K) :
    EuclideanSpace ℝ (JetIndex K) :=
  WithLp.toLp 2 fun β =>
    if a.2.exponents.1 ≤ β.exponents.1 ∧ a.2.exponents.2 ≤ β.exponents.2 then
      gradCoeff c a.1 (β.exponents.1 - a.2.exponents.1, β.exponents.2 - a.2.exponents.2)
    else 0

/-- The entries of the column of a jet. -/
theorem jetColumn_apply (K : ℕ) (c : ℕ × ℕ → ℝ) (a : Bool × JetIndex K) (β : JetIndex K) :
    jetColumn K c a β =
      if a.2.exponents.1 ≤ β.exponents.1 ∧ a.2.exponents.2 ≤ β.exponents.2 then
        gradCoeff c a.1 (β.exponents.1 - a.2.exponents.1, β.exponents.2 - a.2.exponents.2)
      else 0 := rfl

/-- The truncated multiples of the partial derivatives. -/
def gradientSpan (K : ℕ) (c : ℕ × ℕ → ℝ) : Submodule ℝ (EuclideanSpace ℝ (JetIndex K)) :=
  Submodule.span ℝ (Set.range (jetColumn K c))

/-- The jet of order `K` is finite: the truncated multiples of its partial derivatives have
codimension at most `K`. -/
def IsFiniteJet (K : ℕ) (c : ℕ × ℕ → ℝ) : Prop :=
  Fintype.card (JetIndex K) ≤ finrank ℝ (gradientSpan K c) + K

/-- The number of independent multiples that a finite jet has. -/
abbrev finiteRank (K : ℕ) : ℕ := Fintype.card (JetIndex K) - K

/-- The determinant of the Gram matrix of a choice of truncated multiples. -/
def jetMinor (K : ℕ) (c : ℕ × ℕ → ℝ) (s : Fin (finiteRank K) → Bool × JetIndex K) : ℝ :=
  (Matrix.gram ℝ fun a => jetColumn K c (s a)).det

/-- A jet is finite exactly when one of the minors does not vanish. -/
theorem isFiniteJet_iff_exists_det_ne_zero (K : ℕ) (c : ℕ × ℕ → ℝ) :
    IsFiniteJet K c ↔ ∃ s, jetMinor K c s ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, hfr, -, hfi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
      (Set.range (jetColumn K c))
    choose g hg using hfr
    have hr : finiteRank K ≤ finrank ℝ (gradientSpan K c) := by
      have : IsFiniteJet K c := h
      simp only [IsFiniteJet] at this
      simp only [finiteRank]
      omega
    refine ⟨g ∘ Fin.castLE hr, Matrix.det_gram_ne_zero_iff_linearIndependent.2 ?_⟩
    have := hfi.comp (Fin.castLE hr) (Fin.castLE_injective hr)
    simpa [Function.comp_def, hg] using this
  · rintro ⟨s, hs⟩
    have hli := Matrix.det_gram_ne_zero_iff_linearIndependent.1 hs
    have h1 := finrank_span_eq_card hli
    have h2 : Submodule.span ℝ (Set.range fun a => jetColumn K c (s a)) ≤ gradientSpan K c :=
      Submodule.span_mono (Set.range_comp_subset_range s (jetColumn K c))
    have h3 := Submodule.finrank_mono h2
    simp only [h1, Fintype.card_fin] at h3
    simp only [IsFiniteJet]
    simp only [finiteRank] at h3
    omega

/-- A jet to which the powers `K + 2` of both variables have been added above the degree
`K + 1`. -/
def extendJet (K : ℕ) (c : ℕ × ℕ → ℝ) (q : ℕ × ℕ) : ℝ :=
  if q.1 + q.2 ≤ K + 1 then c q else if q = (K + 2, 0) ∨ q = (0, K + 2) then 1 else 0

/-- With high powers of both variables added a jet is finite in the order `(K + 1) ^ 2`. -/
theorem isFiniteJet_extendJet (K : ℕ) (c : ℕ × ℕ → ℝ) :
    IsFiniteJet ((K + 1) ^ 2) (extendJet K c) := by
  classical
  set L := (K + 1) ^ 2 with hL
  set c' := extendJet K c
  let e : JetIndex L → EuclideanSpace ℝ (JetIndex L) := fun β => EuclideanSpace.single β 1
  let box : Set (JetIndex L) := {β | β.exponents.1 < K + 1 ∧ β.exponents.2 < K + 1}
  set S := gradientSpan L c' ⊔ Submodule.span ℝ (e '' box)
  have hcol : ∀ a, jetColumn L c' a = ∑ γ, jetColumn L c' a γ • e γ := fun a => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (JetIndex L) ℝ).sum_repr (jetColumn L c' a)]
    simp [e, EuclideanSpace.basisFun_apply]
  -- above the degree `K` a partial derivative has only its new top term
  have top : ∀ (b : Bool) (i j : ℕ), K + 1 ≤ i + j → gradCoeff c' b (i, j) =
      if (i, j) = (if b then (0, K + 1) else (K + 1, 0)) then (K : ℝ) + 2 else 0 := by
    intro b i j hij
    cases b <;> simp only [gradCoeff, c', extendJet, Prod.mk.injEq, Bool.false_eq_true, if_true,
      if_false]
    · rw [if_neg (by omega)]
      by_cases h : i = K + 1 ∧ j = 0
      · rw [if_pos h, if_pos (by omega), h.1]; push_cast; ring
      · rw [if_neg h, if_neg (by omega), mul_zero]
    · rw [if_neg (by omega)]
      by_cases h : i = 0 ∧ j = K + 1
      · rw [if_pos h, if_pos (by omega), h.2]; push_cast; ring
      · rw [if_neg h, if_neg (by omega), mul_zero]
  have hall : ∀ n, ∀ β : JetIndex L, β.exponents.1 + β.exponents.2 = n → e β ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro β hβ
      by_cases hb : β ∈ box
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨β, hb, rfl⟩)
      obtain ⟨b, α, hα⟩ : ∃ (b : Bool) (α : JetIndex L), β.exponents =
          (α.exponents.1 + (if b then 0 else K + 1), α.exponents.2 + (if b then K + 1 else 0)) := by
        have hle : β.exponents.1 + β.exponents.2 ≤ L := β.2
        by_cases h1 : K + 1 ≤ β.exponents.1
        · exact ⟨false, JetIndex.mk (β.exponents.1 - (K + 1)) β.exponents.2 (by omega),
            Prod.ext (by simp; omega) (by simp)⟩
        · have h2 : K + 1 ≤ β.exponents.2 := by
            by_contra h2
            exact hb ⟨by omega, by omega⟩
          exact ⟨true, JetIndex.mk β.exponents.1 (β.exponents.2 - (K + 1)) (by omega),
            Prod.ext (by simp) (by simp; omega)⟩
      have hcoef : jetColumn L c' (b, α) β = (K : ℝ) + 2 := by
        rw [jetColumn_apply, hα]
        cases b <;> simp [top]
      have hlow : ∀ γ ≠ β, jetColumn L c' (b, α) γ • e γ ∈ S := by
        intro γ hγ
        by_cases h0 : jetColumn L c' (b, α) γ = 0
        · simp [h0]
        refine S.smul_mem _ (ih _ ?_ γ rfl)
        have hγ' : γ.exponents ≠ β.exponents := fun h => hγ (JetIndex.exponents_injective h)
        rw [jetColumn_apply] at h0
        obtain ⟨hle, h0⟩ : (α.exponents.1 ≤ γ.exponents.1 ∧ α.exponents.2 ≤ γ.exponents.2) ∧
            gradCoeff c' b
              (γ.exponents.1 - α.exponents.1, γ.exponents.2 - α.exponents.2) ≠ 0 := by
          by_cases h : α.exponents.1 ≤ γ.exponents.1 ∧ α.exponents.2 ≤ γ.exponents.2
          · exact ⟨h, by simpa [h] using h0⟩
          · simp [h] at h0
        by_contra hlt
        rw [← hβ, hα] at hlt
        refine h0 ((top b _ _ ?_).trans (if_neg fun h => hγ' ?_))
        · cases b <;> simp at hlt <;> omega
        · rw [hα]
          cases b <;> simp [Prod.ext_iff] at h ⊢ <;> omega
      have hsum : ∑ γ ∈ Finset.univ.erase β, jetColumn L c' (b, α) γ • e γ ∈ S :=
        S.sum_mem fun γ hγ => hlow γ (Finset.ne_of_mem_erase hγ)
      have hmem : jetColumn L c' (b, α) ∈ S :=
        Submodule.mem_sup_left (Submodule.subset_span ⟨_, rfl⟩)
      rw [hcol, ← Finset.add_sum_erase _ _ (Finset.mem_univ β), S.add_mem_iff_left hsum,
        hcoef] at hmem
      exact (S.smul_mem_iff (by positivity : ((K : ℝ) + 2) ≠ 0)).1 hmem
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← (EuclideanSpace.basisFun (JetIndex L) ℝ).toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨β, rfl⟩
    simpa [e] using hall _ β rfl
  have h1 := Submodule.finrank_add_le_finrank_add_finrank (gradientSpan L c')
    (Submodule.span ℝ (e '' box))
  rw [show gradientSpan L c' ⊔ Submodule.span ℝ (e '' box) = ⊤ from htop, finrank_top,
    finrank_euclideanSpace] at h1
  have h2 : finrank ℝ (Submodule.span ℝ (e '' box)) ≤ L := by
    have : Fintype box := Fintype.ofFinite _
    rw [Set.image_eq_range]
    refine (finrank_range_le_card _).trans ?_
    let g : box → Fin (K + 1) × Fin (K + 1) := fun β => (⟨_, β.2.1⟩, ⟨_, β.2.2⟩)
    have hg : Function.Injective g := fun β β' h => by
      simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (JetIndex.exponents_injective (Prod.ext h.1 h.2))
    refine (Fintype.card_le_of_injective g hg).trans ?_
    simp [hL, pow_two]
  simp only [IsFiniteJet]
  omega

/-- Every jet of order `K` is the truncation of a finite jet of order `(K + 1) ^ 2`. -/
theorem exists_isFiniteJet_extension (K : ℕ) (c : ℕ × ℕ → ℝ) :
    ∃ c', (∀ i j, i + j ≤ K + 1 → c' (i, j) = c (i, j)) ∧ IsFiniteJet ((K + 1) ^ 2) c' :=
  ⟨extendJet K c, fun _ _ h => if_pos h, isFiniteJet_extendJet K c⟩

end CobordismLow
