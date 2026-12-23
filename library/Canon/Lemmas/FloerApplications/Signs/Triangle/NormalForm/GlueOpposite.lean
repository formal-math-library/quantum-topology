/-
Strips glued at the two outer ends of the triangle commute.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueExist

/-!
# Gluings at opposite ends

A triangle with strips glued at both outer ends is framed as soon as both necks are long, and
either gluing may be done first.  So the signs of gluing at the two ends commute.

## Main results

* `FarFloer.Signs.exists_hasInverse_sideAppend_twice`: the framings.
* `FarFloer.Signs.IsSideSign.comm`: the signs commute.
-/

open Set Filter Topology SingularInstanton
open HeegaardFloer (strip stripTargets stripForms StripBorder)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleForms triangleTargets)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {σ : ℤˣ} {R : ℝ} {V₁ V₂ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {S S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {a b c e₁ e₁' e₂ e₂' x x' y y' : Fin d → ℝ}

/-- Both necks long, the pieces at the two ends frame. -/
theorem exists_hasInverse_sideAppend_twice (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) (he₁ : IsGeneric e₁) (he₁' : IsGeneric e₁') (he₂ : IsGeneric e₂)
    (he₂' : IsGeneric e₂') (hS : IsTrianglePotential a b c S) (hS₁ : IsPotential e₁ e₁' S₁)
    (hS₂ : IsPotential e₂ e₂' S₂) (hJ₁ : IsJunction (-σ) R V₁ S S₁)
    (hJ₂ : IsJunction σ R V₂ S S₂) {g f₁ f₂ : StripBorder d} (hg : IsTriangleFraming g S)
    (hf₁ : IsModelFraming f₁ S₁) (hf₂ : IsModelFraming f₂ S₂) :
    ∃ C L, ∀ T ≥ L, ∀ T' ≥ L, ∀ a' b' c' a'' b'' c'',
      IsTrianglePotential a' b' c' (sideField (-σ) S S₁ T) →
      IsTrianglePotential a'' b'' c'' (sideField σ (sideField (-σ) S S₁ T) S₂ T') →
        HasInverse (W := TriangleW d) rep (triangleSpaces d)
          (triangleModelMap d (sideField σ (sideField (-σ) S S₁ T) S₂ T'))
          (sideAppend σ (sideBorder σ f₂ T') (sideAppend (-σ) (sideBorder (-σ) f₁ T) g)) C := by
  obtain ⟨C, L, h⟩ := exists_hasInverse_sideField_twice (σ := σ) ha hb hc he₁ he₁' he₂ he₂' hS
    hS₁ hS₂ hJ₁ hJ₂ hg hf₁ hf₂
  refine ⟨C, L, fun T hT T' hT' a' b' c' a'' b'' c'' hA hB => ?_⟩
  have := h T hT T' hT' a' b' c' a'' b'' c'' hA hB
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [sideAppend, neg_neg, firstOf_one, firstOf_neg_one] at this ⊢
  exacts [this.1, this.2]

variable {s s' sgn₀₀ sgn₁₀ sgn₀₁ sgn₁₁ : SignFunction d} {k k' k₁ k₁' : ℤ}

/-- The orientation of pieces glued at one end and then at the other, for late times. -/
theorem exists_twice_value {σ' : ℤˣ} (hσ : σ' = -σ)
    (h' : IsSideSign σ' y' x' x b s' sgn₀₀ sgn₀₁ k')
    (h : IsSideSign σ y x y' b s sgn₀₁ sgn₁₁ k₁)
    (hS : IsTrianglePotential (firstOf σ x x') b (firstOf (-σ) x x') S)
    (hR : IsTriangleStaticPotential (firstOf σ x x') b (firstOf (-σ) x x') R S)
    (hS₁ : IsPotential (firstOf σ' y' x') (firstOf (-σ') y' x') S₁)
    (hR₁ : IsStatic (firstOf σ' y' x') (firstOf (-σ') y' x') R S₁)
    (hS₂ : IsPotential (firstOf σ y x) (firstOf (-σ) y x) S₂)
    (hR₂ : IsStatic (firstOf σ y x) (firstOf (-σ) y x) R S₂) {g f₁ f₂ : StripBorder d}
    (hg : IsTriangleFraming g S) (hf₁ : IsModelFraming f₁ S₁) (hf₂ : IsModelFraming f₂ S₂)
    (L : ℝ) :
    ∃ T ≥ L, ∃ T' ≥ L,
      IsTriangleFraming (sideAppend σ (sideBorder σ f₂ T') (sideAppend σ' (sideBorder σ' f₁ T) g))
          (sideField σ (sideField σ' S S₁ T) S₂ T') ∧
        sgn₁₁ (sideField σ (sideField σ' S S₁ T) S₂ T')
            (sideAppend σ (sideBorder σ f₂ T') (sideAppend σ' (sideBorder σ' f₁ T) g)) =
          k₁ * k' * (sideReorder σ f₂ (sideAppend σ' f₁ g) * sideReorder σ' f₁ g *
            (s S₂ f₂ * s' S₁ f₁ * sgn₀₀ S g)) := by
  subst hσ
  simp only [IsSideSign, neg_neg, firstOf_neg] at h' h hS hR hS₁ hR₁ hS₂ hR₂
  obtain ⟨A, hA⟩ := h' R S S₁ g f₁ hS hR hS₁ hR₁ hg hf₁
  obtain ⟨L₁, hP⟩ := exists_isTrianglePotential_side (-σ) y' x' x b R
  obtain ⟨L₂, hSt⟩ := exists_isTriangleStaticPotential_side (-σ) y' x' x b R
  have hJ := isJunction_side (σ := -σ) (x := x') (o := x) (y := y') (b := b) (S := S) (S' := S₁)
    (R := R) (by simpa [firstOf_neg] using hR) (by simpa [firstOf_neg] using hR₁)
  simp only [neg_neg, firstOf_neg] at hP hSt
  set T := max (max A L) (max (max L₁ L₂) 0)
  obtain ⟨hF, v⟩ := hA T ((le_max_left _ _).trans (le_max_left _ _))
  have hT₁ : L₁ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hT₂ : L₂ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hT0 : 0 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨A', hA'⟩ := h (2 * T + R) _ S₂ _ f₂ (hP T hT₁ S S₁ _ hS hS₁ hJ)
    (hSt T hT₂ S S₁ hS hR hS₁ hR₁) hS₂ (hR₂.mono (by linarith)) hF hf₂
  obtain ⟨hF', v'⟩ := hA' (max A' L) (le_max_left _ _)
  refine ⟨T, (le_max_right _ _).trans (le_max_left _ _), max A' L, le_max_right _ _, hF', ?_⟩
  rw [v', v, sideReorder_congr σ (f' := f₂) (g' := sideAppend (-σ) f₁ g) rfl rfl
    (by rw [(sideAppend_level _ _ _).1, (sideAppend_level _ _ _).1, (sideBorder_level _ _ _).1])
    (by rw [(sideAppend_level _ _ _).2, (sideAppend_level _ _ _).2, (sideBorder_level _ _ _).2])]
  ring

-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **Gluing signs at the two outer ends commute.** -/
theorem IsSideSign.comm (hy : IsGeneric y) (hy' : IsGeneric y') (hx : IsGeneric x)
    (hx' : IsGeneric x') (hb : IsGeneric b)
    (hs : IsModelSign (firstOf σ y x) (firstOf (-σ) y x) s)
    (hs' : IsModelSign (firstOf (-σ) y' x') (firstOf σ y' x') s')
    (hsgn₀₀ : IsTriangleModelSign (firstOf σ x x') b (firstOf (-σ) x x') sgn₀₀)
    (hsgn₁₁ : IsTriangleModelSign (firstOf σ y y') b (firstOf (-σ) y y') sgn₁₁)
    (h : IsSideSign σ y x x' b s sgn₀₀ sgn₁₀ k)
    (h' : IsSideSign (-σ) y' x' x b s' sgn₀₀ sgn₀₁ k')
    (h₁ : IsSideSign σ y x y' b s sgn₀₁ sgn₁₁ k₁)
    (h₁' : IsSideSign (-σ) y' x' y b s' sgn₁₀ sgn₁₁ k₁') : k₁ * k' = k₁' * k := by
  obtain ⟨R, S, S₂, g, f₂, hS, hR, hS₂, hR₂, hg, hf₂⟩ := exists_side_pieces hy hx hx' hb σ
  obtain ⟨S₁, hS₁, hR₀⟩ := exists_static_potential (firstOf (-σ) y' x') (firstOf σ y' x')
  have hR₁ := hR₀.mono hR.1
  obtain ⟨f₁, hf₁⟩ := (realisation d).exists_framing
    ((Orientation.stripModel d).realises _ _ _ (isGeneric_firstOf hy' hx' (-σ))
      (isGeneric_firstOf hy' hx' σ) hS₁)
    ((Orientation.stripModel d).isFredholm _ _ _ (isGeneric_firstOf hy' hx' (-σ))
      (isGeneric_firstOf hy' hx' σ) hS₁)
  have hz₁ := isGeneric_firstOf hy hy' σ
  have hz₂ := isGeneric_firstOf hy hy' (-σ)
  have hJ₂ := isJunction_side hR hR₂
  have hJ₁ := isJunction_side (σ := -σ) (x := x') (o := x) (y := y') (b := b) (S := S) (S' := S₁)
    (R := R) (by simpa [firstOf_neg] using hR) (by simpa [firstOf_neg] using hR₁)
  obtain ⟨C, L₁, htw⟩ := exists_hasInverse_sideAppend_twice (σ := σ) (isGeneric_firstOf hx hx' σ)
    hb (isGeneric_firstOf hx hx' (-σ)) (isGeneric_firstOf hy' hx' (-σ))
    (isGeneric_firstOf hy' hx' σ) (isGeneric_firstOf hy hx σ) (isGeneric_firstOf hy hx (-σ))
    hS hS₁ hS₂ hJ₁ hJ₂ hg hf₁ hf₂
  obtain ⟨C', L₂, htw'⟩ := exists_hasInverse_sideAppend_twice (σ := -σ)
    (isGeneric_firstOf hx hx' σ) hb (isGeneric_firstOf hx hx' (-σ)) (isGeneric_firstOf hy hx σ)
    (isGeneric_firstOf hy hx (-σ)) (isGeneric_firstOf hy' hx' (-σ)) (isGeneric_firstOf hy' hx' σ)
    hS hS₂ hS₁ (by rwa [neg_neg]) hJ₁ hg hf₂ hf₁
  obtain ⟨L₃, hP₁⟩ := exists_isTrianglePotential_side (-σ) y' x' x b R
  obtain ⟨L₄, hP₂⟩ := exists_isTrianglePotential_side σ y x x' b R
  obtain ⟨L₅, hP₃⟩ := exists_isTrianglePotential_side σ y x y' b R
  obtain ⟨L₆, hc₁⟩ := exists_isContinuousBorder_sideBorder hf₁.1 hf₁.2.1
  obtain ⟨L₇, hc₂⟩ := exists_isContinuousBorder_sideBorder hf₂.1 hf₂.2.1
  obtain ⟨L, l₁, l₂, l₃, l₄, l₅, l₆, l₇, lR⟩ : ∃ L, L₁ ≤ L ∧ L₂ ≤ L ∧ L₃ ≤ L ∧ L₄ ≤ L ∧
      L₅ ≤ L ∧ L₆ ≤ L ∧ L₇ ≤ L ∧ R + 1 ≤ L := by
    refine ⟨|L₁| + |L₂| + |L₃| + |L₄| + |L₅| + |L₆| + |L₇| + (|R| + 1), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_abs_self L₁, le_abs_self L₂, le_abs_self L₃, le_abs_self L₄, le_abs_self L₅,
        le_abs_self L₆, le_abs_self L₇, le_abs_self R, abs_nonneg L₁, abs_nonneg L₂, abs_nonneg L₃,
        abs_nonneg L₄, abs_nonneg L₅, abs_nonneg L₆, abs_nonneg L₇, abs_nonneg R]
  have hR1 := hR.1
  have hpot : ∀ T ≥ L, ∀ T' ≥ L,
      (IsTrianglePotential (firstOf σ x y') b (firstOf (-σ) x y') (sideField (-σ) S S₁ T) ∧
        IsTrianglePotential (firstOf σ y y') b (firstOf (-σ) y y')
          (sideField σ (sideField (-σ) S S₁ T) S₂ T')) := fun T hT T' hT' => by
    have hA : IsTrianglePotential (firstOf σ x y') b (firstOf (-σ) x y')
        (sideField (-σ) S S₁ T) := by
      simpa [firstOf_neg] using hP₁ T (l₃.trans hT) S S₁ _ (by simpa [firstOf_neg] using hS)
        (by simpa [firstOf_neg] using hS₁) hJ₁
    exact ⟨hA, hP₃ T' (l₅.trans hT') _ S₂ _ hA hS₂ (hJ₂.opposite (by linarith))⟩
  -- the two orders
  obtain ⟨T, hT, T', hT', -, v⟩ :=
    exists_twice_value rfl h' h₁ hS hR (by rwa [neg_neg]) (by rwa [neg_neg]) hS₂ hR₂ hg hf₁ hf₂ L
  obtain ⟨U', hU', U, hU, hFr, w⟩ := exists_twice_value (σ := -σ) (σ' := σ)
    (x := x') (x' := x) (neg_neg σ).symm h h₁' (by simpa [firstOf_neg] using hS)
    (by simpa [firstOf_neg] using hR) hS₂ hR₂ (by rwa [neg_neg]) (by rwa [neg_neg]) hg hf₂ hf₁ L
  have hG := hpot U hU U' hU'
  have hFr' := (htw U (l₁.trans hU) U' (l₁.trans hU') _ _ _ _ _ _ hG.1 hG.2).isTriangleFraming
    hz₁ hb hz₂ hG.2
  have hswap : sideField σ (sideField (-σ) S S₁ U) S₂ U' =
      sideField (-σ) (sideField σ S S₂ U') S₁ U :=
    sideField_comm (by linarith) (by linarith)
  rw [← hswap] at hFr w
  rw [← hsgn₁₁.sideAppend_comm hz₁ hb hz₂ hG.2 σ hFr' hFr, ← sideReorder_comm] at w
  -- both necks moved
  let P : ℝ → ℝ := fun τ => T + τ * (U - T)
  let Q : ℝ → ℝ := fun τ => T' + τ * (U' - T')
  have hPc : ContinuousOn P (Icc 0 1) := by fun_prop
  have hQc : ContinuousOn Q (Icc 0 1) := by fun_prop
  have hPQ : ∀ τ ∈ Icc (0 : ℝ) 1, L ≤ P τ ∧ L ≤ Q τ := fun τ hτ => by
    constructor <;> simp only [P, Q] <;>
      nlinarith [mul_le_mul_of_nonneg_left hT (sub_nonneg.2 hτ.2),
        mul_le_mul_of_nonneg_left hU hτ.1, mul_le_mul_of_nonneg_left hT' (sub_nonneg.2 hτ.2),
        mul_le_mul_of_nonneg_left hU' hτ.1]
  have hmove := hsgn₁₁.eq_of_continuous hz₁ hb hz₂ isPreconnected_Icc
    (A := fun τ => sideField σ (sideField (-σ) S S₁ (P τ)) S₂ (Q τ))
    (β := fun τ => sideAppend σ (sideBorder σ f₂ (Q τ))
      (sideAppend (-σ) (sideBorder (-σ) f₁ (P τ)) g))
    (fun τ hτ => (hpot _ (hPQ τ hτ).1 _ (hPQ τ hτ).2).2)
    (isTriangleSupContinuous_sideField (A' := fun _ => S₂) (W := fun _ => diagI x) (R := R) hQc
      (fun τ hτ => hJ₂.opposite (by linarith [(hPQ τ hτ).1]))
      (fun τ hτ => by linarith [(hPQ τ hτ).2])
      (isTriangleSupContinuous_sideField (A := fun _ => S) (A' := fun _ => S₁)
        (W := fun _ => diagI x') (R := R) hPc (fun _ _ => hJ₁)
        (fun τ hτ => by linarith [(hPQ τ hτ).1])
        (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
        (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
        fun _ _ => ⟨_, _, _, hS₁, hR₁⟩)
      (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
      fun _ _ => ⟨_, _, _, hS₂, hR₂⟩)
    ((hc₂ σ _ Q hQc fun τ hτ => l₇.trans (hPQ τ hτ).2).sideAppend
      ((hc₁ (-σ) _ P hPc fun τ hτ => l₆.trans (hPQ τ hτ).1).sideAppend
        (isContinuousBorder_const _ g) (-σ)) σ)
    (fun τ hτ => (htw _ (l₁.trans (hPQ τ hτ).1) _ (l₁.trans (hPQ τ hτ).2) _ _ _ _ _ _
      (hpot _ (hPQ τ hτ).1 _ (hPQ τ hτ).2).1
      (hpot _ (hPQ τ hτ).1 _ (hPQ τ hτ).2).2).isTriangleFraming hz₁ hb hz₂
        (hpot _ (hPQ τ hτ).1 _ (hPQ τ hτ).2).2)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [P, Q, zero_mul, add_zero, one_mul, add_sub_cancel] at hmove
  rw [v, w] at hmove
  have hρ : sideReorder σ f₂ (sideAppend (-σ) f₁ g) * sideReorder (-σ) f₁ g *
      (s S₂ f₂ * s' S₁ f₁ * sgn₀₀ S g) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
      (mul_ne_zero (mul_ne_zero (Int.isUnit_iff.2 (hs.eq_one_or _ _ hS₂ hf₂)).ne_zero
        (Int.isUnit_iff.2 (hs'.eq_one_or _ _ hS₁ hf₁)).ne_zero)
        (Int.isUnit_iff.2 (hsgn₀₀.eq_one_or _ _ hS hg)).ne_zero)
  refine mul_right_cancel₀ hρ ?_
  linear_combination -hmove

end FarFloer.Signs
