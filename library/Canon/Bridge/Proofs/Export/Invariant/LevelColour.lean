/-
The colour of a level and the colour of the alcove.
-/
import Canon.Bridge.Proofs.Export.Invariant.AlcoveStrong
import Canon.Bridge.Proofs.Export.Invariant.ColourTransfer
import Canon.Bridge.Proofs.QuantumGroup.LevelAlcove
import Canon.Lemmas.RootSystem.Opposition
import Canon.QuantumInvariant.WRT.Level

/-!
# The colour of a level in the two parts of the library

The root of a level of this library is the root `exp (π i / (ℓ D))` of the older one, and the
weights of a level are those of its alcove, a set that the opposition involution keeps. So the
colour of quantum dimensions of the weights of a level matches the colour of the alcove, and is a
strong Kirby colour.

## Main statements

* `Export.coe_kirbyLevelRoot_toOther`, `Export.isPrimitiveRoot_kirbyLevelRoot_pow`
* `Export.colourMatches_alcoveColour`
* `Export.isStrongKirbyColor_levelColour`
-/

noncomputable section

open QuantumGroup QuantumInvariant WRT.Lie

namespace Export

section Opposition

variable {I : Type} [Fintype I] {C : CartanDatum I}

omit [Fintype I] in
/-- A longest word followed by negation keeps the order of the root lattice. -/
theorem neg_wordProd_nonneg {w : List I} (hw : C.IsLongestWord w) {μ : I →₀ ℤ}
    (hμ : ∀ i, 0 ≤ μ i) (i : I) : 0 ≤ -C.wordProd w μ i := by
  classical
  obtain ⟨τ, hτ⟩ := CartanDatum.IsLongestWord.exists_opposition C hw
  rw [← Finsupp.sum_single μ, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [← Finsupp.smul_single_one k (μ k), map_zsmul, hτ, Finsupp.smul_apply, Finsupp.neg_apply,
    Finsupp.single_apply]
  split_ifs <;> simp [hμ k]

/-- The longest element followed by negation fixes the highest root. -/
theorem neg_wordProd_highestRoot (hC : C.IsSimple) {w : List I} (hw : C.IsLongestWord w) :
    (fun i => -C.wordProd w (Finsupp.equivFunOnFinite.symm C.highestRoot) i) = C.highestRoot := by
  classical
  have hg := hC.1.isGreatest_highestRoot hC.2.1
  have hroots : ∀ (u : List I) {β : I → ℤ}, β ∈ C.roots →
      (fun i => -C.wordProd u (Finsupp.equivFunOnFinite.symm β) i) ∈ C.roots := by
    intro u β hβ
    obtain ⟨x, i, hxi⟩ := C.mem_roots_iff_exists_wordProd.1 hβ
    refine C.neg_mem_roots (C.mem_roots_iff_exists_wordProd.2 ⟨u ++ x, i, ?_⟩)
    subst hxi
    rw [C.wordProd_append, AddMonoidHom.comp_apply]
    simp
  refine le_antisymm (hg.2 (hroots w hg.1)) fun i => ?_
  have hle := hg.2 (hroots w.reverse hg.1)
  have h := neg_wordProd_nonneg hw (μ := Finsupp.equivFunOnFinite.symm C.highestRoot +
      C.wordProd w.reverse (Finsupp.equivFunOnFinite.symm C.highestRoot))
    (fun j => by simpa using sub_nonneg.2 (hle j)) i
  rw [map_add, Finsupp.add_apply, C.wordProd_apply_reverse, neg_add] at h
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at h
  linarith

/-- The opposition involution keeps the weights of a level. -/
theorem neg_weightWord_mem_levelWeights (hC : C.IsSimple) {w : List I} (hw : C.IsLongestWord w)
    {k : ℕ} {x : I → ℤ} (hx : x ∈ C.levelWeights k) :
    -C.weightWord w x ∈ C.levelWeights k := by
  classical
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply C hw
  obtain ⟨hf, hi, hdom, hle⟩ := C.mem_levelWeights_iff.1 hx
  refine C.mem_levelWeights_iff.2 ⟨hf, hi, fun i => by simpa [hσ] using hdom (σ i), ?_⟩
  have hrev := CartanDatum.IsLongestWord.reverse C hw
  have hform : C.form C.highestRoot (-C.weightWord w x) = C.form C.highestRoot x := by
    refine mul_left_cancel₀ (C.index_pos hC.1).ne' ?_
    have hθ : C.toWeight C.highestRoot = -C.weightWord w (C.toWeight C.highestRoot) := by
      conv_lhs => rw [← neg_wordProd_highestRoot hC hw]
      rw [show (fun i => -C.wordProd w (Finsupp.equivFunOnFinite.symm C.highestRoot) i) =
        -⇑(C.wordProd w (Finsupp.equivFunOnFinite.symm C.highestRoot)) from rfl,
        CartanDatum.toWeight_neg, C.toWeight_wordProd, Finsupp.coe_equivFunOnFinite_symm]
    rw [← CartanDatum.scaledWeightForm_toWeight_left, ← CartanDatum.scaledWeightForm_toWeight_left]
    conv_lhs => rw [hθ]
    rw [← C.scaledWeightForm_weightWord w (C.toWeight C.highestRoot) x,
      CartanDatum.scaledWeightForm]
    simp [CartanDatum.scaledWeightForm, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg]
  rw [CartanDatum.corootPairing, hform]
  exact hle

/-- A weight of the older part of the library is in the alcove of a level exactly when the weight of its
module here has that level. -/
theorem neg_weightWord_mem_levelWeights_iff (hC : C.IsSimple) {w : List I}
    (hw : C.IsLongestWord w) (k : ℕ) (g : I → ℕ) :
    (-C.weightWord w fun i => (g i : ℤ)) ∈ C.levelWeights k ↔
      g ∈ C.toOther.alcoveWeights k := by
  rw [(C.isNormalisedSimple_toOther hC).mem_alcoveWeights_iff,
    Canon.CartanDatum.shiftedLevel, CartanDatum.lacingNumber_toOther_eq_rootLengthRatio hC,
    CartanDatum.dualCoxeterNumber_toOther hC, CartanDatum.fundamentalAlcove_toOther hC]
  refine ⟨fun h => ?_, fun h => neg_weightWord_mem_levelWeights hC hw h⟩
  have h' := neg_weightWord_mem_levelWeights hC (CartanDatum.IsLongestWord.reverse C hw) h
  obtain ⟨τ, hτ⟩ := exists_equiv_weightWord_apply C (CartanDatum.IsLongestWord.reverse C hw)
  have e : -C.weightWord w.reverse (-C.weightWord w fun i => (g i : ℤ)) = fun i => (g i : ℤ) := by
    funext i
    have hh := congrFun (C.weightWord_reverse_weightWord w fun i => (g i : ℤ)) i
    rw [hτ] at hh
    simp [hτ, ← hh]
  rwa [e] at h'

end Opposition

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The root of a level of the older part of the library, as a number. -/
theorem coe_kirbyLevelRoot_toOther (hC : C.IsFiniteType) (ℓ : ℕ) :
    ((C.toOther.kirbyLevelRoot ℓ : ℂˣ) : ℂ) =
      Complex.exp (Real.pi * Complex.I / (ℓ * C.index)) := by
  rw [Canon.CartanDatum.kirbyLevelRoot, Units.val_mk0, ← C.natCast_connectionIndex_toOther hC,
    Int.cast_natCast]

/-- The power `2 D` of the root of the level `ℓ` is a primitive root of order `ℓ`. -/
theorem isPrimitiveRoot_kirbyLevelRoot_pow (hC : C.IsFiniteType) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    IsPrimitiveRoot (Complex.exp (Real.pi * Complex.I / (ℓ * C.index)) ^ (2 * C.index)) ℓ := by
  have hD : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC).ne'
  have hℓ' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  rw [← Complex.exp_int_mul]
  convert Complex.isPrimitiveRoot_exp ℓ hℓ.ne' using 2
  push_cast
  field_simp

/-- The root of a level is the root of the alcove of the older part of the library. -/
theorem param_eq_shiftedLevelRoot (hC : C.IsSimple) (k : ℕ) :
    IsLevelValue.param C k = ((C.toOther.shiftedLevelRoot k : ℂˣ) : ℂ) := by
  rw [show C.toOther.shiftedLevelRoot k = C.toOther.kirbyLevelRoot (C.toOther.shiftedLevel k)
    from rfl, coe_kirbyLevelRoot_toOther hC.1, Canon.CartanDatum.shiftedLevel,
    CartanDatum.lacingNumber_toOther_eq_rootLengthRatio hC,
    CartanDatum.dualCoxeterNumber_toOther hC, IsLevelValue.param]
  push_cast
  congr 1
  rw [show (2 : ℂ) * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber) =
    2 * (C.rootLengthRatio * (k + C.dualCoxeterNumber) * C.index) by ring, mul_assoc 2 (Real.pi : ℂ),
    mul_assoc, mul_div_mul_left _ _ two_ne_zero]

variable {k N : ℕ} {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I}

/-- The colour of a level of a module that has the weights of the level vanishes exactly outside
these weights. -/
theorem support_colour (hC : C.IsSimple) (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hlev : C.levelWeights k ⊆ Set.range col) :
    Function.support (IsLevelValue.colour C k ⊤ ρ col) = C.levelWeights k := by
  ext μ
  simp only [Function.mem_support, IsLevelValue.colour, AddSubgroup.mem_top, and_true, ne_eq,
    ite_eq_right_iff, not_forall, exists_prop]
  exact ⟨fun h => h.1, fun h => ⟨h, sum_K_neg_twoRho_ne_zero hC.1 hρ (hlev h)⟩⟩

/-- The colour of a level is a colour: finitely many dominant weights with coefficients in
`ℂ[v, v⁻¹]`. -/
theorem isColour_colour (hC : C.IsSimple) (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hlev : C.levelWeights k ⊆ Set.range col) :
    (Function.support (IsLevelValue.colour C k ⊤ ρ col)).Finite ∧
      (∀ μ ∈ Function.support (IsLevelValue.colour C k ⊤ ρ col), ∀ i, 0 ≤ μ i) ∧
      ∀ μ, IsLevelValue.colour C k ⊤ ρ col μ ∈ IsStrongKirbyColor.coeffRing C := by
  rw [support_colour hC hρ hlev]
  refine ⟨C.finite_levelWeights ⟨_, hC.1.isGreatest_highestRoot hC.2.1⟩ k,
    fun μ hμ => hμ.2.2.1, fun μ => ?_⟩
  rw [IsLevelValue.colour]
  split_ifs
  · exact quantumDim_mem_coeffRing hC.1 hρ μ
  · exact zero_mem _

/-- The colour of a level in a module with the weights of the level matches, in every such module,
the colour of the alcove of the older part of the library. -/
theorem colourMatches_alcoveColour (hC : C.IsSimple) {N' : ℕ}
    {ρ' : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N') (Fin N') (RatFunc ℂ)} {col' : Fin N' → I → ℤ}
    (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hlev : C.levelWeights k ⊆ Set.range col)
    (hρ' : IsLinkValue.IsHighestWeightSum C ratParam ρ' col') (hw₀ : C.IsLongestWord w₀)
    (hlev' : C.levelWeights k ⊆ Set.range col') :
    ColourMatches C (C.toOther.shiftedLevelRoot k) col' w₀ (IsLevelValue.colour C k ⊤ ρ col)
      (C.toOther.alcoveColour k) := by
  classical
  have hiff := neg_weightWord_mem_levelWeights_iff hC hw₀ k
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply C hw₀
  refine ⟨C.toOther.alcoveWeights k, fun g hg => ?_, fun g hg => hlev' ((hiff g).2 hg),
    fun μ hμ => ?_, fun g hg => ?_⟩
  · by_contra h
    exact Finsupp.mem_support_iff.1 hg (Canon.CartanDatum.alcoveColour_apply_of_notMem h)
  · have hμl : μ ∈ C.levelWeights k := support_colour hC hρ hlev ▸ hμ
    have he : (-C.weightWord w₀ fun i => ((μ (σ.symm i)).toNat : ℤ)) = μ := by
      funext i
      simpa [hσ] using hμl.2.2.1 i
    exact ⟨_, (hiff _).1 (he.symm ▸ hμl), he⟩
  · have hl := (hiff g).2 hg
    rw [IsLevelValue.colour, if_pos ⟨hl, AddSubgroup.mem_top _⟩,
      quantumDim_eq_of_isHighestWeightSum C ratParam ρ ρ'
        (QuantumInvariant.pow_index_pow_ne_one C ratParam hC.1 not_isOfFinOrder_ratFuncX)
        hρ hρ' hw₀ (hlev hl) (hlev' hl),
      Canon.CartanDatum.alcoveColour_apply hg]
    exact eval_quantumDim hρ' hw₀ hC.2.2 _ g (hlev' hl)

/-- **The colour of a level is a strong Kirby colour at the root of the level.** -/
theorem isStrongKirbyColor_levelColour (hC : C.IsSimple)
    (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hlev : C.levelWeights k ⊆ Set.range col) :
    IsStrongKirbyColor C (IsLevelValue.param C k) (IsLevelValue.colour C k ⊤ ρ col) := by
  rw [param_eq_shiftedLevelRoot hC]
  exact isStrongKirbyColor_of_isStrongKirbyColour hC
    (isStrongKirbyColour_alcoveColour (C.isNormalisedSimple_toOther hC) k)
    (isColour_colour hC hρ hlev) fun _ _ _ _ hρ' hw₀ hsupp =>
      colourMatches_alcoveColour hC hρ hlev hρ' hw₀ (support_colour hC hρ hlev ▸ hsupp)

end Export

end
