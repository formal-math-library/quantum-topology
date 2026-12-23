import Canon.CategoryTheory.Monoidal.Fusion.GaussSum
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.IntervalCases

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory

open scoped NNRat

local notation "ℚ>0ˣ⧸□" => (ℚ≥0)ˣ ⧸ MonoidHom.range (powMonoidHom 2 : (ℚ≥0)ˣ →* (ℚ≥0)ˣ)

namespace CategoryTheory.GaussSumSanity

section Degree

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- `deg X` is the class of `FPdim(X)²` when `FPdim(X)² = q` is a positive rational. Catches the
degree taken as the class of `FPdim(X)` (wrong for `FPdim(X) = √2`, or `FPdim(X) = 2`).
Catalogue: qt-def-homogeneous-component-ox-c-of-the-grading. -/
theorem frobeniusPerronDegree_eq_mk_of_sq (X : SimpleClass C) (q : (ℚ≥0)ˣ)
    (h : ((q : ℚ≥0) : ℝ) = frobeniusPerronDim k X.1.out ^ 2) :
    frobeniusPerronDegree k X = QuotientGroup.mk q := by
  have hex : ∃ q : (ℚ≥0)ˣ, ((q : ℚ≥0) : ℝ) = frobeniusPerronDim k X.1.out ^ 2 := ⟨q, h⟩
  rw [frobeniusPerronDegree, dif_pos hex]
  congr 1
  exact Units.ext (NNRat.cast_injective (hex.choose_spec.trans h.symm))

/-- Test, easy inclusion `O(C^int) ⊂ O_1(C)`: a simple of integer `FPdim(X) = n ≠ 0` lies in
`O_1(C)`. Catches a component that classifies `FPdim(X)` rather than `FPdim(X)²` (`FPdim 2` would
land in `O_2`). Catalogue: qt-def-homogeneous-component-ox-c-of-the-grading. -/
theorem mem_frobeniusPerronComponent_one_of_eq_natCast (X : SimpleClass C) (n : ℕ) (hn : n ≠ 0)
    (h : frobeniusPerronDim k X.1.out = n) : X ∈ frobeniusPerronComponent k C 1 := by
  have hq : (n : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hex : ∃ q : (ℚ≥0)ˣ, ((q : ℚ≥0) : ℝ) = frobeniusPerronDim k X.1.out ^ 2 :=
    ⟨Units.mk0 (n : ℚ≥0) hq ^ 2, by rw [h]; simp⟩
  show frobeniusPerronDegree k X = 1
  rw [frobeniusPerronDegree, dif_pos hex, QuotientGroup.eq_one_iff]
  have h2 : ((hex.choose : ℚ≥0) : ℝ) = ((Units.mk0 (n : ℚ≥0) hq ^ 2 : (ℚ≥0)ˣ) : ℚ≥0) := by
    rw [hex.choose_spec, h]; simp
  rw [show hex.choose = Units.mk0 (n : ℚ≥0) hq ^ 2 from Units.ext (NNRat.cast_injective h2)]
  exact MonoidHom.mem_range.2 ⟨_, rfl⟩

/-- Test, converse up to rationality: a simple of `O_1(C)` whose `FPdim(X)²` is a positive
rational has rational `FPdim(X)`. Catches a trivial component drawn too large (admitting
`FPdim √2`). Catalogue: qt-def-homogeneous-component-ox-c-of-the-grading. -/
theorem exists_nnrat_frobeniusPerronDim_of_mem_one (X : SimpleClass C)
    (hX : X ∈ frobeniusPerronComponent k C 1) (q : (ℚ≥0)ˣ)
    (h : ((q : ℚ≥0) : ℝ) = frobeniusPerronDim k X.1.out ^ 2) :
    ∃ r : ℚ≥0, frobeniusPerronDim k X.1.out = r := by
  have hex : ∃ q : (ℚ≥0)ˣ, ((q : ℚ≥0) : ℝ) = frobeniusPerronDim k X.1.out ^ 2 := ⟨q, h⟩
  have h1 : frobeniusPerronDegree k X = 1 := hX
  rw [frobeniusPerronDegree, dif_pos hex, QuotientGroup.eq_one_iff] at h1
  obtain ⟨r, hr⟩ := MonoidHom.mem_range.1 h1
  have hnn : 0 ≤ frobeniusPerronDim k X.1.out := Real.sSup_nonneg fun x hx => hx.1
  have h3 : ((r : ℚ≥0) : ℝ) ^ 2 = frobeniusPerronDim k X.1.out ^ 2 := by
    rw [← hex.choose_spec, ← hr]; simp
  exact ⟨r, ((sq_eq_sq₀ (NNRat.cast_nonneg _) hnn).1 h3).symm⟩

/-- Degenerate case: the zero object lies in `C^int` (it has no simple summand). Catches a carrier
requiring a simple summand, or reading integrality off the object rather than its summands.
Catalogue: qt-con-the-symmetric-subcategory-a-centralizing-the-maximal-integra. -/
theorem maximalIntegralSubcategory_of_isZero {W : C} (hW : Limits.IsZero W) :
    maximalIntegralSubcategory k C W := by
  intro Z ⟨e⟩
  have := Z.2
  have h : 𝟙 Z.1.out = 0 := by rw [← e.retract, hW.eq_of_tgt e.i 0, Limits.zero_comp]
  exact absurd h (id_nonzero Z.1.out)

/-- Non-instance: a simple of `FPdim √2` (the `σ` of the Ising category) is not in `C^int`.
Catches `C^int` drawn by `FPdim(Z)² ∈ ℕ` (all of a weakly integral `C`) or with no condition.
Catalogue: qt-con-the-symmetric-subcategory-a-centralizing-the-maximal-integra. -/
theorem not_maximalIntegralSubcategory_of_eq_sqrt_two (Z : SimpleClass C)
    (h : frobeniusPerronDim k Z.1.out = Real.sqrt 2) :
    ¬ maximalIntegralSubcategory k C Z.1.out := fun hZ => by
  obtain ⟨n, hn⟩ := hZ Z ⟨⟨𝟙 _, 𝟙 _, Category.comp_id _⟩⟩
  rw [h] at hn
  exact irrational_sqrt_two.ne_nat n hn

end Degree

section Centralizer

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- Every transparent object (Müger centre `C′`) lies in `A = (C^int)′`. Catches `A` taken as a
subcategory not defined by centralizing (e.g. `C^int` itself when `C^int` misses `C′`).
Catalogue: qt-con-the-symmetric-subcategory-a-centralizing-the-maximal-integra. -/
theorem mugerCenter_le_integralCentralizer :
    mugerCenter C ≤ integralCentralizer k C := by
  intro X hX Y _
  have h : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := hX Y
  refine (cancel_epi (β_ X Y).hom).1 ?_
  rw [← Category.assoc, h, Category.id_comp, Category.comp_id]

/-- For an integral `C`, `C^int = C` and `A = (C^int)′` is the Müger centre `C′`. Catches
`A = C^int` (then `A = C ≠ C′` for non-degenerate integral `C`), and `C^int` confused with `C_pt`
(summands of `FPdim 1`).
Catalogue: qt-con-the-symmetric-subcategory-a-centralizing-the-maximal-integra. -/
theorem integralCentralizer_eq_mugerCenter_of_isIntegral [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] (hC : IsIntegralFusionCategory k C) :
    integralCentralizer k C = mugerCenter C := by
  refine le_antisymm ?_ (mugerCenter_le_integralCentralizer k)
  intro X hX Y
  have hY : maximalIntegralSubcategory k C Y := fun Z _ => hC.2 Z.1.out Z.2
  have h1 : (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 (Y ⊗ X) := hX hY
  refine (cancel_epi (β_ Y X).hom).1 ?_
  rw [← Category.assoc, h1, Category.id_comp, Category.comp_id]

end Centralizer

section Invariant

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- `χ(X) = s` when `c_{X,X} = s · id_{X ⊗ X}` (and `X ⊗ X ≠ 0`). Catches `χ` read off the double
braiding `c_{X,X}²` (value `s²`, trivial on the odd line of `sVec`).
Catalogue: qt-def-the-invariant-xc-of-a-weakly-integral-non-degenerate-braided. -/
theorem selfBraidingScalar_eq {X : C} (s : kˣ) (h : (β_ X X).hom = (s : k) • 𝟙 (X ⊗ X))
    (h0 : 𝟙 (X ⊗ X) ≠ 0) : selfBraidingScalar k X = s := by
  have hex : ∃ s : kˣ, (β_ X X).hom = (s : k) • 𝟙 (X ⊗ X) := ⟨s, h⟩
  rw [selfBraidingScalar, dif_pos hex]
  apply Units.ext
  have h3 : ((hex.choose : k) - s) • 𝟙 (X ⊗ X) = 0 := by
    rw [sub_smul, ← hex.choose_spec, ← h, sub_self]
  by_contra hne
  apply h0
  rw [← one_smul k (𝟙 (X ⊗ X)), ← inv_mul_cancel₀ (sub_ne_zero.2 hne), mul_smul, h3, smul_zero]

/-- If every simple object has `FPdim = 1` (e.g. `C` pointed), then `Γ = {1}` and
`ξ(C) = 1`. Catches a defining condition vacuous on empty components (`ξ(C)` leaving `Γ`) and a
degree read off `FPdim(X)` in place of `FPdim(X)²`.
Catalogue: qt-def-the-invariant-xc-of-a-weakly-integral-non-degenerate-braided. -/
theorem squareClassInvariant_eq_one_of_frobeniusPerronDim_eq_one
    (h : ∀ Y : SimpleClass C, frobeniusPerronDim k Y.1.out = 1) :
    squareClassInvariant k C = 1 := by
  have hdeg : ∀ Y : SimpleClass C, frobeniusPerronDegree k Y = 1 := by
    intro Y
    have hex : ∃ q : (ℚ≥0)ˣ, ((q : ℚ≥0) : ℝ) = frobeniusPerronDim k Y.1.out ^ 2 :=
      ⟨1, by simp [h Y]⟩
    rw [frobeniusPerronDegree, dif_pos hex, QuotientGroup.eq_one_iff]
    have h1 : hex.choose = 1 :=
      Units.ext (NNRat.cast_injective (by rw [hex.choose_spec, h Y]; simp))
    rw [h1]
    exact one_mem _
  rw [squareClassInvariant]
  split_ifs with hex
  · obtain ⟨Y, hY, -⟩ := hex.choose_spec
    rw [← hY, hdeg Y]
  · rfl

/-- If some simple `Y` has `⟨a, Y⟩ = χ(a)` for every simple `a ∈ A`, then `ξ(C)` is the degree
of such a simple. Catches `ξ(C)` defined by the trivial character (`⟨a, x⟩ = 1`) or not tied to
`χ`. Catalogue: qt-def-the-invariant-xc-of-a-weakly-integral-non-degenerate-braided. -/
theorem exists_degree_eq_squareClassInvariant (Y : SimpleClass C)
    (hY : ∀ a : SimpleClass C, integralCentralizer k C a.1.out →
      doubleBraidingScalar k a.1.out Y.1.out = selfBraidingScalar k a.1.out) :
    ∃ Y' : SimpleClass C, frobeniusPerronDegree k Y' = squareClassInvariant k C ∧
      ∀ a : SimpleClass C, integralCentralizer k C a.1.out →
        doubleBraidingScalar k a.1.out Y'.1.out = selfBraidingScalar k a.1.out := by
  have hex : ∃ x : ℚ>0ˣ⧸□, ∃ Y : SimpleClass C, frobeniusPerronDegree k Y = x ∧
      ∀ a : SimpleClass C, integralCentralizer k C a.1.out →
        doubleBraidingScalar k a.1.out Y.1.out = selfBraidingScalar k a.1.out :=
    ⟨_, Y, rfl, hY⟩
  rw [squareClassInvariant, dif_pos hex]
  exact hex.choose_spec

end Invariant

section GaussSum

/-- The square-free representative of the class of `2` is `2` (not `1`: `2` is not a square).
Catches `n_C` read from an arbitrary representative of the class, not the square-free one.
Catalogue: qt-def-gauss-frobenius-perron-sum. -/
theorem squarefreeRep_mk_two :
    NNRat.squarefreeRep (QuotientGroup.mk (Units.mk0 (2 : ℚ≥0) two_ne_zero) : ℚ>0ˣ⧸□) = 2 := by
  classical
  have h2 : Squarefree (2 : ℕ) := Nat.prime_two.prime.squarefree
  have hex : ∃ n : ℕ, Squarefree n ∧ ∃ q : (ℚ≥0)ˣ, (q : ℚ≥0) = n ∧
      (QuotientGroup.mk q : ℚ>0ˣ⧸□) = QuotientGroup.mk (Units.mk0 (2 : ℚ≥0) two_ne_zero) :=
    ⟨2, h2, Units.mk0 (2 : ℚ≥0) two_ne_zero, by simp, rfl⟩
  rw [NNRat.squarefreeRep, dif_pos hex, Nat.find_eq_iff]
  refine ⟨⟨h2, Units.mk0 (2 : ℚ≥0) two_ne_zero, by simp, rfl⟩, ?_⟩
  intro n hn hp
  obtain ⟨hsq, q, hq, hmk⟩ := hp
  interval_cases n
  · exact not_squarefree_zero hsq
  · have hq1 : q = 1 := Units.ext (by simpa using hq)
    rw [hq1, QuotientGroup.eq, inv_one, one_mul] at hmk
    obtain ⟨r, hr⟩ := MonoidHom.mem_range.1 hmk
    have hr2 : ((r : ℚ≥0) : ℝ) ^ 2 = 2 := by
      have := congrArg (fun x : (ℚ≥0)ˣ => ((x : ℚ≥0) : ℝ)) hr
      simpa using this
    apply irrational_sqrt_two
    refine ⟨((r : ℚ≥0) : ℚ), ?_⟩
    rw [← hr2, Real.sqrt_sq (NNRat.cast_nonneg _)]
    simp

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

variable [IsAbsolutelySimple k (𝟙_ C)]

end GaussSum

end CategoryTheory.GaussSumSanity
