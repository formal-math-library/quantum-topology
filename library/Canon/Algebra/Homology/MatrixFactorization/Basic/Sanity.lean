import Canon.Algebra.Homology.MatrixFactorization.Basic
import Canon.KhovanovRozansky.Upsilon.Sanity
import Canon.Models.FurtherNotions.MatrixFactorization.ClosedArc
import Canon.Models.FurtherNotions.MatrixFactorization.ModuleForm
import Canon.Models.FurtherNotions.MatrixFactorization.ThetaGraph
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination

universe u

open CategoryTheory MvPolynomial

section Potential

variable (k : Type u) [CommRing k] (n : ℕ)

/-- `w(Fin 2, (+1, -1)) = x₀^{n+1} - x₁^{n+1}`. -/
theorem MvPolynomial.orientedPotential_plus_minus :
    orientedPotential k n (![1, -1] : Fin 2 → ℤˣ) = X 0 ^ (n + 1) - X 1 ^ (n + 1) := by
  simp [orientedPotential, Fin.sum_univ_two, sub_eq_add_neg]

/-- The potential of the empty index set is `0`. -/
theorem MvPolynomial.orientedPotential_of_isEmpty (s : Empty → ℤˣ) :
    orientedPotential k n s = 0 := by
  simp [orientedPotential]

/-- `h(e₁, …, e_r) = x₁^{n+1} + ⋯ + x_r^{n+1}`. -/
theorem MvPolynomial.aeval_esymm_powerSumInElementary (r : ℕ) :
    aeval (fun i : Fin r => esymm (Fin r) k ((i : ℕ) + 1)) (powerSumInElementary k r n) =
      psum (Fin r) k (n + 1) := by
  rw [← esymmAlgHom_apply]
  exact congrArg Subtype.val ((esymmAlgEquiv (Fin r) k (Fintype.card_fin r)).apply_symm_apply _)

/-- `(a - b) · (p(a) - p(b))/(a - b) = p(a) - p(b)`. -/
theorem Polynomial.sub_mul_differenceQuotient {A : Type*} [CommRing A] (p : Polynomial A)
    (a b : A) : (a - b) * p.differenceQuotient a b = p.eval a - p.eval b := by
  have hroot : (p - Polynomial.C (p.eval b)).IsRoot b := by
    rw [Polynomial.IsRoot.def]; simp
  have := congrArg (Polynomial.eval a) (Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot)
  simpa [Polynomial.differenceQuotient] using this

/-- The telescoping identity `∑ᵢ vᵢ (aᵢ - bᵢ) = h(a) - h(b)`. -/
theorem MvPolynomial.sum_telescopingQuotient_mul_sub {A : Type*} [CommRing A] [Algebra k A]
    {m : ℕ} (h : MvPolynomial (Fin m) k) (a b : Fin m → A) :
    ∑ i, telescopingQuotient k h a b i * (a i - b i) = aeval a h - aeval b h := by
  have hev (g : Fin m → Polynomial A) (t : A) :
      (aeval g h).eval t = aeval (fun l => (g l).eval t) h := by
    simpa using comp_aeval_apply (f := g) ((Polynomial.aeval t).restrictScalars k) h
  let f : ℕ → A := fun j => aeval (fun l : Fin m => if (l : ℕ) < j then b l else a l) h
  have hq (i : Fin m) : telescopingQuotient k h a b i * (a i - b i) = f i - f (i + 1) := by
    rw [mul_comm, telescopingQuotient, Polynomial.sub_mul_differenceQuotient, hev, hev]
    refine congrArg₂ (· - ·) (congrArg (fun g => aeval g h) (_root_.funext fun l => ?_))
      (congrArg (fun g => aeval g h) (_root_.funext fun l => ?_))
    · rcases lt_trichotomy l i with hl | rfl | hl
      · simp [hl, Fin.lt_def.1 hl]
      · simp
      · simp [hl.ne', (lt_asymm hl), Nat.not_lt.2 (Fin.le_def.1 hl.le)]
    · rcases lt_trichotomy l i with hl | rfl | hl
      · simp [hl, Nat.lt_succ_of_lt (Fin.lt_def.1 hl)]
      · simp
      · simp [hl.ne', lt_asymm hl, not_le.2 hl]
  rw [Finset.sum_congr rfl fun i _ => hq i, Fin.sum_univ_eq_sum_range (fun j => f j - f (j + 1)),
    Finset.sum_range_sub']
  simp [f]

/-- Slot order: for `h = y₀ y₁` the quotient in slot `0` has slot `1` at `a`. -/
theorem MvPolynomial.telescopingQuotient_mul_zero {A : Type*} [CommRing A] [Algebra k A]
    (a b : Fin 2 → A) : telescopingQuotient k (X 0 * X 1) a b 0 = a 1 := by
  have e : (Polynomial.X * Polynomial.C (a 1) -
      Polynomial.C ((Polynomial.X * Polynomial.C (a 1)).eval (b 0))) =
      (Polynomial.X - Polynomial.C (b 0)) * Polynomial.C (a 1) := by
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.C_mul]; ring
  simp only [telescopingQuotient, Polynomial.differenceQuotient, map_mul, aeval_X]
  simp only [Fin.isValue, lt_self_iff_false, ↓reduceIte, not_lt_zero, one_ne_zero]
  rw [e, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _), Polynomial.eval_C]

/-- `α₁ = s₁ - s₄ = x₁ + x₂ + x₃ - x₄ - x₅ - x₆`. -/
theorem KhovanovRozansky.esymmDifference_zero :
    esymmDifference k 0 = X 0 + X 1 + X 2 - X 3 - X 4 - X 5 := by
  simp [esymmDifference, blockEsymm, esymm_one, Fin.sum_univ_three]
  ring

/-- `Υ` has rank `2³ = 8`. -/
theorem KhovanovRozansky.card_upsilonFactorization :
    Fintype.card (upsilonFactorization k n).ι = 8 := by
  show Fintype.card (((Unit × Fin 2) × Fin 2) × Fin 2) = 8
  simp

/-- The even generator `e_∅` of `Υ` sits in degree `-3` (the shift `{-3}`). -/
theorem KhovanovRozansky.upsilonFactorization_deg_bottom :
    (upsilonFactorization k n).deg
      (((((), (0 : Fin 2)), (0 : Fin 2)), (0 : Fin 2)) : ((Unit × Fin 2) × Fin 2) × Fin 2) =
      -3 := by
  simp [upsilonFactorization, FreeFactorization.regrade, FreeFactorization.koszul,
      FreeFactorization.congrPotential, FreeFactorization.tensor, FreeFactorization.rankOne]

/-- The odd generator of the last Koszul factor of `Υ` (`i = 3`, shift `2·3 - 1 - n`) sits in
degree `5 - n - 3 = 2 - n`. -/
theorem KhovanovRozansky.upsilonFactorization_deg_last :
    (upsilonFactorization k n).deg
      (((((), (0 : Fin 2)), (0 : Fin 2)), (1 : Fin 2)) : ((Unit × Fin 2) × Fin 2) × Fin 2) =
      2 - n := by
  simp [upsilonFactorization, FreeFactorization.regrade, FreeFactorization.koszul,
      FreeFactorization.congrPotential, FreeFactorization.tensor, FreeFactorization.rankOne]
  ring

/-- The rank-one factorization `R --a--> R{k} --b--> R` sends the even generator to `a` times the
odd one. -/
theorem FreeFactorization.rankOne_d_one_zero {R : Type u} [CommRing R] (a b : R) (m : ℤ) :
    (FreeFactorization.rankOne a b m).d (1 : Fin 2) (0 : Fin 2) = a := rfl

/-- `w(I, s)` is homogeneous of degree `2(n + 1)` in `R_I` (`deg xᵢ = 2`). -/
theorem KhovanovRozansky.orientedPotential_mem {I : Type} [Fintype I] (s : I → ℤˣ) :
    orientedPotential k n s ∈
      weightedHomogeneousSubmodule k (fun _ : I => (2 : ℤ)) (2 * ((n : ℤ) + 1)) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← zsmul_eq_mul]
  refine zsmul_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_) _
  convert (isWeightedHomogeneous_X k (fun _ : I => (2 : ℤ)) i).pow (n + 1) using 1
  ring

end Potential

namespace FreeFactorization

/-- The Koszul factorization of the empty sequence over `ℤ` is `ℤ` in even parity: the unit of
the tensor product from which every `{a, b}` is built.
Catalogue: qt-con-the-koszul-factorization. -/
theorem koszul_zero_parity :
    ∀ i : (koszul 0 (R := ℤ) ![] ![] ![]).ι, (koszul 0 (R := ℤ) ![] ![] ![]).parity i = 0 :=
  fun _ => rfl

end FreeFactorization

section ClosedRows

/-- The graded rank-one factorization `R --1--> R --1--> R` over `ℚ[x]` (`deg x = 2`, `δ = 0`) is
contractible: an odd matrix `h` of degree `0` has `d h + h d = 1`.
Catalogue: qt-con-the-matrix-factorization-cv-assigned-to-a-vertex-of-a-moy-gr. -/
theorem GradedFactorization.rankOne_one_one_contractible :
    let M := GradedFactorization.rankOne (𝒜 := weightedHomogeneousSubmodule ℚ
      fun _ : Fin 1 => (2 : ℤ)) (δ := 0) (1 : MvPolynomial (Fin 1) ℚ) 1 0
        (by simpa using isWeightedHomogeneous_one ℚ fun _ : Fin 1 => (2 : ℤ))
        (by simpa using isWeightedHomogeneous_one ℚ fun _ : Fin 1 => (2 : ℤ))
    ∃ h ∈ GradedFactorization.homSpace M M 1 0, M.d * h + h * M.d = 1 := by
  refine ⟨(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) ℚ)), ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [GradedFactorization.rankOne, FreeFactorization.rankOne, zero_mem]
    exact ⟨by decide, isWeightedHomogeneous_one ℚ _⟩
  · have key : !![0, 1; 1, 0] * !![0, 1; 0, 0] + !![0, 1; 0, 0] * !![0, 1; 1, 0] =
        (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) ℚ)) :=
      Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp
    exact key

end ClosedRows

section Inhabitants

namespace MatrixFactorizationSanity

/-- The potential `w = x y` in `ℚ[x, y]`. -/
noncomputable def xyPotential : MvPolynomial (Fin 2) ℚ := X 0 * X 1

/-- The grading of `ℚ[x, y]` with `deg x = deg y = 2`. -/
noncomputable abbrev grading2 : ℤ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  weightedHomogeneousSubmodule ℚ fun _ : Fin 2 => (2 : ℤ)

/-- `x` is homogeneous of degree `2 = δ - 0`. -/
theorem X_zero_mem_grading2 : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ grading2 ((2 : ℤ) - 0) := by
  rw [sub_zero]
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_X ℚ _ 0)

/-- `y` is homogeneous of degree `2 = 0 + δ`. -/
theorem X_one_mem_grading2 : (X 1 : MvPolynomial (Fin 2) ℚ) ∈ grading2 ((0 : ℤ) + 2) := by
  rw [zero_add]
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_X ℚ _ 1)

/-- The Koszul factorization `{x, y}`, `R --x--> R --y--> R` of `w = x y` over `R = ℚ[x, y]`
(Khovanov–Rozansky p. 14). -/
noncomputable def koszulXY : FreeFactorization (MvPolynomial (Fin 2) ℚ) xyPotential :=
  FreeFactorization.rankOne (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) 0

/-- `Υ` over `ℚ[x₁, …, x₆]` at `n = 3`: the rank-`8` Koszul factorization
`{(v₁, v₂, v₃), (α₁, α₂, α₃)}{-3}` of Khovanov–Rozansky pp. 66-67. -/
noncomputable def upsilonQ :
    FreeFactorization (MvPolynomial (Fin 6) ℚ)
      (∑ i, KhovanovRozansky.powerSumQuotient ℚ 3 i * KhovanovRozansky.esymmDifference ℚ i) :=
  KhovanovRozansky.upsilonFactorization ℚ 3

/-- `{x, y}` as a graded factorization of `w = x y`: `deg x = deg y = 2`, `δ = 2`, no shift
(Khovanov–Rozansky p. 45, `R --a--> R{n + 1 - deg a} --b--> R`). -/
noncomputable def gradedKoszulXY : GradedFactorization grading2 2 xyPotential :=
  GradedFactorization.rankOne (𝒜 := grading2) (δ := 2) (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) 0
    X_zero_mem_grading2 X_one_mem_grading2

/-- The differential of `{x, y}` sends the even generator to `x` times the odd one. -/
theorem koszulXY_d_one_zero : koszulXY.d (1 : Fin 2) (0 : Fin 2) = X 0 := rfl

/-- `{x, y}` has rank `2` (`M⁰ = M¹ = R`). -/
theorem card_koszulXY : Fintype.card koszulXY.ι = 2 := by
  show Fintype.card (Fin 2) = 2
  simp

/-- `Υ` has rank `8`. -/
theorem card_upsilonQ : Fintype.card upsilonQ.ι = 8 :=
  KhovanovRozansky.card_upsilonFactorization ℚ 3

/-- The graded `{x, y}` has the same differential as the free `{x, y}`. -/
theorem gradedKoszulXY_d : gradedKoszulXY.d = koszulXY.d := rfl

end MatrixFactorizationSanity

end Inhabitants

namespace MatrixFactorizationSanity

/-- The Koszul factorization `{2, 3}` over `ℤ` with shift `5`, `ℤ --2--> ℤ{5} --3--> ℤ`, has its
even generator in internal degree `0` and its odd generator in internal degree `5`: the empty
tensor product contributes no degree.
Catalogue: qt-con-the-koszul-factorization. -/
theorem koszul_one_deg :
    (FreeFactorization.koszul (R := ℤ) 1 ![2] ![3] ![5]).deg
        (((), (0 : Fin 2)) : Unit × Fin 2) = 0 ∧
      (FreeFactorization.koszul (R := ℤ) 1 ![2] ![3] ![5]).deg
        (((), (1 : Fin 2)) : Unit × Fin 2) = 5 :=
  ⟨rfl, rfl⟩

/-- Viewing the graded rank-one factorization `ℤ --2--> ℤ --3--> ℤ` (every degree piece all of
`ℤ`) as a factorization of `6 = 2 · 3` keeps its differential: the even generator still goes to
`2` times the odd one.
Catalogue: qt-con-the-matrix-factorization-cv-assigned-to-a-vertex-of-a-moy-gr. -/
theorem gradedCongrPotential_rankOne_d :
    (GradedFactorization.congrPotential
        (GradedFactorization.rankOne (𝒜 := fun _ : ℤ => (⊤ : AddSubgroup ℤ)) (δ := 0)
          (2 : ℤ) 3 0 (AddSubgroup.mem_top _) (AddSubgroup.mem_top _))
        (show (2 : ℤ) * 3 = 6 by norm_num)).d (1 : Fin 2) (0 : Fin 2) = 2 :=
  rfl

end MatrixFactorizationSanity

namespace MatrixFactorizationSanity

/-- The rank-one factorization `ℤ --2--> ℤ{5} --3--> ℤ` of `6`, viewed by `congrPotential` as a
factorization of the equal potential `6`, keeps its differential and its degrees. Explicitly: the
differential sends `e₀` to `2 e₁` and `e₁` to `3 e₀`, so `d = !![0, 3; 2, 0]`, and `e₁` has degree
`5`. A `congrPotential` that changed, negated or dropped the differential, or rebuilt a trivial
factorization, would not give this matrix.
Catalogue: qt-con-the-koszul-factorization. -/
theorem freeCongrPotential_rankOne_two_three :
    ((FreeFactorization.rankOne (2 : ℤ) 3 5).congrPotential (show (2 : ℤ) * 3 = 6 from rfl)).d =
        !![0, 3; 2, 0] ∧
      ((FreeFactorization.rankOne (2 : ℤ) 3 5).congrPotential
        (show (2 : ℤ) * 3 = 6 from rfl)).deg (1 : Fin 2) = 5 := by
  refine ⟨Matrix.ext fun i j => ?_, rfl⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- The shift `{4}` of `ℤ --2--> ℤ{5} --3--> ℤ` raises both internal degrees by `4`. The
degrees `0`, `5` become `4`, `9`. The identity would leave `0` at `e₀`; a shift the other way would
give `-4`.
Catalogue: qt-con-the-koszul-factorization. -/
theorem regrade_rankOne_deg_four :
    ((FreeFactorization.rankOne (2 : ℤ) 3 5).regrade 4).deg (0 : Fin 2) = 4 ∧
      ((FreeFactorization.rankOne (2 : ℤ) 3 5).regrade 4).deg (1 : Fin 2) = 9 :=
  ⟨rfl, rfl⟩

/-- The rank-one factorization `ℤ --2--> ℤ{5} --3--> ℤ`. `e₀` goes to `2 e₁` and `e₁` to
`3 e₀` (`d i j` is the `e i`-coefficient of `d (e j)`), so `d = !![0, 3; 2, 0]`; the odd generator
`e₁` has parity `1` and degree `5`. A zero or transposed differential, or an unshifted odd
generator, would fail.
Catalogue: qt-con-the-koszul-factorization. -/
theorem rankOne_two_three_five_d_deg :
    (FreeFactorization.rankOne (2 : ℤ) 3 5).d = !![0, 3; 2, 0] ∧
      (FreeFactorization.rankOne (2 : ℤ) 3 5).deg (1 : Fin 2) = 5 ∧
      (FreeFactorization.rankOne (2 : ℤ) 3 5).parity (1 : Fin 2) = 1 := by
  refine ⟨Matrix.ext fun i j => ?_, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- The Koszul sign matrix of `ℤ --2--> ℤ{5} --3--> ℤ`: `e₀` is even, `e₁` odd, so the
sign is `diag(1, -1)`. The identity matrix (no sign) would give `1` at `(1, 1)`.
Catalogue: qt-con-the-koszul-factorization. -/
theorem sign_rankOne_two_three :
    (FreeFactorization.rankOne (2 : ℤ) 3 5).sign = !![1, 0; 0, -1] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The tensor product of `ℤ --2--> ℤ{4} --3--> ℤ` and `ℤ --5--> ℤ{6} --7--> ℤ`, a factorization
of `6 + 35`. With `d = d_M ⊗ 1 + (-1)^{|m|} ⊗ d_N`: from `e₁ ⊗ e₀` to `e₁ ⊗ e₁` the first
summand gives `0` and the second `(-1) · 5 = -5`; from `e₀ ⊗ e₀` to `e₁ ⊗ e₀` the first gives `2`;
`e₁ ⊗ e₁` has degree `4 + 6 = 10`. A tensor product without the Koszul sign would give `5`.
Catalogue: qt-con-the-koszul-factorization. -/
theorem tensor_rankOne_pair_d_deg :
    ((FreeFactorization.rankOne (2 : ℤ) 3 4).tensor (FreeFactorization.rankOne (5 : ℤ) 7 6)).d
        (((1 : Fin 2), (1 : Fin 2)) : Fin 2 × Fin 2) (((1 : Fin 2), (0 : Fin 2)) : Fin 2 × Fin 2) =
        -5 ∧
      ((FreeFactorization.rankOne (2 : ℤ) 3 4).tensor (FreeFactorization.rankOne (5 : ℤ) 7 6)).d
        (((1 : Fin 2), (0 : Fin 2)) : Fin 2 × Fin 2) (((0 : Fin 2), (0 : Fin 2)) : Fin 2 × Fin 2) =
        2 ∧
      ((FreeFactorization.rankOne (2 : ℤ) 3 4).tensor (FreeFactorization.rankOne (5 : ℤ) 7 6)).deg
        (((1 : Fin 2), (1 : Fin 2)) : Fin 2 × Fin 2) = 10 :=
  ⟨rfl, rfl, rfl⟩

/-- The Koszul factorization `{(2, 5), (3, 7)}` with shifts `(4, 6)` over `ℤ`, of `2 · 3 + 5 · 7`,
built on the even unit `ℤ`. As for the tensor product of the two rank-one factors: from
`e₁ ⊗ e₀` to `e₁ ⊗ e₁` the entry is `(-1) · 5 = -5`, from `e₀ ⊗ e₀` to `e₁ ⊗ e₀` it is `2`, and
`e₁ ⊗ e₁` has degree `0 + 4 + 6 = 10`. An odd unit would flip both signs; a unit of degree `1`
would give `11`.
Catalogue: qt-con-the-koszul-factorization. -/
theorem koszul_two_d_deg :
    (FreeFactorization.koszul (R := ℤ) 2 ![2, 5] ![3, 7] ![4, 6]).d
        (((((), (1 : Fin 2)), (1 : Fin 2))) : (Unit × Fin 2) × Fin 2)
        (((((), (1 : Fin 2)), (0 : Fin 2))) : (Unit × Fin 2) × Fin 2) = -5 ∧
      (FreeFactorization.koszul (R := ℤ) 2 ![2, 5] ![3, 7] ![4, 6]).d
        (((((), (1 : Fin 2)), (0 : Fin 2))) : (Unit × Fin 2) × Fin 2)
        (((((), (0 : Fin 2)), (0 : Fin 2))) : (Unit × Fin 2) × Fin 2) = 2 ∧
      (FreeFactorization.koszul (R := ℤ) 2 ![2, 5] ![3, 7] ![4, 6]).deg
        (((((), (1 : Fin 2)), (1 : Fin 2))) : (Unit × Fin 2) × Fin 2) = 10 :=
  ⟨rfl, rfl, rfl⟩

/-- The base change of `ℤ --7--> ℤ{4} --3--> ℤ` along `ℤ → ℤ/5`. `7` reduces to `2` and
`3` stays `3`, so `d = !![0, 3; 2, 0]` over `ℤ/5`; the degree `4` of `e₁` is kept. A base change
that did not apply the ring map entrywise, or zeroed the differential, would not give `2`.
Catalogue: qt-def-matrix-factorization-homology-of-a-moy-graph. -/
theorem map_rankOne_seven_three_zmod_five :
    ((FreeFactorization.rankOne (7 : ℤ) 3 4).map (Int.castRingHom (ZMod 5))).d =
        !![0, 3; 2, 0] ∧
      ((FreeFactorization.rankOne (7 : ℤ) 3 4).map (Int.castRingHom (ZMod 5))).deg (1 : Fin 2) =
        4 := by
  refine ⟨Matrix.ext fun i j => ?_, rfl⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- Base change keeps the parity: in the base change of `ℤ --7--> ℤ{4} --3--> ℤ` to `ℤ/5` the
summand `ℤ/5` is even and `ℤ/5{4}` is odd, so the map with the value `2` still leaves the even
summand. -/
theorem map_parity_rankOne_seven_three :
    ((FreeFactorization.rankOne (7 : ℤ) 3 4).map (Int.castRingHom (ZMod 5))).parity (0 : Fin 2) =
        0 ∧
      ((FreeFactorization.rankOne (7 : ℤ) 3 4).map (Int.castRingHom (ZMod 5))).parity (1 : Fin 2) =
        1 :=
  ⟨rfl, rfl⟩

end MatrixFactorizationSanity

namespace MatrixFactorizationSanity

/-- The tensor product along the list `[0, 1]` of the family
`i ↦ (ℤ --(i+2)--> ℤ{i+4} --(i+3)--> ℤ)`, that is of `ℤ --2--> ℤ{4} --3--> ℤ` and
`ℤ --3--> ℤ{5} --4--> ℤ`, a factorization of `2 · 3 + 3 · 4` on the basis `Fin 2 × Fin 2 × Unit`
(the even unit `ℤ` closes the list). With `d = d_M ⊗ 1 + (-1)^{|m|} ⊗ d_N`: from
`e₁ ⊗ e₀ ⊗ 1` to `e₁ ⊗ e₁ ⊗ 1` the first summand gives `0` and the second `(-1) · 3 = -3`, and
`e₁ ⊗ e₁ ⊗ 1` has degree `4 + 5 + 0 = 9`. A product without the Koszul sign would give `3`, a unit
of degree `1` would give `10`, and the empty product has no such basis vectors.
Catalogue: qt-def-matrix-factorization-homology-of-a-moy-graph. -/
theorem tensorList_rankOne_pair_d_deg :
    (FreeFactorization.tensorList (R := ℤ) (fun i : ℕ => ((i : ℤ) + 2) * ((i : ℤ) + 3))
        (fun i => FreeFactorization.rankOne ((i : ℤ) + 2) ((i : ℤ) + 3) ((i : ℤ) + 4)) [0, 1]).d
        (((1 : Fin 2), ((1 : Fin 2), ())) : Fin 2 × Fin 2 × Unit)
        (((1 : Fin 2), ((0 : Fin 2), ())) : Fin 2 × Fin 2 × Unit) = -3 ∧
      (FreeFactorization.tensorList (R := ℤ) (fun i : ℕ => ((i : ℤ) + 2) * ((i : ℤ) + 3))
        (fun i => FreeFactorization.rankOne ((i : ℤ) + 2) ((i : ℤ) + 3) ((i : ℤ) + 4)) [0, 1]).deg
        (((1 : Fin 2), ((1 : Fin 2), ())) : Fin 2 × Fin 2 × Unit) = 9 :=
  ⟨rfl, rfl⟩

/-- The difference quotient of `p = X²` over `ℤ` between `a = 5` and `b = 2`.
`(p(5) - p(2)) / (5 - 2) = (25 - 4) / 3 = 7 = a + b`. A definition that evaluated the quotient of
`p - p(b)` by `X - b` at `b` instead of `a` would give the derivative `p'(2) = 4`; a zero or
constant default would not give `7`.
Catalogue: qt-con-the-telescoping-symmetric-function-data-s-i-h-i-v-i-writing. -/
theorem differenceQuotient_X_sq_five_two :
    (Polynomial.X ^ 2 : Polynomial ℤ).differenceQuotient 5 2 = 7 := by
  have hq (p : Polynomial ℤ) (a b : ℤ) :
      (a - b) * p.differenceQuotient a b = p.eval a - p.eval b := by
    have hroot : (p - Polynomial.C (p.eval b)).IsRoot b := by
      rw [Polynomial.IsRoot.def]; simp
    have := congrArg (Polynomial.eval a) (Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot)
    simpa [Polynomial.differenceQuotient] using this
  refine mul_left_cancel₀ (show (5 : ℤ) - 2 ≠ 0 by norm_num) ?_
  rw [hq]
  norm_num

/-- The telescoping quotients of `h = y₀² y₁` over `ℤ` between `a = (2, 3)` and `b = (5, 7)`. Check:
`21 (2 - 5) + 25 (3 - 7) = -163 = h(a) - h(b) = 12 - 175`. With the fixed slots read at the other
point the values would be `7 (2 + 5) = 49` and `4`; a zero default gives `0`.
Catalogue: qt-con-the-telescoping-symmetric-function-data-s-i-h-i-v-i-writing. -/
theorem telescopingQuotient_sq_mul_two_three_five_seven :
    telescopingQuotient ℤ (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℤ) ![(2 : ℤ), 3] ![5, 7] 0 =
        21 ∧
      telescopingQuotient ℤ (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℤ) ![(2 : ℤ), 3] ![5, 7] 1 =
        25 := by
  have hq (p : Polynomial ℤ) (a b : ℤ) :
      (a - b) * p.differenceQuotient a b = p.eval a - p.eval b := by
    have hroot : (p - Polynomial.C (p.eval b)).IsRoot b := by
      rw [Polynomial.IsRoot.def]; simp
    have := congrArg (Polynomial.eval a) (Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot)
    simpa [Polynomial.differenceQuotient] using this
  constructor
  · refine mul_left_cancel₀ (show (2 : ℤ) - 5 ≠ 0 by norm_num) ?_
    rw [telescopingQuotient]
    erw [hq]
    simp
  · refine mul_left_cancel₀ (show (3 : ℤ) - 7 ≠ 0 by norm_num) ?_
    rw [telescopingQuotient]
    erw [hq]
    simp

/-- The polynomial `h` in three variables over `ℤ` with `h(e₁, e₂, e₃) = x₁² + x₂² + x₃²`
(`n = 1`). From `(x₁ + x₂ + x₃)² = x₁² + x₂² + x₃² + 2 e₂`: `h = y₀² - 2 y₁`.
A definition that took the power sum `p_n = p₁ = e₁` would give `y₀`; a zero default gives `0`.
Catalogue: qt-con-the-telescoping-symmetric-function-data-s-i-h-i-v-i-writing. -/
theorem powerSumInElementary_three_one :
    powerSumInElementary ℤ 3 1 = X 0 ^ 2 - 2 * X 1 := by
  have he2 : esymm (Fin 3) ℤ 2 = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 := by
    have hpc : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by
      decide
    rw [esymm, hpc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    ring
  rw [powerSumInElementary, AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [esymmAlgEquiv_apply, esymmAlgHom_apply]
  simp [he2, esymm_one, psum, Fin.sum_univ_three]
  ring

/-- Uniqueness: a polynomial `P` whose value at the elementary symmetric polynomials is the power
sum of exponent `n + 1` is `powerSumInElementary k r n`. -/
theorem powerSumInElementary_eq_of_aeval_esymm (k : Type u) [CommRing k] (r n : ℕ)
    (P : MvPolynomial (Fin r) k)
    (h : aeval (fun i : Fin r => esymm (Fin r) k ((i : ℕ) + 1)) P = psum (Fin r) k (n + 1)) :
    powerSumInElementary k r n = P := by
  rw [powerSumInElementary, AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [esymmAlgEquiv_apply, esymmAlgHom_apply]
  exact h.symm

/-- Two variables: substituting `s₁ = x + y` and `s₂ = x y`, for elements `x`, `y` of a commutative
`k`-algebra, in the polynomial `g` of rank two gives `x^(n+1) + y^(n+1)`. -/
theorem aeval_add_mul_powerSumInElementary_two (k : Type u) [CommRing k] (n : ℕ) {A : Type*}
    [CommRing A] [Algebra k A] (x y : A) :
    aeval ![x + y, x * y] (powerSumInElementary k 2 n) = x ^ (n + 1) + y ^ (n + 1) := by
  have h := congrArg (aeval ![x, y]) (MvPolynomial.aeval_esymm_powerSumInElementary k n 2)
  rw [← AlgHom.comp_apply, comp_aeval] at h
  have he : (fun i : Fin 2 => aeval ![x, y] (esymm (Fin 2) k ((i : ℕ) + 1))) = ![x + y, x * y] := by
    have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} := by decide
    have he2 : esymm (Fin 2) k 2 = X 0 * X 1 := by
      rw [esymm, hpc, Finset.sum_singleton, Finset.prod_pair (by decide)]
    funext i
    fin_cases i
    · simp [esymm_one, Fin.sum_univ_two]
    · simp [he2]
  rw [he] at h
  rw [h]
  simp [psum, Fin.sum_univ_two]

/-- Rational coefficients, two variables, `n = 1`: `g = s₁² - 2 s₂`, the printed sum having the
single term `i = 1` with coefficient `2 · (-1) · C(0, 0) = -2`. -/
theorem powerSumInElementary_two_one :
    powerSumInElementary ℚ 2 1 = X 0 ^ 2 - 2 * X 1 := by
  apply powerSumInElementary_eq_of_aeval_esymm
  have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} := by decide
  have he2 : esymm (Fin 2) ℚ 2 = X 0 * X 1 := by
    rw [esymm, hpc, Finset.sum_singleton, Finset.prod_pair (by decide)]
  simp [esymm_one, he2, psum, Fin.sum_univ_two]
  ring

/-- Rational coefficients, two variables, `n = 2`: `g = s₁³ - 3 s₁ s₂`, the printed sum having the
single term `i = 1` with coefficient `3 · (-1) · C(1, 0) = -3`. -/
theorem powerSumInElementary_two_two :
    powerSumInElementary ℚ 2 2 = X 0 ^ 3 - 3 * X 0 * X 1 := by
  apply powerSumInElementary_eq_of_aeval_esymm
  have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} := by decide
  have he2 : esymm (Fin 2) ℚ 2 = X 0 * X 1 := by
    rw [esymm, hpc, Finset.sum_singleton, Finset.prod_pair (by decide)]
  simp [esymm_one, he2, psum, Fin.sum_univ_two]
  ring

/-- Rational coefficients, two variables, `n = 3`: `g = s₁⁴ - 4 s₁² s₂ + 2 s₂²`, the printed sum
having the terms `i = 1`, coefficient `4 · (-1) · C(2, 0) = -4`, and `i = 2`, coefficient
`4 · (1/2) · C(1, 1) = 2`. -/
theorem powerSumInElementary_two_three :
    powerSumInElementary ℚ 2 3 = X 0 ^ 4 - 4 * X 0 ^ 2 * X 1 + 2 * X 1 ^ 2 := by
  apply powerSumInElementary_eq_of_aeval_esymm
  have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} := by decide
  have he2 : esymm (Fin 2) ℚ 2 = X 0 * X 1 := by
    rw [esymm, hpc, Finset.sum_singleton, Finset.prod_pair (by decide)]
  simp [esymm_one, he2, psum, Fin.sum_univ_two]
  ring

/-- `w(I, s)` over `ℚ` for `I = Fin 3`, signs `s = (+1, +1, -1)` and `n = 2`:
`x₀³ + x₁³ - x₂³`, each variable to the power `n + 1 = 3` with its sign. An exponent `n` would
give squares, dropping the signs would give `+ x₂³`, and a zero default gives `0`.
Catalogue: qt-def-polynomial-ring-r-i-and-potential-w-i-s. -/
theorem orientedPotential_three_cubes :
    orientedPotential ℚ 2 (![1, 1, -1] : Fin 3 → ℤˣ) = X 0 ^ 3 + X 1 ^ 3 - X 2 ^ 3 := by
  simp [orientedPotential, Fin.sum_univ_three]
  ring

/-- `s₅ = e₂(x₄, x₅, x₆)` over `ℤ`, the second elementary symmetric polynomial of the second
block of `x₁, …, x₆` (the variables `X 3`, `X 4`, `X 5`). It equals `x₄ x₅ + x₄ x₆ + x₅ x₆`.
The first block would give `x₁ x₂ + x₁ x₃ + x₂ x₃`, `e_i` in place of `e_{i+1}` would give
`x₄ + x₅ + x₆`, and a zero default gives `0`.
Catalogue: qt-con-the-telescoping-symmetric-function-data-s-i-h-i-v-i-writing. -/
theorem blockEsymm_natAdd_one :
    KhovanovRozansky.blockEsymm ℤ (Fin.natAdd 3) 1 = X 3 * X 4 + X 3 * X 5 + X 4 * X 5 := by
  have he2 : esymm (Fin 3) ℤ 2 = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 := by
    have hpc : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by
      decide
    rw [esymm, hpc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    ring
  rw [KhovanovRozansky.blockEsymm, show ((1 : Fin 3) : ℕ) + 1 = 2 from rfl, he2]
  simp

/-- `α₂ = s₂ - s₅` over `ℤ`: `e₂(x₁, x₂, x₃) - e₂(x₄, x₅, x₆)
= (x₁ x₂ + x₁ x₃ + x₂ x₃) - (x₄ x₅ + x₄ x₆ + x₅ x₆)`. The opposite difference `s₅ - s₂` would
negate it, `e₁` in place of `e₂` would give `x₁ + x₂ + x₃ - x₄ - x₅ - x₆`, and a zero default
gives `0`.
Catalogue: qt-con-the-telescoping-symmetric-function-data-s-i-h-i-v-i-writing. -/
theorem esymmDifference_one :
    KhovanovRozansky.esymmDifference ℤ 1 =
      (X 0 * X 1 + X 0 * X 2 + X 1 * X 2) - (X 3 * X 4 + X 3 * X 5 + X 4 * X 5) := by
  have he2 : esymm (Fin 3) ℤ 2 = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 := by
    have hpc : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by
      decide
    rw [esymm, hpc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    ring
  rw [KhovanovRozansky.esymmDifference, KhovanovRozansky.blockEsymm, KhovanovRozansky.blockEsymm,
    show ((1 : Fin 3) : ℕ) + 1 = 2 from rfl, he2]
  simp

/-- `v₁` and `v₂` over `ℤ` at `n = 1`. Here `h = y₀² - 2 y₁` (`p₂ = e₁² - 2 e₂`).
Were `h` the power sum `p₁ = e₁ = y₀`, `v₂` would be `0` and `v₁` would be `1`;
a zero default gives `0`.
Catalogue: qt-con-the-telescoping-symmetric-function-data-s-i-h-i-v-i-writing. -/
theorem powerSumQuotient_one :
    KhovanovRozansky.powerSumQuotient ℤ 1 1 = -2 ∧
      KhovanovRozansky.powerSumQuotient ℤ 1 0 = X 0 + X 1 + X 2 + X 3 + X 4 + X 5 := by
  have he2 : esymm (Fin 3) ℤ 2 = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 := by
    have hpc : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by
      decide
    rw [esymm, hpc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    ring
  have hps : powerSumInElementary ℤ 3 1 = X 0 ^ 2 - 2 * X 1 := by
    rw [powerSumInElementary, AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [esymmAlgEquiv_apply, esymmAlgHom_apply]
    simp [he2, esymm_one, psum, Fin.sum_univ_three]
    ring
  have hL (c a d : MvPolynomial (Fin 6) ℤ) :
      (Polynomial.C c ^ 2 - 2 * Polynomial.X).differenceQuotient a d = -2 := by
    have e : Polynomial.C c ^ 2 - 2 * Polynomial.X -
        Polynomial.C ((Polynomial.C c ^ 2 - 2 * Polynomial.X).eval d) =
        (Polynomial.X - Polynomial.C d) * Polynomial.C (-2) := by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, map_sub, map_pow,
        map_mul, map_neg, map_ofNat]
      ring
    rw [Polynomial.differenceQuotient, e,
      Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _), Polynomial.eval_C]
  have hR (c a d : MvPolynomial (Fin 6) ℤ) :
      (Polynomial.X ^ 2 - 2 * Polynomial.C c).differenceQuotient a d = a + d := by
    have e : Polynomial.X ^ 2 - 2 * Polynomial.C c -
        Polynomial.C ((Polynomial.X ^ 2 - 2 * Polynomial.C c).eval d) =
        (Polynomial.X - Polynomial.C d) * (Polynomial.X + Polynomial.C d) := by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, map_sub, map_pow,
        map_mul, map_ofNat]
      ring
    rw [Polynomial.differenceQuotient, e,
      Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _), Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
  constructor
  · rw [KhovanovRozansky.powerSumQuotient, telescopingQuotient, hps]
    simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    simp [hL]
  · rw [KhovanovRozansky.powerSumQuotient, telescopingQuotient, hps]
    simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    simp [hR, KhovanovRozansky.blockEsymm, esymm_one, Fin.sum_univ_three]
    ring

end MatrixFactorizationSanity

namespace MatrixFactorizationSanity

section KoszulReorder

variable {R : Type u} [CommRing R]

/-- `N` is `M` relabelled along `φ` and rescaled by signs `ε x = ±1`: parities and internal
degrees are kept, and `d_N (φ x) (φ y) ε y = ε x d_M x y`. -/
def SignedReindex {w w' : R} (M : FreeFactorization R w) (N : FreeFactorization R w') : Prop :=
  ∃ φ : M.ι ≃ N.ι, ∃ ε : M.ι → R, (∀ x, N.parity (φ x) = M.parity x) ∧
    (∀ x, N.deg (φ x) = M.deg x) ∧ (∀ x, ε x = 1 ∨ ε x = -1) ∧
    ∀ x y, N.d (φ x) (φ y) * ε y = ε x * M.d x y

/-- Every factorization is a signed relabelling of itself. -/
theorem SignedReindex.refl {w : R} (M : FreeFactorization R w) : SignedReindex M M :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => rfl, fun _ => rfl, fun _ => Or.inl rfl,
    fun x y => by simp only [Equiv.refl_apply, mul_one, one_mul]⟩

/-- Signed relabellings compose. -/
theorem SignedReindex.trans {w₁ w₂ w₃ : R} {M : FreeFactorization R w₁}
    {N : FreeFactorization R w₂} {P : FreeFactorization R w₃} (h₁ : SignedReindex M N)
    (h₂ : SignedReindex N P) : SignedReindex M P := by
  obtain ⟨φ, ε, hp, hd, hε, hc⟩ := h₁
  obtain ⟨ψ, η, hp', hd', hη, hc'⟩ := h₂
  refine ⟨φ.trans ψ, fun x => ε x * η (φ x), fun x => ?_, fun x => ?_, fun x => ?_,
    fun x y => ?_⟩
  · simp only [Equiv.trans_apply, hp', hp]
  · simp only [Equiv.trans_apply, hd', hd]
  · rcases hε x with h | h <;> rcases hη (φ x) with h' | h' <;>
      simp only [h, h', mul_one, mul_neg, neg_neg, true_or, or_true]
  · simp only [Equiv.trans_apply]
    linear_combination ε y * hc' (φ x) (φ y) + η (φ x) * hc x y

/-- A signed relabelling of a factorization is one of any factorization equal to it by
`congrPotential`, on either side. -/
theorem SignedReindex.congrPotential {w₁ w₂ w₃ w₄ : R} {M : FreeFactorization R w₁}
    {N : FreeFactorization R w₂} (h : SignedReindex M N) (h₁ : w₁ = w₃) (h₂ : w₂ = w₄) :
    SignedReindex (M.congrPotential h₁) (N.congrPotential h₂) := h

/-- `SignedReindex.congrPotential` on the left side only. -/
theorem SignedReindex.congrPotential_left {w₁ w₂ w₃ : R} {M : FreeFactorization R w₁}
    {N : FreeFactorization R w₂} (h : SignedReindex M N) (h₁ : w₁ = w₃) :
    SignedReindex (M.congrPotential h₁) N := h

/-- `SignedReindex.congrPotential` on the right side only. -/
theorem SignedReindex.congrPotential_right {w₁ w₂ w₄ : R} {M : FreeFactorization R w₁}
    {N : FreeFactorization R w₂} (h : SignedReindex M N) (h₂ : w₂ = w₄) :
    SignedReindex M (N.congrPotential h₂) := h

/-- Signed relabellings of the two factors give one of the tensor product. -/
theorem SignedReindex.tensor {w₁ w₂ w₃ w₄ : R} {M : FreeFactorization R w₁}
    {M' : FreeFactorization R w₂} {P : FreeFactorization R w₃} {P' : FreeFactorization R w₄}
    (h₁ : SignedReindex M M') (h₂ : SignedReindex P P') :
    SignedReindex (M.tensor P) (M'.tensor P') := by
  obtain ⟨φ, ε, hp, hd, hε, hc⟩ := h₁
  obtain ⟨ψ, η, hp', hd', hη, hc'⟩ := h₂
  refine ⟨φ.prodCongr ψ, fun x => ε x.1 * η x.2, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x y => ?_⟩
  · show M'.parity (φ x.1) + P'.parity (ψ x.2) = M.parity x.1 + P.parity x.2
    rw [hp, hp']
  · show M'.deg (φ x.1) + P'.deg (ψ x.2) = M.deg x.1 + P.deg x.2
    rw [hd, hd']
  · rcases hε x.1 with h | h <;> rcases hη x.2 with h' | h' <;>
      simp only [h, h', mul_one, mul_neg, neg_neg, true_or, or_true]
  · obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    show (M'.d (φ x₁) (φ y₁) * (1 : Matrix P'.ι P'.ι R) (ψ x₂) (ψ y₂) +
        M'.sign (φ x₁) (φ y₁) * P'.d (ψ x₂) (ψ y₂)) * (ε y₁ * η y₂) =
      ε x₁ * η x₂ * (M.d x₁ y₁ * (1 : Matrix P.ι P.ι R) x₂ y₂ + M.sign x₁ y₁ * P.d x₂ y₂)
    have e1 : (1 : Matrix P'.ι P'.ι R) (ψ x₂) (ψ y₂) = (1 : Matrix P.ι P.ι R) x₂ y₂ := by
      simp only [Matrix.one_apply, ψ.injective.eq_iff]
    have e2 : M'.sign (φ x₁) (φ y₁) = M.sign x₁ y₁ := by
      simp only [FreeFactorization.sign, Matrix.diagonal_apply, φ.injective.eq_iff, hp]
    rw [e1, e2]
    by_cases hx : x₁ = y₁
    · subst hx
      by_cases hy : x₂ = y₂
      · subst hy
        simp only [Matrix.one_apply_eq, mul_one]
        linear_combination η x₂ * hc x₁ x₁ + M.sign x₁ x₁ * ε x₁ * hc' x₂ x₂
      · simp only [Matrix.one_apply_ne hy, mul_zero, zero_add]
        linear_combination M.sign x₁ x₁ * ε x₁ * hc' x₂ y₂
    · have hs : M.sign x₁ y₁ = 0 := by
        rw [FreeFactorization.sign, Matrix.diagonal_apply_ne _ hx]
      rw [hs]
      by_cases hy : x₂ = y₂
      · subst hy
        simp only [Matrix.one_apply_eq, mul_one, zero_mul, add_zero]
        linear_combination η x₂ * hc x₁ y₁
      · simp only [Matrix.one_apply_ne hy, mul_zero, zero_mul, add_zero]

/-- The sign matrix of a tensor product is the product of the sign matrices of the factors. -/
theorem tensor_sign_apply {w₁ w₂ : R} (M : FreeFactorization R w₁)
    (P : FreeFactorization R w₂) (x y : M.ι) (p p' : P.ι) :
    (M.tensor P).sign (x, p) (y, p') = M.sign x y * P.sign p p' := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  show (if (x, p) = (y, p') then (if M.parity x + P.parity p = 0 then (1 : R) else -1)
      else 0) =
    (if x = y then (if M.parity x = 0 then (1 : R) else -1) else 0) *
      (if p = p' then (if P.parity p = 0 then (1 : R) else -1) else 0)
  by_cases hx : x = y
  · subst hx
    by_cases hp : p = p'
    · subst hp
      rcases h01 (M.parity x) with h1 | h1 <;> rcases h01 (P.parity p) with h2 | h2 <;>
        simp [h1, h2, (by decide : (1 : ZMod 2) + 1 = 0)]
    · simp [hp]
  · simp [hx]

/-- The two last factors of an iterated tensor product exchanged, with the Koszul sign
`(-1)^{|p| |q|}`. -/
theorem SignedReindex.tensor_swap {w₁ w₂ w₃ : R} (M : FreeFactorization R w₁)
    (P : FreeFactorization R w₂) (Q : FreeFactorization R w₃) :
    SignedReindex ((M.tensor P).tensor Q) ((M.tensor Q).tensor P) := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  refine ⟨⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl,
    fun _ => rfl⟩, fun x => if P.parity x.1.2 = 1 ∧ Q.parity x.2 = 1 then -1 else 1,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · show M.parity x.1.1 + Q.parity x.2 + P.parity x.1.2 =
      M.parity x.1.1 + P.parity x.1.2 + Q.parity x.2
    ring
  · show M.deg x.1.1 + Q.deg x.2 + P.deg x.1.2 = M.deg x.1.1 + P.deg x.1.2 + Q.deg x.2
    ring
  · dsimp only
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · obtain ⟨⟨x, p⟩, q⟩ := x
    obtain ⟨⟨y, p'⟩, q'⟩ := y
    have eP : P.d p p' = if P.parity p = P.parity p' + 1 then P.d p p' else 0 := by
      split_ifs with h
      · rfl
      · exact P.d_odd p p' h
    have eQ : Q.d q q' = if Q.parity q = Q.parity q' + 1 then Q.d q q' else 0 := by
      split_ifs with h
      · rfl
      · exact Q.d_odd q q' h
    show ((M.d x y * (1 : Matrix Q.ι Q.ι R) q q' + M.sign x y * Q.d q q') *
        (1 : Matrix P.ι P.ι R) p p' + (M.tensor Q).sign (x, q) (y, q') * P.d p p') *
        (if P.parity p' = 1 ∧ Q.parity q' = 1 then -1 else 1) =
      (if P.parity p = 1 ∧ Q.parity q = 1 then -1 else 1) *
        ((M.d x y * (1 : Matrix P.ι P.ι R) p p' + M.sign x y * P.d p p') *
        (1 : Matrix Q.ι Q.ι R) q q' + (M.tensor P).sign (x, p) (y, p') * Q.d q q')
    rw [tensor_sign_apply, tensor_sign_apply, eP, eQ]
    clear eP eQ
    simp only [FreeFactorization.sign, Matrix.diagonal_apply, Matrix.one_apply]
    rcases h01 (M.parity x) with hx | hx <;> rcases h01 (P.parity p) with hp | hp <;>
      rcases h01 (P.parity p') with hp' | hp' <;> rcases h01 (Q.parity q) with hq | hq <;>
      rcases h01 (Q.parity q') with hq' | hq' <;>
      simp only [hx, hp, hp', hq, hq', add_zero, zero_add, (by decide : (1 : ZMod 2) + 1 = 0),
        zero_ne_one, one_ne_zero, and_false, and_true, and_self, ↓reduceIte, mul_zero, mul_one,
        one_mul] <;>
      split_ifs <;> (try simp_all)

/-- Equal data give equal Koszul factorizations. -/
theorem koszul_signedReindex_of_eq {m : ℕ} {a a' b b' : Fin m → R} {k k' : Fin m → ℤ}
    (ha : a = a') (hb : b = b') (hk : k = k') :
    SignedReindex (FreeFactorization.koszul m a b k) (FreeFactorization.koszul m a' b' k') := by
  subst ha hb hk
  exact SignedReindex.refl _

/-- Equal data give equal rank-one factorizations. -/
theorem rankOne_signedReindex_of_eq {a a' b b' : R} {k k' : ℤ} (ha : a = a') (hb : b = b')
    (hk : k = k') :
    SignedReindex (FreeFactorization.rankOne a b k) (FreeFactorization.rankOne a' b' k') := by
  subst ha hb hk
  exact SignedReindex.refl _

/-- One step of the recursion of `FreeFactorization.koszul`. -/
theorem koszul_succ_eq (m : ℕ) (a b : Fin (m + 1) → R) (k : Fin (m + 1) → ℤ) :
    FreeFactorization.koszul (m + 1) a b k =
      ((FreeFactorization.koszul m (Fin.init a) (Fin.init b) (Fin.init k)).tensor
        (FreeFactorization.rankOne (a (Fin.last m)) (b (Fin.last m)) (k (Fin.last m)))
        ).congrPotential (Fin.sum_univ_castSucc fun i => a i * b i).symm := rfl

/-- After exchanging the last two places, the last entry is the one before last. -/
theorem comp_swap_last_apply_last {α : Type*} {n : ℕ} (f : Fin (n + 2) → α) :
    (f ∘ Equiv.swap (Fin.last n).castSucc (Fin.last n).succ) (Fin.last (n + 1)) =
      Fin.init f (Fin.last n) := by
  show f (Equiv.swap _ _ _) = f _
  rw [← Fin.succ_last, Equiv.swap_apply_right]

/-- After exchanging the last two places, the entry before last is the last one. -/
theorem init_comp_swap_last_apply_last {α : Type*} {n : ℕ} (f : Fin (n + 2) → α) :
    Fin.init (f ∘ Equiv.swap (Fin.last n).castSucc (Fin.last n).succ) (Fin.last n) =
      f (Fin.last (n + 1)) := by
  show f (Equiv.swap _ _ _) = f _
  rw [Equiv.swap_apply_left, Fin.succ_last]

/-- Exchanging the last two places leaves the earlier entries. -/
theorem init_init_comp_swap_last {α : Type*} {n : ℕ} (f : Fin (n + 2) → α) :
    Fin.init (Fin.init (f ∘ Equiv.swap (Fin.last n).castSucc (Fin.last n).succ)) =
      Fin.init (Fin.init f) := by
  funext j
  show f (Equiv.swap _ _ _) = f _
  rw [Equiv.swap_apply_of_ne_of_ne
    ((Fin.castSucc_injective _).ne (Fin.castSucc_lt_last j).ne)
    (by rw [Fin.succ_last]; exact (Fin.castSucc_lt_last _).ne)]

/-- An exchange of two earlier adjacent places leaves the last entry. -/
theorem comp_swap_castSucc_apply_last {α : Type*} {n : ℕ} (j : Fin n) (f : Fin (n + 2) → α) :
    (f ∘ Equiv.swap j.castSucc.castSucc j.castSucc.succ) (Fin.last (n + 1)) =
      f (Fin.last (n + 1)) := by
  show f (Equiv.swap _ _ _) = f _
  rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne'
    (by rw [Fin.succ_castSucc]; exact (Fin.castSucc_lt_last _).ne')]

/-- An exchange of two earlier adjacent places commutes with dropping the last entry. -/
theorem init_comp_swap_castSucc {α : Type*} {n : ℕ} (j : Fin n) (f : Fin (n + 2) → α) :
    Fin.init (f ∘ Equiv.swap j.castSucc.castSucc j.castSucc.succ) =
      Fin.init f ∘ Equiv.swap j.castSucc j.succ := by
  funext x
  show f (Equiv.swap _ _ _) = f _
  rw [Fin.succ_castSucc, (Fin.castSucc_injective _).swap_apply]

/-- An adjacent transposition of the factors of a Koszul factorization is a signed
relabelling. -/
theorem koszul_swap_signedReindex : ∀ (n : ℕ) (i : Fin n) (a b : Fin (n + 1) → R)
    (k : Fin (n + 1) → ℤ),
    SignedReindex (FreeFactorization.koszul (n + 1) (a ∘ Equiv.swap i.castSucc i.succ)
      (b ∘ Equiv.swap i.castSucc i.succ) (k ∘ Equiv.swap i.castSucc i.succ))
      (FreeFactorization.koszul (n + 1) a b k)
  | 0, i, _, _, _ => i.elim0
  | n + 1, i, a, b, k => by
    induction i using Fin.lastCases with
    | last =>
      rw [koszul_succ_eq (n + 1) (a ∘ _), koszul_succ_eq (n + 1) a b k,
        koszul_succ_eq n (Fin.init (a ∘ _)), koszul_succ_eq n (Fin.init a)]
      refine SignedReindex.congrPotential ?_ _ _
      refine SignedReindex.trans ?_ (SignedReindex.tensor
        (SignedReindex.congrPotential_right (SignedReindex.refl _) _) (SignedReindex.refl _))
      refine SignedReindex.trans ?_ (SignedReindex.tensor_swap _ _ _)
      refine SignedReindex.tensor (SignedReindex.congrPotential_left
        (SignedReindex.tensor ?_ ?_) _) ?_
      · exact koszul_signedReindex_of_eq (init_init_comp_swap_last a)
          (init_init_comp_swap_last b) (init_init_comp_swap_last k)
      · exact rankOne_signedReindex_of_eq (init_comp_swap_last_apply_last a)
          (init_comp_swap_last_apply_last b) (init_comp_swap_last_apply_last k)
      · exact rankOne_signedReindex_of_eq (comp_swap_last_apply_last a)
          (comp_swap_last_apply_last b) (comp_swap_last_apply_last k)
    | cast j =>
      rw [koszul_succ_eq (n + 1) (a ∘ _), koszul_succ_eq (n + 1) a b k]
      refine SignedReindex.congrPotential (SignedReindex.tensor ?_
        (rankOne_signedReindex_of_eq (comp_swap_castSucc_apply_last j a)
          (comp_swap_castSucc_apply_last j b) (comp_swap_castSucc_apply_last j k))) _ _
      exact (koszul_signedReindex_of_eq (init_comp_swap_castSucc j a)
          (init_comp_swap_castSucc j b) (init_comp_swap_castSucc j k)).trans
        (koszul_swap_signedReindex n j (Fin.init a) (Fin.init b) (Fin.init k))

/-- Any reordering of the factors of a Koszul factorization is a signed relabelling. -/
theorem koszul_perm_signedReindex (m : ℕ) (e : Equiv.Perm (Fin m)) (a b : Fin m → R)
    (k : Fin m → ℤ) :
    SignedReindex (FreeFactorization.koszul m (a ∘ e) (b ∘ e) (k ∘ e))
      (FreeFactorization.koszul m a b k) := by
  cases m with
  | zero =>
    exact koszul_signedReindex_of_eq (funext fun x => x.elim0) (funext fun x => x.elim0)
      (funext fun x => x.elim0)
  | succ n =>
    have hmem : e ∈ Submonoid.closure
        (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top e
    induction hmem using Submonoid.closure_induction generalizing a b k with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact koszul_swap_signedReindex n i a b k
    | one => exact koszul_signedReindex_of_eq rfl rfl rfl
    | mul x y _ _ hx hy =>
      exact (koszul_signedReindex_of_eq rfl rfl rfl).trans
        ((hy (a ∘ x) (b ∘ x) (k ∘ x)).trans (hx a b k))

end KoszulReorder

section KoszulReorderGraded

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} {δ : ℤ} {w : R} [SetLike.GradedMonoid 𝒜]

/-- A signed relabelling between graded factorizations of one potential is an isomorphism. -/
theorem nonempty_iso_of_signedReindex {M N : GradedFactorization 𝒜 δ w}
    (h : SignedReindex M.toFreeFactorization N.toFreeFactorization) : Nonempty (M ≅ N) := by
  obtain ⟨φ, ε, hp, hd, hε, hc⟩ := h
  have hε0 : ∀ x, ε x ∈ 𝒜 0 := fun x => by
    rcases hε x with h | h <;> rw [h]
    · exact SetLike.GradedOne.one_mem
    · exact neg_mem SetLike.GradedOne.one_mem
  have hε2 : ∀ x, ε x * ε x = 1 := fun x => by
    rcases hε x with h | h <;> rw [h] <;> simp only [mul_one, mul_neg, neg_neg]
  let F : Matrix N.ι M.ι R := fun i j => if φ.symm i = j then ε j else 0
  let G : Matrix M.ι N.ι R := fun i j => if φ i = j then ε i else 0
  have hF : F ∈ GradedFactorization.homSpace M N 0 0 ⊓ GradedFactorization.commSubgroup M N := by
    refine ⟨fun i j => ⟨fun hij => ?_, ?_⟩, ?_⟩
    · show (if φ.symm i = j then ε j else 0) = 0
      rw [if_neg]
      rintro rfl
      apply hij
      rw [add_zero, ← hp, Equiv.apply_symm_apply]
    · show (if φ.symm i = j then ε j else 0) ∈ 𝒜 (M.deg j - N.deg i + 0)
      split_ifs with hij
      · subst hij
        rw [← hd, Equiv.apply_symm_apply, sub_self, add_zero]
        exact hε0 _
      · exact zero_mem _
    · show N.d * F = F * M.d
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp φ (fun l => N.d i l * F l j)]
      simp only [F, Equiv.symm_apply_apply, mul_ite, ite_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have := hc (φ.symm i) j
      rwa [Equiv.apply_symm_apply] at this
  have hG : G ∈ GradedFactorization.homSpace N M 0 0 ⊓ GradedFactorization.commSubgroup N M := by
    refine ⟨fun i j => ⟨fun hij => ?_, ?_⟩, ?_⟩
    · show (if φ i = j then ε i else 0) = 0
      rw [if_neg]
      rintro rfl
      apply hij
      rw [add_zero, hp]
    · show (if φ i = j then ε i else 0) ∈ 𝒜 (N.deg j - M.deg i + 0)
      split_ifs with hij
      · subst hij
        rw [hd, sub_self, add_zero]
        exact hε0 _
      · exact zero_mem _
    · show M.d * G = G * N.d
      ext i j
      obtain ⟨y, rfl⟩ := φ.surjective j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [G, φ.injective.eq_iff, mul_ite, ite_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
      linear_combination (-(ε i * ε y)) * hc i y - M.d i y * ε y * hε2 i +
        ε i * N.d (φ i) (φ y) * hε2 y
  refine ⟨⟨⟨F, hF⟩, ⟨G, hG⟩, Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · show G * F = 1
    ext i j
    rw [Matrix.mul_apply]
    simp only [G, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [F, Equiv.symm_apply_apply, mul_ite, mul_zero, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      exact hε2 i
    · rfl
  · show F * G = 1
    ext i j
    rw [Matrix.mul_apply]
    simp only [F, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [G, Equiv.apply_symm_apply, mul_ite, mul_zero, Matrix.one_apply]
    split_ifs with hij
    · exact hε2 _
    · rfl

end KoszulReorderGraded

end MatrixFactorizationSanity

/-- Reordering the factors of a graded Koszul factorization by a permutation `e` gives an
isomorphic graded factorization, already before the quotient by homotopy: the isomorphism is the
relabelling of the basis with the Koszul sign `(-1)^{|p| |q|}` of each exchange, an even,
degree-zero matrix commuting with the differentials. So the order of the factors, which the
print does not give, changes the object only up to isomorphism.
Catalogue: qt-con-the-matrix-factorization-cv-assigned-to-a-vertex-of-a-moy-gr. -/
theorem GradedFactorization.koszul_perm {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R]
    [AddSubgroupClass σ R] {𝒜 : ℤ → σ} {δ : ℤ} [SetLike.GradedMonoid 𝒜] (m : ℕ)
    (a b : Fin m → R) (k : Fin m → ℤ) (ha : ∀ i, a i ∈ 𝒜 (δ - k i))
    (hb : ∀ i, b i ∈ 𝒜 (k i + δ)) (e : Equiv.Perm (Fin m)) :
    Nonempty ((GradedFactorization.koszul m (a ∘ e) (b ∘ e) (k ∘ e) (fun i => ha (e i))
      (fun i => hb (e i))).congrPotential (Equiv.sum_comp e fun i => a i * b i) ≅
      GradedFactorization.koszul m a b k ha hb) :=
  MatrixFactorizationSanity.nonempty_iso_of_signedReindex
    (MatrixFactorizationSanity.koszul_perm_signedReindex m e a b k)

namespace MatrixFactorizationSanity

section TensorListReorder

variable {R : Type u} [CommRing R]

/-- A signed relabelling can be read backwards. -/
theorem SignedReindex.symm {w w' : R} {M : FreeFactorization R w} {N : FreeFactorization R w'}
    (h : SignedReindex M N) : SignedReindex N M := by
  obtain ⟨φ, ε, hp, hd, hε, hc⟩ := h
  have hε2 : ∀ x, ε x * ε x = 1 := fun x => by
    rcases hε x with h | h <;> rw [h] <;> simp only [mul_one, mul_neg, neg_neg]
  refine ⟨φ.symm, fun u => ε (φ.symm u), fun u => ?_, fun u => ?_, fun u => hε _,
    fun u v => ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective u
    rw [Equiv.symm_apply_apply, hp]
  · obtain ⟨x, rfl⟩ := φ.surjective u
    rw [Equiv.symm_apply_apply, hd]
  · obtain ⟨x, rfl⟩ := φ.surjective u
    obtain ⟨y, rfl⟩ := φ.surjective v
    simp only [Equiv.symm_apply_apply]
    linear_combination (-(ε x * ε y)) * hc x y - M.d x y * ε y * hε2 x +
      ε x * N.d (φ x) (φ y) * hε2 y

/-- Re-bracketing a triple tensor product is a relabelling with all signs `1`. -/
theorem SignedReindex.tensor_assoc {w₁ w₂ w₃ : R} (A : FreeFactorization R w₁)
    (B : FreeFactorization R w₂) (C : FreeFactorization R w₃) :
    SignedReindex (A.tensor (B.tensor C)) ((A.tensor B).tensor C) := by
  refine ⟨(Equiv.prodAssoc A.ι B.ι C.ι).symm, fun _ => 1, fun x => ?_, fun x => ?_,
    fun _ => Or.inl rfl, fun x y => ?_⟩
  · obtain ⟨a, b, c⟩ := x
    show A.parity a + B.parity b + C.parity c = A.parity a + (B.parity b + C.parity c)
    ring
  · obtain ⟨a, b, c⟩ := x
    show A.deg a + B.deg b + C.deg c = A.deg a + (B.deg b + C.deg c)
    ring
  · obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := y
    show ((A.d a a' * (1 : Matrix B.ι B.ι R) b b' + A.sign a a' * B.d b b') *
        (1 : Matrix C.ι C.ι R) c c' + (A.tensor B).sign (a, b) (a', b') * C.d c c') * 1 =
      1 * (A.d a a' * (1 : Matrix (B.ι × C.ι) (B.ι × C.ι) R) (b, c) (b', c') +
        A.sign a a' * (B.d b b' * (1 : Matrix C.ι C.ι R) c c' + B.sign b b' * C.d c c'))
    rw [tensor_sign_apply]
    simp only [Matrix.one_apply, Prod.mk.injEq, ite_and]
    split_ifs <;> ring

/-- Exchanging the two factors of a tensor product, with the Koszul sign `(-1)^{|a| |b|}`. -/
theorem SignedReindex.tensor_comm {w₁ w₂ : R} (A : FreeFactorization R w₁)
    (B : FreeFactorization R w₂) : SignedReindex (A.tensor B) (B.tensor A) := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  refine ⟨Equiv.prodComm A.ι B.ι,
    fun x => if A.parity x.1 = 1 ∧ B.parity x.2 = 1 then -1 else 1,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · show B.parity x.2 + A.parity x.1 = A.parity x.1 + B.parity x.2
    ring
  · show B.deg x.2 + A.deg x.1 = A.deg x.1 + B.deg x.2
    ring
  · dsimp only
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    have eA : A.d a a' = if A.parity a = A.parity a' + 1 then A.d a a' else 0 := by
      split_ifs with h
      · rfl
      · exact A.d_odd a a' h
    have eB : B.d b b' = if B.parity b = B.parity b' + 1 then B.d b b' else 0 := by
      split_ifs with h
      · rfl
      · exact B.d_odd b b' h
    show (B.d b b' * (1 : Matrix A.ι A.ι R) a a' + B.sign b b' * A.d a a') *
        (if A.parity a' = 1 ∧ B.parity b' = 1 then -1 else 1) =
      (if A.parity a = 1 ∧ B.parity b = 1 then -1 else 1) *
        (A.d a a' * (1 : Matrix B.ι B.ι R) b b' + A.sign a a' * B.d b b')
    rw [eA, eB]
    clear eA eB
    simp only [FreeFactorization.sign, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hx : a = a' <;> by_cases hy : b = b' <;>
      simp only [hx, hy, ↓reduceIte] <;>
      rcases h01 (A.parity a') with ha' | ha' <;>
      rcases h01 (B.parity b) with hb | hb <;> rcases h01 (B.parity b') with hb' | hb' <;>
      (try rcases h01 (A.parity a) with ha | ha) <;>
      simp only [ha', hb, hb', add_zero, zero_add, (by decide : (1 : ZMod 2) + 1 = 0),
        zero_ne_one, one_ne_zero, and_false, and_true, and_self, ↓reduceIte, mul_zero, zero_mul,
        mul_one, one_mul] <;>
      (try simp only [ha, zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero, zero_mul, one_mul]) <;>
      ring

/-- Reordering the list of factors of `FreeFactorization.tensorList` is a signed relabelling. -/
theorem tensorList_signedReindex_of_perm {ι : Type} (w : ι → R)
    (M : ∀ i, FreeFactorization R (w i)) {l l' : List ι} (h : l.Perm l') :
    SignedReindex (FreeFactorization.tensorList w M l)
      (FreeFactorization.tensorList w M l') := by
  induction h with
  | nil => exact SignedReindex.refl _
  | cons x _ ih =>
    exact SignedReindex.congrPotential (SignedReindex.tensor (SignedReindex.refl (M x)) ih) _ _
  | swap x y l =>
    exact SignedReindex.congrPotential
      ((SignedReindex.tensor (SignedReindex.refl (M y))
        (SignedReindex.congrPotential_left (SignedReindex.refl _) _)).trans
      ((SignedReindex.tensor_assoc (M y) (M x) _).trans
      ((SignedReindex.tensor (SignedReindex.tensor_comm (M y) (M x))
        (SignedReindex.refl _)).trans
      ((SignedReindex.tensor_assoc (M x) (M y) _).symm.trans
      (SignedReindex.tensor (SignedReindex.refl (M x))
        (SignedReindex.congrPotential_right (SignedReindex.refl _) _)))))) _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A signed relabelling, with the signs taken in `ℤˣ` and the differential rescaled by
`ε x ε y`. -/
theorem exists_units_of_signedReindex {w w' : R} {M : FreeFactorization R w}
    {N : FreeFactorization R w'} (h : SignedReindex M N) :
    ∃ (e : M.ι ≃ N.ι) (ε : M.ι → ℤˣ), ∀ x y, N.parity (e x) = M.parity x ∧
      N.deg (e x) = M.deg x ∧ N.d (e x) (e y) = ((ε x * ε y : ℤˣ) : ℤ) • M.d x y := by
  obtain ⟨φ, ε, hp, hd, hε, hc⟩ := h
  have hε2 : ∀ x, ε x * ε x = 1 := fun x => by
    rcases hε x with h | h <;> rw [h] <;> simp only [mul_one, mul_neg, neg_neg]
  have hu : ∀ x, ∃ u : ℤˣ, ((u : ℤ) : R) = ε x := fun x => by
    rcases hε x with h' | h'
    · exact ⟨1, by rw [h', Units.val_one, Int.cast_one]⟩
    · exact ⟨-1, by rw [h', Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]⟩
  choose u key using hu
  refine ⟨φ, u, fun x y => ⟨hp x, hd x, ?_⟩⟩
  rw [zsmul_eq_mul, Units.val_mul, Int.cast_mul, key x, key y]
  linear_combination ε y * hc x y - N.d (φ x) (φ y) * hε2 y

end TensorListReorder

end MatrixFactorizationSanity

/-- Reordering the list of factors of `FreeFactorization.tensorList` along a permutation
`l ~ l'` changes the factorization only by a relabelling `e` of the basis that keeps parities and
internal degrees, with signs `ε x = ±1` (the Koszul sign `(-1)^{|a| |b|}` of each exchange of two
neighbours): `d' (e x) (e y) = ε x ε y d x y`. So the order of the list matters only up to this
signed isomorphism. The signs of `FreeFactorization.tensor` are those of p. 29.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 29, for the tensor
product; the reordering is not printed there.
Catalogue: qt-def-matrix-factorization-homology-of-a-moy-graph. -/
theorem FreeFactorization.tensorList_perm {R : Type u} [CommRing R] {ι : Type} (w : ι → R)
    (M : ∀ i, FreeFactorization R (w i)) {l l' : List ι} (h : l.Perm l') :
    ∃ (e : (FreeFactorization.tensorList w M l).ι ≃ (FreeFactorization.tensorList w M l').ι)
      (ε : (FreeFactorization.tensorList w M l).ι → ℤˣ), ∀ x y,
      (FreeFactorization.tensorList w M l').parity (e x) =
          (FreeFactorization.tensorList w M l).parity x ∧
        (FreeFactorization.tensorList w M l').deg (e x) =
          (FreeFactorization.tensorList w M l).deg x ∧
        (FreeFactorization.tensorList w M l').d (e x) (e y) =
          ((ε x * ε y : ℤˣ) : ℤ) • (FreeFactorization.tensorList w M l).d x y :=
  MatrixFactorizationSanity.exists_units_of_signedReindex
    (MatrixFactorizationSanity.tensorList_signedReindex_of_perm w M h)

namespace GradedFactorization

/-- Reordering the list of factors of `GradedFactorization.tensorList` gives an isomorphic graded
factorization. -/
theorem tensorList_perm {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R]
    [AddSubgroupClass σ R] {𝒜 : ℤ → σ} {δ : ℤ} [SetLike.GradedMonoid 𝒜] {ι : Type} (w : ι → R)
    (M : ∀ i, GradedFactorization 𝒜 δ (w i)) {l l' : List ι} (h : l.Perm l') :
    Nonempty ((GradedFactorization.tensorList w M l).congrPotential (h.map w).sum_eq ≅
      GradedFactorization.tensorList w M l') :=
  MatrixFactorizationSanity.nonempty_iso_of_signedReindex
    (MatrixFactorizationSanity.tensorList_signedReindex_of_perm w _ h)

end GradedFactorization

/-- Exchanging the two factors of a tensor product `M ⊗ N` changes the differential only by a
signed swap of the basis: the matrix `P` sends `m ⊗ n` to `(-1)^{|m| |n|} n ⊗ m`, and
`P d_{M ⊗ N} = d_{N ⊗ M} P`. So the order of the factors of `tensorList` matters up to this
signed swap; the signs of `FreeFactorization.tensor` itself are those of p. 29.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 29, for the tensor
product; the reordering is not printed there.
Catalogue: qt-def-matrix-factorization-homology-of-a-moy-graph. -/
theorem FreeFactorization.tensor_swap {R : Type u} [CommRing R] {w w' : R}
    (M : FreeFactorization R w) (N : FreeFactorization R w') :
    ∃ P : Matrix (N.ι × M.ι) (M.ι × N.ι) R,
      (∀ x, P x.swap x = if M.parity x.1 = 1 ∧ N.parity x.2 = 1 then -1 else 1) ∧
      (∀ y x, y ≠ x.swap → P y x = 0) ∧
      P * (show Matrix (M.ι × N.ι) (M.ι × N.ι) R from (M.tensor N).d) =
        (show Matrix (N.ι × M.ι) (N.ι × M.ι) R from (N.tensor M).d) * P := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hc : ∀ (a a' : M.ι) (b b' : N.ι),
      (N.d b b' * (1 : Matrix M.ι M.ι R) a a' + N.sign b b' * M.d a a') *
          (if M.parity a' = 1 ∧ N.parity b' = 1 then -1 else 1) =
        (if M.parity a = 1 ∧ N.parity b = 1 then -1 else 1) *
          (M.d a a' * (1 : Matrix N.ι N.ι R) b b' + M.sign a a' * N.d b b') := by
    intro a a' b b'
    have eA : M.d a a' = if M.parity a = M.parity a' + 1 then M.d a a' else 0 := by
      split_ifs with h
      · rfl
      · exact M.d_odd a a' h
    have eB : N.d b b' = if N.parity b = N.parity b' + 1 then N.d b b' else 0 := by
      split_ifs with h
      · rfl
      · exact N.d_odd b b' h
    rw [eA, eB]
    clear eA eB
    simp only [FreeFactorization.sign, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hx : a = a' <;> by_cases hy : b = b' <;>
      simp only [hx, hy, ↓reduceIte] <;>
      rcases h01 (M.parity a') with ha' | ha' <;>
      rcases h01 (N.parity b) with hb | hb <;> rcases h01 (N.parity b') with hb' | hb' <;>
      (try rcases h01 (M.parity a) with ha | ha) <;>
      simp only [ha', hb, hb', add_zero, zero_add, (by decide : (1 : ZMod 2) + 1 = 0),
        zero_ne_one, one_ne_zero, and_false, and_true, and_self, ↓reduceIte, mul_zero, zero_mul,
        mul_one, one_mul] <;>
      (try simp only [ha, zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero, zero_mul, one_mul]) <;>
      ring
  refine ⟨Matrix.of fun y x => if y = x.swap then
      (if M.parity x.1 = 1 ∧ N.parity x.2 = 1 then -1 else 1) else 0,
    fun x => (Matrix.of_apply _ _ _).trans (if_pos rfl),
    fun y x h => (Matrix.of_apply _ _ _).trans (if_neg h), ?_⟩
  ext y x
  show ∑ z : M.ι × N.ι, (if y = z.swap then
        (if M.parity z.1 = 1 ∧ N.parity z.2 = 1 then (-1 : R) else 1) else 0) *
        (M.d z.1 x.1 * (1 : Matrix N.ι N.ι R) z.2 x.2 + M.sign z.1 x.1 * N.d z.2 x.2) =
      ∑ z : N.ι × M.ι,
        (N.d y.1 z.1 * (1 : Matrix M.ι M.ι R) y.2 z.2 + N.sign y.1 z.1 * M.d y.2 z.2) *
        (if z = x.swap then
          (if M.parity x.1 = 1 ∧ N.parity x.2 = 1 then (-1 : R) else 1) else 0)
  rw [Finset.sum_eq_single y.swap (fun z _ hz => ?_) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single x.swap (fun z _ hz => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · obtain ⟨b, a⟩ := y
    obtain ⟨a', b'⟩ := x
    show (if (b, a) = (b, a) then (if M.parity a = 1 ∧ N.parity b = 1 then -1 else 1) else 0) *
        (M.d a a' * (1 : Matrix N.ι N.ι R) b b' + M.sign a a' * N.d b b') =
      (N.d b b' * (1 : Matrix M.ι M.ι R) a a' + N.sign b b' * M.d a a') *
        (if (b', a') = (b', a') then
          (if M.parity a' = 1 ∧ N.parity b' = 1 then -1 else 1) else 0)
    rw [if_pos rfl, if_pos rfl]
    exact (hc a a' b b').symm
  all_goals first
    | exact mul_eq_zero_of_right _ (if_neg hz)
    | exact mul_eq_zero_of_left (if_neg fun h => hz (by rw [h, Prod.swap_swap])) _

namespace MatrixFactorizationSanity

/-- At equal points the difference quotient is the derivative: `p.differenceQuotient a a = p'(a)`,
for every polynomial `p` over every commutative ring. -/
theorem differenceQuotient_self_eq_derivative {A : Type*} [CommRing A] (p : Polynomial A)
    (a : A) : p.differenceQuotient a a = (Polynomial.derivative p).eval a := by
  have hroot : (p - Polynomial.C (p.eval a)).IsRoot a := by
    rw [Polynomial.IsRoot.def]; simp
  have hd := congrArg (fun f => (Polynomial.derivative f).eval a)
    (Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot)
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
    add_zero] at hd
  rw [Polynomial.differenceQuotient]
  exact hd

/-- The difference quotient is the factor that Mathlib splits off `p (a) - p (b)`. -/
theorem differenceQuotient_eq_evalSubFactor {A : Type*} [CommRing A] (p : Polynomial A)
    (a b : A) : p.differenceQuotient a b = (p.evalSubFactor a b).1 := by
  let z (i : ℕ) := Polynomial.powSubPowFactor (Polynomial.X : Polynomial A) (Polynomial.C b) i
  have hz (i : ℕ) : (z i).1.eval a = (Polynomial.powSubPowFactor a b i).1 := by
    induction i using Nat.twoStepInduction with
    | zero => exact Polynomial.eval_zero
    | one => exact Polynomial.eval_one
    | more i _ hi =>
      change ((z (i + 1)).1 * Polynomial.X + Polynomial.C b ^ (i + 1)).eval a =
        (Polynomial.powSubPowFactor a b (i + 1)).1 * a + b ^ (i + 1)
      simp [hi]
  have hp : (Polynomial.X - Polynomial.C b) * p.sum (fun i r => Polynomial.C r * (z i).1) =
      p - Polynomial.C (p.eval b) := by
    have hb : Polynomial.C (p.eval b) =
        ∑ i ∈ p.support, Polynomial.C (p.coeff i) * Polynomial.C b ^ i := by
      simp [Polynomial.eval_eq_sum, Polynomial.sum_def]
    calc
      _ = ∑ i ∈ p.support, Polynomial.C (p.coeff i) * Polynomial.X ^ i -
          ∑ i ∈ p.support, Polynomial.C (p.coeff i) * Polynomial.C b ^ i := by
        rw [← Finset.sum_sub_distrib, Polynomial.sum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination -Polynomial.C (p.coeff i) * (z i).2
      _ = _ := by rw [← hb, ← Polynomial.as_sum_support_C_mul_X_pow]
  rw [Polynomial.differenceQuotient, ← hp,
    Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C b), Polynomial.sum_def,
    Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, hz]

/-- The difference quotient of `p = X³` over `ℤ` at the equal points `a = b = 2`.
`p - p(2) = X³ - 8 = (X - 2) (X² + 2 X + 4)`, and `X² + 2 X + 4` at `2` is
`12 = 3 · 2² = p'(2)`. A zero default at equal points would give `0`. -/
theorem differenceQuotient_X_cube_two_two :
    (Polynomial.X ^ 3 : Polynomial ℤ).differenceQuotient 2 2 = 12 := by
  rw [differenceQuotient_self_eq_derivative]
  simp

/-- One slot of the telescoping identity: `vᵢ (aᵢ - bᵢ)` is the value of `h` with the slots
before `i` at `b` and the slots from `i` on at `a`, minus its value with the slots up to `i` at
`b` and the slots after `i` at `a`. Summed over `i` these differences telescope to
`h(a) - h(b)`. -/
theorem telescopingQuotient_mul_sub_eq_successive_difference (k : Type u) [CommRing k]
    {A : Type*} [CommRing A] [Algebra k A] {m : ℕ} (h : MvPolynomial (Fin m) k)
    (a b : Fin m → A) (i : Fin m) :
    telescopingQuotient k h a b i * (a i - b i) =
      aeval (fun l => if l < i then b l else a l) h -
        aeval (fun l => if l ≤ i then b l else a l) h := by
  have hev (g : Fin m → Polynomial A) (t : A) :
      (aeval g h).eval t = aeval (fun l => (g l).eval t) h := by
    simpa using comp_aeval_apply (f := g) ((Polynomial.aeval t).restrictScalars k) h
  rw [mul_comm, telescopingQuotient, Polynomial.sub_mul_differenceQuotient, hev, hev]
  refine congrArg₂ (· - ·) (congrArg (fun g => aeval g h) (funext fun l => ?_))
    (congrArg (fun g => aeval g h) (funext fun l => ?_))
  · rcases lt_trichotomy l i with hl | rfl | hl
    · simp [hl]
    · simp
    · simp [hl.ne', lt_asymm hl]
  · rcases lt_trichotomy l i with hl | rfl | hl
    · simp [hl, hl.le]
    · simp
    · simp [hl.ne', lt_asymm hl, not_le.2 hl]

/-- Where `aᵢ = bᵢ` the telescoping quotient in slot `i` is the partial derivative of `h` in its
`i`-th variable, taken at the point whose slots before `i` are those of `b` and whose slots from
`i` on are those of `a`. -/
theorem telescopingQuotient_eq_pderiv_of_eq (k : Type u) [CommRing k] {A : Type*} [CommRing A]
    [Algebra k A] {m : ℕ} (h : MvPolynomial (Fin m) k) (a b : Fin m → A) (i : Fin m)
    (hi : a i = b i) :
    telescopingQuotient k h a b i = aeval (fun l => if l < i then b l else a l) (pderiv i h) := by
  have hev (g : Fin m → Polynomial A) (t : A) (q : MvPolynomial (Fin m) k) :
      (aeval g q).eval t = aeval (fun l => (g l).eval t) q := by
    simpa using comp_aeval_apply (f := g) ((Polynomial.aeval t).restrictScalars k) q
  have hpt : (fun l => (if l < i then Polynomial.C (b l) else if l = i then Polynomial.X
      else Polynomial.C (a l) : Polynomial A).eval (a i)) =
      fun l => if l < i then b l else a l := by
    funext l
    rcases lt_trichotomy l i with hl | rfl | hl
    · simp [hl]
    · simp
    · simp [hl.ne', lt_asymm hl]
  rw [telescopingQuotient, ← hi, differenceQuotient_self_eq_derivative]
  induction h using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hp, hev, hpt, Derivation.leibniz, pderiv_X, map_add, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, aeval_X]
    rcases lt_trichotomy j i with hl | rfl | hl
    · simp [hl, hl.ne, mul_comm]
    · simp [mul_comm, add_comm]
    · simp [hl.ne', lt_asymm hl, mul_comm]

/-- The telescoping quotient of `h = y₀² y₁` over `ℤ` in slot `0` between `a = (5, 3)` and
`b = (5, 7)`, whose coordinates in slot `0` are equal. The derivative of `h` in slot
`0` is `2 y₀ y₁`; at `y₀ = 5`, with the later slot read at `a`, that is `2 · 5 · 3 = 30`.
With the later slot read at `b` the value would be `70`; a zero default at equal coordinates
gives `0`. -/
theorem telescopingQuotient_sq_mul_five_three_five_seven :
    telescopingQuotient ℤ (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℤ) ![(5 : ℤ), 3] ![5, 7] 0 =
      30 := by
  rw [telescopingQuotient]
  simp only [Matrix.cons_val_zero]
  rw [differenceQuotient_self_eq_derivative]
  simp

end MatrixFactorizationSanity

namespace MatrixFactorizationSanity

section Upsilon

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The potential of `Υ` is the source's `w`: over every commutative ring and for every `n`,
`v₁ α₁ + v₂ α₂ + v₃ α₃ = x₁ⁿ⁺¹ + x₂ⁿ⁺¹ + x₃ⁿ⁺¹ - x₄ⁿ⁺¹ - x₅ⁿ⁺¹ - x₆ⁿ⁺¹`. The sum telescopes:
`vᵢ αᵢ` is the difference of the values of `h` at two consecutive points of the chain
`(s₁, s₂, s₃)`, `(s₄, s₂, s₃)`, `(s₄, s₅, s₃)`, `(s₄, s₅, s₆)`, and `h(s₁, s₂, s₃)`,
`h(s₄, s₅, s₆)` are the power sums of the two blocks of variables.
Catalogue: qt-con-the-koszul-factorization. -/
theorem sum_powerSumQuotient_mul_esymmDifference :
    ∑ i, KhovanovRozansky.powerSumQuotient k n i * KhovanovRozansky.esymmDifference k i =
      X 0 ^ (n + 1) + X 1 ^ (n + 1) + X 2 ^ (n + 1) - X 3 ^ (n + 1) - X 4 ^ (n + 1) -
        X 5 ^ (n + 1) := by
  have hblock (f : Fin 3 → Fin 6) :
      aeval (KhovanovRozansky.blockEsymm k f) (powerSumInElementary k 3 n) =
        ∑ i, X (f i) ^ (n + 1) := by
    have h := congrArg (rename f) (MvPolynomial.aeval_esymm_powerSumInElementary k n 3)
    rw [← AlgHom.comp_apply, comp_aeval] at h
    rw [show KhovanovRozansky.blockEsymm k f =
      fun i : Fin 3 => rename f (esymm (Fin 3) k ((i : ℕ) + 1)) from rfl, h]
    simp [psum]
  have h := MvPolynomial.sum_telescopingQuotient_mul_sub k (powerSumInElementary k 3 n)
    (KhovanovRozansky.blockEsymm k (Fin.castAdd 3)) (KhovanovRozansky.blockEsymm k (Fin.natAdd 3))
  rw [hblock, hblock] at h
  rw [show (∑ i, KhovanovRozansky.powerSumQuotient k n i * KhovanovRozansky.esymmDifference k i) =
      ∑ i, telescopingQuotient k (powerSumInElementary k 3 n)
        (KhovanovRozansky.blockEsymm k (Fin.castAdd 3))
        (KhovanovRozansky.blockEsymm k (Fin.natAdd 3)) i *
        (KhovanovRozansky.blockEsymm k (Fin.castAdd 3) i -
          KhovanovRozansky.blockEsymm k (Fin.natAdd 3) i) from rfl, h]
  simp only [Fin.sum_univ_three]
  have e0 : Fin.castAdd 3 (0 : Fin 3) = (0 : Fin 6) := rfl
  have e1 : Fin.castAdd 3 (1 : Fin 3) = (1 : Fin 6) := rfl
  have e2 : Fin.castAdd 3 (2 : Fin 3) = (2 : Fin 6) := rfl
  have e3 : Fin.natAdd 3 (0 : Fin 3) = (3 : Fin 6) := rfl
  have e4 : Fin.natAdd 3 (1 : Fin 3) = (4 : Fin 6) := rfl
  have e5 : Fin.natAdd 3 (2 : Fin 3) = (5 : Fin 6) := rfl
  rw [e0, e1, e2, e3, e4, e5]
  ring

/-- The degrees and parities of the eight basis vectors of `Υ`. The vector `((((), a), b), c)`
is the tensor product of the even (`0`) or odd (`1`) generators of `K₁`, `K₂`, `K₃`.
The odd generator of `Kᵢ` spans the middle term `R'{2i - 1 - n}`, that is `R'{1 - n}`,
`R'{3 - n}`, `R'{5 - n}`; degrees add in a tensor product, and the shift `{-3}` lowers each
by `3`; the parity is the number of odd generators. So `e_∅` has degree `-3` and the odd
vector of `K₁` alone has degree `-2 - n`. A shift `{3}`, shifts `2i + 1 - n` counted from
`i = 1`, or the shift put on the outer terms would all give other degrees.
Catalogue: qt-con-the-koszul-factorization. -/
theorem upsilonFactorization_deg_parity (a b c : Fin 2) :
    (KhovanovRozansky.upsilonFactorization k n).deg
        (((((), a), b), c) : ((Unit × Fin 2) × Fin 2) × Fin 2) =
        (if a = 1 then 1 - (n : ℤ) else 0) + (if b = 1 then 3 - (n : ℤ) else 0) +
          (if c = 1 then 5 - (n : ℤ) else 0) - 3 ∧
      (KhovanovRozansky.upsilonFactorization k n).parity
        (((((), a), b), c) : ((Unit × Fin 2) × Fin 2) × Fin 2) =
        (((a : ℕ) + (b : ℕ) + (c : ℕ) : ℕ) : ZMod 2) := by
  constructor
  · fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [KhovanovRozansky.upsilonFactorization, FreeFactorization.regrade,
        FreeFactorization.koszul, FreeFactorization.congrPotential, FreeFactorization.tensor,
        FreeFactorization.rankOne, Fin.init] <;>
      ring
  · fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [KhovanovRozansky.upsilonFactorization, FreeFactorization.regrade,
        FreeFactorization.koszul, FreeFactorization.congrPotential, FreeFactorization.tensor,
        FreeFactorization.rankOne] <;>
      decide

/-- Entries of the differential of `Υ` (`d i j` is the `e i`-coefficient of `d (e j)`). With
`d = d_M ⊗ 1 + (-1)^{|m|} ⊗ d_N` on `(K₁ ⊗ K₂) ⊗ K₃`: the first map of `K₁` is `v₁` (from
`e_∅` to the odd vector of `K₁`) and its second map is `α₁` (back); the first map of `K₃` is `v₃`
from `e_∅`, and `-v₃` from the odd vector of `K₁`, which the Koszul sign passes; the second map of
`K₂` from the vector odd in `K₁` and `K₂` is `-α₂`. Exchanging the `vᵢ` with the `αᵢ`, or dropping
the Koszul sign, would change these entries.
Catalogue: qt-con-the-koszul-factorization. -/
theorem upsilonFactorization_d_entries :
    (KhovanovRozansky.upsilonFactorization k n).d
        (((((), (1 : Fin 2)), (0 : Fin 2)), (0 : Fin 2)) : ((Unit × Fin 2) × Fin 2) × Fin 2)
        (((((), (0 : Fin 2)), (0 : Fin 2)), (0 : Fin 2)) : ((Unit × Fin 2) × Fin 2) × Fin 2) =
        KhovanovRozansky.powerSumQuotient k n 0 ∧
      (KhovanovRozansky.upsilonFactorization k n).d
        (((((), (0 : Fin 2)), (0 : Fin 2)), (0 : Fin 2)) : ((Unit × Fin 2) × Fin 2) × Fin 2)
        (((((), (1 : Fin 2)), (0 : Fin 2)), (0 : Fin 2)) : ((Unit × Fin 2) × Fin 2) × Fin 2) =
        KhovanovRozansky.esymmDifference k 0 ∧
      (KhovanovRozansky.upsilonFactorization k n).d
        (((((), (0 : Fin 2)), (0 : Fin 2)), (1 : Fin 2)) : ((Unit × Fin 2) × Fin 2) × Fin 2)
        (((((), (0 : Fin 2)), (0 : Fin 2)), (0 : Fin 2)) : ((Unit × Fin 2) × Fin 2) × Fin 2) =
        KhovanovRozansky.powerSumQuotient k n 2 ∧
      (KhovanovRozansky.upsilonFactorization k n).d
        (((((), (1 : Fin 2)), (0 : Fin 2)), (1 : Fin 2)) : ((Unit × Fin 2) × Fin 2) × Fin 2)
        (((((), (1 : Fin 2)), (0 : Fin 2)), (0 : Fin 2)) : ((Unit × Fin 2) × Fin 2) × Fin 2) =
        -KhovanovRozansky.powerSumQuotient k n 2 ∧
      (KhovanovRozansky.upsilonFactorization k n).d
        (((((), (1 : Fin 2)), (0 : Fin 2)), (0 : Fin 2)) : ((Unit × Fin 2) × Fin 2) × Fin 2)
        (((((), (1 : Fin 2)), (1 : Fin 2)), (0 : Fin 2)) : ((Unit × Fin 2) × Fin 2) × Fin 2) =
        -KhovanovRozansky.esymmDifference k 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [KhovanovRozansky.upsilonFactorization, FreeFactorization.regrade,
      FreeFactorization.koszul, FreeFactorization.congrPotential, FreeFactorization.tensor,
      FreeFactorization.rankOne, FreeFactorization.sign, Matrix.kroneckerMap_apply, Fin.init]

end Upsilon

/-- Link. Over `ℚ` the matrix model `KhovanovRozansky.upsilonFactorization` of `Υ` has the
parities, the degrees and the matrix of the differential of the graded factorization
`KhovanovRozansky.upsilon`: its entry in the row of `((a', b'), c')` and the column of
`((a, b), c)` is the coefficient of the first basis element in the differential of the second.
Catalogue: qt-con-the-koszul-factorization. -/
theorem upsilonFactorization_eq_upsilon (n : ℕ) (a b c a' b' c' : Fin 2) :
    (KhovanovRozansky.upsilonFactorization ℚ n).parity
        (((((), a), b), c) : ((Unit × Fin 2) × Fin 2) × Fin 2) =
        (KhovanovRozansky.upsilon n).parity (((a, b), c) : (Fin 2 × Fin 2) × Fin 2) ∧
      (KhovanovRozansky.upsilonFactorization ℚ n).deg
        (((((), a), b), c) : ((Unit × Fin 2) × Fin 2) × Fin 2) =
        (KhovanovRozansky.upsilon n).deg (((a, b), c) : (Fin 2 × Fin 2) × Fin 2) ∧
      (KhovanovRozansky.upsilonFactorization ℚ n).d
        (((((), a'), b'), c') : ((Unit × Fin 2) × Fin 2) × Fin 2)
        (((((), a), b), c) : ((Unit × Fin 2) × Fin 2) × Fin 2) =
        (KhovanovRozansky.upsilon n).basis.repr
          ((KhovanovRozansky.upsilon n).d
            ((KhovanovRozansky.upsilon n).basis (((a, b), c) : (Fin 2 × Fin 2) × Fin 2)))
          (((a', b'), c') : (Fin 2 × Fin 2) × Fin 2) :=
  KhovanovRozansky.upsilon_eq_upsilonFactorization n a b c a' b' c'

/-- `v₃`, `v₂` and `v₁` over `ℤ` at `n = 2`. Here `h = y₀³ - 3 y₀ y₁ + 3 y₂`
(`p₃ = e₁³ - 3 e₁ e₂ + 3 e₃`), so `v₃ = (h(s₄, s₅, s₃) - h(s₄, s₅, s₆)) / (s₃ - s₆) = 3`,
`v₂ = (h(s₄, s₂, s₃) - h(s₄, s₅, s₃)) / (s₂ - s₅) = -3 s₄` and
`v₁ = (h(s₁, s₂, s₃) - h(s₄, s₂, s₃)) / (s₁ - s₄) = s₁² + s₁ s₄ + s₄² - 3 s₂`. With the two
blocks of variables exchanged, or with the fixed slots read at the other point, `v₂` would be
`-3 s₁ = -3 (x₁ + x₂ + x₃)` and `v₁` would end in `-3 s₅`; at `n = 1` these readings agree.
Catalogue: qt-con-the-telescoping-symmetric-function-data-s-i-h-i-v-i-writing. -/
theorem powerSumQuotient_two :
    KhovanovRozansky.powerSumQuotient ℤ 2 2 = 3 ∧
      KhovanovRozansky.powerSumQuotient ℤ 2 1 = -3 * (X 3 + X 4 + X 5) ∧
      KhovanovRozansky.powerSumQuotient ℤ 2 0 =
        (X 0 + X 1 + X 2) ^ 2 + (X 0 + X 1 + X 2) * (X 3 + X 4 + X 5) + (X 3 + X 4 + X 5) ^ 2 -
          3 * (X 0 * X 1 + X 0 * X 2 + X 1 * X 2) := by
  have he2 : esymm (Fin 3) ℤ 2 = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 := by
    have hpc : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by
      decide
    rw [esymm, hpc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    ring
  have he3 : esymm (Fin 3) ℤ 3 = X 0 * X 1 * X 2 := by
    have hpc : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {{0, 1, 2}} := by decide
    rw [esymm, hpc, Finset.sum_singleton, Finset.prod_insert (by decide),
      Finset.prod_pair (by decide)]
    ring
  have hps : powerSumInElementary ℤ 3 2 = X 0 ^ 3 - 3 * X 0 * X 1 + 3 * X 2 := by
    apply powerSumInElementary_eq_of_aeval_esymm
    simp [he2, he3, esymm_one, psum, Fin.sum_univ_three]
    ring
  have hq (p q : Polynomial (MvPolynomial (Fin 6) ℤ)) (a d : MvPolynomial (Fin 6) ℤ)
      (e : p - Polynomial.C (p.eval d) = (Polynomial.X - Polynomial.C d) * q) :
      p.differenceQuotient a d = q.eval a := by
    rw [Polynomial.differenceQuotient, e,
      Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _)]
  have h3 (c e a d : MvPolynomial (Fin 6) ℤ) :
      (Polynomial.C c ^ 3 - 3 * Polynomial.C c * Polynomial.C e +
        3 * Polynomial.X).differenceQuotient a d = 3 := by
    rw [hq _ (Polynomial.C 3) a d, Polynomial.eval_C]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, map_sub, map_add, map_pow,
      map_mul, map_ofNat]
    ring
  have h2 (c e a d : MvPolynomial (Fin 6) ℤ) :
      (Polynomial.C c ^ 3 - 3 * Polynomial.C c * Polynomial.X +
        3 * Polynomial.C e).differenceQuotient a d = -3 * c := by
    rw [hq _ (Polynomial.C (-3 * c)) a d, Polynomial.eval_C]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, map_sub, map_add, map_pow,
      map_mul, map_neg, map_ofNat]
    ring
  have h1 (c e a d : MvPolynomial (Fin 6) ℤ) :
      (Polynomial.X ^ 3 - 3 * Polynomial.X * Polynomial.C c +
        3 * Polynomial.C e).differenceQuotient a d = a ^ 2 + a * d + d ^ 2 - 3 * c := by
    rw [hq _ (Polynomial.X ^ 2 + Polynomial.X * Polynomial.C d + Polynomial.C d ^ 2 -
      Polynomial.C (3 * c)) a d]
    · simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X]
    · simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, map_sub, map_add, map_pow,
        map_mul, map_ofNat]
      ring
  refine ⟨?_, ?_, ?_⟩
  · rw [KhovanovRozansky.powerSumQuotient, telescopingQuotient, hps]
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    simp [h3]
  · rw [KhovanovRozansky.powerSumQuotient, telescopingQuotient, hps]
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    simp only [Fin.isValue, Fin.reduceLT, Fin.reduceEq, ↓reduceIte, lt_self_iff_false]
    rw [h2]
    simp [KhovanovRozansky.blockEsymm, esymm_one, Fin.sum_univ_three]
  · rw [KhovanovRozansky.powerSumQuotient, telescopingQuotient, hps]
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    simp only [Fin.isValue, Fin.reduceLT, Fin.reduceEq, ↓reduceIte, lt_self_iff_false]
    rw [h1]
    simp [KhovanovRozansky.blockEsymm, esymm_one, he2, Fin.sum_univ_three]

end MatrixFactorizationSanity

namespace MatrixFactorizationSanity

/-- `1` is homogeneous of degree `0 = δ - 2` for `δ = 2`. -/
theorem one_mem_grading2 : (1 : MvPolynomial (Fin 2) ℚ) ∈ grading2 ((2 : ℤ) - 2) := by
  rw [sub_self]
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_one ℚ _)

/-- `x²` is homogeneous of degree `4 = 2 + δ` for `δ = 2`. -/
theorem X_zero_sq_mem_grading2 :
    (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) ∈ grading2 ((2 : ℤ) + 2) := by
  refine (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_
  convert (isWeightedHomogeneous_X ℚ (fun _ : Fin 2 => (2 : ℤ)) 0).pow 2 using 1
  norm_num

/-- The graded rank-one factorization `R --1--> R{2} --x²--> R` of `x²` over
`R = ℚ[x, y]` (`deg x = deg y = 2`, `δ = 2`): `1` has degree `0 = δ - 2` and `x²` has degree
`4 = 2 + δ`. -/
noncomputable def gradedUnitSq :
    GradedFactorization grading2 2 ((1 : MvPolynomial (Fin 2) ℚ) * X 0 ^ 2) :=
  GradedFactorization.rankOne (𝒜 := grading2) (δ := 2) (1 : MvPolynomial (Fin 2) ℚ) (X 0 ^ 2) 2
    one_mem_grading2 X_zero_sq_mem_grading2

/-- The graded tensor product of `{x, y}` (`R --x--> R --y--> R`) with `R --1--> R{2} --x²--> R`
over `R = ℚ[x, y]`, a graded factorization of `x y + x²`. With
`d = d_M ⊗ 1 + (-1)^{|m|} ⊗ d_N`: from `e₀ ⊗ e₀` to `e₁ ⊗ e₀` the entry is `x`; from `e₁ ⊗ e₀`
to `e₁ ⊗ e₁` it is `(-1) · 1 = -1`; from `e₀ ⊗ e₁` to `e₀ ⊗ e₀` it is `x²`; the vector
`e₁ ⊗ e₁` is even, of degree `0 + 2 = 2`. Every entry is homogeneous of the degree that the
structure asks: `-1` goes from degree `0` to degree `2` and has degree `0 = 0 - 2 + δ`. Without
the Koszul sign the second entry would be `1`; with degrees not added the last vector would have
degree `0`.
Catalogue: qt-con-the-matrix-factorization-cv-assigned-to-a-vertex-of-a-moy-gr. -/
theorem gradedKoszulXY_tensor_gradedUnitSq :
    (gradedKoszulXY.tensor gradedUnitSq).d
        (((1 : Fin 2), (0 : Fin 2)) : Fin 2 × Fin 2) (((0 : Fin 2), (0 : Fin 2)) : Fin 2 × Fin 2) =
        X 0 ∧
      (gradedKoszulXY.tensor gradedUnitSq).d
        (((1 : Fin 2), (1 : Fin 2)) : Fin 2 × Fin 2) (((1 : Fin 2), (0 : Fin 2)) : Fin 2 × Fin 2) =
        -1 ∧
      (gradedKoszulXY.tensor gradedUnitSq).d
        (((0 : Fin 2), (0 : Fin 2)) : Fin 2 × Fin 2) (((0 : Fin 2), (1 : Fin 2)) : Fin 2 × Fin 2) =
        X 0 ^ 2 ∧
      (gradedKoszulXY.tensor gradedUnitSq).deg (((1 : Fin 2), (1 : Fin 2)) : Fin 2 × Fin 2) = 2 ∧
      (gradedKoszulXY.tensor gradedUnitSq).parity (((1 : Fin 2), (1 : Fin 2)) : Fin 2 × Fin 2) =
        0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [gradedKoszulXY, gradedUnitSq, GradedFactorization.tensor, GradedFactorization.rankOne,
      FreeFactorization.tensor, FreeFactorization.rankOne, FreeFactorization.sign,
      Matrix.kroneckerMap_apply]
  · simp [gradedKoszulXY, gradedUnitSq, GradedFactorization.tensor, GradedFactorization.rankOne,
      FreeFactorization.tensor, FreeFactorization.rankOne, FreeFactorization.sign,
      Matrix.kroneckerMap_apply]
  · simp [gradedKoszulXY, gradedUnitSq, GradedFactorization.tensor, GradedFactorization.rankOne,
      FreeFactorization.tensor, FreeFactorization.rankOne, FreeFactorization.sign,
      Matrix.kroneckerMap_apply]
  · simp [gradedKoszulXY, gradedUnitSq, GradedFactorization.tensor, GradedFactorization.rankOne,
      FreeFactorization.tensor, FreeFactorization.rankOne]
  · rfl

section Potential

/-- The potential of a graded factorization of nonzero rank is homogeneous, of degree `2δ`. -/
theorem potential_mem {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
    {𝒜 : ℤ → σ} [SetLike.GradedMonoid 𝒜] {δ : ℤ} {w : R} (M : GradedFactorization 𝒜 δ w)
    [Nonempty M.ι] : w ∈ 𝒜 (2 * δ) := by
  obtain ⟨i⟩ := ‹Nonempty M.ι›
  have h : (M.d * M.d) i i = w := by
    rw [M.d_mul_d, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [← h, Matrix.mul_apply]
  refine sum_mem fun j _ => ?_
  have := SetLike.GradedMul.mul_mem (M.d_mem i j) (M.d_mem j i)
  convert this using 2
  ring

end Potential

section BaseChange

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {w w' : R}

/-- Base change along the identity changes nothing. -/
theorem map_ringHom_id (M : FreeFactorization R w) : M.map (RingHom.id R) = M := by
  obtain ⟨ι, p, deg, d, h₁, h₂⟩ := M
  simp [FreeFactorization.map]

/-- Two base changes one after the other are the base change along the composite. -/
theorem map_map (f : R →+* S) (g : S →+* T) (M : FreeFactorization R w) :
    (M.map f).map g = M.map (g.comp f) := rfl

/-- Viewing a factorization as one of the same potential changes nothing. -/
theorem congrPotential_rfl (M : FreeFactorization R w) : M.congrPotential rfl = M := rfl

/-- Two factorizations with the same basis, degrees and differential are equal. -/
theorem mk_congr {w : R} {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → ZMod 2} {g : ι → ℤ}
    {d d' : Matrix ι ι R} (h : d = d') (h₁ h₂ h₁' h₂') :
    (⟨ι, p, g, d, h₁, h₂⟩ : FreeFactorization R w) = ⟨ι, p, g, d', h₁', h₂'⟩ := by
  subst h
  rfl

/-- Base change commutes with tensor products. -/
theorem map_tensor (f : R →+* S) (M : FreeFactorization R w) (N : FreeFactorization R w') :
    (M.tensor N).map f = ((M.map f).tensor (N.map f)).congrPotential (map_add f w w').symm := by
  refine mk_congr (Matrix.ext fun x y => ?_) _ _ _ _
  show f (M.d x.1 y.1 * (1 : Matrix N.ι N.ι R) x.2 y.2 + M.sign x.1 y.1 * N.d x.2 y.2) =
    f (M.d x.1 y.1) * (1 : Matrix N.ι N.ι S) x.2 y.2 + (M.map f).sign x.1 y.1 * f (N.d x.2 y.2)
  have h : f (M.sign x.1 y.1) = (M.map f).sign x.1 y.1 := by
    show f ((Matrix.diagonal fun i => if M.parity i = 0 then (1 : R) else -1) x.1 y.1) =
      (Matrix.diagonal fun i => if M.parity i = 0 then (1 : S) else -1) x.1 y.1
    simp [Matrix.diagonal_apply, apply_ite f]
  rw [map_add, map_mul, map_mul, h]
  simp [Matrix.one_apply, apply_ite f]

/-- Base change takes `R --a--> R{k} --b--> R` to `S --f(a)--> S{k} --f(b)--> S`. -/
theorem map_rankOne (f : R →+* S) (a b : R) (k : ℤ) :
    (FreeFactorization.rankOne a b k).map f =
      (FreeFactorization.rankOne (f a) (f b) k).congrPotential (map_mul f a b).symm := by
  refine mk_congr (Matrix.ext fun x y => ?_) _ _ _ _
  fin_cases x <;> fin_cases y <;> simp [FreeFactorization.rankOne]

/-- Base change takes the Koszul factorization of two sequences to that of their images. -/
theorem map_koszul (f : R →+* S) (m : ℕ) (a b : Fin m → R) (k : Fin m → ℤ) :
    (FreeFactorization.koszul m a b k).map f =
      (FreeFactorization.koszul m (f ∘ a) (f ∘ b) k).congrPotential (by simp [map_sum]) := by
  induction m with
  | zero => exact mk_congr (Matrix.ext fun _ _ => map_zero f) _ _ _ _
  | succ m ih =>
    have h := map_tensor f (FreeFactorization.koszul m (Fin.init a) (Fin.init b) (Fin.init k))
      (FreeFactorization.rankOne (a (Fin.last m)) (b (Fin.last m)) (k (Fin.last m)))
    rw [ih, map_rankOne] at h
    exact congrArg (fun M => M.congrPotential
      (congrArg f (Fin.sum_univ_castSucc fun i => a i * b i).symm)) h

end BaseChange

section Examples

open MatrixFactorization.Models KhovanovRozansky

/-- An arc closed up is the circle: the cohomology of `closedArc n` is that of `ℂℙⁿ⁻¹`, with the
classes `xᵃ e₁` for `a < n` as a basis over `ℚ`, `e₁` being odd and of degree `1 - n`, so that `xᵃ e₁`
has degree `2a + 1 - n`. -/
theorem closedArc_cohomology (n : ℕ) :
    (∀ v : Fin 2 → MvPolynomial (Fin 1) ℚ, (closedArc n).d.mulVec v = 0 ↔ v 0 = 0) ∧
      (∀ p : MvPolynomial (Fin 1) ℚ, ∃! c : Fin n → ℚ, ∃ u,
        (closedArc n).d.mulVec u = ![0, p - ∑ a, C (c a) * X 0 ^ (a : ℕ)]) ∧
      (closedArc n).parity (1 : Fin 2) = 1 ∧ (closedArc n).deg (1 : Fin 2) = 1 - n := by
  refine ⟨fun v => ?_, fun p => ?_, rfl, rfl⟩
  · rw [closedArc_mulVec]
    constructor
    · intro h
      have hn : (C (n + 1 : ℚ) : MvPolynomial (Fin 1) ℚ) ≠ 0 := by
        rw [Ne, C_eq_zero]
        positivity
      have h1 : C (n + 1 : ℚ) * X 0 ^ n * v 0 = 0 := congrFun h (1 : Fin 2)
      exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hn (pow_ne_zero _ (X_ne_zero 0)))
    · intro h
      rw [h, mul_zero]
      funext i
      fin_cases i <;> rfl
  · have hc : ∀ (c : Fin n → ℚ) (b : ℕ), coeff (Finsupp.single 0 b)
        (∑ a, C (c a) * X 0 ^ (a : ℕ) : MvPolynomial (Fin 1) ℚ) =
        if h : b < n then c ⟨b, h⟩ else 0 := by
      intro c b
      simp only [coeff_sum, coeff_C_mul, coeff_X_pow, (Finsupp.single_injective _).eq_iff,
        mul_ite, mul_one, mul_zero]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨b, h⟩ (fun a _ ha => if_neg fun e => ha (Fin.ext e))
          fun h' => absurd (Finset.mem_univ _) h']
        exact if_pos rfl
      · exact Finset.sum_eq_zero fun a _ => if_neg fun e : (a : ℕ) = b => h (e ▸ a.2)
    refine ⟨fun a => coeff (Finsupp.single 0 (a : ℕ)) p,
      (exists_closedArc_mulVec_eq_iff n _).2 fun b hb => ?_, fun c h => funext fun a => ?_⟩
    · rw [coeff_sub, hc, dif_pos hb, sub_self]
    · have h1 := (exists_closedArc_mulVec_eq_iff n _).1 h a a.2
      rw [coeff_sub, hc, dif_pos a.2, sub_eq_zero] at h1
      exact h1.symm

/-- The factorization of a vertex at `n = 4` has a basis `1`, `e₁`, `e₂`, `e₁ e₂` of degrees `0`, `-3`,
`-1`, `-4`, with `e₁` and `e₂` odd. -/
theorem vertex_deg_parity : Function.Bijective Theta.vertexBasis ∧
    Theta.vertex.deg ∘ Theta.vertexBasis = ![0, -3, -1, -4] ∧
      Theta.vertex.parity ∘ Theta.vertexBasis = ![0, 1, 1, 0] :=
  ⟨(by decide : Function.Bijective
      (![(((), 0), 0), (((), 1), 0), (((), 0), 1), (((), 1), 1)] :
        Fin 4 → (Unit × Fin 2) × Fin 2)),
    funext fun i => by fin_cases i <;> rfl, funext fun i => by fin_cases i <;> rfl⟩

/-- The differential of the vertex, with `σₖ` for the difference of the `k`-th elementary symmetric
polynomials: it takes `1` to `g₁ e₁ + g₂ e₂`, `e₁` to `σ₁ - g₂ e₁ e₂`, `e₂` to `σ₂ + g₁ e₁ e₂` and
`e₁ e₂` to `σ₁ e₂ - σ₂ e₁`. -/
theorem vertex_d : Theta.vertex.d.submatrix Theta.vertexBasis Theta.vertexBasis =
    !![0, Theta.difference 0, Theta.difference 1, 0;
      Theta.quotient 0, 0, 0, -Theta.difference 1;
      Theta.quotient 1, 0, 0, Theta.difference 0;
      0, -Theta.quotient 1, Theta.quotient 0, 0] := by
  refine Matrix.ext fun i j => ?_
  change Theta.vertex.d
    ((![(((), 0), 0), (((), 1), 0), (((), 0), 1), (((), 1), 1)] :
      Fin 4 → (Unit × Fin 2) × Fin 2) i)
    ((![(((), 0), 0), (((), 1), 0), (((), 0), 1), (((), 1), 1)] :
      Fin 4 → (Unit × Fin 2) × Fin 2) j) = _
  fin_cases i <;> fin_cases j <;>
    simp [Theta.vertex, GradedFactorization.congrPotential, GradedFactorization.koszul,
      FreeFactorization.koszul, FreeFactorization.congrPotential, FreeFactorization.tensor,
      FreeFactorization.rankOne, FreeFactorization.sign, Matrix.kroneckerMap_apply, Fin.init]

/-- The homology of the theta graph with the labels `1`, `1`, `2` for `sl(4)` has dimension `12`, the
value of `[2] [4 choose 2]` at `q = 1`. -/
theorem theta_finrank (k k' : Fin 2 → ℤ) :
    Module.finrank ℚ (Theta.factorization k k').Cohomology = 12 :=
  Theta.finrank_cohomology k k'

end Examples

section Modules

variable {ι : Type} {n : ℕ} {w w' : MvPolynomial ι ℚ}

/-- Link. The homomorphisms of `GradedFactorization` are those of
`MatrixFactorization.GradedFactorization`. -/
theorem full_faithful_toModuleFunctor : (GradedFactorization.toModuleFunctor ι n w).Full ∧
    (GradedFactorization.toModuleFunctor ι n w).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- Link. The objects of `GradedFactorization` are those of
`MatrixFactorization.GradedFactorization` that have finite rank. -/
theorem essImage_toModuleFunctor (N : MatrixFactorization.GradedFactorization ι n w) :
    (GradedFactorization.toModuleFunctor ι n w).essImage N ↔
      Module.Finite (MvPolynomial ι ℚ) N.carrier := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    have h₁ : e.inv.1 ∘ₗ e.hom.1 = LinearMap.id := congrArg Subtype.val e.hom_inv_id
    have h₂ : e.hom.1 ∘ₗ e.inv.1 = LinearMap.id := congrArg Subtype.val e.inv_hom_id
    have : Finite ((GradedFactorization.toModuleFunctor ι n w).obj M).Gen :=
      inferInstanceAs (Finite M.ι)
    have hM := Module.Finite.of_basis ((GradedFactorization.toModuleFunctor ι n w).obj M).basis
    exact @Module.Finite.equiv _ _ _ _ _ _ _ _ hM (LinearEquiv.ofLinearMap e.hom.1 e.inv.1 h₂ h₁)
  · intro hN
    have : Finite N.Gen := Module.Finite.finite_basis N.basis
    exact GradedFactorization.exists_toModule_iso N

/-- Link. The tensor product of factorizations given by matrices is that of their module forms. -/
theorem nonempty_toModule_tensor_iso
    (M : GradedFactorization (weightedHomogeneousSubmodule ℚ fun _ : ι => (2 : ℤ)) (n + 1) w)
    (N : GradedFactorization (weightedHomogeneousSubmodule ℚ fun _ : ι => (2 : ℤ)) (n + 1) w') :
    Nonempty ((M.tensor N).toModule ≅ M.toModule.tensor N.toModule) :=
  ⟨GradedFactorization.toModuleTensorIso M N⟩

/-- Link. The module form of `R --a--> R{n + 1 - k} --b--> R`, for `a` of degree `k`, is
`MatrixFactorization.koszul`. -/
theorem toModule_rankOne_eq (a b : MvPolynomial ι ℚ) (k : ℤ)
    (ha : MatrixFactorization.HasDegree a k)
    (hb : MatrixFactorization.HasDegree b (2 * (n + 1) - k)) :
    (GradedFactorization.rankOne (𝒜 := weightedHomogeneousSubmodule ℚ fun _ : ι => (2 : ℤ))
      (δ := n + 1) a b (n + 1 - k) (by rwa [sub_sub_cancel])
      (by rwa [show (n + 1 - k + (n + 1) : ℤ) = 2 * (n + 1) - k by ring])).toModule =
        MatrixFactorization.koszul n a b k ha hb :=
  GradedFactorization.toModule_rankOne a b k ha hb

end Modules

section Fractions

open KhovanovRozansky

/-- Between distinct points of a domain the difference quotient is the fraction
`(p(a) - p(b)) / (a - b)`, taken in any field that contains the domain. -/
theorem algebraMap_differenceQuotient {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    [FaithfulSMul A K] (p : Polynomial A) {a b : A} (hab : a ≠ b) :
    algebraMap A K (p.differenceQuotient a b) =
      algebraMap A K (p.eval a - p.eval b) / algebraMap A K (a - b) := by
  rw [eq_div_iff, ← map_mul, mul_comm, Polynomial.sub_mul_differenceQuotient]
  exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A K)).2 (sub_ne_zero.2 hab)

/-- The polynomials `s₁ - s₄`, `s₂ - s₅` and `s₃ - s₆` are not zero. -/
theorem blockEsymm_ne (i : Fin 3) :
    blockEsymm ℚ (Fin.castAdd 3) i ≠ blockEsymm ℚ (Fin.natAdd 3) i := by
  intro h
  have h' := congrArg (aeval fun j : Fin 6 => if (j : ℕ) < 3 then (1 : ℚ) else 0) h
  have h0 : ∀ t ∈ Finset.powersetCard ((i : ℕ) + 1) (Finset.univ : Finset (Fin 3)),
      (0 : ℚ) ^ t.card = 0 := fun t ht => by simp [(Finset.mem_powersetCard.1 ht).2]
  simp only [blockEsymm, aeval_rename, esymm, map_sum, map_prod, aeval_X, Function.comp_apply,
    Fin.val_castAdd, Fin.is_lt, if_true, Fin.val_natAdd, Finset.prod_const_one] at h'
  simp only [not_lt.2 (Nat.le_add_right 3 _), if_false, Finset.prod_const,
    Finset.sum_eq_zero h0] at h'
  fin_cases i <;> simp at h'

variable {n : ℕ} {s t : Fin 3 → MvPolynomial (Fin 6) ℚ} {h : MvPolynomial (Fin 3) ℚ}

/-- The source's `v₁`, `v₂`, `v₃` as difference quotients. With `s = (s₁, s₂, s₃)` and
`t = (s₄, s₅, s₆)`, each `vᵢ` is the difference quotient of `h` in one variable: `v₁` is that of
`y ↦ h(y, s₂, s₃)` between `s₁` and `s₄`, `v₂` that of `y ↦ h(s₄, y, s₃)` between `s₂` and `s₅`, and
`v₃` that of `y ↦ h(s₄, s₅, y)` between `s₃` and `s₆`. -/
theorem powerSumQuotient_eq_differenceQuotient (hs : s = blockEsymm ℚ (Fin.castAdd 3))
    (ht : t = blockEsymm ℚ (Fin.natAdd 3)) (hh : h = powerSumInElementary ℚ 3 n) :
    powerSumQuotient ℚ n 0 = (aeval ![Polynomial.X, Polynomial.C (s 1), Polynomial.C (s 2)]
        h).differenceQuotient (s 0) (t 0) ∧
      powerSumQuotient ℚ n 1 = (aeval ![Polynomial.C (t 0), Polynomial.X, Polynomial.C (s 2)]
        h).differenceQuotient (s 1) (t 1) ∧
      powerSumQuotient ℚ n 2 = (aeval ![Polynomial.C (t 0), Polynomial.C (t 1), Polynomial.X]
        h).differenceQuotient (s 2) (t 2) := by
  subst hs ht hh
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [powerSumQuotient, telescopingQuotient]
    congr 3
    funext j
    fin_cases j <;> rfl

/-- The fraction `(h(f₀, f₁, f₂) - h(g₀, g₁, g₂)) / (fᵢ - gᵢ)` of polynomials in `x₁, …, x₆` over
`ℚ`, in the field `K`. -/
noncomputable def fraction (K : Type*) [Field K] [Algebra (MvPolynomial (Fin 6) ℚ) K]
    (h : MvPolynomial (Fin 3) ℚ) (f g : Fin 3 → MvPolynomial (Fin 6) ℚ) (i : Fin 3) : K :=
  algebraMap _ K (aeval f h - aeval g h) / algebraMap _ K (f i - g i)

/-- The source's `v₁`, `v₂`, `v₃` as fractions. In the field of rational functions in `x₁, …, x₆`
over `ℚ` the three difference quotients are the printed fractions
`v₁ = (h(s₁, s₂, s₃) - h(s₄, s₂, s₃)) / (s₁ - s₄)`,
`v₂ = (h(s₄, s₂, s₃) - h(s₄, s₅, s₃)) / (s₂ - s₅)` and
`v₃ = (h(s₄, s₅, s₃) - h(s₄, s₅, s₆)) / (s₃ - s₆)`. -/
theorem algebraMap_powerSumQuotient {K : Type*} [Field K] [Algebra (MvPolynomial (Fin 6) ℚ) K]
    [IsFractionRing (MvPolynomial (Fin 6) ℚ) K] (hs : s = blockEsymm ℚ (Fin.castAdd 3))
    (ht : t = blockEsymm ℚ (Fin.natAdd 3)) (hh : h = powerSumInElementary ℚ 3 n) :
    algebraMap _ K (powerSumQuotient ℚ n 0) =
        fraction K h ![s 0, s 1, s 2] ![t 0, s 1, s 2] 0 ∧
      algebraMap _ K (powerSumQuotient ℚ n 1) =
        fraction K h ![t 0, s 1, s 2] ![t 0, t 1, s 2] 1 ∧
      algebraMap _ K (powerSumQuotient ℚ n 2) =
        fraction K h ![t 0, t 1, s 2] ![t 0, t 1, t 2] 2 := by
  have hne : ∀ i, s i ≠ t i := fun i => by subst hs ht; exact blockEsymm_ne i
  have hev (g : Fin 3 → Polynomial (MvPolynomial (Fin 6) ℚ)) (y : MvPolynomial (Fin 6) ℚ) :
      (aeval g h).eval y = aeval (fun l => (g l).eval y) h := by
    simpa using comp_aeval_apply (f := g) ((Polynomial.aeval y).restrictScalars ℚ) h
  have hvec {a b c : Polynomial (MvPolynomial (Fin 6) ℚ)} (y : MvPolynomial (Fin 6) ℚ) :
      (fun l => (![a, b, c] l).eval y) = ![a.eval y, b.eval y, c.eval y] := by
    funext l; fin_cases l <;> rfl
  obtain ⟨h1, h2, h3⟩ := powerSumQuotient_eq_differenceQuotient hs ht hh
  have : FaithfulSMul (MvPolynomial (Fin 6) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsFractionRing.injective _ _)
  rw [h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [algebraMap_differenceQuotient _ (hne _), hev, hev, hvec, hvec]
    simp only [Polynomial.eval_X, Polynomial.eval_C]
    rfl

end Fractions

end MatrixFactorizationSanity
