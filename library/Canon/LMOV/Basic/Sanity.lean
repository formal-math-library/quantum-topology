/-
Tests of the free energy, the BPS functions and the BPS numbers.
-/
import Canon.Homfly.Coloured.Sanity
import Canon.LMOV.Basic
import Canon.Lemmas.LMOV.Congruence.Characteristic
import Canon.Lemmas.LMOV.Cumulant.LogSeries
import Canon.Lemmas.LMOV.Families
import Canon.Lemmas.LMOV.GenusSeries
import Canon.Lemmas.LMOV.SquareRootSeries
import Canon.SymmetricFunction.Character.Sanity
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Tests of the functions of Labastida, Mariño, Ooguri and Vafa

* a family has functions of the free energy exactly when its value at the empty tuple is `1`,
  and then only one; the trivial family has the zero functions;
* the functions in degree one and two, with the term from the squares of the variables, and for
  two components;
* the function of one box on every component as the connected part, and the vanishing for
  disjoint unions;
* the coefficients `M_(AB)` up to two boxes, and `0` for different sizes;
* every family has exactly one family of BPS functions, given by the inversion formula through
  characters, with its values up to two boxes and for two components, and additive in `f`;
* the BPS numbers are unique, are not always there, and for the unknot coloured by the box are
  `-1` and `1` at `Q = 1/2` and `Q = -1/2`;
* finitely many BPS numbers give the function as a finite sum, and `1 / (z² (1 - z²))` has one in
  every genus;
* the BPS numbers of `(q + q⁻¹) / z²` are the coefficients of `√(4 + z²)`, starting with `2`.
-/

noncomputable section

namespace LMOV.Sanity

open Finset MvPolynomial Homfly SymmetricFunction YoungDiagram
open scoped Manifold

/-- The box. -/
def box : YoungDiagram := ofRowLens [1] (by decide)

/-- The row of two boxes. -/
def row : YoungDiagram := ofRowLens [2] (by decide)

/-- The column of two boxes. -/
def col : YoungDiagram := ofRowLens [1, 1] (by decide)

/-- The box is not empty. -/
theorem box_ne_bot : box ≠ ⊥ := fun e => absurd (congrArg YoungDiagram.card e) (by decide)

/-- The row of two boxes is not empty. -/
theorem row_ne_bot : row ≠ ⊥ := fun e => absurd (congrArg YoungDiagram.card e) (by decide)

/-- The column of two boxes is not empty. -/
theorem col_ne_bot : col ≠ ⊥ := fun e => absurd (congrArg YoungDiagram.card e) (by decide)

/-- The row and the column differ. -/
theorem row_ne_col : row ≠ col := fun e => absurd (congrArg YoungDiagram.cells e) (by decide)

/-- The difference `q⁻ⁿ - qⁿ`. -/
def qDiff (n : ℕ) : AQField :=
  ((AQField.q ^ n)⁻¹ : AQFieldˣ) - (AQField.q : AQField) ^ n

/-- The only diagram of one cell. -/
theorem diagramsOfSize_one : diagramsOfSize 1 = {box} := by
  refine Finset.ext fun A => ⟨fun h => Finset.mem_singleton.2 ?_, fun h => ?_⟩
  · rw [mem_diagramsOfSize] at h
    obtain ⟨⟨i, j⟩, hc⟩ := Finset.card_eq_one.1 (show A.cells.card = 1 from h)
    have h0 : (0, 0) ∈ A :=
      A.up_left_mem (Nat.zero_le i) (Nat.zero_le j) ((A.mem_cells _).1 (by rw [hc]; simp))
    rw [← YoungDiagram.mem_cells, hc, Finset.mem_singleton, Prod.ext_iff] at h0
    obtain ⟨rfl, rfl⟩ := h0
    exact YoungDiagram.ext (hc.trans (by decide))
  · rw [Finset.mem_singleton.1 h, mem_diagramsOfSize]
    decide

open scoped Classical in
/-- The diagrams of two cells. -/
theorem diagramsOfSize_two : diagramsOfSize 2 = {row, col} := by
  refine Finset.ext fun A => ⟨fun h => ?_, fun h => ?_⟩
  · rw [mem_diagramsOfSize] at h
    have hcard : A.cells.card = 2 := h
    have h00 : (0, 0) ∈ A := by
      obtain ⟨⟨i, j⟩, hc⟩ := Finset.card_pos.1 (show 0 < A.cells.card by omega)
      exact A.up_left_mem (Nat.zero_le i) (Nat.zero_le j) ((A.mem_cells _).1 hc)
    obtain ⟨⟨i, j⟩, hc, hne⟩ := Finset.exists_mem_ne (show 1 < A.cells.card by omega) (0, 0)
    have hc' := (A.mem_cells _).1 hc
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hj : 0 < j := Nat.pos_of_ne_zero fun e => hne (by rw [e])
      have h01 : (0, 1) ∈ A := A.up_left_mem le_rfl hj hc'
      refine Finset.mem_insert.2 (Or.inl (YoungDiagram.ext ?_))
      refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
      · have hx' : x ∈ ({(0, 0), (0, 1)} : Finset (ℕ × ℕ)) := by
          rwa [show row.cells = {(0, 0), (0, 1)} by decide] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact (A.mem_cells _).2 h00
        · exact (A.mem_cells _).2 h01
      · rw [hcard]
        decide
    · have h10 : (1, 0) ∈ A := A.up_left_mem hi (Nat.zero_le j) hc'
      refine Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (YoungDiagram.ext ?_)))
      refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
      · have hx' : x ∈ ({(0, 0), (1, 0)} : Finset (ℕ × ℕ)) := by
          rwa [show col.cells = {(0, 0), (1, 0)} by decide] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact (A.mem_cells _).2 h00
        · exact (A.mem_cells _).2 h10
      · rw [hcard]
        decide
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rw [mem_diagramsOfSize]
    rcases h with rfl | rfl <;> decide

open scoped Classical in
/-- The tuples with one member. -/
theorem tuplesOfSize_one (N : Fin 1 → ℕ) :
    tuplesOfSize N = (diagramsOfSize (N 0)).image fun A _ => A := by
  ext A
  simp only [mem_tuplesOfSize, Finset.mem_image, mem_diagramsOfSize]
  refine ⟨fun h => ⟨A 0, h 0, funext fun i => by rw [Fin.fin_one_eq_zero i]⟩, ?_⟩
  rintro ⟨B, hB, rfl⟩ i
  rwa [Fin.fin_one_eq_zero i]

/-- The coefficient of a monomial in `s_A` for one family. -/
theorem tupleCoeff_one (A : Fin 1 → YoungDiagram) (n : Fin 1 × ℕ →₀ ℕ) :
    tupleCoeff A n = schurCoeff (A 0) (n.curry 0) :=
  Fin.prod_univ_one _

/-- The exponential in the degrees below three. -/
theorem exp_subst_apply {k : ℕ} {G : MvPowerSeries (Fin k × ℕ) AQField}
    (hG : MvPowerSeries.constantCoeff G = 0) {n : Fin k × ℕ →₀ ℕ} (hn : n.degree < 3)
    (hn0 : n ≠ 0) :
    (PowerSeries.exp AQField).subst G n = G n + (2 : AQField)⁻¹ * (G * G) n := by
  classical
  have h := QuiverSeries.subst_sub_sum_mem_tail hG (PowerSeries.exp AQField) 3 n hn
  rw [map_sub, sub_eq_zero] at h
  change _ = MvPowerSeries.coeff n _ at h
  have h' : (PowerSeries.exp AQField).subst G n = _ := h
  rw [h']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, pow_zero, pow_one,
    sq, mul_one, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C_mul, if_neg hn0,
    PowerSeries.coeff_exp]
  simp [MvPowerSeries.coeff_apply]

/-- A family has functions of the free energy exactly when its value at the empty tuple is `1`,
and then exactly one family of them. -/
theorem exists_isFreeEnergyFamily_iff {k : ℕ} (W : (Fin k → YoungDiagram) → AQField) :
    ((∃ f, IsFreeEnergyFamily W f) ↔ W (fun _ => ⊥) = 1) ∧
      ∀ f f', IsFreeEnergyFamily W f → IsFreeEnergyFamily W f' → f = f' := by
  have h1 : ∀ f, IsFreeEnergyFamily W f → W (fun _ => ⊥) = 1 := fun f hf => by
    rw [← constantCoeff_partitionFunction W, hf.2,
      QuiverSeries.constantCoeff_exp_subst (constantCoeff_plethysticSum hf.1)]
  exact ⟨⟨fun ⟨f, hf⟩ => h1 f hf, fun h => (existsUnique_isFreeEnergyFamily h).exists⟩,
    fun f f' hf hf' => (existsUnique_isFreeEnergyFamily (h1 f hf)).unique hf hf'⟩

/-- The zero family has no functions of the free energy. -/
theorem not_isFreeEnergyFamily_zero (f : (Fin 1 → YoungDiagram) → AQField) :
    ¬ IsFreeEnergyFamily (fun _ => 0) f :=
  fun h => zero_ne_one ((exists_isFreeEnergyFamily_iff _).1.1 ⟨f, h⟩)

/-- The family `1` at the empty tuple and `0` elsewhere has the zero functions. -/
theorem isFreeEnergyFamily_trivial {k : ℕ} [DecidableEq (Fin k → YoungDiagram)] :
    IsFreeEnergyFamily (fun A : Fin k → YoungDiagram => if A = fun _ => ⊥ then 1 else 0)
      (fun _ => 0) := by
  classical
  set W : (Fin k → YoungDiagram) → AQField := fun A => if A = fun _ => ⊥ then 1 else 0 with hW
  refine ⟨rfl, ?_⟩
  have hZ : partitionFunction W = 1 := by
    ext n
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_apply, partitionFunction_apply]
    split_ifs with h
    · subst h
      rw [familyDegree_zero, tuplesOfSize_zero, Finset.sum_singleton, tupleCoeff_bot_zero,
        map_one, mul_one, hW]
      simp
    · refine Finset.sum_eq_zero fun A hA => ?_
      rw [mem_tuplesOfSize] at hA
      by_cases hA0 : A = fun _ => ⊥
      · subst hA0
        rw [tupleCoeff, show ∏ i, schurCoeff ⊥ (n.curry i) = 0 from ?_, map_zero, mul_zero]
        obtain ⟨⟨i, m⟩, him⟩ : ∃ p, n p ≠ 0 := by
          by_contra hall
          push Not at hall
          exact h (Finsupp.ext hall)
        refine Finset.prod_eq_zero (Finset.mem_univ i) (by_contra fun hne => him ?_)
        have hw := weight_eq_card_of_coeff_ne_zero hne
        rw [card_eq_zero_iff.2 rfl, Finsupp.weight_apply, Finsupp.sum,
          Finset.sum_eq_zero_iff] at hw
        by_contra hm
        have := hw m (Finsupp.mem_support_iff.2 (by simpa [Finsupp.curry_apply] using hm))
        simp [partWeight, Finsupp.curry_apply] at this
        exact hm this
      · simp [hW, hA0]
  have hF : plethysticSum (fun _ : Fin k → YoungDiagram => (0 : AQField)) = 0 := funext fun n => by
    rw [plethysticSum_apply rfl]
    simp [plethysticRest]
    rfl
  rw [hZ, hF]
  obtain ⟨G, hG, h1⟩ := QuiverSeries.exists_exp_subst_eq
    (F := (1 : MvPowerSeries (Fin k × ℕ) AQField)) (map_one _)
  have hlog := QuiverSeries.logDeriv_exp_subst hG
  rw [h1, QuiverSeries.logDeriv_one] at hlog
  have hG0 : G = 0 := by
    rw [QuiverSeries.eq_C_of_euler_eq_zero hlog.symm, hG, map_zero]
  rw [← h1, hG0]

/-- The monomial `p₁`. -/
def pOne : Fin 1 × ℕ →₀ ℕ := Finsupp.single (0, 0) 1

/-- The monomial `p₂`. -/
def pTwo : Fin 1 × ℕ →₀ ℕ := Finsupp.single (0, 1) 1

/-- The monomial `p₁²`. -/
def pOneSq : Fin 1 × ℕ →₀ ℕ := Finsupp.single (0, 0) 2

/-- The degrees of a power of a variable. -/
theorem familyDegree_single {k : ℕ} (i j : Fin k) (m e : ℕ) :
    familyDegree (Finsupp.single (i, m) e) j = if i = j then e * (m + 1) else 0 := by
  rw [familyDegree, Finsupp.curry_single, Finsupp.single_apply]
  split_ifs with h
  · simp [Finsupp.weight_apply, partWeight]
  · simp

/-- The sum over the tuples of one diagram. -/
theorem sum_tuples_one (n : Fin 1 × ℕ →₀ ℕ) (F : (Fin 1 → YoungDiagram) → AQField) :
    ∑ A ∈ tuplesOfSize (familyDegree n), F A =
      ∑ B ∈ diagramsOfSize (familyDegree n 0), F fun _ => B := by
  classical
  rw [tuplesOfSize_one, Finset.sum_image]
  intro A _ B _ h
  exact congrFun h 0

/-- The coefficients of the Schur functions of at most two boxes. -/
theorem schurCoeff_values :
    schurCoeff box (Finsupp.single 0 1) = 1 ∧ schurCoeff row (Finsupp.single 0 2) = 1 / 2 ∧
      schurCoeff row (Finsupp.single 1 1) = 1 / 2 ∧ schurCoeff col (Finsupp.single 0 2) = 1 / 2 ∧
      schurCoeff col (Finsupp.single 1 1) = -(1 / 2) ∧ schurCoeff box (Finsupp.single 1 1) = 0 := by
  obtain ⟨e1, e2, e11, -⟩ := CharacterSanity.powerSumExpansion_values
  have ha : Finsupp.single 0 2 ≠ Finsupp.single (1 : ℕ) 1 := by
    rw [Ne, Finsupp.single_eq_single_iff]
    omega
  have hb : Finsupp.single 0 1 ≠ Finsupp.single (1 : ℕ) 1 := by
    rw [Ne, Finsupp.single_eq_single_iff]
    omega
  simp only [schurCoeff, box, row, col, e1, e2, e11, coeff_add, coeff_sub, coeff_C_mul,
    X_pow_eq_monomial]
  simp only [X, coeff_monomial]
  simp [ha, ha.symm, hb]

/-- In degree one, `f = W`; in degree two the squares of the variables give the term
`ψ₂ f = f(q², t²)` and the exponential the square. -/
theorem isFreeEnergyFamily_low_degree {W f : (Fin 1 → YoungDiagram) → AQField}
    (h : IsFreeEnergyFamily W f) :
    f (fun _ => box) = W (fun _ => box) ∧
      W (fun _ => row) - W (fun _ => col) =
        f (fun _ => row) - f (fun _ => col) + AQField.adams 2 (f fun _ => box) ∧
      W (fun _ => row) + W (fun _ => col) =
        f (fun _ => row) + f (fun _ => col) + f (fun _ => box) ^ 2 := by
  classical
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := schurCoeff_values
  set G := plethysticSum f with hG
  have hG0 : MvPowerSeries.constantCoeff G = 0 := constantCoeff_plethysticSum h.1
  have hGz : G 0 = 0 := hG0
  have hrc : row ≠ col := row_ne_col
  have key : ∀ n : Fin 1 × ℕ →₀ ℕ, n.degree < 3 → n ≠ 0 →
      partitionFunction W n = G n + (2 : AQField)⁻¹ * (G * G) n := fun n hn hn0 => by
    rw [h.2, exp_subst_apply hG0 hn hn0]
  have hsingle : ∀ (m e : ℕ) (g : (Fin 1 → YoungDiagram) → AQField),
      ∑ A ∈ tuplesOfSize (familyDegree (Finsupp.single ((0 : Fin 1), m) e)),
          g A * algebraMap ℚ AQField (tupleCoeff A (Finsupp.single (0, m) e)) =
        ∑ B ∈ diagramsOfSize (e * (m + 1)),
          g (fun _ => B) * algebraMap ℚ AQField (schurCoeff B (Finsupp.single m e)) := by
    intro m e g
    rw [sum_tuples_one, familyDegree_single, if_pos rfl]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [tupleCoeff_one, Finsupp.curry_single, Finsupp.single_eq_same]
  have hrest : ∀ (m e : ℕ), plethysticRest f (Finsupp.single ((0 : Fin 1), m) e) =
      ∑ d ∈ Finset.Icc 2 (e * (m + 1)), ∑ A ∈ tuplesOfSize (fun _ : Fin 1 => e * (m + 1) / d),
        (d : AQField)⁻¹ * AQField.adams d (f A) *
          (schurProduct d A).coeff (Finsupp.single (0, m) e) := fun m e => by
    have hd : familyDegree (Finsupp.single ((0 : Fin 1), m) e) = fun _ => e * (m + 1) :=
      funext fun i => by rw [familyDegree_single, if_pos (Subsingleton.elim _ _)]
    simp [plethysticRest, hd]
  have hsp : schurProduct 2 (fun _ : Fin 1 => box) =
      (MvPolynomial.X (0, 1) : MvPolynomial (Fin 1 × ℕ) AQField) := by
    rw [schurProduct, Fin.prod_univ_one, specializePowerSum_eq_aeval, box,
      CharacterSanity.powerSumExpansion_values.1, aeval_X]
  have hG1 : G pOne = f fun _ => box := by
    rw [hG, plethysticSum_apply h.1, pOne, hsingle, hrest, diagramsOfSize_one]
    simp [s1]
  have hG2 : G pTwo = (2 : AQField)⁻¹ * (f (fun _ => row) - f (fun _ => col)) +
      (2 : AQField)⁻¹ * AQField.adams 2 (f fun _ => box) := by
    rw [hG, plethysticSum_apply h.1, pTwo, hsingle, hrest, show 1 * (1 + 1) = 2 from rfl,
      diagramsOfSize_two, Finset.sum_pair hrc, Finset.Icc_self, Finset.sum_singleton,
      tuplesOfSize_one, diagramsOfSize_one, Finset.image_singleton, Finset.sum_singleton, hsp,
      MvPolynomial.coeff_X, s3, s5]
    simp
    ring
  have hG11 : G pOneSq = (2 : AQField)⁻¹ * (f (fun _ => row) + f (fun _ => col)) := by
    have hne : (Finsupp.single ((0 : Fin 1), 1) 1 : Fin 1 × ℕ →₀ ℕ) ≠
        Finsupp.single (0, 0) 2 := by
      rw [Ne, Finsupp.single_eq_single_iff]
      simp
    rw [hG, plethysticSum_apply h.1, pOneSq, hsingle, hrest, show 2 * (0 + 1) = 2 from rfl,
      diagramsOfSize_two, Finset.sum_pair hrc, Finset.Icc_self, Finset.sum_singleton,
      tuplesOfSize_one, diagramsOfSize_one, Finset.image_singleton, Finset.sum_singleton, hsp,
      MvPolynomial.X, MvPolynomial.coeff_monomial, if_neg hne, s2, s4]
    simp
    ring
  have hsq : ∀ (p : Fin 1 × ℕ) (e : ℕ), (G * G) (Finsupp.single p e) =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal e, G (Finsupp.single p a.1) * G (Finsupp.single p a.2) := by
    intro p e
    change MvPowerSeries.coeff (Finsupp.single p e) (G * G) = _
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    rfl
  have e1 := key pOne (by simp [pOne]) (by simp [pOne])
  have e2 := key pTwo (by simp [pTwo]) (by simp [pTwo])
  have e11 := key pOneSq (by simp [pOneSq]) (by simp [pOneSq])
  rw [hG1, pOne, hsq, partitionFunction_apply, hsingle, diagramsOfSize_one] at e1
  rw [hG2, pTwo, hsq, partitionFunction_apply, hsingle, show 1 * (1 + 1) = 2 from rfl,
    diagramsOfSize_two, Finset.sum_pair hrc, s3, s5] at e2
  rw [hG11, pOneSq, hsq, partitionFunction_apply, hsingle, show 2 * (0 + 1) = 2 from rfl,
    diagramsOfSize_two, Finset.sum_pair hrc, s2, s4] at e11
  simp [Finset.Nat.sum_antidiagonal_succ, hGz, s1] at e1 e2 e11
  rw [show G (Finsupp.single (0, 0) 1) = f (fun _ => box) from hG1] at e11
  refine ⟨e1.symm, ?_, ?_⟩
  · linear_combination (norm := (field_simp; ring)) 2 * e2
  · linear_combination (norm := (field_simp; ring)) 2 * e11

/-- The family with the value `a` at one box and `0` elsewhere. -/
def aBox (A : Fin 1 → YoungDiagram) : AQField :=
  if (A 0).cells = box.cells then (AQField.a : AQField) else 0

/-- The `d`-th powers of the variables bring `a (d)` with the factor `1 / d` to the monomial
`p_d`. -/
theorem plethysticSum_aBox_single {d : ℕ} (hd : 0 < d) :
    plethysticSum aBox (Finsupp.single (0, d - 1) 1) =
      (d : AQField)⁻¹ * AQField.adams d (AQField.a : AQField) := by
  classical
  have h0 : ∀ A : Fin 1 → YoungDiagram, A ≠ (fun _ => box) → aBox A = 0 := fun A hA =>
    if_neg fun e => hA (funext fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact YoungDiagram.ext e)
  have hsp : ∀ d, schurProduct d (fun _ : Fin 1 => box) =
      (MvPolynomial.X (0, d - 1) : MvPolynomial (Fin 1 × ℕ) AQField) := fun d => by
    rw [schurProduct, Fin.prod_univ_one, specializePowerSum_eq_aeval, box,
      CharacterSanity.powerSumExpansion_values.1, aeval_X, zero_add, mul_one]
  rw [plethysticSum, finsum_eq_single _ d]
  · rw [finsum_eq_single _ (fun _ => box) fun A hA => by simp [h0 A hA]]
    simp [aBox, hsp, hd.ne']
  · intro c hc
    rw [finsum_eq_single _ (fun _ => box) fun A hA => by simp [h0 A hA]]
    rcases c with _ | c
    · simp
    · have hne : (Finsupp.single ((0 : Fin 1), c) 1 : Fin 1 × ℕ →₀ ℕ) ≠
          Finsupp.single (0, d - 1) 1 := by
        rw [Ne, Finsupp.single_eq_single_iff]
        simp only [Prod.mk.injEq]
        omega
      simp [hsp, MvPolynomial.X, MvPolynomial.coeff_monomial, hne]

/-- The squares of the variables bring `a (2)` with the factor one half to the monomial `p₂`. -/
theorem plethysticSum_aBox :
    plethysticSum aBox pTwo = (2 : AQField)⁻¹ * AQField.adams 2 (AQField.a : AQField) := by
  exact_mod_cast plethysticSum_aBox_single two_pos

/-- Some family has the functions `aBox`; at `p₂` its generating series has `a (2) / 2`, the term
from the squares of the variables, the square of the series not reaching there. -/
theorem isFreeEnergyFamily_aBox :
    ∃ W : (Fin 1 → YoungDiagram) → AQField, IsFreeEnergyFamily W aBox ∧
      partitionFunction W pTwo = (2 : AQField)⁻¹ * AQField.adams 2 (AQField.a : AQField) := by
  classical
  have h0 : aBox (fun _ => ⊥) = 0 :=
    if_neg fun e => box_ne_bot (YoungDiagram.ext e).symm
  set G := plethysticSum aBox with hG
  set Z := (PowerSeries.exp AQField).subst G with hZ
  set W : (Fin 1 → YoungDiagram) → AQField := fun A =>
    ∑ n ∈ monomialsOfSize (fun i => (A i).card), algebraMap ℚ AQField (tupleExpansion n A) * Z n
  have hW : partitionFunction W = Z := funext fun m => by
    rw [partitionFunction_apply]
    calc ∑ A ∈ tuplesOfSize (familyDegree m), W A * algebraMap ℚ AQField (tupleCoeff A m)
        = ∑ A ∈ tuplesOfSize (familyDegree m), ∑ n ∈ monomialsOfSize (familyDegree m),
            algebraMap ℚ AQField (tupleExpansion n A * tupleCoeff A m) * Z n :=
          Finset.sum_congr rfl fun A hA => by
            simp only [W]
            rw [funext (mem_tuplesOfSize.1 hA), Finset.sum_mul]
            exact Finset.sum_congr rfl fun n _ => by rw [map_mul]; ring
      _ = Z m := by
        rw [Finset.sum_comm, Finset.sum_eq_single m]
        · rw [← Finset.sum_mul, ← map_sum, sum_expansion_mul_schurCoeff, if_pos rfl, map_one,
            one_mul]
        · intro n hn hnm
          rw [mem_monomialsOfSize] at hn
          rw [← Finset.sum_mul, ← map_sum, ← hn, sum_expansion_mul_schurCoeff, if_neg hnm,
            map_zero, zero_mul]
        · exact fun hm => absurd (mem_monomialsOfSize.2 rfl) hm
  refine ⟨W, ⟨h0, hW⟩, ?_⟩
  have hG0 : MvPowerSeries.constantCoeff G = 0 := constantCoeff_plethysticSum h0
  have hGz : G 0 = 0 := hG0
  have hsq : (G * G) pTwo = 0 := by
    change MvPowerSeries.coeff pTwo (G * G) = _
    rw [MvPowerSeries.coeff_mul, pTwo, Finsupp.antidiagonal_single, Finset.sum_map]
    simp [Finset.Nat.sum_antidiagonal_succ, MvPowerSeries.coeff_apply, hGz]
  rw [hW, hZ, exp_subst_apply hG0 (by simp [pTwo]) (by simp [pTwo]), hsq, mul_zero, add_zero, hG,
    plethysticSum_aBox]

/-- A box at the components in a set and no box elsewhere. -/
def boxesOn {k : ℕ} (S : Finset (Fin k)) (i : Fin k) : YoungDiagram :=
  if i ∈ S then box else ⊥

/-- The exponents of one first power sum for each component in a set. -/
theorem curry_exponentOf {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    (Cumulant.exponentOf (fun j => (j, 0)) S).curry i =
      if i ∈ S then Finsupp.single 0 1 else 0 := by
  classical
  ext m
  rw [Finsupp.curry_apply, Cumulant.exponentOf, Finsupp.finsetSum_apply]
  by_cases hm : m = 0
  · subst hm
    simp only [Finsupp.single_apply, Prod.mk.injEq, and_true, Finset.sum_ite_eq']
    split_ifs <;> simp
  · rw [Finset.sum_eq_zero fun j _ => by simp [Ne.symm hm]]
    split_ifs <;> simp [Ne.symm hm]

/-- The function of one box on every component, `f_(□,…,□) = F_(□,…,□)`, is the connected part:
the alternating sum over the partitions of the components of the products of the invariants of
the sublinks, one box on each. -/
theorem isFreeEnergyFamily_boxes {k : ℕ} [NeZero k] {W f : (Fin k → YoungDiagram) → AQField}
    (h : IsFreeEnergyFamily W f) :
    f (fun _ => box) = ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
      (-1) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : AQField) *
        ∏ B ∈ P.parts, W fun i => if i ∈ B then box else ⊥ := by
  classical
  set G := plethysticSum f with hG
  set v : Fin k → Fin k × ℕ := fun j => (j, 0) with hv
  have hcard : ∀ (S : Finset (Fin k)) i, (boxesOn S i).card = if i ∈ S then 1 else 0 := fun S i => by
    rw [boxesOn]
    split_ifs
    · decide
    · exact card_eq_zero_iff.2 rfl
  have hdeg : ∀ S, familyDegree (Cumulant.exponentOf v S) = fun i => (boxesOn S i).card :=
    fun S => funext fun i => by
      rw [familyDegree, curry_exponentOf, hcard]
      split_ifs <;> simp [Finsupp.weight_apply, partWeight]
  have htuples : ∀ S : Finset (Fin k), tuplesOfSize (fun i => (boxesOn S i).card) = {boxesOn S} :=
    fun S => Finset.eq_singleton_iff_unique_mem.2 ⟨mem_tuplesOfSize.2 fun _ => rfl, fun A hA =>
      funext fun i => by
        have hi := (mem_tuplesOfSize.1 hA i).trans (hcard S i)
        rw [boxesOn]
        split_ifs at hi ⊢
        · simpa [diagramsOfSize_one] using mem_diagramsOfSize.2 hi
        · exact card_eq_zero_iff.1 hi⟩
  have hcoeff : ∀ S, tupleCoeff (boxesOn S) (Cumulant.exponentOf v S) = 1 := fun S => by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [curry_exponentOf, boxesOn]
    split_ifs
    · exact schurCoeff_values.1
    · rw [schurCoeff, powerSumExpansion, SymmetricFunction.Sanity.schur_bot, map_one]
      simp
  have hle : ∀ S p, Cumulant.exponentOf v S p ≤ 1 := fun S p => by
    obtain ⟨j, m⟩ := p
    have := DFunLike.congr_fun (curry_exponentOf S j) m
    rw [Finsupp.curry_apply] at this
    rw [hv, this]
    split_ifs
    · rw [Finsupp.single_apply]; split_ifs <;> simp
    · simp
  have hmoment : ∀ S (F : MvPowerSeries (Fin k × ℕ) AQField),
      Cumulant.moment v S F = F (Cumulant.exponentOf v S) := fun S F => by
    rw [Cumulant.moment_apply, MvPowerSeries.coeff_apply, Finsupp.prod,
      Finset.prod_eq_one fun p _ => Nat.factorial_eq_one.2 (hle S p), Nat.cast_one, one_mul]
  have hZ : ∀ S, Cumulant.moment v S ((PowerSeries.exp AQField).subst G) = W (boxesOn S) :=
    fun S => by
      rw [← h.2, hmoment, partitionFunction_apply, hdeg, htuples, Finset.sum_singleton, hcoeff,
        map_one, mul_one]
  have hrest : plethysticRest f (Cumulant.exponentOf v Finset.univ) = 0 := by
    refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun A hA => ?_
    rw [mem_tuplesOfSize, hdeg] at hA
    rw [Finset.mem_Icc] at hd
    rw [show A = fun _ => ⊥ from funext fun i => card_eq_zero_iff.1 (by
        rw [hA i]
        simp only [hcard, Finset.mem_univ, if_true]
        exact Nat.div_eq_of_lt (by omega)),
      h.1, map_zero, mul_zero, zero_mul]
  have key := Cumulant.cumulant_moment_exp v (constantCoeff_plethysticSum h.1)
    (S := Finset.univ) Finset.univ_nonempty
  rw [← hG] at key
  rw [hmoment, hG, plethysticSum_apply h.1, hdeg, htuples, Finset.sum_singleton, hcoeff, map_one,
    mul_one, hrest, add_zero, ← hG] at key
  rw [show (fun _ : Fin k => box) = boxesOn Finset.univ from funext fun i => by simp [boxesOn],
    ← key, Cumulant.cumulant]
  exact Finset.sum_congr rfl fun P _ => by
    rw [Finset.prod_congr rfl fun B _ => hZ B]
    rfl

/-- Cumulants of moments that multiply over two classes vanish on a set that meets both. -/
theorem cumulant_eq_zero_of_mul {ι K : Type*} [DecidableEq ι] [CommRing K] {V : Finset ι → K}
    (hV : V ∅ = 1) (p : ι → Prop) [DecidablePred p] {S : Finset ι}
    (h : ∀ U ⊆ S, V U = V (U.filter p) * V (U.filter fun x => ¬ p x)) {a b : ι} (ha : a ∈ S)
    (hb : b ∈ S) (pa : p a) (pb : ¬ p b) : Cumulant.cumulant V S = 0 := by
  classical
  have hX := Cumulant.eq_cumulant (S := S.erase a)
    (X := fun T => if ∀ x ∈ T, p x then Cumulant.cumulant V (insert a T) else 0) hV
    (Finset.notMem_erase a S) fun U hU => ?_
  · rw [Finset.insert_erase ha, if_neg] at hX
    · exact hX.symm
    · exact fun hp => pb (hp b (Finset.mem_erase.2 ⟨fun e => pb (e ▸ pa), hb⟩))
  · have hUS : U ⊆ S := hU.trans (Finset.erase_subset a S)
    have haU : a ∉ U := fun h => Finset.notMem_erase a S (hU h)
    simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter, h (insert a U) (Finset.insert_subset ha hUS),
      Finset.filter_insert, if_pos pa, Finset.filter_insert, if_neg (not_not.2 pa),
      ← Cumulant.sum_cumulant_mul hV (S := U.filter p) (by simp [haU]), Finset.sum_mul]
    refine Finset.sum_congr ?_ fun T hT => ?_
    · ext T
      simp [Finset.subset_iff, forall_and]
    · have hT' : ∀ x ∈ T, p x := fun x hx =>
        (Finset.mem_filter.1 (Finset.mem_powerset.1 hT hx)).2
      rw [mul_assoc, h (U \ T) (Finset.sdiff_subset.trans hUS)]
      congr 3 <;>
      · ext x
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        have := hT' x
        tauto

/-- The generating series multiplies over two sets of components where the invariants do. -/
theorem partitionFunction_split {k : ℕ} {W : (Fin k → YoungDiagram) → AQField} (s : Finset (Fin k))
    (hW : ∀ A, W A = W (fun i => if i ∈ s then A i else ⊥) * W fun i => if i ∈ s then ⊥ else A i)
    (m : Fin k × ℕ →₀ ℕ) :
    partitionFunction W m = partitionFunction W (m.filter fun x => x.1 ∈ s) *
      partitionFunction W (m.filter fun x => x.1 ∉ s) := by
  classical
  have hbot : schurCoeff ⊥ 0 = 1 := by
    rw [schurCoeff, powerSumExpansion, SymmetricFunction.Sanity.schur_bot, map_one]
    simp
  have hb0 : (⊥ : YoungDiagram).card = 0 := card_eq_zero_iff.2 rfl
  have hcur : ∀ (m : Fin k × ℕ →₀ ℕ) i,
      (m.filter fun x => x.1 ∈ s).curry i = (if i ∈ s then m.curry i else 0) ∧
        (m.filter fun x => x.1 ∉ s).curry i = if i ∈ s then 0 else m.curry i := fun m i => by
    constructor <;> ext j <;> by_cases hs : i ∈ s <;>
      simp [hs, Finsupp.curry_apply]
  have hdeg : ∀ (m : Fin k × ℕ →₀ ℕ) i,
      familyDegree (m.filter fun x => x.1 ∈ s) i = (if i ∈ s then familyDegree m i else 0) ∧
        familyDegree (m.filter fun x => x.1 ∉ s) i = if i ∈ s then 0 else familyDegree m i :=
    fun m i => by
      simp only [familyDegree, (hcur m i).1, (hcur m i).2]
      split_ifs <;> simp
  simp only [partitionFunction_apply]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun A _ => ((fun i => if i ∈ s then A i else ⊥),
      fun i => if i ∈ s then ⊥ else A i)) (fun x _ i => if i ∈ s then x.1 i else x.2 i)
    (fun A hA => ?_) (fun x hx => ?_) (fun A _ => funext fun i => ?_) (fun x hx => ?_)
    fun A hA => ?_
  · simp only [Finset.mem_product, mem_tuplesOfSize] at hA ⊢
    constructor <;> intro i
    · rw [(hdeg m i).1]; split_ifs <;> simp [hA, hb0]
    · rw [(hdeg m i).2]; split_ifs <;> simp [hA, hb0]
  · simp only [Finset.mem_product, mem_tuplesOfSize] at hx ⊢
    intro i
    by_cases hs : i ∈ s
    · simpa [hs, (hdeg m i).1] using hx.1 i
    · simpa [hs, (hdeg m i).2] using hx.2 i
  · by_cases hs : i ∈ s <;> simp [hs]
  · simp only [Finset.mem_product, mem_tuplesOfSize] at hx
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> by_cases hs : i ∈ s
    · simp [hs]
    · simp only [hs, if_false]
      exact (card_eq_zero_iff.1 ((hx.1 i).trans (by simp [(hdeg m i).1, hs]))).symm
    · simp only [hs, if_true]
      exact (card_eq_zero_iff.1 ((hx.2 i).trans (by simp [(hdeg m i).2, hs]))).symm
    · simp [hs]
  · have hc : tupleCoeff A m = tupleCoeff (fun i => if i ∈ s then A i else ⊥) (m.filter fun x => x.1 ∈ s) *
        tupleCoeff (fun i => if i ∈ s then ⊥ else A i) (m.filter fun x => x.1 ∉ s) := by
      simp only [tupleCoeff, ← Finset.prod_mul_distrib, (hcur m _).1, (hcur m _).2]
      exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp [hbot]
    rw [hW A, hc, map_mul]
    ring

/-- The monomial of the elements in a class of variables. -/
theorem exponentOf_filter {ι σ : Type*} (g : ι → σ) (U : Finset ι) (q : σ → Prop) [DecidablePred q] :
    Cumulant.exponentOf g (U.filter fun x => q (g x)) = (Cumulant.exponentOf g U).filter q := by
  classical
  ext y
  by_cases hy : q y
  · rw [Finsupp.filter_apply_pos _ _ hy, Cumulant.exponentOf, Cumulant.exponentOf,
      Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by
      by_cases hx : g x = y <;> simp [hx, hy]
  · rw [Finsupp.filter_apply_neg _ _ hy, Cumulant.exponentOf, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero]
    intro x hx
    simp [show g x ≠ y from fun e => hy (e ▸ (Finset.mem_filter.1 hx).2)]

/-- The moments multiply over two classes of variables where the coefficients do. -/
theorem moment_split {ι σ : Type*} (g : ι → σ) (q : σ → Prop) [DecidablePred q]
    {F : MvPowerSeries σ AQField} (hF : ∀ m, F m = F (m.filter q) * F (m.filter fun x => ¬ q x))
    (U : Finset ι) :
    Cumulant.moment g U F = Cumulant.moment g (U.filter fun x => q (g x)) F *
      Cumulant.moment g (U.filter fun x => ¬ q (g x)) F := by
  classical
  simp only [Cumulant.moment_apply, MvPowerSeries.coeff_apply]
  rw [exponentOf_filter g U q, exponentOf_filter g U fun x => ¬ q x,
    hF (Cumulant.exponentOf g U), ← Finsupp.prod_filter_mul_prod_filter_not q
      (Cumulant.exponentOf g U) fun _ e => e.factorial, Nat.cast_mul]
  ring

/-- Where the invariants multiply over two sets of components, the logarithm of the generating
series has no monomial with variables of both. -/
theorem plethysticSum_split {k : ℕ} {W f : (Fin k → YoungDiagram) → AQField}
    (h : IsFreeEnergyFamily W f) (s : Finset (Fin k))
    (hW : ∀ A, W A = W (fun i => if i ∈ s then A i else ⊥) * W fun i => if i ∈ s then ⊥ else A i)
    {n : Fin k × ℕ →₀ ℕ} (hi : ∃ x ∈ n.support, x.1 ∈ s) (hj : ∃ x ∈ n.support, x.1 ∉ s) :
    plethysticSum f n = 0 := by
  obtain ⟨x, hx, hxs⟩ := hi
  obtain ⟨y, hy, hys⟩ := hj
  have hmem : ∀ z ∈ n.support, (⟨z, 0⟩ : Σ _ : Fin k × ℕ, ℕ) ∈ Cumulant.parts n := fun z hz =>
    Finset.mem_sigma.2 ⟨hz, Finset.mem_range.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hz))⟩
  have hV : ∀ U : Finset (Σ _ : Fin k × ℕ, ℕ), U ⊆ Cumulant.parts n →
      Cumulant.moment Sigma.fst U (partitionFunction W) =
        Cumulant.moment Sigma.fst (U.filter fun z => z.1.1 ∈ s) (partitionFunction W) *
          Cumulant.moment Sigma.fst (U.filter fun z => z.1.1 ∉ s) (partitionFunction W) :=
    fun U _ => moment_split Sigma.fst (fun z : Fin k × ℕ => z.1 ∈ s)
      (F := partitionFunction W) (partitionFunction_split s hW) U
  have h1 : Cumulant.moment Sigma.fst (∅ : Finset (Σ _ : Fin k × ℕ, ℕ)) (partitionFunction W) =
      1 := by
    rw [Cumulant.moment_empty, h.2,
      QuiverSeries.constantCoeff_exp_subst (constantCoeff_plethysticSum h.1)]
  have h0 := cumulant_eq_zero_of_mul (V := fun U => Cumulant.moment Sigma.fst U (partitionFunction W))
    h1 (fun z : Σ _ : Fin k × ℕ, ℕ => z.1.1 ∈ s) hV (hmem x hx) (hmem y hy) hxs hys
  rw [h.2, Cumulant.cumulant_moment_exp Sigma.fst (constantCoeff_plethysticSum h.1) ⟨_, hmem x hx⟩,
    Cumulant.moment_apply, Cumulant.exponentOf_fst_parts, MvPowerSeries.coeff_apply,
    mul_eq_zero] at h0
  exact h0.resolve_left (Nat.cast_ne_zero.2
    (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _))

/-- Disjoint union: where the invariants multiply over two sets of components, the functions
vanish at every tuple that has boxes in both. -/
theorem isFreeEnergyFamily_split {k : ℕ} {W f : (Fin k → YoungDiagram) → AQField}
    (h : IsFreeEnergyFamily W f) (s : Finset (Fin k))
    (hW : ∀ A, W A = W (fun i => if i ∈ s then A i else ⊥) * W fun i => if i ∈ s then ⊥ else A i)
    (A : Fin k → YoungDiagram) (hi : ∃ i ∈ s, A i ≠ ⊥) (hj : ∃ j ∉ s, A j ≠ ⊥) : f A = 0 := by
  classical
  have hb0 : (⊥ : YoungDiagram).card = 0 := card_eq_zero_iff.2 rfl
  induction hsize : totalSize A using Nat.strong_induction_on generalizing A with
  | _ N ih =>
  obtain ⟨i, his, hi⟩ := hi
  obtain ⟨j, hjs, hj⟩ := hj
  have hmixed : ∀ n, familyDegree n = (fun i => (A i).card) →
      plethysticSum f n = 0 ∧ plethysticRest f n = 0 := fun n hn => by
    have hpart : ∀ l : Fin k, A l ≠ ⊥ → ∃ x ∈ n.support, x.1 = l := fun l hl => by
      obtain ⟨m, hm⟩ : ∃ m, n (l, m) ≠ 0 := by
        by_contra hall
        push Not at hall
        refine hl (card_eq_zero_iff.1 ?_)
        rw [← congrFun hn l, familyDegree, show n.curry l = 0 from
          Finsupp.ext fun m => by simpa [Finsupp.curry_apply] using hall m, map_zero]
      exact ⟨(l, m), Finsupp.mem_support_iff.2 hm, rfl⟩
    obtain ⟨x, hx, hxi⟩ := hpart i hi
    obtain ⟨y, hy, hyj⟩ := hpart j hj
    refine ⟨plethysticSum_split h s hW ⟨x, hx, hxi ▸ his⟩ ⟨y, hy, hyj ▸ hjs⟩,
      Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun B hB => ?_⟩
    by_contra hne
    rw [Finset.mem_Icc] at hd
    have hBA : ∀ l, (A l).card = d * (B l).card := fun l =>
      (congrFun hn l).symm.trans
        (eq_mul_card_of_coeff_schurProduct_ne_zero (by omega) (right_ne_zero_of_mul hne) l)
    have hnb : ∀ l, A l ≠ ⊥ → B l ≠ ⊥ := fun l hl e =>
      hl (card_eq_zero_iff.1 (by rw [hBA l, e, hb0, mul_zero]))
    have hpos : 0 < totalSize B := Finset.sum_pos'
      (fun _ _ => Nat.zero_le _)
      ⟨i, Finset.mem_univ i, Nat.pos_of_ne_zero fun e => hnb i hi (card_eq_zero_iff.1 e)⟩
    have hlt : totalSize B < N := by
      rw [← hsize, show totalSize A = d * totalSize B by
        simp only [totalSize, hBA, Finset.mul_sum]]
      exact lt_mul_of_one_lt_left hpos (by omega)
    exact hne (by rw [ih _ hlt B ⟨i, his, hnb i hi⟩ ⟨j, hjs, hnb j hj⟩ rfl, map_zero, mul_zero,
      zero_mul])
  have hsum : ∀ n ∈ monomialsOfSize (fun i => (A i).card),
      ∑ B ∈ tuplesOfSize (fun i => (A i).card),
        f B * algebraMap ℚ AQField (tupleCoeff B n) = 0 := fun n hn => by
    rw [mem_monomialsOfSize] at hn
    obtain ⟨hG, hR⟩ := hmixed n hn
    rwa [plethysticSum_apply h.1, hR, add_zero, hn] at hG
  calc f A = ∑ B ∈ tuplesOfSize (fun i => (A i).card),
      f B * algebraMap ℚ AQField (if B = A then 1 else 0) := by
        rw [Finset.sum_eq_single A (fun B _ hB => by simp [hB]) (by simp)]
        simp
    _ = ∑ n ∈ monomialsOfSize (fun i => (A i).card), algebraMap ℚ AQField (tupleExpansion n A) *
        ∑ B ∈ tuplesOfSize (fun i => (A i).card),
          f B * algebraMap ℚ AQField (tupleCoeff B n) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [← sum_schurCoeff_mul_expansion B A, funext (mem_tuplesOfSize.1 hB), map_sum,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by rw [map_mul]; ring
    _ = 0 := Finset.sum_eq_zero fun n hn => by rw [hsum n hn, mul_zero]

/-- For two components the function of a pair of boxes is the connected part. -/
theorem isFreeEnergyFamily_two_components {W f : (Fin 2 → YoungDiagram) → AQField}
    (h : IsFreeEnergyFamily W f) :
    W ![box, box] = f ![box, box] + f ![box, ⊥] * f ![⊥, box] ∧ f ![box, ⊥] = W ![box, ⊥] := by
  classical
  set G := plethysticSum f with hG
  have hG0 : MvPowerSeries.constantCoeff G = 0 := constantCoeff_plethysticSum h.1
  have hGz : G 0 = 0 := hG0
  set ea : Fin 2 × ℕ →₀ ℕ := Finsupp.single (0, 0) 1 with hea
  set eb : Fin 2 × ℕ →₀ ℕ := Finsupp.single (1, 0) 1 with heb
  have hdiag : ∀ A : Fin 2 → YoungDiagram, (∀ i, A i = box ∨ A i = ⊥) →
      ∀ g : (Fin 2 → YoungDiagram) → AQField, ∀ n : Fin 2 × ℕ →₀ ℕ,
        (∀ i, n.curry i = if A i = ⊥ then 0 else Finsupp.single 0 1) →
        ∑ B ∈ tuplesOfSize (familyDegree n), g B * algebraMap ℚ AQField (tupleCoeff B n) = g A := by
    intro A hA g n hn
    have hb : box ≠ ⊥ := box_ne_bot
    have hdeg : familyDegree n = fun i => (A i).card := funext fun i => by
      rw [familyDegree, hn]
      rcases hA i with e | e
      · rw [e, if_neg hb, show box.card = 1 by decide]
        simp [Finsupp.weight_apply, partWeight]
      · rw [e, if_pos rfl, card_eq_zero_iff.2 rfl, map_zero]
    have hmem : tuplesOfSize (familyDegree n) = {A} := by
      refine Finset.ext fun B => ⟨fun hB => Finset.mem_singleton.2 (funext fun i => ?_),
        fun hB => ?_⟩
      · rw [mem_tuplesOfSize, hdeg] at hB
        rcases hA i with e | e
        · rw [e]
          have := mem_diagramsOfSize.2 ((hB i).trans (show (fun i => (A i).card) i = 1 by simp only [e]; decide))
          rwa [diagramsOfSize_one, Finset.mem_singleton] at this
        · rw [e]
          exact card_eq_zero_iff.1 ((hB i).trans (card_eq_zero_iff.2 e))
      · rw [Finset.mem_singleton.1 hB, mem_tuplesOfSize, hdeg]
        exact fun _ => rfl
    rw [hmem, Finset.sum_singleton]
    suffices tupleCoeff A n = 1 by rw [this, map_one, mul_one]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hn]
    rcases hA i with e | e
    · rw [e, if_neg hb]
      exact schurCoeff_values.1
    · rw [e, if_pos rfl, schurCoeff, powerSumExpansion, SymmetricFunction.Sanity.schur_bot,
        map_one]
      simp
  have hrest : ∀ n : Fin 2 × ℕ →₀ ℕ, (∀ i, familyDegree n i ≤ 1) →
      plethysticRest f n = 0 := fun n hn => by
    refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun A hA => ?_
    rw [mem_tuplesOfSize] at hA
    rw [Finset.mem_Icc] at hd
    have : A = fun _ => ⊥ := funext fun i => card_eq_zero_iff.1 (by
      rw [hA i, Nat.div_eq_of_lt]
      have := hn i
      omega)
    rw [this, h.1, map_zero, mul_zero, zero_mul]
  have ca : ∀ i, ea.curry i = if ![box, ⊥] i = ⊥ then 0 else Finsupp.single 0 1 := by
    intro i
    rw [hea, Finsupp.curry_single]
    fin_cases i <;> simp [box_ne_bot]
  have cb : ∀ i, eb.curry i = if ![⊥, box] i = ⊥ then 0 else Finsupp.single 0 1 := by
    intro i
    rw [heb, Finsupp.curry_single]
    fin_cases i <;> simp [box_ne_bot]
  have cab : ∀ i, (ea + eb).curry i = if ![box, box] i = ⊥ then 0 else Finsupp.single 0 1 := by
    intro i
    ext m
    fin_cases i <;>
      simp [hea, heb, Finsupp.curry_apply, Finsupp.single_apply, box_ne_bot]
  have hle : ∀ n : Fin 2 × ℕ →₀ ℕ, ∀ A : Fin 2 → YoungDiagram,
      (∀ i, n.curry i = if A i = ⊥ then 0 else Finsupp.single 0 1) →
      ∀ i, familyDegree n i ≤ 1 := by
    intro n A hn i
    rw [familyDegree, hn]
    split_ifs <;> simp [Finsupp.weight_apply, partWeight]
  have hmem : ∀ (A : Fin 2 → YoungDiagram), (∀ i, A i = box ∨ A i = ⊥) →
      ∀ n : Fin 2 × ℕ →₀ ℕ, (∀ i, n.curry i = if A i = ⊥ then 0 else Finsupp.single 0 1) →
      G n = f A ∧ partitionFunction W n = W A := fun A hA n hn => by
    rw [hG, plethysticSum_apply h.1, hdiag A hA f n hn, hrest n (hle n A hn), add_zero,
      partitionFunction_apply, hdiag A hA W n hn]
    exact ⟨rfl, rfl⟩
  have two : ∀ i, ![box, box] i = box ∨ ![box, box] i = ⊥ := fun i => by fin_cases i <;> simp
  have ha2 : ∀ i, ![box, ⊥] i = box ∨ ![box, ⊥] i = ⊥ := fun i => by fin_cases i <;> simp
  have hb2 : ∀ i, ![⊥, box] i = box ∨ ![⊥, box] i = ⊥ := fun i => by fin_cases i <;> simp
  obtain ⟨gab, zab⟩ := hmem _ two _ cab
  obtain ⟨ga, za⟩ := hmem _ ha2 _ ca
  obtain ⟨gb, -⟩ := hmem _ hb2 _ cb
  have hda : ea.degree < 3 := by simp [hea]
  have hdab : (ea + eb).degree < 3 := by simp [map_add, hea, heb]
  have hna : ea ≠ 0 := by simp [hea]
  have hne : ea ≠ eb := by simp [hea, heb, Finsupp.single_eq_single_iff]
  have hnb : eb ≠ 0 := by simp [heb]
  have hnab : ea + eb ≠ 0 := fun e => hna (by
    ext p
    have := DFunLike.congr_fun e p
    simp at this ⊢
    omega)
  have hanti : Finset.HasAntidiagonal.antidiagonal (ea + eb) = {(0, ea + eb), (ea, eb), (eb, ea), (ea + eb, 0)} := by
    refine Finset.ext fun ⟨x, y⟩ => ?_
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun e => ?_, ?_⟩
    · have hx : ∀ p, x p + y p = (ea + eb) p := fun p => DFunLike.congr_fun e p
      have hzero : ∀ p, p ≠ ((0 : Fin 2), 0) → p ≠ (1, 0) → x p = 0 ∧ y p = 0 := fun p h1 h2 => by
        have := hx p
        simp [hea, heb, Ne.symm h1, Ne.symm h2] at this
        omega
      have h00 := hx (0, 0)
      have h10 := hx (1, 0)
      simp [hea, heb] at h00 h10
      have hxy : ∀ (z : Fin 2 × ℕ →₀ ℕ) (a b : ℕ), z (0, 0) = a → z (1, 0) = b →
          (∀ p, p ≠ ((0 : Fin 2), 0) → p ≠ (1, 0) → z p = 0) → z = a • ea + b • eb := by
        intro z a b za zb hz
        ext p
        by_cases h1 : p = (0, 0)
        · subst h1
          simp [hea, heb, za]
        by_cases h2 : p = (1, 0)
        · subst h2
          simp [hea, heb, zb]
        simp [hea, heb, hz p h1 h2, Ne.symm h1, Ne.symm h2]
      have ex := hxy x _ _ rfl rfl fun p a b => (hzero p a b).1
      have ey := hxy y _ _ rfl rfl fun p a b => (hzero p a b).2
      rcases (show x (0, 0) = 0 ∨ x (0, 0) = 1 by omega) with c | c <;>
        rcases (show x (1, 0) = 0 ∨ x (1, 0) = 1 by omega) with d | d <;>
        rw [ex, ey, c, d] <;>
        [rw [show y (0, 0) = 1 by omega, show y (1, 0) = 1 by omega];
         rw [show y (0, 0) = 1 by omega, show y (1, 0) = 0 by omega];
         rw [show y (0, 0) = 0 by omega, show y (1, 0) = 1 by omega];
         rw [show y (0, 0) = 0 by omega, show y (1, 0) = 0 by omega]] <;>
        simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [add_comm]
  have eab : partitionFunction W (ea + eb) =
      G (ea + eb) + (2 : AQField)⁻¹ * (G * G) (ea + eb) := by
    rw [h.2, exp_subst_apply hG0 hdab hnab]
  have hGG : (G * G) (ea + eb) = G ea * G eb + G eb * G ea := by
    change MvPowerSeries.coeff (ea + eb) (G * G) = _
    rw [MvPowerSeries.coeff_mul, hanti, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton]
    · simp [MvPowerSeries.coeff_apply, hGz]
    · simp [hna]
    · simp [hne, hnb]
    · simp [hna, Ne.symm hna, Ne.symm hnab, Ne.symm hnb]
  have ea' : partitionFunction W ea = G ea + (2 : AQField)⁻¹ * (G * G) ea := by
    rw [h.2, exp_subst_apply hG0 hda hna]
  have hGa : (G * G) ea = 0 := by
    change MvPowerSeries.coeff ea (G * G) = 0
    rw [MvPowerSeries.coeff_mul, hea, Finsupp.antidiagonal_single, Finset.sum_map]
    simp [Finset.Nat.sum_antidiagonal_succ, MvPowerSeries.coeff_apply, hGz]
  rw [za, ga, hGa, mul_zero, add_zero] at ea'
  rw [zab, gab, hGG, ga, gb] at eab
  refine ⟨?_, ea'.symm⟩
  linear_combination (norm := (field_simp; ring)) eab

/-- The coefficients `M_(AB)` of at most two boxes, and of different sizes. -/
theorem transitionCoefficient_values :
    transitionCoefficient ⊥ ⊥ = 1 ∧ transitionCoefficient box box = qDiff 1 ∧
      transitionCoefficient row row = (2 : AQField)⁻¹ * (qDiff 1 ^ 2 + qDiff 2) ∧
      transitionCoefficient col col = (2 : AQField)⁻¹ * (qDiff 1 ^ 2 + qDiff 2) ∧
      transitionCoefficient row col = (2 : AQField)⁻¹ * (qDiff 1 ^ 2 - qDiff 2) ∧
      transitionCoefficient box row = 0 ∧ transitionCoefficient row box = 0 := by
  classical
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := schurCoeff_values
  obtain ⟨e1, e2, e11, -⟩ := CharacterSanity.powerSumExpansion_values
  obtain ⟨z1, z2, -⟩ := CharacterSanity.cycleTypeCentralizer_values
  have ha : (Finsupp.single 0 2 : ℕ →₀ ℕ) = CharacterSanity.cycleType 2 0 0 := by
    simp [CharacterSanity.cycleType]
  have hb : (Finsupp.single 1 1 : ℕ →₀ ℕ) = CharacterSanity.cycleType 0 1 0 := by
    simp [CharacterSanity.cycleType]
  have hT1 : typesOfSize 1 = {Finsupp.single 0 1} := by
    rw [typesOfSize, diagramsOfSize_one, Finset.singleton_biUnion, box, e1]
    exact MvPolynomial.support_monomial.trans (if_neg one_ne_zero)
  have hne : (Finsupp.single 0 2 : ℕ →₀ ℕ) ≠ Finsupp.single 1 1 := by
    rw [Ne, Finsupp.single_eq_single_iff]
    omega
  have hT2 : typesOfSize 2 = {Finsupp.single 0 2, Finsupp.single 1 1} := by
    refine Finset.ext fun μ => ⟨fun h => ?_, fun h => ?_⟩
    · rw [typesOfSize, Finset.mem_biUnion] at h
      obtain ⟨A, hA, hμ⟩ := h
      rw [diagramsOfSize_two] at hA
      by_contra hμ'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hμ' hA
      apply MvPolynomial.mem_support_iff.1 hμ
      rcases hA with rfl | rfl
      · simp only [row, e2, X_pow_eq_monomial]
        simp [X, coeff_monomial, Ne.symm hμ'.1, Ne.symm hμ'.2]
      · simp only [col, e11, X_pow_eq_monomial]
        simp [X, coeff_monomial, Ne.symm hμ'.1, Ne.symm hμ'.2]
    · rw [mem_typesOfSize]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> simp [Finsupp.weight_apply, partWeight]
  have f0 : cycleFactor 0 = 1 := by simp [cycleFactor, cycleTypeCentralizer]
  have f1 : cycleFactor (Finsupp.single 0 1) = qDiff 1 := by
    simp [cycleFactor, cycleTypeCentralizer, qDiff]
  have f2 : cycleFactor (Finsupp.single 0 2) = 2 * qDiff 1 ^ 2 := by
    simp [cycleFactor, ha ▸ z1, qDiff]
  have f3 : cycleFactor (Finsupp.single 1 1) = 2 * qDiff 2 := by
    simp [cycleFactor, hb ▸ z2, qDiff]
  have hbot : powerSumExpansion ⊥ = 1 := by
    rw [powerSumExpansion, SymmetricFunction.Sanity.schur_bot, map_one]
  have b1 : box.card = 1 := by decide
  have r2 : row.card = 2 := by decide
  have c2 : col.card = 2 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, transitionCoefficient_eq_zero (by omega),
    transitionCoefficient_eq_zero (by omega)⟩
  · rw [transitionCoefficient]
    simp [hbot, symmetricCharacter, cycleTypeCentralizer]
  all_goals
    rw [transitionCoefficient_eq]
    simp only [b1, r2, c2, hT1, hT2, Finset.sum_singleton, Finset.sum_pair hne, s1, s2, s3, s4, s5,
      f1, f2, f3]
    simp
    try ring

/-- Every family has exactly one family of BPS functions. -/
theorem existsUnique_bps {k : ℕ} (f : (Fin k → YoungDiagram) → AQField) :
    ∃! P, IsBPSFamily f P :=
  existsUnique_isBPSFamily f

/-- The BPS functions of one box and of two boxes. -/
theorem isBPSFamily_low_degree {f P : (Fin 1 → YoungDiagram) → AQField} (h : IsBPSFamily f P) :
    f (fun _ => box) = P (fun _ => box) * qDiff 1 ∧
      f (fun _ => row) + f (fun _ => col) =
        qDiff 1 ^ 2 * (P (fun _ => row) + P (fun _ => col)) ∧
      f (fun _ => row) - f (fun _ => col) =
        qDiff 2 * (P (fun _ => row) - P (fun _ => col)) := by
  classical
  obtain ⟨-, m1, m2, m3, m4, -⟩ := transitionCoefficient_values
  have hrc : row ≠ col := row_ne_col
  have hne : ∀ {A : YoungDiagram}, A ≠ ⊥ → (fun _ : Fin 1 => A) ≠ fun _ => ⊥ :=
    fun hA e => hA (congrFun e 0)
  have key : ∀ A : YoungDiagram, A ≠ ⊥ →
      f (fun _ => A) = ∑ B ∈ diagramsOfSize A.card,
        P (fun _ => B) * transitionCoefficient A B := fun A hA => by
    rw [h.2 _ (hne hA), finsum_transition, tuplesOfSize_one, Finset.sum_image]
    · simp
    · intro B _ C _ e
      exact congrFun e 0
  rw [key box box_ne_bot, key row row_ne_bot, key col col_ne_bot,
    show box.card = 1 by decide, show row.card = 2 by decide, show col.card = 2 by decide,
    diagramsOfSize_one, diagramsOfSize_two, Finset.sum_pair hrc, Finset.sum_pair hrc,
    Finset.sum_singleton, m1, m2, m3, transitionCoefficient_comm (by decide : col.card = row.card),
    m4]
  refine ⟨rfl, ?_, ?_⟩ <;> field_simp <;> ring

/-- The inversion formula: the functions `P` are the sums over the tuples of the same sizes of
`f_A` against the characters, with the inverse differences of powers of `q`. -/
theorem isBPSFamily_iff_inversion {k : ℕ} (f P : (Fin k → YoungDiagram) → AQField) :
    IsBPSFamily f P ↔ P (fun _ => ⊥) = 0 ∧ ∀ B : Fin k → YoungDiagram, B ≠ (fun _ => ⊥) →
      P B = ∑ A ∈ tuplesOfSize (fun i => (B i).card), f A * ∏ i,
        ∑ μ ∈ typesOfSize (B i).card,
          algebraMap ℚ AQField (symmetricCharacter (A i) μ * symmetricCharacter (B i) μ /
            cycleTypeCentralizer μ) * μ.prod fun m e => (qDiff (m + 1))⁻¹ ^ e := by
  classical
  have hinv : ∀ (A C : Fin k → YoungDiagram), ∑ B ∈ tuplesOfSize (fun i => (A i).card),
      (∏ i, transitionCoefficient (A i) (B i)) * ∏ i, inverseTransition (B i) (C i) =
        if A = C then 1 else 0 := fun A C => by
    simp only [← prod_mul_distrib, tuplesOfSize]
    rw [← prod_univ_sum (fun i => diagramsOfSize (A i).card)
        (fun i B => transitionCoefficient (A i) B * inverseTransition B (C i)),
      prod_congr rfl fun i _ => sum_transition_mul_inverse rfl (C i)]
    split_ifs with h
    · simp [h]
    · obtain ⟨i, hi⟩ : ∃ i, A i ≠ C i := Function.ne_iff.1 h
      exact prod_eq_zero (mem_univ i) (by rw [if_neg hi])
  have hentry : ∀ A B : YoungDiagram, A.card = B.card → inverseTransition A B =
      ∑ μ ∈ typesOfSize B.card,
        algebraMap ℚ AQField (symmetricCharacter A μ * symmetricCharacter B μ /
          cycleTypeCentralizer μ) * μ.prod fun m e => (qDiff (m + 1))⁻¹ ^ e := fun A B h => by
    rw [inverseTransition, h]
    refine sum_congr rfl fun μ _ => ?_
    rw [expansionCoeff_eq_symmetricCharacter, expansionCoeff_eq_symmetricCharacter, cycleFactor,
      mul_inv, div_eq_mul_inv, map_mul _ (_ * _), map_inv₀]
    simp [qDiff, Finsupp.prod, inv_pow, ← prod_inv_distrib, mul_assoc]
  have key : ∀ Q, IsBPSFamily f Q → ∀ B : Fin k → YoungDiagram, B ≠ (fun _ => ⊥) →
      Q B = ∑ A ∈ tuplesOfSize (fun i => (B i).card), f A * ∏ i,
        ∑ μ ∈ typesOfSize (B i).card,
          algebraMap ℚ AQField (symmetricCharacter (A i) μ * symmetricCharacter (B i) μ /
            cycleTypeCentralizer μ) * μ.prod fun m e => (qDiff (m + 1))⁻¹ ^ e := by
    intro Q hQ B hB
    have hC : ∀ C ∈ tuplesOfSize (fun i => (B i).card),
        f C * ∏ i, inverseTransition (C i) (B i) = ∑ D ∈ tuplesOfSize (fun i => (B i).card),
          Q D * ((∏ i, transitionCoefficient (D i) (C i)) *
            ∏ i, inverseTransition (C i) (B i)) := fun C hC => by
      have hne : C ≠ fun _ => ⊥ := fun e => hB (funext fun i => card_eq_zero_iff.1 (by
        rw [← mem_tuplesOfSize.1 hC i, e]
        exact card_eq_zero_iff.2 rfl))
      rw [hQ.2 C hne, finsum_transition, funext (mem_tuplesOfSize.1 hC), sum_mul]
      refine sum_congr rfl fun D hD => ?_
      rw [mem_tuplesOfSize] at hC hD
      rw [prod_congr rfl fun i _ => transitionCoefficient_comm ((hC i).trans (hD i).symm)]
      ring
    refine Eq.symm (Eq.trans (sum_congr rfl fun C hCmem => ?_) (?_ :
      ∑ C ∈ tuplesOfSize (fun i => (B i).card), f C * ∏ i, inverseTransition (C i) (B i) = Q B))
    · rw [prod_congr rfl fun i _ => hentry (C i) (B i) (mem_tuplesOfSize.1 hCmem i)]
    rw [sum_congr rfl hC, sum_comm, sum_congr rfl fun D hD => show _ =
      Q D * (if D = B then 1 else 0) by
        rw [← mul_sum, ← funext (mem_tuplesOfSize.1 hD), hinv]]
    rw [sum_eq_single B (fun D _ hD => by simp [hD]) (by simp)]
    simp
  refine ⟨fun h => ⟨h.1, key P h⟩, fun h => ?_⟩
  obtain ⟨Q, hQ, -⟩ := existsUnique_isBPSFamily f
  rwa [show P = Q from funext fun B => by
    by_cases hB : B = fun _ => ⊥
    · rw [hB, h.1, hQ.1]
    · rw [h.2 B hB, key Q hQ B hB]]

/-- For one box in each of two components the differences multiply. -/
theorem isBPSFamily_two_components {f P : (Fin 2 → YoungDiagram) → AQField}
    (h : IsBPSFamily f P) :
    f ![box, box] = P ![box, box] * qDiff 1 ^ 2 ∧
      f ![box, ⊥] = P ![box, ⊥] * qDiff 1 := by
  classical
  obtain ⟨m0, m1, -⟩ := transitionCoefficient_values
  have hsingle : ∀ A : Fin 2 → YoungDiagram, (∀ i, A i = box ∨ A i = ⊥) →
      tuplesOfSize (fun i => (A i).card) = {A} := fun A hA => by
    refine Finset.ext fun B => ?_
    rw [mem_tuplesOfSize, Finset.mem_singleton]
    refine ⟨fun hB => funext fun i => ?_, fun e i => e ▸ rfl⟩
    rcases hA i with e | e
    · have := mem_diagramsOfSize.2 ((hB i).trans (by rw [e]; decide : (A i).card = 1))
      rw [diagramsOfSize_one, Finset.mem_singleton] at this
      rw [this, e]
    · rw [e, card_eq_zero_iff.1 ((hB i).trans (card_eq_zero_iff.2 e))]
  have hne : ∀ b : YoungDiagram, ![box, b] ≠ fun _ : Fin 2 => ⊥ :=
    fun b e => box_ne_bot (congrFun e 0)
  constructor
  · rw [h.2 _ (hne box), finsum_transition,
      hsingle _ (fun i => by fin_cases i <;> simp), Finset.sum_singleton, Fin.prod_univ_two]
    simp [m1, sq]
  · rw [h.2 _ (hne ⊥), finsum_transition,
      hsingle _ (fun i => by fin_cases i <;> simp), Finset.sum_singleton, Fin.prod_univ_two]
    simp [m0, m1]

/-- The BPS functions of a sum of families are the sums. -/
theorem isBPSFamily_add {k : ℕ} {f g P Q : (Fin k → YoungDiagram) → AQField}
    (hP : IsBPSFamily f P) (hQ : IsBPSFamily g Q) : IsBPSFamily (f + g) (P + Q) := by
  refine ⟨by simp [hP.1, hQ.1], fun A hA => ?_⟩
  rw [finsum_transition, Pi.add_apply, hP.2 A hA, hQ.2 A hA, finsum_transition, finsum_transition,
    ← sum_add_distrib]
  exact sum_congr rfl fun B _ => by rw [Pi.add_apply, add_mul]

/-- The function `1` at a pair of boxes is not its own family of BPS functions: the coefficient
there is `(q⁻¹ - q)²`. -/
theorem not_isBPSFamily_self [DecidableEq (Fin 2 → YoungDiagram)] :
    ¬ IsBPSFamily (fun A : Fin 2 → YoungDiagram => if A = ![box, box] then (1 : AQField) else 0)
      (fun A => if A = ![box, box] then 1 else 0) := by
  intro h
  have e := (isBPSFamily_two_components h).1
  simp only [if_pos, one_mul] at e
  have hz : qDiff 1 = -genusVariable := by simp [qDiff, genusVariable]
  rw [hz, neg_sq] at e
  have hv : genusVariable * genusVariable = (1 : AQField) := by rw [← sq, ← e]
  have hq : (AQField.q : AQField) * ((AQField.q⁻¹ : AQFieldˣ) : AQField) = 1 := Units.mul_inv _
  have h4 : Polynomial.aeval (AQField.q : AQField)
        ((Polynomial.X : Polynomial ℚ) ^ 4 - 3 * Polynomial.X ^ 2 + 1) =
      Polynomial.aeval (AQField.q : AQField) (0 : Polynomial ℚ) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat,
      Polynomial.aeval_X]
    rw [genusVariable] at hv
    linear_combination (AQField.q : AQField) ^ 2 * hv +
      (2 * (AQField.q : AQField) ^ 2 - (AQField.q : AQField) * ((AQField.q⁻¹ : AQFieldˣ) : AQField) - 1) * hq
  have := congrArg (Polynomial.eval 0) (AQField.aeval_q_injective h4)
  simp at this

/-- The variable `z` is not zero. -/
theorem genusVariable_ne_zero : genusVariable ≠ 0 := by
  intro h
  rw [genusVariable, sub_eq_zero] at h
  have hq : (AQField.q : AQField) * (AQField.q : AQField) = 1 := by
    conv_lhs => enter [1]; rw [h]
    exact Units.inv_mul _
  have h2 : Polynomial.aeval (AQField.q : AQField) ((Polynomial.X : Polynomial ℚ) ^ 2) =
      Polynomial.aeval (AQField.q : AQField) (1 : Polynomial ℚ) := by
    simpa [sq] using hq
  simpa using congrArg Polynomial.natDegree (AQField.aeval_q_injective h2)

/-- A polynomial with a nonzero value at `q = 1` is not divisible by `q - 1`. -/
theorem not_dvd_of_eval {r : MvPolynomial (Fin 2) ℚ} (x : ℚ) (h : eval ![x, 1] r ≠ 0) :
    ¬ X 1 - 1 ∣ r := by
  rintro ⟨s, rfl⟩
  simp at h

/-- The product `z q` is `q² - 1`. -/
theorem genusVariable_mul_q : genusVariable * (AQField.q : AQField) =
    algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 1 ^ 2 - 1) := by
  have hq : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 1) = AQField.q := rfl
  rw [map_sub, map_pow, map_one, hq, genusVariable, sub_mul, Units.inv_mul, sq]

/-- The BPS numbers of a function are unique. -/
theorem isBPSNumbers_unique {P : AQField} {N N' : ℕ × ℤ → ℚ} (h : IsBPSNumbers P N)
    (h' : IsBPSNumbers P N') : N = N' :=
  h.unique h'

/-- For finitely many nonzero numbers the series is a finite sum, and the function is this sum. -/
theorem isBPSNumbers_iff_sum (P : AQField) (N : ℕ × ℤ →₀ ℚ) :
    IsBPSNumbers P N ↔ P = ∑ gj ∈ N.support, algebraMap ℚ AQField (N gj) *
      genusVariable ^ (2 * gj.1 - 2 : ℤ) * ((AQField.a ^ gj.2 : AQFieldˣ) : AQField) := by
  have hz : genusVariable ≠ 0 := genusVariable_ne_zero
  rw [LMOV.isBPSNumbers_iff_sum, ← eq_div_iff (pow_ne_zero 2 hz), Finsupp.sum, sum_div]
  refine Eq.congr_right (sum_congr rfl fun gj _ => ?_)
  rw [zpow_sub₀ hz]
  norm_cast
  ring

/-- The constant `1` has the single BPS number `1` at `g = 1`, `Q = 0`, and `z⁻² (t^(1/2) - 1)`
has the numbers at `g = 0`. -/
theorem isBPSNumbers_values :
    IsBPSNumbers 1 (Finsupp.single (1, 0) 1 : ℕ × ℤ →₀ ℚ) ∧
      ¬ IsBPSNumbers 1 (Finsupp.single (0, 0) 1 : ℕ × ℤ →₀ ℚ) ∧
      IsBPSNumbers (((AQField.a : AQField) - 1) / genusVariable ^ 2)
        (Finsupp.single (0, 1) 1 + Finsupp.single (0, 0) (-1) : ℕ × ℤ →₀ ℚ) := by
  have hz : genusVariable ≠ 0 := genusVariable_ne_zero
  have h1 : IsBPSNumbers 1 (Finsupp.single (1, 0) 1 : ℕ × ℤ →₀ ℚ) := by
    simp [LMOV.isBPSNumbers_iff_sum]
  refine ⟨h1, fun h => ?_, ?_⟩
  · have := congrFun (isBPSNumbers_unique h1 h) (1, 0)
    simp at this
  · rw [LMOV.isBPSNumbers_iff_sum, div_mul_cancel₀ _ (pow_ne_zero _ hz),
      Finsupp.sum_add_index' (fun gj => by simp) (fun gj b c => by rw [map_add, add_mul, add_mul]),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp
    ring

/-- Functions with infinitely many BPS numbers: `1 / (z² (1 - t^(m/2) z²))` has the number `1` in
every genus `g`, at `Q = m g / 2`. -/
theorem isBPSNumbers_geometric (m : ℕ) :
    IsBPSNumbers (genusVariable ^ 2 * (1 - (AQField.a : AQField) ^ m * genusVariable ^ 2))⁻¹
      fun gj => if gj.2 = m * gj.1 then 1 else 0 := by
  have hz : genusVariable ≠ 0 := genusVariable_ne_zero
  have hq : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 1) = AQField.q := rfl
  have ha : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 0) = AQField.a := rfl
  have hr : ¬ X 1 - 1 ∣ (X 1 ^ 2 - X 0 ^ m * (X 1 ^ 2 - 1) ^ 2 : MvPolynomial (Fin 2) ℚ) :=
    not_dvd_of_eval 0 (by simp)
  have hr0 : algebraMap (MvPolynomial (Fin 2) ℚ) AQField
      (X 1 ^ 2 - X 0 ^ m * (X 1 ^ 2 - 1) ^ 2) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h => hr (h ▸ dvd_zero _)
  have hz1 : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 1 ^ 2 - X 0 ^ m * (X 1 ^ 2 - 1) ^ 2) =
      (AQField.q : AQField) ^ 2 * (1 - (AQField.a : AQField) ^ m * genusVariable ^ 2) := by
    rw [map_sub, map_mul, map_pow, map_pow, map_pow, hq, ha, ← genusVariable_mul_q]
    ring
  have hz2 : 1 - (AQField.a : AQField) ^ m * genusVariable ^ 2 ≠ 0 :=
    right_ne_zero_of_mul (hz1 ▸ hr0)
  refine ⟨fun g => (Set.finite_singleton (m * g : ℤ)).subset fun j hj => ?_, fun G =>
    ⟨X 0 ^ (m * G) * X 1 ^ 2, X 1 ^ 2 - X 0 ^ m * (X 1 ^ 2 - 1) ^ 2, hr, ?_⟩⟩
  · by_contra h
    exact hj (if_neg h)
  · have h1 (g : ℕ) : (∑ᶠ j : ℤ, algebraMap ℚ AQField (if j = m * g then 1 else 0) *
        ((AQField.a ^ j : AQFieldˣ) : AQField)) = ((AQField.a : AQField) ^ m) ^ g := by
      rw [finsum_eq_single _ (m * g : ℤ) fun j hj => by simp [hj], if_pos rfl, map_one, one_mul,
        ← pow_mul]
      norm_cast
    simp only [h1]
    rw [hz1, map_mul, map_pow, map_pow, hq, ha, mul_comm ((AQField.a : AQField) ^ (m * G)),
      mul_div_mul_left _ _ (pow_ne_zero 2 AQField.q.ne_zero), mul_inv_rev,
      inv_mul_cancel_right₀ (pow_ne_zero 2 hz), pow_mul (AQField.a : AQField), pow_mul genusVariable]
    have hg := geom_sum_mul_neg ((AQField.a : AQField) ^ m * genusVariable ^ 2) G
    simp only [mul_pow, pow_mul genusVariable] at hg ⊢
    linear_combination (-(1 - (AQField.a : AQField) ^ m * genusVariable ^ 2)⁻¹) * hg +
      (∑ g ∈ Finset.range G, ((AQField.a : AQField) ^ m) ^ g * (genusVariable ^ 2) ^ g) *
        mul_inv_cancel₀ hz2

/-- The series is taken at `q = 1`, where `q + q⁻¹` is `2`, and not at `q = -1`: the BPS numbers of
`(q + q⁻¹) / z²` are the coefficients `2, 1/4, …` of the series `√(4 + z²)`, all at `Q = 0`. -/
theorem isBPSNumbers_add_inv_iff (N : ℕ × ℤ → ℚ) :
    IsBPSNumbers
        (((AQField.q : AQField) + ((AQField.q⁻¹ : AQFieldˣ) : AQField)) / genusVariable ^ 2) N ↔
      N = fun gj => if gj.2 = 0 then sqrtCoeff gj.1 else 0 := by
  have key : IsBPSNumbers
      (((AQField.q : AQField) + ((AQField.q⁻¹ : AQFieldˣ) : AQField)) / genusVariable ^ 2)
      fun gj => if gj.2 = 0 then sqrtCoeff gj.1 else 0 := by
    refine ⟨fun g => (Set.finite_singleton 0).subset fun j hj => ?_, fun G => ?_⟩
    · by_contra h
      exact hj (if_neg h)
    · obtain ⟨p, r, hr, h⟩ := exists_q_add_inv_eq (one_pow 2) (z := genusVariable) rfl G
      have hq : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 1) = AQField.q := rfl
      refine ⟨Polynomial.aeval (X 1) p, Polynomial.aeval (X 1) r, not_dvd_of_eval 0 ?_, ?_⟩
      · rwa [← aeval_eq_eval, ← Polynomial.aeval_algHom_apply, aeval_X,
          Polynomial.coe_aeval_eq_eval]
      · rw [div_mul_cancel₀ _ (pow_ne_zero 2 genusVariable_ne_zero), h,
          ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply, hq]
        congr 1
        refine sum_congr rfl fun g _ => ?_
        rw [finsum_eq_single _ 0 fun j hj => by simp [hj]]
        simp
  exact ⟨fun h => isBPSNumbers_unique h key, fun h => h ▸ key⟩

/-- A Laurent polynomial in `a`, times a power of `a`, is a polynomial. -/
theorem exists_polynomial_of_finite {c : ℤ → ℚ} (hc : {j | c j ≠ 0}.Finite) :
    ∃ (J : ℕ) (s : Polynomial ℚ), (∑ᶠ j : ℤ, algebraMap ℚ AQField (c j) *
      ((AQField.a ^ j : AQFieldˣ) : AQField)) * (AQField.a : AQField) ^ J =
        algebraMap (MvPolynomial (Fin 2) ℚ) AQField (Polynomial.aeval (X 0) s) := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ j ∈ hc.toFinset, 0 ≤ j + J := by
    refine ⟨hc.toFinset.sup Int.natAbs, fun j h => ?_⟩
    have := Finset.le_sup (f := Int.natAbs) h
    omega
  refine ⟨J, ∑ j ∈ hc.toFinset, Polynomial.monomial (j + J).toNat (c j), ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hc.toFinset) _ fun j hj => ?_, Finset.sum_mul, map_sum,
    map_sum]
  · refine Finset.sum_congr rfl fun j h => ?_
    have ha : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 0) = AQField.a := rfl
    have hC : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (algebraMap ℚ _ (c j)) =
        algebraMap ℚ AQField (c j) := (IsScalarTower.algebraMap_apply ℚ _ AQField (c j)).symm
    rw [Polynomial.aeval_monomial, map_mul, map_pow, ha, hC, mul_assoc, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add,
      Int.toNat_of_nonneg (hJ j h)]
  · rw [Set.Finite.coe_toFinset]
    rintro e
    exact hj (by simp [e])

/-- The function `q / z²` has no BPS numbers: its series has odd powers of `z`. -/
theorem not_isBPSNumbers (N : ℕ × ℤ → ℚ) :
    ¬ IsBPSNumbers ((AQField.q : AQField) / genusVariable ^ 2) N := by
  intro h
  obtain ⟨p, r, hr, h1⟩ := h.2 1
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 genusVariable_ne_zero), Finset.sum_range_one, mul_zero,
    pow_zero, mul_one, mul_one] at h1
  obtain ⟨J, s, hs⟩ := exists_polynomial_of_finite (h.1 0)
  have hr0 : algebraMap (MvPolynomial (Fin 2) ℚ) AQField r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun e => hr (e ▸ dvd_zero _)
  have hq : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 1) = AQField.q := rfl
  have ha : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 0) = AQField.a := rfl
  have key : X 1 ^ 3 * r * X 0 ^ J =
      Polynomial.aeval (X 0) s * r * X 1 ^ 2 + (X 1 ^ 2 - 1) ^ 2 * p * X 0 ^ J := by
    refine IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField ?_
    rw [map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      map_pow, ← genusVariable_mul_q, ← hs, hq, ha]
    linear_combination (AQField.q : AQField) ^ 2 * (AQField.a : AQField) ^ J *
      (algebraMap _ AQField r * h1 + genusVariable ^ 2 * div_mul_cancel₀ (algebraMap _ AQField p) hr0)
  have hr1 : aeval ![Polynomial.X, 1] r ≠ (0 : Polynomial ℚ) := fun e =>
    hr (by simpa [Assembly.rootPoly, Assembly.qPoly] using rootPoly_one_dvd_iff.2 e)
  have hev : aeval ![Polynomial.X, 1] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ) s) = s := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
    simp
  have hs1 : s = Polynomial.X ^ J := by
    have e := congrArg (aeval (![Polynomial.X, 1] : Fin 2 → Polynomial ℚ)) key
    simp only [map_add, map_mul, map_pow, map_sub, map_one, hev, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_pow, sub_self] at e
    refine mul_right_cancel₀ hr1 ?_
    linear_combination -e
  have hX : (X 1 - 1 : MvPolynomial (Fin 2) ℚ) * X 0 ^ J ≠ 0 := by
    refine mul_ne_zero (fun e => ?_) (pow_ne_zero _ (X_ne_zero _))
    simpa using congrArg (eval 0) e
  have e := congrArg (aeval (![Polynomial.X, 1] : Fin 2 → Polynomial ℚ))
    (mul_left_cancel₀ hX (show (X 1 - 1) * X 0 ^ J * (r * X 1 ^ 2) =
      (X 1 - 1) * X 0 ^ J * ((X 1 - 1) * (X 1 + 1) ^ 2 * p) by
        rw [hs1, map_pow, Polynomial.aeval_X] at key
        linear_combination key))
  simp [hr1] at e

/-- The unknot coloured by the box: the families exist, `P` is `-(a - a⁻¹) / z²` and its BPS
numbers are `-1` at `Q = 1/2` and `1` at `Q = -1/2`. -/
theorem unknot_box :
    ∃ W f P : (Fin 1 → YoungDiagram) → AQField,
      IsColouredHomfly Knot.unknot W ∧ IsFreeEnergyFamily W f ∧ IsBPSFamily f P ∧
        IsBPSNumbers (P fun _ => box)
          (Finsupp.single (0, 1) (-1) + Finsupp.single (0, -1) 1 : ℕ × ℤ →₀ ℚ) := by
  obtain ⟨W, hW⟩ := ColouredSanity.exists_isColouredHomfly_knot Knot.unknot
  obtain ⟨f, hf⟩ :=
    (existsUnique_isFreeEnergyFamily (ColouredSanity.isColouredHomfly_bot one_pos hW)).exists
  obtain ⟨P, hP⟩ := (existsUnique_isBPSFamily f).exists
  refine ⟨W, f, P, hW, hf, hP, ?_⟩
  have h1 := (isBPSFamily_low_degree hP).1
  rw [(isFreeEnergyFamily_low_degree hf).1,
    show W (fun _ => box) = W (fun _ => symmetricColour 1) from rfl,
    ColouredSanity.isColouredHomfly_unknot_box hW] at h1
  have hz : genusVariable ≠ 0 := genusVariable_ne_zero
  have hq : qDiff 1 = -genusVariable := by simp [qDiff, genusVariable]
  rw [hq, ← genusVariable, div_eq_iff hz] at h1
  rw [LMOV.isBPSNumbers_iff_sum,
    Finsupp.sum_add_index' (fun gj => by simp) (fun gj b c => by rw [map_add, add_mul, add_mul]),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp
  simp at h1
  linear_combination h1

end LMOV.Sanity

end
