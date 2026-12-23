/-
Tests for the quantum exterior powers, the quantum determinant and the classical quotients.
-/
import Canon.Hopf.FRT.Classical.Quotient
import Canon.Lemmas.Hopf.FRT.ClassicalA
import Canon.Lemmas.Hopf.FRT.ClassicalExterior
import Canon.Lemmas.Hopf.FRT.YangBaxterBCD
import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests for the classical quotients

* The first exterior power is the vector space. In degree two the squares of the letters of
  `sl_2` vanish and `e₁ e₀ = -q e₀ e₁`; in `so_3` the product `e₀ e₂` survives; in `sp_2`
  `e₁ e₀ = -q² e₀ e₁` spans a line, with the quantum determinant `t₀₀ t₁₁ - q² t₀₁ t₁₀`.
* The determinant of `sl_2` is `t₀₀ t₁₁ - q t₀₁ t₁₀`; `1` is none; every one has counit `1`.
* The unit matrix is a point of every quotient. In `so_3` minus the unit matrix is none.
* Type `A` gives `O_{q⁻¹}(SL_n)` for every `q`, also for `q ^ 2 = -1`; in `sp_2` the metric gives `t₀₀ t₁₁ - q² t₀₁ t₁₀ = 1`.
-/

noncomputable section

open scoped TensorProduct

open Bialgebra.FRT QuantumGroup

universe u

namespace ClassicalSeries.QuotientSanity

variable {k : Type u} [Field k]

/-- The parameter two. -/
abbrev two : ℚˣ := Units.mk0 2 two_ne_zero

/-- A parameter with `q ^ 2 = -1`: two in the field with five elements. -/
abbrev twoFive : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

private local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The braiding on two letters, row by row. -/
private theorem braiding_two (S : ClassicalSeries) (n : ℕ) (t : kˣ) (hp : (0 : ℕ) + 1 < 2)
    (v : (Fin 2 → Fin (S.dim n)) → k) (a b : Fin (S.dim n)) :
    Matrix.toLin' (S.braidingAt n t 2 0 hp) v ![a, b] =
      ∑ c, ∑ d, S.rMatrix n t (b, a) (c, d) * v ![c, d] := by
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    ← (finTwoArrowEquiv (Fin (S.dim n))).symm.sum_comp, Fintype.sum_prod_type]
  simp [braidingAt, Fin.forall_fin_two]

/-- An eigenvector for `q`, or outside type `C` for another eigenvalue than `-q⁻¹`, is a relation. -/
private theorem mem_relations (S : ClassicalSeries) (n : ℕ) (t : kˣ)
    (u : Fin (S.dim n) → Fin (S.dim n) → k) (μ : k)
    (hμ : (S ≠ C ∧ μ ≠ -↑(t ^ S.scale)⁻¹) ∨ μ = ↑(t ^ S.scale))
    (h : ∀ a b, ∑ c, ∑ d, S.rMatrix n t (b, a) (c, d) * u c d = μ * u a b) :
    (fun I : Fin 2 → Fin (S.dim n) => u (I 0) (I 1)) ∈ S.exteriorRelations n t 2 := by
  refine Submodule.mem_iSup_of_mem (0 : Fin 2) (Submodule.mem_iSup_of_mem (by norm_num)
    (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ ?_)))
  rw [Module.End.mem_eigenspace_iff]
  funext I
  rw [← (finTwoArrowEquiv (Fin (S.dim n))).symm_apply_apply I]
  simpa [braiding_two] using h _ _

/-- A left eigenvector for `-q⁻¹` kills the relations if `q ≠ -q⁻¹`. -/
private theorem word_ne_zero (S : ClassicalSeries) (n : ℕ) (t : kˣ)
    (hq : ((t ^ S.scale : kˣ) : k) ≠ -↑(t ^ S.scale)⁻¹)
    (u : Fin (S.dim n) → Fin (S.dim n) → k)
    (h : ∀ c d, ∑ a, ∑ b, u a b * S.rMatrix n t (b, a) (c, d) = -↑(t ^ S.scale)⁻¹ * u c d)
    {a b : Fin (S.dim n)} (hI : u a b ≠ 0) : S.exteriorWord n t ![a, b] ≠ 0 := by
  intro h0
  let φ : (Fin 2 → Fin (S.dim n)) → k := fun I => u (I 0) (I 1)
  have hle : S.exteriorRelations n t 2 ≤ LinearMap.ker (Fintype.linearCombination k φ) := by
    refine iSup_le fun p => iSup_le fun hp => iSup_le fun μ => iSup_le fun hμ => fun v hv => ?_
    obtain rfl : p = 0 := Fin.ext (by have := p.isLt; simp only [Fin.val_zero]; omega)
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    simp only [smul_eq_mul]
    rw [← (finTwoArrowEquiv (Fin (S.dim n))).symm.sum_comp, Fintype.sum_prod_type]
    simp only [finTwoArrowEquiv_symm_apply]
    refine (mul_eq_zero.1 (?_ : (μ + ↑(t ^ S.scale)⁻¹) * _ = 0)).resolve_left
      fun e => hμ.elim (fun h => h.2 (eq_neg_of_add_eq_zero_left e))
        fun h => hq (h ▸ eq_neg_of_add_eq_zero_left e)
    have e : ∀ a b, μ * v ![a, b] = ∑ c, ∑ d, S.rMatrix n t (b, a) (c, d) * v ![c, d] :=
      fun a b => by rw [← braiding_two S n t hp, hv]; rfl
    calc (μ + ↑(t ^ S.scale)⁻¹) * ∑ a, ∑ b, v ![a, b] * φ ![a, b]
        = ∑ a, ∑ b, (μ * v ![a, b]) * φ ![a, b]
            + ↑(t ^ S.scale)⁻¹ * ∑ a, ∑ b, v ![a, b] * φ ![a, b] := by
          simp only [add_mul, Finset.mul_sum, mul_assoc, Finset.sum_add_distrib]
      _ = ∑ c, ∑ d, v ![c, d] * ∑ a, ∑ b, φ ![a, b] * S.rMatrix n t (b, a) (c, d)
            + ↑(t ^ S.scale)⁻¹ * ∑ a, ∑ b, v ![a, b] * φ ![a, b] := by
          simp only [e, Finset.sum_mul, Finset.mul_sum]
          congr 1
          refine ((Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans (Finset.sum_comm.trans
            (Finset.sum_congr rfl fun c _ =>
              (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm))).trans ?_
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by
          simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, h, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by ring
  have := hle ((Submodule.Quotient.mk_eq_zero _).1 h0)
  exact hI (by simpa [φ, Fintype.linearCombination_apply_single] using this)

/-- The indicator of two letters is their word. -/
private theorem single_eq {N : ℕ} (a b : Fin N) :
    (Pi.single (![a, b] : Fin 2 → Fin N) (1 : k)) =
      fun I => Matrix.single a b (1 : k) (I 0) (I 1) := by
  funext I
  simp [Pi.single_apply, Matrix.single, funext_iff, Fin.forall_fin_two, eq_comm]

/-- The first exterior power is the vector space. -/
theorem finrank_degree_one (S : ClassicalSeries) (n : ℕ) (t : kˣ) :
    Module.finrank k (S.ExteriorPower n t 1) = S.dim n := by
  have h : S.exteriorRelations n t 1 = ⊥ :=
    le_bot_iff.1 (iSup_le fun p => iSup_le fun hp => absurd hp (by omega))
  rw [(Submodule.quotEquivOfEqBot _ h).finrank_eq]
  simp

/-- The entries for `sl_2`. -/
private theorem A_entry (t : kˣ) (a b c d : Fin 2) : rMatrix A 2 t (a, b) (c, d) =
    (if c = a ∧ d = b then (if a = b then (t : k) else 1) else 0) +
      (if c = b ∧ d = a then (if b < a then (t : k) - ↑t⁻¹ else 0) else 0) :=
  rMatrix_A_apply t a b c d

/-- In `sl_2` the squares vanish, `e₁ e₀ = -q e₀ e₁`, and `e₀ e₁` survives. -/
theorem A_two_words (t : kˣ) :
    exteriorWord A 2 t (![0, 0] : Fin 2 → Fin 2) = 0 ∧
    exteriorWord A 2 t (![1, 1] : Fin 2 → Fin 2) = 0 ∧
    exteriorWord A 2 t (![1, 0] : Fin 2 → Fin 2) =
      -((t : k) • exteriorWord A 2 t (![0, 1] : Fin 2 → Fin 2)) ∧
    exteriorWord A 2 t (![0, 1] : Fin 2 → Fin 2) ≠ 0 := by
  have rel : ∀ u : Fin 2 → Fin 2 → k,
      (∀ a b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, rMatrix A 2 t (b, a) (c, d) * u c d =
        (t : k) * u a b) →
      (fun I : Fin 2 → Fin 2 => u (I 0) (I 1)) ∈ A.exteriorRelations 2 t 2 :=
    fun u hu => mem_relations A 2 t u _ (Or.inr (by simp [scale])) hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (Submodule.Quotient.mk_eq_zero _).2
      (single_eq (k := k) (0 : Fin 2) 0 ▸ rel _ fun a b => ?_)
    simp only [A_entry, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp
  · refine (Submodule.Quotient.mk_eq_zero _).2
      (single_eq (k := k) (1 : Fin 2) 1 ▸ rel _ fun a b => ?_)
    simp only [A_entry, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp
  · rw [eq_neg_iff_add_eq_zero]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have h := rel !![0, (t : k); 1, 0] fun a b => by
      simp only [A_entry, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp <;> (field_simp; ring)
    have e : ((Pi.single ![1, 0] 1 : (Fin 2 → Fin 2) → k) +
        (t : k) • (Pi.single ![0, 1] 1 : (Fin 2 → Fin 2) → k)) =
          fun I => !![0, (t : k); 1, 0] (I 0) (I 1) := by
      funext I
      obtain ⟨⟨a, b⟩, rfl⟩ := (finTwoArrowEquiv (Fin 2)).symm.surjective I
      fin_cases a <;> fin_cases b <;> simp [funext_iff, Fin.forall_fin_two]
    show (Pi.single ![1, 0] 1 : (Fin 2 → Fin 2) → k) + _ ∈ _
    exact Eq.mpr (congrArg (· ∈ A.exteriorRelations 2 t 2) e) h
  · intro h0
    obtain ⟨φ, hφ⟩ := exists_topForm_A (n := 2) (t := t)
    have e : (![0, 1] : Fin 2 → Fin 2) = id := by decide
    have h1 := (congrArg φ h0).symm.trans (hφ _)
    refine zero_ne_one ((map_zero φ).symm.trans (h1.trans ?_))
    exact (congrArg (QuantumGroup.FRT.signCoeff t⁻¹) e).trans (QuantumGroup.FRT.signCoeff_id _)

/-- The case `q = 2`: `e₀ e₁` survives. -/
theorem A_two_word_ne_zero_two : exteriorWord A 2 two (![0, 1] : Fin 2 → Fin 2) ≠ 0 :=
  (A_two_words two).2.2.2

/-- The value of an entry. -/
private theorem entry (S : ClassicalSeries) (n : ℕ) (t : kˣ)
    (x y : Fin (S.dim n) × Fin (S.dim n)) : S.rMatrix n t x y =
    (if y.1 = x.1 ∧ y.2 = x.2 then
      if x.1 = x.2 then (if S ≠ A ∧ x.1 = x.1.rev then 1 else ((t ^ S.scale : kˣ) : k))
      else (if S ≠ A ∧ x.2 = x.1.rev then (↑(t ^ S.scale)⁻¹ : k) else 1)
    else 0) +
    (if y.1 < x.1 ∧ x.2 = y.1 ∧ y.2 = x.1 then ((t ^ S.scale : kˣ) : k) - ↑(t ^ S.scale)⁻¹ else 0) -
    (if S ≠ A ∧ y.1 < x.1 ∧ x.2 = x.1.rev ∧ y.2 = y.1.rev then
      (((t ^ S.scale : kˣ) : k) - ↑(t ^ S.scale)⁻¹) *
        ((t ^ (S.rhoExponent n x.1 - S.rhoExponent n y.1) : kˣ) : k) *
        (S.formSign n x.1 * S.formSign n y.1)
    else 0) :=
  rfl

/-- The case `q = 2` of `sl_2`. -/
theorem A_two_words_two :
    exteriorWord A 2 two (![0, 0] : Fin 2 → Fin 2) = 0 ∧
    exteriorWord A 2 two (![1, 0] : Fin 2 → Fin 2) =
      -((2 : ℚ) • exteriorWord A 2 two (![0, 1] : Fin 2 → Fin 2)) := by
  obtain ⟨h00, -, h10, -⟩ := A_two_words two
  exact ⟨h00, h10⟩

/-- The entries for `so_3`. -/
private theorem B_entry (t : kˣ) (i j a b : Fin 3) : rMatrix B 1 t (i, j) (a, b) =
    (if a = i ∧ b = j then
      if i = j then (if i = i.rev then 1 else (t : k) ^ 2)
      else (if j = i.rev then ((t : k) ^ 2)⁻¹ else 1) else 0) +
    (if a < i ∧ j = a ∧ b = i then (t : k) ^ 2 - ((t : k) ^ 2)⁻¹ else 0) -
    (if a < i ∧ j = i.rev ∧ b = a.rev then ((t : k) ^ 2 - ((t : k) ^ 2)⁻¹) *
      (t : k) ^ ((![1, 0, -1] : Fin 3 → ℤ) i - (![1, 0, -1] : Fin 3 → ℤ) a) else 0) := by
  refine (entry B 1 t (i, j) (a, b)).trans ?_
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [scale, rhoExponent, formSign, dim, Fin.rev, zpow_neg]

/-- In `so_3` the product of the first and the last letter survives. -/
theorem B_one_word_ne_zero (t : kˣ) (hq : (t : k) ^ 4 ≠ -1) :
    exteriorWord B 1 t (![0, 2] : Fin 2 → Fin 3) ≠ 0 := by
  refine word_ne_zero B 1 t (fun h => hq (by
      have := t.ne_zero
      simp [scale] at h
      field_simp at h
      linear_combination h))
    (!![0, 0, 1; 0, (t : k) - (t : k)⁻¹, 0; -1, 0, 0] : Matrix (Fin 3) (Fin 3) k) ?_
    (a := (0 : Fin 3)) (b := (2 : Fin 3)) (by simp)
  show ∀ c d : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, _ * rMatrix B 1 t (b, a) (c, d) = _
  intro c d
  simp only [B_entry, Fin.sum_univ_three]
  have ht : (t : k) ≠ 0 := t.ne_zero
  fin_cases c <;> fin_cases d <;>
    simp [scale, zpow_neg, Fin.rev] <;>
    field_simp <;> ring

/-- The case `t = 2` of `so_3`. -/
theorem B_one_word_two : exteriorWord B 1 two (![0, 2] : Fin 2 → Fin 3) ≠ 0 :=
  B_one_word_ne_zero two (by norm_num [two])

/-- The entries for `sp_2` at parameter two. -/
private theorem C_entry (i j a b : Fin 2) : rMatrix C 1 two (i, j) (a, b) =
    if (i, j) = (a, b) then (if i = j then 2 else 1 / 2)
    else if (i, j) = (1, 0) ∧ (a, b) = (0, 1) then 15 / 8 else 0 := by
  refine (entry C 1 two (i, j) (a, b)).trans ?_
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [scale, rhoExponent, formSign, dim, two, Fin.rev, zpow_neg] <;> norm_num

/-- In `sp_2` the squares vanish, `e₁ e₀ = -4 e₀ e₁` at `q = 2`, and `e₀ e₁` survives. -/
theorem C_one_words_two :
    exteriorWord C 1 two (![0, 0] : Fin 2 → Fin 2) = 0 ∧
    exteriorWord C 1 two (![1, 1] : Fin 2 → Fin 2) = 0 ∧
    exteriorWord C 1 two (![1, 0] : Fin 2 → Fin 2) =
      -((4 : ℚ) • exteriorWord C 1 two (![0, 1] : Fin 2 → Fin 2)) ∧
    exteriorWord C 1 two (![0, 1] : Fin 2 → Fin 2) ≠ 0 := by
  have rel : ∀ u : Fin 2 → Fin 2 → ℚ,
      (∀ a b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, rMatrix C 1 two (b, a) (c, d) * u c d =
        2 * u a b) →
      (fun I : Fin 2 → Fin 2 => u (I 0) (I 1)) ∈ C.exteriorRelations 1 two 2 :=
    fun u hu => mem_relations C 1 two u _ (Or.inr (by simp [scale, two])) hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (Submodule.Quotient.mk_eq_zero _).2
      (single_eq (k := ℚ) (0 : Fin 2) 0 ▸ rel _ fun a b => ?_)
    simp only [C_entry, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp
  · refine (Submodule.Quotient.mk_eq_zero _).2
      (single_eq (k := ℚ) (1 : Fin 2) 1 ▸ rel _ fun a b => ?_)
    simp only [C_entry, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp
  · rw [eq_neg_iff_add_eq_zero]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have h := rel !![0, 4; 1, 0] fun a b => by
      simp only [C_entry, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> norm_num
    have e : ((Pi.single ![1, 0] 1 : (Fin 2 → Fin 2) → ℚ) +
        (4 : ℚ) • (Pi.single ![0, 1] 1 : (Fin 2 → Fin 2) → ℚ)) =
          fun I => !![0, (4 : ℚ); 1, 0] (I 0) (I 1) := by
      funext I
      obtain ⟨⟨a, b⟩, rfl⟩ := (finTwoArrowEquiv (Fin 2)).symm.surjective I
      fin_cases a <;> fin_cases b <;> simp [funext_iff, Fin.forall_fin_two]
    show (Pi.single ![1, 0] 1 : (Fin 2 → Fin 2) → ℚ) + _ ∈ _
    exact Eq.mpr (congrArg (· ∈ C.exteriorRelations 1 two 2) e) h
  · intro h0
    let φ : (Fin 2 → Fin (C.dim 1)) → ℚ := fun I =>
      (!![0, 1; -4, 0] : Matrix (Fin 2) (Fin 2) ℚ) (I 0) (I 1)
    have hle : C.exteriorRelations 1 two 2 ≤ LinearMap.ker (Fintype.linearCombination ℚ φ) := by
      refine iSup_le fun p => iSup_le fun hp => iSup_le fun μ => iSup_le fun hμ => fun v hv => ?_
      obtain rfl : p = 0 := Fin.ext (by have := p.isLt; simp only [Fin.val_zero]; omega)
      rw [Module.End.mem_eigenspace_iff] at hv
      obtain rfl : μ = 2 := by simpa [scale, two] using hμ
      have e := (braiding_two C 1 two hp v (0 : Fin 2) (1 : Fin 2)).symm.trans (congrFun hv _)
      change ∑ c : Fin 2, ∑ d : Fin 2, rMatrix C 1 two ((1 : Fin 2), (0 : Fin 2)) (c, d) *
        v ![c, d] = 2 * v ![(0 : Fin 2), (1 : Fin 2)] at e
      simp [C_entry, Fin.sum_univ_two] at e
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
      refine ((finTwoArrowEquiv (Fin (C.dim 1))).symm.sum_comp _).symm.trans ?_
      rw [Fintype.sum_prod_type]
      change ∑ a : Fin 2, ∑ b : Fin 2, v ![a, b] * φ ![a, b] = 0
      simp [φ, Fin.sum_univ_two]
      linarith
    have := hle ((Submodule.Quotient.mk_eq_zero _).1 h0)
    rw [LinearMap.mem_ker] at this
    refine one_ne_zero (α := ℚ) (Eq.trans ?_ this)
    exact ((Fintype.linearCombination_apply_single ℚ φ _ _).trans (by simp [φ])).symm

/-- In `sp_2` the top quantum exterior power is a line. -/
theorem C_one_finrank_two :
    Module.finrank ℚ (C.ExteriorPower 1 two (C.dim 1)) = 1 := by
  obtain ⟨h00, h11, h10, h01⟩ := C_one_words_two
  refine finrank_eq_one _ h01 fun v => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine ⟨x (![0, 1] : Fin 2 → Fin 2) - 4 * x (![1, 0] : Fin 2 → Fin 2), ?_⟩
  have hx : x = ∑ a : Fin 2, ∑ b : Fin 2,
      x (![a, b] : Fin 2 → Fin 2) • (Pi.single ![a, b] 1 : (Fin 2 → Fin 2) → ℚ) := by
    funext J
    obtain ⟨⟨a, b⟩, rfl⟩ := (finTwoArrowEquiv (Fin 2)).symm.surjective J
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, funext_iff, Fin.forall_fin_two]
  conv_rhs => rw [hx]
  simp only [Fin.sum_univ_two]
  change _ = x _ • exteriorWord C 1 two _ + x _ • exteriorWord C 1 two _ +
    (x _ • exteriorWord C 1 two _ + x _ • exteriorWord C 1 two _)
  erw [h00, h11, h10]
  have aux : ∀ (w : C.ExteriorPower 1 two (C.dim 1)) (a b c d : ℚ),
      (b - 4 * c) • w = a • 0 + b • w + (c • -((4 : ℚ) • w) + d • 0) := fun w a b c d => by module
  exact aux _ _ _ _ _

/-- The quantum determinant of `sp_2` at `q = 2`. -/
theorem C_one_determinant_two :
    IsQuantumDeterminant C 1 two
      (FRTBialgebra.gen (rMatrix C 1 two) (0 : Fin 2) (0 : Fin 2) *
          FRTBialgebra.gen (rMatrix C 1 two) (1 : Fin 2) (1 : Fin 2) -
        (4 : ℚ) • (FRTBialgebra.gen (rMatrix C 1 two) (0 : Fin 2) (1 : Fin 2) *
          FRTBialgebra.gen (rMatrix C 1 two) (1 : Fin 2) (0 : Fin 2))) := by
  refine ⟨C_one_finrank_two, ?_⟩
  obtain ⟨h00, h11, h10, -⟩ := C_one_words_two
  let T : Fin 2 → Fin 2 → FRTBialgebra (rMatrix C 1 two) := FRTBialgebra.gen (rMatrix C 1 two)
  have rel : ∀ i j m l : Fin 2,
      ∑ a : Fin 2, ∑ b : Fin 2, rMatrix C 1 two (i, j) (a, b) • (T a m * T b l) =
        ∑ a : Fin 2, ∑ b : Fin 2, rMatrix C 1 two (a, b) (m, l) • (T j b * T i a) :=
    FRTBialgebra.isRTT_gen (rMatrix C 1 two)
  have r0 := rel 0 0 0 1
  have r1 := rel 1 1 0 1
  have r2 := rel 1 0 0 1
  have r3 := rel 0 1 0 1
  simp [C_entry, Fin.sum_univ_two] at r0 r1 r2 r3
  have e0 : T 0 0 * T 0 1 - (4 : ℚ) • (T 0 1 * T 0 0) = 0 := by
    linear_combination (norm := module) (8 : ℚ) • r0
  have e1 : T 1 0 * T 1 1 - (4 : ℚ) • (T 1 1 * T 1 0) = 0 := by
    linear_combination (norm := module) (8 : ℚ) • r1
  have e2 : T 1 0 * T 0 1 - (4 : ℚ) • (T 1 1 * T 0 0) =
      -((4 : ℚ) • (T 0 0 * T 1 1 - (4 : ℚ) • (T 0 1 * T 1 0))) := by
    linear_combination (norm := module) (8 : ℚ) • r3 + (32 : ℚ) • r2
  have key : ∀ a b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
      (T a c * T b d) ⊗ₜ[ℚ] exteriorWord C 1 two (![c, d] : Fin 2 → Fin 2) =
      (T 0 0 * T 1 1 - (4 : ℚ) • (T 0 1 * T 1 0)) ⊗ₜ[ℚ]
        exteriorWord C 1 two (![a, b] : Fin 2 → Fin 2) := fun a b => by
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_two, h00, h11, h10, TensorProduct.tmul_neg,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← sub_eq_add_neg,
        ← TensorProduct.sub_tmul]
    all_goals simp [e0, e1, e2, TensorProduct.neg_tmul]
  intro I
  obtain ⟨c, rfl⟩ := (finTwoArrowEquiv (Fin 2)).symm.surjective I
  refine ((finTwoArrowEquiv (Fin (C.dim 1))).symm.sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (key c.1 c.2)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change (List.ofFn fun p : Fin 2 =>
    T ((![c.1, c.2] : Fin 2 → Fin 2) p) ((![a, b] : Fin 2 → Fin 2) p)).prod ⊗ₜ[ℚ] _ = _
  simp [List.ofFn_succ]
  rfl

/-- The entries for `so_2` at two in the field with five elements. -/
private theorem D_entry (i j a b : Fin 2) : rMatrix ClassicalSeries.D 1 twoFive (i, j) (a, b) =
    if (i, j) = (a, b) then (if i = j then 2 else 3) else 0 := by
  refine (entry ClassicalSeries.D 1 twoFive (i, j) (a, b)).trans ?_
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [scale, rhoExponent, formSign, dim, twoFive, Fin.rev] <;> decide

/-- At `q ^ 2 = -1` every product of two letters of `so_2` is a relation. -/
private theorem D_one_relations (u : (Fin 2 → Fin 2) → ZMod 5) :
    u ∈ exteriorRelations ClassicalSeries.D 1 twoFive 2 := by
  have rel : ∀ (μ : ZMod 5) (u : Fin 2 → Fin 2 → ZMod 5), (μ = 2 ∨ μ = 3) →
      (∀ a b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        rMatrix ClassicalSeries.D 1 twoFive (b, a) (c, d) * u c d = μ * u a b) →
      (fun I : Fin 2 → Fin 2 => u (I 0) (I 1)) ∈
        exteriorRelations ClassicalSeries.D 1 twoFive 2 := fun μ u hμ hu =>
    mem_relations ClassicalSeries.D 1 twoFive u μ
      (by rcases hμ with rfl | rfl <;> simp [scale, twoFive] <;> decide) hu
  have h0 := rel 2 !![1, 0; 0, 0] (Or.inl rfl) fun a b => by
    simp only [D_entry, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp
  have h1 := rel 2 !![0, 0; 0, 1] (Or.inl rfl) fun a b => by
    simp only [D_entry, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp
  have hs := rel 3 !![0, 1; 1, 0] (Or.inr rfl) fun a b => by
    simp only [D_entry, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp
  have ha := rel 2 !![0, 1; -1, 0] (Or.inl rfl) fun a b => by
    simp only [D_entry, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp <;> decide
  have key : ((u ![0, 0] • fun I => !![(1 : ZMod 5), 0; 0, 0] (I 0) (I 1)) +
      (u ![1, 1] • fun I => !![(0 : ZMod 5), 0; 0, 1] (I 0) (I 1))) +
      ((3 * (u ![0, 1] + u ![1, 0])) • (fun I => !![(0 : ZMod 5), 1; 1, 0] (I 0) (I 1)) +
      (3 * (u ![0, 1] - u ![1, 0])) • fun I => !![(0 : ZMod 5), 1; -1, 0] (I 0) (I 1)) = u := by
    have h6 : (6 : ZMod 5) = 1 := by decide
    funext J
    obtain ⟨⟨a, b⟩, rfl⟩ := (finTwoArrowEquiv (Fin 2)).symm.surjective J
    fin_cases a <;> fin_cases b <;> simp <;> ring_nf <;> simp [h6]
  exact (congrArg (· ∈ exteriorRelations ClassicalSeries.D 1 twoFive 2) key).mp
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ (u ![0, 0]) h0)
      (Submodule.smul_mem _ (u ![1, 1]) h1)) (Submodule.add_mem _
      (Submodule.smul_mem _ (3 * (u ![0, 1] + u ![1, 0])) hs)
      (Submodule.smul_mem _ (3 * (u ![0, 1] - u ![1, 0])) ha)))

/-- In `so_2` at `q ^ 2 = -1` the word of the two letters vanishes: the form gives a relation. -/
theorem D_one_word_twoFive :
    exteriorWord ClassicalSeries.D 1 twoFive (![0, 1] : Fin 2 → Fin 2) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (D_one_relations _)

/-- For `so_2` at `q ^ 2 = -1` every product of two letters vanishes, so there is no quantum
determinant. -/
theorem D_one_no_determinant_twoFive :
    ¬ ∃ E, IsQuantumDeterminant ClassicalSeries.D 1 twoFive E := by
  rintro ⟨E, hE, -⟩
  have : Subsingleton (ExteriorPower ClassicalSeries.D 1 twoFive (ClassicalSeries.D.dim 1)) :=
    ⟨fun x y => by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact (Submodule.Quotient.eq _).2 (D_one_relations _)⟩
  rw [Module.finrank_zero_of_subsingleton] at hE
  exact zero_ne_one hE

/-- The value of a homomorphism on the coaction. -/
private theorem apply_coaction (S : ClassicalSeries) (n : ℕ) (t : kˣ)
    {D : FRTBialgebra (S.rMatrix n t)} (hD : S.IsQuantumDeterminant n t D)
    (f : FRTBialgebra (S.rMatrix n t) →ₗ[k] k) (I : Fin (S.dim n) → Fin (S.dim n)) :
    ∑ J, f (wordMatrix (FRTBialgebra.gen (S.rMatrix n t)) (S.dim n) I J) • S.exteriorWord n t J =
      f D • S.exteriorWord n t I := by
  simpa using congrArg (fun z => TensorProduct.lid k _ (f.rTensor _ z)) (hD.2 I)

/-- A scalar matrix `c` sends every quantum determinant to `c ^ N`. -/
private theorem apply_determinant (S : ClassicalSeries) (n : ℕ) (t : kˣ) (c : k)
    {D : FRTBialgebra (S.rMatrix n t)} (hD : S.IsQuantumDeterminant n t D)
    (f : FRTBialgebra (S.rMatrix n t) →ₐ[k] k)
    (hf : ∀ i j, f (FRTBialgebra.gen (S.rMatrix n t) i j) = if i = j then c else 0) :
    f D = c ^ S.dim n := by
  obtain ⟨I, hI⟩ : ∃ I, S.exteriorWord n t (m := S.dim n) I ≠ 0 := by
    by_contra! h
    have hs : ∀ v : S.ExteriorPower n t (S.dim n), v = 0 := fun v => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      rw [← Finset.univ_sum_single x, ← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_eq_zero fun I _ => ?_
      rw [show Pi.single I (x I) = x I • Pi.single I (1 : k) by simp [← Pi.single_smul], map_smul]
      exact (congrArg (x I • ·) (h I)).trans (smul_zero _)
    have : Subsingleton (S.ExteriorPower n t (S.dim n)) := ⟨fun a b => by rw [hs a, hs b]⟩
    exact zero_ne_one ((Module.finrank_zero_of_subsingleton).symm.trans hD.1)
  have h := apply_coaction S n t hD f.toLinearMap I
  rw [Finset.sum_eq_single I] at h
  · have e : f (wordMatrix (FRTBialgebra.gen (S.rMatrix n t)) (S.dim n) I I) = c ^ S.dim n := by
      simp [wordMatrix_apply, map_list_prod, List.map_ofFn, Function.comp_def, hf]
    exact ((smul_left_injective k hI) h).symm.trans e
  · intro J _ hJ
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hJ
    simp only [AlgHom.toLinearMap_apply, wordMatrix_apply, map_list_prod, List.map_ofFn]
    rw [List.prod_eq_zero, zero_smul]
    exact List.mem_ofFn.2 ⟨p, by simp [hf, Ne.symm hp]⟩
  · simp

/-- Every quantum determinant has counit `1`. -/
theorem counit_determinant (S : ClassicalSeries) (n : ℕ) (t : kˣ)
    {D : FRTBialgebra (S.rMatrix n t)} (hD : S.IsQuantumDeterminant n t D) :
    Coalgebra.counit (R := k) D = 1 := by
  simpa using apply_determinant S n t 1 hD (Bialgebra.counitAlgHom k _)
    (fun i j => FRTBialgebra.counit_gen _ i j)

/-- The determinant of `sl_2`. -/
theorem A_two_determinant (t : kˣ) :
    IsQuantumDeterminant A 2 t
      (FRTBialgebra.gen (rMatrix A 2 t) (0 : Fin 2) (0 : Fin 2) *
          FRTBialgebra.gen (rMatrix A 2 t) (1 : Fin 2) (1 : Fin 2) -
        (t : k) • (FRTBialgebra.gen (rMatrix A 2 t) (0 : Fin 2) (1 : Fin 2) *
          FRTBialgebra.gen (rMatrix A 2 t) (1 : Fin 2) (0 : Fin 2))) := by
  refine ⟨finrank_exteriorPower_A, ?_⟩
  obtain ⟨h00, h11, h10, -⟩ := A_two_words t
  let T : Fin 2 → Fin 2 → FRTBialgebra (rMatrix A 2 t) := FRTBialgebra.gen (rMatrix A 2 t)
  have rel : ∀ i j m l : Fin 2,
      ∑ a : Fin 2, ∑ b : Fin 2, rMatrix A 2 t (i, j) (a, b) • (T a m * T b l) =
        ∑ a : Fin 2, ∑ b : Fin 2, rMatrix A 2 t (a, b) (m, l) • (T j b * T i a) :=
    FRTBialgebra.isRTT_gen (rMatrix A 2 t)
  have r0 := rel 0 0 0 1
  have r1 := rel 1 1 0 1
  have r2 := rel 1 0 0 1
  have r3 := rel 0 1 0 1
  simp [A_entry, Fin.sum_univ_two] at r0 r1 r2 r3
  have ht0 : (t : k) ≠ 0 := t.ne_zero
  have e0 : T 0 0 * T 0 1 - (t : k) • (T 0 1 * T 0 0) = 0 := by
    rw [show T 0 1 * T 0 0 = (t : k)⁻¹ • (T 0 0 * T 0 1) by
      linear_combination (norm := module) -r0, smul_inv_smul₀ ht0, sub_self]
  have e1 : T 1 0 * T 1 1 - (t : k) • (T 1 1 * T 1 0) = 0 := by
    rw [show T 1 1 * T 1 0 = (t : k)⁻¹ • (T 1 0 * T 1 1) by
      linear_combination (norm := module) -r1, smul_inv_smul₀ ht0, sub_self]
  have e2 : T 1 0 * T 0 1 - (t : k) • (T 1 1 * T 0 0) =
      -((t : k) • (T 0 0 * T 1 1 - (t : k) • (T 0 1 * T 1 0))) := by
    rw [show T 1 1 * T 0 0 = T 0 0 * T 1 1 - ((t : k) - (t : k)⁻¹) • (T 1 0 * T 0 1) by
        linear_combination (norm := module) -r3,
      show T 1 0 * T 0 1 = T 0 1 * T 1 0 by linear_combination (norm := module) r2,
      smul_sub, smul_sub, smul_smul, smul_smul, mul_sub, mul_inv_cancel₀ ht0]
    module
  have key : ∀ a b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
      (T a c * T b d) ⊗ₜ[k] exteriorWord A 2 t (![c, d] : Fin 2 → Fin 2) =
      (T 0 0 * T 1 1 - (t : k) • (T 0 1 * T 1 0)) ⊗ₜ[k]
        exteriorWord A 2 t (![a, b] : Fin 2 → Fin 2) := fun a b => by
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_two, h00, h11, h10, TensorProduct.tmul_neg,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← sub_eq_add_neg,
        ← TensorProduct.sub_tmul]
    all_goals simp [e0, e1, e2, TensorProduct.neg_tmul]
  intro I
  obtain ⟨c, rfl⟩ := (finTwoArrowEquiv (Fin 2)).symm.surjective I
  refine ((finTwoArrowEquiv (Fin (A.dim 2))).symm.sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (key c.1 c.2)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change (List.ofFn fun p : Fin 2 =>
    T ((![c.1, c.2] : Fin 2 → Fin 2) p) ((![a, b] : Fin 2 → Fin 2) p)).prod ⊗ₜ[k] _ = _
  simp [List.ofFn_succ]
  rfl

/-- `1` is no quantum determinant of `sl_2`. -/
theorem one_not_determinant (t : kˣ) :
    ¬ IsQuantumDeterminant A 2 t (1 : FRTBialgebra (rMatrix A 2 t)) := by
  intro h
  let f : FRTBialgebra (rMatrix A 2 t) →ₐ[k] k :=
    FRTBialgebra.lift 0 (fun i j m l => by simp)
  have e := apply_determinant A 2 t 0 h f
    (fun i j => (FRTBialgebra.lift_gen _ _ i j).trans (by simp))
  rw [map_one] at e
  simp [dim] at e

/-- The unit matrix is a point of every quotient. -/
theorem exists_point_one (S : ClassicalSeries) (n : ℕ) (t : kˣ) :
    ∃ f : S.CoordinateAlgebra n t →ₐ[k] k,
      ∀ i j, f (CoordinateAlgebra.gen S n t i j) = if i = j then 1 else 0 := by
  let M : Matrix (Fin (S.dim n)) (Fin (S.dim n)) k :=
    Matrix.of fun i j => if j = i.rev then (S.formMatrix n t j i)⁻¹ else 0
  have hs : ∀ i, (S.formSign n i : k) ≠ 0 := fun i => by unfold formSign; split_ifs <;> simp
  have hM : IsUnit (S.formMatrix n t).det := by
    refine Matrix.isUnit_det_of_right_inverse (B := M) (Matrix.ext fun i j => ?_)
    rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
    · rcases eq_or_ne i j with rfl | e
      · simp [M, formMatrix]
        field_simp [hs]
      · simp [M, formMatrix, e, Ne.symm e]
    · intro l _ hl
      simp [formMatrix, hl]
    · simp
  have hε : ∀ X : Matrix (Fin (S.dim n)) (Fin (S.dim n)) k,
      (X.map (algebraMap k (FRTBialgebra (S.rMatrix n t)))).map
        (Bialgebra.counitAlgHom k (FRTBialgebra (S.rMatrix n t))) = X := fun X => by
    ext i j; simp
  have hT : (FRTBialgebra.gen (S.rMatrix n t)).map
      (Bialgebra.counitAlgHom k (FRTBialgebra (S.rMatrix n t))) = 1 := by
    ext i j
    simpa [Matrix.one_apply] using FRTBialgebra.counit_gen (S.rMatrix n t) i j
  refine ⟨RingQuot.liftAlgHom k ⟨Bialgebra.counitAlgHom k _, ?_⟩, fun i j =>
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FRTBialgebra.counit_gen _ i j)⟩
  rintro x y (⟨-, hx, rfl⟩ | ⟨-, i, j, rfl, rfl⟩ | ⟨-, i, j, rfl, rfl⟩)
  · simpa using counit_determinant S n t hx
  all_goals
    refine congrFun (congrFun (?_ : Matrix.map _ (Bialgebra.counitAlgHom k _) =
      Matrix.map _ (Bialgebra.counitAlgHom k _)) i) j
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hT, hε, hε,
      Matrix.transpose_one, Matrix.map_one _ (map_zero _) (map_one _)]
    simp [Matrix.mul_nonsing_inv _ hM]

/-- The quantum determinant of `sl_2` is `1` in the quotient. -/
theorem A_two_relation (t : kˣ) :
    CoordinateAlgebra.gen A 2 t (0 : Fin 2) (0 : Fin 2) *
        CoordinateAlgebra.gen A 2 t (1 : Fin 2) (1 : Fin 2) -
      (t : k) • (CoordinateAlgebra.gen A 2 t (0 : Fin 2) (1 : Fin 2) *
        CoordinateAlgebra.gen A 2 t (1 : Fin 2) (0 : Fin 2)) = 1 := by
  have h : CoordinateAlgebra.mk A 2 t _ = CoordinateAlgebra.mk A 2 t 1 :=
    RingQuot.mkAlgHom_rel k (Or.inl ⟨by decide, A_two_determinant t, rfl⟩)
  simp only [map_sub, map_smul, map_mul, map_one] at h
  exact h

/-- The metric relation of `sp_2`. -/
theorem C_one_relation (t : kˣ) :
    CoordinateAlgebra.gen C 1 t (0 : Fin 2) (0 : Fin 2) *
        CoordinateAlgebra.gen C 1 t (1 : Fin 2) (1 : Fin 2) -
      (t : k) ^ 2 • (CoordinateAlgebra.gen C 1 t (0 : Fin 2) (1 : Fin 2) *
        CoordinateAlgebra.gen C 1 t (1 : Fin 2) (0 : Fin 2)) = 1 := by
  have hF : C.formMatrix 1 t = (!![0, (t : k)⁻¹; -(t : k), 0] : Matrix (Fin 2) (Fin 2) k) :=
    Matrix.ext fun i j => by
      refine (show C.formMatrix 1 t i j = if j = i.rev then
        C.formSign 1 i * ((t ^ C.rhoExponent 1 j : kˣ) : k) else 0 from rfl).trans ?_
      fin_cases i <;> fin_cases j <;> simp [rhoExponent, formSign, dim, Fin.rev, zpow_neg]
  have hi : (C.formMatrix 1 t)⁻¹ =
      (!![0, -(t : k)⁻¹; (t : k), 0] : Matrix (Fin 2) (Fin 2) k) := by
    rw [hF]
    refine Matrix.inv_eq_right_inv
      (B := (!![0, -(t : k)⁻¹; (t : k), 0] : Matrix (Fin 2) (Fin 2) k))
      (show (!![0, (t : k)⁻¹; -(t : k), 0] : Matrix (Fin 2) (Fin 2) k) *
        !![0, -(t : k)⁻¹; (t : k), 0] = 1 from ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  let T : Matrix (Fin 2) (Fin 2) (FRTBialgebra (rMatrix C 1 t)) := FRTBialgebra.gen (rMatrix C 1 t)
  let c := algebraMap k (FRTBialgebra (rMatrix C 1 t))
  have h : CoordinateAlgebra.mk C 1 t ((T * (!![0, (t : k)⁻¹; -(t : k), 0]).map c * T.transpose *
      (!![0, -(t : k)⁻¹; (t : k), 0]).map c) 0 0) = CoordinateAlgebra.mk C 1 t 1 :=
    RingQuot.mkAlgHom_rel k (Or.inr (Or.inl ⟨by decide, (0 : Fin 2), (0 : Fin 2),
      by rw [hi, hF]; rfl, rfl⟩))
  have hT : ∀ i j : Fin 2, CoordinateAlgebra.mk C 1 t (T i j) = CoordinateAlgebra.gen C 1 t i j :=
    fun _ _ => rfl
  simp [c, hT, Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one] at h
  simp [sub_eq_add_neg, smul_smul, sq] at h ⊢
  rw [add_comm] at h
  exact h

/-- The metric relation of `so_2`. -/
theorem D_one_relation (t : kˣ) :
    CoordinateAlgebra.gen ClassicalSeries.D 1 t (0 : Fin 2) (0 : Fin 2) *
        CoordinateAlgebra.gen ClassicalSeries.D 1 t (1 : Fin 2) (1 : Fin 2) +
      CoordinateAlgebra.gen ClassicalSeries.D 1 t (0 : Fin 2) (1 : Fin 2) *
        CoordinateAlgebra.gen ClassicalSeries.D 1 t (1 : Fin 2) (0 : Fin 2) = 1 := by
  have hF : formMatrix ClassicalSeries.D 1 t = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) k) :=
    Matrix.ext fun i j => by
      refine (show formMatrix ClassicalSeries.D 1 t i j = if j = i.rev then
        ClassicalSeries.D.formSign 1 i * ((t ^ ClassicalSeries.D.rhoExponent 1 j : kˣ) : k) else 0
          from rfl).trans ?_
      fin_cases i <;> fin_cases j <;> simp [rhoExponent, formSign, dim, Fin.rev]
  have hi : (formMatrix ClassicalSeries.D 1 t)⁻¹ =
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) k) := by
    rw [hF]
    refine Matrix.inv_eq_right_inv (B := (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) k))
      (show (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) k) * !![0, 1; 1, 0] = 1 from ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  let T : Matrix (Fin 2) (Fin 2) (FRTBialgebra (rMatrix ClassicalSeries.D 1 t)) :=
    FRTBialgebra.gen (rMatrix ClassicalSeries.D 1 t)
  let c := algebraMap k (FRTBialgebra (rMatrix ClassicalSeries.D 1 t))
  have h : CoordinateAlgebra.mk ClassicalSeries.D 1 t
      ((T * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) k).map c * T.transpose *
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) k).map c) 0 0) =
      CoordinateAlgebra.mk ClassicalSeries.D 1 t 1 :=
    RingQuot.mkAlgHom_rel k (Or.inr (Or.inl ⟨by simp, (0 : Fin 2), (0 : Fin 2),
      by rw [hi, hF]; rfl, rfl⟩))
  have hT : ∀ i j : Fin 2, CoordinateAlgebra.mk ClassicalSeries.D 1 t (T i j) =
      CoordinateAlgebra.gen ClassicalSeries.D 1 t i j :=
    fun _ _ => rfl
  simp [c, hT, Matrix.mul_apply, Fin.sum_univ_two] at h
  rw [add_comm] at h
  exact h

/-- The metric relation of `so_3`. -/
theorem B_one_relation (t : kˣ) :
    CoordinateAlgebra.gen B 1 t (0 : Fin 3) (0 : Fin 3) *
        CoordinateAlgebra.gen B 1 t (2 : Fin 3) (2 : Fin 3) +
      (t : k) • (CoordinateAlgebra.gen B 1 t (0 : Fin 3) (1 : Fin 3) *
        CoordinateAlgebra.gen B 1 t (2 : Fin 3) (1 : Fin 3)) +
      (t : k) ^ 2 • (CoordinateAlgebra.gen B 1 t (0 : Fin 3) (2 : Fin 3) *
        CoordinateAlgebra.gen B 1 t (2 : Fin 3) (0 : Fin 3)) = 1 := by
  have hF : B.formMatrix 1 t =
      (!![0, 0, (t : k)⁻¹; 0, 1, 0; (t : k), 0, 0] : Matrix (Fin 3) (Fin 3) k) :=
    Matrix.ext fun i j => by
      refine (show B.formMatrix 1 t i j = if j = i.rev then
        B.formSign 1 i * ((t ^ B.rhoExponent 1 j : kˣ) : k) else 0 from rfl).trans ?_
      fin_cases i <;> fin_cases j <;> simp [rhoExponent, formSign, dim, Fin.rev, zpow_neg]
  have hi : (B.formMatrix 1 t)⁻¹ =
      (!![0, 0, (t : k)⁻¹; 0, 1, 0; (t : k), 0, 0] : Matrix (Fin 3) (Fin 3) k) := by
    rw [hF]
    refine Matrix.inv_eq_right_inv
      (B := (!![0, 0, (t : k)⁻¹; 0, 1, 0; (t : k), 0, 0] : Matrix (Fin 3) (Fin 3) k))
      (show (!![0, 0, (t : k)⁻¹; 0, 1, 0; (t : k), 0, 0] : Matrix (Fin 3) (Fin 3) k) *
        !![0, 0, (t : k)⁻¹; 0, 1, 0; (t : k), 0, 0] = 1 from ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  let T : Matrix (Fin 3) (Fin 3) (FRTBialgebra (rMatrix B 1 t)) := FRTBialgebra.gen (rMatrix B 1 t)
  let c := algebraMap k (FRTBialgebra (rMatrix B 1 t))
  let F : Matrix (Fin 3) (Fin 3) k := !![0, 0, (t : k)⁻¹; 0, 1, 0; (t : k), 0, 0]
  have h : CoordinateAlgebra.mk B 1 t ((T * F.map c * T.transpose * F.map c) 0 0) =
      CoordinateAlgebra.mk B 1 t 1 :=
    RingQuot.mkAlgHom_rel k (Or.inr (Or.inl ⟨by simp, (0 : Fin 3), (0 : Fin 3),
      by rw [hi, hF]; rfl, rfl⟩))
  have hT : ∀ i j : Fin 3, CoordinateAlgebra.mk B 1 t (T i j) = CoordinateAlgebra.gen B 1 t i j :=
    fun _ _ => rfl
  simp [c, F, hT, Matrix.mul_apply, Fin.sum_univ_three, Algebra.algebraMap_eq_smul_one,
    smul_smul, mul_assoc] at h
  refine Eq.trans ?_ h
  simp [sq, add_comm]

/-- The case `t = 2` of the metric relation of `so_2`. -/
theorem D_one_relation_two :
    CoordinateAlgebra.gen ClassicalSeries.D 1 two (0 : Fin 2) (0 : Fin 2) *
        CoordinateAlgebra.gen ClassicalSeries.D 1 two (1 : Fin 2) (1 : Fin 2) +
      CoordinateAlgebra.gen ClassicalSeries.D 1 two (0 : Fin 2) (1 : Fin 2) *
        CoordinateAlgebra.gen ClassicalSeries.D 1 two (1 : Fin 2) (0 : Fin 2) = 1 :=
  D_one_relation two

/-- The case `q = 2` of the determinant relation. -/
theorem A_two_relation_two :
    CoordinateAlgebra.gen A 2 two (0 : Fin 2) (0 : Fin 2) *
        CoordinateAlgebra.gen A 2 two (1 : Fin 2) (1 : Fin 2) -
      (2 : ℚ) • (CoordinateAlgebra.gen A 2 two (0 : Fin 2) (1 : Fin 2) *
        CoordinateAlgebra.gen A 2 two (1 : Fin 2) (0 : Fin 2)) = 1 :=
  A_two_relation two

/-- The unit matrix is a point of the quotient of `sp_2`. -/
theorem C_one_point_two :
    ∃ f : C.CoordinateAlgebra 1 two →ₐ[ℚ] ℚ,
      ∀ i j, f (CoordinateAlgebra.gen C 1 two i j) = if i = j then 1 else 0 :=
  exists_point_one C 1 two

/-- At `t = 1` the quotient of `sp_2` has the relation of `SL₂`. -/
theorem C_one_relation_at_one :
    CoordinateAlgebra.gen C 1 (1 : ℚˣ) (0 : Fin 2) (0 : Fin 2) *
        CoordinateAlgebra.gen C 1 (1 : ℚˣ) (1 : Fin 2) (1 : Fin 2) -
      CoordinateAlgebra.gen C 1 (1 : ℚˣ) (0 : Fin 2) (1 : Fin 2) *
        CoordinateAlgebra.gen C 1 (1 : ℚˣ) (1 : Fin 2) (0 : Fin 2) = 1 := by
  simpa using C_one_relation (1 : ℚˣ)

/-- In `so_3` minus the unit matrix is no point: its determinant is `-1`. -/
theorem B_one_no_point_neg_one (f : B.CoordinateAlgebra 1 two →ₐ[ℚ] ℚ) :
    ¬ ∀ i j, f (CoordinateAlgebra.gen B 1 two i j) = if i = j then -1 else 0 := by
  intro hf
  have ht : ∀ m : ℕ, 0 < m → (two ^ B.scale) ^ m ≠ (1 : ℚˣ) := fun m hm h => by
    have h' : (4 : ℚ) ^ m = 1 := by
      simpa [scale, two, Units.ext_iff, show (2 : ℚ) ^ 2 = 4 by norm_num] using h
    exact absurd h' (one_lt_pow₀ (by norm_num) hm.ne').ne'
  obtain ⟨d, hd⟩ := exists_isVector (k := ℚ) (S := B) (by simp) (n := 1) (t := two)
    (by norm_num [scale, two, Units.ext_iff])
  obtain ⟨D, hD, -⟩ := existsUnique_quantumDeterminant (S := B) (n := 1) (by simp) le_rfl ht hd
    (by simp [formParity])
  have h : CoordinateAlgebra.mk B 1 two D = CoordinateAlgebra.mk B 1 two 1 :=
    RingQuot.mkAlgHom_rel ℚ (Or.inl ⟨by decide, hD, rfl⟩)
  have e := apply_determinant B 1 two (-1) hD (f.comp (CoordinateAlgebra.mk B 1 two)) hf
  rw [AlgHom.comp_apply, h, map_one, map_one] at e
  norm_num [dim] at e

/-- In type `A` the quotient is `O_{q⁻¹}(SL_n)`. -/
theorem A_equiv_oqSL (n : ℕ) (t : kˣ) :
    ∃ e : A.CoordinateAlgebra n t ≃ₐ[k] (OqSL k t⁻¹ (A.dim n)).1,
      ∀ i j, e (CoordinateAlgebra.gen A n t i j) = OqSL.x i j :=
  exists_equiv_oqSL_A

/-- At `q ^ 2 = -1` the top exterior power of `sl_2` is still a line, with its determinant. -/
theorem A_two_relation_twoFive :
    twoFive ^ 2 = -1 ∧ Module.finrank (ZMod 5) (A.ExteriorPower 2 twoFive (A.dim 2)) = 1 ∧
    CoordinateAlgebra.gen A 2 twoFive (0 : Fin 2) (0 : Fin 2) *
        CoordinateAlgebra.gen A 2 twoFive (1 : Fin 2) (1 : Fin 2) -
      (2 : ZMod 5) • (CoordinateAlgebra.gen A 2 twoFive (0 : Fin 2) (1 : Fin 2) *
        CoordinateAlgebra.gen A 2 twoFive (1 : Fin 2) (0 : Fin 2)) = 1 :=
  ⟨by decide, finrank_exteriorPower_A, A_two_relation twoFive⟩

end ClassicalSeries.QuotientSanity

end
