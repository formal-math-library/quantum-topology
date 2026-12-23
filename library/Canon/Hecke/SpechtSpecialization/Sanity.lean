/-
Tests for specialised Specht modules of the Hecke algebra.
-/
import Canon.Hecke.SpechtSpecialization
import Canon.Lemmas.Hecke.SpechtTwoStrands
import Canon.Lemmas.QuantumSchurWeyl.LabellingGeneric
import Canon.RepresentationTheory.Modular.SymmetricGroup.Sanity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for specialised Specht modules

The dimension is that of the Specht module; the diagram with one row labels the module on which
every generator acts as `q` and the diagram with one column the one with `-q⁻¹`, in every degree;
for two strands the row determines the scalar `q`, so the two labels differ.  At generic
parameter every diagram labels the seminormal Specht module, so at `q = 1` the Specht module of
the symmetric group itself, and the hook with three cells labels a plane.
-/

namespace HeckeAlgebraB.SpechtSpecializationSanity

open LaurentPolynomial (eval₂ eval₂_toLaurent eval₂_T eval₂_T_n eval₂_T_neg_n)

variable {n : ℕ} (q : ℂˣ)

/-- A specialised Specht module has the dimension of the Specht module. -/
theorem finrank_eq {μ : YoungDiagram} {hμ : μ.card = n}
    {S : Hopf.FDRep ℂ (HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n)}
    (h : IsSpechtSpecialization q μ hμ S) :
    Module.finrank ℂ S.V = Module.finrank ℚ (μ.spechtSubrep ℚ).toSubmodule := by
  obtain ⟨-, M, -, hw⟩ := h
  obtain ⟨P, h1, h2, h3⟩ := hw []
  simp only [List.map_nil, List.prod_nil, map_one, LinearMap.trace_one] at h1 h3
  have hP : P = (Module.finrank (RatFunc ℚ) M.V : LaurentPolynomial ℤ) :=
    LaurentPolynomial.eval₂_indeterminate_injective (by rw [← h1, map_natCast])
  have hone : (finCongr hμ.symm).permCongr (1 : Equiv.Perm (Fin n)) = 1 := by
    ext a
    simp [Equiv.permCongr_apply]
  rw [hP, map_natCast] at h3 h2
  have : FiniteDimensional ℚ (μ.spechtSubrep ℚ).toSubmodule :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  rw [List.map_nil, List.prod_nil, hone, Representation.char_one] at h2
  have hS : Module.finrank ℂ S.V = Module.finrank (RatFunc ℚ) M.V := by exact_mod_cast h3
  exact hS.trans (by exact_mod_cast h2)

/-- The Specht module of one column is one-dimensional with the sign character. -/
theorem column_character (n : ℕ) (σ : Equiv.Perm (Fin (rowDiagram n).transpose.card)) :
    ((rowDiagram n).transpose.spechtSubrep ℚ).toRepresentation.character σ =
      ((Equiv.Perm.sign σ : ℤ) : ℚ) := by
  have h1 : Module.finrank ℚ ((rowDiagram n).transpose.spechtSubrep ℚ).toSubmodule = 1 :=
    finrank_spechtModule_of_mem_span ℚ _ fun s t => by
      rw [spechtModule_column_sign ℚ n s _ (Submodule.subset_span ⟨t, rfl⟩)]
      exact zsmul_mem (Submodule.mem_span_singleton_self _) _
  have hσ : ((rowDiagram n).transpose.spechtSubrep ℚ).toRepresentation σ =
      ((Equiv.Perm.sign σ : ℤ) : ℚ) • 1 :=
    LinearMap.ext fun x => Subtype.ext
      ((spechtModule_column_sign ℚ n σ x x.2).trans (by simp [Int.cast_smul_eq_zsmul]))
  rw [Representation.character, hσ]
  exact LinearMap.trace_smul_one_of_finrank_eq_one h1 _

/-- The diagram with one row labels the module on which every generator acts as `q`. -/
theorem row_example (n : ℕ) (μ : YoungDiagram) (hrow : ∀ c ∈ μ.cells, c.1 = 0) (hn : μ.card = n)
    (hc : (q : ℂ) * q = ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) * q + 1) :
    IsSpechtSpecialization q μ hn (scalarModule _ (q : ℂ) hc n) := by
  have hX : (RatFunc.X : RatFunc ℚ) * RatFunc.X =
      (RatFunc.X - RatFunc.X⁻¹) * RatFunc.X + 1 := by
    rw [sub_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, sub_add_cancel]
  refine ⟨scalarModule_irreducible _ _ _ n, scalarModule _ RatFunc.X hX n,
    scalarModule_irreducible _ _ _ n, fun w => ⟨LaurentPolynomial.T w.length, ?_, ?_, ?_⟩⟩
  · rw [scalarModule_word, eval₂_T_n]
    exact LinearMap.trace_smul_one_of_finrank_eq_one (Module.finrank_self _) _
  · rw [μ.character_spechtSubrep_of_row hrow, eval₂_T_n, Units.val_one, one_pow]
  · rw [scalarModule_word, eval₂_T_n]
    exact LinearMap.trace_smul_one_of_finrank_eq_one (Module.finrank_self _) _

/-- The sign of a product of `m` adjacent transpositions is `(-1) ^ m`. -/
theorem sign_word (n : ℕ) (w : List (Fin (n - 1))) :
    Equiv.Perm.sign (w.map (Braid.BraidGroup.adjSwap n)).prod = (-1) ^ w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, Braid.BraidGroup.adjSwap,
      Equiv.Perm.sign_swap (by simp [Fin.ext_iff]), List.length_cons, pow_succ']

/-- The diagram with one column labels the module on which every generator acts as `-q⁻¹`. -/
theorem column_example (n : ℕ) (hn : (rowDiagram n).transpose.card = n)
    (hc : -((q⁻¹ : ℂˣ) : ℂ) * -((q⁻¹ : ℂˣ) : ℂ) =
      ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) * -((q⁻¹ : ℂˣ) : ℂ) + 1) :
    IsSpechtSpecialization q (rowDiagram n).transpose hn
      (scalarModule _ (-((q⁻¹ : ℂˣ) : ℂ)) hc n) := by
  have hX : -(RatFunc.X : RatFunc ℚ)⁻¹ * -RatFunc.X⁻¹ =
      (RatFunc.X - RatFunc.X⁻¹) * -RatFunc.X⁻¹ + 1 := by
    field_simp [RatFunc.X_ne_zero]
    ring
  refine ⟨scalarModule_irreducible _ _ _ n, scalarModule _ (-RatFunc.X⁻¹) hX n,
    scalarModule_irreducible _ _ _ n, fun w => ⟨(-LaurentPolynomial.T (-(1 : ℕ))) ^ w.length, ?_, ?_, ?_⟩⟩
  · rw [scalarModule_word, map_pow, map_neg, eval₂_T_neg_n, pow_one, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    exact LinearMap.trace_smul_one_of_finrank_eq_one (Module.finrank_self _) _
  · rw [column_character, Equiv.Perm.sign_permCongr, sign_word, map_pow, map_neg, eval₂_T_neg_n]
    simp
  · rw [scalarModule_word, map_pow, map_neg, eval₂_T_neg_n, pow_one]
    exact LinearMap.trace_smul_one_of_finrank_eq_one (Module.finrank_self _) _

/-- On two strands the row forces the scalar `q`: a module on which the generator has trace
`-q⁻¹` is not labelled by the row, unless `q² = -1`. -/
theorem row_excludes_column (hq : (q : ℂ) * q ≠ -1) (μ : YoungDiagram)
    (hrow : ∀ c ∈ μ.cells, c.1 = 0) (hn : μ.card = 2)
    (hc : -((q⁻¹ : ℂˣ) : ℂ) * -((q⁻¹ : ℂˣ) : ℂ) =
      ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) * -((q⁻¹ : ℂˣ) : ℂ) + 1) :
    ¬ IsSpechtSpecialization q μ hn (scalarModule _ (-((q⁻¹ : ℂˣ) : ℂ)) hc 2) := by
  rintro ⟨-, M, -, hw⟩
  obtain ⟨P₀, h1₀, h2₀, -⟩ := hw []
  simp only [List.map_nil, List.prod_nil, map_one, LinearMap.trace_one] at h1₀
  obtain rfl : P₀ = (Module.finrank (RatFunc ℚ) M.V : LaurentPolynomial ℤ) :=
    LaurentPolynomial.eval₂_indeterminate_injective (by rw [← h1₀, map_natCast])
  rw [μ.character_spechtSubrep_of_row hrow, map_natCast] at h2₀
  have hd : Module.finrank (RatFunc ℚ) M.V = 1 := by exact_mod_cast h2₀
  obtain ⟨P, h1, h2, h3⟩ := hw [⟨0, by norm_num⟩]
  rw [μ.character_spechtSubrep_of_row hrow] at h2
  rw [scalarModule_word, List.length_singleton, pow_one] at h3
  erw [LinearMap.trace_smul_one_of_finrank_eq_one (Module.finrank_self _)] at h3
  rw [List.map_singleton, List.prod_singleton] at h1
  rcases trace_generic_generator M hd ⟨0, by norm_num⟩ with h | h
  · obtain rfl : P = LaurentPolynomial.T 1 :=
      LaurentPolynomial.eval₂_indeterminate_injective (by
        rw [← h1, h, eval₂_T]
        simp)
    rw [eval₂_T] at h3
    refine hq ?_
    have := congrArg (fun z => z * (q : ℂ)) h3
    simp at this
    linear_combination -this
  · obtain rfl : P = -LaurentPolynomial.T (-1) :=
      LaurentPolynomial.eval₂_indeterminate_injective (by
        rw [← h1, h, map_neg, eval₂_T]
        simp)
    norm_num [eval₂_T] at h2

/-- At `q = 2` the row is not the label of the module with `T = -1/2`. -/
theorem row_excludes_column_at_two (μ : YoungDiagram) (hrow : ∀ c ∈ μ.cells, c.1 = 0)
    (hn : μ.card = 2)
    (hc : -(((Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ : ℂˣ) : ℂ) *
        -(((Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ : ℂˣ) : ℂ) =
      (((Units.mk0 (2 : ℂ) two_ne_zero : ℂˣ) : ℂ) -
          (((Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ : ℂˣ) : ℂ)) *
        -(((Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ : ℂˣ) : ℂ) + 1) :
    ¬ IsSpechtSpecialization (Units.mk0 (2 : ℂ) two_ne_zero) μ hn
      (scalarModule _ (-(((Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ : ℂˣ) : ℂ)) hc 2) :=
  row_excludes_column _ (by norm_num) μ hrow hn hc

/-- A diagram with two cells in one row exists. -/
theorem exists_row : ∃ μ : YoungDiagram, (∀ c ∈ μ.cells, c.1 = 0) ∧ μ.card = 2 :=
  ⟨rowDiagram 2, by decide, by decide⟩

/-- The hypotheses on the scalars hold for every `q`. -/
theorem scalar_roots :
    (q : ℂ) * q = ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) * q + 1 ∧
      -((q⁻¹ : ℂˣ) : ℂ) * -((q⁻¹ : ℂˣ) : ℂ) =
        ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) * -((q⁻¹ : ℂˣ) : ℂ) + 1 :=
  ⟨by linear_combination q.inv_mul, by linear_combination q.mul_inv⟩

/-- The row and the column with two cells have two cells. -/
theorem two_cells : (rowDiagram 2).card = 2 ∧ (rowDiagram 2).transpose.card = 2 := by
  constructor <;> decide

/-- For generic `q * q` the seminormal Specht module of every diagram is labelled by it. -/
theorem seminormal_example (q : ℂˣ) (hq : Seminormal.IsGeneric ((q : ℂ) * q)) (μ : YoungDiagram)
    (hμ : μ.card = n) : IsSpechtSpecialization q μ hμ (spechtRep q hq μ hμ) := by
  refine ⟨isIrreducibleRep_spechtRep hq μ hμ,
    spechtRep (k := RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) isGeneric_ratFuncX_sq μ hμ,
    isIrreducibleRep_spechtRep isGeneric_ratFuncX_sq μ hμ, fun w => ?_⟩
  obtain ⟨P, hP⟩ := exists_laurent_trace_spechtRep.{0} μ hμ w
  exact ⟨P, hP _ isGeneric_ratFuncX_sq,
    (hP (1 : ℚˣ) isGeneric_one_mul_one).symm.trans (trace_spechtRep_one _ μ hμ w), hP q hq⟩

/-- At `q = 1` every diagram labels a module, and each module that it labels has the character
of the Specht module of the symmetric group. -/
theorem at_one (μ : YoungDiagram) (hμ : μ.card = n) :
    (∃ S, IsSpechtSpecialization (1 : ℂˣ) μ hμ S) ∧
      ∀ S, IsSpechtSpecialization (1 : ℂˣ) μ hμ S → ∀ w : List (Fin (n - 1)),
        LinearMap.trace ℂ S.V (S.ρ (w.map (T _ _)).prod) =
          algebraMap ℚ ℂ ((μ.spechtSubrep ℚ).toRepresentation.character
            ((finCongr hμ.symm).permCongr (w.map (Braid.BraidGroup.adjSwap n)).prod)) := by
  refine ⟨⟨_, seminormal_example 1 ((Seminormal.isGeneric_iff_admissible ((1 : ℂˣ) * 1)).2
    (by rw [one_mul]; exact ContentRep.admissible_one)) μ hμ⟩, fun S h w => ?_⟩
  obtain ⟨-, M, -, hw⟩ := h
  obtain ⟨P, -, h1, h2⟩ := hw w
  rw [h2, ← h1]
  clear h1 h2
  induction P using LaurentPolynomial.induction_on' with
  | add p p' hp hp' => rw [map_add, map_add, map_add, hp, hp']
  | C_mul_T m a => simp

/-- The hook with three cells labels a two-dimensional module at every generic parameter. -/
theorem hook_plane (q : ℂˣ) (hq : Seminormal.IsGeneric ((q : ℂ) * q)) :
    ∃ (μ : YoungDiagram) (hμ : μ.card = 3)
      (S : Hopf.FDRep ℂ (HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 3)),
      μ.cells = {(0, 0), (0, 1), (1, 0)} ∧ IsSpechtSpecialization q μ hμ S ∧
        Module.finrank ℂ S.V = 2 := by
  let μ : YoungDiagram := ⟨{(0, 0), (0, 1), (1, 0)}, by
    intro a b hba ha
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.le_def, Prod.ext_iff] at hba ha ⊢
    omega⟩
  refine ⟨μ, rfl, _, rfl, seminormal_example q hq μ rfl, ?_⟩
  change Module.finrank ℂ (Seminormal.Specht hq (⟨μ, rfl⟩ : Seminormal.YD 3)) = 2
  rw [Seminormal.Specht.finrank_eq]
  let D : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (1, 0)}
  let s := (Fintype.piFinset fun _ : Fin 3 => D).filter fun t =>
    Function.Injective t ∧ (∀ c ∈ D, ∃ i, t i = c) ∧
      ∀ i j, (t i).1 ≤ (t j).1 ∧ (t i).2 ≤ (t j).2 → i ≤ j
  have e : Nat.card {t // Seminormal.IsStd D t} = Nat.card {t // t ∈ s} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun t => by
      simp only [s, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun h => ⟨fun i => (h.mem_iff _).2 ⟨i, rfl⟩, h.injective,
        fun c hc => (h.mem_iff c).1 hc, fun i j hij => h.mono i j (Prod.le_def.2 hij)⟩, ?_⟩
      rintro ⟨hD, hi, hs, hm⟩
      exact ⟨⟨hi, fun c => ⟨hs c, fun ⟨i, h⟩ => h ▸ hD i⟩⟩, fun i j hij => hm i j (Prod.le_def.1 hij)⟩)
  refine e.trans ?_
  rw [Nat.card_eq_finsetCard]
  decide

/-- The parameter `1` is generic, so the hook example is not empty. -/
theorem generic_parameter : Seminormal.IsGeneric (((1 : ℂˣ) : ℂ) * ((1 : ℂˣ) : ℂ)) :=
  (Seminormal.isGeneric_iff_admissible ((1 : ℂˣ) * 1)).2
    (by rw [one_mul]; exact ContentRep.admissible_one)

end HeckeAlgebraB.SpechtSpecializationSanity
