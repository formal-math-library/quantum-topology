/-
Tests of affine `sl(N)` at level `K` and its integrable highest weight modules.
-/
import Canon.Algebra.Vertex.SlAffine
import Canon.Lemmas.ConformalBlock.Integrable.RootStrings
import Canon.Lemmas.Lie.NormalisedCasimir
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.Labels

/-!
# Tests of affine `sl(N)` at level `K`

* The form pairs opposite root vectors to one and gives every coroot the square length two; for
  `sl(2)` it is a quarter of the Killing form.  It is the trace form of the standard representation.
* The involution of the weights is minus the longest element of the Weyl group; it squares to one,
  preserves `P_K`, exchanges the two fundamental weights of `sl(3)` and fixes every weight of
  `sl(2)`.
* At level one the polar loops do not kill the vector of `H_0`, nor the lower triangular
  matrices that of `H_1`.
* The line with the zero action is `H_0` at level zero; it is no module of another weight, and
  the plane with the zero action is no simple module.
* The weight determines the module up to one isomorphism, and the module determines the weight.
* The module is integrable: the root vectors act locally nilpotently, and those of the negative
  simple affine roots kill the highest weight vector first in the powers `λᵢ + 1` and
  `K - (λ, θ) + 1`.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieAlgebra.SpecialLinear QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CFT.SlAffineSanity

/-- Opposite root vectors pair to one. -/
theorem slTraceForm_single {N : ℕ} (i j : Fin N) (h : i ≠ j) :
    slTraceForm N (single i j h 1) (single j i h.symm 1) = 1 := by
  simp [slTraceForm, LieSubalgebra.matrixTraceForm_apply]

/-- Every coroot has square length two. -/
theorem slTraceForm_coroot {N : ℕ} (i j : Fin N) (h : i ≠ j) :
    slTraceForm N (singleSubSingle i j 1) (singleSubSingle i j 1) = 2 := by
  simp [slTraceForm, LieSubalgebra.matrixTraceForm_apply, mul_sub, sub_mul,
    Matrix.single_mul_single_of_ne, h, h.symm]
  norm_num

/-- Two root vectors of one root pair to zero. -/
theorem slTraceForm_single_self {N : ℕ} (i j : Fin N) (h : i ≠ j) :
    slTraceForm N (single i j h 1) (single i j h 1) = 0 := by
  simp [slTraceForm, LieSubalgebra.matrixTraceForm_apply, Matrix.single_mul_single_of_ne, h.symm]

/-- The form is Mathlib's trace form of the standard representation of `sl(N)` on the column
vectors. -/
theorem slTraceForm_eq_traceForm (N : ℕ) :
    slTraceForm N = LieModule.traceForm ℂ (sl (Fin N) ℂ) (Fin N → ℂ) := by
  ext x y
  rw [LieModule.traceForm_apply_apply, slTraceForm, LieSubalgebra.matrixTraceForm_apply]
  have h (z : sl (Fin N) ℂ) :
      LieModule.toEnd ℂ (sl (Fin N) ℂ) (Fin N → ℂ) z = Matrix.toLin' (z : Matrix _ _ ℂ) := by
    ext v i
    simp [LieSubalgebra.coe_bracket_of_module]
  rw [h, h, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]

/-- For `sl(2)` the form is a quarter of the Killing form. -/
theorem four_smul_slTraceForm_two : (4 : ℂ) • slTraceForm 2 = killingForm ℂ (sl (Fin 2) ℂ) := by
  rw [Sl2Chevalley.killingForm_eq]
  rfl

/-- The involution is `λ ↦ -w₀ λ`, for every word of the longest element `w₀` of the Weyl group. -/
theorem dualWeight_eq_neg_weightWord {N : ℕ} {w : List (Fin (N - 1))}
    (hw : (CartanDatum.typeA (N - 1)).IsLongestWord w) (x : Fin (N - 1) → ℤ) :
    dualWeight x = -(CartanDatum.typeA (N - 1)).weightWord w x := by
  rw [QuantisationTheory.LevelLabels.weightWord_eq_neg_rev hw, neg_neg]
  rfl

/-- The involution squares to one. -/
theorem dualWeight_dualWeight {N : ℕ} (w : Fin (N - 1) → ℤ) : dualWeight (dualWeight w) = w :=
  funext fun i => congrArg w (Fin.rev_rev i)

/-- The involution preserves the weights of level `K`. -/
theorem dualWeight_mem_levelWeights {N K : ℕ} (hN : 2 ≤ N) {w : Fin (N - 1) → ℤ}
    (hw : w ∈ (CartanDatum.typeA (N - 1)).levelWeights K) :
    dualWeight w ∈ (CartanDatum.typeA (N - 1)).levelWeights K := by
  rw [CartanDatum.mem_levelWeights_typeA_iff (by omega)] at hw ⊢
  refine ⟨fun i => hw.1 _, ?_⟩
  exact (Equiv.sum_comp Fin.revPerm w).le.trans hw.2

/-- The two fundamental weights of `sl(3)` are exchanged. -/
theorem dualWeight_three : dualWeight (N := 3) ![1, 0] = ![0, 1] := by
  ext i
  fin_cases i <;> rfl

/-- Every weight of `sl(2)` is its own dual. -/
theorem dualWeight_two (w : Fin (2 - 1) → ℤ) : dualWeight w = w :=
  funext fun i => congrArg w (Fin.ext (by omega))

/-- The zero action at level zero. -/
def zeroModule (N : ℕ) (M : Type*) [AddCommGroup M] [Module ℂ M] :
    AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) ((0 : ℕ) : ℂ)
      M :=
  ⟨0, by simp⟩

@[simp]
theorem zeroModule_apply {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] (z) (u : M) :
    (zeroModule N M).toLieHom z u = 0 :=
  rfl

/-- The line with the zero action is `H_0` at level zero. -/
theorem isIntegrableHighestWeight_zero {N : ℕ} (hN : 2 ≤ N) :
    IsIntegrableHighestWeight N 0 0 (zeroModule N ℂ) (1 : ℂ) := by
  refine ⟨?_, one_ne_zero, fun _ _ _ => rfl, fun _ _ _ => rfl, fun i => ?_, fun S _ => ?_⟩
  · rw [CartanDatum.mem_levelWeights_typeA_iff (by omega)]
    exact ⟨fun _ => le_rfl, by simp⟩
  · simp
  · exact eq_bot_or_eq_top S

/-- The line with the zero action has no other weight. -/
theorem weight_eq_zero {N K : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {w : Fin (N - 1) → ℤ}
    {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M}
    {v : M} (h : IsIntegrableHighestWeight N K w ρ v) (hρ : ∀ z u, ρ.toLieHom z u = 0) :
    w = 0 := by
  funext i
  obtain ⟨-, hv, -, -, hH, -⟩ := h
  have h0 := (hH i).symm.trans (hρ _ _)
  rcases smul_eq_zero.mp h0 with h | h
  · exact_mod_cast h
  · exact absurd h hv

/-- The weight of such a module has level at most `K`. -/
theorem sum_le {N K : ℕ} (hN : 2 ≤ N) {M : Type*} [AddCommGroup M] [Module ℂ M]
    {w : Fin (N - 1) → ℤ}
    {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M}
    {v : M} (h : IsIntegrableHighestWeight N K w ρ v) :
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ K :=
  (CartanDatum.mem_levelWeights_typeA_iff (by omega)).mp h.1

/-- The plane with the zero action is no simple module. -/
theorem not_isIntegrableHighestWeight_plane (N : ℕ) (v : ℂ × ℂ) :
    ¬ IsIntegrableHighestWeight N 0 0 (zeroModule N (ℂ × ℂ)) v := by
  rintro ⟨-, -, -, -, -, hS⟩
  rcases hS (Submodule.prod ⊤ ⊥) fun z u _ => by simp with h | h
  · have : ((1 : ℂ), (0 : ℂ)) ∈ Submodule.prod (⊤ : Submodule ℂ ℂ) (⊥ : Submodule ℂ ℂ) := by simp
    rw [h] at this
    simp at this
  · have : ((0 : ℂ), (1 : ℂ)) ∈ Submodule.prod (⊤ : Submodule ℂ ℂ) (⊥ : Submodule ℂ ℂ) := by
      rw [h]; trivial
    simp at this

/-- The zero vector is no highest weight vector. -/
theorem not_isIntegrableHighestWeight_zero_vector (N : ℕ) :
    ¬ IsIntegrableHighestWeight N 0 0 (zeroModule N ℂ) (0 : ℂ) :=
  fun h => h.2.1 rfl

open HahnSeries in
/-- On `H_0` of level one of `sl(2)` the loop `t⁻¹ E₁₂` does not kill the highest weight vector:
`t E₂₁` takes it back to that vector. -/
theorem exists_polar_ne_zero :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M)
      (ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant 2)
        (slTraceForm_isSymm 2) ((1 : ℕ) : ℂ) M) (v : M),
      IsIntegrableHighestWeight 2 1 0 ρ v ∧
        ρ.toLieHom (AffineLaurent.loop _ _
          (single (-1 : ℤ) (1 : ℂ) ⊗ₜ SpecialLinear.single 0 1 zero_ne_one 1)) v ≠ 0 := by
  have ha : ∀ i : Fin (0 + 1), (0 : ℤ) ≤ (0 : Fin (0 + 1) → ℤ) i := fun _ => le_rfl
  have hlev : ∑ i, (0 : Fin (0 + 1) → ℤ) i ≤ (1 : ℕ) := by simp
  obtain ⟨M, _, _, ρ, v, hv, hpos, hup, hH, hS, -⟩ :=
    AffineLaurent.exists_integrable_highestWeight_sl (slTraceForm_lieInvariant 2)
      (slTraceForm_isSymm 2) (fun _ _ => rfl) (0 : Fin (0 + 1) → ℤ) ha hlev
  have h : IsIntegrableHighestWeight 2 1 0 ρ v :=
    ⟨(CartanDatum.mem_levelWeights_typeA_iff le_rfl).mpr ⟨ha, hlev⟩, hv,
      fun c hc x => hpos c x hc, fun i j h => hup i j h.ne h, hH, hS⟩
  refine ⟨M, _, _, ρ, v, h, fun h0 => h.2.1 ?_⟩
  have hpos : ρ.toLieHom (AffineLaurent.loop _ _
      (single (1 : ℤ) (1 : ℂ) ⊗ₜ SpecialLinear.single 1 0 one_ne_zero 1)) v = 0 :=
    h.2.2.1 _ (fun n hn => coeff_single_of_ne (by omega)) _
  have hb := AffineLaurent.monomial_lie_monomial (hκ := slTraceForm_lieInvariant 2)
    (hκs := slTraceForm_isSymm 2) 1 (-1) (SpecialLinear.single 1 0 one_ne_zero (1 : ℂ))
    (SpecialLinear.single 0 1 zero_ne_one 1)
  rw [AffineLaurent.single_lie_single_self, AffineLaurent.form_single_symm fun _ _ => rfl,
    add_neg_cancel, if_pos rfl, Int.cast_one, one_mul, one_smul] at hb
  have he := LieAlgebra.rep_lie_apply ρ.toLieHom (AffineLaurent.loop _ _
    (single (1 : ℤ) (1 : ℂ) ⊗ₜ SpecialLinear.single 1 0 one_ne_zero 1))
    (AffineLaurent.loop _ _
    (single (-1 : ℤ) (1 : ℂ) ⊗ₜ SpecialLinear.single 0 1 zero_ne_one 1)) v
  rw [hb, h0, hpos, map_zero, map_zero, sub_zero, map_add, LinearMap.add_apply,
    AffineLaurent.LevelModule.map_center] at he
  have hH := h.2.2.2.2.1 0
  have e : singleSubSingle (1 : Fin 2) 0 (1 : ℂ) =
      (-1 : ℂ) • singleSubSingle (0 : Fin 2) 1 (1 : ℂ) := by
    ext1; simp
  rw [e, TensorProduct.tmul_smul, map_smul, map_smul, LinearMap.smul_apply] at he
  erw [hH] at he
  simpa using he

/-- On `H_1` of level one of `sl(2)` the matrix `E₂₁` does not kill the highest weight vector. -/
theorem exists_lower_ne_zero :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M)
      (ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant 2)
        (slTraceForm_isSymm 2) ((1 : ℕ) : ℂ) M) (v : M),
      IsIntegrableHighestWeight 2 1 1 ρ v ∧
        ρ.toLieHom (AffineLaurent.loop _ _
          ((1 : LaurentSeries ℂ) ⊗ₜ SpecialLinear.single 1 0 one_ne_zero 1)) v ≠ 0 := by
  have ha : ∀ i : Fin (0 + 1), (0 : ℤ) ≤ (1 : Fin (0 + 1) → ℤ) i := fun _ => zero_le_one
  have hlev : ∑ i, (1 : Fin (0 + 1) → ℤ) i ≤ (1 : ℕ) := by simp
  obtain ⟨M, _, _, ρ, v, hv, hpos, hup, hH, hS, -⟩ :=
    AffineLaurent.exists_integrable_highestWeight_sl (slTraceForm_lieInvariant 2)
      (slTraceForm_isSymm 2) (fun _ _ => rfl) (1 : Fin (0 + 1) → ℤ) ha hlev
  have h : IsIntegrableHighestWeight 2 1 1 ρ v :=
    ⟨(CartanDatum.mem_levelWeights_typeA_iff le_rfl).mpr ⟨ha, hlev⟩, hv,
      fun c hc x => hpos c x hc, fun i j h => hup i j h.ne h, hH, hS⟩
  refine ⟨M, _, _, ρ, v, h, fun h0 => h.2.1 ?_⟩
  have hup := h.2.2.2.1 0 1 Fin.zero_lt_one
  have hb : ⁅AffineLaurent.loop (slTraceForm_lieInvariant 2) (slTraceForm_isSymm 2)
      ((1 : LaurentSeries ℂ) ⊗ₜ SpecialLinear.single 0 1 zero_ne_one (1 : ℂ)),
      AffineLaurent.loop (slTraceForm_lieInvariant 2) (slTraceForm_isSymm 2)
        ((1 : LaurentSeries ℂ) ⊗ₜ SpecialLinear.single 1 0 one_ne_zero (1 : ℂ))⁆ =
      AffineLaurent.loop _ _ ((1 : LaurentSeries ℂ) ⊗ₜ singleSubSingle (0 : Fin 2) 1 (1 : ℂ)) := by
    rw [AffineLaurent.loop_one_lie_loop, AffineLaurent.single_lie_single_self]
  have he := LieAlgebra.rep_lie_apply ρ.toLieHom (AffineLaurent.loop _ _
    ((1 : LaurentSeries ℂ) ⊗ₜ SpecialLinear.single 0 1 zero_ne_one 1)) (AffineLaurent.loop _ _
    ((1 : LaurentSeries ℂ) ⊗ₜ SpecialLinear.single 1 0 one_ne_zero 1)) v
  rw [hb, h0, hup, map_zero, map_zero, sub_zero] at he
  erw [h.2.2.2.2.1 0] at he
  simpa using he

section Uniqueness

variable {N K : ℕ} (hN : 2 ≤ N) {w : Fin (N - 1) → ℤ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M}
  {v : M} (h : IsIntegrableHighestWeight N K w ρ v)

include hN h

/-- Between two modules of one weight and level there is exactly one isomorphism that takes one
highest weight vector to the other. -/
theorem existsUnique_linearEquiv {M' : Type*} [AddCommGroup M'] [Module ℂ M']
    {ρ' : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M'}
    {v' : M'} (h' : IsIntegrableHighestWeight N K w ρ' v') :
    ∃! e : M ≃ₗ[ℂ] M', (∀ z u, e (ρ.toLieHom z u) = ρ'.toLieHom z (e u)) ∧ e v = v' :=
  h.existsUnique_linearEquiv hN h'

/-- The module determines the weight, and the highest weight vector up to a factor. -/
theorem eq_and_mem_span {w' : Fin (N - 1) → ℤ} {v' : M}
    (h' : IsIntegrableHighestWeight N K w' ρ v') : w' = w ∧ v' ∈ Submodule.span ℂ {v} :=
  h.eq_and_mem_span hN h'

/-- Every root vector `tᵐ E i j` acts locally nilpotently. -/
theorem exists_pow_root_eq_zero (i j : Fin N) (hij : i ≠ j) (m : ℤ) (u : M) :
    ∃ k, (ρ.toLieHom (AffineLaurent.loop _ _
      (HahnSeries.single m (1 : ℂ) ⊗ₜ SpecialLinear.single i j hij 1)) ^ k) u = 0 :=
  h.exists_pow_rootLoop_apply_eq_zero hN i j hij m u

/-- The least power of `E (i + 1) i` that kills the highest weight vector is `λ i + 1`. -/
theorem isLeast_pow_simpleRoot (i : Fin (N - 1)) :
    IsLeast {k | (ρ.toLieHom (AffineLaurent.loop _ _ ((1 : LaurentSeries ℂ) ⊗ₜ
      SpecialLinear.single (⟨i + 1, by omega⟩ : Fin N) ⟨i, by omega⟩ (by simp) 1)) ^ k) v = 0}
      ((w i).toNat + 1) :=
  h.isLeast_pow_simpleRoot hN i

/-- The least power of `t⁻¹ E 1 N` that kills the highest weight vector is `K - (λ, θ) + 1`. -/
theorem isLeast_pow_highestRoot :
    IsLeast {k | (ρ.toLieHom (AffineLaurent.loop _ _ (HahnSeries.single (-1 : ℤ) (1 : ℂ) ⊗ₜ
      SpecialLinear.single (⟨0, by omega⟩ : Fin N) ⟨N - 1, by omega⟩ (by simp; omega) 1)) ^ k) v =
        0} ((K - ∑ i, w i).toNat + 1) :=
  h.isLeast_pow_highestRoot hN

end Uniqueness

/-- On `H_0` of level one of `sl(2)` the square of `t⁻¹ E₁₂` kills the highest weight vector. -/
theorem exists_polar_sq_eq_zero :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M)
      (ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant 2)
        (slTraceForm_isSymm 2) ((1 : ℕ) : ℂ) M) (v : M),
      IsIntegrableHighestWeight 2 1 0 ρ v ∧
        (ρ.toLieHom (AffineLaurent.loop _ _ (HahnSeries.single (-1 : ℤ) (1 : ℂ) ⊗ₜ
          SpecialLinear.single 0 1 zero_ne_one 1)) ^ 2) v = 0 :=
  have hw : (0 : Fin 1 → ℤ) ∈ (CartanDatum.typeA 1).levelWeights 1 :=
    (CartanDatum.mem_levelWeights_typeA_iff le_rfl).mpr ⟨fun _ => le_rfl, by simp⟩
  have h := isIntegrableHighestWeight_slRep (N := 2) le_rfl ⟨0, hw⟩
  ⟨_, _, _, _, _, h, (h.isLeast_pow_highestRoot le_rfl).1⟩

end CFT.SlAffineSanity

end
