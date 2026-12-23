/-
A curve of diagonal representations of the infinite cyclic group in `SL₃(ℂ)`.
-/
import Canon.Lemmas.CharacterVariety.CoordinateRingSL
import Canon.Lemmas.CharacterVariety.CyclicDiagonal

/-!
# Diagonal representations of the infinite cyclic group in `SL₃(ℂ)`

The representations `t ↦ diag(u, u⁻¹, 1)` of the infinite cyclic group `Multiplicative ℤ`,
with generator `t = Multiplicative.ofAdd 1`, form an irreducible curve in the variety of
representations in `SL₃(ℂ)`, parametrised by the nonzero complex numbers `u`.  Regular
functions restrict to Laurent polynomials in `u` on it.

## Main statements

* `CharacterVariety.CyclicThree.diag`: the diagonal representation with parameter `u`.
* `CharacterVariety.CyclicThree.mem_diagSet_iff`: the set of these representations is cut out
  by the six off-diagonal entries of the image of `t` and by its last diagonal entry being `1`.
* `CharacterVariety.CyclicThree.exists_laurent`: regular functions are Laurent polynomials on
  it.
* `CharacterVariety.CyclicThree.diagCurve`: these representations as an irreducible curve.
-/

namespace CharacterVariety.CyclicThree

open Polynomial AlgebraicSet Topology Matrix

/-- The diagonal matrix `diag(u, u⁻¹, 1)` as a homomorphism from the nonzero complex numbers
to `SL₃(ℂ)`. -/
def unitsDiag : ℂˣ →* SpecialLinearGroup (Fin 3) ℂ where
  toFun u := ⟨Matrix.diagonal ![(u : ℂ), ((u⁻¹ : ℂˣ) : ℂ), 1], by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    apply Subtype.ext
    refine Eq.trans ?_ (Matrix.diagonal_mul_diagonal _ _).symm
    exact congrArg Matrix.diagonal (funext fun i => by fin_cases i <;> simp [mul_comm])

/-- The matrix underlying `unitsDiag u`. -/
theorem coe_unitsDiag (u : ℂˣ) :
    (unitsDiag u).1 = Matrix.diagonal ![(u : ℂ), ((u⁻¹ : ℂˣ) : ℂ), 1] :=
  rfl

/-- The representation of the infinite cyclic group in `SL₃(ℂ)` sending the generator to
`diag(u, u⁻¹, 1)`. -/
def diag (u : ℂˣ) : Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ :=
  zpowersHom _ (unitsDiag u)

/-- The diagonal representation sends the `n`-th power of the generator to
`diag(u ^ n, u ^ (-n), 1)`. -/
theorem diag_apply (u : ℂˣ) (g : Multiplicative ℤ) :
    diag u g = unitsDiag (u ^ Multiplicative.toAdd g) := by
  rw [diag, zpowersHom_apply, map_zpow]

/-- The diagonal representation sends the generator to `diag(u, u⁻¹, 1)`. -/
theorem diag_ofAdd_one (u : ℂˣ) : diag u (Multiplicative.ofAdd 1) = unitsDiag u := by
  rw [diag_apply, toAdd_ofAdd, zpow_one]

/-- The matrix of the diagonal representation at the `n`-th power of the generator is
`diag(u ^ n, u ^ (-n), 1)`. -/
theorem coe_diag (u : ℂˣ) (g : Multiplicative ℤ) :
    (diag u g).1 = Matrix.diagonal ![((u ^ Multiplicative.toAdd g : ℂˣ) : ℂ),
      (((u ^ Multiplicative.toAdd g)⁻¹ : ℂˣ) : ℂ), 1] := by
  rw [diag_apply, coe_unitsDiag]

/-- The parameter `u` is recovered from the diagonal representation. -/
theorem diag_injective : Function.Injective diag := by
  intro u v h
  have h1 := congrArg (fun ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ =>
    (ρ (Multiplicative.ofAdd 1)).1 0 0) h
  simp only [diag_ofAdd_one, coe_unitsDiag] at h1
  exact Units.ext (by simpa using h1)

/-- The set of the representations `t ↦ diag(u, u⁻¹, 1)` of the infinite cyclic group. -/
def diagSet : Set (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) :=
  Set.range diag

/-- A representation of the infinite cyclic group in `SL₃(ℂ)` is of the form
`t ↦ diag(u, u⁻¹, 1)` exactly when the off-diagonal entries of the image of the generator
vanish and its last diagonal entry is `1`. -/
theorem mem_diagSet_iff (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) :
    ρ ∈ diagSet ↔ (∀ i j, i ≠ j → (ρ (Multiplicative.ofAdd 1)).1 i j = 0) ∧
      (ρ (Multiplicative.ofAdd 1)).1 2 2 = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun i j hij => ?_, ?_⟩
    · rw [diag_ofAdd_one, coe_unitsDiag, Matrix.diagonal_apply_ne _ hij]
    · simp [diag_ofAdd_one, coe_unitsDiag]
  · rintro ⟨hoff, h22⟩
    have hdet := (ρ (Multiplicative.ofAdd 1)).2
    rw [Matrix.det_fin_three, h22, hoff 0 1 (by decide), hoff 0 2 (by decide),
      hoff 1 0 (by decide), hoff 1 2 (by decide), hoff 2 0 (by decide),
      hoff 2 1 (by decide)] at hdet
    have hmul : (ρ (Multiplicative.ofAdd 1)).1 0 0 * (ρ (Multiplicative.ofAdd 1)).1 1 1 = 1 := by
      simpa using hdet
    refine ⟨Units.mkOfMulEqOne _ _ hmul, MonoidHom.ext_mint ?_⟩
    rw [diag_ofAdd_one]
    apply Subtype.ext
    rw [coe_unitsDiag]
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simpa using (hoff 0 1 (by decide)).symm
    · simpa using (hoff 0 2 (by decide)).symm
    · simpa using (hoff 1 0 (by decide)).symm
    · simpa using (eq_inv_of_mul_eq_one_right hmul).symm
    · simpa using (hoff 1 2 (by decide)).symm
    · simpa using (hoff 2 0 (by decide)).symm
    · simpa using (hoff 2 1 (by decide)).symm
    · simpa using h22.symm

/-- A representation of the infinite cyclic group in `SL₃(ℂ)` lies in `diagSet` exactly when
the image of the generator is the diagonal matrix `diag(u, u⁻¹, 1)` for some nonzero `u`. -/
theorem mem_diagSet_iff_exists (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) :
    ρ ∈ diagSet ↔ ∃ u : ℂˣ, (ρ (Multiplicative.ofAdd 1)).1 =
      Matrix.diagonal ![(u : ℂ), ((u⁻¹ : ℂˣ) : ℂ), 1] := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, by rw [diag_ofAdd_one, coe_unitsDiag]⟩
  · rintro ⟨u, hu⟩
    refine ⟨u, MonoidHom.ext_mint (Subtype.ext ?_)⟩
    rw [diag_ofAdd_one, coe_unitsDiag, hu]

/-- The matrix-entry function `ρ ↦ (ρ t) i j` of the generator `t`, as a regular function on
the representations of the infinite cyclic group in `SL₃(ℂ)`. -/
def entry (i j : Fin 3) : coordinateRingSL 3 (Multiplicative ℤ) :=
  entryFunction (Multiplicative.ofAdd 1) i j

/-- The value of an entry function of the generator at a representation. -/
theorem entry_apply (i j : Fin 3) (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) :
    (entry i j : (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ) ρ =
      (ρ (Multiplicative.ofAdd 1)).1 i j :=
  rfl

/-- The upper left entry of the image of the generator under `diag u` is `u`. -/
theorem entry_zero_zero_diag (u : ℂˣ) :
    (entry 0 0 : (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ) (diag u) = (u : ℂ) := by
  rw [entry_apply, diag_ofAdd_one, coe_unitsDiag]
  simp

/-- The middle diagonal entry of the image of the generator under `diag u` is `u⁻¹`. -/
theorem entry_one_one_diag (u : ℂˣ) :
    (entry 1 1 : (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ) (diag u) =
      ((u⁻¹ : ℂˣ) : ℂ) := by
  rw [entry_apply, diag_ofAdd_one, coe_unitsDiag]
  simp

/-- The set of the representations `t ↦ diag(u, u⁻¹, 1)` is Zariski closed. -/
theorem isClosed_diagSet :
    IsClosed[zariskiTopology (coordinateRingSL 3 (Multiplicative ℤ))] diagSet := by
  rw [isClosed_iff]
  refine ⟨insert (entry 2 2 - 1) {f | ∃ i j : Fin 3, i ≠ j ∧ f = entry i j}, ?_⟩
  ext ρ
  rw [mem_diagSet_iff, mem_zeroLocus]
  constructor
  · rintro ⟨hoff, h22⟩ f (rfl | ⟨i, j, hij, rfl⟩)
    · simp [entry_apply, h22]
    · exact hoff i j hij
  · intro h
    refine ⟨fun i j hij => h _ (Or.inr ⟨i, j, hij, rfl⟩), ?_⟩
    have h1 := h _ (Or.inl rfl)
    simpa [entry_apply, sub_eq_zero] using h1

/-- Every regular function on the representations of the infinite cyclic group in `SL₃(ℂ)`
restricts to a Laurent polynomial on the representations `t ↦ diag(u, u⁻¹, 1)`: after
multiplication by a power of `u` its value at `diag u` is a polynomial in `u`. -/
theorem exists_laurent {f : (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ}
    (hf : f ∈ coordinateRingSL 3 (Multiplicative ℤ)) :
    ∃ (p : ℂ[X]) (n : ℕ), ∀ u : ℂˣ, f (diag u) * (u : ℂ) ^ n = p.eval (u : ℂ) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨g, i, j⟩, rfl⟩ := hf
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · obtain ⟨p, n, h⟩ := Cyclic.exists_polynomial_zpow (Multiplicative.toAdd g)
        exact ⟨p, n, fun u => by simpa [coe_diag] using h u⟩
      · obtain ⟨p, n, h⟩ := Cyclic.exists_polynomial_zpow (-Multiplicative.toAdd g)
        exact ⟨p, n, fun u => by simpa [coe_diag] using h u⟩
      · exact ⟨1, 0, fun u => by simp [coe_diag]⟩
    · exact ⟨0, 0, fun u => by simp [coe_diag, Matrix.diagonal_apply_ne _ hij]⟩
  | algebraMap r => exact ⟨C r, 0, fun u => by simp⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨p, n, hp⟩ := ihf
    obtain ⟨q, m, hq⟩ := ihg
    refine ⟨p * X ^ m + q * X ^ n, n + m, fun u => ?_⟩
    simp only [Pi.add_apply, eval_add, eval_mul, eval_pow, eval_X, ← hp u, ← hq u]
    ring
  | mul f g _ _ ihf ihg =>
    obtain ⟨p, n, hp⟩ := ihf
    obtain ⟨q, m, hq⟩ := ihg
    refine ⟨p * q, n + m, fun u => ?_⟩
    simp only [Pi.mul_apply, eval_mul, ← hp u, ← hq u]
    ring

/-- A regular function that does not vanish on all the representations `t ↦ diag(u, u⁻¹, 1)`
has finitely many zeros among them. -/
theorem finite_diagSet_inter_zeroLocus (f : coordinateRingSL 3 (Multiplicative ℤ))
    (hf : f ∉ vanishingIdeal (coordinateRingSL 3 (Multiplicative ℤ)) diagSet) :
    (diagSet ∩ zeroLocus (coordinateRingSL 3 (Multiplicative ℤ)) {f}).Finite := by
  obtain ⟨p, n, hp⟩ := exists_laurent f.2
  have hp0 : p ≠ 0 := by
    rintro rfl
    apply hf
    rintro _ ⟨u, rfl⟩
    have h := hp u
    simpa [Units.ne_zero] using h
  have hroots : {u : ℂˣ | p.IsRoot (u : ℂ)}.Finite := by
    have h1 : {c : ℂ | p.IsRoot c}.Finite := by
      have : {c : ℂ | p.IsRoot c} = (p.roots.toFinset : Set ℂ) := by
        ext c
        simp [hp0]
      rw [this]
      exact Finset.finite_toSet _
    exact h1.preimage Units.val_injective.injOn
  refine (hroots.image diag).subset ?_
  rintro _ ⟨⟨u, rfl⟩, hz⟩
  refine ⟨u, ?_, rfl⟩
  have h0 : (f : _ → ℂ) (diag u) = 0 := hz f (Set.mem_singleton _)
  have h := hp u
  rw [h0, zero_mul] at h
  exact h.symm

/-- There are infinitely many representations `t ↦ diag(u, u⁻¹, 1)`. -/
theorem infinite_diagSet : diagSet.Infinite := by
  have : Infinite ℂˣ := Infinite.of_injective
    (fun n : ℕ => Units.mk0 ((n : ℂ) + 1) (Nat.cast_add_one_ne_zero n)) fun m n h => by
      have h1 : (m : ℂ) + 1 = (n : ℂ) + 1 := congrArg Units.val h
      exact_mod_cast add_right_cancel h1
  exact Set.infinite_range_of_injective diag_injective

/-- The representations `t ↦ diag(u, u⁻¹, 1)` of the infinite cyclic group, as an irreducible
curve in the variety of representations in `SL₃(ℂ)`. -/
noncomputable def diagCurve : Curve (coordinateRingSL 3 (Multiplicative ℤ)) where
  carrier := diagSet
  isClosed := isClosed_diagSet
  isIrreducible := isIrreducible_of_infinite _ infinite_diagSet finite_diagSet_inter_zeroLocus
  dim_eq_one := dim_eq_one_of_infinite _ infinite_diagSet finite_diagSet_inter_zeroLocus
    fun ρ _ => coordinateRingSL.isClosed_singleton ρ
  finiteType := finiteType_quotient _ _
  existsUnique_eval := existsUnique_eval_of_isClosed _ coordinateRingSL.eq_of_forall_apply_eq
    coordinateRingSL.exists_forall_eq_apply isClosed_diagSet

/-- The points of the curve are the representations `t ↦ diag(u, u⁻¹, 1)`. -/
theorem diagCurve_carrier : diagCurve.carrier = diagSet :=
  rfl

end CharacterVariety.CyclicThree
