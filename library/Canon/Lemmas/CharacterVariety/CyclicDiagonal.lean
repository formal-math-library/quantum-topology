/-
The curve of diagonal representations of the infinite cyclic group.
-/
import Canon.Lemmas.CharacterVariety.Cyclic
import Canon.Lemmas.CharacterVariety.SL2
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Diagonal representations of the infinite cyclic group

The diagonal representations `t ↦ diag(u, u⁻¹)` of the infinite cyclic group
`Multiplicative ℤ`, with generator `t = Multiplicative.ofAdd 1`, form an irreducible curve in
the representation variety, parametrised by the nonzero complex numbers `u`.  Regular functions
restrict to Laurent polynomials in `u` on it.  The character of `diag u` takes the value
`u + u⁻¹` at `t`, and every character of the group arises in this way.

## Main statements

* `CharacterVariety.Cyclic.diag`: the diagonal representation with parameter `u`.
* `CharacterVariety.Cyclic.mem_diagSet_iff`, `diagSet_eq_zeroLocus`: the set of diagonal
  representations is cut out by the two off-diagonal entries of the image of `t`.
* `CharacterVariety.Cyclic.exists_laurent`: regular functions are Laurent polynomials on it.
* `CharacterVariety.Cyclic.diagCurve`: the diagonal representations as an irreducible curve.
* `CharacterVariety.Cyclic.characterMap_image_diagSet`: the character map sends the diagonal
  representations onto the set of all characters.
-/

namespace CharacterVariety.Cyclic

open Polynomial AlgebraicSet Topology Matrix

/-- The diagonal matrix `diag(u, u⁻¹)` as a homomorphism from the nonzero complex numbers to
`SL₂(ℂ)`. -/
def unitsDiag : ℂˣ →* SpecialLinearGroup (Fin 2) ℂ where
  toFun u := sl2Diag (u : ℂ) ((u⁻¹ : ℂˣ) : ℂ) (by simp)
  map_one' := by
    apply Subtype.ext
    rw [coe_sl2Diag, SpecialLinearGroup.coe_one, Matrix.one_fin_two]
    simp
  map_mul' u v := by
    rw [sl2Diag_mul]
    apply Subtype.ext
    rw [coe_sl2Diag, coe_sl2Diag]
    simp [mul_comm]

/-- The matrix underlying `unitsDiag u`. -/
theorem coe_unitsDiag (u : ℂˣ) :
    (unitsDiag u).1 = !![(u : ℂ), 0; 0, ((u⁻¹ : ℂˣ) : ℂ)] :=
  rfl

/-- The diagonal representation of the infinite cyclic group sending the generator to
`diag(u, u⁻¹)`. -/
def diag (u : ℂˣ) : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ :=
  zpowersHom _ (unitsDiag u)

/-- The diagonal representation sends the `n`-th power of the generator to
`diag(u ^ n, u ^ (-n))`. -/
theorem diag_apply (u : ℂˣ) (g : Multiplicative ℤ) :
    diag u g = unitsDiag (u ^ Multiplicative.toAdd g) := by
  rw [diag, zpowersHom_apply, map_zpow]

/-- The diagonal representation sends the generator to `diag(u, u⁻¹)`. -/
theorem diag_ofAdd_one (u : ℂˣ) : diag u (Multiplicative.ofAdd 1) = unitsDiag u := by
  rw [diag_apply, toAdd_ofAdd, zpow_one]

/-- The parameter `u` is recovered from the diagonal representation. -/
theorem diag_injective : Function.Injective diag := by
  intro u v h
  have h1 := congrArg (fun ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ =>
    (ρ (Multiplicative.ofAdd 1)).1 0 0) h
  simp only [diag_ofAdd_one, coe_unitsDiag] at h1
  exact Units.ext (by simpa using h1)

/-- The set of diagonal representations of the infinite cyclic group. -/
def diagSet : Set (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) :=
  Set.range diag

/-- A representation of the infinite cyclic group is diagonal exactly when the two
off-diagonal entries of the image of the generator vanish. -/
theorem mem_diagSet_iff (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) :
    ρ ∈ diagSet ↔ (ρ (Multiplicative.ofAdd 1)).1 0 1 = 0 ∧ (ρ (Multiplicative.ofAdd 1)).1 1 0 = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    simp [diag_ofAdd_one, coe_unitsDiag]
  · rintro ⟨h01, h10⟩
    have hdet := sl2_det_eq (ρ (Multiplicative.ofAdd 1))
    rw [h01, zero_mul, sub_zero] at hdet
    have ha : (ρ (Multiplicative.ofAdd 1)).1 0 0 ≠ 0 := fun h => by simp [h] at hdet
    refine ⟨Units.mk0 _ ha, MonoidHom.ext_mint ?_⟩
    rw [diag_ofAdd_one]
    apply Subtype.ext
    rw [coe_unitsDiag]
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simpa using h01.symm
    · simpa using h10.symm
    · simp only [Fin.mk_one, Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_fin_one,
        Units.val_inv_eq_inv_val, Units.val_mk0]
      exact (eq_inv_of_mul_eq_one_right hdet).symm

/-- The matrix-entry function `ρ ↦ (ρ g) i j` as a regular function on the representations of
the infinite cyclic group. -/
def entry (g : Multiplicative ℤ) (i j : Fin 2) : coordinateRing (Multiplicative ℤ) :=
  ⟨fun ρ => (ρ g).1 i j, Algebra.subset_adjoin (Set.mem_range_self (g, i, j))⟩

/-- The value of an entry function at a representation. -/
theorem entry_apply (g : Multiplicative ℤ) (i j : Fin 2)
    (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) :
    (entry g i j : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ = (ρ g).1 i j :=
  rfl

/-- The diagonal representations are the common zeros of the two off-diagonal entry functions
of the generator. -/
theorem diagSet_eq_zeroLocus :
    diagSet = zeroLocus (coordinateRing (Multiplicative ℤ))
      {entry (Multiplicative.ofAdd 1) 0 1, entry (Multiplicative.ofAdd 1) 1 0} := by
  ext ρ
  rw [mem_diagSet_iff, mem_zeroLocus]
  simp [entry_apply]

/-- The set of diagonal representations is Zariski closed. -/
theorem isClosed_diagSet :
    IsClosed[zariskiTopology (coordinateRing (Multiplicative ℤ))] diagSet := by
  rw [diagSet_eq_zeroLocus]
  exact isClosed_zeroLocus _ _

/-- The matrix of the diagonal representation at the `n`-th power of the generator is
`diag(u ^ n, u ^ (-n))`. -/
theorem coe_diag (u : ℂˣ) (g : Multiplicative ℤ) :
    (diag u g).1 = !![((u ^ Multiplicative.toAdd g : ℂˣ) : ℂ), 0;
      0, (((u ^ Multiplicative.toAdd g)⁻¹ : ℂˣ) : ℂ)] := by
  rw [diag_apply, coe_unitsDiag]

/-- An integer power of a nonzero number becomes a polynomial after multiplication by a
suitable natural power. -/
theorem exists_polynomial_zpow (m : ℤ) :
    ∃ (p : ℂ[X]) (n : ℕ), ∀ u : ℂˣ, ((u ^ m : ℂˣ) : ℂ) * (u : ℂ) ^ n = p.eval (u : ℂ) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · exact ⟨X ^ k, 0, fun u => by simp⟩
  · refine ⟨1, k, fun u => ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    simp

/-- Every regular function on the representations of the infinite cyclic group restricts to a
Laurent polynomial on the diagonal representations: after multiplication by a power of `u` its
value at `diag u` is a polynomial in `u`. -/
theorem exists_laurent {f : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hf : f ∈ coordinateRing (Multiplicative ℤ)) :
    ∃ (p : ℂ[X]) (n : ℕ), ∀ u : ℂˣ, f (diag u) * (u : ℂ) ^ n = p.eval (u : ℂ) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨g, i, j⟩, rfl⟩ := hf
    fin_cases i <;> fin_cases j
    · obtain ⟨p, n, h⟩ := exists_polynomial_zpow (Multiplicative.toAdd g)
      exact ⟨p, n, fun u => by simpa [coe_diag] using h u⟩
    · exact ⟨0, 0, fun u => by simp [coe_diag]⟩
    · exact ⟨0, 0, fun u => by simp [coe_diag]⟩
    · obtain ⟨p, n, h⟩ := exists_polynomial_zpow (-Multiplicative.toAdd g)
      exact ⟨p, n, fun u => by simpa [coe_diag] using h u⟩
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

/-- A regular function that does not vanish on all diagonal representations has finitely many
zeros among them. -/
theorem finite_diagSet_inter_zeroLocus (f : coordinateRing (Multiplicative ℤ))
    (hf : f ∉ vanishingIdeal (coordinateRing (Multiplicative ℤ)) diagSet) :
    (diagSet ∩ zeroLocus (coordinateRing (Multiplicative ℤ)) {f}).Finite := by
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

/-- There are infinitely many diagonal representations. -/
theorem infinite_diagSet : diagSet.Infinite := by
  have : Infinite ℂˣ := Infinite.of_injective
    (fun n : ℕ => Units.mk0 ((n : ℂ) + 1) (Nat.cast_add_one_ne_zero n)) fun m n h => by
      have h1 : (m : ℂ) + 1 = (n : ℂ) + 1 := congrArg Units.val h
      exact_mod_cast add_right_cancel h1
  exact Set.infinite_range_of_injective diag_injective

/-- The points of the representation variety of the infinite cyclic group are Zariski
closed. -/
theorem isClosed_singleton_rep (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) :
    IsClosed[zariskiTopology (coordinateRing (Multiplicative ℤ))] ({ρ} : Set _) := by
  rw [isClosed_iff]
  refine ⟨Set.range fun ij : Fin 2 × Fin 2 => entry (Multiplicative.ofAdd 1) ij.1 ij.2 -
    algebraMap ℂ _ ((ρ (Multiplicative.ofAdd 1)).1 ij.1 ij.2), ?_⟩
  ext ρ'
  rw [mem_zeroLocus, Set.mem_singleton_iff]
  constructor
  · rintro rfl _ ⟨ij, rfl⟩
    simp [entry_apply]
  · intro h
    refine MonoidHom.ext_mint (Subtype.ext (Matrix.ext fun i j => ?_))
    have h1 := h _ ⟨(i, j), rfl⟩
    simpa [entry_apply, sub_eq_zero] using h1

/-- The diagonal representations of the infinite cyclic group, as an irreducible curve in the
representation variety. -/
noncomputable def diagCurve : Curve (coordinateRing (Multiplicative ℤ)) where
  carrier := diagSet
  isClosed := isClosed_diagSet
  isIrreducible := isIrreducible_of_infinite _ infinite_diagSet finite_diagSet_inter_zeroLocus
  dim_eq_one := dim_eq_one_of_infinite _ infinite_diagSet finite_diagSet_inter_zeroLocus
    fun ρ _ => isClosed_singleton_rep ρ
  finiteType := finiteType_quotient _ _
  existsUnique_eval := existsUnique_eval_of_isClosed _ coordinateRing.eq_of_forall_apply_eq
    coordinateRing.exists_forall_eq_apply isClosed_diagSet

/-- The curve of diagonal representations has the set of diagonal representations as its
points. -/
theorem diagCurve_carrier : diagCurve.carrier = diagSet :=
  rfl

/-- The character of the diagonal representation takes the value `u + u⁻¹` at the generator. -/
theorem character_diag (u : ℂˣ) :
    character (diag u) (Multiplicative.ofAdd 1) = (u : ℂ) + ((u⁻¹ : ℂˣ) : ℂ) := by
  simp [character, diag_ofAdd_one, coe_unitsDiag, Matrix.trace_fin_two]

/-- Every complex number is of the form `u + u⁻¹` with `u` nonzero. -/
theorem exists_units_add_inv (x : ℂ) : ∃ u : ℂˣ, (u : ℂ) + ((u⁻¹ : ℂˣ) : ℂ) = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (x ^ 2 - 4)
  have hu : (x + z) / 2 * ((x - z) / 2) = 1 := by linear_combination (1 / 4 : ℂ) * hz
  refine ⟨⟨(x + z) / 2, (x - z) / 2, hu, by rw [mul_comm]; exact hu⟩, ?_⟩
  simp only [Units.inv_mk]
  ring

/-- Every character of the infinite cyclic group is the character of a diagonal
representation. -/
theorem characterMap_image_diagSet : characterMapB '' diagSet = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro χ
  obtain ⟨u, hu⟩ := exists_units_add_inv (evalT χ)
  refine ⟨diag u, ⟨u, rfl⟩, evalT.injective ?_⟩
  rw [evalT_apply, evalT_apply] at *
  exact (character_diag u).trans hu

/-- The image of the curve of diagonal representations under the character map is Zariski
dense in the curve of all characters (it is all of it). -/
theorem closure_characterMap_image_diagCurve :
    @closure _ (zariskiTopology (characterCoordinateRing (Multiplicative ℤ)))
      (characterMapB '' diagCurve.carrier) = curve.carrier := by
  rw [diagCurve_carrier, characterMap_image_diagSet, curve_carrier]
  exact @closure_univ _ (zariskiTopology _)

end CharacterVariety.Cyclic
