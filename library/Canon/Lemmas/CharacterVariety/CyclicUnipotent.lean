/-
The curve of upper unipotent representations of the infinite cyclic group in `SL₂(ℂ)`: a curve
of representations on which the character is constant.
-/
import Canon.Lemmas.CharacterVariety.CyclicDiagonal

/-!
# The unipotent representations of the infinite cyclic group

The representations `t ↦ [[1, s], [0, 1]]` of the infinite cyclic group `Multiplicative ℤ`, with
generator `t = Multiplicative.ofAdd 1`, form an irreducible curve in its variety of
representations in `SL₂(ℂ)`: a line with coordinate `s`.  All of them have the character of the
trivial representation, so the projection to characters is constant on this curve.

## Main statements

* `CharacterVariety.Cyclic.upper`: the representation `t ↦ [[1, s], [0, 1]]`.
* `CharacterVariety.Cyclic.exists_polynomial_upper`: regular functions restrict to polynomials
  in `s`.
* `CharacterVariety.Cyclic.upperCurve`: the unipotent representations as an irreducible curve.
* `CharacterVariety.Cyclic.characterMapB_upper`: the character is constant on this curve.
* `CharacterVariety.Cyclic.closure_characterMapB_image_upperCurve_ne`: the image of this curve
  is not dense in the curve of all characters.
* `CharacterVariety.Cyclic.not_exists_characterMapB_diag_eq`: in contrast, the character is not
  constant on the curve of diagonal representations.
-/

namespace CharacterVariety.Cyclic

open Polynomial AlgebraicSet Topology Matrix

/-- The unipotent representation of the infinite cyclic group sending the generator to the
upper triangular matrix with entries `1, s, 0, 1`. -/
def upper (s : ℂ) : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ :=
  zpowersHom _ (sl2Upper s)

/-- The unipotent representation sends the `m`-th power of the generator to the upper
triangular matrix with entries `1, m s, 0, 1`. -/
theorem upper_apply (s : ℂ) (g : Multiplicative ℤ) :
    upper s g = sl2Upper (((Multiplicative.toAdd g : ℤ) : ℂ) * s) := by
  rw [upper, zpowersHom_apply, sl2Upper_zpow]

/-- The matrix of the unipotent representation at the `m`-th power of the generator. -/
theorem coe_upper (s : ℂ) (g : Multiplicative ℤ) :
    (upper s g).1 = !![1, ((Multiplicative.toAdd g : ℤ) : ℂ) * s; 0, 1] := by
  rw [upper_apply, coe_sl2Upper]

/-- The unipotent representation sends the generator to the upper triangular matrix with
entries `1, s, 0, 1`. -/
theorem upper_ofAdd_one (s : ℂ) : upper s (Multiplicative.ofAdd 1) = sl2Upper s := by
  rw [upper, zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- The parameter `s` is recovered from the unipotent representation. -/
theorem upper_injective : Function.Injective upper := by
  intro s s' h
  have h1 := congrArg (fun ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ =>
    (ρ (Multiplicative.ofAdd 1)).1 0 1) h
  simpa [upper_ofAdd_one, coe_sl2Upper] using h1

/-- The set of upper unipotent representations of the infinite cyclic group. -/
def upperSet : Set (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) :=
  Set.range upper

/-- A representation of the infinite cyclic group is upper unipotent exactly when the image of
the generator has diagonal entries `1` and lower left entry `0`. -/
theorem mem_upperSet_iff (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) :
    ρ ∈ upperSet ↔ (ρ (Multiplicative.ofAdd 1)).1 0 0 = 1 ∧
      (ρ (Multiplicative.ofAdd 1)).1 1 0 = 0 ∧ (ρ (Multiplicative.ofAdd 1)).1 1 1 = 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    simp [upper_ofAdd_one, coe_sl2Upper]
  · rintro ⟨h00, h10, h11⟩
    refine ⟨(ρ (Multiplicative.ofAdd 1)).1 0 1, MonoidHom.ext_mint ?_⟩
    rw [upper_ofAdd_one]
    apply Subtype.ext
    rw [coe_sl2Upper]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h00.symm
    · simp
    · simpa using h10.symm
    · simpa using h11.symm

/-- The upper unipotent representations are the common zeros of three regular functions. -/
theorem upperSet_eq_zeroLocus :
    upperSet = zeroLocus (coordinateRing (Multiplicative ℤ))
      {entry (Multiplicative.ofAdd 1) 0 0 - 1, entry (Multiplicative.ofAdd 1) 1 0,
        entry (Multiplicative.ofAdd 1) 1 1 - 1} := by
  ext ρ
  rw [mem_upperSet_iff, mem_zeroLocus]
  simp [entry_apply, sub_eq_zero]

/-- The set of upper unipotent representations is Zariski closed. -/
theorem isClosed_upperSet :
    IsClosed[zariskiTopology (coordinateRing (Multiplicative ℤ))] upperSet := by
  rw [upperSet_eq_zeroLocus]
  exact isClosed_zeroLocus _ _

/-- Every regular function on the representations of the infinite cyclic group restricts to a
polynomial on the upper unipotent representations: its value at `upper s` is a polynomial in
`s`. -/
theorem exists_polynomial_upper {f : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hf : f ∈ coordinateRing (Multiplicative ℤ)) :
    ∃ p : ℂ[X], ∀ s : ℂ, f (upper s) = p.eval s := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨g, i, j⟩, rfl⟩ := hf
    fin_cases i <;> fin_cases j
    · exact ⟨1, fun s => by simp [coe_upper]⟩
    · exact ⟨C ((Multiplicative.toAdd g : ℤ) : ℂ) * X, fun s => by simp [coe_upper]⟩
    · exact ⟨0, fun s => by simp [coe_upper]⟩
    · exact ⟨1, fun s => by simp [coe_upper]⟩
  | algebraMap r => exact ⟨C r, fun s => by simp⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    exact ⟨p + q, fun s => by simp only [Pi.add_apply, eval_add, hp s, hq s]⟩
  | mul f g _ _ ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    exact ⟨p * q, fun s => by simp only [Pi.mul_apply, eval_mul, hp s, hq s]⟩

/-- A regular function that does not vanish on all upper unipotent representations has finitely
many zeros among them. -/
theorem finite_upperSet_inter_zeroLocus (f : coordinateRing (Multiplicative ℤ))
    (hf : f ∉ vanishingIdeal (coordinateRing (Multiplicative ℤ)) upperSet) :
    (upperSet ∩ zeroLocus (coordinateRing (Multiplicative ℤ)) {f}).Finite := by
  obtain ⟨p, hp⟩ := exists_polynomial_upper f.2
  have hp0 : p ≠ 0 := by
    rintro rfl
    apply hf
    rintro _ ⟨s, rfl⟩
    simpa using hp s
  have hroots : {c : ℂ | p.IsRoot c}.Finite := by
    have : {c : ℂ | p.IsRoot c} = (p.roots.toFinset : Set ℂ) := by
      ext c
      simp [hp0]
    rw [this]
    exact Finset.finite_toSet _
  refine (hroots.image upper).subset ?_
  rintro _ ⟨⟨s, rfl⟩, hz⟩
  refine ⟨s, ?_, rfl⟩
  have h0 : (f : _ → ℂ) (upper s) = 0 := hz f (Set.mem_singleton _)
  have h := hp s
  rw [h0] at h
  exact h.symm

/-- There are infinitely many upper unipotent representations. -/
theorem infinite_upperSet : upperSet.Infinite :=
  Set.infinite_range_of_injective upper_injective

/-- The upper unipotent representations of the infinite cyclic group, as an irreducible curve in
the representation variety. -/
noncomputable def upperCurve : Curve (coordinateRing (Multiplicative ℤ)) where
  carrier := upperSet
  isClosed := isClosed_upperSet
  isIrreducible := isIrreducible_of_infinite _ infinite_upperSet finite_upperSet_inter_zeroLocus
  dim_eq_one := dim_eq_one_of_infinite _ infinite_upperSet finite_upperSet_inter_zeroLocus
    fun ρ _ => isClosed_singleton_rep ρ
  finiteType := finiteType_quotient _ _
  existsUnique_eval := existsUnique_eval_of_isClosed _ coordinateRing.eq_of_forall_apply_eq
    coordinateRing.exists_forall_eq_apply isClosed_upperSet

/-- The curve of upper unipotent representations has the set of upper unipotent representations
as its points. -/
theorem upperCurve_carrier : upperCurve.carrier = upperSet :=
  rfl

/-- The character of an upper unipotent representation is the constant `2`. -/
theorem character_upper (s : ℂ) (g : Multiplicative ℤ) : character (upper s) g = 2 := by
  rw [character, upper_apply, trace_sl2Upper]

/-- The character is constant on the upper unipotent representations: each of them has the
character of the trivial representation `upper 0`. -/
theorem characterMapB_upper (s : ℂ) : characterMapB (upper s) = characterMapB (upper 0) :=
  Subtype.ext (funext fun g => by
    change character (upper s) g = character (upper 0) g
    rw [character_upper, character_upper])

/-- In contrast, the character is not constant on the curve of diagonal representations: the
characters of `diag 1` and `diag 2` take the values `2` and `5/2` at the generator. -/
theorem not_exists_characterMapB_diag_eq :
    ¬ ∃ χ : characterSet (Multiplicative ℤ), ∀ ρ ∈ diagCurve.carrier, characterMapB ρ = χ := by
  rintro ⟨χ, h⟩
  have h1 := h (diag 1) ⟨1, rfl⟩
  have h2 := h (diag (Units.mk0 2 two_ne_zero)) ⟨_, rfl⟩
  have h3 := congrArg (fun χ : characterSet (Multiplicative ℤ) => χ.1 (Multiplicative.ofAdd 1))
    (h1.trans h2.symm)
  change character (diag 1) _ = character (diag _) _ at h3
  rw [character_diag, character_diag] at h3
  norm_num at h3

/-- The image of the curve of unipotent representations under the character map is the single
character of the trivial representation. -/
theorem characterMapB_image_upperCurve :
    characterMapB '' upperCurve.carrier = {characterMapB (upper 0)} := by
  ext χ
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact characterMapB_upper s
  · rintro rfl
    exact ⟨upper 0, ⟨0, rfl⟩, rfl⟩

/-- The image of the curve of unipotent representations under the character map is not Zariski
dense in the curve of all characters. -/
theorem closure_characterMapB_image_upperCurve_ne :
    @closure _ (zariskiTopology (characterCoordinateRing (Multiplicative ℤ)))
      (characterMapB '' upperCurve.carrier) ≠ curve.carrier := by
  rw [characterMapB_image_upperCurve,
    @IsClosed.closure_eq _ (zariskiTopology _) _ (isClosed_singleton _), curve_carrier]
  intro h
  have h0 : evalT.symm 0 ∈ ({characterMapB (upper 0)} : Set (characterSet (Multiplicative ℤ))) :=
    h ▸ Set.mem_univ _
  have h1 : evalT.symm 1 ∈ ({characterMapB (upper 0)} : Set (characterSet (Multiplicative ℤ))) :=
    h ▸ Set.mem_univ _
  have h2 : evalT.symm (0 : ℂ) = evalT.symm 1 := h0.trans h1.symm
  exact zero_ne_one (evalT.symm.injective h2)

end CharacterVariety.Cyclic
