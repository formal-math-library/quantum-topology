/-
Tests of bigraded complexes over F[U,V]/(UV).
-/
import Canon.BorderedKnot.UVComplex
import Canon.Lemmas.BorderedKnot.HomologyPieces
import Canon.Lemmas.BorderedKnot.OneVariable
import Canon.Lemmas.BorderedKnot.Restriction
import Canon.Lemmas.BorderedKnot.TerminalLaws
import Canon.Lemmas.StatementNotions.BorderedKnot.HomologySplitting
import Canon.Lemmas.StatementNotions.BorderedKnot.OneVariableHomology
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of bigraded complexes over `F[U, V] / (U V)`

* The ring: `U V = 0`, the constant one and the positive powers of `U` and of `V` are a basis over
  `F`, and the augmentation kills both variables.
* The bidegrees of `U` and `V`.
* The arrow `x ↦ V y`: a complex whose homology has a class killed by `V`, and whose hat
  complex has no differential.
* The arrow `x ↦ y`: acyclic after setting `U` and `V` to zero.
* Failures: a differential that does not square to zero, one of the wrong bidegree, and an
  isomorphism that moves the grading.
* Complexes over one variable: the arrow `x ↦ v ^ 2 y` and its restriction, failures of each law,
  and the recovery of a complex from its extension of scalars by setting `U` to zero.
* From `v` to `v ^ 2`: a complex with integral Alexander gradings is in exactly one way a matrix
  in `v ^ 2`, the degree of the variable matters, half-integral gradings occur, and setting the
  variable to zero gives the constant terms, which form a complex over the field.
* The complex of the unknot: its hat homology is one-dimensional, in bidegree `(0, 0)`.
* The grading `KH⁻`, in which the variable lowers the bidegree by `(2, 1)`.
* The staircase with three generators, the complex of the right-handed trefoil: both variables
  occur, its homology by generators and relations, and its hat class in bidegree `(-2, -1)`.
* The homology is the direct sum of its pieces, and gives back the homology over one variable.
* `U` and `V` shift the pieces of homology, and adjoining an acyclic pair gives isomorphic
  bigraded homology.
-/

namespace BorderedKnot

namespace UVComplexSanity

open MvPolynomial BigradedUVComplex

set_option maxSynthPendingDepth 3

/-! ### The ring -/

/-- `U V = 0`. -/
theorem U_mul_V : UVRing.U * UVRing.V = 0 := by
  rw [UVRing.U, UVRing.V, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

/-- The value in `F[t]` with one variable sent to `t` and the other to zero. -/
noncomputable def onAxis (j : Fin 2) : UVRing →+* Polynomial (ZMod 2) :=
  Ideal.Quotient.lift _ (eval₂Hom Polynomial.C fun i => if i = j then Polynomial.X else 0)
    fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      fin_cases j <;> simp

/-- No power of either variable vanishes, and they are different. -/
theorem powers_ne_zero :
    (∀ n : ℕ, UVRing.U ^ n ≠ 0 ∧ UVRing.V ^ n ≠ 0) ∧ UVRing.U ≠ UVRing.V := by
  have hU : onAxis 0 UVRing.U = Polynomial.X := by simp [onAxis, UVRing.U]
  have hV : onAxis 1 UVRing.V = Polynomial.X := by simp [onAxis, UVRing.V]
  have hV' : onAxis 0 UVRing.V = 0 := by simp [onAxis, UVRing.V]
  refine ⟨fun n => ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have := congrArg (onAxis 0) h
    rw [map_pow, hU, map_zero] at this
    exact pow_ne_zero n Polynomial.X_ne_zero this
  · have := congrArg (onAxis 1) h
    rw [map_pow, hV, map_zero] at this
    exact pow_ne_zero n Polynomial.X_ne_zero this
  · have := congrArg (onAxis 0) h
    rw [hU, hV'] at this
    exact Polynomial.X_ne_zero this

/-- The two variables differ. -/
theorem U_ne_V : UVRing.U ≠ UVRing.V := powers_ne_zero.2

/-- The values on the two axes: a constant and a polynomial in the variable of the axis have
themselves as their value, the other variable vanishes. -/
theorem onAxis_values :
    (∀ (a : ZMod 2) j, onAxis j (algebraMap (ZMod 2) UVRing a) = Polynomial.C a) ∧
      (∀ p, onAxis 0 (Polynomial.aeval UVRing.U p) = p) ∧
      (∀ p, onAxis 1 (Polynomial.aeval UVRing.V p) = p) ∧
      onAxis 0 UVRing.V = 0 ∧ onAxis 1 UVRing.U = 0 := by
  have hC : ∀ (b : ZMod 2) j, onAxis j (algebraMap (ZMod 2) UVRing b) = Polynomial.C b := by
    intro b j
    change onAxis j (Ideal.Quotient.mk _ (MvPolynomial.C b)) = _
    simp [onAxis]
  have hU : onAxis 0 UVRing.U = Polynomial.X := by simp [onAxis, UVRing.U]
  have hV : onAxis 1 UVRing.V = Polynomial.X := by simp [onAxis, UVRing.V]
  refine ⟨hC, fun p => ?_, fun p => ?_, by simp [onAxis, UVRing.V], by simp [onAxis, UVRing.U]⟩ <;>
  · induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n b =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow, hC, hU, hV,
        Polynomial.C_mul_X_pow_eq_monomial]

/-- Every element is `c + U f(U) + V g(V)` for exactly one constant `c` and one pair of polynomials
`f`, `g`: one, the powers of `U` and those of `V` are a basis over `F`. -/
theorem existsUnique_normalForm (x : UVRing) :
    ∃! p : ZMod 2 × Polynomial (ZMod 2) × Polynomial (ZMod 2),
      x = algebraMap (ZMod 2) UVRing p.1 + UVRing.U * Polynomial.aeval UVRing.U p.2.1 +
        UVRing.V * Polynomial.aeval UVRing.V p.2.2 := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction q using MvPolynomial.induction_on with
    | C a => exact ⟨(a, 0, 0), by simp; rfl⟩
    | add q r hq hr =>
      obtain ⟨⟨a, f, g⟩, hq⟩ := hq
      obtain ⟨⟨b, f', g'⟩, hr⟩ := hr
      refine ⟨(a + b, f + f', g + g'), ?_⟩
      rw [map_add, hq, hr]
      simp only [map_add]
      ring
    | mul_X q i hq =>
      obtain ⟨⟨a, f, g⟩, hq⟩ := hq
      rw [map_mul, hq]
      fin_cases i
      · refine ⟨(0, Polynomial.C a + Polynomial.X * f, 0), ?_⟩
        change _ * UVRing.U = _
        simp only [map_add, map_mul, map_zero, Polynomial.aeval_C, Polynomial.aeval_X]
        linear_combination Polynomial.aeval UVRing.V g * U_mul_V
      · refine ⟨(0, 0, Polynomial.C a + Polynomial.X * g), ?_⟩
        change _ * UVRing.V = _
        simp only [map_add, map_mul, map_zero, Polynomial.aeval_C, Polynomial.aeval_X]
        linear_combination Polynomial.aeval UVRing.U f * U_mul_V
  · rintro ⟨a, f, g⟩ ⟨b, f', g'⟩ rfl h
    obtain ⟨hC, hU, hV, hV', hU'⟩ := onAxis_values
    have hX : onAxis 0 UVRing.U = Polynomial.X := by simpa using hU Polynomial.X
    have hY : onAxis 1 UVRing.V = Polynomial.X := by simpa using hV Polynomial.X
    have h0 := congrArg (onAxis 0) h
    have h1 := congrArg (onAxis 1) h
    simp only [map_add, map_mul, hC, hU, hV, hV', hU', hX, hY, zero_mul, add_zero] at h0 h1
    obtain rfl : a = b := by simpa using congrArg (Polynomial.coeff · 0) h0
    rw [add_right_inj] at h0 h1
    rw [mul_left_cancel₀ Polynomial.X_ne_zero h0, mul_left_cancel₀ Polynomial.X_ne_zero h1]

/-- The augmentation kills both variables and keeps one. -/
theorem augmentation_values :
    UVRing.augmentation UVRing.U = 0 ∧ UVRing.augmentation UVRing.V = 0 ∧
      UVRing.augmentation 1 = 1 := by
  simp [UVRing.augmentation, UVRing.U, UVRing.V]

/-- Multiplying by `U` lowers the bidegree by `(2, 1)`, multiplying by `V` raises it by `(0, 1)`. -/
theorem uvPiece_values {G : Type} (M : G → ℤ) (A : G → ℚ) (g : G) :
    Finsupp.single g (1 : UVRing) ∈ uvPiece M A (M g) (A g) ∧
      Finsupp.single g UVRing.U ∈ uvPiece M A (M g - 2) (A g - 1) ∧
      Finsupp.single g UVRing.V ∈ uvPiece M A (M g) (A g + 1) := by
  refine ⟨Submodule.subset_span ⟨g, 0, 0, ?_⟩, Submodule.subset_span ⟨g, 1, 0, ?_⟩,
    Submodule.subset_span ⟨g, 0, 1, ?_⟩⟩ <;> simp

/-- Some piece without a non-zero element: no `U ^ a V ^ b` has odd Maslov degree. -/
theorem uvPiece_odd :
    uvPiece (G := Unit) (fun _ => 0) (fun _ => 0) 1 0 = ⊥ := by
  refine (Submodule.span_eq_bot).2 ?_
  rintro v ⟨g, a, b, hM, -⟩
  simp only at hM
  omega

/-! ### Two arrows -/

/-- Two generators `x`, `y` with `d x = r y`. -/
noncomputable abbrev arrow (M : Fin 2 → ℤ) (A : Fin 2 → ℚ) (r : UVRing) : BigradedUVComplex where
  Gen := Fin 2
  fintype := inferInstance
  maslov := M
  alexander := A
  differential := Finsupp.linearCombination UVRing fun g =>
    if g = 0 then Finsupp.single 1 r else 0

/-- The gradings `(1, 1)` and `(0, 0)`. -/
noncomputable abbrev vArrow : BigradedUVComplex :=
  arrow (fun g => if g = 0 then 1 else 0) (fun g => if g = 0 then 1 else 0) UVRing.V

/-- The gradings `(1, 0)` and `(0, 0)`. -/
noncomputable abbrev unitArrow : BigradedUVComplex :=
  arrow (fun g => if g = 0 then 1 else 0) (fun _ => 0) 1

theorem arrow_single (M : Fin 2 → ℤ) (A : Fin 2 → ℚ) (r c : UVRing) (g : Fin 2) :
    (arrow M A r).differential (Finsupp.single g c) =
      if g = 0 then Finsupp.single (1 : Fin 2) (c * r) else 0 := by
  fin_cases g <;> simp [arrow, Finsupp.linearCombination_single, Finsupp.smul_single]

theorem arrow_sq (M : Fin 2 → ℤ) (A : Fin 2 → ℚ) (r : UVRing) :
    (arrow M A r).differential ∘ₗ (arrow M A r).differential = 0 := by
  refine Finsupp.lhom_ext fun g c => ?_
  show (arrow M A r).differential ((arrow M A r).differential (Finsupp.single g c)) = 0
  rw [arrow_single]
  split
  · exact (arrow_single M A r (c * r) 1).trans (if_neg (by decide))
  · exact map_zero _

theorem arrow_isComplex (M : Fin 2 → ℤ) (A : Fin 2 → ℚ) (r : UVRing)
    (h : ∀ a b : ℕ, Finsupp.single (1 : Fin 2) (UVRing.U ^ a * UVRing.V ^ b * r) ∈
      uvPiece M A (M 0 - 2 * a - 1) (A 0 - a + b)) : (arrow M A r).IsComplex := by
  refine ⟨arrow_sq _ _ _, fun d s v hv => ?_⟩
  induction hv using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
  | smul c u _ hu =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ c hu
  | mem u hu =>
    obtain ⟨g, a, b, hM, hA, rfl⟩ := hu
    rw [arrow_single]
    split
    · next e =>
      subst e hM hA
      exact h a b
    · exact zero_mem _

/-- Both arrows are complexes. -/
theorem isComplex_examples : vArrow.IsComplex ∧ unitArrow.IsComplex := by
  refine ⟨arrow_isComplex _ _ _ fun a b => ?_, arrow_isComplex _ _ _ fun a b => ?_⟩
  · refine Submodule.subset_span ⟨(1 : Fin 2), a, b + 1, by simp, ?_, ?_⟩
    · simp; ring
    · rw [pow_succ, mul_assoc]
  · exact Submodule.subset_span ⟨(1 : Fin 2), a, b, by simp, by simp, by rw [mul_one]⟩

/-- A differential that does not square to zero. -/
theorem not_isComplex_square :
    ¬ BigradedUVComplex.IsComplex
      ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, LinearMap.id⟩ := by
  intro h
  have := DFunLike.congr_fun h.1 (Finsupp.single () 1)
  exact (powers_ne_zero.1 0).1 (by simpa using (Finsupp.single_eq_zero.1 this))

/-- With `y` one Alexander degree too high the arrow with coefficient one has the wrong bidegree. -/
theorem not_isComplex_degree :
    ¬ (arrow (fun g => if g = 0 then 1 else 0) (fun g => if g = 0 then 0 else 1) 1).IsComplex := by
  intro h
  have hm := h.2 1 0 (Finsupp.single (0 : Fin 2) 1)
    (Submodule.subset_span ⟨(0 : Fin 2), 0, 0, by simp, by simp, by simp⟩)
  rw [arrow_single, if_pos rfl] at hm
  have hbot : uvPiece (fun g : Fin 2 => if g = 0 then (1 : ℤ) else 0)
      (fun g => if g = 0 then (0 : ℚ) else 1) (1 - 1) 0 = ⊥ := by
    refine (Submodule.span_eq_bot).2 ?_
    rintro v ⟨g, a, b, hM, hA, -⟩
    exfalso
    fin_cases g <;> simp at hM hA
    · omega
    · have : a = 0 := by omega
      subst this
      simp at hA
      linarith [(Nat.cast_nonneg b : (0 : ℚ) ≤ b)]
  have := (Submodule.mem_bot _).1 (hbot.le hm)
  exact (powers_ne_zero.1 0).1 (by simpa using Finsupp.single_eq_zero.1 this)

/-- The path `x ↦ V y`, `y ↦ V z`, with `x`, `y`, `z` in the bidegrees `(5, 3)`, `(4, 2)`,
`(3, 1)`: its square sends `x` to `V ^ 2 z`. -/
noncomputable abbrev vPath : BigradedUVComplex where
  Gen := Fin 3
  fintype := inferInstance
  maslov g := if g = 0 then 5 else if g = 1 then 4 else 3
  alexander g := if g = 0 then 3 else if g = 1 then 2 else 1
  differential := Finsupp.linearCombination UVRing fun g =>
    if g = 0 then Finsupp.single 1 UVRing.V
    else if g = 1 then Finsupp.single 2 UVRing.V else 0

/-- Arrows of the right bidegree whose composite is not zero give no complex. -/
theorem not_isComplex_vPath : ¬ vPath.IsComplex := fun h => by
  have e := DFunLike.congr_fun h.1 (Finsupp.single (0 : Fin 3) 1)
  simp [Finsupp.linearCombination_single, Finsupp.smul_single] at e
  exact (powers_ne_zero.1 2).2 (by rw [pow_two]; exact e)

/-- The path `x ↦ U y`, `y ↦ V z`, with `x`, `y`, `z` in the bidegrees `(0, 0)`, `(1, 1)`,
`(0, 0)`. -/
noncomputable abbrev uvPath : BigradedUVComplex where
  Gen := Fin 3
  fintype := inferInstance
  maslov g := if g = 1 then 1 else 0
  alexander g := if g = 1 then 1 else 0
  differential := Finsupp.linearCombination UVRing fun g =>
    if g = 0 then Finsupp.single 1 UVRing.U
    else if g = 1 then Finsupp.single 2 UVRing.V else 0

/-- `U` followed by `V` is zero: this path is a complex, though the one with `V` twice is not. -/
theorem uvPath_isComplex : uvPath.IsComplex := by
  have d : ∀ (g : Fin 3) (r : UVRing), uvPath.differential (Finsupp.single g r) =
      if g = 0 then Finsupp.single (1 : Fin 3) (r * UVRing.U)
      else if g = 1 then Finsupp.single (2 : Fin 3) (r * UVRing.V) else 0 := by
    intro g r
    fin_cases g <;> simp [Finsupp.linearCombination_single, Finsupp.smul_single]
  refine ⟨Finsupp.lhom_ext fun (g : Fin 3) r => ?_, fun p s v hv => ?_⟩
  · change uvPath.differential (uvPath.differential (Finsupp.single g r)) = 0
    rw [d]
    split
    · erw [d]
      simp [mul_assoc, U_mul_V]
    · split
      · erw [d]
        simp
      · exact map_zero _
  · induction hv using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | smul r u _ hu => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ r hu
    | mem u hu =>
      obtain ⟨g, a, b, hM, hA, rfl⟩ := hu
      revert hM hA
      revert g
      intro (g : Fin 3) hM hA
      rw [d]
      split
      · rename_i e
        subst e
        refine Submodule.subset_span ⟨(1 : Fin 3), a + 1, b, ?_, ?_, by rw [pow_succ]; ring_nf⟩
        · simp at hM ⊢; omega
        · simp at hA ⊢; linarith
      · split
        · rename_i e
          subst e
          refine Submodule.subset_span ⟨(2 : Fin 3), a, b + 1, ?_, ?_, by rw [pow_succ]; ring_nf⟩
          · simp at hM ⊢; omega
          · simp at hA ⊢; linarith
        · exact zero_mem _

/-- A basis element has its own bidegree. -/
theorem basis_mem_piece : ∀ (C : BigradedUVComplex) (g : C.Gen),
    Finsupp.single g (1 : UVRing) ∈ C.piece (C.maslov g) (C.alexander g) :=
  fun C g => (uvPiece_values C.maslov C.alexander g).1

/-- The cycle `y` of the arrow with coefficient `V`. -/
noncomputable def yCycle : LinearMap.ker vArrow.differential :=
  ⟨Finsupp.single (1 : Fin 2) 1, LinearMap.mem_ker.2 ((arrow_single _ _ _ 1 1).trans
    (if_neg (by decide)))⟩

/-- `y` gives a class of bidegree `(0, 0)` that is killed by `V` but is not zero. -/
theorem homology_class :
    Submodule.Quotient.mk yCycle ∈ vArrow.homologyPiece 0 0 ∧
      (UVRing.V • Submodule.Quotient.mk yCycle : vArrow.homology) = 0 ∧
      (Submodule.Quotient.mk yCycle : vArrow.homology) ≠ 0 := by
  refine ⟨⟨yCycle, Submodule.subset_span ⟨(1 : Fin 2), 0, 0, ?_, ?_, ?_⟩, rfl⟩, ?_, ?_⟩
  · simp
  · simp
  · simp [yCycle]
  · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨Finsupp.single (0 : Fin 2) 1, ?_⟩
    erw [arrow_single, if_pos rfl]
    simp [yCycle]
  · rw [Ne, Submodule.Quotient.mk_eq_zero]
    rintro ⟨v, hv⟩
    have e : ∀ w : Fin 2 →₀ UVRing,
        UVRing.augmentation (vArrow.differential w (1 : Fin 2)) = 0 := by
      intro w
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add u w hu hw => rw [map_add, Finsupp.add_apply, map_add, hu, hw, add_zero]
      | single g c =>
        erw [arrow_single]
        split
        · erw [Finsupp.single_eq_same]
          rw [map_mul, augmentation_values.2.1, mul_zero]
        · simp
    have h1 := congrArg (fun w : Fin 2 →₀ UVRing => UVRing.augmentation (w 1)) hv
    simp only [Submodule.subtype_apply, yCycle] at h1
    erw [e v, Finsupp.single_eq_same, map_one] at h1
    exact zero_ne_one h1

/-- The arrow with coefficient one is acyclic. -/
theorem unitArrow_acyclic : Subsingleton unitArrow.homology := by
  refine subsingleton_of_forall_eq 0 fun h => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  have e : ∀ w : Fin 2 →₀ UVRing,
      unitArrow.differential w = Finsupp.single (1 : Fin 2) (w 0) := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, hu, hv, Finsupp.add_apply, Finsupp.single_add]
    | single g c => erw [arrow_single]; fin_cases g <;> simp
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨Finsupp.single (0 : Fin 2) (z (1 : Fin 2)), ?_⟩
  have h0 : z (0 : Fin 2) = 0 := Finsupp.single_eq_zero.1 ((e z).symm.trans (LinearMap.mem_ker.1 hz))
  refine (e _).trans (Finsupp.ext fun g => ?_)
  revert g
  intro (g : Fin 2)
  fin_cases g <;> simp [h0]

/-- In the hat complex of `x ↦ V y` the generator `x` has bidegree `(1, 1)` and no other. -/
theorem hatPiece_values :
    Finsupp.single (0 : Fin 2) (1 : ZMod 2) ∈ vArrow.hatPiece 1 1 ∧
      Finsupp.single (0 : Fin 2) (1 : ZMod 2) ∉ vArrow.hatPiece 1 0 ∧
      vArrow.hatPiece 1 0 = ⊥ := by
  have e : vArrow.hatPiece 1 0 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => Finsupp.ext fun g => ?_
    refine (Finsupp.mem_supported' _ _).1 hv g fun h => ?_
    revert h
    revert g
    intro (g : Fin 2)
    fin_cases g <;> simp [vArrow, arrow]
  refine ⟨Finsupp.single_mem_supported (ZMod 2) _ (by simp [vArrow, arrow]), fun h => ?_, e⟩
  exact Finsupp.single_ne_zero.2 one_ne_zero ((Submodule.mem_bot _).1 (e.le h))

/-- A homogeneous basis element of the hat complex has the Alexander grading of its piece. -/
theorem hatPiece_alexander :
    ∀ (C : BigradedUVComplex) (g : C.Gen) (d : ℤ) (s : ℚ),
      Finsupp.single g (1 : ZMod 2) ∈ C.hatPiece d s → C.alexander g = s := by
  intro C g d s h
  by_contra hne
  exact one_ne_zero <| (Finsupp.single_eq_same (a := g) (b := (1 : ZMod 2))).symm.trans
    ((Finsupp.mem_supported' _ _).1 h g fun a => hne a.2)

theorem hatDifferential_single (M : Fin 2 → ℤ) (A : Fin 2 → ℚ) (r : UVRing) (g : Fin 2) :
    (arrow M A r).hatDifferential (Finsupp.single g 1) =
      if g = 0 then Finsupp.single (1 : Fin 2) (UVRing.augmentation r) else 0 := by
  classical
  unfold BigradedUVComplex.hatDifferential
  erw [Finsupp.linearCombination_single, one_smul, arrow_single]
  split
  · erw [Finsupp.mapRange_single, one_mul]
  · exact Finsupp.mapRange_zero

/-- Setting `U` and `V` to zero, `x` still bounds in the unit arrow and not in the other. -/
theorem hatDifferential_values :
    vArrow.hatDifferential (Finsupp.single (0 : Fin 2) 1) = 0 ∧
      unitArrow.hatDifferential (Finsupp.single (0 : Fin 2) 1) = Finsupp.single (1 : Fin 2) 1 := by
  refine ⟨?_, ?_⟩
  · erw [hatDifferential_single, if_pos rfl, augmentation_values.2.1, Finsupp.single_zero]
  · erw [hatDifferential_single, if_pos rfl, map_one]

/-- The hat homology of `x ↦ V y` contains `y`, that of `x ↦ y` nothing in bidegree `(0, 0)`. -/
theorem hatHomology_values :
    (∃ h : vArrow.hatHomology 0 0, h ≠ 0) ∧ ∀ h : unitArrow.hatHomology 0 0, h = 0 := by
  refine ⟨⟨Submodule.Quotient.mk ⟨Finsupp.single (1 : Fin 2) 1, ?_, ?_⟩, ?_⟩, fun h => ?_⟩
  · exact LinearMap.mem_ker.2 ((hatDifferential_single _ _ _ 1).trans (if_neg (by decide)))
  · exact Finsupp.single_mem_supported (ZMod 2) _ (by simp [vArrow, arrow])
  · rw [Ne, Submodule.Quotient.mk_eq_zero]
    rintro ⟨v, -, hv⟩
    have e : vArrow.hatDifferential = 0 := by
      refine Finsupp.lhom_ext fun g c => ?_
      rw [show Finsupp.single g c = c • Finsupp.single g (1 : ZMod 2) by simp, map_smul,
        LinearMap.zero_apply]
      erw [hatDifferential_single]
      split <;> simp [augmentation_values.2.1]
    exact Finsupp.single_ne_zero.2 one_ne_zero ((DFunLike.congr_fun e v).symm.trans hv).symm
  · obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨z (1 : Fin 2) • Finsupp.single (0 : Fin 2) 1, ?_, ?_⟩
    · exact Submodule.smul_mem _ _
        (Finsupp.single_mem_supported (ZMod 2) _ (by simp [unitArrow, arrow]))
    · rw [map_smul, hatDifferential_values.2]
      refine Finsupp.ext fun g => ?_
      have h0 := (Finsupp.mem_supported' _ _).1 hz.2 (0 : Fin 2) (by simp [unitArrow, arrow])
      revert g
      intro (g : Fin 2)
      fin_cases g
      · simpa using h0.symm
      · simp

/-- `x ↦ V y` with both Alexander gradings raised by one. -/
noncomputable abbrev vArrowShifted : BigradedUVComplex :=
  arrow (fun g => if g = 0 then 1 else 0) (fun g => if g = 0 then 2 else 1) UVRing.V

/-- The identity preserves bidegrees; no isomorphism to the homology of the copy with shifted
gradings does. -/
theorem isHomologyIso_values :
    IsHomologyIso (LinearEquiv.refl UVRing vArrow.homology) ∧
      ∀ e : vArrow.homology ≃ₗ[UVRing] vArrowShifted.homology, ¬ IsHomologyIso e := by
  refine ⟨fun d s => Set.image_id _, fun f h => homology_class.2.2 ?_⟩
  obtain ⟨z, hz, e⟩ := (h 0 0).subset ⟨_, homology_class.1, rfl⟩
  have hbot : uvPiece (fun g : Fin 2 => if g = 0 then (1 : ℤ) else 0)
      (fun g => if g = 0 then (2 : ℚ) else 1) 0 0 = ⊥ := by
    refine (Submodule.span_eq_bot).2 ?_
    rintro v ⟨g, a, b, hM, hA, -⟩
    exfalso
    fin_cases g <;> simp at hM hA
    · omega
    · subst hM
      simp at hA
      linarith [(Nat.cast_nonneg b : (0 : ℚ) ≤ b)]
  have hz0 : z = 0 := Subtype.ext ((Submodule.mem_bot _).1 (hbot.le hz))
  exact f.map_eq_zero_iff.1 (e.symm.trans (hz0 ▸ Submodule.Quotient.mk_zero _))

/-- `U` has bidegree `(-2, -1)`. -/
theorem uvPiece_U : uvPiece (G := Unit) (fun _ => 0) (fun _ => 0) (-2) (-1) ≠ ⊥ := by
  intro h
  have hm : Finsupp.single () UVRing.U ∈ uvPiece (G := Unit) (fun _ => 0) (fun _ => 0) (-2) (-1) :=
    Submodule.subset_span ⟨(), 1, 0, by simp, by simp, by simp⟩
  have := (Submodule.mem_bot _).1 (h.le hm)
  exact (powers_ne_zero.1 1).1 (by simpa using this)

/-- A cycle that is the image of a generator one Maslov degree higher gives no hat class. -/
theorem hat_trivial :
    ∀ (C : BigradedUVComplex) (x y : C.Gen), C.maslov x = 1 → C.alexander x = 0 →
      C.maslov y = 0 → C.alexander y = 0 → (∀ g, g = x ∨ g = y) →
      C.hatDifferential (Finsupp.single x 1) = Finsupp.single y 1 →
      Subsingleton (C.hatHomology 0 0) := by
  intro C x y hx hx' hy hy' hg hd
  refine subsingleton_of_forall_eq 0 fun h => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨z y • Finsupp.single x 1,
    Submodule.smul_mem _ _ (Finsupp.single_mem_supported (ZMod 2) _ ⟨hx, hx'⟩), ?_⟩
  rw [map_smul, hd, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine Finsupp.ext fun g => ?_
  rcases hg g with rfl | rfl
  · have hxy : g ≠ y := fun e => by rw [e, hy] at hx; exact absurd hx (by decide)
    rw [Finsupp.single_eq_of_ne hxy]
    exact ((Finsupp.mem_supported' _ _).1 hz.2 g (by simp [hx])).symm
  · rw [Finsupp.single_eq_same]
    rfl

/-- Some complex has an arrow that survives setting `U` and `V` to zero. -/
theorem exists_nonzero_hatDifferential :
    ∃ C : BigradedUVComplex, C.IsComplex ∧ C.hatDifferential ≠ 0 :=
  ⟨unitArrow, isComplex_examples.2, fun h => Finsupp.single_ne_zero.2 (one_ne_zero (α := ZMod 2))
    (hatDifferential_values.2.symm.trans (DFunLike.congr_fun h _))⟩

/-- The hat homology vanishes in a bidegree in which there is no generator. -/
theorem hatHomology_empty :
    ∀ (C : BigradedUVComplex) (d : ℤ) (s : ℚ), (∀ g, ¬ (C.maslov g = d ∧ C.alexander g = s)) →
      Subsingleton (C.hatHomology d s) := by
  intro C d s hg
  refine subsingleton_of_forall_eq 0 fun h => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  obtain rfl : z = 0 := Finsupp.ext fun g => (Finsupp.mem_supported' _ _).1 hz.2 g (hg g)
  exact Submodule.Quotient.mk_zero _

/-! ### One variable -/

/-- An arrow `x ↦ r y` over a polynomial ring in one variable of Alexander degree `w`, with `x`
and `y` in the bidegrees `(1, a)` and `(0, b)`. -/
noncomputable abbrev vLine (w a b : ℚ) (r : Polynomial (ZMod 2)) : BigradedVComplex w where
  Gen := Fin 2
  fintype := inferInstance
  maslov g := if g = 0 then 1 else 0
  alexander g := if g = 0 then a else b
  coefficient g h := if g = 0 ∧ h = 1 then r else 0

/-- `x ↦ v ^ 2 y` is a complex over `F[v]`, `x ↦ U y` one over `F[U]`; a square of the wrong
degree and a loop with coefficient one are none. -/
theorem vLine_isComplex :
    (vLine (1 / 2) 1 0 (Polynomial.X ^ 2)).IsComplex ∧ (vLine 1 1 0 Polynomial.X).IsComplex ∧
      ¬ (vLine 1 1 0 (Polynomial.X ^ 2)).IsComplex ∧
      ¬ BigradedVComplex.IsComplex (w := 1)
        ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, fun _ _ => 1⟩ := by
  have key : ∀ (w a b : ℚ) (k : ℕ), b + k * w = a →
      (vLine w a b (Polynomial.X ^ k)).IsComplex := by
    intro w a b k e
    refine ⟨fun g k' => ?_, fun g h n hn => ?_⟩
    · change ∑ h : Fin 2, _ = _
      simp [vLine, Fin.sum_univ_two]
    · revert hn
      revert g h
      intro (g : Fin 2) (h : Fin 2) hn
      simp only [vLine] at hn
      split at hn
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        rw [Polynomial.coeff_X_pow] at hn
        obtain rfl : n = k := by
          by_contra hne
          exact hn (if_neg hne)
        simp [vLine, e]
      · simp at hn
  refine ⟨key _ _ _ 2 (by norm_num), by simpa using key 1 1 0 1 (by norm_num), fun h => ?_,
    fun h => ?_⟩
  · have := (h.2 (0 : Fin 2) (1 : Fin 2) 2 (by simp [vLine])).2
    norm_num [vLine] at this
  · have := h.1 () ()
    simp at this

/-- Two arrows with coefficient one in a row give no complex. -/
theorem vPathV_not_isComplex :
    ¬ BigradedVComplex.IsComplex (w := 1)
      ⟨Fin 3, inferInstance, fun g => 2 - g.1, fun _ => 0,
        fun g h => if g.1 + 1 = h.1 then 1 else 0⟩ := fun h => by
  have e := h.1 (0 : Fin 3) (2 : Fin 3)
  change ∑ k : Fin 3, _ = _ at e
  simp [Fin.sum_univ_three] at e

/-- Every arrow lowers the Maslov grading and raises the power of `v` by twice the fall of the
Alexander grading. -/
theorem vComplex_degree :
    ∀ (C : BigradedVComplex (1 / 2)), C.IsComplex → ∀ g h n, (C.coefficient g h).coeff n ≠ 0 →
      C.maslov g = C.maslov h + 1 ∧ C.alexander g = C.alexander h + (n : ℚ) / 2 := by
  intro C hC g h n hn
  obtain ⟨hM, hA⟩ := hC.2 g h n hn
  exact ⟨by omega, by linarith⟩

/-- Extending `x ↦ U y` gives the arrow with coefficient `V`, a complex. -/
theorem extendScalars_vLine :
    (vLine 1 1 0 Polynomial.X).extendScalars.differential (Finsupp.single (0 : Fin 2) 1) =
        Finsupp.single (1 : Fin 2) UVRing.V ∧
      (vLine 1 1 0 Polynomial.X).extendScalars.IsComplex := by
  refine ⟨(BigradedVComplex.extendScalars_single_one _ _).trans ?_,
    BigradedVComplex.extendScalars_isComplex vLine_isComplex.2.1⟩
  change ∑ h : Fin 2, _ = _
  simp [vLine, Fin.sum_univ_two, UVRing.ofV]

/-- **Setting `U` to zero gives a complex over one variable back**: its differential, and its
cycles and boundaries among those of the extension of scalars. -/
theorem extendScalars_recovers :
    ∀ C : BigradedVComplex 1,
      (∀ g : C.Gen, C.extendScalars.onVDifferential (Finsupp.single g 1) =
        ∑ h : C.Gen, Finsupp.single h (C.coefficient g h)) ∧
      ∀ z : C.Gen →₀ Polynomial (ZMod 2),
        (C.extendScalars.differential (z.mapRange UVRing.ofV (map_zero _)) = 0 ↔
          C.extendScalars.onVDifferential z = 0) ∧
        (z.mapRange UVRing.ofV (map_zero _) ∈ LinearMap.range C.extendScalars.differential ↔
          z ∈ LinearMap.range C.extendScalars.onVDifferential) :=
  fun C => ⟨C.onVDifferential_extendScalars, fun z =>
    ⟨BigradedUVComplex.cycle_ofV_iff (C := C.extendScalars) C.extendScalars_mem_closure z,
      BigradedUVComplex.boundary_ofV_iff (C := C.extendScalars) C.extendScalars_mem_closure z⟩⟩

/-- The variable of Alexander degree one becomes `V`. -/
theorem ofV_values :
    UVRing.ofV Polynomial.X = UVRing.V ∧ UVRing.ofV (Polynomial.X ^ 3) = UVRing.V ^ 3 := by
  simp [UVRing.ofV]

/-- **The restriction from `F[v]` to `F[v ^ 2]`**: a complex with integral Alexander gradings has
exactly one matrix in `v ^ 2` that reads as its own, and with it is a complex over a variable of
Alexander degree one. -/
theorem restriction_to_square :
    ∀ C : BigradedVComplex (1 / 2), C.IsComplex → (∀ g, ∃ z : ℤ, C.alexander g = (z : ℚ)) →
      ∃! M : C.Gen → C.Gen → Polynomial (ZMod 2),
        (∀ g h, Polynomial.expand (ZMod 2) 2 (M g h) = C.coefficient g h) ∧
          BigradedVComplex.IsComplex (w := 1) ⟨C.Gen, C.fintype, C.maslov, C.alexander, M⟩ := by
  intro C hC hint
  obtain ⟨hR, he, hu⟩ := BigradedVComplex.restrictToSquare_of_integral hC hint
  exact ⟨C.restrictToSquare.coefficient, ⟨he, hR⟩, fun M hM => hu M hM.1⟩

/-- Conversely a matrix over a variable of Alexander degree one, read at `v ^ 2`, is a complex over
`F[v]`. -/
theorem square_substitution :
    ∀ C : BigradedVComplex 1, C.IsComplex →
      BigradedVComplex.IsComplex (w := 1 / 2) ⟨C.Gen, C.fintype, C.maslov, C.alexander,
        fun g h => Polynomial.expand (ZMod 2) 2 (C.coefficient g h)⟩ := by
  intro C hC
  refine ⟨fun g k => ?_, fun g h n hn => ?_⟩
  · change ∑ h : C.Gen, Polynomial.expand (ZMod 2) 2 (C.coefficient g h) *
      Polynomial.expand (ZMod 2) 2 (C.coefficient h k) = 0
    simp only [← map_mul, ← map_sum, hC.1 g k, map_zero]
  · change (Polynomial.expand (ZMod 2) 2 (C.coefficient g h)).coeff n ≠ 0 at hn
    rw [Polynomial.coeff_expand (by decide : 0 < 2)] at hn
    split at hn
    · rename_i hd
      obtain ⟨m, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left m (by decide)] at hn
      obtain ⟨hM, hA⟩ := hC.2 g h m hn
      refine ⟨hM, ?_⟩
      change C.alexander h + ((2 * m : ℕ) : ℚ) * (1 / 2) = C.alexander g
      push_cast
      linarith
    · exact absurd rfl hn

/-- The degree of the variable is part of the notion: the arrow `x ↦ v y` from Alexander grading
one half to zero is a complex over `F[v]`, and is none when the variable has degree one. -/
theorem variable_degree_matters :
    (vLine (1 / 2) (1 / 2) 0 Polynomial.X).IsComplex ∧
      ¬ (vLine 1 (1 / 2) 0 Polynomial.X).IsComplex := by
  refine ⟨⟨fun g k => ?_, fun g h n hn => ?_⟩, fun h => ?_⟩
  · change ∑ h : Fin 2, _ = _
    simp [Fin.sum_univ_two]
  · revert hn
    revert g h
    intro (g : Fin 2) (h : Fin 2) hn
    simp only at hn
    split at hn
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      rw [Polynomial.coeff_X] at hn
      obtain rfl : n = 1 := by
        by_contra hne
        exact hn (if_neg (Ne.symm hne))
      simp
    · simp at hn
  · have := (h.2 (0 : Fin 2) (1 : Fin 2) 1 (by simp)).2
    norm_num [vLine] at this

/-- Alexander gradings of complexes over `F[v]` can be half-integers, and Maslov gradings
negative. -/
theorem gradings_range :
    (∃ (C : BigradedVComplex (1 / 2)) (g : C.Gen), (C.alexander g : ℚ) = 1 / 2) ∧
      (∃ (C : BigradedVComplex 1) (g : C.Gen), (C.maslov g : ℤ) < 0) ∧
      (∃ (C : BigradedUVComplex) (g : C.Gen), (C.alexander g : ℚ) = 1 / 2) ∧
      ∃ (C : BigradedUVComplex) (g : C.Gen), (C.maslov g : ℤ) < 0 :=
  ⟨⟨⟨Unit, inferInstance, fun _ => 0, fun _ => 1 / 2, fun _ _ => 0⟩, (), rfl⟩,
    ⟨⟨Unit, inferInstance, fun _ => -1, fun _ => 0, fun _ _ => 0⟩, (), neg_one_lt_zero⟩,
    ⟨⟨Unit, inferInstance, fun _ => 0, fun _ => 1 / 2, 0⟩, (), rfl⟩,
    ⟨⟨Unit, inferInstance, fun _ => -1, fun _ => 0, 0⟩, (), neg_one_lt_zero⟩⟩

/-- Setting both variables to zero in an extension of scalars leaves the constant terms, as
setting the one variable to zero does. -/
theorem hatDifferential_extendScalars :
    ∀ (C : BigradedVComplex 1) (g h : C.Gen),
      C.extendScalars.hatDifferential (Finsupp.single g 1) h = (C.coefficient g h).coeff 0 := by
  intro C g h
  classical
  have e : ∀ p : Polynomial (ZMod 2), UVRing.augmentation (UVRing.ofV p) = p.coeff 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.coeff_add]
    | monomial n r =>
      rw [UVRing.ofV, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
        augmentation_values.2.1, Polynomial.coeff_monomial]
      rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) r with rfl | rfl
      · simp
      · rcases n with _ | n <;> simp [augmentation_values.2.2]
  unfold BigradedUVComplex.hatDifferential
  erw [Finsupp.linearCombination_single, one_smul, BigradedVComplex.extendScalars_single_one]
  rw [Finsupp.mapRange_finsetSum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single h (fun b _ hb => by simp [hb])
      (fun hh => absurd (Finset.mem_univ h) hh)]
  simp [e]

/-- Setting the variable to zero leaves a complex over the field: the matrix of the constant terms
squares to zero, lowers the Maslov grading by one and keeps the Alexander grading. -/
theorem variable_zero : ∀ (w : ℚ) (C : BigradedVComplex w), C.IsComplex →
    (∀ g k, ∑ h, (C.coefficient g h).coeff 0 * (C.coefficient h k).coeff 0 = 0) ∧
      ∀ g h, (C.coefficient g h).coeff 0 ≠ 0 →
        C.maslov h = C.maslov g - 1 ∧ C.alexander h = C.alexander g := by
  intro w C hC
  refine ⟨fun g k => ?_, fun g h hn => ?_⟩
  · have := congrArg (fun p => Polynomial.coeff p 0) (hC.1 g k)
    simpa [Polynomial.finsetSum_coeff, Polynomial.mul_coeff_zero] using this
  · obtain ⟨hM, hA⟩ := hC.2 g h 0 hn
    exact ⟨hM, by simpa using hA⟩

/-- **The extension of scalars of a complex is a complex**: the variable keeps its bidegree. -/
theorem isComplex_extendScalars :
    ∀ C : BigradedVComplex 1, C.IsComplex → C.extendScalars.IsComplex :=
  fun _ => BigradedVComplex.extendScalars_isComplex

/-- The complex of the unknot: one generator, in bidegree `(0, 0)`. -/
noncomputable abbrev unknot (w : ℚ) : BigradedVComplex w :=
  ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, fun _ _ => 0⟩

/-- The complex of the unknot has a one-dimensional hat homology, in bidegree `(0, 0)`. -/
theorem unknot_hatHomology :
    (unknot 1).IsComplex ∧
      Module.finrank (ZMod 2) ((unknot 1).extendScalars.hatHomology 0 0) = 1 ∧
      ∀ (d : ℤ) (s : ℚ), (d ≠ 0 ∨ s ≠ 0) →
        Subsingleton ((unknot 1).extendScalars.hatHomology d s) := by
  refine ⟨⟨by simp, by simp⟩, ?_, fun d s h => hatHomology_empty _ d s ?_⟩
  · set C := (unknot 1).extendScalars
    have hd : C.hatDifferential = 0 := Finsupp.lhom_ext' fun g => LinearMap.ext_ring <|
      Finsupp.ext fun h => (hatDifferential_extendScalars (unknot 1) g h).trans (by simp)
    let f : ↥(LinearMap.ker C.hatDifferential ⊓ C.hatPiece 0 0) →ₗ[ZMod 2] ZMod 2 :=
      Finsupp.lapply () ∘ₗ Submodule.subtype _
    have hf : Function.Surjective f := fun c =>
      ⟨⟨Finsupp.single () c, by rw [hd]; simp,
        Finsupp.single_mem_supported (ZMod 2) _ ⟨rfl, rfl⟩⟩, Finsupp.single_eq_same⟩
    have hk : ((C.hatPiece (0 + 1) 0).map C.hatDifferential).comap
        (LinearMap.ker C.hatDifferential ⊓ C.hatPiece 0 0).subtype = LinearMap.ker f := by
      ext z
      simp only [hd, Submodule.mem_comap, LinearMap.mem_ker, Submodule.map_zero,
        Submodule.mem_bot]
      exact ⟨fun e => DFunLike.congr_fun e (), fun e => Finsupp.ext fun _ => e⟩
    exact ((Submodule.quotEquivOfEq _ _ hk).trans
      (f.quotKerEquivOfSurjective hf)).finrank_eq.trans (Module.finrank_self _)
  · rintro g ⟨rfl, rfl⟩
    simp at h

/-! ### Homology -/

/-- `U` lowers the bidegree of a class by `(2, 1)` and `V` raises it by `(0, 1)`. -/
theorem homology_shift :
    ∀ (C : BigradedUVComplex) (d : ℤ) (s : ℚ) (x : C.homology), x ∈ C.homologyPiece d s →
      UVRing.U • x ∈ C.homologyPiece (d - 2) (s - 1) ∧
        UVRing.V • x ∈ C.homologyPiece d (s + 1) :=
  fun C _ _ _ hx => ⟨C.U_smul_mem_homologyPiece hx, C.V_smul_mem_homologyPiece hx⟩

/-- In the source's grading `KH⁻_d(s) = H_{d - 2 s}(-s)` the variable lowers `(d, s)` by `(2, 1)`. -/
theorem variable_lowers_minus_grading : ∀ (C : BigradedVComplex 1) (d s : ℤ)
    (x : C.extendScalars.homology), x ∈ C.extendScalars.homologyPiece (d - 2 * s) (-s) →
      UVRing.ofV Polynomial.X • x ∈
        C.extendScalars.homologyPiece (d - 2 - 2 * (s - 1)) (-(s - 1 : ℤ)) := by
  intro C d s x hx
  have h := (C.extendScalars.V_smul_mem_homologyPiece hx)
  rw [ofV_values.1]
  have e₁ : d - 2 - 2 * (s - 1) = d - 2 * s := by ring
  have e₂ : (-(s - 1 : ℤ) : ℚ) = -s + 1 := by push_cast; ring
  rwa [e₁, e₂]
/-- **The homology of a complex is the direct sum of its pieces**: every class is a sum of
homogeneous classes, and homogeneous classes of distinct bidegrees add up to zero only if each
does. -/
theorem homology_splitting : ∀ C : BigradedUVComplex, C.IsComplex →
    (∀ x : C.homology, x ∈ AddSubmonoid.closure (⋃ p : ℤ × ℚ, C.homologyPiece p.1 p.2)) ∧
      ∀ (T : Finset (ℤ × ℚ)) (x : ℤ × ℚ → C.homology),
        (∀ p ∈ T, x p ∈ C.homologyPiece p.1 p.2) → ∑ p ∈ T, x p = 0 → ∀ p ∈ T, x p = 0 :=
  fun _ hC => ⟨hC.mem_closure_homologyPiece, hC.eq_zero_of_sum_homologyPiece⟩

/-- **The homology over one variable is given back**: it is a retract of the homology of the
extension of scalars, linearly over `t ↦ V` and `U ↦ 0`, and a class has bidegree `(d, s)` there
exactly when it has a representative whose terms `t ^ n g` have `M(g) = d` and `A(g) + n = s`. -/
theorem homology_recovers_oneVariable : ∀ C : BigradedVComplex 1,
    let T := C.extendScalars.onVDifferential
    let H := LinearMap.ker T ⧸ (LinearMap.range T).comap (LinearMap.ker T).subtype
    ∃ (ι : H →ₛₗ[UVRing.ofV] C.extendScalars.homology)
      (π : C.extendScalars.homology →ₛₗ[UVRing.onV] H),
      (∀ x, π (ι x) = x) ∧
      (∀ (z : LinearMap.ker T) (w : LinearMap.ker C.extendScalars.differential),
        (w : C.Gen →₀ UVRing) =
            (z : C.Gen →₀ Polynomial (ZMod 2)).mapRange UVRing.ofV (map_zero _) →
          ι (Submodule.Quotient.mk z) = Submodule.Quotient.mk w) ∧
      ∀ d s x, ι x ∈ C.extendScalars.homologyPiece d s ↔
        ∃ z : LinearMap.ker T,
          (∀ g n, ((z : C.Gen →₀ Polynomial (ZMod 2)) g).coeff n ≠ 0 →
            C.maslov g = d ∧ C.alexander g + n = s) ∧ Submodule.Quotient.mk z = x :=
  fun C => C.exists_retract_homology

/-- A complex with two more generators, joined by a unit arrow, has isomorphic bigraded homology;
inverses and composites of such isomorphisms are again such. -/
theorem isHomologyIso_adjoinPair :
    (∃ e : vArrow.homology ≃ₗ[UVRing] (vArrow.adjoinPair 3 2).homology, IsHomologyIso e) ∧
      Nat.card (vArrow.adjoinPair 3 2).Gen ≠ Nat.card vArrow.Gen ∧
      ∀ (C C' : BigradedUVComplex) (e : C.homology ≃ₗ[UVRing] C'.homology), IsHomologyIso e →
        IsHomologyIso e.symm ∧ IsHomologyIso (e.trans e.symm) := by
  refine ⟨exists_isHomologyIso_adjoinPair _ 3 2, ?_,
    fun C C' e he => ⟨he.symm, he.trans he.symm⟩⟩
  change Nat.card (Fin 2 ⊕ Bool) ≠ Nat.card (Fin 2)
  simp

/-! ### The staircase of the trefoil -/

/-- Three generators `a`, `b`, `c` in the bidegrees `(0, 1)`, `(-1, 0)`, `(-2, -1)` with
`b ↦ U a + V c`: the complex of the right-handed trefoil. -/
noncomputable abbrev staircase : BigradedUVComplex where
  Gen := Fin 3
  fintype := inferInstance
  maslov g := if g = 0 then 0 else if g = 1 then -1 else -2
  alexander g := if g = 0 then 1 else if g = 1 then 0 else -1
  differential := Finsupp.linearCombination UVRing fun g =>
    if g = 1 then Finsupp.single (0 : Fin 3) UVRing.U + Finsupp.single 2 UVRing.V else 0

/-- A complex in which both variables occur, of both bidegrees, and whose hat complex has one
generator in each of the bidegrees `(0, 1)`, `(-1, 0)`, `(-2, -1)` and no differential. -/
theorem staircase_values :
    staircase.IsComplex ∧
      staircase.differential (Finsupp.single (1 : Fin 3) 1) (0 : Fin 3) = UVRing.U ∧
      staircase.differential (Finsupp.single (1 : Fin 3) 1) (2 : Fin 3) = UVRing.V ∧
      staircase.hatDifferential = 0 ∧
      Finsupp.single (0 : Fin 3) (1 : ZMod 2) ∈ staircase.hatPiece 0 1 ∧
      Finsupp.single (1 : Fin 3) (1 : ZMod 2) ∈ staircase.hatPiece (-1) 0 ∧
      Finsupp.single (2 : Fin 3) (1 : ZMod 2) ∈ staircase.hatPiece (-2) (-1) := by
  have d : ∀ (g : Fin 3) (r : UVRing), staircase.differential (Finsupp.single g r) =
      if g = 1 then Finsupp.single (0 : Fin 3) (r * UVRing.U) + Finsupp.single 2 (r * UVRing.V)
      else 0 := by
    intro g r
    fin_cases g <;> simp [Finsupp.linearCombination_single, Finsupp.smul_single]
  refine ⟨⟨?_, fun p s v hv => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finsupp.lhom_ext fun (g : Fin 3) r => ?_
    change staircase.differential (staircase.differential (Finsupp.single g r)) = 0
    rw [d]
    split
    · erw [map_add, d, d]
      simp
    · exact map_zero _
  · induction hv using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | smul r u _ hu => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ r hu
    | mem u hu =>
      obtain ⟨g, a, b, hM, hA, rfl⟩ := hu
      revert hM hA
      revert g
      intro (g : Fin 3) hM hA
      rw [d]
      split
      · rename_i e
        subst e
        refine add_mem
          (Submodule.subset_span ⟨(0 : Fin 3), a + 1, b, ?_, ?_, by rw [pow_succ]; ring_nf⟩)
          (Submodule.subset_span ⟨(2 : Fin 3), a, b + 1, ?_, ?_, by rw [pow_succ]; ring_nf⟩)
        · simp at hM ⊢; omega
        · simp at hA ⊢; linarith
        · simp at hM ⊢; omega
        · simp at hA ⊢; linarith
      · exact zero_mem _
  · erw [d, if_pos rfl, one_mul, one_mul]
    simp
  · erw [d, if_pos rfl, one_mul, one_mul]
    simp
  · refine Finsupp.lhom_ext fun (g : Fin 3) r => ?_
    classical
    unfold BigradedUVComplex.hatDifferential
    erw [Finsupp.linearCombination_single, d]
    split
    · simp [Finsupp.mapRange_add, augmentation_values]
    · simp
  all_goals exact Finsupp.single_mem_supported (ZMod 2) _ (by simp)

/-- The homology of the complex of the trefoil is generated by the classes of `a` and `c`, with the
relation `U a + V c = 0` alone. -/
theorem staircase_homology :
    ∃ a c : LinearMap.ker staircase.differential,
      (a : Fin 3 →₀ UVRing) = Finsupp.single 0 1 ∧ (c : Fin 3 →₀ UVRing) = Finsupp.single 2 1 ∧
      (∀ h : staircase.homology, ∃ r s : UVRing, h = Submodule.Quotient.mk (r • a + s • c)) ∧
      ∀ r s : UVRing, (Submodule.Quotient.mk (r • a + s • c) : staircase.homology) = 0 ↔
        ∃ t, r = t * UVRing.U ∧ s = t * UVRing.V := by
  have d : ∀ v : Fin 3 →₀ UVRing, staircase.differential v =
      Finsupp.single (0 : Fin 3) (v 1 * UVRing.U) + Finsupp.single 2 (v 1 * UVRing.V) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw =>
      rw [map_add, hu, hw]
      simp only [Finsupp.add_apply, add_mul, Finsupp.single_add]
      abel
    | single g r =>
      fin_cases g <;> simp [Finsupp.linearCombination_single, Finsupp.smul_single]
  have k : ∀ x : UVRing, x * UVRing.U = 0 → x * UVRing.V = 0 → x = 0 := by
    intro x h0 h1
    obtain ⟨⟨a, f, g⟩, rfl, -⟩ := existsUnique_normalForm x
    obtain ⟨hC, hU, hV, hV', hU'⟩ := onAxis_values
    have hX : onAxis 0 UVRing.U = Polynomial.X := by simpa using hU Polynomial.X
    have hY : onAxis 1 UVRing.V = Polynomial.X := by simpa using hV Polynomial.X
    have h0 := congrArg (onAxis 0) h0
    have h1 := congrArg (onAxis 1) h1
    simp only [map_add, map_mul, map_zero, hC, hU, hV, hV', hU', hX, hY, zero_mul, add_zero,
      mul_eq_zero, Polynomial.X_ne_zero, or_false] at h0 h1
    obtain rfl : a = 0 := by simpa using congrArg (Polynomial.coeff · 0) h0
    simp only [map_zero, zero_add, mul_eq_zero, Polynomial.X_ne_zero, false_or] at h0 h1
    simp [h0, h1]
  have hz : ∀ z : LinearMap.ker staircase.differential, (z : Fin 3 →₀ UVRing) 1 = 0 := by
    intro z
    have h : staircase.differential (z : Fin 3 →₀ UVRing) = 0 := z.2
    rw [d] at h
    exact k _ (by simpa using congrArg (fun w : Fin 3 →₀ UVRing => w 0) h)
      (by simpa using congrArg (fun w : Fin 3 →₀ UVRing => w 2) h)
  refine ⟨⟨Finsupp.single (0 : Fin 3) 1, by rw [LinearMap.mem_ker, d]; simp⟩,
    ⟨Finsupp.single (2 : Fin 3) 1, by rw [LinearMap.mem_ker, d]; simp⟩, rfl, rfl, fun h => ?_,
    fun r s => ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    refine ⟨(z : Fin 3 →₀ UVRing) 0, (z : Fin 3 →₀ UVRing) 2, congrArg _ (Subtype.ext ?_)⟩
    refine Finsupp.ext fun (g : Fin 3) => ?_
    fin_cases g
    · simp
    · simpa using hz z
    · simp
  · rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv⟩
      rw [d] at hv
      refine ⟨(v : Fin 3 →₀ UVRing) 1, ?_, ?_⟩
      · simpa using (congrArg (fun w : Fin 3 →₀ UVRing => w 0) hv).symm
      · simpa using (congrArg (fun w : Fin 3 →₀ UVRing => w 2) hv).symm
    · rintro ⟨t, rfl, rfl⟩
      refine ⟨Finsupp.single (1 : Fin 3) t, ?_⟩
      rw [d]
      simp

/-- The hat complex of the right-handed trefoil has a class in bidegree `(-2, -1)`: Maslov gradings
below zero are needed. -/
theorem exists_trefoil_class : ∃ (C : BigradedUVComplex) (g : C.Gen), C.IsComplex ∧
    C.hatDifferential = 0 ∧ Finsupp.single g (1 : ZMod 2) ∈ C.hatPiece (-2) (-1) :=
  ⟨staircase, (2 : Fin 3), staircase_values.1, staircase_values.2.2.2.1,
    staircase_values.2.2.2.2.2.2⟩

/-- The differential of the trefoil complex has the coefficient `U`: complexes over `F[V]` alone
do not give it. -/
theorem exists_U_coefficient : ∃ (C : BigradedUVComplex) (g h : C.Gen), C.IsComplex ∧
    C.differential (Finsupp.single g 1) h = UVRing.U :=
  ⟨staircase, (1 : Fin 3), (0 : Fin 3), staircase_values.1, staircase_values.2.1⟩

/-- A differential may have the coefficient `v` itself, of Alexander degree one half, as the
terminal module over `F[v]` needs: Alexander gradings are then not all integers. -/
theorem exists_odd_power : ∃ (C : BigradedVComplex (1 / 2)) (g h : C.Gen), C.IsComplex ∧
    (C.coefficient g h).coeff 1 ≠ 0 :=
  ⟨vLine (1 / 2) (1 / 2) 0 Polynomial.X, (0 : Fin 2), (1 : Fin 2), variable_degree_matters.1,
    by simp [Polynomial.coeff_X_one]⟩

/-- A generator at Alexander grading one half, as the second one of the terminal module, puts
`U` times itself in bidegree `(-2, -1/2)`. -/
theorem exists_halfInteger_monomial : ∃ (C : BigradedUVComplex) (g : C.Gen), C.IsComplex ∧
    Finsupp.single g UVRing.U ∈ C.piece (-2) (-1 / 2) ∧ Finsupp.single g UVRing.U ≠ 0 :=
  ⟨⟨Unit, inferInstance, fun _ => 0, fun _ => 1 / 2, 0⟩, (),
    ⟨LinearMap.zero_comp _, fun _ _ _ _ => zero_mem _⟩,
    Submodule.subset_span ⟨(), 1, 0, by norm_num, by norm_num, by simp⟩,
    fun h => (powers_ne_zero.1 1).1 (by simpa using h)⟩

end UVComplexSanity

end BorderedKnot
