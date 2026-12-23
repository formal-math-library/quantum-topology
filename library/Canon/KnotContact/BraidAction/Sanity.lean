/-
Tests of the braid action on cords and of the matrices `Φ^L`, `Φ^R`.
-/
import Canon.KnotContact.BraidAction
import Canon.Lemmas.KnotContact.AddStrand
import Canon.Lemmas.KnotContact.Burau
import Canon.Lemmas.KnotContact.HomologyAction
import Canon.Lemmas.NgDGA.KnotDifferential
import Mathlib.Tactic.NormNum

/-!
# Tests of the braid action

The twelve values of a generator and its inverse on three strands, the two matrices of each, the
cancellation of inverse letters and the dependence on the braid alone, the defining property of
`Φ^L` and `Φ^R` by a strand that the braid leaves alone, the identity
`φ(A) = Φ^L A Φ^R`, and braids that act non-trivially.

The action with non-commuting meridians `μ̃ i` of Ekholm, Etnyre, Ng and Sullivan is one of
the braid group, has the matrices of an extra strand in front and satisfies `φ(A) = Φ^L A Φ^R`. It
descends to the algebra of the closed braid, where the strands of a component share their meridian,
and for every word to the action here, with its matrices, when the meridians all become one
central unit, as for the closure of a knot; at the values
of the cords that make all entries of `A` proportional the matrices of a generator are those of
Burau at `t = μ` and, transposed, at `t = 1/μ`, up to diagonal factors, and so are those of every
word.

Sources differ in the signs. The matrices of Ng's framed knot DGA, which are defined here, are the
coefficients of his action on an extra strand, satisfy `φ(A) = Φ^L A Φ^R`, depend on the
braid alone and have the printed values for the trefoil. For every word his action and matrices
are those of the library with the cords negated and a sign on each strand
(`FurtherTheory.BraidConvention.oldAction_eq`, `oldMatrices_eq`). The printed differentials of the
Hopf link of Aganagic, Ekholm, Ng and Vafa come out with the signs here (`hopf_printed`,
`hopf_printed_cords`).
-/

namespace KnotContact

open FreeAlgebra FurtherTheory.BraidMatrix

variable {R : Type*} [CommRing R]

/-- The letter `k` crosses the strands `k` and `k + 1`. -/
theorem letter_strands :
    letterFst (n := 3) 0 = 0 ∧ letterSnd (n := 3) 0 = 1 ∧
      letterFst (n := 3) 1 = 1 ∧ letterSnd (n := 3) 1 = 2 := by decide

theorem braidAction_σ_values :
    let φ := braidAction R 3 [(0, true)]
    let a := cord R (ι := Fin 3)
    φ (a 0 1) = -a 1 0 ∧ φ (a 1 0) = -a 0 1 ∧ φ (a 2 1) = a 2 0 ∧ φ (a 1 2) = a 0 2 ∧
      φ (a 2 0) = a 2 1 - a 2 0 * a 0 1 ∧ φ (a 0 2) = a 1 2 - a 1 0 * a 0 2 := by
  simp [braidAction, letterAction, crossingImage, cord, letterFst, letterSnd]

theorem braidAction_σ_inv_values :
    let φ := braidAction R 3 [(0, false)]
    let a := cord R (ι := Fin 3)
    φ (a 0 1) = -a 1 0 ∧ φ (a 1 0) = -a 0 1 ∧ φ (a 2 0) = a 2 1 ∧ φ (a 0 2) = a 1 2 ∧
      φ (a 2 1) = a 2 0 - a 2 1 * a 1 0 ∧ φ (a 1 2) = a 0 2 - a 0 1 * a 1 2 := by
  simp [braidAction, letterAction, inverseCrossingImage, cord, letterFst, letterSnd]

/-- The second generator crosses the second and third strands and fixes nothing else. -/
theorem braidAction_second_generator :
    let φ := braidAction R 4 [(1, true)]
    let a := cord R (ι := Fin 4)
    φ (a 1 2) = -a 2 1 ∧ φ (a 0 2) = a 0 1 ∧ φ (a 0 1) = a 0 2 - a 0 1 * a 1 2 ∧
      φ (a 0 3) = a 0 3 ∧ φ (a 3 0) = a 3 0 := by
  simp [braidAction, letterAction, crossingImage, cord, letterFst, letterSnd]

theorem leftMatrix_σ :
    leftMatrix R 2 [(0, true)] = !![-cord R (1 : Fin 2) 0, 1; 1, 0] ∧
      leftMatrix R 2 [(0, false)] = !![0, 1; 1, -cord R (0 : Fin 2) 1] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [leftMatrix, letterLeft, blockMatrix, letterFst, letterSnd]

theorem rightMatrix_σ :
    rightMatrix R 2 [(0, true)] = !![-cord R (0 : Fin 2) 1, 1; 1, 0] ∧
      rightMatrix R 2 [(0, false)] = !![0, 1; 1, -cord R (1 : Fin 2) 0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rightMatrix, letterRight, blockMatrix, letterFst, letterSnd]

/-- The values with the meridians: the two of the crossing are exchanged, and conjugate the cord of
the crossing for the strands after it. -/
theorem braidAction_meridian :
    let φ := (braidAction R 4 [(1, true)]).1.1
    let a := homologyCord R (n := 4)
    let m := meridian R (n := 4)
    φ (m 1) = m 2 ∧ φ (m 2) = m 1 ∧ φ (m 0) = m 0 ∧ φ (m 3) = m 3 ∧
      φ (a 2 1) = -(m 1 * a 1 2 * ↑(m 2)⁻¹) ∧ φ (a 0 1) = a 0 2 - a 0 1 * a 1 2 ∧
      φ (a 3 1) = a 3 2 - a 3 1 * (m 1 * a 1 2 * ↑(m 2)⁻¹) := by
  intro φ a m
  simp [φ, a, m, braidAction, homologyLetterAction, homologyLift_cord, homologyCrossingImage,
    letterFst, letterSnd, Equiv.swap_apply_of_ne_of_ne]

/-- The action on the algebra with meridians is `homologyBraidAction`. -/
theorem braidAction_fst {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (braidAction R n w).1.1 = homologyBraidAction R n w := by
  induction w with
  | nil => rfl
  | cons g w ih => rw [braidAction, homologyBraidAction, ← ih]

/-- The action and the matrices depend on the braid of the word only. -/
theorem eq_of_mk_eq {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    braidAction R n w = braidAction R n w' ∧ leftMatrix R n w = leftMatrix R n w' ∧
      rightMatrix R n w = rightMatrix R n w' := by
  have e := congrArg (fun β => (NgDGA.braidTwist R n β : NgDGA.Twist R (Fin n))) h
  simp only [braidTwist_mk] at e
  refine ⟨Subtype.ext (Prod.ext ?_ (congrArg NgDGA.Twist.φ e)), congrArg NgDGA.Twist.L e,
    congrArg NgDGA.Twist.R' e⟩
  rw [braidAction_fst, braidAction_fst, homologyBraidAction_eq_of_mk_eq h]

theorem inverse_letters_cancel {n : ℕ} (k : Fin (n - 1)) (b : Bool) :
    (braidAction R n [(k, b), (k, !b)]).1 = (AlgHom.id R _, AlgHom.id R _) ∧
      leftMatrix R n [(k, b), (k, !b)] = 1 ∧ rightMatrix R n [(k, b), (k, !b)] = 1 := by
  have h : Braid.BraidGroup.mk n (FreeGroup.mk [(k, b), (k, !b)]) =
      Braid.BraidGroup.mk n (FreeGroup.mk []) := by
    congr 1
    exact Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []))
  exact ⟨congrArg Subtype.val (eq_of_mk_eq h).1, (eq_of_mk_eq h).2⟩

theorem braidAction_append {n : ℕ} (w w' : List (Fin (n - 1) × Bool)) :
    (braidAction R n (w ++ w')).1 = ((braidAction R n w).1.1.comp (braidAction R n w').1.1,
      (braidAction R n w).1.2.comp (braidAction R n w').1.2) := by
  induction w with
  | nil => rfl
  | cons g w ih => simp [braidAction, ih, AlgHom.comp_assoc]

/-- A letter read on one more strand. -/
def widen {n : ℕ} (g : Fin (n - 1) × Bool) : Fin (n + 1 - 1) × Bool :=
  (⟨g.1.val, by omega⟩, g.2)

private theorem inclSucc_mk {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    Braid.BraidGroup.inclSucc n (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      Braid.BraidGroup.mk (n + 1) (FreeGroup.mk (w.map widen)) := by
  induction w with
  | nil =>
    simp only [List.map_nil, ← FreeGroup.one_eq_mk, map_one]
  | cons g w ih =>
    rw [List.map_cons, show FreeGroup.mk (g :: w) = FreeGroup.mk [g] * FreeGroup.mk w from rfl,
      show FreeGroup.mk (widen g :: w.map widen) =
        FreeGroup.mk [widen g] * FreeGroup.mk (w.map widen) from rfl, map_mul, map_mul, map_mul, ih]
    congr 1
    obtain ⟨k, _ | _⟩ := g <;>
      simp [Braid.BraidGroup.mk_mk_singleton, widen, Braid.BraidGroup.inclSucc_σ] <;>
      erw [Braid.BraidGroup.mk_mk_singleton] <;> rfl

/-- The matrices are the coefficients of the action on the cords to and from a strand that the
braid leaves alone. -/
theorem extraStrand {n : ℕ} (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    braidAction R (n + 1) (w.map widen) (cord R i.castSucc (Fin.last n)) =
        ∑ j, cordEmb (leftMatrix R n w i j) * cord R j.castSucc (Fin.last n) ∧
      braidAction R (n + 1) (w.map widen) (cord R (Fin.last n) i.castSucc) =
        ∑ j, cord R (Fin.last n) j.castSucc * cordEmb (rightMatrix R n w j i) := by
  have h := extends_braidTwist (R := R) (Braid.BraidGroup.mk n (FreeGroup.mk w))
  rw [inclSucc_mk, braidTwist_mk, braidTwist_mk] at h
  simp only [cord_of_ne (Fin.castSucc_lt_last _).ne, cord_of_ne (Fin.castSucc_lt_last _).ne']
  exact ⟨h.to_last i, h.from_last i⟩

/-- `φ(A) = Φ^L A Φ^R`, with the cords above the diagonal weighted by `x`, those below by `y` and
`x + y` on the diagonal. -/
theorem map_braidAction_eq {n : ℕ} (w : List (Fin (n - 1) × Bool)) (x y : R) :
    let A : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n)) := fun i j =>
      if i = j then algebraMap R _ (x + y) else (if i < j then x else y) • cord R i j
    A.map (braidAction R n w) = leftMatrix R n w * A * rightMatrix R n w := by
  intro A
  have h := (NgDGA.braidTwist_isValid (R := R) x y x y
    (Braid.BraidGroup.mk n (FreeGroup.mk w))).mapA
  rw [braidTwist_mk] at h
  have hA : (NgDGA.braidWeight x y x y n).mA = A := by
    ext i j
    by_cases hij : i = j
    · simp [A, NgDGA.Weight.mA, NgDGA.braidWeight, NgDGA.weighted, hij]
    · simp [A, NgDGA.Weight.mA, NgDGA.braidWeight, NgDGA.weighted, hij, cord]
  rwa [hA] at h

theorem braidAction_σ_sq_ne_id [Nontrivial R] :
    (braidAction R 3 [(0, true), (0, true)]).1.2 ≠ AlgHom.id R _ ∧
      leftMatrix R 2 [(0, true), (0, true)] ≠ 1 := by
  constructor
  · intro h
    have := congrArg (fun f : CordAlgebra R (Fin 3) →ₐ[R] CordAlgebra R (Fin 3) =>
      FreeAlgebra.lift R (fun _ => (1 : R)) (f (cord R 2 1))) h
    simp [braidAction, letterAction, crossingImage, cord, letterFst, letterSnd] at this
  · intro h
    have := congrArg (fun M => FreeAlgebra.lift R (fun _ => (1 : R)) (M 1 0)) h
    simp [leftMatrix, letterLeft, blockMatrix, letterFst, letterSnd, Matrix.mul_apply,
      Fin.sum_univ_two, letterAction, crossingImage, cord] at this

/-- Values over the integers that fix the sign of the quadratic term and the order of the letters,
the cords `a i j` going to `2` for `i < j` and to `3` for `i > j`. -/
theorem braidAction_int :
    let ε : CordAlgebra ℤ (Fin 3) →ₐ[ℤ] ℤ :=
      FreeAlgebra.lift ℤ fun p => if p.1.1 < p.1.2 then 2 else 3
    ε (braidAction ℤ 3 [(0, true)] (cord ℤ 2 0)) = -3 ∧
      ε (braidAction ℤ 3 [(0, true), (1, true)] (cord ℤ 0 2)) = -3 := by
  intro ε
  simp [ε, braidAction, letterAction, crossingImage, cord, letterFst, letterSnd]

/-- The matrices of `σ₁ σ₁` over the integers, the cords `a i j` going to `2` for `i < j` and to `3`
for `i > j`: they fix the two recursions along a word. -/
theorem matrices_int :
    let ε : CordAlgebra ℤ (Fin 2) →ₐ[ℤ] ℤ :=
      FreeAlgebra.lift ℤ fun p => if p.1.1 < p.1.2 then 2 else 3
    (leftMatrix ℤ 2 [(0, true), (0, true)]).map ε = !![-5, 2; -3, 1] ∧
      (rightMatrix ℤ 2 [(0, true), (0, true)]).map ε = !![-5, -2; 3, 1] := by
  intro ε
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ε, leftMatrix, rightMatrix, letterLeft, letterRight, blockMatrix, letterFst, letterSnd,
      Matrix.mul_apply, Fin.sum_univ_two, letterAction, crossingImage, cord]

/-- The source's formulas with the meridians on three strands: the two signed values, and the
quadratic terms for a third strand after the crossing, where the meridians enter, and before
it, where they do not. -/
theorem homologyBraidAction_values :
    let φ := homologyBraidAction R 3 [(0, true)]
    let ψ := homologyBraidAction R 3 [(1, true)]
    let a := homologyCord R (n := 3)
    let m := meridian R (n := 3)
    φ (a 0 1) = -a 1 0 ∧ φ (a 1 0) = -(m 0 * a 0 1 * ↑(m 1)⁻¹) ∧
      φ (a 2 0) = a 2 1 - a 2 0 * (m 0 * a 0 1 * ↑(m 1)⁻¹) ∧
      φ (a 0 2) = a 1 2 - a 1 0 * a 0 2 ∧
      ψ (a 0 1) = a 0 2 - a 0 1 * a 1 2 ∧ φ (m 0) = m 1 ∧ φ (m 2) = m 2 := by
  intro φ ψ a m
  simp [φ, ψ, a, m, homologyBraidAction, homologyLetterAction, homologyLift_cord,
    homologyCrossingImage, letterFst, letterSnd, Equiv.swap_apply_of_ne_of_ne]

/-- The action with meridians comes from a homomorphism of the braid group to automorphisms, so it
and its matrices depend only on the braid. -/
theorem homology_eq_of_mk_eq {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    homologyBraidAction R n w = homologyBraidAction R n w' ∧
      homologyLeftMatrix R n w = homologyLeftMatrix R n w' ∧
      homologyRightMatrix R n w = homologyRightMatrix R n w' ∧
      IsUnit (homologyBraidAction R n w) :=
  ⟨homologyBraidAction_eq_of_mk_eq h, (homologyMatrices_eq_of_mk_eq h).1,
    (homologyMatrices_eq_of_mk_eq h).2, ⟨homologyBraidHom R n _, homologyBraidHom_mk w⟩⟩

/-- The defining property of the source's matrices, for the strand `0` in front of the others and
words of either letter. -/
theorem homology_extraStrand {n : ℕ} (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    homologyBraidAction R (n + 1) (w.map shiftLetter) (homologyCord R i.succ 0) =
        ∑ j, homologyShift R n (homologyLeftMatrix R n w i j) * homologyCord R j.succ 0 ∧
      homologyBraidAction R (n + 1) (w.map shiftLetter) (homologyCord R 0 i.succ) =
        ∑ j, homologyCord R 0 j.succ * homologyShift R n (homologyRightMatrix R n w j i) :=
  homologyBraidAction_extraStrand w i

/-- `φ(A) = Φ^L A Φ^R` with the meridians, in the source's weights. -/
theorem homology_map_cordMatrix {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (homologyCordMatrix R n).map (homologyBraidAction R n w) =
      homologyLeftMatrix R n w * homologyCordMatrix R n * homologyRightMatrix R n w :=
  homologyBraidAction_cordMatrix w

/-- The matrices of a letter with the meridians descend to those here. -/
theorem toCords_letter {n : ℕ} (μ : Rˣ) (g : Fin (n - 1) × Bool) :
    (homologyLetterLeft R n g).map (toCords n μ) = letterLeft R n g ∧
      (homologyLetterRight R n g).map (toCords n μ) = letterRight R n g :=
  toCords_homologyLetter μ g

/-- The source's action and its matrices, of every word, descend to the action and the matrices
here when all the meridians are one central unit. -/
theorem toCords_homology {n : ℕ} (μ : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    (toCords n μ).comp (homologyBraidAction R n w) = (braidAction R n w).1.2.comp (toCords n μ) ∧
      (homologyLeftMatrix R n w).map (toCords n μ) = leftMatrix R n w ∧
      (homologyRightMatrix R n w).map (toCords n μ) = rightMatrix R n w := by
  refine ⟨?_, ((inducedLeftMatrix R n w).2 μ).symm, ((inducedRightMatrix R n w).2 μ).symm⟩
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [homologyBraidAction, ← AlgHom.comp_assoc, toCords_comp_letter, AlgHom.comp_assoc, ih]
    rfl

/-- Values over the integers at the meridians `2, 3, 5` (mod `7`), all cords going to `1`: the
quadratic term of a third strand before and after the crossing, the exchange of the meridians and
the inverse letter's entry of `Φ^R`. -/
theorem homology_int :
    let u : Fin 3 → (ZMod 7)ˣ := ![⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩,
      ⟨5, 3, by decide, by decide⟩]
    let ε : HomologyCordAlgebra ℤ 3 →ₐ[ℤ] ZMod 7 :=
      homologyLift (fun _ => 1) u (fun _ _ => mul_comm _ _)
    ε (homologyBraidAction ℤ 3 [(1, true)] (homologyCord ℤ 0 1)) = 0 ∧
      ε (homologyBraidAction ℤ 3 [(0, true)] (homologyCord ℤ 2 0)) = 5 ∧
      ε (homologyBraidAction ℤ 3 [(0, true)] (meridian ℤ (0 : Fin 3) : (HomologyCordAlgebra ℤ 3)ˣ)) =
        3 ∧
      ε (homologyBraidAction ℤ 3 [(1, false)] (homologyCord ℤ 0 2)) = 6 ∧
      ε (homologyRightMatrix ℤ 3 [(0, false)] 1 1) = 4 := by
  intro u ε
  simp [ε, u, homologyBraidAction, homologyLetterAction, homologyLift_cord, homologyCrossingImage,
    homologyInverseCrossingImage,
    homologyRightMatrix, homologyLetterRight, blockMatrix, letterFst, letterSnd,
    Matrix.mul_apply, Fin.sum_univ_three]
  decide

/-- Values over the integers of `Φ^L` of `σ₁ σ₂` at the meridians `2, 3, 5` (mod `7`), the cords
going up to `2` and down to `3`: the order of the product and the cord of a letter. -/
theorem homologyLeft_int :
    let u : Fin 3 → (ZMod 7)ˣ := ![⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩,
      ⟨5, 3, by decide, by decide⟩]
    let ε : HomologyCordAlgebra ℤ 3 →ₐ[ℤ] ZMod 7 :=
      homologyLift (fun p => if p.1.1 < p.1.2 then 2 else 3) u (fun _ _ => mul_comm _ _)
    let Φ := homologyLeftMatrix ℤ 3 [(0, true), (1, true)]
    ε (Φ 0 0) = 4 ∧ ε (Φ 1 0) = 4 ∧ ε (Φ 2 0) = 1 := by
  intro u ε Φ
  simp [ε, u, Φ, homologyLeftMatrix, homologyLetterLeft, homologyLetterAction, homologyLift_cord,
    homologyCrossingImage, blockMatrix, letterFst, letterSnd, Matrix.mul_apply,
    Fin.sum_univ_three]
  decide

/-- Values over the integers of `Φ^R` of `σ₁ σ₂` at the meridians `2, 3, 5` (mod `7`), the cords
going up to `2` and down to `3`: here the matrix of the first letter stands on the left. -/
theorem homologyRight_int :
    let u : Fin 3 → (ZMod 7)ˣ := ![⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩,
      ⟨5, 3, by decide, by decide⟩]
    let ε : HomologyCordAlgebra ℤ 3 →ₐ[ℤ] ZMod 7 :=
      homologyLift (fun p => if p.1.1 < p.1.2 then 2 else 3) u (fun _ _ => mul_comm _ _)
    let Φ := homologyRightMatrix ℤ 3 [(0, true), (1, true)]
    ε (Φ 0 0) = 5 ∧ ε (Φ 0 1) = 5 ∧ ε (Φ 1 0) = 1 := by
  intro u ε Φ
  simp [ε, u, Φ, homologyRightMatrix, homologyLetterRight, homologyLetterAction, homologyLift_cord,
    homologyCrossingImage, blockMatrix, letterFst, letterSnd, Matrix.mul_apply,
    Fin.sum_univ_three]
  decide

/-- The meridians are no scalars: for two strands the value `-μ̃ 0 a 0 1 (μ̃ 1)⁻¹` of the generator
is not `-a 0 1`, and a meridian does not commute with a cord. -/
theorem homology_not_commutative :
    homologyBraidAction ℤ 2 [(0, true)] (homologyCord ℤ 1 0) ≠ -homologyCord ℤ 0 1 ∧
      let m : HomologyCordAlgebra ℤ 2 := (meridian ℤ (0 : Fin 2) : (HomologyCordAlgebra ℤ 2)ˣ)
      m * homologyCord ℤ 0 1 ≠ homologyCord ℤ 0 1 * m := by
  constructor
  · intro h
    have := congrArg (homologyLift (R := ℤ) (fun _ => (1 : ℤ)) ![-1, 1] (fun _ _ => mul_comm _ _)) h
    simp [homologyBraidAction, homologyLetterAction, homologyLift_cord, homologyCrossingImage,
      letterFst, letterSnd] at this
  · intro m h
    let u : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by decide, by decide⟩
    have := congrArg (homologyLift (R := ℤ) (fun _ => !![1, 0; 0, 0]) (fun _ => u)
      (fun _ _ => rfl)) h
    simp [m, homologyLift_cord, u] at this

/-- The corollary on the cord algebra: a map that kills the entries of `Â - Λ Φ^L A` and of
`A - Â Φ^R Λ⁻¹` fixes `A` under `x ↦ Λ φ(x) Λ⁻¹`, so these entries alone generate the relations
of degree zero. -/
theorem cordAlgebra_relations {n : ℕ} (w : List (Fin (n - 1) × Bool)) (x y x' y' : R)
    {S : Type*} [Ring S] [Algebra R S] (ε : CordAlgebra R (Fin n) →ₐ[R] S)
    (Λ Λ' : Matrix (Fin n) (Fin n) S) :
    let A : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n)) := fun i j =>
      if i = j then algebraMap R _ (x + y) else (if i < j then x else y) • cord R i j
    let A' : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n)) := fun i j =>
      if i = j then algebraMap R _ (x' + y') else (if i < j then x' else y') • cord R i j
    Λ * (leftMatrix R n w).map ε * A.map ε = A'.map ε →
      A'.map ε * (rightMatrix R n w).map ε * Λ' = A.map ε →
      Λ * (A.map (braidAction R n w)).map ε * Λ' = A.map ε := by
  intro A A' h h'
  have key : A.map (braidAction R n w) = leftMatrix R n w * A * rightMatrix R n w :=
    map_braidAction_eq w x y
  rw [key, Matrix.map_mul, Matrix.map_mul]
  calc _ = Λ * (leftMatrix R n w).map ε * A.map ε * (rightMatrix R n w).map ε * Λ' := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, h']

/-- The lemma of Ng on the Burau representation, in these signs: at cords that make every entry
of `A` proportional to `1 - μ`, so `a i j = 1 - μ` above and `-(1 - μ)/μ` below the diagonal,
`Φ^L` of a generator is `diag (1/μ, 1)` times Burau at `t = μ` and `Φ^R` the transpose of Burau at
`t = 1/μ` times `diag (μ, 1)`. -/
theorem matrices_burau (μ : Rˣ) :
    let c : R := 1 - (μ : R)
    let ε : CordAlgebra R (Fin 2) →ₐ[R] R :=
      FreeAlgebra.lift R fun p => if p.1.1 < p.1.2 then c else -(((μ⁻¹ : Rˣ) : R) * c)
    let bur : R → Matrix (Fin 2) (Fin 2) R := fun t => !![1 - t, t; 1, 0]
    (leftMatrix R 2 [(0, true)]).map ε =
        Matrix.diagonal ![((μ⁻¹ : Rˣ) : R), 1] * bur μ ∧
      (rightMatrix R 2 [(0, true)]).map ε =
        (bur ((μ⁻¹ : Rˣ) : R)).transpose * Matrix.diagonal ![(μ : R), 1] := by
  intro c ε bur
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ε, bur, c, leftMatrix, rightMatrix, letterLeft, letterRight, blockMatrix, letterFst,
      letterSnd, cord, Matrix.mul_apply, Fin.sum_univ_two, sub_mul]

/-- The strand that a path following the braid from the position `i` at the left, where the last
letter of the word is, reaches at the right, and the signed number of its undercrossings: at a
generator the strand that comes from `k` is under, at an inverse the one that comes from `k + 1`. -/
def undercrossings {n : ℕ} : List (Fin (n - 1) × Bool) → Fin n → Fin n × ℤ
  | [], i => (i, 0)
  | (k, b) :: w, i =>
    let r := undercrossings w i
    (Equiv.swap (letterFst k) (letterSnd k) r.1,
      r.2 + if b then (if r.1 = letterFst k then 1 else 0)
        else if r.1 = letterSnd k then -1 else 0)

/-- The braid drawn in Ng's figure has the exponents `(2, 2, 0)`. -/
theorem undercrossings_example :
    let w : List (Fin 2 × Bool) :=
      [(0, true), (0, true), (1, true), (1, true), (0, false), (1, true)]
    (undercrossings (n := 3) w 0).2 = 2 ∧ (undercrossings (n := 3) w 1).2 = 2 ∧
      (undercrossings (n := 3) w 2).2 = 0 := by decide

/-- The weights of the lemma are carried along the strands, times powers of `μ` that count the
undercrossings. -/
theorem wordWeights_eq {K : Type*} [Field K] {n : ℕ} (μ : Kˣ) (v : Fin n → Kˣ)
    (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    wordWeights μ v w i = v (undercrossings w i).1 * μ ^ (-(undercrossings w i).2) := by
  induction w generalizing v with
  | nil => simp [wordWeights, undercrossings]
  | cons g w ih =>
    obtain ⟨k, b⟩ := g
    rw [wordWeights, ih]
    have hne : (letterFst k : Fin n) ≠ letterSnd k := by
      simp only [letterFst, letterSnd, Fin.ext_iff, ne_eq]
      omega
    simp only [undercrossings]
    generalize undercrossings w i = r
    obtain ⟨p, e⟩ := r
    cases b <;> simp only [letterWeights] <;>
      rcases eq_or_ne p (letterFst k) with rfl | h₁ <;>
      (try rcases eq_or_ne p (letterSnd k) with rfl | h₂) <;>
      simp [*, hne.symm, Equiv.swap_apply_of_ne_of_ne, zpow_add, zpow_neg, mul_comm, mul_assoc,
        mul_left_comm]

/-- Ng's lemma for every word, with the exact factor: at the point `Θ` where every entry of `A` is
`1 - μ`, that is `a i j = 1 - μ` above and `-(1 - μ)/μ` below the diagonal, `Φ^L` is `Δ(u)` times
Burau's product at `t = μ` and `Φ^R` the transposed product at `t = 1/μ` times `Δ(u)⁻¹`, where
`u i` is `μ` to minus the number of undercrossings of the strand from `i`. -/
theorem matrices_burau_word_theta {K : Type*} [Field K] {n : ℕ} (μ : Kˣ)
    (w : List (Fin (n - 1) × Bool)) :
    let u : Fin n → Kˣ := fun i => μ ^ (-(undercrossings w i).2)
    let ε : CordAlgebra K (Fin n) →ₐ[K] K := FreeAlgebra.lift K fun p =>
      if p.1.1 < p.1.2 then 1 - (μ : K) else -((1 - (μ : K)) / μ)
    (leftMatrix K n w).map ε = Matrix.diagonal (fun i => (u i : K)) *
        (w.reverse.map (burauLetter (μ : K))).prod ∧
      (rightMatrix K n w).map ε = ((w.reverse.map (burauLetter (μ : K)⁻¹)).prod).transpose *
        Matrix.diagonal (fun i => ((u i)⁻¹ : Kˣ).1) := by
  intro u ε
  obtain ⟨-, h₂, h₃⟩ := matrices_burau_word μ (fun _ => 1) w
  have hu : wordWeights μ (fun _ => 1) w = u := funext fun i => by simp [wordWeights_eq, u]
  have hε : burauPoint (μ : K) (fun _ : Fin n => (1 : Kˣ)) = ε := by
    simp [burauPoint, ε]
  rw [hε, hu] at h₂ h₃
  exact ⟨by simpa using h₂, by simpa using h₃⟩

/-- `Φ^R` of a braid is invertible, as the source's differential needs. -/
theorem rightMatrix_inverse_letter {n : ℕ} (k : Fin (n - 1)) :
    rightMatrix R n [(k, true), (k, false)] = 1 ∧ rightMatrix R n [(k, false), (k, true)] = 1 :=
  ⟨(inverse_letters_cancel k true).2.2, (inverse_letters_cancel k false).2.2⟩

/-- `Ã⁰_n` is free on the cords over the Laurent polynomials in the meridians: the cords may go to any
elements, and the meridians to any units that commute with each other, in exactly one way. -/
theorem existsUnique_homologyHom {S : Type*} [Ring S] [Algebra R S] {n : ℕ}
    (a : Fin n → Fin n → S) (u : Fin n → Sˣ) (hu : ∀ i j, u i * u j = u j * u i) :
    ∃! f : HomologyCordAlgebra R n →ₐ[R] S,
      (∀ i j, i ≠ j → f (homologyCord R i j) = a i j) ∧ ∀ i, f (meridian R i) = u i :=
  ⟨homologyLift (fun p => a p.1.1 p.1.2) u hu,
    ⟨fun _ _ h => homologyLift_cord _ _ _ h, fun i => homologyLift_meridian _ _ _ i⟩,
    fun g hg => homologyHom_ext (fun i j h => by rw [hg.1 i j h, homologyLift_cord _ _ _ h])
      fun i => by rw [hg.2, homologyLift_meridian]⟩

/-- The meridians of two strands commute with each other. -/
theorem meridians_commute :
    ∀ (i j : Fin 2), (meridian ℤ i : HomologyCordAlgebra ℤ 2) * (meridian ℤ j : (HomologyCordAlgebra ℤ 2)ˣ) =
      (meridian ℤ j : (HomologyCordAlgebra ℤ 2)ˣ) * (meridian ℤ i : (HomologyCordAlgebra ℤ 2)ˣ) :=
  fun i j => congrArg Units.val (meridian_mul_comm i j)

end KnotContact

noncomputable section

namespace FurtherTheory.BraidMatrix

open KnotContact

variable {R : Type*} [CommRing R]

/-- The matrices of the trefoil, the closure of `σ₁³`. -/
theorem matrices_trefoil :
    let a := cord R (ι := Fin 2)
    let w : List (Fin 1 × Bool) := [(0, true), (0, true), (0, true)]
    leftMatrix R 2 w =
        !![a 1 0 * a 0 1 * a 1 0 - 2 * a 1 0, 1 - a 1 0 * a 0 1; 1 - a 0 1 * a 1 0, a 0 1] ∧
      rightMatrix R 2 w =
        !![a 0 1 * a 1 0 * a 0 1 - 2 * a 0 1, 1 - a 0 1 * a 1 0; 1 - a 1 0 * a 0 1, a 1 0] := by
  intro a w
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [a, w, leftMatrix, rightMatrix, letterLeft, letterRight, letterAction, crossingImage,
      blockMatrix, letterFst, letterSnd, cord, Matrix.mul_apply, Fin.sum_univ_two] <;>
    noncomm_ring

/-- The matrices of `σ₁ σ₁` at the meridians `2`, `3` (mod `7`), the cords going up to `2` and down to
`3`: the first letter acts on the matrix of the second, with the meridians. -/
theorem homologyMatrices_int :
    let u : Fin 2 → (ZMod 7)ˣ := ![⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩]
    let ε : HomologyCordAlgebra ℤ 2 →ₐ[ℤ] ZMod 7 :=
      homologyLift (fun p => if p.1.1 < p.1.2 then 2 else 3) u (fun _ _ => mul_comm _ _)
    (homologyLeftMatrix ℤ 2 [(0, true), (0, true)]).map ε = !![4, 6; 4, 1] ∧
      (homologyRightMatrix ℤ 2 [(0, true), (0, true)]).map ε = !![2, 5; 3, 1] := by
  intro u ε
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ε, u, homologyLeftMatrix, homologyRightMatrix, homologyLetterLeft, homologyLetterRight,
      homologyLetterAction, homologyLift_cord, homologyCrossingImage, blockMatrix, letterFst, letterSnd,
      Matrix.mul_apply, Fin.sum_univ_two] <;> decide

/-- Two cords do not commute. -/
theorem cords_not_commute :
    homologyCord ℤ (0 : Fin 2) 1 * homologyCord ℤ 1 0 ≠ homologyCord ℤ 1 0 * homologyCord ℤ 0 1 := by
  intro h
  have := congrArg (homologyLift (R := ℤ) (S := Matrix (Fin 2) (Fin 2) ℤ)
    (fun p => if p.1.1 = 0 then !![0, 1; 0, 0] else !![0, 0; 1, 0]) (fun _ => 1) (fun _ _ => rfl)) h
  simp [homologyLift_cord] at this

/-- A word permutes the meridians as its braid permutes the strands. -/
theorem homologyBraidAction_meridian {n : ℕ} (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    homologyBraidAction R n w (meridian R i) =
      meridian R (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) i) := by
  induction w with
  | nil => rw [← FreeGroup.one_eq_mk, map_one, map_one]; rfl
  | cons g w ih =>
    have hg : Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk [g])) =
        Equiv.swap (letterFst g.1) (letterSnd g.1) := by
      obtain ⟨k, _ | _⟩ := g <;> simp [Braid.BraidGroup.mk_mk_singleton] <;> rfl
    rw [homologyBraidAction, AlgHom.comp_apply, ih, homologyLetterAction, homologyLift_meridian, ← hg,
      ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul]
    rfl

/-- The meridians of two neighbours on a component of the closure of a word. -/
def SharedMeridian (R : Type*) [CommRing R] (n : ℕ) (w : List (Fin (n - 1) × Bool))
    (x y : HomologyCordAlgebra R n) : Prop :=
  ∃ i : Fin n, x = meridian R i ∧
    y = meridian R (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) i)

/-- The action of a word descends to an automorphism of the algebra `A⁰_n` of its closure, where the
strands of each component share their meridian. It fixes the coefficients, and so the classes of the
longitudes when `R` holds them. -/
theorem existsUnique_closureAction {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ∃! ψ : RingQuot (SharedMeridian R n w) ≃ₐ[R] RingQuot (SharedMeridian R n w),
      ∀ x, ψ (RingQuot.mkAlgHom R _ x) = RingQuot.mkAlgHom R _ (homologyBraidAction R n w x) := by
  set q := RingQuot.mkAlgHom R (SharedMeridian R n w)
  set π := Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) with hπ
  have hq (i : Fin n) : q (meridian R (π i)) = q (meridian R i) :=
    (RingQuot.mkAlgHom_rel R ⟨i, rfl, rfl⟩).symm
  obtain ⟨u, hu⟩ : IsUnit (homologyBraidAction R n w) := (homology_eq_of_mk_eq rfl).2.2.2
  have hm (i : Fin n) : u⁻¹.1 (meridian R (π i)) = meridian R i := by
    rw [hπ, ← homologyBraidAction_meridian, ← hu]
    exact DFunLike.congr_fun u.inv_mul _
  let f := RingQuot.liftAlgHom R (s := SharedMeridian R n w) ⟨q.comp u.1, by
    rintro _ _ ⟨i, rfl, rfl⟩
    simp only [AlgHom.comp_apply, hu, homologyBraidAction_meridian, ← hπ, hq]⟩
  let g := RingQuot.liftAlgHom R (s := SharedMeridian R n w) ⟨q.comp u⁻¹.1, by
    rintro _ _ ⟨i, rfl, rfl⟩
    obtain ⟨j, rfl⟩ := π.surjective i
    simp only [AlgHom.comp_apply, ← hπ, hm, hq]⟩
  have hf (x) : f (q x) = q (u.1 x) := RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _
  have hg (x) : g (q x) = q (u⁻¹.1 x) := RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _
  refine ⟨.ofAlgHom f g (RingQuot.ringQuot_ext' R _ _ (AlgHom.ext fun x => ?_))
    (RingQuot.ringQuot_ext' R _ _ (AlgHom.ext fun x => ?_)), fun x => (hf x).trans (by rw [hu]),
    fun ψ h => AlgEquiv.coe_toAlgHom_injective
      (RingQuot.ringQuot_ext' R _ _ (AlgHom.ext fun x => ?_))⟩
  · exact (congrArg f (hg x)).trans ((hf _).trans (congrArg q (DFunLike.congr_fun u.mul_inv x)))
  · exact (congrArg g (hf x)).trans ((hg _).trans (congrArg q (DFunLike.congr_fun u.inv_mul x)))
  · exact (h x).trans ((by rw [hu] : _ = q (u.1 x)).trans (hf x).symm)

end FurtherTheory.BraidMatrix

namespace FurtherTheory.BraidConvention

open KnotContact FreeAlgebra FurtherTheory.BraidMatrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A cord in Ng's original variables: all cords negated. -/
def negCords (R : Type*) [CommRing R] (n : ℕ) : CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin n) :=
  FreeAlgebra.lift R fun p => -FreeAlgebra.ι R p

/-- A sign for each strand multiplies a cord by the signs of its two ends. -/
def strandSigns (s : Fin n → R) : CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin n) :=
  FreeAlgebra.lift R fun p => (s p.1.1 * s p.1.2) • FreeAlgebra.ι R p

/-- The action of `crossingImage` in the signs of Ng's framed knot DGA. With `k` and `l` exchanged it
is that of the inverse. -/
def ngCrossingImage (R : Type*) [CommRing R] (k l i j : Fin n) : CordAlgebra R (Fin n) :=
  if i = k ∧ j = l then cord R l k
  else if i = l ∧ j = k then cord R k l
  else if j = l then cord R i k
  else if i = l then cord R k j
  else if j = k then -cord R i l - cord R i k * cord R k l
  else if i = k then -cord R l j - cord R l k * cord R k j
  else cord R i j

/-- The action of a letter of a braid word in the signs of Ng's framed knot DGA. -/
def ngLetterAction (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n - 1) × Bool → (CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin n))
  | (k, true) =>
    FreeAlgebra.lift R fun p => ngCrossingImage R (letterFst k) (letterSnd k) p.1.1 p.1.2
  | (k, false) =>
    FreeAlgebra.lift R fun p => ngCrossingImage R (letterSnd k) (letterFst k) p.1.1 p.1.2

/-- The matrix `Φ^L` of a letter in the signs of Ng's framed knot DGA. -/
def ngLetterLeft (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n - 1) × Bool → Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))
  | (k, true) =>
    blockMatrix (letterFst k) (letterSnd k) (-cord R (letterSnd k) (letterFst k)) (-1) 1 0
  | (k, false) =>
    blockMatrix (letterFst k) (letterSnd k) 0 1 (-1) (-cord R (letterFst k) (letterSnd k))

/-- The matrix `Φ^R` of a letter in the signs of Ng's framed knot DGA. -/
def ngLetterRight (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n - 1) × Bool → Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))
  | (k, true) =>
    blockMatrix (letterFst k) (letterSnd k) (-cord R (letterFst k) (letterSnd k)) 1 (-1) 0
  | (k, false) =>
    blockMatrix (letterFst k) (letterSnd k) 0 (-1) 1 (-cord R (letterSnd k) (letterFst k))

/-- The matrix `Φ^L` of a word in the signs of Ng's framed knot DGA. -/
def ngLeftMatrix (R : Type*) [CommRing R] (n : ℕ) :
    List (Fin (n - 1) × Bool) → Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))
  | [] => 1
  | g :: w => (ngLeftMatrix R n w).map (ngLetterAction R n g) * ngLetterLeft R n g

/-- The matrix `Φ^R` of a word in the signs of Ng's framed knot DGA. -/
def ngRightMatrix (R : Type*) [CommRing R] (n : ℕ) :
    List (Fin (n - 1) × Bool) → Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))
  | [] => 1
  | g :: w => ngLetterRight R n g * (ngRightMatrix R n w).map (ngLetterAction R n g)

/-- Ng's original representation on a word. -/
def oldAction (R : Type*) [CommRing R] (n : ℕ) :
    List (Fin (n - 1) × Bool) → (CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin n))
  | [] => AlgHom.id R _
  | g :: w => (ngLetterAction R n g).comp (oldAction R n w)

/-- The sign change of a letter: the strand that a generator takes from `k`, an inverse from
`k + 1`. -/
def letterSigns (R : Type*) [CommRing R] (n : ℕ) (g : Fin (n - 1) × Bool) (i : Fin n) : R :=
  if i = (if g.2 then letterFst g.1 else letterSnd g.1) then -1 else 1

/-- Signs of strands carried along a word. -/
def pushSigns : List (Fin (n - 1) × Bool) → (Fin n → R) → Fin n → R
  | [], s => s
  | g :: w, s => pushSigns w fun i => s (Equiv.swap (letterFst g.1) (letterSnd g.1) i)

/-- The sign of each strand of a word. -/
def wordSigns (R : Type*) [CommRing R] (n : ℕ) : List (Fin (n - 1) × Bool) → Fin n → R
  | [] => 1
  | g :: w => pushSigns w (letterSigns R n g) * wordSigns R n w

theorem strand_ne (k : Fin (n - 1)) : (letterFst k : Fin n) ≠ letterSnd k := by
  simp only [letterFst, letterSnd, Fin.ext_iff, ne_eq]; omega

theorem negCords_cord (i j : Fin n) : negCords R n (cord R i j) = -cord R i j := by
  by_cases h : i = j <;> simp [negCords, cord, h]

theorem strandSigns_cord (s : Fin n → R) (i j : Fin n) :
    strandSigns s (cord R i j) = (s i * s j) • cord R i j := by
  by_cases h : i = j <;> simp [strandSigns, cord, h]

/-- Two maps that agree on the cords are equal. -/
theorem cordHom_ext {f g : CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin n)}
    (h : ∀ i j, i ≠ j → f (cord R i j) = g (cord R i j)) : f = g :=
  FreeAlgebra.hom_ext (funext fun ⟨⟨i, j⟩, hij⟩ => by simpa [cord, hij] using h i j hij)

/-- The action commutes with signs of strands, carried along the letter. -/
theorem letterAction_signs (g : Fin (n - 1) × Bool) (s : Fin n → R) (hs : ∀ i, s i * s i = 1) :
    (strandSigns s).comp (letterAction R n g) = (letterAction R n g).comp
      (strandSigns fun i => s (Equiv.swap (letterFst g.1) (letterSnd g.1) i)) := by
  obtain ⟨k, b⟩ := g
  have hk := strand_ne k
  have h1 : ∀ (x : Fin n) (y z : R), y * s x * (s x * z) = y * z := fun x y z => by
    rw [mul_assoc, ← mul_assoc (s x), hs, one_mul]
  have h2 : ∀ (x : Fin n) (y z : R), s x * y * (s x * z) = y * z := fun x y z => by
    rw [mul_comm (s x) y, h1]
  have h3 : ∀ (x : Fin n) (y z : R), y * s x * (z * s x) = y * z := fun x y z => by
    rw [mul_comm z, h1]
  refine cordHom_ext fun i j hij => ?_
  simp only [AlgHom.comp_apply, strandSigns_cord, map_smul]
  have hcase : ∀ c, letterAction R n (k, c) (cord R i j) = if c then
      crossingImage R (letterFst k) (letterSnd k) i j else
      inverseCrossingImage R (letterFst k) (letterSnd k) i j := by
    intro c; cases c <;> simp [letterAction, cord, hij]
  rw [hcase]
  generalize (letterFst k : Fin n) = p at hk ⊢
  generalize (letterSnd k : Fin n) = q at hk ⊢
  cases b <;> simp only [crossingImage, inverseCrossingImage, Bool.false_eq_true, if_true, if_false] <;>
    split_ifs with c1 c2 c3 c4 c5 c6 <;>
    simp only [strandSigns_cord, map_sub, map_mul, map_neg, smul_sub, smul_neg,
      smul_mul_smul_comm, not_and] at * <;>
    simp_all [Equiv.swap_apply_of_ne_of_ne, mul_comm (s p) (s q)]

/-- Ng's original crossing image from the one here. -/
theorem ngCrossingImage_eq {p q i j : Fin n} (hpq : p ≠ q) (hij : i ≠ j) :
    ngCrossingImage R p q i j = ((if i = p then -1 else 1) * (if j = p then -1 else 1) : R) •
      -negCords R n (crossingImage R p q i j) := by
  simp only [ngCrossingImage, crossingImage]
  split_ifs <;> simp only [map_sub, map_mul, map_neg, negCords_cord, neg_mul_neg, not_and] at * <;>
    simp_all [sub_eq_add_neg, add_comm]

/-- The inverse of a generator acts as the generator with its two strands exchanged. -/
theorem crossingImage_swap {p q : Fin n} (hpq : p ≠ q) (i j : Fin n) :
    crossingImage R q p i j = inverseCrossingImage R p q i j := by
  simp only [crossingImage, inverseCrossingImage]
  grind

/-- Ng's original letter from the one here. -/
theorem ngLetterAction_eq (g : Fin (n - 1) × Bool) :
    ngLetterAction R n g = ((negCords R n).comp (letterAction R n g)).comp
      ((negCords R n).comp (strandSigns (letterSigns R n g))) := by
  obtain ⟨k, b⟩ := g
  refine cordHom_ext fun i j hij => ?_
  simp only [AlgHom.comp_apply, strandSigns_cord, map_smul, negCords_cord, map_neg]
  cases b <;>
    simp [ngLetterAction, letterAction, letterSigns, cord, hij, ngCrossingImage_eq (strand_ne k) hij,
      ngCrossingImage_eq (strand_ne k).symm hij, crossingImage_swap (strand_ne k)]

/-- Pushed signs still square to one. -/
theorem pushSigns_sq (w : List (Fin (n - 1) × Bool)) {s : Fin n → R} (hs : ∀ i, s i * s i = 1) :
    ∀ i, pushSigns w s i * pushSigns w s i = 1 := by
  induction w generalizing s with
  | nil => exact hs
  | cons g w ih => exact ih fun i => hs _

/-- The signs of a letter square to one. -/
theorem letterSigns_sq (g : Fin (n - 1) × Bool) (i : Fin n) :
    letterSigns R n g i * letterSigns R n g i = 1 := by
  unfold letterSigns
  split_ifs <;> simp

/-- The action of a word commutes with signs of strands, carried along it. -/
theorem braidAction_signs (w : List (Fin (n - 1) × Bool)) {s : Fin n → R}
    (hs : ∀ i, s i * s i = 1) :
    (strandSigns s).comp (braidAction R n w) =
      (braidAction R n w).1.2.comp (strandSigns (pushSigns w s)) := by
  induction w generalizing s with
  | nil => rfl
  | cons g w ih =>
    rw [braidAction, ← AlgHom.comp_assoc, letterAction_signs g s hs, AlgHom.comp_assoc,
      ih fun i => hs _, AlgHom.comp_assoc]
    rfl

/-- The negation and the signs commute. -/
theorem negCords_comp_strandSigns (s : Fin n → R) :
    (negCords R n).comp (strandSigns s) = (strandSigns s).comp (negCords R n) :=
  cordHom_ext fun i j _ => by simp [strandSigns_cord, negCords_cord]

/-- The negation is an involution. -/
theorem negCords_negCords (x : CordAlgebra R (Fin n)) : negCords R n (negCords R n x) = x :=
  AlgHom.congr_fun (cordHom_ext (f := (negCords R n).comp (negCords R n)) (g := AlgHom.id R _)
    fun i j _ => by simp [negCords_cord]) x

/-- Signs multiply. -/
theorem strandSigns_mul (s t : Fin n → R) :
    (strandSigns s).comp (strandSigns t) = strandSigns (s * t) :=
  cordHom_ext fun i j _ => by simp [strandSigns_cord, smul_smul, mul_comm, mul_left_comm]

/-- The two sign conventions: Ng's original action of every word is the action here with all cords
negated, after a sign on each strand. -/
theorem oldAction_eq (w : List (Fin (n - 1) × Bool)) :
    oldAction R n w = ((negCords R n).comp (braidAction R n w)).comp
      ((negCords R n).comp (strandSigns (wordSigns R n w))) := by
  induction w with
  | nil =>
    exact cordHom_ext fun i j _ => by
      simp [oldAction, wordSigns, braidAction, strandSigns_cord, negCords_cord]
  | cons g w ih =>
    refine cordHom_ext fun i j hij => ?_
    have hswap := fun x => AlgHom.congr_fun (braidAction_signs w (letterSigns_sq (R := R) g)) x
    have hmul := fun x => AlgHom.congr_fun
      (strandSigns_mul (pushSigns w (letterSigns R n g)) (wordSigns R n w)) x
    have hneg := fun s x => AlgHom.congr_fun (negCords_comp_strandSigns (R := R) (n := n) s) x
    simp only [AlgHom.comp_apply] at hswap hmul hneg
    simp only [oldAction, wordSigns, braidAction, AlgHom.comp_apply, ih, ngLetterAction_eq]
    rw [← hneg, negCords_negCords, hswap, ← hneg, hmul]

/-- The matrix `Φ^L` of a letter under a change of signs. -/
theorem letterLeft_signs (g : Fin (n - 1) × Bool) {s : Fin n → R} (hs : ∀ i, s i * s i = 1)
    (i j : Fin n) :
    s j • strandSigns s (letterLeft R n g i j) =
      s (Equiv.swap (letterFst g.1) (letterSnd g.1) i) • letterLeft R n g i j := by
  obtain ⟨k, b⟩ := g
  have hk := strand_ne k
  simp only
  generalize hp : (letterFst k : Fin n) = p at hk ⊢
  generalize hq : (letterSnd k : Fin n) = q at hk ⊢
  have e : ∀ x y, s x * (s y * s x) = s y := fun x y => by rw [mul_comm (s y), ← mul_assoc, hs, one_mul]
  have e' : ∀ x y, s x * (s x * s y) = s y := fun x y => by rw [← mul_assoc, hs, one_mul]
  cases b <;> simp only [letterLeft, blockMatrix, hp, hq] <;> split_ifs <;>
    simp only [map_neg, map_one, map_zero, strandSigns_cord, not_and] at * <;>
    simp_all [smul_smul, Equiv.swap_apply_of_ne_of_ne]

/-- The matrix `Φ^R` of a letter under a change of signs. -/
theorem letterRight_signs (g : Fin (n - 1) × Bool) {s : Fin n → R} (hs : ∀ i, s i * s i = 1)
    (i j : Fin n) :
    s i • strandSigns s (letterRight R n g i j) =
      s (Equiv.swap (letterFst g.1) (letterSnd g.1) j) • letterRight R n g i j := by
  obtain ⟨k, b⟩ := g
  have hk := strand_ne k
  simp only
  generalize hp : (letterFst k : Fin n) = p at hk ⊢
  generalize hq : (letterSnd k : Fin n) = q at hk ⊢
  have e : ∀ x y, s x * (s y * s x) = s y := fun x y => by rw [mul_comm (s y), ← mul_assoc, hs, one_mul]
  have e' : ∀ x y, s x * (s x * s y) = s y := fun x y => by rw [← mul_assoc, hs, one_mul]
  cases b <;> simp only [letterRight, blockMatrix, hp, hq] <;> split_ifs <;>
    simp only [map_neg, map_one, map_zero, strandSigns_cord, not_and] at * <;>
    simp_all [smul_smul, Equiv.swap_apply_of_ne_of_ne]

/-- `Φ^L` of a word under a change of signs. -/
theorem leftMatrix_signs (w : List (Fin (n - 1) × Bool)) {s : Fin n → R}
    (hs : ∀ i, s i * s i = 1) (i j : Fin n) :
    s j • strandSigns s (leftMatrix R n w i j) = pushSigns w s i • leftMatrix R n w i j := by
  induction w generalizing s i j with
  | nil => by_cases h : i = j <;> simp [leftMatrix, pushSigns, Matrix.one_apply, h]
  | cons g w ih =>
    have hswap := fun x => AlgHom.congr_fun (letterAction_signs g s hs) x
    simp only [AlgHom.comp_apply] at hswap
    simp only [leftMatrix_cons, pushSigns, Matrix.mul_apply, Matrix.map_apply, map_sum, Finset.smul_sum,
      map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_smul_comm, letterLeft_signs g hs, mul_smul_comm, hswap, ← smul_mul_assoc,
      ← map_smul, ih (fun i => hs _), map_smul, smul_mul_assoc]

/-- `Φ^R` of a word under a change of signs. -/
theorem rightMatrix_signs (w : List (Fin (n - 1) × Bool)) {s : Fin n → R}
    (hs : ∀ i, s i * s i = 1) (i j : Fin n) :
    s i • strandSigns s (rightMatrix R n w i j) = pushSigns w s j • rightMatrix R n w i j := by
  induction w generalizing s i j with
  | nil => by_cases h : i = j <;> simp [rightMatrix, pushSigns, Matrix.one_apply, h]
  | cons g w ih =>
    have hswap := fun x => AlgHom.congr_fun (letterAction_signs g s hs) x
    simp only [AlgHom.comp_apply] at hswap
    simp only [rightMatrix_cons, pushSigns, Matrix.mul_apply, Matrix.map_apply, map_sum, Finset.smul_sum,
      map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← smul_mul_assoc, letterRight_signs g hs, smul_mul_assoc, hswap, ← mul_smul_comm,
      ← map_smul, ih (fun i => hs _), map_smul, mul_smul_comm]

/-- Ng's original matrices of a letter from the ones here. -/
theorem ngLetterMatrices_eq (g : Fin (n - 1) × Bool) (i j : Fin n) :
    ngLetterLeft R n g i j = letterSigns R n g i • negCords R n (letterLeft R n g i j) ∧
      ngLetterRight R n g i j = letterSigns R n g j • negCords R n (letterRight R n g i j) := by
  obtain ⟨k, b⟩ := g
  have hk := strand_ne k
  constructor <;> cases b <;>
    simp only [ngLetterLeft, ngLetterRight, letterLeft, letterRight, blockMatrix, letterSigns,
      Bool.false_eq_true, if_true, if_false] <;>
    split_ifs <;> simp only [map_neg, map_one, map_zero, negCords_cord, not_and] at * <;>
    simp_all

/-- A letter of the original convention after a negation. -/
theorem ngLetterAction_negCords (g : Fin (n - 1) × Bool) (x : CordAlgebra R (Fin n)) :
    ngLetterAction R n g (negCords R n x) =
      negCords R n (letterAction R n g (strandSigns (letterSigns R n g) x)) := by
  have hneg := AlgHom.congr_fun (negCords_comp_strandSigns (R := R) (n := n) (letterSigns R n g)) x
  simp only [AlgHom.comp_apply] at hneg
  rw [ngLetterAction_eq, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, ← hneg,
    negCords_negCords]

/-- The two sign conventions for the matrices of every word: Ng's original `Φ^L` is `ε Φ^L` and
his `Φ^R` is `Φ^R ε`, the cords negated, with `ε` the diagonal of the signs of the strands. -/
theorem oldMatrices_eq (w : List (Fin (n - 1) × Bool)) (i j : Fin n) :
    ngLeftMatrix R n w i j = wordSigns R n w i • negCords R n (leftMatrix R n w i j) ∧
      ngRightMatrix R n w i j = wordSigns R n w j • negCords R n (rightMatrix R n w i j) := by
  induction w generalizing i j with
  | nil => by_cases h : i = j <;> simp [leftMatrix, rightMatrix, ngLeftMatrix, ngRightMatrix, wordSigns,
      Matrix.one_apply, h]
  | cons g w ih =>
    constructor
    · simp only [ngLeftMatrix, leftMatrix_cons, Matrix.mul_apply, Matrix.map_apply, map_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(ih i l).1, (ngLetterMatrices_eq g l j).1, map_smul, ngLetterAction_negCords,
        mul_smul_comm, smul_mul_assoc, smul_comm, ← smul_mul_assoc, ← map_smul, ← map_smul,
        leftMatrix_signs w (letterSigns_sq g) i l]
      simp [wordSigns, map_mul, smul_smul, mul_comm]
    · simp only [ngRightMatrix, rightMatrix_cons, Matrix.mul_apply, Matrix.map_apply, map_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(ih l j).2, (ngLetterMatrices_eq g i l).2, map_smul, ngLetterAction_negCords,
        smul_mul_assoc, mul_smul_comm, smul_comm, ← mul_smul_comm, ← map_smul, ← map_smul,
        rightMatrix_signs w (letterSigns_sq g) l j]
      simp [wordSigns, map_mul, smul_smul, mul_comm]

/-- The seven values of the original generator. -/
theorem oldAction_values :
    let φ := oldAction R 4 [(1, true)]
    let a := cord R (ι := Fin 4)
    φ (a 1 2) = a 2 1 ∧ φ (a 2 1) = a 1 2 ∧ φ (a 0 2) = a 0 1 ∧ φ (a 2 3) = a 1 3 ∧
      φ (a 0 1) = -a 0 2 - a 0 1 * a 1 2 ∧ φ (a 1 3) = -a 2 3 - a 2 1 * a 1 3 ∧
      φ (a 0 3) = a 0 3 := by
  simp [oldAction, ngLetterAction, ngCrossingImage, cord, letterFst, letterSnd]

/-- The printed matrices of the trefoil in Ng's original signs. -/
theorem ngMatrices_trefoil :
    let a := cord R (ι := Fin 2)
    let w : List (Fin 1 × Bool) := [(0, true), (0, true), (0, true)]
    ngLeftMatrix R 2 w =
        !![2 * a 1 0 - a 1 0 * a 0 1 * a 1 0, 1 - a 1 0 * a 0 1; -1 + a 0 1 * a 1 0, a 0 1] ∧
      ngRightMatrix R 2 w =
        !![2 * a 0 1 - a 0 1 * a 1 0 * a 0 1, -1 + a 0 1 * a 1 0; 1 - a 1 0 * a 0 1, a 1 0] := by
  intro a w
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [a, w, ngLeftMatrix, ngRightMatrix, ngLetterLeft, ngLetterRight, ngLetterAction,
      ngCrossingImage, blockMatrix, letterFst, letterSnd, cord, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    first | noncomm_ring | abel

/-- Values over the integers of the matrices of `σ₂ σ₁` in Ng's original signs, the cords `a i j` going
to `2` for `i < j` and to `3` for `i > j`: the signs of a letter and of the quadratic term. -/
theorem ngMatrices_int :
    let ε : CordAlgebra ℤ (Fin 3) →ₐ[ℤ] ℤ :=
      FreeAlgebra.lift ℤ fun p => if p.1.1 < p.1.2 then 2 else 3
    let w : List (Fin 2 × Bool) := [(1, true), (0, true)]
    ε (ngLeftMatrix ℤ 3 w 0 0) = 12 ∧ ε (ngLeftMatrix ℤ 3 w 0 1) = 3 ∧
      ε (ngRightMatrix ℤ 3 w 0 0) = 6 ∧ ε (ngRightMatrix ℤ 3 w 0 1) = 1 := by
  intro ε w
  simp [ε, w, ngLeftMatrix, ngRightMatrix, ngLetterLeft, ngLetterRight, ngLetterAction, ngCrossingImage,
    blockMatrix, letterFst, letterSnd, Matrix.mul_apply, Fin.sum_univ_three, cord]

/-- A generator on the strands with a sign: it exchanges its two and changes the sign of the one that
comes from `k`. -/
def signedSwap (k : Fin (n - 1)) : Equiv.Perm (Fin n × ℤˣ) where
  toFun x := (Equiv.swap (letterFst k) (letterSnd k) x.1, if x.1 = letterFst k then -x.2 else x.2)
  invFun x := (Equiv.swap (letterFst k) (letterSnd k) x.1, if x.1 = letterSnd k then -x.2 else x.2)
  left_inv := fun ⟨x, e⟩ => by
    have h := strand_ne k
    rcases eq_or_ne x (letterFst k) with rfl | h₁ <;>
      (try rcases eq_or_ne x (letterSnd k) with rfl | h₂) <;>
      simp [*, h.symm, Equiv.swap_apply_of_ne_of_ne]
  right_inv := fun ⟨x, e⟩ => by
    have h := strand_ne k
    rcases eq_or_ne x (letterFst k) with rfl | h₁ <;>
      (try rcases eq_or_ne x (letterSnd k) with rfl | h₂) <;>
      simp [*, h.symm, Equiv.swap_apply_of_ne_of_ne]

/-- The braids permute the strands with a sign. -/
def signedPerm (n : ℕ) : Braid.BraidGroup n →* Equiv.Perm (Fin n × ℤˣ) :=
  Braid.BraidGroup.lift signedSwap
    (fun i j h => by
      ext1 ⟨x, e⟩
      simp only [signedSwap, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Equiv.swap_apply_def, letterFst,
        letterSnd, Fin.ext_iff, Prod.mk.injEq]
      grind)
    (fun i j h => by
      ext1 ⟨x, e⟩
      simp only [signedSwap, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Equiv.swap_apply_def, letterFst,
        letterSnd, Fin.ext_iff, Prod.mk.injEq]
      grind)

/-- The signs of a word are those of its signed permutation. -/
theorem wordSigns_eq (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    let p := signedPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) (i, 1)
    (∀ s : Fin n → R, pushSigns w s i = s p.1) ∧ wordSigns R n w i = ((p.2 : ℤ) : R) := by
  induction w with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one, map_one]
    simp [pushSigns, wordSigns]
  | cons g w ih =>
    have hg : signedPerm n (Braid.BraidGroup.mk n (FreeGroup.mk (g :: w))) =
        (if g.2 then signedSwap g.1 else (signedSwap g.1)⁻¹) *
          signedPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
      obtain ⟨k, b⟩ := g
      cases b <;> simp [signedPerm, FreeGroup.lift_mk]
    intro p
    have hp : p = (if g.2 then signedSwap g.1 else (signedSwap g.1)⁻¹)
        (signedPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) (i, 1)) := by
      rw [← Equiv.Perm.mul_apply, ← hg]
    generalize signedPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) (i, 1) = q at ih hp
    obtain ⟨k, b⟩ := g
    have hinv : ∀ x, (signedSwap k)⁻¹ x = (Equiv.swap (letterFst k) (letterSnd k) x.1,
      if x.1 = letterSnd k then -x.2 else x.2) := fun _ => rfl
    simp only [pushSigns, wordSigns, Pi.mul_apply, ih.1, ih.2, hp]
    cases b <;> simp only [Bool.false_eq_true, if_true, if_false, hinv, letterSigns]
    · exact ⟨fun _ => trivial, by split_ifs <;> simp⟩
    · exact ⟨fun _ => rfl, by simp only [signedSwap, Equiv.coe_fn_mk]; split_ifs <;> simp⟩

/-- The action and the matrices in Ng's original signs depend on the braid of the word only. -/
theorem ngMatrices_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    oldAction R n w = oldAction R n w' ∧ ngLeftMatrix R n w = ngLeftMatrix R n w' ∧
      ngRightMatrix R n w = ngRightMatrix R n w' := by
  have hs : wordSigns R n w = wordSigns R n w' := funext fun i => by
    rw [(wordSigns_eq w i).2, (wordSigns_eq w' i).2, h]
  obtain ⟨h₁, h₂, h₃⟩ := eq_of_mk_eq (R := R) h
  refine ⟨by rw [oldAction_eq, oldAction_eq, h₁, hs], ?_, ?_⟩
  · ext1 i j
    rw [(oldMatrices_eq w i j).1, (oldMatrices_eq w' i j).1, h₂, hs]
  · ext1 i j
    rw [(oldMatrices_eq w i j).2, (oldMatrices_eq w' i j).2, h₃, hs]

/-- The negation on the cords of one more strand. -/
theorem negCords_cordEmb (x : CordAlgebra R (Fin n)) :
    negCords R (n + 1) (cordEmb x) = cordEmb (negCords R n x) :=
  AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun p => by simp [negCords, cordEmb_ι]) :
    (negCords R (n + 1)).comp cordEmb = cordEmb.comp (negCords R n)) x

omit [CommRing R] in
/-- Signs carried along a word that is read on one more strand. -/
theorem pushSigns_widen (w : List (Fin (n - 1) × Bool)) (s : Fin (n + 1) → R) :
    (∀ i : Fin n, pushSigns (w.map widen) s i.castSucc = pushSigns w (fun i => s i.castSucc) i) ∧
      pushSigns (w.map widen) s (Fin.last n) = s (Fin.last n) := by
  induction w generalizing s with
  | nil => exact ⟨fun _ => rfl, rfl⟩
  | cons g w ih =>
    have hf : (letterFst (widen g).1 : Fin (n + 1)) = (letterFst g.1).castSucc := rfl
    have hs : (letterSnd (widen g).1 : Fin (n + 1)) = (letterSnd g.1).castSucc := rfl
    simp only [List.map_cons, pushSigns, ih, hf, hs]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [← Fin.castSucc_injective n |>.swap_apply]
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne']

/-- The signs of a word that is read on one more strand. -/
theorem wordSigns_widen (w : List (Fin (n - 1) × Bool)) :
    (∀ i : Fin n, wordSigns R (n + 1) (w.map widen) i.castSucc = wordSigns R n w i) ∧
      wordSigns R (n + 1) (w.map widen) (Fin.last n) = 1 := by
  induction w with
  | nil => exact ⟨fun _ => rfl, rfl⟩
  | cons g w ih =>
    have hg : (fun i : Fin n => letterSigns R (n + 1) (widen g) i.castSucc) = letterSigns R n g := by
      funext i
      obtain ⟨k, b⟩ := g
      cases b <;> simp [letterSigns, widen, letterFst, letterSnd, Fin.ext_iff]
    have hl : letterSigns R (n + 1) (widen g) (Fin.last n) = 1 := by
      obtain ⟨k, b⟩ := g
      have := k.isLt
      cases b <;> simp [letterSigns, widen, letterFst, letterSnd, Fin.ext_iff] <;> omega
    simp only [List.map_cons, wordSigns, Pi.mul_apply, pushSigns_widen, ih, hg, hl, mul_one,
      implies_true, and_self]

/-- The defining property of the matrices in Ng's original signs: they are the coefficients of his
action on the cords to and from a strand that the braid leaves alone. -/
theorem oldAction_extraStrand (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    oldAction R (n + 1) (w.map widen) (cord R i.castSucc (Fin.last n)) =
        ∑ j, cordEmb (ngLeftMatrix R n w i j) * cord R j.castSucc (Fin.last n) ∧
      oldAction R (n + 1) (w.map widen) (cord R (Fin.last n) i.castSucc) =
        ∑ j, cord R (Fin.last n) j.castSucc * cordEmb (ngRightMatrix R n w j i) := by
  obtain ⟨hs, hl⟩ := wordSigns_widen (R := R) w
  constructor
  · rw [oldAction_eq, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, strandSigns_cord,
      map_smul, map_smul, map_smul, negCords_cord, map_neg, map_neg, (extraStrand w i).1, hs, hl]
    simp only [map_sum, map_mul, negCords_cord, negCords_cordEmb, (oldMatrices_eq w i _).1,
      map_smul, mul_one, mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.smul_sum, smul_mul_assoc]
  · rw [oldAction_eq, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, strandSigns_cord,
      map_smul, map_smul, map_smul, negCords_cord, map_neg, map_neg, (extraStrand w i).2, hs, hl]
    simp only [map_sum, map_mul, negCords_cord, negCords_cordEmb, (oldMatrices_eq w _ i).2,
      map_smul, one_mul, neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.smul_sum, mul_smul_comm]

/-- The signs of a word square to one. -/
theorem wordSigns_sq (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    wordSigns R n w i * wordSigns R n w i = 1 := by
  induction w with
  | nil => exact mul_one 1
  | cons g w ih =>
    rw [wordSigns, Pi.mul_apply, mul_mul_mul_comm, ih, pushSigns_sq w (letterSigns_sq g), mul_one]

/-- `φ(A) = Φ^L A Φ^R` in Ng's original signs, with the cords above the diagonal weighted by `x`,
those below by `y` and `-x - y` on the diagonal. -/
theorem map_oldAction_eq (w : List (Fin (n - 1) × Bool)) (x y : R) :
    let A : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n)) := fun i j =>
      if i = j then algebraMap R _ (-x - y) else (if i < j then x else y) • cord R i j
    A.map (oldAction R n w) = ngLeftMatrix R n w * A * ngRightMatrix R n w := by
  intro A
  have h := map_braidAction_eq w x y
  simp only at h
  set B : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n)) := fun i j =>
    if i = j then algebraMap R _ (x + y) else (if i < j then x else y) • cord R i j with hB
  have hN : ∀ i j, negCords R n (B i j) = -A i j := fun i j => by
    by_cases hij : i = j
    · simp [hB, A, hij, -map_add, -map_sub, ← map_neg, AlgHom.commutes, sub_eq_add_neg, add_comm]
    · simp only [hB, A, if_neg hij, map_smul, negCords_cord, smul_neg]
  have hS : ∀ i j, strandSigns (wordSigns R n w) (A i j) =
      (wordSigns R n w i * wordSigns R n w j) • A i j := fun i j => by
    by_cases hij : i = j
    · subst hij
      simp [A, wordSigns_sq, -map_sub]
    · simp only [A, if_neg hij, map_smul, strandSigns_cord]
      exact smul_comm ..
  ext i j
  have hB' : A i j = -negCords R n (B i j) := by rw [hN, neg_neg]
  rw [Matrix.map_apply, oldAction_eq, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hS,
    map_smul, map_smul, map_smul, hB', map_neg, negCords_negCords, map_neg, map_neg]
  have h' := congrFun (congrFun h i) j
  rw [Matrix.map_apply] at h'
  rw [h']
  simp only [Matrix.mul_apply, map_sum, map_mul, hN, Finset.sum_mul, (oldMatrices_eq w i _).1,
    (oldMatrices_eq w _ j).2, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp [smul_smul, mul_comm]

/-- The six printed differentials of AENV's Hopf link, the word `σ₁²`: they fix the signs of the
action and of `Φ^L`, with a meridian and a longitude for each of the two components. -/
theorem hopf_printed (x y Q : R) (m l : Fin 2 → Rˣ) :
    let χ : HomologyCordAlgebra R 2 →ₐ[R] R :=
      homologyLift (fun p => if p.1.1 < p.1.2 then x else y) m fun _ _ => mul_comm _ _
    let w : List (Fin 1 × Bool) := [(0, true), (0, true)]
    let φ := homologyBraidAction R 2 w
    let A : Matrix (Fin 2) (Fin 2) R := !![1 - m 0, x; -(m 0 * y), 1 - m 1]
    let A' : Matrix (Fin 2) (Fin 2) R := !![Q - m 0, Q * x; -(m 0 * y), Q - m 1]
    let C := A' - Matrix.diagonal (fun i => (l i : R)) * (homologyLeftMatrix R 2 w).map χ * A
    l 0 * ↑(l 1)⁻¹ * χ (φ (homologyCord R 0 1)) - x =
        l 0 * m 0 * ↑(l 1)⁻¹ * ↑(m 1)⁻¹ * x - x ∧
      y - l 1 * ↑(l 0)⁻¹ * χ (φ (homologyCord R 1 0)) =
        y - ↑(l 0)⁻¹ * ↑(m 0)⁻¹ * l 1 * m 1 * y ∧
      C 0 0 = Q - l 0 - m 0 + l 0 * m 0 + l 0 * m 0 * ↑(m 1)⁻¹ * x * y ∧
      C 0 1 = Q * x + l 0 * ↑(m 1)⁻¹ * x * (m 0 * m 1 - m 0 - m 1 + m 0 * y * x) ∧
      C 1 0 = l 1 * y - m 0 * y ∧
      C 1 1 = Q - l 1 - m 1 + l 1 * m 1 + l 1 * x * y := by
  intro χ w φ A A' C
  have h : (m 1 : R) * ↑(m 1)⁻¹ = 1 := Units.mul_inv _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [χ, w, φ, A, A', C, homologyBraidAction, homologyLetterAction, homologyLift_cord,
      homologyCrossingImage, homologyLeftMatrix, homologyLetterLeft, blockMatrix, letterFst,
      letterSnd, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;>
    grind

/-- The same for one meridian, over the cords alone: the printed `∂ b` and `∂ c`, the latter with
signs that the original convention changes. -/
theorem hopf_printed_cords (x y Q μ l₀ l₁ : R) :
    let ε : CordAlgebra R (Fin 2) →ₐ[R] R :=
      FreeAlgebra.lift R fun p => if p.1.1 < p.1.2 then x else y
    let w : List (Fin 1 × Bool) := [(0, true), (0, true)]
    let A : Matrix (Fin 2) (Fin 2) R := !![1 - μ, x; -(μ * y), 1 - μ]
    let A' : Matrix (Fin 2) (Fin 2) R := !![Q - μ, Q * x; -(μ * y), Q - μ]
    let C := A' - Matrix.diagonal ![l₀, l₁] * (leftMatrix R 2 w).map ε * A
    ε (braidAction R 2 w (cord R 0 1)) = x ∧ ε (braidAction R 2 w (cord R 1 0)) = y ∧
      C 0 0 = Q - l₀ - μ + l₀ * μ + l₀ * x * y ∧ C 1 0 = l₁ * y - μ * y ∧
      C 1 1 = Q - l₁ - μ + l₁ * μ + l₁ * x * y := by
  intro ε w A A' C
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ε, w, A, A', C, braidAction, letterAction, crossingImage, cord, leftMatrix, letterLeft,
      blockMatrix, letterFst, letterSnd, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;>
    ring

end FurtherTheory.BraidConvention

end
