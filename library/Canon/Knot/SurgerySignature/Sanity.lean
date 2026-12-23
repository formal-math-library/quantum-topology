/-
Values and properties of the signature of a surgery presentation.
-/
import Canon.Kirby.HandleSlide
import Canon.Knot.SurgerySignature
import Canon.Knot.Standard
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Inertia.ToQuadraticForm
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.LinkingInertia
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.UnitUnlink

/-!
# The signature of a surgery presentation: values and properties

* The presentation by the empty link has signature `0`; a framed knot has the sign of its
  framing; an algebraically split link has the sum of the signs of its framings.
* The Hopf link with framings `a`, `b`: signature `0` when `ab < 1`, in particular for the zero
  framings although the matrix is not zero; `1` for the framings `(1, 1)`, where the form is
  degenerate; `2` for the framings `(2, 2)`.
* The signature is the signature of the real quadratic form of the linking matrix; it does not
  change under an isotopy of framed links or under a handle slide; it changes sign under the
  mirror image; a split unknot with framing `±1` shifts it by `±1`.
-/

namespace Knot

open scoped Manifold ContDiff Matrix
open Metric

namespace IntFramedLink

namespace SurgerySignature

variable {n : ℕ}

/-- The presentation by the empty link has signature `0`. -/
theorem surgerySignature_of_isEmpty
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    L.surgerySignature = 0 := by
  have h := Matrix.posInertia_add_negInertia_le
    ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ))
  rw [Fintype.card_fin] at h
  simp only [surgerySignature, Matrix.signature]
  omega

/-- A framed knot has the sign of its framing as signature. -/
theorem surgerySignature_knot
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    L.surgerySignature = Int.sign (L.framing 0) := by
  rw [surgerySignature, Matrix.signature_map_intCast_of_subsingleton _ 0,
    Link.linkingMatrix_apply_self]

/-- The unknot with framing `f`, the presentation of a lens space, has signature the sign of
`f`. -/
theorem surgerySignature_unknot (f : ℤ) :
    (toSphere ⟨unknot, fun _ => f⟩).surgerySignature = Int.sign f :=
  surgerySignature_knot _

/-- The unknots with framings `1`, `0` and `-1` have signatures `1`, `0` and `-1`: the traces
are a punctured `ℂP²`, the product of the 2-sphere and a disc, and a punctured `ℂP²` with the
other orientation. -/
theorem surgerySignature_unknot_one_zero_neg_one :
    (toSphere ⟨unknot, fun _ => 1⟩).surgerySignature = 1 ∧
      (toSphere ⟨unknot, fun _ => 0⟩).surgerySignature = 0 ∧
        (toSphere ⟨unknot, fun _ => -1⟩).surgerySignature = -1 :=
  ⟨surgerySignature_unknot 1, surgerySignature_unknot 0, surgerySignature_unknot (-1)⟩

/-- An algebraically split framed link has the sum of the signs of its framings as signature. -/
theorem surgerySignature_of_isAlgebraicallySplit
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : L.toLink.IsAlgebraicallySplit) :
    L.surgerySignature = ∑ i, Int.sign (L.framing i) := by
  rw [surgerySignature, (Link.isAlgebraicallySplit_iff_linkingMatrix _ L.framing).1 h,
    Matrix.diagonal_map Int.cast_zero, Matrix.signature_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (L.framing i) 0 with h | h | h
  · have h' : ((L.framing i : ℤ) : ℝ) < 0 := by exact_mod_cast h
    simp [sign_neg h', Int.sign_eq_neg_one_of_neg h]
  · simp [h]
  · have h' : (0 : ℝ) < ((L.framing i : ℤ) : ℝ) := by exact_mod_cast h
    simp [sign_pos h', Int.sign_eq_one_of_pos h]

/-- The trivial link with framings `f`: the sum of the signs of the framings. -/
theorem surgerySignature_unlink (f : Fin n → ℤ) :
    (toSphere ⟨unlink n, f⟩).surgerySignature = ∑ i, Int.sign (f i) := by
  refine surgerySignature_of_isAlgebraicallySplit _ fun i j _ => ?_
  show (unlink n).toSphere.sphereLinkingNumber i j = 0
  rw [Link.sphereLinkingNumber_toSphere, Link.linkingNumber_unlink]

/-- The real linking matrix of the Hopf link with framings `a` and `b`. -/
theorem linkingMatrix_hopfLink (a b : ℤ) :
    ((toSphere ⟨hopfLink, ![a, b]⟩).toLink.linkingMatrix
        (toSphere ⟨hopfLink, ![a, b]⟩).framing).map (Int.cast : ℤ → ℝ) =
      !![(a : ℝ), -1; -1, (b : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toSphere, Link.linkingMatrix, Link.linkingNumber_hopfLink]

/-- The Hopf link with framings `a`, `b` and `ab < 1` has signature `0`. -/
theorem surgerySignature_hopfLink_of_mul_lt_one (a b : ℤ) (h : a * b < 1) :
    (toSphere ⟨hopfLink, ![a, b]⟩).surgerySignature = 0 := by
  rw [surgerySignature, linkingMatrix_hopfLink]
  have hd : (!![(a : ℝ), -1; -1, (b : ℝ)]).det < 0 := by
    rw [Matrix.det_fin_two_of]
    have h' : (a : ℝ) * b < 1 := by exact_mod_cast h
    linarith
  have hH : (!![(a : ℝ), -1; -1, (b : ℝ)]).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨hp, hn⟩ := Matrix.posInertia_negInertia_of_card_two_of_det_neg hH (Fintype.card_fin 2) hd
  rw [Matrix.signature, hp, hn]
  norm_num

/-- The Hopf link with both framings `0`, a presentation of the 3-sphere whose trace is a
punctured product of two 2-spheres, has signature `0`, although its linking matrix is not
zero. -/
theorem surgerySignature_hopfLink_zero :
    (toSphere ⟨hopfLink, ![0, 0]⟩).surgerySignature = 0 ∧
      (toSphere ⟨hopfLink, ![0, 0]⟩).toLink.linkingMatrix
        (toSphere ⟨hopfLink, ![0, 0]⟩).framing ≠ 0 := by
  refine ⟨surgerySignature_hopfLink_of_mul_lt_one 0 0 (by norm_num), fun h => ?_⟩
  have h' := congrArg (fun A => A.map (Int.cast : ℤ → ℝ)) h
  rw [linkingMatrix_hopfLink] at h'
  have h01 := congrFun (congrFun h' 0) 1
  simp at h01

/-- The Hopf link with both framings `1`: the form is degenerate and the signature is `1`, not
the sum `2` of the signs of the framings. -/
theorem surgerySignature_hopfLink_one_one :
    (toSphere ⟨hopfLink, ![1, 1]⟩).surgerySignature = 1 := by
  rw [surgerySignature, linkingMatrix_hopfLink]
  have hH : (!![(1 : ℝ), -1; -1, 1]).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hP : IsUnit (!![(1 : ℝ), 1; 0, 1]).det := by simp [Matrix.det_fin_two_of]
  have hc : (!![(1 : ℝ), 1; 0, 1])ᵀ * !![(1 : ℝ), -1; -1, 1] * !![(1 : ℝ), 1; 0, 1] =
      Matrix.diagonal ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Int.cast_one]
  rw [← hH.signature_congr _ hP, hc, Matrix.signature_diagonal]
  simp [Fin.sum_univ_two]

/-- The Hopf link with both framings `2` has a positive definite form: signature `2`. -/
theorem surgerySignature_hopfLink_two_two :
    (toSphere ⟨hopfLink, ![2, 2]⟩).surgerySignature = 2 := by
  rw [surgerySignature, linkingMatrix_hopfLink]
  have hH : (!![(2 : ℝ), -1; -1, 2]).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hP : IsUnit (!![(1 : ℝ), 1 / 2; 0, 1]).det := by simp [Matrix.det_fin_two_of]
  have hc : (!![(1 : ℝ), 1 / 2; 0, 1])ᵀ * !![(2 : ℝ), -1; -1, 2] * !![(1 : ℝ), 1 / 2; 0, 1] =
      Matrix.diagonal ![2, 3 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Int.cast_ofNat]
  rw [← hH.signature_congr _ hP, hc, Matrix.signature_diagonal]
  norm_num [Fin.sum_univ_two]

/-- The signature is that of the real quadratic form of the linking matrix, the intersection form
of the trace: the largest dimension of a subspace on which it is positive definite minus the
same for negative definite. -/
theorem surgerySignature_eq_sigPos_sub_sigNeg
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    L.surgerySignature =
      (sigPos ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).toQuadraticForm' : ℤ) -
        sigNeg ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).toQuadraticForm' := by
  obtain ⟨hp, hn⟩ := Matrix.posInertia_eq_sigPos_toQuadraticForm
    ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ))
    ((Link.linkingMatrix_isSymm L.toLink L.framing).map _)
  rw [surgerySignature, Matrix.signature, hp, hn]

/-- The signature of a presentation with `n` components lies between `-n` and `n`. -/
theorem abs_surgerySignature_le
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    |L.surgerySignature| ≤ n := by
  have h := Matrix.posInertia_add_negInertia_le
    ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ))
  rw [Fintype.card_fin] at h
  simp only [surgerySignature, Matrix.signature, abs_le]
  omega

/-- The signature is an invariant of framed links up to isotopy, which may permute and reverse
components. -/
theorem surgerySignature_eq_of_isotopicB {m : ℕ}
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsotopicB L') : L'.surgerySignature = L.surgerySignature := by
  simp only [surgerySignature, Matrix.signature]
  rw [h.posInertia_linkingMatrix_eq, h.negInertia_linkingMatrix_eq]

/-- A handle slide does not change the signature. -/
theorem surgerySignature_eq_of_isHandleSlide {m : ℕ}
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Kirby.IsHandleSlide L L') : L'.surgerySignature = L.surgerySignature := by
  simp only [surgerySignature, Matrix.signature]
  rw [h.posInertia_linkingMatrix_eq, h.negInertia_linkingMatrix_eq]

/-- The mirror image with the negated framings has the opposite signature. -/
theorem surgerySignature_mirror (L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (toSphere ⟨L.toLink.mirror, fun i => -L.framing i⟩).surgerySignature =
      -L.toSphere.surgerySignature := by
  have h : (L.toLink.mirror.toSphere.linkingMatrix fun i => -L.framing i).map (Int.cast : ℤ → ℝ) =
      -((L.toLink.toSphere.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Link.linkingMatrix_apply_of_ne _ _ hij, Link.linkingNumber_mirror]
  show ((L.toLink.mirror.toSphere.linkingMatrix fun i => -L.framing i).map
    (Int.cast : ℤ → ℝ)).signature = _
  rw [h, Matrix.signature_neg]
  rfl

/-- If the last component bounds a disc disjoint from all others, the signature is that of the
other components plus the sign of the framing of the last one: a blow-up changes it by `±1`. -/
theorem surgerySignature_of_disc
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
    {d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d)
    (hdk : ∀ t : ℝ, d (Complex.exp (t * Complex.I)) = L.toLink (Fin.last n) t)
    (hdj : ∀ j, j ≠ Fin.last n →
      ∀ w ∈ closedBall (0 : ℂ) 1, d w ∉ Set.range (L.toLink j)) :
    L.surgerySignature =
      (⟨L.toLink.sublink Fin.castSuccEmb, fun i => L.framing i.castSucc⟩ :
        IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n).surgerySignature +
      Int.sign (L.framing (Fin.last n)) := by
  set A : Matrix (Fin n) (Fin n) ℤ :=
    (L.toLink.sublink Fin.castSuccEmb).linkingMatrix fun i => L.framing i.castSucc with hA
  set D : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => L.framing (Fin.last n) with hD
  have h0 : ∀ j, j ≠ Fin.last n → L.toLink.sphereLinkingNumber j (Fin.last n) = 0 := fun j hj =>
    Link.sphereLinkingNumber_eq_zero_of_disc _ j _ hd hdk (hdj j hj)
  have hM : ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).submatrix
      finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (A.map (Int.cast : ℤ → ℝ)) 0 0 (D.map (Int.cast : ℤ → ℝ)) := by
    ext (a | a) (b | b)
    · by_cases hab : a = b
      · subst hab
        simp [hA, Fin.castAdd, Fin.castSucc]
      · have hab' : (a.castSucc : Fin (n + 1)) ≠ b.castSucc := by simpa using hab
        simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.map_apply,
          Matrix.fromBlocks_apply₁₁, hA, Link.linkingMatrix_apply_of_ne _ _ hab,
          Link.sphereLinkingNumber_sublink]
        rw [Link.linkingMatrix_apply_of_ne _ _ (show Fin.castAdd 1 a ≠ Fin.castAdd 1 b from hab')]
        rfl
    · obtain rfl : b = 0 := Subsingleton.elim _ _
      have hab : Fin.castAdd 1 a ≠ Fin.natAdd n (0 : Fin 1) := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.map_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        Link.linkingMatrix_apply_of_ne _ _ hab]
      rw [show Fin.natAdd n (0 : Fin 1) = Fin.last n from Fin.ext (by simp),
        h0 _ (fun h => hab (h.trans (Fin.ext (by simp)))), Int.cast_zero]
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      have hab : Fin.natAdd n (0 : Fin 1) ≠ Fin.castAdd 1 b := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.map_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        Link.linkingMatrix_apply_of_ne _ _ hab]
      rw [Link.sphereLinkingNumber_symm, show Fin.natAdd n (0 : Fin 1) = Fin.last n from
        Fin.ext (by simp), h0 _ (fun h => hab ((Fin.ext (by simp)).trans h.symm)), Int.cast_zero]
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain rfl : b = 0 := Subsingleton.elim _ _
      simp [hD]
      rfl
  have hsig := Matrix.signature_submatrix_equiv finSumFinEquiv
    ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ))
  rw [hM] at hsig
  have hd1 : (D.map (Int.cast : ℤ → ℝ)).signature = Int.sign (L.framing (Fin.last n)) := by
    rw [Matrix.signature_map_intCast_of_subsingleton _ 0]
    rfl
  show ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature =
    (A.map (Int.cast : ℤ → ℝ)).signature + _
  rw [← hsig, ← hd1]
  unfold Matrix.signature
  rw [Matrix.posInertia_fromBlocks_zero, Matrix.negInertia_fromBlocks_zero]
  push_cast
  ring

end SurgerySignature

end IntFramedLink

end Knot
