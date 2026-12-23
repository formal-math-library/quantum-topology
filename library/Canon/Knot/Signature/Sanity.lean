/-
Tests of the signature of a link.
-/
import Canon.Knot.Signature
import Canon.Knot.SeifertMatrix.Sanity
import Canon.Knot.Determinant.Sanity
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Goeritz.Alternating
import Canon.Lemmas.Inertia.Nondegenerate
import Canon.Lemmas.Knot.ArfKnotJones
import Canon.Lemmas.Knot.BandLinkingNumber
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.Signature.Components
import Canon.Lemmas.Knot.Signature.Link
import Canon.Lemmas.Knot.Signature.Unknot
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the signature of a link

* On the usual Seifert matrices the values are those of the tables: `-1` for the positive Hopf
  band, `-2` for the right-handed trefoil, `0` for the figure-eight knot and the flat annulus.
* The number of a matrix is unchanged by a change of basis, by transposition and by the
  enlargement by a handle, changes sign with the matrix, adds up on block sums, is at most the
  size in absolute value and has its parity when `det (A + Aᵀ) ≠ 0`.
* On links: the signature, when there is one, is unique and is given by each Seifert matrix.
  Isotopic links and the reverse have the same signature, the mirror image the negated one, and
  all Seifert matrices of one surface give one value.
* Every nonempty link has exactly one signature, whatever its determinant; that of a knot is
  even.  It is `0` for an unknot, `-2` for the right-handed and `2`
  for the left-handed trefoil, `-1` for the Hopf link with linking number `+1`, whose mirror image
  has `1`, and `0` for the trivial link of the annulus, of determinant zero.
-/

namespace Knot

open scoped Manifold

namespace SignatureSanity

open Matrix IsSignature

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
/-- The real matrix of a symmetrised integer matrix is symmetric. -/
theorem isHermitian_map_add_transpose (A : Matrix ι ι ℤ) :
    ((A + Aᵀ).map (Int.cast : ℤ → ℝ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, transpose_add,
    transpose_transpose, add_comm Aᵀ]

/-! ### Values on Seifert matrices -/

/-- The empty matrix, that of a disc, has the number `0`. -/
theorem seifertMatrixSignature_empty (A : Matrix (Fin 0) (Fin 0) ℤ) :
    seifertMatrixSignature A = 0 := by
  simp [seifertMatrixSignature, Matrix.signature, posInertia, negInertia, Subsingleton.elim A 0]

/-- The matrix of the band with one full twist has the number `-1`. -/
theorem seifertMatrixSignature_hopfBand :
    seifertMatrixSignature (!![-1] : Matrix (Fin 1) (Fin 1) ℤ) = -1 := by
  rw [seifertMatrixSignature, signature_map_intCast_of_subsingleton _ 0]
  decide

/-- The matrix of the flat annulus has the number `0`. -/
theorem seifertMatrixSignature_annulus :
    seifertMatrixSignature (0 : Matrix (Fin 1) (Fin 1) ℤ) = 0 := by
  rw [seifertMatrixSignature, signature_map_intCast_of_subsingleton _ 0]
  decide

/-- The number changes sign with the matrix. -/
theorem seifertMatrixSignature_neg (A : Matrix ι ι ℤ) :
    seifertMatrixSignature (-A) = -seifertMatrixSignature A := by
  rw [seifertMatrixSignature, seifertMatrixSignature, ← Matrix.signature_neg]
  congr 1
  ext i j
  simp
  ring

/-- Transposing, the effect of reversing the link, does not change the number. -/
theorem seifertMatrixSignature_transpose (A : Matrix ι ι ℤ) :
    seifertMatrixSignature Aᵀ = seifertMatrixSignature A := by
  rw [seifertMatrixSignature, seifertMatrixSignature, transpose_transpose, add_comm]

/-- A change of basis does not change the number. -/
theorem seifertMatrixSignature_congr (A P : Matrix ι ι ℤ) (hP : IsUnit P.det) :
    seifertMatrixSignature (Pᵀ * A * P) = seifertMatrixSignature A := by
  have h : ((Pᵀ * A * P + (Pᵀ * A * P)ᵀ).map (Int.cast : ℤ → ℝ)) =
      (P.map (Int.cast : ℤ → ℝ))ᵀ * (A + Aᵀ).map (Int.cast : ℤ → ℝ) *
        P.map (Int.cast : ℤ → ℝ) := by
    have e : Pᵀ * A * P + (Pᵀ * A * P)ᵀ = Pᵀ * (A + Aᵀ) * P := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc]
    rw [e]
    change (Int.castRingHom ℝ).mapMatrix _ = _
    rw [map_mul, map_mul]
    rfl
  have hP' : IsUnit (P.map (Int.cast : ℤ → ℝ)).det := by
    have e := RingHom.map_det (Int.castRingHom ℝ) P
    exact e ▸ hP.map _
  rw [seifertMatrixSignature, seifertMatrixSignature, h,
    (isHermitian_map_add_transpose A).signature_congr _ hP']

/-- Renumbering the basis does not change the number. -/
theorem seifertMatrixSignature_submatrix (A : Matrix ι ι ℤ) (e : κ ≃ ι) :
    seifertMatrixSignature (A.submatrix e e) = seifertMatrixSignature A := by
  rw [seifertMatrixSignature, seifertMatrixSignature, ← Matrix.signature_submatrix_equiv e]
  rfl

/-- The number adds up on block sums, the Seifert matrices of connected sums. -/
theorem seifertMatrixSignature_fromBlocks (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    seifertMatrixSignature (fromBlocks A 0 0 B) =
      seifertMatrixSignature A + seifertMatrixSignature B := by
  simp only [seifertMatrixSignature, fromBlocks_transpose, transpose_zero, fromBlocks_add,
    add_zero, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, Matrix.signature,
    posInertia_fromBlocks_zero, negInertia_fromBlocks_zero]
  push_cast
  ring

/-- The absolute value of the number is at most the size of the matrix. -/
theorem abs_seifertMatrixSignature_le (A : Matrix ι ι ℤ) :
    |seifertMatrixSignature A| ≤ Fintype.card ι := by
  have h := posInertia_add_negInertia_le ((A + Aᵀ).map (Int.cast : ℤ → ℝ))
  rw [seifertMatrixSignature, Matrix.signature, abs_le]
  omega

/-- When `det (A + Aᵀ) ≠ 0` the number has the parity of the size. -/
theorem even_seifertMatrixSignature_sub_card (A : Matrix ι ι ℤ) (h : (A + Aᵀ).det ≠ 0) :
    Even (seifertMatrixSignature A - Fintype.card ι) := by
  have h' := posInertia_add_negInertia_map_intCast_of_det_ne_zero
    (show (A + Aᵀ).IsSymm by rw [IsSymm, transpose_add, transpose_transpose, add_comm]) h
  refine ⟨-(((A + Aᵀ).map (Int.cast : ℤ → ℝ)).negInertia : ℤ), ?_⟩
  rw [seifertMatrixSignature, Matrix.signature]
  omega

/-- The matrix of the Seifert surface of genus one of the right-handed trefoil has the
number `-2`. -/
theorem seifertMatrixSignature_trefoil :
    seifertMatrixSignature (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) = -2 := by
  have hB := isHermitian_map_add_transpose (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)
  have hP : IsUnit (!![1, 1 / 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det := by
    simp [det_fin_two]
  have e : (!![1, 1 / 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
      ((!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) +
        (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ).map (Int.cast : ℤ → ℝ) *
      !![1, 1 / 2; 0, 1] = diagonal ![-2, -3 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [seifertMatrixSignature, ← hB.signature_congr _ hP, e, Matrix.signature_diagonal,
    Fin.sum_univ_two]
  norm_num [sign_neg]

/-- The matrix of the figure-eight knot has the number `0`. -/
theorem seifertMatrixSignature_figureEight :
    seifertMatrixSignature (!![1, -1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by
  obtain ⟨h1, h2⟩ := posInertia_negInertia_of_card_two_of_det_neg
    (isHermitian_map_add_transpose (!![1, -1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ))
    (Fintype.card_fin 2) (by norm_num [det_fin_two])
  simp [seifertMatrixSignature, Matrix.signature, h1, h2]

/-- The number is read off the symmetrised matrix: `[[1, 3], [0, 1]]`, whose eigenvalues are both
`1`, has the number `0`, as `det [[2, 3], [3, 2]] < 0`. -/
theorem seifertMatrixSignature_triangular :
    seifertMatrixSignature (!![1, 3; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by
  obtain ⟨h1, h2⟩ := posInertia_negInertia_of_card_two_of_det_neg
    (isHermitian_map_add_transpose (!![1, 3; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ))
    (Fintype.card_fin 2) (by norm_num [det_fin_two])
  simp [seifertMatrixSignature, Matrix.signature, h1, h2]

/-- The enlargement of a Seifert matrix by a handle, which gives a Seifert matrix of the same
link, does not change the number.  With the changes of basis and the transposition this covers
the moves between the Seifert matrices of isotopic links. -/
theorem seifertMatrixSignature_enlargement (A : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    seifertMatrixSignature (fromBlocks A (Matrix.of fun i => ![ξ i, 0]) 0 !![0, 1; 0, 0]) =
      seifertMatrixSignature A := by
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin 2) ι ℝ, X = Matrix.of ![0, fun i => -(ξ i : ℝ)] := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℝ, P = fromBlocks 1 0 X 1 := ⟨_, rfl⟩
  have hdet : IsUnit P.det := by simp [hP]
  have hB := isHermitian_map_add_transpose
    (fromBlocks A (Matrix.of fun i => ![ξ i, 0]) 0 !![0, 1; 0, 0])
  rw [seifertMatrixSignature, ← hB.signature_congr P hdet]
  have hJ : ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) +
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ).map (Int.cast : ℤ → ℝ) = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e : Pᵀ * (fromBlocks A (Matrix.of fun i => ![ξ i, 0]) 0 !![0, 1; 0, 0] +
      (fromBlocks A (Matrix.of fun i => ![ξ i, 0]) 0 !![0, 1; 0, 0])ᵀ).map (Int.cast : ℤ → ℝ) *
      P = fromBlocks ((A + Aᵀ).map (Int.cast : ℤ → ℝ)) 0 0 !![0, 1; 1, 0] := by
    rw [hP]
    simp only [fromBlocks_transpose, transpose_zero, fromBlocks_add, add_zero, zero_add,
      fromBlocks_map, hJ, transpose_one, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one]
    ext (i | i) (j | j)
    · simp [hX, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j <;> simp [hX, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases i <;> simp [hX]
    · rfl
  obtain ⟨h1, h2⟩ := posInertia_negInertia_of_card_two_of_det_neg
    (B := (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (Fintype.card_fin 2)
    (by norm_num [det_fin_two])
  rw [e]
  simp only [seifertMatrixSignature, Matrix.signature, posInertia_fromBlocks_zero,
    negInertia_fromBlocks_zero, h1, h2]
  push_cast
  ring

/-! ### Signatures of links -/

variable {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {s : ℤ}

/-- A link has at most one signature, and it is the number of each of its Seifert matrices. -/
theorem IsSignature.eq_of_isSeifertMatrix (h : IsSignature L s) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : IsSeifertMatrix L A) :
    seifertMatrixSignature A = s ∧ ∀ {s' : ℤ}, IsSignature L s' → s' = s :=
  ⟨h.2 r A hA, fun h' => (h'.2 r A hA).symm.trans (h.2 r A hA)⟩

/-- Isotopic links have the same signature. -/
theorem isSignature_iff_of_isotopic (h : L.IsotopicB L') (s : ℤ) :
    IsSignature L s ↔ IsSignature L' s := by
  constructor <;> rintro ⟨⟨r, A, hA⟩, hs⟩
  · exact ⟨⟨r, A, hA.of_isotopic h⟩, fun r' A' hA' => hs r' A' (hA'.of_isotopic h.symm)⟩
  · exact ⟨⟨r, A, hA.of_isotopic h.symm⟩, fun r' A' hA' => hs r' A' (hA'.of_isotopic h)⟩

/-- A link and the link with all components run backwards have the same signature. -/
theorem isSignature_reverse_iff (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (s : ℤ) :
    IsSignature L.reverse s ↔ IsSignature L s := by
  have key : ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      IsSignature K s → IsSignature K.reverse s := by
    rintro K ⟨⟨r, A, hA⟩, hs⟩
    refine ⟨⟨r, Aᵀ, hA.transpose_reverse⟩, fun r' A' hA' => ?_⟩
    have h' := hA'.transpose_reverse
    rw [Link.reverse_reverse] at h'
    rw [← seifertMatrixSignature_transpose, hs r' _ h']
  refine ⟨fun h => ?_, key L⟩
  have h' := key _ h
  rwa [Link.reverse_reverse] at h'

/-- The mirror image has the negated signature. -/
theorem IsSignature.mirror (h : IsSignature L s) : IsSignature L.mirror (-s) := by
  obtain ⟨⟨r, A, hA⟩, hs⟩ := h
  refine ⟨⟨r, -Aᵀ, hA.neg_transpose_mirror⟩, fun r' A' hA' => ?_⟩
  have h' := hA'.neg_transpose_mirror
  rw [Link.mirror_mirror] at h'
  have := hs r' _ h'
  rw [seifertMatrixSignature_neg, seifertMatrixSignature_transpose] at this
  omega

/-- **One surface, one signature**: the basis of the first homology is no choice. -/
theorem seifertMatrixSignature_eq_of_onSurface {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) {r r' : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    {A' : Matrix (Fin r') (Fin r') ℤ} (hA : IsSeifertMatrix.OnSurface F ν A)
    (hA' : IsSeifertMatrix.OnSurface F ν A') :
    seifertMatrixSignature A' = seifertMatrixSignature A := by
  obtain ⟨P, Q, hPQ, hQP, rfl⟩ := IsSeifertMatrix.OnSurface.exists_congruent h hA hA'
  obtain rfl : r = r' := by simpa using Matrix.square_of_invertible P Q hPQ hQP
  exact seifertMatrixSignature_congr A P (Matrix.isUnit_det_of_right_inverse hPQ)

/-- The signature is at most the size of each Seifert matrix in absolute value. -/
theorem IsSignature.abs_le (h : IsSignature L s) {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsSeifertMatrix L A) : |s| ≤ r := by
  rw [← h.2 r A hA]
  simpa using abs_seifertMatrixSignature_le A

/-! ### Signatures of knots -/

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The signatures of a knot are even. -/
theorem IsSignature.even_knot (h : IsSignature K s) : Even s := by
  obtain ⟨⟨r, A, hA⟩, hs⟩ := h
  obtain rfl := hs r A hA
  obtain ⟨g, rfl, hdet⟩ := hA.exists_eq_two_mul_and_det_sub_transpose
  have hodd : Odd (A + Aᵀ).det :=
    (LinkPoly.odd_det_add_transpose_iff A).2 (by rw [hdet]; exact odd_one)
  obtain ⟨k, hk⟩ := even_seifertMatrixSignature_sub_card A
    fun h0 => by simp [h0] at hodd
  exact ⟨k + g, by rw [Fintype.card_fin] at hk; omega⟩

/-! ### Existence and values -/

/-- **Every link with a nonzero determinant has a signature**, the number of any of its Seifert
matrices: twice the number is read off any diagram, whatever the surface. -/
theorem isSignature_seifertMatrixSignature (hn : 0 < n) {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsSeifertMatrix L A) (hdet : (A + Aᵀ).det ≠ 0) :
    IsSignature L (seifertMatrixSignature A) := by
  refine ⟨⟨r, A, hA⟩, fun r' A' hA' => ?_⟩
  obtain ⟨D, hD⟩ := L.exists_isDiagramOf
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_presents D
  have hPL : P.IsDiagramOf o L := ⟨D, hP, hD⟩
  have e := hA.signature_eq_of_isDiagramOf hn hdet hPL
  have e' := hA'.signature_eq_of_isDiagramOf hn
    ((hA'.oneCircleSum_ne_zero_iff hn hPL).1 ((hA.oneCircleSum_ne_zero_iff hn hPL).2 hdet)) hPL
  simp only [seifertMatrixSignature]
  omega

/-- **Every link has exactly one signature**, whether or not its determinant is zero: all its
Seifert matrices give one number, twice which is read off any diagram. -/
theorem existsUnique_isSignature (hn : 0 < n) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃! s, IsSignature L s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨r, A, hA⟩ := DeterminantSanity.exists_isSeifertMatrix_link m.succ_pos L
  obtain ⟨D, hD⟩ := L.exists_isDiagramOf
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_presents D
  have hPL : P.IsDiagramOf o L := ⟨D, hP, hD⟩
  refine ⟨seifertMatrixSignature A, ⟨⟨r, A, hA⟩, fun r' A' hA' => ?_⟩,
    fun s hs => (hs.2 r A hA).symm⟩
  have e := hA.signature_mul_two_eq_of_isDiagramOf hPL
  have e' := hA'.signature_mul_two_eq_of_isDiagramOf hPL
  simp only [seifertMatrixSignature]
  omega

/-- **The unknot has the signature `0` and no other**, whatever the Seifert surface, also after
an isotopy; the disc and the torus with one hole both give it. -/
theorem isSignature_unknot_iff (hK : K.IsUnknot) : IsSignature K s ↔ s = 0 := by
  have h0 : IsSignature unknot 0 := by
    refine ⟨⟨0, 0, isSeifertMatrix_unknot 0⟩, fun r A hA => ?_⟩
    exact hA.signature_eq_zero_of_isotopicB_unknot (Link.IsotopicB.refl _)
  have h := (isSignature_iff_of_isotopic hK 0).2 h0
  exact ⟨fun hs => ((IsSignature.eq_of_isSeifertMatrix h h.1.choose_spec.choose_spec)).2 hs, fun e => e ▸ h⟩

/-- **The sign convention.**  The Hopf link with linking number `+1` of the band with one full
twist has the signature `-1` and no other, and its mirror image has the signature `1`. -/
theorem isSignature_bandLink_iff :
    bandLink.linkingNumber 0 1 = 1 ∧ (IsSignature bandLink s ↔ s = -1) ∧
      IsSignature bandLink.mirror 1 := by
  have h : IsSignature bandLink (-1) := by
    have h := isSignature_seifertMatrixSignature (by decide) isSeifertMatrix_bandLink (by simp)
    rwa [seifertMatrixSignature_hopfBand] at h
  exact ⟨linkingNumber_bandLink (by decide),
    ⟨fun hs => ((IsSignature.eq_of_isSeifertMatrix h isSeifertMatrix_bandLink)).2 hs, fun e => e ▸ h⟩,
    by simpa using IsSignature.mirror h⟩

/-- **A link of determinant zero.**  The two concentric circles run in opposite directions, which
bound a flat annulus, have the signature `0` and no other. -/
theorem isSignature_annulusLink_iff : IsSignature annulusLink s ↔ s = 0 := by
  obtain ⟨t, ht, -⟩ := existsUnique_isSignature two_pos annulusLink
  have h0 : t = 0 :=
    (ht.2 1 0 isSeifertMatrix_annulusLink).symm.trans seifertMatrixSignature_annulus
  exact ⟨fun h => (h.2 1 0 isSeifertMatrix_annulusLink).symm.trans seifertMatrixSignature_annulus,
    fun e => by rwa [e, ← h0]⟩

/-- The left-handed trefoil has the signature `2` and no other. -/
theorem isSignature_leftTrefoil_iff : IsSignature leftTrefoil s ↔ s = 2 := by
  have key : ∀ {t : ℤ}, IsSignature leftTrefoil t → t = 2 := by
    rintro t ⟨⟨r, A, hA⟩, ht⟩
    obtain rfl := ht r A hA
    have h := hA.signature_eq_of_isDiagramOf one_pos hA.det_add_transpose_ne_zero
      Diagram.PD.isDiagramOf_trefoilCode_leftTrefoil
    rw [Goeritz.cornerSig_eq_of_isAlternating (by decide)] at h
    simp only [seifertMatrixSignature]
    have h1 : (Diagram.Example.trefoilCode true).numCircles (fun _ => true) = 2 := by decide
    have h2 : (Diagram.Example.trefoilCode true).numCircles (fun _ => false) = 3 := by decide
    have h3 : (Diagram.Example.trefoilCode true).writhe
        (Diagram.Example.trefoilCodeOrientation true) = -3 := by
      decide
    rw [h1, h2, h3] at h
    omega
  refine ⟨key, ?_⟩
  rintro rfl
  obtain ⟨t, ht, -⟩ := existsUnique_isSignature one_pos leftTrefoil
  rwa [← key ht]

/-- **The right-handed trefoil has the signature `-2` and no other**, as the source's convention
asks. -/
theorem isSignature_rightTrefoil_iff : IsSignature rightTrefoil s ↔ s = -2 := by
  have h2 : IsSignature rightTrefoil (-2) :=
    IsSignature.mirror (isSignature_leftTrefoil_iff.2 rfl)
  exact ⟨fun h => (existsUnique_isSignature one_pos rightTrefoil).unique h h2, fun h => h ▸ h2⟩

end SignatureSanity

end Knot
