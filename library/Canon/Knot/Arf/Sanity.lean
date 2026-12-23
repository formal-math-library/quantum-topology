import Canon.Knot.Arf
import Canon.Knot.Determinant.Sanity
import Canon.Knot.SeifertMatrix.Sanity
import Canon.Lemmas.Knot.ArfBoundaryClass
import Canon.Lemmas.Knot.ArfLink
import Canon.Lemmas.Knot.BandLinkingNumber
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SeifertProperLink
import Canon.Lemmas.Knot.SeifertMatrixSymmetry
import Canon.Lemmas.QuadraticForm.SignedCount
import Canon.Lemmas.QuadraticForm.SignedCountDeterminant
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tests for the Arf invariant of a link

The Arf invariant of a link is read off a Seifert matrix `S` through the quadratic form
`x ↦ ∑ i j, x i * S i j * x j` modulo `2`.  The tests compute this value on the usual Seifert
matrices of small knots and links and prove that it behaves as the invariant of the literature:

* it does not change under the moves that relate the Seifert matrices of one link: a change of
  basis `S ↦ P S Pᵀ` with `det P = ± 1`, and the enlargement of `S` by a handle;
* it does not change when `S` is transposed or negated, the effect on Seifert matrices of
  reversing the link and of taking its mirror image;
* it is additive on block sums;
* in a symplectic basis it is the sum of the products `lk (aᵢ, aᵢ⁺) * lk (bᵢ, bᵢ⁺)` modulo `2`;
* it is `⊤` exactly when a vector of the radical of `S + Sᵀ` modulo `2` has an odd value;
* it is `0` for a matrix with a vanishing block of half its size, as slice knots have;
* if `det (S + Sᵀ)` is odd, as for the Seifert matrices of knots, it is `0` when `det (S + Sᵀ)`,
  the value at `-1` of the Alexander polynomial, is `± 1` modulo `8`, and `1` when it is `± 3`
  modulo `8`.

The next tests pass from a Seifert matrix of a link to an Arf invariant of the link, and say the
same facts for links: a link with one of the usual Seifert matrices has the expected Arf
invariant, and the value read off a Seifert matrix does not depend on the basis.  Three links are
treated in full, each also as a link given in coordinates:

* the standard unknot, with the flat disc as Seifert surface, has Arf invariant `0`;
* the link of two concentric circles that run in opposite directions, with the flat annulus as
  Seifert surface, has Arf invariant `0`, and its two components have linking number `0`;
* the Hopf link of the two boundary circles of a band with one full twist has the value `⊤`, and
  its two components have linking number `1`.

The next tests are about the choices made in reading the invariant off a surface: all the
matrices of the Seifert form of one oriented Seifert surface give the same value, and the Arf
invariants of a link are those of every link isotopic to it, of its reverse and of its mirror
image.

The last tests are about knots, where no choice is left: every knot has a Seifert matrix, and
all Seifert matrices of a knot, from all its Seifert surfaces, and those of every knot isotopic
to it, give one value, which is never `⊤`.  So every knot has exactly one Arf invariant, an
element of `ZMod 2`; it is `0` when the determinant of the knot is `± 1` modulo `8` and `1` when
it is `± 3` modulo `8`, and a knot with Arf invariant `1` is not isotopic to the unknot.  The
Arf invariant of the left and of the right trefoil knot is `1` and that of the unknot is `0`, so
that the trefoil knots are not isotopic to the unknot.

The closing tests are about links of any number `n ≥ 1` of components, where the value may be
`⊤`.  Again no choice is left: all Seifert matrices of such a link, from all its Seifert
surfaces, and those of every link isotopic to it, give one value.  So every link with at least
one component has exactly one Arf invariant, an element of `ZMod 2` or `⊤`; the link of two
concentric circles has no Arf invariant but `0` and the Hopf link of the band none but `⊤`, so
that these two links are not isotopic.  The value is `⊤` exactly when the link is not proper,
that is, when some component has an odd sum of linking numbers with the other components; a
proper link has exactly one Arf invariant, an element of `ZMod 2`.  For two components this
reads: the value is `⊤` exactly when the linking number of the two components is odd.  The
reason is tested too: the radical of the form of a Seifert matrix is spanned by the classes of
the components of the link, and the form sends the class of a component to its linking number
with the rest of the link modulo `2`.
-/

namespace Knot

namespace ArfSanity

open scoped Manifold

open QuadraticForm

open IsArfInvariant (seifertMatrixArf)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### Values on Seifert matrices -/

/-- The empty matrix, the Seifert matrix of a disc bounded by an unknot. -/
theorem seifertMatrixArf_empty :
    seifertMatrixArf (0 : Matrix (Fin 0) (Fin 0) ℤ) = ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- The Seifert matrix `[[-1, 1], [0, -1]]` of a trefoil. -/
theorem seifertMatrixArf_trefoil :
    seifertMatrixArf (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) =
      ((1 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- The Seifert matrix `[[1, -1], [0, -1]]` of the figure-eight knot. -/
theorem seifertMatrixArf_figureEight :
    seifertMatrixArf (!![1, -1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) =
      ((1 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- The Seifert matrix `[[1, 1], [0, -2]]` of the knot `6₁`. -/
theorem seifertMatrixArf_stevedore :
    seifertMatrixArf (!![1, 1; 0, -2] : Matrix (Fin 2) (Fin 2) ℤ) =
      ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- The Seifert matrix `[[-1]]` of a Hopf link, from an annulus with one full twist: the two
components have linking number `± 1`, and the link has no Arf invariant in `ZMod 2`. -/
theorem seifertMatrixArf_hopfLink :
    seifertMatrixArf (!![-1] : Matrix (Fin 1) (Fin 1) ℤ) = ⊤ := by
  decide

/-- The Seifert matrix `[[0]]` of an unlink of two components, from an untwisted annulus. -/
theorem seifertMatrixArf_unlink :
    seifertMatrixArf (!![0] : Matrix (Fin 1) (Fin 1) ℤ) = ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- A Seifert matrix of the torus link `T(2,4)` with parallel strands, whose components have
linking number `2`. -/
theorem seifertMatrixArf_torusLinkTwoFour :
    seifertMatrixArf (!![-1, 1, 0; 0, -1, 1; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℤ) =
      ((1 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- The Seifert matrix `[[-2]]` of the torus link `T(2,4)` with one component reversed, from an
annulus with two full twists: the value depends on the orientation of the link. -/
theorem seifertMatrixArf_torusLinkTwoFour_reversed :
    seifertMatrixArf (!![-2] : Matrix (Fin 1) (Fin 1) ℤ) = ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-! ### The quadratic form of a Seifert matrix -/

/-- The value on a vector `x` of the form attached to `S`. -/
theorem seifertForm_apply (S : Matrix ι ι ℤ) (x : ι → ZMod 2) :
    Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) x =
      ∑ i, ∑ j, x i * (S i j : ZMod 2) * x j := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.map_apply, smul_eq_mul]
  ring

/-- The value is decided by the number of zeros of the form minus the number of its ones. -/
theorem seifertMatrixArf_eq_signClass (S : Matrix ι ι ℤ) :
    seifertMatrixArf S =
      signClass (signedCount (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)))) :=
  majority_eq_signClass _

/-- The value is `⊤` exactly when some vector `x` modulo `2` is orthogonal to every vector for
the symmetrised matrix `S + Sᵀ` and has `xᵀ S x` odd. -/
theorem seifertMatrixArf_eq_top_iff (S : Matrix ι ι ℤ) :
    seifertMatrixArf S = ⊤ ↔ ∃ x : ι → ZMod 2,
      (∀ y : ι → ZMod 2, ∑ i, ∑ j, x i * ((S i j : ZMod 2) + (S j i : ZMod 2)) * y j = 0) ∧
        ∑ i, ∑ j, x i * (S i j : ZMod 2) * x j = 1 := by
  rw [seifertMatrixArf_eq_signClass, signClass_eq_top_iff, signedCount_eq_zero_iff]
  refine exists_congr fun x => and_congr (forall_congr' fun y => ?_) ?_
  · rw [Matrix.toQuadraticForm', LinearMap.BilinMap.polar_toQuadraticMap,
      Matrix.toLinearMap₂'_apply, Matrix.toLinearMap₂'_apply]
    rw [Finset.sum_comm (f := fun i j => y i • x j • (S.map (Int.cast : ℤ → ZMod 2)) i j),
      ← Finset.sum_add_distrib]
    refine Eq.congr (Finset.sum_congr rfl fun i _ => ?_) rfl
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.map_apply, smul_eq_mul]
    ring
  · rw [seifertForm_apply]

/-! ### Invariance under the moves between Seifert matrices of one link -/

/-- The form of `S` as a dot product. -/
theorem toQuadraticForm'_apply_dotProduct (M : Matrix ι ι (ZMod 2)) (x : ι → ZMod 2) :
    Matrix.toQuadraticForm' M x = dotProduct x (M.mulVec x) := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

/-- A change of basis of the first homology of the surface, `S ↦ P S Pᵀ` with `det P = ± 1`, does
not change the value. -/
theorem seifertMatrixArf_congr (S P : Matrix ι ι ℤ) (hP : IsUnit P.det) :
    seifertMatrixArf (P * S * P.transpose) = seifertMatrixArf S := by
  rw [seifertMatrixArf_eq_signClass, seifertMatrixArf_eq_signClass]
  congr 1
  have hP' : IsUnit (P.map (Int.cast : ℤ → ZMod 2)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h := hP.map (Int.castRingHom (ZMod 2))
    rwa [RingHom.map_det] at h
  have hb : Function.Bijective fun v : ι → ZMod 2 =>
      Matrix.vecMul v (P.map (Int.cast : ℤ → ZMod 2)) :=
    ⟨Matrix.vecMul_injective_iff_isUnit.2 hP', Matrix.vecMul_surjective_iff_isUnit.2 hP'⟩
  refine signedCount_congr _ _ (Equiv.ofBijective _ hb) fun v => ?_
  have hmap : (P * S * P.transpose).map (Int.cast : ℤ → ZMod 2) =
      P.map (Int.cast : ℤ → ZMod 2) * S.map (Int.cast : ℤ → ZMod 2) *
        (P.map (Int.cast : ℤ → ZMod 2)).transpose := by
    have h := Matrix.map_mul (L := P * S) (M := P.transpose) (f := Int.castRingHom (ZMod 2))
    have h2 := Matrix.map_mul (L := P) (M := S) (f := Int.castRingHom (ZMod 2))
    rw [h2] at h
    exact h
  show Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))
    (Matrix.vecMul v (P.map (Int.cast : ℤ → ZMod 2))) = _
  rw [toQuadraticForm'_apply_dotProduct, toQuadraticForm'_apply_dotProduct, hmap,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v,
    Matrix.mulVec_transpose]

/-- Relabelling the basis does not change the value. -/
theorem seifertMatrixArf_reindex (S : Matrix ι ι ℤ) (e : ι ≃ κ) :
    seifertMatrixArf (S.reindex e e) = seifertMatrixArf S := by
  rw [seifertMatrixArf_eq_signClass, seifertMatrixArf_eq_signClass]
  congr 1
  refine (signedCount_congr _ _ (Equiv.arrowCongr e (Equiv.refl (ZMod 2))) fun v => ?_).symm
  rw [seifertForm_apply, seifertForm_apply, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Equiv.arrowCongr]

/-- The signs of `s * (c + t)` over the four pairs `(s, t)` add up to `2`. -/
theorem sum_zmodTwoSign_handle (c : ZMod 2) :
    ∑ y : Fin 2 → ZMod 2, zmodTwoSign (y 0 * (c + y 1)) = 2 := by
  revert c
  decide

/-- The enlargement of a Seifert matrix `S` with blocks `S`, a column `ξ` followed by a zero
column, zero, and `[[0, 1], [0, 0]]`, which is a Seifert matrix of the same link on a surface
with one more handle, has the same value.  Together with `seifertMatrixArf_congr` and
`seifertMatrixArf_transpose` this covers the moves that generate the equivalence between the
Seifert matrices of isotopic links. -/
theorem seifertMatrixArf_enlargement (S : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    seifertMatrixArf (Matrix.fromBlocks S (Matrix.of fun i => ![ξ i, 0]) 0 !![0, 1; 0, 0]) =
      seifertMatrixArf S := by
  rw [seifertMatrixArf_eq_signClass, seifertMatrixArf_eq_signClass]
  have h : signedCount (Matrix.toQuadraticForm'
      ((Matrix.fromBlocks S (Matrix.of fun i => ![ξ i, 0]) 0 !![0, 1; 0, 0]).map
        (Int.cast : ℤ → ZMod 2))) =
      2 * signedCount (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))) := by
    simp only [signedCount]
    rw [← (Equiv.sumArrowEquivProdArrow ι (Fin 2) (ZMod 2)).symm.sum_comp,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hval : ∀ y : Fin 2 → ZMod 2, Matrix.toQuadraticForm'
        ((Matrix.fromBlocks S (Matrix.of fun i => ![ξ i, 0]) 0 !![0, 1; 0, 0]).map
          (Int.cast : ℤ → ZMod 2))
          ((Equiv.sumArrowEquivProdArrow ι (Fin 2) (ZMod 2)).symm (x, y)) =
        Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) x +
          y 0 * ((∑ i, x i * (ξ i : ZMod 2)) + y 1) := by
      intro y
      rw [seifertForm_apply, seifertForm_apply]
      simp [Fintype.sum_sum_type, Equiv.sumArrowEquivProdArrow, Finset.sum_add_distrib]
      rw [mul_add, Finset.mul_sum]
      exact congrArg (· + y 0 * y 1) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
    simp only [hval, zmodTwoSign_add]
    rw [← Finset.mul_sum, sum_zmodTwoSign_handle]
    ring
  rw [h, signClass_pos_mul (by norm_num)]

/-! ### Reversal, mirror image and sums -/

/-- Transposing the matrix, as happens when every component of the link is reversed, does not
change the value. -/
theorem seifertMatrixArf_transpose (S : Matrix ι ι ℤ) :
    seifertMatrixArf S.transpose = seifertMatrixArf S := by
  have h : Matrix.toQuadraticForm' (S.transpose.map (Int.cast : ℤ → ZMod 2)) =
      Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) := by
    ext x
    rw [seifertForm_apply, seifertForm_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply]
    ring
  rw [seifertMatrixArf, h, seifertMatrixArf]

/-- Negating the matrix does not change the value; with `seifertMatrixArf_transpose` this is the
passage to the mirror image, which has Seifert matrix `-Sᵀ`. -/
theorem seifertMatrixArf_neg (S : Matrix ι ι ℤ) :
    seifertMatrixArf (-S) = seifertMatrixArf S := by
  have h : (-S).map (Int.cast : ℤ → ZMod 2) = S.map (Int.cast : ℤ → ZMod 2) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.neg_apply, Int.cast_neg]
    generalize ((S i j : ℤ) : ZMod 2) = a
    revert a
    decide
  rw [seifertMatrixArf, h, seifertMatrixArf]

/-- The value of a block sum, the Seifert matrix of a boundary connected sum of two surfaces, is
the sum of the values of the blocks; a sum with `⊤` is `⊤`. -/
theorem seifertMatrixArf_fromBlocks (S : Matrix ι ι ℤ) (T : Matrix κ κ ℤ) :
    seifertMatrixArf (Matrix.fromBlocks S 0 0 T) = seifertMatrixArf S + seifertMatrixArf T := by
  rw [seifertMatrixArf_eq_signClass, seifertMatrixArf_eq_signClass,
    seifertMatrixArf_eq_signClass, ← signClass_mul, ← signedCount_prod]
  congr 1
  refine signedCount_congr _ _ (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)) fun v => ?_
  rw [QuadraticMap.prod_apply, seifertForm_apply, seifertForm_apply, seifertForm_apply]
  simp [Fintype.sum_sum_type, Equiv.sumArrowEquivProdArrow]

/-! ### The classical formula -/

/-- The bilinear form of a matrix on two basis vectors. -/
theorem toLinearMap₂'_single_single (M : Matrix κ κ (ZMod 2)) (a b : κ) :
    Matrix.toLinearMap₂' (ZMod 2) M (Pi.single a (1 : ZMod 2)) (Pi.single b (1 : ZMod 2)) =
      M a b := by
  rw [Matrix.toLinearMap₂'_apply, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

/-- If the basis `a₁, …, a_g, b₁, …, b_g` is symplectic, that is if `S - Sᵀ`, the matrix of the
intersection form, is the standard one, the value is the sum of the products
`lk (aᵢ, aᵢ⁺) * lk (bᵢ, bᵢ⁺)` modulo `2`: the Arf invariant of a knot as it is usually defined. -/
theorem seifertMatrixArf_of_symplectic (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)
    (h : S - S.transpose = Matrix.fromBlocks 0 1 (-1) 0) :
    seifertMatrixArf S =
      ((∑ i, (S (Sum.inl i) (Sum.inl i) : ZMod 2) * (S (Sum.inr i) (Sum.inr i) : ZMod 2) :
        ZMod 2) : WithTop (ZMod 2)) := by
  have hpolar : ∀ a b : ι ⊕ ι, QuadraticMap.polar
      (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)))
      (Pi.basisFun (ZMod 2) (ι ⊕ ι) a) (Pi.basisFun (ZMod 2) (ι ⊕ ι) b) =
      ((Matrix.fromBlocks (0 : Matrix ι ι ℤ) 1 (-1) 0 a b : ℤ) : ZMod 2) := by
    intro a b
    have hab : S a b - S b a = Matrix.fromBlocks (0 : Matrix ι ι ℤ) 1 (-1) 0 a b :=
      congrFun (congrFun h a) b
    rw [← hab, Matrix.toQuadraticForm', LinearMap.BilinMap.polar_toQuadraticMap,
      Pi.basisFun_apply, Pi.basisFun_apply, toLinearMap₂'_single_single,
      toLinearMap₂'_single_single, Matrix.map_apply, Matrix.map_apply, Int.cast_sub]
    generalize ((S a b : ℤ) : ZMod 2) = u
    generalize ((S b a : ℤ) : ZMod 2) = v
    revert u v
    decide
  have hval : ∀ a : ι ⊕ ι, Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))
      (Pi.basisFun (ZMod 2) (ι ⊕ ι) a) = (S a a : ZMod 2) := by
    intro a
    rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, Pi.basisFun_apply,
      toLinearMap₂'_single_single, Matrix.map_apply]
  rw [seifertMatrixArf_eq_signClass,
    signedCount_of_symplecticBasis _ (Pi.basisFun (ZMod 2) (ι ⊕ ι))
      (fun i j => by rw [hpolar]; simp) (fun i j => by rw [hpolar]; simp)
      (fun i j => by rw [hpolar]; simp [Matrix.one_apply])]
  simp only [hval]
  exact signClass_pos_mul_zmodTwoSign (by positivity) _

/-! ### Metabolic forms -/

/-- A Seifert matrix with a vanishing block of half its size, `[[0, B], [C, D]]` with
`det (B - Cᵀ) = ± 1`, has the value `0`: its form is metabolic.  Such are the Seifert matrices of
slice knots. -/
theorem seifertMatrixArf_of_metabolic (B C D : Matrix ι ι ℤ) (h : IsUnit (B - C.transpose).det) :
    seifertMatrixArf (Matrix.fromBlocks 0 B C D) = ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  classical
  set S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := Matrix.fromBlocks 0 B C D with hS
  set Q := Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) with hQ
  let H : Submodule (ZMod 2) (ι ⊕ ι → ZMod 2) :=
    { carrier := {v | ∀ i, v (Sum.inr i) = 0}
      add_mem' := fun {a b} ha hb i => by
        show a (Sum.inr i) + b (Sum.inr i) = 0
        rw [ha i, hb i, add_zero]
      zero_mem' := fun i => rfl
      smul_mem' := fun c x hx i => by
        show c * x (Sum.inr i) = 0
        rw [hx i, mul_zero] }
  have hM : IsUnit ((B - C.transpose).map (Int.cast : ℤ → ZMod 2)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h' := h.map (Int.castRingHom (ZMod 2))
    rwa [RingHom.map_det] at h'
  have h1 : ∀ v ∈ H, Q v = 0 := by
    intro v hv
    rw [hQ, seifertForm_apply]
    simp only [Fintype.sum_sum_type]
    have hv' : ∀ i, v (Sum.inr i) = 0 := hv
    simp [hS, hv']
  have h2 : ∀ v, (∀ w ∈ H, QuadraticMap.polar Q v w = 0) → v ∈ H := by
    intro v hv
    have hker : Matrix.mulVec ((B - C.transpose).map (Int.cast : ℤ → ZMod 2))
        (fun j => v (Sum.inr j)) = 0 := by
      funext i
      have hw : (Pi.single (Sum.inl i) (1 : ZMod 2) : ι ⊕ ι → ZMod 2) ∈ H := by
        intro j
        simp
      have hp := hv _ hw
      rw [hQ, Matrix.toQuadraticForm', LinearMap.BilinMap.polar_toQuadraticMap,
        Matrix.toLinearMap₂'_apply, Matrix.toLinearMap₂'_apply] at hp
      simp only [Fintype.sum_sum_type, Matrix.map_apply, smul_eq_mul, hS] at hp
      simp [Pi.single_apply] at hp
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← hp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.transpose_apply, Int.cast_sub]
      generalize ((B i j : ℤ) : ZMod 2) = b
      generalize ((C j i : ℤ) : ZMod 2) = c
      generalize v (Sum.inr j) = u
      revert b c u
      decide
    have hzero : (fun j => v (Sum.inr j)) = 0 :=
      Matrix.mulVec_injective_iff_isUnit.2 hM (by rw [hker, Matrix.mulVec_zero])
    exact fun i => congrFun hzero i
  rw [seifertMatrixArf_eq_signClass, ← hQ, signedCount_of_lagrangian Q H h1 h2]
  exact signClass_of_pos (by exact_mod_cast Nat.card_pos)

/-! ### The determinant -/

/-- Murasugi's criterion for matrices: if `det (S + Sᵀ)` is odd, the value is `0` when
`det (S + Sᵀ)` is `± 1` modulo `8`, and `1` when it is `± 3` modulo `8`. -/
theorem seifertMatrixArf_of_odd_det (S : Matrix ι ι ℤ) (h : Odd (S + S.transpose).det) :
    seifertMatrixArf S =
      if (S + S.transpose).det % 8 = 1 ∨ (S + S.transpose).det % 8 = 7 then
        ((0 : ZMod 2) : WithTop (ZMod 2))
      else ((1 : ZMod 2) : WithTop (ZMod 2)) := by
  have h2 : ¬ (S + S.transpose).det % 2 = 0 := by
    have := Int.odd_iff.1 h
    omega
  rw [seifertMatrixArf_eq_signClass, signedCount_toQuadraticForm'_of_odd_det S h,
    ZMod.χ₈_int_eq_if_mod_eight, if_neg h2]
  split_ifs with h8
  · rw [one_mul]
    exact signClass_of_pos (by positivity)
  · rw [neg_one_mul]
    exact signClass_of_neg (neg_lt_zero.2 (by positivity))

/-- If `det (S + Sᵀ)` is odd, the value is `0` exactly when `det (S + Sᵀ)` is `± 1` modulo
`8`. -/
theorem seifertMatrixArf_eq_zero_iff_of_odd_det (S : Matrix ι ι ℤ)
    (h : Odd (S + S.transpose).det) :
    seifertMatrixArf S = ((0 : ZMod 2) : WithTop (ZMod 2)) ↔
      (S + S.transpose).det % 8 = 1 ∨ (S + S.transpose).det % 8 = 7 := by
  rw [seifertMatrixArf_of_odd_det S h]
  split_ifs with h8
  · exact iff_of_true rfl h8
  · exact iff_of_false (by decide) h8

/-- If `det (S + Sᵀ)` is odd, the value is `1` exactly when `det (S + Sᵀ)` is `± 3` modulo
`8`. -/
theorem seifertMatrixArf_eq_one_iff_of_odd_det (S : Matrix ι ι ℤ)
    (h : Odd (S + S.transpose).det) :
    seifertMatrixArf S = ((1 : ZMod 2) : WithTop (ZMod 2)) ↔
      (S + S.transpose).det % 8 = 3 ∨ (S + S.transpose).det % 8 = 5 := by
  have h2 := Int.odd_iff.1 h
  rw [seifertMatrixArf_of_odd_det S h]
  split_ifs with h8
  · exact iff_of_false (by decide) (by omega)
  · exact iff_of_true rfl (by omega)

/-- If `det (S - Sᵀ) = ± 1`, as for the Seifert matrices of knots, where `S - Sᵀ` is the matrix
of the intersection form of the surface, then `det (S + Sᵀ)` is odd. -/
theorem odd_det_add_transpose_of_isUnit_det_sub_transpose (S : Matrix ι ι ℤ)
    (h : IsUnit (S - S.transpose).det) : Odd (S + S.transpose).det := by
  have hmap : (S + S.transpose).map (Int.cast : ℤ → ZMod 2) =
      (S - S.transpose).map (Int.cast : ℤ → ZMod 2) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Int.cast_add, Int.cast_sub]
    generalize ((S i j : ℤ) : ZMod 2) = a
    generalize ((S j i : ℤ) : ZMod 2) = b
    revert a b
    decide
  have h1 := (Int.castRingHom (ZMod 2)).map_det (S + S.transpose)
  have h2 := (Int.castRingHom (ZMod 2)).map_det (S - S.transpose)
  have h3 : (((S + S.transpose).det : ℤ) : ZMod 2) = (((S - S.transpose).det : ℤ) : ZMod 2) := by
    refine h1.trans (Eq.trans ?_ h2.symm)
    show ((S + S.transpose).map (Int.cast : ℤ → ZMod 2)).det = _
    rw [hmap]
    rfl
  rw [← ZMod.intCast_eq_one_iff_odd, h3]
  rcases Int.isUnit_iff.1 h with h4 | h4
  · rw [h4]
    rfl
  · rw [h4]
    rfl

/-- The Seifert matrices of knots, where `det (S - Sᵀ) = ± 1`, never have the value `⊤`: a knot
has an Arf invariant in `ZMod 2`. -/
theorem seifertMatrixArf_ne_top_of_isUnit_det_sub_transpose (S : Matrix ι ι ℤ)
    (h : IsUnit (S - S.transpose).det) : seifertMatrixArf S ≠ ⊤ := by
  rw [seifertMatrixArf_of_odd_det S (odd_det_add_transpose_of_isUnit_det_sub_transpose S h)]
  split_ifs
  · exact WithTop.coe_ne_top
  · exact WithTop.coe_ne_top

/-- The value at `-1` of the polynomial `det (S - t Sᵀ)`, the Alexander polynomial read off a
Seifert matrix `S`, is `det (S + Sᵀ)`. -/
theorem eval_neg_one_det_sub_X_smul_transpose (S : Matrix ι ι ℤ) :
    (Matrix.det (S.map Polynomial.C -
      (Polynomial.X : Polynomial ℤ) • S.transpose.map Polynomial.C)).eval (-1) =
      (S + S.transpose).det := by
  have h := (Polynomial.evalRingHom (-1 : ℤ)).map_det
    (S.map Polynomial.C - (Polynomial.X : Polynomial ℤ) • S.transpose.map Polynomial.C)
  rw [Polynomial.coe_evalRingHom] at h
  rw [h]
  congr 1
  ext i j
  simp

/-- Murasugi's criterion for matrices, in terms of the Alexander polynomial
`Δ (t) = det (S - t Sᵀ)` read off `S`: if `Δ (-1)` is odd, the value is `0` exactly when
`Δ (-1)` is `± 1` modulo `8`. -/
theorem seifertMatrixArf_eq_zero_iff_eval_neg_one (S : Matrix ι ι ℤ)
    (h : Odd ((Matrix.det (S.map Polynomial.C -
      (Polynomial.X : Polynomial ℤ) • S.transpose.map Polynomial.C)).eval (-1))) :
    seifertMatrixArf S = ((0 : ZMod 2) : WithTop (ZMod 2)) ↔
      (Matrix.det (S.map Polynomial.C -
        (Polynomial.X : Polynomial ℤ) • S.transpose.map Polynomial.C)).eval (-1) % 8 = 1 ∨
      (Matrix.det (S.map Polynomial.C -
        (Polynomial.X : Polynomial ℤ) • S.transpose.map Polynomial.C)).eval (-1) % 8 = 7 := by
  rw [eval_neg_one_det_sub_X_smul_transpose] at h ⊢
  exact seifertMatrixArf_eq_zero_iff_of_odd_det S h

/-- The Seifert matrices `[[-1, 1], [0, m]]` of the twist knots, among them an unknot for
`m = 0`, a trefoil for `m = -1` and the figure-eight knot for `m = 1`: here `det (S + Sᵀ)` is
`- 4 m - 1`, and the value is the class of `m`. -/
theorem seifertMatrixArf_twistKnot (m : ℤ) :
    seifertMatrixArf (!![-1, 1; 0, m] : Matrix (Fin 2) (Fin 2) ℤ) =
      ((m : ZMod 2) : WithTop (ZMod 2)) := by
  have hdet : ((!![-1, 1; 0, m] : Matrix (Fin 2) (Fin 2) ℤ) +
      (!![-1, 1; 0, m] : Matrix (Fin 2) (Fin 2) ℤ).transpose).det = -4 * m - 1 := by
    rw [Matrix.det_fin_two]
    simp
    ring
  have hodd : Odd (-4 * m - 1) := ⟨-2 * m - 1, by ring⟩
  rw [seifertMatrixArf_of_odd_det _ (by rw [hdet]; exact hodd), hdet]
  rcases Int.even_or_odd m with hm | hm
  · rw [ZMod.intCast_eq_zero_iff_even.2 hm, if_pos (by obtain ⟨k, rfl⟩ := hm; omega)]
  · rw [ZMod.intCast_eq_one_iff_odd.2 hm, if_neg (by obtain ⟨k, rfl⟩ := hm; omega)]

/-! ### From Seifert matrices to links -/

/-- Every Seifert matrix of a link gives an Arf invariant of the link. -/
theorem isArfInvariant_of_isSeifertMatrix {n r : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {S : Matrix (Fin r) (Fin r) ℤ}
    (h : IsSeifertMatrix L S) : IsArfInvariant L (seifertMatrixArf S) :=
  ⟨r, S, h, rfl⟩

/-- The standard unknot has Arf invariant `0`, read off the empty Seifert matrix of the flat disc
that it bounds. -/
theorem isArfInvariant_unknot : IsArfInvariant unknot ((0 : ZMod 2) : WithTop (ZMod 2)) :=
  ⟨0, 0, isSeifertMatrix_unknot 0, seifertMatrixArf_empty⟩

/-- The same in coordinates: the circle `t ↦ (cos t, sin t, 0)`, as a link of one component, has
Arf invariant `0`. -/
theorem exists_isArfInvariant_circle :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t : ℝ, L 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
        IsArfInvariant L ((0 : ZMod 2) : WithTop (ZMod 2)) :=
  ⟨unknot, fun _ => rfl, isArfInvariant_unknot⟩

/-- The link of two concentric circles of the plane that run in opposite directions has Arf
invariant `0`, read off the `1 × 1` zero matrix, the Seifert matrix of the flat annulus between
the two circles: the core of the annulus has linking number `0` with its push-off. -/
theorem isArfInvariant_annulusLink :
    IsArfInvariant annulusLink ((0 : ZMod 2) : WithTop (ZMod 2)) :=
  ⟨1, 0, isSeifertMatrix_annulusLink, by decide⟩

/-- In coordinates: the circles `t ↦ (2 cos t, 2 sin t, 0)` and `t ↦ (cos t / 2, -sin t / 2, 0)`
form a proper link, its two components having linking number `0`, and in accordance with this
its Arf invariant is an element of `ZMod 2`, namely `0`. -/
theorem exists_isArfInvariant_concentricCircles :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t : ℝ, L 0 t = !₂[2 * Real.cos t, 2 * Real.sin t, 0]) ∧
      (∀ t : ℝ, L 1 t = !₂[Real.cos t / 2, -(Real.sin t / 2), 0]) ∧
      (∀ i j : Fin 2, L.linkingNumber i j = 0) ∧
      IsArfInvariant L ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  refine ⟨annulusLink, annulusCurve_zero, annulusCurve_one,
    fun i j => annulusLink.linkingNumber_eq_zero_of_linkingIntegral_eq_zero ?_,
    isArfInvariant_annulusLink⟩
  refine GaussLinking.gaussLinking_eq_zero_of_coplanar (k := 0) (fun s => ?_) (fun t => ?_)
  · show (annulusCurve i s) 2 = 0
    fin_cases i <;> simp [annulusCurve_zero, annulusCurve_one]
  · show (annulusCurve j t) 2 = 0
    fin_cases j <;> simp [annulusCurve_zero, annulusCurve_one]

/-- The Hopf link of the two boundary circles of the band with one full twist has no Arf
invariant in `ZMod 2`: the value read off the Seifert matrix `[[-1]]` of the band is `⊤`, the
core of the band having linking number `-1` with its push-off. -/
theorem isArfInvariant_bandLink : IsArfInvariant bandLink ⊤ :=
  ⟨1, !![-1], isSeifertMatrix_bandLink, seifertMatrixArf_hopfLink⟩

/-- In coordinates: the two closed curves
`t ↦ ((1 + sin t / 2) cos t, ∓ (1 + sin t / 2) sin t, ± cos t / 2)` form a link whose two
components have linking number `1`, an odd number, so that the link is not proper; in accordance
with this the value of its Arf invariant is `⊤`. -/
theorem exists_isArfInvariant_top_of_linkingNumber_eq_one :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t : ℝ, L 0 t = !₂[(1 + Real.sin t / 2) * Real.cos t,
        -((1 + Real.sin t / 2) * Real.sin t), Real.cos t / 2]) ∧
      (∀ t : ℝ, L 1 t = !₂[(1 + Real.sin t / 2) * Real.cos t,
        (1 + Real.sin t / 2) * Real.sin t, -(Real.cos t / 2)]) ∧
      (∀ i j : Fin 2, i ≠ j → L.linkingNumber i j = 1) ∧ IsArfInvariant L ⊤ :=
  ⟨bandLink, bandCurve_zero, bandCurve_one, fun _ _ hij => linkingNumber_bandLink hij,
    isArfInvariant_bandLink⟩

/-- A knot with the Seifert matrix `[[-1, 1], [0, -1]]`, such as a trefoil, has Arf invariant
`1`. -/
theorem isArfInvariant_one_of_isSeifertMatrix {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsSeifertMatrix L (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)) :
    IsArfInvariant L ((1 : ZMod 2) : WithTop (ZMod 2)) :=
  ⟨2, _, h, seifertMatrixArf_trefoil⟩

/-- A link with the Seifert matrix `[[-1]]`, such as a Hopf link, has the value `⊤`. -/
theorem isArfInvariant_top_of_isSeifertMatrix {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsSeifertMatrix L (!![-1] : Matrix (Fin 1) (Fin 1) ℤ)) : IsArfInvariant L ⊤ :=
  ⟨1, _, h, seifertMatrixArf_hopfLink⟩

/-- An Arf invariant of a link in `ZMod 2` comes from a Seifert matrix all of whose vectors in
the radical of `S + Sᵀ` modulo `2` have an even value. -/
theorem isArfInvariant_coe_iff {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (e : ZMod 2) :
    IsArfInvariant L e ↔ ∃ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L S ∧
      seifertMatrixArf S = e ∧ ∀ x : Fin r → ZMod 2,
        (∀ y : Fin r → ZMod 2,
          ∑ i, ∑ j, x i * ((S i j : ZMod 2) + (S j i : ZMod 2)) * y j = 0) →
        ∑ i, ∑ j, x i * (S i j : ZMod 2) * x j = 0 := by
  refine ⟨fun ⟨r, S, hS, ha⟩ => ⟨r, S, hS, ha, fun x hx => ?_⟩,
    fun ⟨r, S, hS, ha, _⟩ => ⟨r, S, hS, ha⟩⟩
  by_contra hne
  have htop : seifertMatrixArf S = ⊤ := by
    refine (seifertMatrixArf_eq_top_iff S).2 ⟨x, hx, ?_⟩
    generalize ∑ i, ∑ j, x i * (S i j : ZMod 2) * x j = u at hne
    revert u
    decide
  rw [htop] at ha
  exact WithTop.top_ne_coe ha

/-- A knot with the Seifert matrix `[[1, -1], [0, -1]]`, such as the figure-eight knot, has Arf
invariant `1`. -/
theorem isArfInvariant_one_of_isSeifertMatrix_figureEight {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsSeifertMatrix L (!![1, -1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)) :
    IsArfInvariant L ((1 : ZMod 2) : WithTop (ZMod 2)) :=
  ⟨2, _, h, seifertMatrixArf_figureEight⟩

/-- A knot with the Seifert matrix `[[1, 1], [0, -2]]`, such as the knot `6₁`, has Arf invariant
`0`. -/
theorem isArfInvariant_zero_of_isSeifertMatrix_stevedore {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsSeifertMatrix L (!![1, 1; 0, -2] : Matrix (Fin 2) (Fin 2) ℤ)) :
    IsArfInvariant L ((0 : ZMod 2) : WithTop (ZMod 2)) :=
  ⟨2, _, h, seifertMatrixArf_stevedore⟩

/-- A link with the Seifert matrix `[[0]]`, such as an unlink of two components that bounds an
untwisted annulus, has Arf invariant `0`. -/
theorem isArfInvariant_zero_of_isSeifertMatrix_unlink {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsSeifertMatrix L (!![0] : Matrix (Fin 1) (Fin 1) ℤ)) :
    IsArfInvariant L ((0 : ZMod 2) : WithTop (ZMod 2)) :=
  ⟨1, _, h, seifertMatrixArf_unlink⟩

/-- A link with the Seifert matrix `[[-2]]`, such as the torus link `T(2,4)` with antiparallel
components, which bounds an annulus with two full twists, has Arf invariant `0`, while a link
with the Seifert matrix `[[-1, 1, 0], [0, -1, 1], [0, 0, -1]]`, such as the same link with
parallel components, has Arf invariant `1`: the Arf invariant of a link depends on the
directions of its components. -/
theorem isArfInvariant_of_isSeifertMatrix_torusLinkTwoFour {n : ℕ}
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsSeifertMatrix L (!![-2] : Matrix (Fin 1) (Fin 1) ℤ))
    (h' : IsSeifertMatrix L' (!![-1, 1, 0; 0, -1, 1; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℤ)) :
    IsArfInvariant L ((0 : ZMod 2) : WithTop (ZMod 2)) ∧
      IsArfInvariant L' ((1 : ZMod 2) : WithTop (ZMod 2)) :=
  ⟨⟨1, _, h, seifertMatrixArf_torusLinkTwoFour_reversed⟩,
    ⟨3, _, h', seifertMatrixArf_torusLinkTwoFour⟩⟩

/-- The Arf invariant read off a Seifert matrix does not depend on the basis of the first
homology of the surface: if `a` is the value of `P S Pᵀ` for a Seifert matrix `S` of the link
and an integer matrix `P` with `det P = ± 1`, then `a` is an Arf invariant of the link. -/
theorem isArfInvariant_of_congr {n r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {S P : Matrix (Fin r) (Fin r) ℤ} (h : IsSeifertMatrix L S) (hP : IsUnit P.det) :
    IsArfInvariant L (seifertMatrixArf (P * S * P.transpose)) := by
  rw [seifertMatrixArf_congr S P hP]
  exact isArfInvariant_of_isSeifertMatrix h

/-- The value `⊤` is an Arf invariant of a link exactly when the form of some Seifert matrix `S`
of the link is not proper: some vector `x` modulo `2` is orthogonal to every vector for the
symmetrised matrix `S + Sᵀ`, the matrix of the intersection form, and has `xᵀ S x` odd. -/
theorem isArfInvariant_top_iff {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    IsArfInvariant L ⊤ ↔ ∃ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L S ∧
      ∃ x : Fin r → ZMod 2,
        (∀ y : Fin r → ZMod 2,
          ∑ i, ∑ j, x i * ((S i j : ZMod 2) + (S j i : ZMod 2)) * y j = 0) ∧
        ∑ i, ∑ j, x i * (S i j : ZMod 2) * x j = 1 :=
  ⟨fun ⟨r, S, hS, ha⟩ => ⟨r, S, hS, (seifertMatrixArf_eq_top_iff S).1 ha⟩,
    fun ⟨r, S, hS, hx⟩ => ⟨r, S, hS, (seifertMatrixArf_eq_top_iff S).2 hx⟩⟩

/-- The classical formula: if a Seifert matrix `S` of a knot belongs to a symplectic basis
`a₁, …, a_g, b₁, …, b_g` of the first homology of the surface, that is if `S - Sᵀ`, the matrix of
the intersection form, is the standard one, then the sum of the products
`lk (aᵢ, aᵢ⁺) * lk (bᵢ, bᵢ⁺)` modulo `2` is an Arf invariant of the knot. -/
theorem isArfInvariant_of_symplectic {n r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {S : Matrix (Fin r) (Fin r) ℤ} (h : IsSeifertMatrix L S) (e : Fin r ≃ ι ⊕ ι)
    (hS : (S - S.transpose).reindex e e = Matrix.fromBlocks 0 1 (-1) 0) :
    IsArfInvariant L
      ((∑ i, (S (e.symm (Sum.inl i)) (e.symm (Sum.inl i)) : ZMod 2) *
        (S (e.symm (Sum.inr i)) (e.symm (Sum.inr i)) : ZMod 2) : ZMod 2) : WithTop (ZMod 2)) := by
  refine ⟨r, S, h, ?_⟩
  rw [← seifertMatrixArf_reindex S e, seifertMatrixArf_of_symplectic (S.reindex e e) (by
    rw [← hS]
    ext a b
    simp)]
  rfl

/-- A knot with a Seifert matrix that has a vanishing block of half its size, `[[0, B], [C, D]]`
with `det (B - Cᵀ) = ± 1`, has Arf invariant `0`: the Arf invariant vanishes on metabolic forms,
hence on slice knots. -/
theorem isArfInvariant_zero_of_metabolic {n r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {S : Matrix (Fin r) (Fin r) ℤ} (h : IsSeifertMatrix L S) (e : Fin r ≃ ι ⊕ ι)
    (B C D : Matrix ι ι ℤ) (hS : S.reindex e e = Matrix.fromBlocks 0 B C D)
    (hB : IsUnit (B - C.transpose).det) :
    IsArfInvariant L ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  refine ⟨r, S, h, ?_⟩
  rw [← seifertMatrixArf_reindex S e, hS, seifertMatrixArf_of_metabolic B C D hB]

/-- Murasugi's criterion: a link with a Seifert matrix `S` such that `det (S + Sᵀ)`, the value
at `-1` of its Alexander polynomial, is `± 1` modulo `8` has Arf invariant `0`. -/
theorem isArfInvariant_zero_of_det {n r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {S : Matrix (Fin r) (Fin r) ℤ} (h : IsSeifertMatrix L S)
    (hdet : (S + S.transpose).det % 8 = 1 ∨ (S + S.transpose).det % 8 = 7) :
    IsArfInvariant L ((0 : ZMod 2) : WithTop (ZMod 2)) :=
  ⟨r, S, h, (seifertMatrixArf_eq_zero_iff_of_odd_det S (Int.odd_iff.2 (by omega))).2 hdet⟩

/-- Murasugi's criterion: a link with a Seifert matrix `S` such that `det (S + Sᵀ)`, the value
at `-1` of its Alexander polynomial, is `± 3` modulo `8` has Arf invariant `1`. -/
theorem isArfInvariant_one_of_det {n r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {S : Matrix (Fin r) (Fin r) ℤ} (h : IsSeifertMatrix L S)
    (hdet : (S + S.transpose).det % 8 = 3 ∨ (S + S.transpose).det % 8 = 5) :
    IsArfInvariant L ((1 : ZMod 2) : WithTop (ZMod 2)) :=
  ⟨r, S, h, (seifertMatrixArf_eq_one_iff_of_odd_det S (Int.odd_iff.2 (by omega))).2 hdet⟩

/-! ### Independence of the choices -/

/-- **One surface, one Arf invariant.**  The value read off the Seifert form of an oriented
Seifert surface `F` of a link with at least one component depends neither on the basis of the
first homology of `F` nor on the vector field that extends the positive normal of `F`: two
matrices of the Seifert form of `F` have the same Arf invariant. -/
theorem seifertMatrixArf_eq_of_onSurface {n : ℕ} (hn : n ≠ 0)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) (h' : IsSeifertMatrix.IsOrientedSurface L F ν')
    {r r' : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} {S' : Matrix (Fin r') (Fin r') ℤ}
    (hS : IsSeifertMatrix.OnSurface F ν S) (hS' : IsSeifertMatrix.OnSurface F ν' S') :
    seifertMatrixArf S' = seifertMatrixArf S := by
  have hS'' : IsSeifertMatrix.OnSurface F ν S' :=
    (IsSeifertMatrix.onSurface_congr_normal (fun p hp => h.normal_eq hn h' hp) S').2 hS'
  obtain ⟨P, Q, hPQ, hQP, rfl⟩ := IsSeifertMatrix.OnSurface.exists_congruent h hS hS''
  have hr : r = r' := by simpa using Matrix.square_of_invertible P Q hPQ hQP
  subst hr
  have hP : IsUnit P.transpose.det := by
    rw [Matrix.det_transpose]
    exact Matrix.isUnit_det_of_right_inverse hPQ
  simpa using seifertMatrixArf_congr S P.transpose hP

/-- **The Arf invariants of a link are isotopy invariants.**  An Arf invariant of a link in `ℝ³`
is an Arf invariant of every link isotopic to it. -/
theorem isArfInvariant_of_isotopic {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') {a : WithTop (ZMod 2)} (ha : IsArfInvariant L a) :
    IsArfInvariant L' a := by
  obtain ⟨r, S, hS, rfl⟩ := ha
  exact ⟨r, S, hS.of_isotopic h, rfl⟩

/-- Isotopic links in `ℝ³` have the same Arf invariants. -/
theorem isArfInvariant_iff_of_isotopic {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (a : WithTop (ZMod 2)) : IsArfInvariant L a ↔ IsArfInvariant L' a :=
  ⟨isArfInvariant_of_isotopic h, isArfInvariant_of_isotopic h.symm⟩

/-- Every knot isotopic to the standard unknot has Arf invariant `0`. -/
theorem isArfInvariant_zero_of_isotopic_unknot {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Link.IsotopicB unknot K) : IsArfInvariant K ((0 : ZMod 2) : WithTop (ZMod 2)) :=
  isArfInvariant_of_isotopic h isArfInvariant_unknot

/-- Every link isotopic to the Hopf link of the two boundary circles of the band with one full
twist has the value `⊤`. -/
theorem isArfInvariant_top_of_isotopic_bandLink {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : Link.IsotopicB bandLink L) : IsArfInvariant L ⊤ :=
  isArfInvariant_of_isotopic h isArfInvariant_bandLink

/-- The Arf invariants of a link are those of its reverse, the link with every component run
backwards: a Seifert surface of the link, with the opposite orientation, is a Seifert surface of
the reverse, and its Seifert matrices are the transposes. -/
theorem isArfInvariant_reverse_iff {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (a : WithTop (ZMod 2)) : IsArfInvariant L.reverse a ↔ IsArfInvariant L a := by
  have key : ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      IsArfInvariant K a → IsArfInvariant K.reverse a := by
    rintro K ⟨r, S, ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩, rfl⟩
    exact ⟨r, S.transpose,
      ⟨F, fun p => -ν p, exists_seifertSurface_reverse hF hint hedge hν h1 ho hon⟩,
      seifertMatrixArf_transpose S⟩
  refine ⟨fun h => ?_, key L⟩
  have h' := key _ h
  rwa [Link.reverse_reverse] at h'

/-- The Arf invariants of a link are those of its mirror image under the reflection
`(x, y, z) ↦ (x, y, -z)`: the reflection carries a Seifert surface of the link to a Seifert
surface of the mirror image, and a Seifert matrix `S` to `-Sᵀ`. -/
theorem isArfInvariant_mirror_iff {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (a : WithTop (ZMod 2)) : IsArfInvariant L.mirror a ↔ IsArfInvariant L a := by
  have key : ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      IsArfInvariant K a → IsArfInvariant K.mirror a := by
    rintro K ⟨r, S, ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩, rfl⟩
    refine ⟨r, -S.transpose, ⟨mirrorMap '' F, fun q => -mirrorMap (ν (mirrorMap q)),
      exists_seifertSurface_mirror hF hint hedge hν h1 ho hon⟩, ?_⟩
    rw [seifertMatrixArf_neg, seifertMatrixArf_transpose]
  refine ⟨fun h => ?_, key L⟩
  have hmm : L.mirror.mirror = L := Link.ext fun i t => by
    change mirrorMap (mirrorMap (L i t)) = L i t
    ext k
    fin_cases k <;> simp [mirrorMap_apply]
  have h' := key _ h
  rwa [hmm] at h'

/-! ### Knots: the Arf invariant is well defined -/

/-- For Seifert matrices `S` and `S'` of isotopic knots, from any Seifert surfaces and of any
sizes, the determinants of `S + Sᵀ` and of `S' + S'ᵀ` agree up to sign: both are, up to sign,
the value at `-1` of the Alexander polynomial of the knot. -/
theorem natAbs_det_add_transpose_eq_of_isotopic
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : K.IsotopicB K') {r r' : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} {S' : Matrix (Fin r') (Fin r') ℤ}
    (hS : IsSeifertMatrix K S) (hS' : IsSeifertMatrix K' S') :
    (S + S.transpose).det.natAbs = (S' + S'.transpose).det.natAbs := by
  have hdet := IsSeifertMatrix.det_seifert_eq_of_isotopic h hS hS'
  have hx : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ 2 = -1 := by
    rw [Units.val_mk0, Complex.I_sq]
  have h1 := DeterminantSanity.norm_eval₂_det_seifert S _ hx
  have h2 := DeterminantSanity.norm_eval₂_det_seifert S' _ hx
  rw [hdet, h2] at h1
  exact (Nat.cast_injective (R := ℝ) h1).symm

/-- **Isotopic knots have the same Arf invariant.**  The Arf invariants of two isotopic knots
of `ℝ³`, read off any Seifert matrices of any of their Seifert surfaces, are equal. -/
theorem isArfInvariant_unique_of_isotopic
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : K.IsotopicB K')
    {a a' : WithTop (ZMod 2)} (ha : IsArfInvariant K a) (ha' : IsArfInvariant K' a') :
    a = a' := by
  obtain ⟨r, S, hS, rfl⟩ := ha
  obtain ⟨r', S', hS', rfl⟩ := ha'
  have hodd := odd_det_add_transpose_of_isUnit_det_sub_transpose S
    (by rw [hS.det_sub_transpose]; exact isUnit_one)
  have hodd' := odd_det_add_transpose_of_isUnit_det_sub_transpose S'
    (by rw [hS'.det_sub_transpose]; exact isUnit_one)
  have hn := natAbs_det_add_transpose_eq_of_isotopic h hS hS'
  rw [seifertMatrixArf_of_odd_det S hodd, seifertMatrixArf_of_odd_det S' hodd']
  have hiff : ((S + S.transpose).det % 8 = 1 ∨ (S + S.transpose).det % 8 = 7) ↔
      ((S' + S'.transpose).det % 8 = 1 ∨ (S' + S'.transpose).det % 8 = 7) := by
    rcases Int.natAbs_eq_natAbs_iff.1 hn with h3 | h3
    · rw [h3]
    · rw [h3]
      omega
  rw [if_congr hiff rfl rfl]

/-- **A knot has at most one Arf invariant**: the value does not depend on the Seifert surface
nor on the basis of its first homology. -/
theorem isArfInvariant_unique {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {a a' : WithTop (ZMod 2)} (ha : IsArfInvariant K a) (ha' : IsArfInvariant K a') : a = a' :=
  isArfInvariant_unique_of_isotopic (Link.IsotopicB.refl K) ha ha'

/-- The Arf invariants of a knot are the value read off any one of its Seifert matrices. -/
theorem isArfInvariant_iff_of_isSeifertMatrix {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix K S) (a : WithTop (ZMod 2)) :
    IsArfInvariant K a ↔ a = seifertMatrixArf S :=
  ⟨fun ha => isArfInvariant_unique ha (isArfInvariant_of_isSeifertMatrix hS), fun ha => by
    rw [ha]
    exact isArfInvariant_of_isSeifertMatrix hS⟩

/-- **Every knot has an Arf invariant, and only one.**  A knot of `ℝ³` has a Seifert matrix,
and all its Seifert matrices give the same value. -/
theorem existsUnique_isArfInvariant (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃! a : WithTop (ZMod 2), IsArfInvariant K a := by
  obtain ⟨r, S, hS⟩ := IsSeifertMatrix.exists_of_knot K
  exact ⟨seifertMatrixArf S, isArfInvariant_of_isSeifertMatrix hS, fun b hb =>
    isArfInvariant_unique hb (isArfInvariant_of_isSeifertMatrix hS)⟩

/-- The Arf invariant of a knot is never the value `⊤`: the form of a Seifert surface of a knot
is always proper, and the Arf invariant of a knot is an element of `ZMod 2`. -/
theorem isArfInvariant_ne_top {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {a : WithTop (ZMod 2)} (ha : IsArfInvariant K a) : a ≠ ⊤ := by
  obtain ⟨r, S, hS, rfl⟩ := ha
  exact seifertMatrixArf_ne_top_of_isUnit_det_sub_transpose S
    (by rw [hS.det_sub_transpose]; exact isUnit_one)

/-- **The Arf invariant of a knot is an element of `ZMod 2`**: exactly one of the two elements
of `ZMod 2` is an Arf invariant of a knot of `ℝ³`. -/
theorem existsUnique_isArfInvariant_coe (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃! a : ZMod 2, IsArfInvariant K (a : WithTop (ZMod 2)) := by
  obtain ⟨r, S, hS⟩ := IsSeifertMatrix.exists_of_knot K
  have h := isArfInvariant_of_isSeifertMatrix hS
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (isArfInvariant_ne_top h)
  rw [← ha] at h
  exact ⟨a, h, fun b hb => WithTop.coe_injective (isArfInvariant_unique hb h)⟩

/-- A knot of `ℝ³` has Arf invariant `0` or Arf invariant `1`, and not both. -/
theorem isArfInvariant_zero_xor_one (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    Xor (IsArfInvariant K ((0 : ZMod 2) : WithTop (ZMod 2)))
      (IsArfInvariant K ((1 : ZMod 2) : WithTop (ZMod 2))) := by
  obtain ⟨a, ha, -⟩ := existsUnique_isArfInvariant_coe K
  have h01 : ((0 : ZMod 2) : WithTop (ZMod 2)) ≠ ((1 : ZMod 2) : WithTop (ZMod 2)) := by decide
  fin_cases a
  · exact Or.inl ⟨ha, fun h => h01 (isArfInvariant_unique ha h)⟩
  · exact Or.inr ⟨ha, fun h => h01 (isArfInvariant_unique h ha)⟩

/-- A knot with Arf invariant `1` is not isotopic to the unknot. -/
theorem not_isotopic_unknot_of_isArfInvariant_one
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsArfInvariant K ((1 : ZMod 2) : WithTop (ZMod 2))) : ¬ Link.IsotopicB unknot K :=
  fun hiso => absurd (isArfInvariant_unique_of_isotopic hiso isArfInvariant_unknot h) (by decide)

/-- **Murasugi's criterion for knots.**  Let `d` be a determinant of a knot of `ℝ³`.  The knot
has Arf invariant `0` exactly when `d` is `± 1` modulo `8`. -/
theorem isArfInvariant_zero_iff_of_isDeterminant
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {d : ℕ} (hd : IsDeterminant K d) :
    IsArfInvariant K ((0 : ZMod 2) : WithTop (ZMod 2)) ↔ d % 8 = 1 ∨ d % 8 = 7 := by
  obtain ⟨r, S, hS, rfl⟩ := hd
  have hodd := odd_det_add_transpose_of_isUnit_det_sub_transpose S
    (by rw [hS.det_sub_transpose]; exact isUnit_one)
  rw [isArfInvariant_iff_of_isSeifertMatrix hS, eq_comm,
    seifertMatrixArf_eq_zero_iff_of_odd_det S hodd]
  unfold IsDeterminant.seifertMatrixDeterminant
  omega

/-- Let `d` be a determinant of a knot of `ℝ³`.  The knot has Arf invariant `1` exactly when `d`
is `± 3` modulo `8`. -/
theorem isArfInvariant_one_iff_of_isDeterminant
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {d : ℕ} (hd : IsDeterminant K d) :
    IsArfInvariant K ((1 : ZMod 2) : WithTop (ZMod 2)) ↔ d % 8 = 3 ∨ d % 8 = 5 := by
  obtain ⟨r, S, hS, rfl⟩ := hd
  have hodd := odd_det_add_transpose_of_isUnit_det_sub_transpose S
    (by rw [hS.det_sub_transpose]; exact isUnit_one)
  rw [isArfInvariant_iff_of_isSeifertMatrix hS, eq_comm,
    seifertMatrixArf_eq_one_iff_of_odd_det S hodd]
  unfold IsDeterminant.seifertMatrixDeterminant
  omega

/-- **Every knot obeys Murasugi's criterion.**  Every knot of `ℝ³` has a determinant `d`; its
Arf invariant is `0` when `d` is `± 1` modulo `8`, and `1` when `d` is `± 3` modulo `8`. -/
theorem exists_isDeterminant_and_isArfInvariant_iff
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ d : ℕ, IsDeterminant K d ∧
      (IsArfInvariant K ((0 : ZMod 2) : WithTop (ZMod 2)) ↔ d % 8 = 1 ∨ d % 8 = 7) ∧
      (IsArfInvariant K ((1 : ZMod 2) : WithTop (ZMod 2)) ↔ d % 8 = 3 ∨ d % 8 = 5) := by
  obtain ⟨r, S, hS⟩ := IsSeifertMatrix.exists_of_knot K
  have hd : IsDeterminant K (IsDeterminant.seifertMatrixDeterminant S) := ⟨_, S, hS, rfl⟩
  exact ⟨_, hd, isArfInvariant_zero_iff_of_isDeterminant hd,
    isArfInvariant_one_iff_of_isDeterminant hd⟩

/-- A matrix `S` with `det (t^{1/2} S - t^{-1/2} Sᵀ) = t - 1 + t⁻¹`, the Alexander polynomial of
the trefoil, has `det (S + Sᵀ) = ± 3`, and the Arf invariant of its form is `1`. -/
theorem seifertMatrixArf_of_det_seifert_trefoil {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ)
    (h : ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S.transpose.map LaurentPolynomial.C).det =
      LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-2)) :
    (S + S.transpose).det.natAbs = 3 ∧
      seifertMatrixArf S = ((1 : ZMod 2) : WithTop (ZMod 2)) := by
  have hx : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ 2 = -1 := by
    rw [Units.val_mk0, Complex.I_sq]
  have h1 := DeterminantSanity.norm_eval₂_det_seifert S _ hx
  have h2 : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 Complex.I Complex.I_ne_zero)
      (LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) = -3 := by
    simp only [map_add, map_sub, map_one, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
      Units.val_mk0]
    have h3 : (Complex.I : ℂ) ^ (2 : ℤ) = -1 := by
      rw [zpow_ofNat, Complex.I_sq]
    have h4 : (Complex.I : ℂ) ^ (-2 : ℤ) = -1 := by
      rw [zpow_neg, h3]
      norm_num
    rw [h3, h4]
    norm_num
  rw [h, h2, norm_neg] at h1
  have h5 : (IsDeterminant.seifertMatrixDeterminant S : ℝ) = 3 := by
    rw [← h1]
    norm_num
  have h6 : (S + S.transpose).det.natAbs = 3 := by exact_mod_cast h5
  refine ⟨h6, ?_⟩
  have hodd : Odd (S + S.transpose).det := by
    rw [← Int.natAbs_odd, h6]
    decide
  rw [seifertMatrixArf_eq_one_iff_of_odd_det S hodd]
  omega

/-- **The Arf invariant of the trefoil knots is `1`, that of the unknot is `0`.**  The left
trefoil knot and the right trefoil knot have the Arf invariant `1` and no other, read off any
Seifert matrix of any of their Seifert surfaces; the unknot has the Arf invariant `0` and no
other. -/
theorem isArfInvariant_trefoil_iff (a : WithTop (ZMod 2)) :
    (IsArfInvariant leftTrefoil a ↔ a = ((1 : ZMod 2) : WithTop (ZMod 2))) ∧
      (IsArfInvariant rightTrefoil a ↔ a = ((1 : ZMod 2) : WithTop (ZMod 2))) ∧
      (IsArfInvariant unknot a ↔ a = ((0 : ZMod 2) : WithTop (ZMod 2))) := by
  obtain ⟨r, S, hS⟩ := IsSeifertMatrix.exists_of_knot leftTrefoil
  obtain ⟨r', S', hS'⟩ := IsSeifertMatrix.exists_of_knot rightTrefoil
  refine ⟨?_, ?_, ⟨fun h => isArfInvariant_unique h isArfInvariant_unknot, fun h => by
    rw [h]
    exact isArfInvariant_unknot⟩⟩
  · rw [isArfInvariant_iff_of_isSeifertMatrix hS,
      (seifertMatrixArf_of_det_seifert_trefoil S hS.det_seifert_leftTrefoil).2]
  · rw [isArfInvariant_iff_of_isSeifertMatrix hS',
      (seifertMatrixArf_of_det_seifert_trefoil S' hS'.det_seifert_rightTrefoil).2]

/-- **The Arf invariant tells the trefoil knots from the unknot**: neither the left nor the
right trefoil knot is isotopic to the unknot. -/
theorem not_isotopic_unknot_trefoil :
    ¬ Link.IsotopicB unknot leftTrefoil ∧ ¬ Link.IsotopicB unknot rightTrefoil :=
  ⟨not_isotopic_unknot_of_isArfInvariant_one ((isArfInvariant_trefoil_iff _).1.2 rfl),
    not_isotopic_unknot_of_isArfInvariant_one ((isArfInvariant_trefoil_iff _).2.1.2 rfl)⟩

/-! ### Links: the Arf invariant does not depend on the Seifert surface -/

/-- **Isotopic links have the same Arf invariant.**  The Arf invariants of two isotopic links of
`ℝ³` with at least one component, read off any Seifert matrices of any of their Seifert surfaces,
are equal; the common value may be `⊤`. -/
theorem isArfInvariant_unique_of_isotopic_of_pos {n : ℕ} (hn : 0 < n)
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB L')
    {a a' : WithTop (ZMod 2)} (ha : IsArfInvariant L a) (ha' : IsArfInvariant L' a') :
    a = a' := by
  obtain ⟨r, S, hS, rfl⟩ := ha
  obtain ⟨r', S', hS', rfl⟩ := ha'
  exact (hS.of_isotopic h).seifertMatrixArf_eq hn hS'

/-- **A link has at most one Arf invariant**: for a link of `ℝ³` with at least one component the
value, be it an element of `ZMod 2` or `⊤`, depends neither on the Seifert surface nor on the
basis of its first homology. -/
theorem isArfInvariant_unique_of_pos {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {a a' : WithTop (ZMod 2)}
    (ha : IsArfInvariant L a) (ha' : IsArfInvariant L a') : a = a' :=
  isArfInvariant_unique_of_isotopic_of_pos hn (Link.IsotopicB.refl L) ha ha'

/-- The Arf invariants of a link with at least one component are the value read off any one of
its Seifert matrices. -/
theorem isArfInvariant_iff_of_isSeifertMatrix_of_pos {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) (a : WithTop (ZMod 2)) :
    IsArfInvariant L a ↔ a = seifertMatrixArf S :=
  ⟨fun ha => isArfInvariant_unique_of_pos hn ha (isArfInvariant_of_isSeifertMatrix hS),
    fun ha => by
      rw [ha]
      exact isArfInvariant_of_isSeifertMatrix hS⟩

/-- **Every link has an Arf invariant, and only one.**  A link of `ℝ³` with at least one
component has a Seifert matrix, and all its Seifert matrices give the same value, an element of
`ZMod 2` or `⊤`. -/
theorem existsUnique_isArfInvariant_of_pos {n : ℕ} (hn : 0 < n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃! a : WithTop (ZMod 2), IsArfInvariant L a := by
  obtain ⟨r, S, hS⟩ := IsSeifertMatrix.exists_of_link hn L
  exact ⟨seifertMatrixArf S, isArfInvariant_of_isSeifertMatrix hS, fun b hb =>
    isArfInvariant_unique_of_pos hn hb (isArfInvariant_of_isSeifertMatrix hS)⟩

/-- A link with at least one component cannot have both an Arf invariant in `ZMod 2` and the
value `⊤`: whether the form is proper does not depend on the Seifert surface. -/
theorem not_isArfInvariant_top_of_isArfInvariant_coe {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {e : ZMod 2}
    (h : IsArfInvariant L (e : WithTop (ZMod 2))) : ¬ IsArfInvariant L ⊤ := fun h' =>
  WithTop.coe_ne_top (isArfInvariant_unique_of_pos hn h h')

/-- The link of two concentric circles that run in opposite directions has no Arf invariant but
`0`, whatever Seifert surface is used. -/
theorem isArfInvariant_annulusLink_iff (a : WithTop (ZMod 2)) :
    IsArfInvariant annulusLink a ↔ a = ((0 : ZMod 2) : WithTop (ZMod 2)) :=
  ⟨fun ha => isArfInvariant_unique_of_pos two_pos ha isArfInvariant_annulusLink, fun ha => by
    rw [ha]
    exact isArfInvariant_annulusLink⟩

/-- The Hopf link of the two boundary circles of the band with one full twist has no Arf
invariant but `⊤`, whatever Seifert surface is used. -/
theorem isArfInvariant_bandLink_iff (a : WithTop (ZMod 2)) : IsArfInvariant bandLink a ↔ a = ⊤ :=
  ⟨fun ha => isArfInvariant_unique_of_pos two_pos ha isArfInvariant_bandLink, fun ha => by
    rw [ha]
    exact isArfInvariant_bandLink⟩

/-- No Seifert surface of the Hopf link of the band gives an Arf invariant in `ZMod 2`. -/
theorem not_isArfInvariant_coe_bandLink (e : ZMod 2) :
    ¬ IsArfInvariant bandLink (e : WithTop (ZMod 2)) := fun h =>
  WithTop.coe_ne_top ((isArfInvariant_bandLink_iff _).1 h)

/-- **The Arf invariant tells the two concentric circles from the Hopf link**: the two links are
not isotopic, the first having the value `0` and the second the value `⊤`. -/
theorem not_isotopic_annulusLink_bandLink : ¬ Link.IsotopicB annulusLink bandLink := fun h =>
  WithTop.coe_ne_top
    (isArfInvariant_unique_of_isotopic_of_pos two_pos h isArfInvariant_annulusLink
      isArfInvariant_bandLink)

/-! ### Links: the value is `⊤` exactly when the link is not proper -/

/-- **The radical of the form of a Seifert surface is spanned by the classes of the components,
and the form sends the class of a component to its linking number with the rest of the link.**
Let `S` be a Seifert matrix with `r` rows of a link `L` of `ℝ³` with `q + 1` components.  Then
there are vectors `x k` modulo `2`, one for each component of `L`, such that

* every `x k` is orthogonal to every vector for `S + Sᵀ`, the matrix of the intersection form;
* every vector that is orthogonal to every vector for `S + Sᵀ` is a sum of vectors `x k`;
* the form of `S` takes on `x k` the value `∑ j, lk (L k, L j)` modulo `2`, the linking number
  of the `k`-th component with the rest of the link;
* the value read off `S` is `⊤` exactly when the form of `S` takes the value `1` on some
  `x k`. -/
theorem exists_boundary_classes {q r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (q + 1)}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix L S) :
    ∃ x : Fin (q + 1) → Fin r → ZMod 2,
      (∀ (k : Fin (q + 1)) (y : Fin r → ZMod 2),
        ∑ i, ∑ j, x k i * ((S i j : ZMod 2) + (S j i : ZMod 2)) * y j = 0) ∧
      (∀ z : Fin r → ZMod 2,
        (∀ y : Fin r → ZMod 2,
          ∑ i, ∑ j, z i * ((S i j : ZMod 2) + (S j i : ZMod 2)) * y j = 0) →
        z ∈ Submodule.span (ZMod 2) (Set.range x)) ∧
      (∀ k : Fin (q + 1), Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) (x k) =
        ((∑ j, L.linkingNumber k j : ℤ) : ZMod 2)) ∧
      (seifertMatrixArf S = ⊤ ↔
        ∃ k, Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) (x k) = 1) := by
  classical
  suffices h : ∃ x : Fin (q + 1) → Fin r → ZMod 2,
      (∀ (k : Fin (q + 1)) (y : Fin r → ZMod 2),
        ∑ i, ∑ j, x k i * ((S i j : ZMod 2) + (S j i : ZMod 2)) * y j = 0) ∧
      (∀ z : Fin r → ZMod 2,
        (∀ y : Fin r → ZMod 2,
          ∑ i, ∑ j, z i * ((S i j : ZMod 2) + (S j i : ZMod 2)) * y j = 0) →
        z ∈ Submodule.span (ZMod 2) (Set.range x)) ∧
      ∀ k : Fin (q + 1), Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) (x k) =
        ((∑ j, L.linkingNumber k j : ℤ) : ZMod 2) by
    obtain ⟨x, hrad, hspan, hval⟩ := h
    refine ⟨x, hrad, hspan, hval, ?_⟩
    rw [hS.seifertMatrixArf_eq_top_iff_exists_odd_linkingNumber (Nat.succ_pos q)]
    exact exists_congr fun k => by rw [hval k, ZMod.intCast_eq_one_iff_odd]
  obtain ⟨x, g₀, P, σ, hσ, hrad, hP, ⟨bb, hbb⟩, hev⟩ := hS.exists_boundary_coordinates
  have h2 : ∀ c : ZMod 2, -c = c := by decide
  -- the pairing `uᵀ (S + Sᵀ) v` modulo `2` is the reduction of `vᵀ (S - Sᵀ) u`
  have hpair : ∀ u v : Fin r → ℤ,
      ∑ i, ∑ j, (u i : ZMod 2) * ((S i j : ZMod 2) + (S j i : ZMod 2)) * (v j : ZMod 2) =
        ((v ⬝ᵥ (S - S.transpose).mulVec u : ℤ) : ZMod 2) := by
    intro u v
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.transpose_apply,
      Finset.mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_sub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [sub_eq_add_neg, h2]
    ring
  have hlift : ∀ y : Fin r → ZMod 2, ∃ y' : Fin r → ℤ, y = fun j => (y' j : ZMod 2) :=
    fun y => ⟨fun j => ((y j).val : ℤ), funext fun j => by simp⟩
  refine ⟨fun k i => (x k i : ZMod 2), fun k y => ?_, fun z hz => ?_, fun k => ?_⟩
  · -- the classes of the components lie in the radical
    obtain ⟨y', rfl⟩ := hlift y
    rw [hpair, hrad k]
    simp
  · -- a vector of the radical has even coefficients on the vectors `P s`
    obtain ⟨z', rfl⟩ := hlift z
    set c := bb.repr z' with hc
    have hz' : z' = ∑ s, c (Sum.inl s) • P s + ∑ k, c (Sum.inr k) • x k.castSucc := by
      conv_lhs => rw [← bb.sum_repr z']
      rw [Fintype.sum_sum_type]
      simp only [hbb, Sum.elim_inl, Sum.elim_inr, ← hc]
    have key : ∀ s', ((∑ s, c (Sum.inl s) *
        (Matrix.fromBlocks 0 (Matrix.diagonal σ) (-Matrix.diagonal σ) 0 :
          Matrix (Fin g₀ ⊕ Fin g₀) (Fin g₀ ⊕ Fin g₀) ℤ) s' s : ℤ) : ZMod 2) = 0 := by
      intro s'
      have h1 := hz (fun j => (P s' j : ZMod 2))
      rw [hpair z' (P s')] at h1
      rw [← h1]
      congr 1
      conv_rhs => rw [hz']
      rw [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_sum, Matrix.mulVec_sum,
        dotProduct_sum, dotProduct_sum]
      simp only [Matrix.mulVec_smul, dotProduct_smul, hP, hrad, smul_eq_mul, dotProduct_zero,
        mul_zero, Finset.sum_const_zero, add_zero]
    have hσ2 : ∀ k, (σ k : ZMod 2) = 1 := by
      intro k
      rcases hσ k with h | h <;> rw [h] <;> decide
    have hceven : ∀ s, (c (Sum.inl s) : ZMod 2) = 0 := by
      rintro (k | k)
      · have h1 := key (Sum.inr k)
        rw [Fintype.sum_sum_type] at h1
        simpa [Matrix.diagonal_apply, hσ2, h2] using h1
      · have h1 := key (Sum.inl k)
        rw [Fintype.sum_sum_type] at h1
        simpa [Matrix.diagonal_apply, hσ2] using h1
    have hzsum : (fun j => (z' j : ZMod 2)) =
        ∑ k : Fin q, (c (Sum.inr k) : ZMod 2) • fun i => (x k.castSucc i : ZMod 2) := by
      funext j
      conv_lhs => rw [hz']
      simp [hceven]
    rw [hzsum]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k.castSucc, rfl⟩)
  · -- the value on the class of a component
    rw [seifertForm_apply]
    have h1 : ∑ i, ∑ j, (x k i : ZMod 2) * (S i j : ZMod 2) * (x k j : ZMod 2) =
        ((x k ⬝ᵥ S.mulVec (x k) : ℤ) : ZMod 2) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1]
    have h3 : ((x k ⬝ᵥ S.mulVec (x k) + ∑ j, L.linkingNumber k j : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (even_iff_two_dvd.1 (hev k))
    rw [Int.cast_add] at h3
    rw [eq_neg_of_add_eq_zero_left h3, h2]

/-- **The form of a Seifert surface is proper exactly when the link is proper.**  Let `S` be a
Seifert matrix of a link of `ℝ³` with at least one component.  The value read off `S` is an
element of `ZMod 2` if and only if every component of the link has an even sum of linking
numbers with the other components. -/
theorem seifertMatrixArf_ne_top_iff_forall_even_linkingNumber {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) :
    seifertMatrixArf S ≠ ⊤ ↔ ∀ i, Even (∑ j, L.linkingNumber i j) := by
  rw [Ne, hS.seifertMatrixArf_eq_top_iff_exists_odd_linkingNumber hn, not_exists]
  exact forall_congr' fun i => Int.not_odd_iff_even

/-- In terms of the radical: for a Seifert matrix `S` of a link with at least one component, some
vector `x` modulo `2` is orthogonal to every vector for `S + Sᵀ`, the matrix of the intersection
form, and has `xᵀ S x` odd, if and only if some component of the link has an odd sum of linking
numbers with the other components. -/
theorem seifertMatrixArf_eq_top_iff_exists_odd_linkingNumber {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) :
    (seifertMatrixArf S = ⊤ ↔ ∃ i, Odd (∑ j, L.linkingNumber i j)) ∧
      ((∃ x : Fin r → ZMod 2,
        (∀ y : Fin r → ZMod 2,
          ∑ i, ∑ j, x i * ((S i j : ZMod 2) + (S j i : ZMod 2)) * y j = 0) ∧
        ∑ i, ∑ j, x i * (S i j : ZMod 2) * x j = 1) ↔ ∃ i, Odd (∑ j, L.linkingNumber i j)) := by
  refine ⟨hS.seifertMatrixArf_eq_top_iff_exists_odd_linkingNumber hn, ?_⟩
  rw [← seifertMatrixArf_eq_top_iff]
  exact hS.seifertMatrixArf_eq_top_iff_exists_odd_linkingNumber hn

/-- **The value `⊤` is the Arf invariant of the links that are not proper.**  For a link of `ℝ³`
with at least one component, `⊤` is an Arf invariant exactly when some component has an odd sum
of linking numbers with the other components. -/
theorem isArfInvariant_top_iff_exists_odd_linkingNumber {n : ℕ} (hn : 0 < n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    IsArfInvariant L ⊤ ↔ ∃ i, Odd (∑ j, L.linkingNumber i j) := by
  constructor
  · rintro ⟨r, S, hS, h⟩
    exact (hS.seifertMatrixArf_eq_top_iff_exists_odd_linkingNumber hn).1 h
  · intro h
    obtain ⟨r, S, hS⟩ := IsSeifertMatrix.exists_of_link hn L
    exact ⟨r, S, hS, (hS.seifertMatrixArf_eq_top_iff_exists_odd_linkingNumber hn).2 h⟩

/-- **A link has an Arf invariant in `ZMod 2` exactly when it is proper.**  For a link of `ℝ³`
with at least one component, some element of `ZMod 2` is an Arf invariant if and only if every
component has an even sum of linking numbers with the other components. -/
theorem exists_isArfInvariant_coe_iff_forall_even_linkingNumber {n : ℕ} (hn : 0 < n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (∃ e : ZMod 2, IsArfInvariant L (e : WithTop (ZMod 2))) ↔
      ∀ i, Even (∑ j, L.linkingNumber i j) := by
  obtain ⟨r, S, hS⟩ := IsSeifertMatrix.exists_of_link hn L
  rw [← seifertMatrixArf_ne_top_iff_forall_even_linkingNumber hn hS]
  constructor
  · rintro ⟨e, he⟩ htop
    rw [← (isArfInvariant_iff_of_isSeifertMatrix_of_pos hn hS _).1 he] at htop
    exact WithTop.coe_ne_top htop
  · intro h
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.1 h
    exact ⟨e, (isArfInvariant_iff_of_isSeifertMatrix_of_pos hn hS _).2 he⟩

/-- **A proper link has exactly one Arf invariant, an element of `ZMod 2`.** -/
theorem existsUnique_isArfInvariant_coe_of_forall_even_linkingNumber {n : ℕ} (hn : 0 < n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ∀ i, Even (∑ j, L.linkingNumber i j)) :
    ∃! e : ZMod 2, IsArfInvariant L (e : WithTop (ZMod 2)) := by
  obtain ⟨e, he⟩ := (exists_isArfInvariant_coe_iff_forall_even_linkingNumber hn L).2 h
  exact ⟨e, he, fun e' he' => WithTop.coe_injective (isArfInvariant_unique_of_pos hn he' he)⟩

/-- A link that is not proper has no Arf invariant but `⊤`. -/
theorem isArfInvariant_iff_eq_top_of_odd_linkingNumber {n : ℕ} (hn : 0 < n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i : Fin n}
    (h : Odd (∑ j, L.linkingNumber i j)) (a : WithTop (ZMod 2)) :
    IsArfInvariant L a ↔ a = ⊤ := by
  have htop := (isArfInvariant_top_iff_exists_odd_linkingNumber hn L).2 ⟨i, h⟩
  exact ⟨fun ha => isArfInvariant_unique_of_pos hn ha htop, fun ha => ha ▸ htop⟩

/-- For a link of two components the value is `⊤` exactly when the linking number of the two
components is odd. -/
theorem isArfInvariant_top_iff_odd_linkingNumber
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) :
    IsArfInvariant L ⊤ ↔ Odd (L.linkingNumber 0 1) := by
  rw [isArfInvariant_top_iff_exists_odd_linkingNumber two_pos]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · simpa [Fin.sum_univ_two] using hi
    · rw [L.linkingNumber_symm]
      simpa [Fin.sum_univ_two] using hi
  · intro h
    exact ⟨0, by simpa [Fin.sum_univ_two] using h⟩

/-- A link of two components has an Arf invariant in `ZMod 2` exactly when the linking number of
the two components is even. -/
theorem exists_isArfInvariant_coe_iff_even_linkingNumber
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) :
    (∃ e : ZMod 2, IsArfInvariant L (e : WithTop (ZMod 2))) ↔ Even (L.linkingNumber 0 1) := by
  rw [exists_isArfInvariant_coe_iff_forall_even_linkingNumber two_pos]
  constructor
  · intro h
    simpa [Fin.sum_univ_two] using h 0
  · intro h i
    fin_cases i
    · simpa [Fin.sum_univ_two] using h
    · rw [L.linkingNumber_symm] at h
      simpa [Fin.sum_univ_two] using h

/-- A knot is a proper link: the condition on the linking numbers is empty, in accordance with
`isArfInvariant_ne_top`. -/
theorem not_isArfInvariant_top_of_knot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsArfInvariant K ⊤ := by
  rw [isArfInvariant_top_iff_exists_odd_linkingNumber one_pos]
  rintro ⟨i, hi⟩
  rw [Fin.sum_univ_one, Subsingleton.elim i 0, Link.linkingNumber_self] at hi
  exact Int.not_odd_zero hi

end ArfSanity

end Knot
