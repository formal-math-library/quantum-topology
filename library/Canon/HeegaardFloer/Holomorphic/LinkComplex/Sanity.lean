/-
Tests for the link Floer complex.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.HeegaardFloer.Holomorphic.LinkComplex.Sanity.Witnesses
import Canon.Lemmas.HeegaardFloer.MaslovNormalisation

/-!
# Tests for the link Floer complex

* Algebra.  The Maslov pieces and the Alexander levels of a free module over `F₂[U_1, …, U_l]`
  are described by the monomials of an element; the pieces decompose the module, every variable
  lowers the Maslov grading by two, and the variable `U_i` lowers the Alexander level of its
  component by one and no more: the `i`-th level when every component has one variable, the
  one level for a knot.  With the zero differential they form a filtered complex in the sense
  used for the grid complex, and the Maslov pieces and the Alexander filtration of the grid
  complex are instances.  The difference of the Maslov gradings along a class of disks is `1`
  for a class of index one that avoids the basepoints, `-1` when it crosses one basepoint once,
  and in general it is the one for which the term `U^k · y` that the class contributes lies in
  grading `M(x) - μ`.  The difference of the Alexander gradings of a component sums over the
  pairs of basepoints on it, and the symmetry of the Alexander multi-grading is `s ↦ -s` with
  one pair on every component and `s ↦ -s - (l - 1)` for a knot with `l` pairs.
* Homology in one bidegree.  For a generator of grading `1` with boundary the generator of
  grading `0` the homology vanishes; for the map the other way the target is a cycle that is
  not a boundary.  The quotient is the one used for the grid homology.
* The gradings.  For a Maslov grading and an Alexander multi-grading of a Heegaard Floer
  complex, the differential `∂⁻` lowers the Maslov grading by one, and the differential of the
  hat complex lowers the Maslov grading by one and keeps the Alexander multi-grading.  Along a
  class of disks the Alexander grading changes by `n_{z_i} - n_{w_i}` on the component `i` when
  every component has one pair of basepoints, and by `∑ᵢ n_{z_i} - ∑ᵢ n_{w_i}` for a knot.
  With finitely many generators and finitely many exponents of a non-zero count, the
  coefficient of `U^k · y` in `∂⁻ x` is the count of the disks of the classes whose only Maslov
  index is one and whose only multiplicity at `w_i` is `k_i`, and, when the index and the
  multiplicities of a class do not depend on the representative, setting every `U_i` to zero
  gives the differential that counts the disks missing every `w_i`.  A count of disks depends
  on the counted property only through the classes of Maslov index one, and a class enters one
  monomial of `∂⁻` at most.
* The two normalisations of the Maslov grading.  For a diagram whose complex with every `U_i` set to
  zero has the homology of a torus up to a shift, as it has for the three-sphere, the clause on the
  top class of the homology of `CF⁻` says the same as the normalisation by the torus.
* The powers of `V`.  With no factor there is one vector, in the bidegree `(0, 0)`.  With one
  component `⊗^N V` has dimension `N choose k` in the bidegree `(-k, -k)` and is zero where the
  two gradings differ, and among several components the one factor `V_j` has dimension one in
  the bidegrees `(0, 0)` and `(-1, -e_j)` and is zero elsewhere: it shifts the `j`-th Alexander
  grading only.  The graded tensor product with these powers is the one that gives the tilde
  grid homology from the hat one.
* The unknot.  For the diagram of genus zero the symmetric product is a point: there is one
  generator, every class of disks has Maslov index zero and multiplicity zero, both
  differentials vanish, and the gradings are exactly the zero functions.  The hat homology has
  dimension one in the bidegree `(0, 0)` and is zero elsewhere, so its graded tensor product
  with `⊗^N V` has dimension `N choose k` in the bidegree `(-k, -k)`, as the tilde grid homology
  of a grid diagram of the unknot of grid number `N + 1`.
* Disks in the plane.  The plane is its own first symmetric product.  For the real and the
  imaginary axis there is one generator, every class of disks has Maslov index zero, both
  differentials vanish, and without basepoints the Maslov grading is exactly the zero function.
  For the unit circle and the imaginary axis there are two generators, `-i` and `i`, and two
  bigons from `-i` to `i`: the one on the side of `1`, of Maslov index one and multiplicity one
  at the points inside it, and the one on the side of `-1` run backwards, of Maslov index minus
  one and multiplicity minus one inside.  A class has at most one Maslov index, so the two
  bigons lie in different classes.  With `w` in the first and `z` in the second, both
  bigons give `M(-i) - M(i) = -1` and `A(-i) - A(i) = -1`; with no basepoint inside the circle
  they disagree and there is no grading.  With two pairs of basepoints on the one component, as
  in a diagram of the unknot with an extra pair, the two generators differ by the bidegree
  `(-1, -1)`.
* A holomorphic disk is counted.  For the real axis and the unit circle without the point `-i`,
  with the standard complex structure, there are two generators, `-1` and `1`.  Every
  holomorphic disk from `-1` to `1` is a translate of the map of the disk onto the upper half
  disk, there is no holomorphic disk from `1` to `-1`, and the disks from a generator to itself
  have Maslov index zero.  The multiplicity of a class at a point off the curves is the number
  of turns of the boundary around the point: in the region between the curves it is `1`, `-1`
  or `0` for the classes from `-1` to `1`, from `1` to `-1` or from a generator to itself, and
  elsewhere it is `0`.  So `∂⁻` sends `-1` to `U_1^{k_1} ⋯ U_l^{k_l}` times `1`, with `k_i` the
  multiplicity of the bigon at `w_i`, and `1` to `0`; the hat differential sends `-1` to `1`
  when the basepoints avoid the bigon, and vanishes when one of them lies in it.  When the
  basepoints avoid the bigon and the generator `-1` lies one Maslov grading above the generator
  `1`, in the same Alexander multi-grading, the hat homology vanishes in every bidegree: the
  two generators cancel.  When no `w_i`
  lies in the bigon the homology of `CF⁻` vanishes, and there is no grading in the normalised
  sense.  With two basepoints, `∂⁻` sends `-1` to `U_1` times `1` when only the first lies in
  the bigon, and to `U_1 U_2` times `1` when both do.  With one pair of basepoints, `w` in the
  bigon and `z` off it, `∂⁻` sends `-1` to `U` times `1`, the generator `1` is a cycle that is
  not a boundary, and the gradings are determined: the generator `1` has bidegree `(0, 1/2)`
  and the generator `-1` has bidegree `(-1, -1/2)`.  The hat differential vanishes, so the hat
  homology has dimension one in each of these two bidegrees and is zero elsewhere.  With two pairs of basepoints on the one
  component of a knot, `w_1` in the bigon and the other three off it, the gradings are
  determined again: the bidegrees are `(0, 0)` and `(-1, -1)`, symmetric about `-1/2`, the
  centre of `s ↦ -s - (2 - 1)`, and the hat homology has the dimensions of one copy of `V`.
* Corners with different angles.  The line of imaginary part `1 / 2` meets the unit circle at
  the angles `π / 3` and `2π / 3`.  Every class of disks from the left crossing to the right
  one has Maslov index one, of which the two boundary arcs give two thirds and the corners one
  third; in the other direction the index is minus one.
* A counted disk with unequal corners.  A diffeomorphism of the plane that preserves the
  orientation carries the real axis to this line, the punctured circle to itself and the points
  `-1`, `1` to the corners of the cap.  For the almost complex structure that it makes of the
  standard one, the holomorphic disks, the classes of disks and their multiplicities are those
  of the bigon, and the Maslov indices of the classes of the cap, computed from its own curves
  with the corner term, agree with those of the bigon.  So the complex of the cap is that of
  the bigon with the basepoints carried back: `∂⁻` sends the left corner to `U` times the right
  corner when the basepoint `w` lies in the cap, and the right corner to `0`; with `z` off the
  cap the gradings are determined, `(0, 1/2)` at the right corner and `(-1, -1/2)` at the left
  one, and the hat homology has dimension one in each of these two bidegrees;
  with the basepoints off the cap the two corners cancel in the hat complex, and without
  basepoints there is no grading.
* A symmetric square.  In `ℂ²`, the symmetric square of the plane by the sum and the product of
  a pair, the tori of two horizontal lines and of a vertical line and the punctured circle meet
  in two points, at which the curves of the two families are matched crosswise.  Every class of
  disks from the one to the other has Maslov index one, there is such a class, in the other
  direction the index is minus one, and from a point to itself it is zero.
* A disk through the diagonal.  In the same symmetric square, for the lines `Im w = 0` and
  `Im w = 1 / 2` and for the vertical diameter of the open unit disk and the punctured circle,
  the point `i / 2` lies inside the bigon between the first line and the circle.  There is a
  Whitney disk from `{-1, i / 2}` to `{1, i / 2}` that passes through the point `{i / 2, i / 2}`
  of the diagonal, and every class of disks between them has Maslov index three, the index one
  of the bigon plus two for the diagonal; in the other direction the index is minus three.
* A rectangle of a grid.  In the same symmetric square, the tori of the horizontal lines
  `Im w = 0`, `Im w = 1` and of the vertical lines `Re w = 0`, `Re w = 1` meet in the two pairs
  of opposite corners of the unit square.  A disk from `{0, 1 + i}` to `{1, i}` has the square
  as its domain, its two points running along opposite sides.  Every class of such disks has
  Maslov index one, there is such a class, in the other direction the index is minus one, and
  from a pair of corners to itself it is zero.  Along the boundary of these disks the
  difference of the two points turns, which the tangent vectors of the lines do not see.
* Two corner angles in the symmetric square.  For the line `Im w = 1 / 2` of the cap and the line
  `Im w = 2`, and for the line `Re w = 2` and the punctured circle, the corner angle at the pair
  of a corner of the cap and the point `2 + 2i` is the angle of the cap there plus a right
  angle: `5π / 6` on the left and `7π / 6` on the right.  Every class of disks from the left
  pair to the right one has Maslov index one, in whichever order the two lines are listed, so
  that both terms of the sum over the two points of a pair are needed.
* Two caps at once.  For the lines `Im w = 1 / 2`, `Im w = 11 / 2` and for the punctured unit
  circle and its translate by `10 + 5i`, the two tori meet in the four pairs of a corner of the
  first cap and a corner of the second, with the corner angles `2π / 3`, `π` and `4π / 3`.
  Every class of disks from the pair of the left corners to the pair of the right corners has
  Maslov index two, there is such a class, and in the other direction the index is minus two;
  a class that moves one of the two points only has Maslov index one.
* The relative Maslov grading.  Without basepoints the Maslov gradings of two generators differ
  by the Maslov index of every class of disks that joins them.  So the left corner of the cap
  lies one grading above the right corner; in the symmetric square the pair `{-1, 2 + 2i}` lies
  one grading above `{1, 2 + 2i}`, the pair `{-1, i / 2}` three gradings above `{1, i / 2}`,
  the corners `{0, 1 + i}` of the unit square one grading above `{1, i}`, the pair of the left
  corner of the cap and `2 + 2i` one grading above that of the right corner, in either order of
  the lines, and the left corners of two caps two gradings above the right corners.
* A disk has at most one Maslov index.  For a symmetric product and two families of pairwise
  disjoint curves that have tangent lines and cross transversally, the Maslov index of a disk
  does not depend on the trivialisation of the tangent bundle, on the tuples of points and the
  tangent vectors over the boundary, on the lifts of the angles or on the tangent vectors at the
  corners; the horizontal and the vertical lines of a grid are such families.
* A class has at most one multiplicity.  In a symmetric product of the plane, the multiplicity
  of a class of disks at a point off the curves does not depend on the transverse
  representative: it is the number of turns, along the boundary of a representative, of the
  product of the differences of its points and the point, which does not change along a
  homotopy of Whitney disks.  The grid of the rectangle is an instance.
* A class is counted once.  The differential `∂⁻` counts a class only when one is its only
  Maslov index and its multiplicities at the `w_i` do not depend on the representative, so a
  class enters one monomial at most.  In a symmetric product of the plane with the basepoints
  off the curves this is no condition on the multiplicities, and when a class of Maslov index
  one has no other Maslov index the coefficient of `U^k · y` in `∂⁻ x` is the count of the
  disks of the classes of Maslov index one with multiplicity `k_i` at `w_i`, as in the sources;
  setting every `U_i` to zero then gives the hat differential for the basepoints `w`.  With the
  whole plane in place of both curves every disk has every integer as a Maslov index, no class
  is counted, and `∂⁻` vanishes.
* The symmetric product itself.  A model of the zero-fold symmetric product that is a one-point
  space behaves as the model `ℂ^0` of the unknot: the gradings are exactly the zero functions,
  and the hat homology has the same dimensions, as has its tensor product with copies of `V`.
  The zero-fold
  symmetric product of a Riemann surface is such a space.  So for a diagram of genus zero on any
  Riemann surface, with the notions taken in the symmetric product itself, there is one
  generator, every class of disks has Maslov index zero and no other, `∂⁻` vanishes, the
  gradings are exactly the zero functions, the hat homology is one-dimensional in the bidegree
  `(0, 0)`, and its tensor product with `⊗^N V` has dimension `N choose k` in `(-k, -k)`.
* The symmetric products of the plane.  The quotient map is a diffeomorphism from the plane to
  its first symmetric product, and the sum and the product of a pair give a diffeomorphism from
  `ℂ²` to the symmetric square of the plane.  A diffeomorphism over the quotient maps carries
  the classes of Whitney disks to the classes of Whitney disks and keeps the Maslov index.  So
  the values found in the two models are the Maslov indices in the symmetric products
  themselves.  In the first symmetric product: zero between the two axes, where `∂⁻` vanishes;
  one for the bigon, minus one backwards and zero from a point to itself; one and minus one for
  two classes with the same ends between the circle and the imaginary axis; one for the cap.
  In the symmetric square: one for the pairs matched crosswise, three for the disk through the
  diagonal, one for the rectangle of the grid and minus one backwards, two for the two caps.
  A holomorphic diffeomorphism also carries the disks that are holomorphic for the complex
  structure to such disks, orbit by orbit, so the two differentials, the gradings and the hat
  homology correspond.  So, in the first symmetric product of the plane itself with its complex
  structure, for the real axis and the punctured circle: with one basepoint `w` in the bigon,
  `∂⁻` sends `{-1}` to `U` times `{1}` and `{1}` to `0`; with `z` off the bigon the gradings are
  determined, `{1}` in bidegree `(0, 1/2)` and `{-1}` in `(-1, -1/2)`, and the hat homology
  has dimension one in each of the two; without basepoints there is no grading.
* The Riemann sphere, a closed diagram.  The real line with `∞` and the unit circle meet at `-1`
  and `1` and bound four bigons, the classes of Maslov index one with a holomorphic disk.  With
  `w_1`, `w_2` in the two bigons from `-1` to `1`, `∂⁻` sends `-1` to `U_1 + U_2` times `1`, a sum
  of two classes, and `1` to `0`, two classes cancelling modulo two.  With `z_1`, `z_2` in the
  other bigons this is a diagram of the unknot with two pairs of basepoints: the gradings are
  `(0, 0)` at `1` and `(-1, -1)` at `-1`, as (6) and (8) of the source ask, and the hat homology
  is that of the unknot tensored with one copy of `V`.  With `z_i` beside `w_i` it is a diagram
  of the two-component unlink, and both Alexander gradings vanish.
* The torus, the diagram of genus one.  A meridian and a longitude cross once, every class has
  Maslov index zero and multiplicity zero off the circles, `∂⁻` vanishes, and the gradings of
  the one generator are zero: the complex of one pair of basepoints is the filtered complex
  `F₂[U]` of the unknot, with `U^n` in grading `-2n` and level `-n`, and the hat homology is
  one-dimensional in bidegree `(0, 0)`.
* Positivity.  For structures that are the complex structure at the tuples through a point, a
  multiplicity of a holomorphic disk there is not negative.  On the sphere a class with a
  holomorphic disk has no negative multiplicity, and only finitely many classes of index one
  have disks.

The curves of the examples, their generators and the facts about single classes of disks stand in
`Canon.HeegaardFloer.Holomorphic.LinkComplex.Sanity.Witnesses`.
-/

namespace HeegaardFloer

namespace LinkComplexSanity

open scoped Manifold ContDiff

/-! ### Maslov pieces and Alexander levels of a free module -/

section Algebra

variable {G : Type*} {l : ℕ} (M : G → ℤ) {ι : Type*} [DecidableEq ι] (comp : Fin l → ι)
  (A : G → ι → ℚ)

/-- The element `U^m · x` has Maslov grading `M(x) - 2 (m_1 + ⋯ + m_l)` and no other. -/
theorem single_monomial_mem_maslovPiece_iff (e : ℤ) (x : G) (m : Fin l →₀ ℕ) :
    (Finsupp.single x (MvPolynomial.monomial m 1) : G →₀ MvPolynomial (Fin l) (ZMod 2)) ∈
      maslovPiece M e ↔ M x - 2 * ∑ i, (m i : ℤ) = e := by
  classical
  rw [mem_maslovPiece_iff]
  constructor
  · intro h
    refine h x m ?_
    rw [Finsupp.single_eq_same, MvPolynomial.support_monomial, if_neg one_ne_zero]
    exact Finset.mem_singleton_self m
  · intro h x' m' hm'
    obtain ⟨rfl, rfl⟩ := mem_support_single_monomial hm'
    exact h

/-- With one variable on every component, the element `U^m · x` lies in the level `s` exactly
when `A_i(x) - m_i ≤ s_i` for all `i`: the variable `U_i` lowers the `i`-th level. -/
theorem single_monomial_mem_alexanderLevel_id_iff (A : G → Fin l → ℚ) (s : Fin l → ℚ) (x : G)
    (m : Fin l →₀ ℕ) :
    (Finsupp.single x (MvPolynomial.monomial m 1) : G →₀ MvPolynomial (Fin l) (ZMod 2)) ∈
      alexanderLevel id A s ↔ ∀ i, A x i - (m i : ℚ) ≤ s i := by
  rw [single_monomial_mem_alexanderLevel_iff]
  simp [Finset.filter_eq']

/-- For a knot, where all variables belong to the one component, the element `U^m · x` lies in
the level `s` exactly when `A(x) - (m_1 + ⋯ + m_l) ≤ s`: every variable lowers the level by
one. -/
theorem single_monomial_mem_alexanderLevel_knot_iff (A : G → Unit → ℚ) (s : Unit → ℚ) (x : G)
    (m : Fin l →₀ ℕ) :
    (Finsupp.single x (MvPolynomial.monomial m 1) : G →₀ MvPolynomial (Fin l) (ZMod 2)) ∈
      alexanderLevel (fun _ => ()) A s ↔ A x () - ∑ i, (m i : ℚ) ≤ s () := by
  rw [single_monomial_mem_alexanderLevel_iff]
  constructor
  · intro h
    simpa using h ()
  · rintro h ⟨⟩
    simpa using h

/-- A generator `x` lies in Maslov grading `M(x)`. -/
theorem single_one_mem_maslovPiece (x : G) :
    (Finsupp.single x 1 : G →₀ MvPolynomial (Fin l) (ZMod 2)) ∈ maslovPiece M (M x) := by
  have := (single_monomial_mem_maslovPiece_iff (l := l) M (M x) x 0).mpr (by simp)
  simpa using this

/-- A generator `x` lies in the level `s` exactly when `A(x) ≤ s`. -/
theorem single_one_mem_alexanderLevel_iff (s : ι → ℚ) (x : G) :
    (Finsupp.single x 1 : G →₀ MvPolynomial (Fin l) (ZMod 2)) ∈ alexanderLevel comp A s ↔
      A x ≤ s := by
  have := single_monomial_mem_alexanderLevel_iff comp A s x 0
  simpa [Pi.le_def] using this

/-- Every variable lowers the Maslov grading by two. -/
theorem X_smul_mem_maslovPiece (i : Fin l) (e : ℤ) (c : G →₀ MvPolynomial (Fin l) (ZMod 2))
    (h : c ∈ maslovPiece M e) :
    (MvPolynomial.X i : MvPolynomial (Fin l) (ZMod 2)) • c ∈ maslovPiece M (e - 2) := by
  classical
  rw [mem_maslovPiece_iff] at h ⊢
  intro x m hm
  rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.support_X_mul] at hm
  obtain ⟨m', hm', rfl⟩ := Finset.mem_map.mp hm
  have := h x m' hm'
  simp only [addLeftEmbedding_apply, Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  have h1 : ∑ j, ((Finsupp.single i 1 : Fin l →₀ ℕ) j : ℤ) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Finsupp.single_eq_of_ne hj]
    · simp
  rw [h1]
  linarith

/-- The variable `U_i` does not lower the level by more than one: `U_i · x` is not in the level
`A(x) - 2 e_j` for the component `j` of `U_i`. -/
theorem X_smul_single_notMem_alexanderLevel (i : Fin l) (x : G) :
    (MvPolynomial.X i : MvPolynomial (Fin l) (ZMod 2)) •
      (Finsupp.single x 1 : G →₀ MvPolynomial (Fin l) (ZMod 2)) ∉
        alexanderLevel comp A (A x - Pi.single (comp i) 2) := by
  classical
  have h : (MvPolynomial.X i : MvPolynomial (Fin l) (ZMod 2)) •
      (Finsupp.single x 1 : G →₀ MvPolynomial (Fin l) (ZMod 2)) =
        Finsupp.single x (MvPolynomial.monomial (Finsupp.single i 1) 1) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  rw [h, single_monomial_mem_alexanderLevel_iff]
  intro hle
  have := hle (comp i)
  rw [sum_filter_single, if_pos rfl, Pi.sub_apply, Pi.single_eq_same] at this
  linarith

/-- Distinct Maslov pieces meet only in zero. -/
theorem maslovPiece_inf_eq_bot {e e' : ℤ} (h : e ≠ e') :
    (maslovPiece M e ⊓ maslovPiece M e' :
      AddSubgroup (G →₀ MvPolynomial (Fin l) (ZMod 2))) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro c hc
  obtain ⟨hc, hc'⟩ := AddSubgroup.mem_inf.mp hc
  rw [mem_maslovPiece_iff] at hc hc'
  rw [AddSubgroup.mem_bot]
  by_contra hne
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hne
  rw [Finsupp.zero_apply] at hx
  obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hx)
  exact h ((hc x m hm).symm.trans (hc' x m hm))

/-- The free module is the direct sum of its Maslov pieces. -/
theorem maslovPiece_isInternal :
    DirectSum.IsInternal (fun e : ℤ => (maslovPiece M e :
      AddSubgroup (G →₀ MvPolynomial (Fin l) (ZMod 2)))) := by
  classical
  rw [GradedModule.isInternal_addSubgroup_iff]
  constructor
  · intro e
    rw [disjoint_iff, eq_bot_iff]
    intro c hc
    obtain ⟨hc, hc'⟩ := AddSubgroup.mem_inf.mp hc
    rw [AddSubgroup.mem_bot]
    rw [mem_maslovPiece_iff] at hc
    have key : ∀ c' ∈ (⨆ (e' : ℤ) (_ : e' ≠ e), (maslovPiece M e' :
        AddSubgroup (G →₀ MvPolynomial (Fin l) (ZMod 2)))),
        ∀ x, ∀ m ∈ (c' x).support, M x - 2 * ∑ i, (m i : ℤ) ≠ e := by
      intro c' hc'
      refine AddSubgroup.iSup_induction (C := fun c' => ∀ x, ∀ m ∈ (c' x).support,
        M x - 2 * ∑ i, (m i : ℤ) ≠ e) _ hc' ?_ ?_ ?_
      · intro e' c'' h
        by_cases he : e' = e
        · simp only [he, ne_eq, not_true_eq_false, iSup_false, AddSubgroup.mem_bot] at h
          subst h
          intro x m hm
          simp at hm
        · simp only [ne_eq, he, not_false_eq_true, iSup_pos] at h
          rw [mem_maslovPiece_iff] at h
          intro x m hm
          rw [h x m hm]
          exact he
      · intro x m hm
        simp at hm
      · intro c₁ c₂ h₁ h₂ x m hm
        rw [Finsupp.add_apply] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
        · exact h₁ x m h
        · exact h₂ x m h
    by_contra hne
    obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hne
    rw [Finsupp.zero_apply] at hx
    obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hx)
    exact key c hc' x m hm (hc x m hm)
  · rw [eq_top_iff]
    intro c _
    rw [eq_sum_monomials c]
    refine AddSubgroup.sum_mem _ fun x _ => AddSubgroup.sum_mem _ fun m _ => ?_
    exact AddSubgroup.mem_iSup_of_mem (M x - 2 * ∑ i, (m i : ℤ))
      ((single_monomial_mem_maslovPiece_iff M _ x m).mpr rfl)

/-- With the zero differential, the Maslov pieces and the Alexander levels make the free module
on finitely many generators a filtered complex over `F₂[U_1, …, U_l]` in the sense used for the
grid complex: the variable `U_i` has Maslov grading `-2` and lowers the level of its component
by one. -/
theorem isFilteredComplex_zero [Finite G] :
    Grid.IsFilteredComplex (k := ZMod 2) (fun i : Fin l => Pi.single (comp i) (1 : ℚ))
      (maslovPiece M) (alexanderLevel comp A)
      (0 : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)] _) := by
  classical
  refine ⟨?_, maslovPiece_isInternal M, ?_, X_smul_mem_maslovPiece M, ?_,
    X_smul_mem_alexanderLevel comp A, exists_alexanderLevel_eq_top comp A, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : j = comp i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · intro a e c hc
    rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl
    · simp
    · simpa using hc
  · exact fun s t h => alexanderLevel_mono comp A h
  · intro s c hc
    rw [eq_sum_monomials c]
    rw [Submodule.mem_toAddSubgroup, mem_alexanderLevel_iff] at hc
    refine AddSubgroup.sum_mem _ fun x _ => AddSubgroup.sum_mem _ fun m hm => ?_
    refine AddSubgroup.mem_iSup_of_mem (M x - 2 * ∑ i, (m i : ℤ)) ⟨?_, ?_⟩
    · exact (single_monomial_mem_alexanderLevel_iff comp A s x m).mpr (hc x m hm)
    · exact (single_monomial_mem_maslovPiece_iff M _ x m).mpr rfl
  · intro s c _
    simp
  · intro e c _
    simp
  · simp

/-- The Maslov pieces of the grid complex over the field with two elements are the Maslov
pieces of the free module on the grid states for the Maslov function of the grid diagram. -/
theorem grid_maslovPiece_eq {n : ℕ} (D : Grid.Diagram n) (e : ℤ) :
    (D.maslovPiece (ZMod 2) e).toAddSubgroup = maslovPiece D.maslov e := by
  unfold Grid.Diagram.maslovPiece maslovPiece
  apply le_antisymm
  · intro c hc
    rw [Submodule.mem_toAddSubgroup] at hc
    refine Submodule.span_induction (p := fun c _ => c ∈ AddSubgroup.closure _) ?_ ?_ ?_ ?_ hc
    · exact fun c hc => AddSubgroup.subset_closure hc
    · exact AddSubgroup.zero_mem _
    · exact fun c c' _ _ h h' => AddSubgroup.add_mem _ h h'
    · intro a c _ h
      rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl
      · simp
      · simpa using h
  · rw [AddSubgroup.closure_le]
    exact Submodule.subset_span

/-- The Alexander filtration of the grid complex over the field with two elements is the
Alexander filtration of the free module on the grid states for the Alexander function of the
grid diagram, the variable of a column belonging to the component of its `O`. -/
theorem grid_alexanderFiltration_eq {n : ℕ} (D : Grid.Diagram n) (s : D.Component → ℚ) :
    D.alexanderFiltration (ZMod 2) s = alexanderLevel D.comp D.alexander s :=
  rfl

/-- A class of Maslov index one that avoids every basepoint `w_i` joins generators whose Maslov
gradings differ by one. -/
theorem maslovDifference_one_zero : maslovDifference 1 (0 : Fin l → ℤ) = 1 := by
  simp [maslovDifference]

/-- A class of Maslov index one that crosses the basepoint `w_i` once, and no other, goes to a
generator of Maslov grading one higher: the variable `U_i` makes up for it with its grading
`-2`. -/
theorem maslovDifference_one_single (i : Fin l) :
    maslovDifference 1 (Pi.single i 1) = -1 := by
  simp [maslovDifference]

/-- A class of Maslov index two with multiplicity one at the only basepoint, such as the class
of a disk that covers the surface once, joins generators of the same Maslov grading. -/
theorem maslovDifference_two_one : maslovDifference 2 (fun _ : Fin 1 => 1) = 0 := by
  simp [maslovDifference]

/-- The difference of the Maslov gradings is additive: for two classes that are composed, the
Maslov indices and the multiplicities add up. -/
theorem maslovDifference_add (μ μ' : ℤ) (n n' : Fin l → ℤ) :
    maslovDifference (μ + μ') (n + n') = maslovDifference μ n + maslovDifference μ' n' := by
  simp only [maslovDifference, Pi.add_apply, Finset.sum_add_distrib]
  ring

/-- The Maslov gradings of `x` and `y` differ as along a class of Maslov index `μ` with
multiplicities `k` at the basepoints exactly when the element `U^k · y` has Maslov grading
`M(x) - μ`.  For `μ = 1` this is the term that the class contributes to the differential of
`x`, in grading one less than `x`. -/
theorem maslovDifference_eq_iff (μ : ℤ) (x y : G) (k : Fin l →₀ ℕ) :
    M x - M y = maslovDifference μ (fun i => (k i : ℤ)) ↔
      (Finsupp.single y (MvPolynomial.monomial k 1) : G →₀ MvPolynomial (Fin l) (ZMod 2)) ∈
        maslovPiece M (M x - μ) := by
  rw [single_monomial_mem_maslovPiece_iff, maslovDifference]
  constructor <;> intro h <;> linarith

/-- Two pairs of basepoints on the first of two components and one on the second: the first
Alexander grading changes by `n_{z_0} + n_{z_1} - n_{w_0} - n_{w_1}`, the second by
`n_{z_2} - n_{w_2}`. -/
theorem alexanderDifference_two_one (nw nz : Fin 3 → ℤ) :
    alexanderDifference ![(0 : Fin 2), 0, 1] nw nz 0 = nz 0 + nz 1 - nw 0 - nw 1 ∧
      alexanderDifference ![(0 : Fin 2), 0, 1] nw nz 1 = nz 2 - nw 2 := by
  constructor
  · have h : (Finset.univ.filter fun i : Fin 3 => ![(0 : Fin 2), 0, 1] i = 0) = {0, 1} := by
      decide
    rw [alexanderDifference, h, Finset.sum_pair (by decide)]
    ring
  · have h : (Finset.univ.filter fun i : Fin 3 => ![(0 : Fin 2), 0, 1] i = 1) = {2} := by
      decide
    rw [alexanderDifference, h, Finset.sum_singleton]

/-- With one pair of basepoints on every component, the symmetric multi-grading is `-s`. -/
theorem alexanderReflection_id (s : Fin l → ℚ) : alexanderReflection id s = -s := by
  funext j
  simp [alexanderReflection, Finset.filter_eq']

/-- The symmetry is an involution. -/
theorem alexanderReflection_alexanderReflection {r : ℕ} (c : Fin l → Fin r) (s : Fin r → ℚ) :
    alexanderReflection c (alexanderReflection c s) = s := by
  funext j
  simp only [alexanderReflection]
  ring

end Algebra

/-! ### Homology in one bidegree -/

section BigradedHomology

/-- A generator of grading `1` whose boundary is the generator of grading `0`: the homology
vanishes in grading `0`, where the only cycle is a boundary of a chain of grading `1`. -/
theorem subsingleton_bigradedHomology_twoStep_zero :
    Subsingleton (bigradedHomology twoStep (fun x : Fin 2 => (x : ℤ))
      (0 : Fin 2 → Fin 0 → ℚ) 0 0) := by
  unfold bigradedHomology
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  rintro ⟨c, hc⟩ -
  rw [Submodule.mem_comap, Submodule.mem_map]
  refine ⟨Finsupp.single 1 (c 0), ?_, ?_⟩
  · unfold bigradedPiece
    rw [Finsupp.mem_supported]
    intro x hx
    have hx1 : x = 1 := by
      by_contra hne
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at hx
      exact hx rfl
    subst hx1
    exact ⟨by simp, Subsingleton.elim _ _⟩
  · have h0 : c 1 = 0 := by
      have hsupp := (Finsupp.mem_supported _ _).mp (Submodule.mem_inf.mp hc).1
      by_contra hne
      have := hsupp (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne))
      simp at this
    change twoStep (Finsupp.single 1 (c 0)) = c
    ext x
    fin_cases x
    · simp [twoStep]
    · simp [twoStep, h0]

/-- Only the chains of grading `e + 1` give boundaries in grading `e`: for the map sending the
generator of grading `0` to the generator of grading `1`, the generator of grading `1` is a
cycle that is not a boundary of a chain of grading `2`, and the homology in grading `1` is not
zero. -/
theorem nontrivial_bigradedHomology_twoStepUp_one :
    Nontrivial (bigradedHomology twoStepUp (fun x : Fin 2 => (x : ℤ))
      (0 : Fin 2 → Fin 0 → ℚ) 1 0) := by
  have hbot : bigradedPiece (fun x : Fin 2 => (x : ℤ)) (0 : Fin 2 → Fin 0 → ℚ) (1 + 1) 0 = ⊥ := by
    unfold bigradedPiece
    have : {x : Fin 2 | ((x : ℕ) : ℤ) = 1 + 1 ∧ (0 : Fin 2 → Fin 0 → ℚ) x = 0} = ∅ := by
      ext x
      fin_cases x <;> simp
    rw [this, Finsupp.supported_empty]
  have hmem : (Finsupp.single 1 1 : Fin 2 →₀ ZMod 2) ∈
      bigradedPiece (fun x : Fin 2 => (x : ℤ)) (0 : Fin 2 → Fin 0 → ℚ) 1 0 ⊓
        LinearMap.ker twoStepUp := by
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · unfold bigradedPiece
      rw [Finsupp.mem_supported]
      intro x hx
      have hx1 : x = 1 := by
        by_contra hne
        rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at hx
        exact hx rfl
      subst hx1
      exact ⟨by simp, Subsingleton.elim _ _⟩
    · rw [LinearMap.mem_ker]
      simp [twoStepUp]
  unfold bigradedHomology
  rw [Submodule.Quotient.nontrivial_iff]
  intro htop
  have h1 : (⟨Finsupp.single 1 1, hmem⟩ : ↥(bigradedPiece (fun x : Fin 2 => (x : ℤ))
      (0 : Fin 2 → Fin 0 → ℚ) 1 0 ⊓ LinearMap.ker twoStepUp)) ∈
      (((bigradedPiece (fun x : Fin 2 => (x : ℤ)) (0 : Fin 2 → Fin 0 → ℚ) (1 + 1) 0).map
        twoStepUp).comap (bigradedPiece (fun x : Fin 2 => (x : ℤ))
          (0 : Fin 2 → Fin 0 → ℚ) 1 0 ⊓ LinearMap.ker twoStepUp).subtype) := by
    rw [htop]
    exact Submodule.mem_top
  rw [hbot, Submodule.map_bot, Submodule.mem_comap, Submodule.mem_bot] at h1
  have h2 := DFunLike.congr_fun h1 1
  simp at h2

/-- The homology in one bidegree is the quotient used for the grid homology: the cycles in one
submodule modulo the boundaries of the elements of another. -/
theorem bigradedHomology_equiv_cyclesModBoundaries {G : Type*} {l : ℕ}
    (δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (M : G → ℤ) (A : G → Fin l → ℚ) (e : ℤ)
    (s : Fin l → ℚ) :
    Nonempty (bigradedHomology δ M A e s ≃ₗ[ZMod 2]
      Grid.cyclesModBoundaries δ (bigradedPiece M A e s) (bigradedPiece M A (e + 1) s)) := by
  refine ⟨Submodule.Quotient.equiv _ _
    (LinearEquiv.ofEq (bigradedPiece M A e s ⊓ LinearMap.ker δ)
      (LinearMap.ker δ ⊓ bigradedPiece M A e s) (inf_comm _ _)) ?_⟩
  ext ⟨c, hc⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨⟨c', hc'⟩, h, heq⟩
    obtain rfl : c' = c := congrArg Subtype.val heq
    exact h
  · intro h
    exact ⟨⟨c, (inf_comm (LinearMap.ker δ) _) ▸ hc⟩, h, rfl⟩

end BigradedHomology

/-! ### The differentials and the gradings -/

section Homogeneous

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d l : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  (q : (Fin d → S) → X) (a b : Fin d → Set S) (w z : Fin l → S)
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  {r : ℕ} (comp : Fin l → Fin r)
  (M : ↥(torus.model q a ∩ torus.model q b) → ℤ) (A : ↥(torus.model q a ∩ torus.model q b) → Fin r → ℚ)

/-- The differential `∂⁻` lowers the Maslov grading by one. -/
theorem minusDifferential_mem_maslovPiece (h : IsGrading.model q a b w z J comp M A) (e : ℤ)
    (c : ↥(torus.model q a ∩ torus.model q b) →₀ MvPolynomial (Fin l) (ZMod 2)) (hc : c ∈ maslovPiece M e) :
    minusDifferential.model q a b w J c ∈ maslovPiece M (e - 1) :=
  minusDifferential_mem_maslovPiece_of_difference q a b w J M h.1 e c hc

/-- The differential of the hat complex lowers the Maslov grading by one and keeps the Alexander
multi-grading. -/
theorem hatFloerDifferential_mem_bigradedPiece (h : IsGrading.model q a b w z J comp M A) (e : ℤ)
    (s : Fin r → ℚ) (c : ↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2)
    (hc : c ∈ bigradedPiece M A e s) :
    hatFloerDifferential q a b w z J c ∈ bigradedPiece M A (e - 1) s := by
  classical
  unfold bigradedPiece at hc ⊢
  rw [Finsupp.supported_eq_span_single] at hc
  refine Submodule.span_induction (p := fun c _ => hatFloerDifferential q a b w z J c ∈
    Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e - 1 ∧ A x = s}) ?_ ?_ ?_ ?_ hc
  · rintro c ⟨x, ⟨hxe, hxs⟩, rfl⟩
    unfold hatFloerDifferential
    rw [Finsupp.linearCombination_single, one_smul, Finsupp.mem_supported]
    intro y hy
    have hy' := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hy)
    rcases finsum_single_apply (fun y : ↥(torus.model q a ∩ torus.model q b) =>
      diskCount q a b J (x : X) (y : X) fun φ =>
        (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧ ∀ i,
          (∀ n, HasClassMultiplicity q a b (w i) φ n ↔ n = 0) ∧
            ∀ n, HasClassMultiplicity q a b (z i) φ n ↔ n = 0) y
      with h0 | h0
    · exact absurd h0 hy'
    · rw [h0] at hy'
      obtain ⟨φ, hφ, -, hφiff⟩ := exists_class_of_diskCount_ne_zero q a b J hy'
      have hφwz : ∀ i, HasClassMultiplicity q a b (w i) φ 0 ∧ HasClassMultiplicity q a b (z i) φ 0 :=
        fun i => ⟨((hφiff i).1 0).2 rfl, ((hφiff i).2 0).2 rfl⟩
      have h2 := h.1 x y φ 1 (fun _ => 0) hφ fun i => (hφwz i).1
      rw [maslovDifference] at h2
      refine ⟨?_, ?_⟩
      · simp only [Finset.sum_const_zero, mul_zero, sub_zero] at h2
        linarith
      · funext j
        have h3 := h.2.1 x y φ j (fun _ => 0) (fun _ => 0) (fun i _ => (hφwz i).1)
          fun i _ => (hφwz i).2
        rw [← hxs]
        simp only [alexanderDifference, sub_self, Int.cast_zero, Finset.sum_const_zero] at h3
        linarith
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro c c' _ _ hc hc'
    rw [map_add]
    exact Submodule.add_mem _ hc hc'
  · intro r c _ hc
    rw [map_smul]
    exact Submodule.smul_mem _ _ hc

/-- Property.  Setting every `U_i` to zero in `∂⁻` gives the differential that counts the
disks missing every `w_i`: under the same finiteness, the constant coefficient of `∂⁻ x` at a
generator `y` is the coefficient of `y` in the hat differential of `x` for the basepoints `w`
alone.  The two counts take the index and the multiplicities of a class from its
representatives in the same way. -/
theorem constantCoeff_minusDifferential_single [Finite ↥(torus.model q a ∩ torus.model q b)]
    (hfin : ∀ x y : ↥(torus.model q a ∩ torus.model q b), (Function.support fun k : Fin l →₀ ℕ =>
      diskCount q a b J (x : X) (y : X) fun φ =>
        (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
          ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k i).Finite)
    (x y : ↥(torus.model q a ∩ torus.model q b)) :
    MvPolynomial.constantCoeff (minusDifferential.model q a b w J (Finsupp.single x 1) y) =
      hatFloerDifferential q a b w w J (Finsupp.single x 1) y := by
  rw [MvPolynomial.constantCoeff_eq, coeff_minusDifferential_single q a b w J hfin]
  unfold hatFloerDifferential
  rw [Finsupp.linearCombination_single, one_smul, finsum_single_apply_of_finite]
  refine diskCount_congr q a b J fun φ h1 => ?_
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, and_self]

end Homogeneous

/-! ### The powers of `V` -/

section VPower

/-- With one component, the products of `N` basis vectors with `k` of Maslov grading `-1` are as
many as the sets of `k` of the `N` factors: `⊗^N V` has dimension `N choose k` in the bidegree
`(-k, -k)`. -/
theorem finrank_vSpacePower_knot (N k : ℕ) :
    Module.finrank (ZMod 2)
      (vSpacePower (fun _ : Fin 1 => N) (-(k : ℤ)) (fun _ => -(k : ℚ))) = N.choose k := by
  classical
  have key : ∀ T : Finset (Σ _ : Fin 1, Fin N),
      (-(T.card : ℤ) = -(k : ℤ) ∧
        -(∑ x ∈ T, Pi.single x.1 1 : Fin 1 → ℚ) = fun _ => -(k : ℚ)) ↔ T.card = k := by
    intro T
    have hsum : (∑ x ∈ T, Pi.single x.1 1 : Fin 1 → ℚ) = fun _ => (T.card : ℚ) := by
      funext i
      rw [Finset.sum_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Subsingleton.elim x.1 i, Pi.single_eq_same, Nat.cast_one]
    rw [hsum]
    refine ⟨fun h => by omega, fun h => ⟨by omega, funext fun i => by simp [h]⟩⟩
  unfold vSpacePower
  simp only [Module.finrank_finsupp_self, Fintype.card_subtype]
  simp only [key]
  rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
  simp

/-- `⊗^N V` is zero in the bidegrees `(e, s)` with `s ≠ e`. -/
theorem subsingleton_vSpacePower_knot (N : ℕ) (e : ℤ) (s : Fin 1 → ℚ) (h : s 0 ≠ e) :
    Subsingleton (vSpacePower (fun _ : Fin 1 => N) e s) := by
  have : IsEmpty {T : Finset (Σ _ : Fin 1, Fin N) //
      -(T.card : ℤ) = e ∧ -(∑ x ∈ T, Pi.single x.1 1 : Fin 1 → ℚ) = s} := by
    refine ⟨fun ⟨T, h1, h2⟩ => h ?_⟩
    rw [← h2, ← h1, Pi.neg_apply, Finset.sum_apply, Int.cast_neg, Int.cast_natCast,
      Finset.card_eq_sum_ones, Nat.cast_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ => ?_)
    rw [Subsingleton.elim x.1 0, Pi.single_eq_same, Nat.cast_one]
  unfold vSpacePower
  infer_instance

/-- The space `V_j` itself, among several components: dimension one in the bidegrees `(0, 0)` and
`(-1, -e_j)`, for `e_j` the `j`-th basis vector, and zero in all other bidegrees. -/
theorem finrank_vSpacePower_single {l : ℕ} (j : Fin l) (e : ℤ) (s : Fin l → ℚ) :
    Module.finrank (ZMod 2) (vSpacePower (Pi.single j 1) e s) =
      (if e = 0 ∧ s = 0 then 1 else 0) + (if e = -1 ∧ s = -Pi.single j 1 then 1 else 0) := by
  classical
  have h1 : (Pi.single j 1 : Fin l → ℕ) j = 1 := Pi.single_eq_same j 1
  let x₀ : Σ i : Fin l, Fin ((Pi.single j 1 : Fin l → ℕ) i) := ⟨j, Fin.cast h1.symm 0⟩
  have huniq : ∀ x : Σ i : Fin l, Fin ((Pi.single j 1 : Fin l → ℕ) i), x = x₀ := by
    rintro ⟨i, k⟩
    by_cases hij : i = j
    · subst hij
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      have hk : (k : ℕ) < 1 := lt_of_lt_of_eq k.2 h1
      change (k : ℕ) = 0
      omega
    · have h0 : (Pi.single j 1 : Fin l → ℕ) i = 0 := Pi.single_eq_of_ne hij 1
      exact absurd (lt_of_lt_of_eq k.2 h0) (Nat.not_lt_zero _)
  have hu : (Finset.univ : Finset (Σ i : Fin l, Fin ((Pi.single j 1 : Fin l → ℕ) i))) =
      insert x₀ ∅ :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun x _ => huniq x⟩
  unfold vSpacePower
  rw [Module.finrank_finsupp_self, Fintype.card_subtype, Finset.card_filter, ← Finset.powerset_univ,
    hu, Finset.sum_powerset_insert (Finset.notMem_empty x₀), Finset.powerset_empty,
    Finset.sum_singleton, Finset.sum_singleton]
  congr 1
  · simp [eq_comm (b := e), eq_comm (b := s)]
  · rw [Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty,
      Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero, zero_add]
    simp [x₀, eq_comm (b := e), eq_comm (b := s)]

/-- With no factor, one vector, in the bidegree `(0, 0)`. -/
theorem finrank_vSpacePower_zero {l : ℕ} (e : ℤ) (s : Fin l → ℚ) :
    Module.finrank (ZMod 2) (vSpacePower (0 : Fin l → ℕ) e s) =
      if e = 0 ∧ s = 0 then 1 else 0 := by
  classical
  have hE : IsEmpty (Σ i : Fin l, Fin ((0 : Fin l → ℕ) i)) := ⟨fun x => Fin.elim0 x.2⟩
  unfold vSpacePower
  rw [Module.finrank_finsupp_self, Fintype.card_subtype, Finset.card_filter, Fintype.sum_unique,
    Subsingleton.elim (default : Finset (Σ i : Fin l, Fin ((0 : Fin l → ℕ) i))) ∅]
  simp [eq_comm (b := e), eq_comm (b := s)]

open scoped TensorProduct DirectSum in
/-- The graded tensor product of a bigraded space with `⊗ᵢ V_i^{⊗ m_i}`, for the components of
the link of a grid diagram, is the space written out on the products of generators that gives
the tilde grid homology from the hat one. -/
theorem nonempty_gradedTensor_vSpacePower_equiv_tensorV {n : ℕ} (G : Grid.Diagram n)
    (H : ℤ → (G.Component → ℚ) → ModuleCat (ZMod 2)) (m : G.Component → ℕ) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (GradedModule.GradedTensor (ZMod 2) (fun p : ℤ × (G.Component → ℚ) => H p.1 p.2)
      (fun p : ℤ × (G.Component → ℚ) => vSpacePower m p.1 p.2) (d, s) ≃ₗ[ZMod 2]
      G.tensorV (ZMod 2) H m d s) := by
  classical
  let P := {p : (ℤ × (G.Component → ℚ)) × (ℤ × (G.Component → ℚ)) // p.1 + p.2 = (d, s)}
  let α : P → Type := fun p =>
    {T : Finset (Σ c : G.Component, Fin (m c)) //
      -(T.card : ℤ) = p.1.2.1 ∧ -(∑ x ∈ T, Pi.single x.1 1 : G.Component → ℚ) = p.1.2.2}
  let e : (Σ p : P, α p) ≃ Finset (Σ c : G.Component, Fin (m c)) :=
    { toFun := fun x => x.2.1
      invFun := fun T => ⟨⟨((d + T.card, s + ∑ x ∈ T, Pi.single x.1 1),
        (-(T.card : ℤ), -∑ x ∈ T, Pi.single x.1 1)), by simp⟩, ⟨T, rfl, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨⟨⟨i, u⟩, ⟨j, v⟩⟩, hp⟩, T, h₁, h₂⟩
        obtain ⟨hd, hs⟩ := Prod.ext_iff.1 hp
        dsimp only at h₁ h₂
        subst h₁ h₂
        simp only [Prod.fst_add, Prod.snd_add] at hd hs
        obtain rfl : i = d + T.card := by omega
        obtain rfl : u = s + ∑ x ∈ T, Pi.single x.1 1 := by rw [← hs]; abel
        rfl
      right_inv := fun T => rfl }
  refine ⟨(DFinsupp.mapRange.linearEquiv fun p : P =>
      (TensorProduct.finsuppScalarRight (ZMod 2) (ZMod 2) (H p.1.1.1 p.1.1.2) (α p)).trans
        (finsuppLEquivDirectSum (ZMod 2) _ _)).trans
      (((DirectSum.sigmaLcurryEquiv (ZMod 2)
        (δ := fun (p : P) (_ : α p) => H p.1.1.1 p.1.1.2)).symm.trans
        (DirectSum.lequivCongrLeft (ZMod 2) e)).trans
          (DirectSum.linearEquivFunOnFintype (ZMod 2) _ _))⟩

end VPower

/-! ### The diagram of genus zero of the unknot -/

section GenusZero

variable {S : Type*}

variable [TopologicalSpace S] [ChartedSpace ℂ S] {l : ℕ}

variable (a b : Fin 0 → Set S)

variable (w z : Fin l → S)
  (J : ℝ → ∀ x : Fin 0 → ℂ, TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)

variable (M : ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b) → ℤ)
  (A : ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b) → Fin l → ℚ)

/-- For the diagram of genus zero, the Maslov grading and the Alexander multi-grading are the
zero functions, and no others: the relative formulas leave the two additive constants free, and
the two normalisations fix them. -/
theorem isGrading_q₀_iff : IsGrading.model (q₀ S) a b w z J id M A ↔ M = 0 ∧ A = 0 := by
  classical
  have hshift : ∀ s : Fin l → ℚ, alexanderReflection id s = -s := alexanderReflection_id
  obtain ⟨hU⟩ := generators_unique a b
  have hd := minusDifferential_q₀ a b w J
  have hx₀ : (Finsupp.single (default : ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b)) 1 :
      ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b) →₀ MvPolynomial (Fin l) (ZMod 2)) ≠ 0 := by
    rw [Ne, Finsupp.single_eq_zero]
    exact one_ne_zero
  constructor
  · rintro ⟨-, -, ⟨c, hc, -, hcr⟩, hpos, hsym⟩
    rw [hd] at hcr hpos
    have hM : M default = 0 := by
      apply le_antisymm
      · by_contra hlt
        have h1 := hpos (M default) (not_le.mp hlt) _ (single_one_mem_maslovPiece M default)
          (LinearMap.zero_apply _)
        rw [LinearMap.range_zero, Submodule.mem_bot] at h1
        exact hx₀ h1
      · have hc0 : c ≠ 0 := fun h => hcr (h ▸ Submodule.zero_mem _)
        obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hc0
        rw [Finsupp.zero_apply] at hx
        obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hx)
        have h2 := (mem_maslovPiece_iff M 0 c).mp hc x m hm
        rw [Unique.eq_default x] at h2
        have h3 : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
        linarith
    have hA : A default = 0 := by
      by_contra hne
      have h1 : ∀ e : ℤ, Module.finrank (ZMod 2)
          (bigradedHomology (hatFloerDifferential (q₀ S) a b w z J) M A e (-(A default))) = 0 := by
        intro e
        have := subsingleton_hatHomology_q₀ a b w z J M A e (-(A default)) (by
          rintro x ⟨-, hx⟩
          rw [Unique.eq_default x] at hx
          apply hne
          have h2 : (2 : ℚ) • A default = 0 := by
            rw [two_smul]
            nth_rewrite 1 [hx]
            exact neg_add_cancel _
          exact (smul_eq_zero.mp h2).resolve_left two_ne_zero)
        exact Module.finrank_zero_of_subsingleton
      have h2 : ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
          (bigradedHomology (hatFloerDifferential (q₀ S) a b w z J) M A e (A default)) = 1 := by
        rw [finsum_eq_single _ (M default)]
        · obtain ⟨f⟩ := hatHomology_q₀_equiv a b w z J M A (M default) (A default)
            (fun x => by rw [Unique.eq_default x]; exact ⟨rfl, rfl⟩)
          rw [f.finrank_eq, Module.finrank_self]
        · intro e he
          have := subsingleton_hatHomology_q₀ a b w z J M A e (A default) (by
            rintro x ⟨hx, -⟩
            rw [Unique.eq_default x] at hx
            exact he hx.symm)
          exact Module.finrank_zero_of_subsingleton
      have h3 := hsym (A default)
      rw [hshift, h2] at h3
      simp only [h1, finsum_zero] at h3
      exact one_ne_zero h3
    constructor
    · funext x
      rw [Unique.eq_default x, hM, Pi.zero_apply]
    · funext x
      rw [Unique.eq_default x, hA, Pi.zero_apply]
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y φ μ nw hμ hw
      rw [(hasClassMaslovIndex_q₀_iff a b φ μ).mp hμ]
      have : ∀ i, nw i = 0 := fun i => (hasClassMultiplicity_q₀_iff a b (w i) φ (nw i)).mp (hw i)
      simp [maslovDifference, this]
    · intro x y φ j nw nz hw hz
      rw [alexanderDifference, Finset.sum_eq_zero]
      · simp
      · intro i hi
        have hij : id i = j := (Finset.mem_filter.mp hi).2
        rw [(hasClassMultiplicity_q₀_iff a b (w i) φ (nw i)).mp (hw i hij),
          (hasClassMultiplicity_q₀_iff a b (z i) φ (nz i)).mp (hz i hij)]
        simp
    · refine ⟨Finsupp.single default 1, ?_, ?_, ?_⟩
      · exact single_one_mem_maslovPiece (0 : ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b) → ℤ) default
      · rw [hd, LinearMap.zero_apply]
      · rw [hd, LinearMap.range_zero, Submodule.mem_bot]
        exact hx₀
    · intro e he c hc _
      rw [hd, LinearMap.range_zero, Submodule.mem_bot]
      by_contra hc0
      obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hc0
      rw [Finsupp.zero_apply] at hx
      obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hx)
      have h2 := (mem_maslovPiece_iff _ e c).mp hc x m hm
      have h3 : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
      simp only [Pi.zero_apply] at h2
      linarith
    · intro s
      rw [hshift]
      by_cases hs : s = 0
      · rw [hs, neg_zero]
      · have h1 : ∀ (t : Fin l → ℚ), t ≠ 0 → ∀ e : ℤ, Module.finrank (ZMod 2)
            (bigradedHomology (hatFloerDifferential (q₀ S) a b w z J) 0 0 e t) = 0 := by
          intro t ht e
          have := subsingleton_hatHomology_q₀ a b w z J 0 0 e t (by
            rintro x ⟨-, hx⟩
            exact ht hx.symm)
          exact Module.finrank_zero_of_subsingleton
        simp only [h1 s hs, h1 (-s) (neg_ne_zero.mpr hs)]

/-- The hat knot Floer homology of the unknot, from its diagram of genus zero: dimension one in
the bidegree `(0, 0)` and zero in all other bidegrees. -/
theorem finrank_hatLinkHomology_q₀ (e : ℤ) (s : Fin l → ℚ) :
    Module.finrank (ZMod 2) (hatLinkHomology.model (q₀ S) a b w z J 0 0 e s) =
      if e = 0 ∧ s = 0 then 1 else 0 :=
  finrank_hatHomology_q₀ a b w z J e s

end GenusZero

/-! ### Disks in the plane -/

section Plane

open Complex Metric ModelDisk PlaneModel

variable {l : ℕ}
  (J : ℝ → ∀ x : Fin 1 → ℂ, TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)

/-! #### Two lines -/

/-- For two lines in the plane and no basepoints, the Maslov grading is the zero function, and
no other: the generator is a cycle that is not a boundary, so it lies in grading zero. -/
theorem isGrading_axes_iff (w z : Fin 0 → ℂ)
    (M : ↥(torus.model q₁ realAxis ∩ torus.model q₁ imagAxis) → ℤ)
    (A : ↥(torus.model q₁ realAxis ∩ torus.model q₁ imagAxis) → Fin 0 → ℚ) :
    IsGrading.model q₁ realAxis imagAxis w z J id M A ↔ M = 0 := by
  classical
  obtain ⟨hU⟩ := generators_axes_unique
  have hd := minusDifferential_axes J w
  have hx₀ : (Finsupp.single (default : ↥(torus.model q₁ realAxis ∩ torus.model q₁ imagAxis)) 1 :
      ↥(torus.model q₁ realAxis ∩ torus.model q₁ imagAxis) →₀ MvPolynomial (Fin 0) (ZMod 2)) ≠ 0 := by
    rw [Ne, Finsupp.single_eq_zero]
    exact one_ne_zero
  constructor
  · rintro ⟨-, -, ⟨c, hc, -, hcr⟩, hpos, -⟩
    rw [hd] at hcr hpos
    have hM : M default = 0 := by
      apply le_antisymm
      · by_contra hlt
        have h1 := hpos (M default) (not_le.mp hlt) _ (single_one_mem_maslovPiece M default)
          (LinearMap.zero_apply _)
        rw [LinearMap.range_zero, Submodule.mem_bot] at h1
        exact hx₀ h1
      · have hc0 : c ≠ 0 := fun h => hcr (h ▸ Submodule.zero_mem _)
        obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hc0
        rw [Finsupp.zero_apply] at hx
        obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hx)
        have h2 := (mem_maslovPiece_iff M 0 c).mp hc x m hm
        rw [Unique.eq_default x] at h2
        have h3 : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
        linarith
    funext x
    rw [Unique.eq_default x, hM, Pi.zero_apply]
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y φ μ nw hμ _
      rw [(hasClassMaslovIndex_axes_iff x.2 y.2 φ μ).mp hμ]
      simp [maslovDifference]
    · intro x y φ i
      exact i.elim0
    · refine ⟨Finsupp.single default 1, ?_, ?_, ?_⟩
      · exact single_one_mem_maslovPiece
          (0 : ↥(torus.model q₁ realAxis ∩ torus.model q₁ imagAxis) → ℤ) default
      · rw [hd, LinearMap.zero_apply]
      · rw [hd, LinearMap.range_zero, Submodule.mem_bot]
        exact hx₀
    · intro e he c hc _
      rw [hd, LinearMap.range_zero, Submodule.mem_bot]
      by_contra hc0
      obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hc0
      rw [Finsupp.zero_apply] at hx
      obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hx)
      have h2 := (mem_maslovPiece_iff _ e c).mp hc x m hm
      have h3 : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
      simp only [Pi.zero_apply] at h2
      linarith
    · intro s
      rw [Subsingleton.elim (alexanderReflection id s) s]

/-! #### A circle and a line -/

/-- With the basepoint `w` inside the bigon on the side of `1`, the term `U · i` that this
bigon contributes to the differential of `-i` lies in Maslov grading one less than `-i`. -/
theorem single_X_mem_maslovPiece_circle {w z : Fin 1 → ℂ} (hw : 0 < (w 0).re) (hwn : ‖w 0‖ < 1)
    (hz : (z 0).re < 0)
    {M : ↥(torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis) → ℤ}
    {A : ↥(torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis) → Fin 1 → ℚ}
    (h : IsGrading.model q₁ unitCircle imagAxis w z J id M A) :
    (Finsupp.single ⟨fun _ => I, I_mem⟩ (MvPolynomial.monomial (Finsupp.single 0 1) 1) :
      ↥(torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis) →₀ MvPolynomial (Fin 1) (ZMod 2)) ∈
        maslovPiece M (M ⟨fun _ => -I, neg_I_mem⟩ - 1) := by
  have h1 := (isGrading_circle_sub J hw hwn hz h).1
  rw [single_monomial_mem_maslovPiece_iff]
  simp
  linarith

/-- For the unit circle and the imaginary axis without basepoints there is no Maslov grading:
the two bigons give `M(-i) - M(i) = 1` and `M(-i) - M(i) = -1`.  Together they make up the disk
bounded by the circle, a periodic domain of Maslov index two. -/
theorem not_isGrading_circle_of_no_basepoint (w z : Fin 0 → ℂ)
    (M : ↥(torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis) → ℤ)
    (A : ↥(torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis) → Fin 0 → ℚ) :
    ¬ IsGrading.model q₁ unitCircle imagAxis w z J id M A := by
  intro h
  have h1 := h.1 ⟨fun _ => -I, neg_I_mem⟩ ⟨fun _ => I, I_mem⟩ rightClass 1 Fin.elim0
    hasClassMaslovIndex_rightClass (fun i => i.elim0)
  have h2 := h.1 ⟨fun _ => -I, neg_I_mem⟩ ⟨fun _ => I, I_mem⟩ leftClass (-1) Fin.elim0
    hasClassMaslovIndex_leftClass (fun i => i.elim0)
  rw [h1] at h2
  simp [maslovDifference] at h2

/-- Nor is there a Maslov grading when the only basepoint `w` lies outside the circle: the
disk bounded by the circle has to contain a basepoint. -/
theorem not_isGrading_circle_of_one_lt {w z : Fin 1 → ℂ} (hw : 1 < ‖w 0‖)
    (M : ↥(torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis) → ℤ)
    (A : ↥(torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis) → Fin 1 → ℚ) :
    ¬ IsGrading.model q₁ unitCircle imagAxis w z J id M A := by
  intro h
  have h1 := h.1 ⟨fun _ => -I, neg_I_mem⟩ ⟨fun _ => I, I_mem⟩ rightClass 1 (fun _ => 0)
    hasClassMaslovIndex_rightClass (fun i => by
      rw [Subsingleton.elim i 0]
      exact hasClassMultiplicity_rightClass_zero (Or.inr hw))
  have h2 := h.1 ⟨fun _ => -I, neg_I_mem⟩ ⟨fun _ => I, I_mem⟩ leftClass (-1) (fun _ => 0)
    hasClassMaslovIndex_leftClass (fun i => by
      rw [Subsingleton.elim i 0]
      exact hasClassMultiplicity_leftClass_zero (Or.inr hw))
  rw [h1] at h2
  simp [maslovDifference] at h2

/-- Two pairs of basepoints on the one component of a knot.  The unit circle and the imaginary
axis cut the plane into four regions, and a diagram of the unknot with two pairs of basepoints
has `w_0` in the half disk on the side of `1`, `z_0` in the half disk on the side of `-1`,
`z_1` outside the circle on the side of `1` and `w_1` outside the circle on the side of `-1`.
The bigon on the side of `1` gives `M(-i) - M(i) = 1 - 2 (1 + 0)` and
`A(-i) - A(i) = (0 + 0) - (1 + 0)`: the generators `i` and `-i` differ by the bidegree
`(-1, -1)`, as the two basis vectors of the space `V`. -/
theorem isGrading_circle_sub_two_pairs {w z : Fin 2 → ℂ} (hw0 : 0 < (w 0).re)
    (hw0n : ‖w 0‖ < 1) (hw1 : (w 1).re < 0) (hz0 : (z 0).re < 0) (hz1 : 1 < ‖z 1‖)
    {M : ↥(torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis) → ℤ}
    {A : ↥(torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis) → Fin 1 → ℚ}
    (h : IsGrading.model q₁ unitCircle imagAxis w z J (fun _ => 0) M A) :
    M ⟨fun _ => -I, neg_I_mem⟩ - M ⟨fun _ => I, I_mem⟩ = -1 ∧
      A ⟨fun _ => -I, neg_I_mem⟩ 0 - A ⟨fun _ => I, I_mem⟩ 0 = -1 := by
  have hw : ∀ i, HasClassMultiplicity q₁ unitCircle imagAxis (w i) rightClass
      ((![1, 0] : Fin 2 → ℤ) i) := by
    intro i
    fin_cases i
    · exact hasClassMultiplicity_rightClass_one hw0 hw0n
    · exact hasClassMultiplicity_rightClass_zero (Or.inl hw1)
  have hz : ∀ i, HasClassMultiplicity q₁ unitCircle imagAxis (z i) rightClass
      ((![0, 0] : Fin 2 → ℤ) i) := by
    intro i
    fin_cases i
    · exact hasClassMultiplicity_rightClass_zero (Or.inl hz0)
    · exact hasClassMultiplicity_rightClass_zero (Or.inr hz1)
  constructor
  · have h1 := h.1 ⟨fun _ => -I, neg_I_mem⟩ ⟨fun _ => I, I_mem⟩ rightClass 1 ![1, 0]
      hasClassMaslovIndex_rightClass hw
    rw [h1]
    simp [maslovDifference]
  · have h2 := alexander_sub_of_isGrading_knot q₁ unitCircle imagAxis w z J M h
      ⟨fun _ => -I, neg_I_mem⟩ ⟨fun _ => I, I_mem⟩ rightClass ![1, 0] ![0, 0] hw hz
    rw [h2]
    simp

/-! #### A line and a punctured circle: a holomorphic bigon is counted -/

/-- When the bigon does not have multiplicity zero at all the basepoints, the differential of
the hat complex vanishes on the generator `-1`: the one holomorphic disk is not counted. -/
theorem hatFloerDifferential_genMinus_of_not (w z : Fin l → ℂ)
    (h : ¬ ∀ i, (∀ n, HasClassMultiplicity q₁ realAxis puncturedCircle (w i) bigonClass n ↔ n = 0) ∧
      ∀ n, HasClassMultiplicity q₁ realAxis puncturedCircle (z i) bigonClass n ↔ n = 0) :
    hatFloerDifferential q₁ realAxis puncturedCircle w z standardStructure
      (Finsupp.single genMinus 1) = 0 := by
  unfold hatFloerDifferential
  rw [Finsupp.linearCombination_single, one_smul]
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
  · simp [diskCount_same]
  · rw [diskCount_bigon_of_neg fun h' => h h'.2, Finsupp.single_zero]

/-- Value (a hat complex with a non-zero differential).  For the line and the punctured circle
with all basepoints off the bigon, the one holomorphic disk is counted: the differential of the
hat complex sends the generator `-1` to the generator `1`.  With gradings that put the generator
`-1` one Maslov grading above the generator `1` and in the same Alexander multi-grading, as the
bigon asks, the two generators cancel and the hat homology vanishes in every bidegree. -/
theorem subsingleton_hatLinkHomology_bigon (w z : Fin l → ℂ)
    (h : ∀ i, (∀ n, HasClassMultiplicity q₁ realAxis puncturedCircle (w i) bigonClass n ↔ n = 0) ∧
      ∀ n, HasClassMultiplicity q₁ realAxis puncturedCircle (z i) bigonClass n ↔ n = 0)
    {M : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → ℤ}
    {A : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → Fin l → ℚ}
    (hM : M genMinus = M genPlus + 1) (hA : A genMinus = A genPlus) (e : ℤ) (s : Fin l → ℚ) :
    Subsingleton
      (hatLinkHomology.model q₁ realAxis puncturedCircle w z standardStructure M A e s) := by
  change Subsingleton (bigradedHomology
      (hatFloerDifferential q₁ realAxis puncturedCircle w z standardStructure) M A e s)
  have hs : ∀ (x : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle)) (α : ZMod 2),
      Finsupp.single x α = α • Finsupp.single x (1 : ZMod 2) :=
    fun x α => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  unfold bigradedHomology
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  rintro ⟨c, hc⟩ -
  rw [Submodule.mem_comap, Submodule.mem_map]
  obtain ⟨hc1, hc2⟩ := Submodule.mem_inf.mp hc
  have h1 : hatFloerDifferential q₁ realAxis puncturedCircle w z standardStructure c =
      Finsupp.single genPlus (c genMinus) := by
    conv_lhs => rw [eq_single_add_single c]
    rw [map_add, hs genMinus, hs genPlus, map_smul, map_smul,
      hatFloerDifferential_genMinus w z h, hatFloerDifferential_genPlus, smul_zero, add_zero,
      ← hs]
  have hc0 : c genMinus = 0 := by
    have h2 := LinearMap.mem_ker.mp hc2
    rw [h1, Finsupp.single_eq_zero] at h2
    exact h2
  refine ⟨Finsupp.single genMinus (c genPlus), ?_, ?_⟩
  · unfold bigradedPiece
    rw [Finsupp.mem_supported]
    intro x hx
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
    have hxm : x = genMinus := by
      by_contra hne
      exact hx (Finsupp.single_eq_of_ne hne)
    have hcp : c genPlus ≠ 0 := by
      intro h0
      rw [h0, Finsupp.single_zero] at hx
      exact hx rfl
    have hsupp := (Finsupp.mem_supported _ _).mp hc1
      (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hcp))
    rw [hxm]
    exact ⟨by rw [hM, hsupp.1], by rw [hA, hsupp.2]⟩
  · change hatFloerDifferential q₁ realAxis puncturedCircle w z standardStructure
      (Finsupp.single genMinus (c genPlus)) = c
    rw [hs genMinus, map_smul, hatFloerDifferential_genMinus w z h, ← hs]
    conv_rhs => rw [eq_single_add_single c, hc0]
    simp

/-! ##### One pair of basepoints, the first of them in the bigon -/

/-- With one basepoint `w` in the bigon, the differential of `CF⁻` sends the generator `-1` to
`U` times the generator `1`. -/
theorem minusDifferential_genMinus_inside {w : Fin 1 → ℂ} (hw : ‖w 0‖ < 1)
    (hwi : 0 < (w 0).im) :
    minusDifferential.model q₁ realAxis puncturedCircle w standardStructure
      (Finsupp.single genMinus 1) = Finsupp.single genPlus (MvPolynomial.X 0) :=
  minusDifferential_genMinus w (Finsupp.single 0 1) fun i n => by
    rw [Subsingleton.elim i 0, Finsupp.single_eq_same, Nat.cast_one]
    exact hasClassMultiplicity_bigonClass_iff hw hwi n

/-- With two basepoints, the first in the bigon and the second off it, the differential of
`CF⁻` sends the generator `-1` to `U_1` times the generator `1`: only the variable of the
basepoint that the bigon crosses appears. -/
theorem minusDifferential_genMinus_two_of_off {w : Fin 2 → ℂ} (hw : ‖w 0‖ < 1)
    (hwi : 0 < (w 0).im) (hw' : ‖w 1‖ < 1 ∧ (w 1).im < 0 ∨ 1 < ‖w 1‖ ∧ (w 1).im ≠ 0) :
    minusDifferential.model q₁ realAxis puncturedCircle w standardStructure
      (Finsupp.single genMinus 1) = Finsupp.single genPlus (MvPolynomial.X 0) := by
  refine minusDifferential_genMinus w (Finsupp.single 0 1) fun i n => ?_
  fin_cases i
  · simpa using hasClassMultiplicity_bigonClass_iff hw hwi n
  · simpa using hasClassMultiplicity_bigonClass_iff_of_off hw' n

/-- With two basepoints in the bigon, the differential of `CF⁻` sends the generator `-1` to
`U_1 U_2` times the generator `1`. -/
theorem minusDifferential_genMinus_two_of_inside {w : Fin 2 → ℂ} (hw : ‖w 0‖ < 1)
    (hwi : 0 < (w 0).im) (hw' : ‖w 1‖ < 1) (hwi' : 0 < (w 1).im) :
    minusDifferential.model q₁ realAxis puncturedCircle w standardStructure
      (Finsupp.single genMinus 1) =
        Finsupp.single genPlus (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  have h2 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  rw [h2]
  refine minusDifferential_genMinus w (Finsupp.single 0 1 + Finsupp.single 1 1) fun i n => ?_
  fin_cases i
  · simpa using hasClassMultiplicity_bigonClass_iff hw hwi n
  · simpa using hasClassMultiplicity_bigonClass_iff hw' hwi' n

/-- With a basepoint in the bigon, the differential of the hat complex vanishes: the one
holomorphic disk crosses the basepoint. -/
theorem hatFloerDifferential_eq_zero_of_inside {w z : Fin l → ℂ} {i : Fin l} (hw : ‖w i‖ < 1)
    (hwi : 0 < (w i).im) :
    hatFloerDifferential q₁ realAxis puncturedCircle w z standardStructure = 0 := by
  have hnot : ¬ ∀ i, (∀ n, HasClassMultiplicity q₁ realAxis puncturedCircle (w i) bigonClass n ↔ n = 0) ∧
      ∀ n, HasClassMultiplicity q₁ realAxis puncturedCircle (z i) bigonClass n ↔ n = 0 := fun h =>
    zero_ne_one ((hasClassMultiplicity_bigonClass_iff hw hwi 0).1 (((h i).1 0).2 rfl))
  have hs : ∀ (x : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle)) (α : ZMod 2),
      Finsupp.single x α = α • Finsupp.single x (1 : ZMod 2) :=
    fun x α => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine Finsupp.lhom_ext fun x α => ?_
  rw [hs x α, map_smul, LinearMap.zero_apply]
  rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
  · rw [hatFloerDifferential_genMinus_of_not w z hnot, smul_zero]
  · rw [hatFloerDifferential_genPlus, smul_zero]

section Inside

variable {w z : Fin 1 → ℂ} {M : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → ℤ}
  {A : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → Fin 1 → ℚ}

/-- With `w` in the bigon, the normalisation puts the generator `1` in Maslov grading zero: it
is the cycle that is not a boundary. -/
theorem maslov_genPlus_of_isGrading_bigon (hw : ‖w 0‖ < 1) (hwi : 0 < (w 0).im)
    (h : IsGrading.model q₁ realAxis puncturedCircle w z standardStructure id M A) :
    M genPlus = 0 := by
  obtain ⟨-, -, ⟨c, hc, hc0, hcr⟩, hpos, -⟩ := h
  apply le_antisymm
  · by_contra hlt
    exact single_genPlus_notMem_range hw hwi (hpos (M genPlus) (not_le.1 hlt) _
      (single_one_mem_maslovPiece M genPlus) (minusDifferential_genPlus w))
  · rw [minusDifferential_apply_inside hw hwi, Finsupp.single_eq_zero] at hc0
    have hm : c genMinus = 0 := (mul_eq_zero.1 hc0).resolve_right (MvPolynomial.X_ne_zero 0)
    have hp : c genPlus ≠ 0 := by
      intro hp
      apply hcr
      have : c = 0 := by
        rw [eq_single_add_single c, hm, hp]
        simp
      rw [this]
      exact Submodule.zero_mem _
    obtain ⟨m, hm'⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hp)
    have h2 := (mem_maslovPiece_iff M 0 c).mp hc genPlus m hm'
    have h3 : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
    linarith

/-- With `w` in the bigon and `z` off it, the symmetry puts the generator `1` in Alexander
grading `1/2`: the hat differential vanishes, the two generators are one apart, and their
gradings are symmetric about zero. -/
theorem alexander_genPlus_of_isGrading_bigon (hw : ‖w 0‖ < 1) (hwi : 0 < (w 0).im)
    (hz : ‖z 0‖ < 1 ∧ (z 0).im < 0 ∨ 1 < ‖z 0‖ ∧ (z 0).im ≠ 0)
    (h : IsGrading.model q₁ realAxis puncturedCircle w z standardStructure id M A) :
    A genPlus 0 = 1 / 2 := by
  have hsub := alexander_sub_of_isGrading_bigon hw hwi hz h
  have hsym : ∀ s : Fin 1 → ℚ,
      ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (bigradedHomology
        (0 : (↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ ZMod 2) →ₗ[ZMod 2] _)
        M A e s) =
      ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (bigradedHomology
        (0 : (↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ ZMod 2) →ₗ[ZMod 2] _)
        M A e (-s)) := fun s => by
    have h1 := h.2.2.2.2 s
    rwa [hatFloerDifferential_eq_zero_of_inside hw hwi, alexanderReflection_id] at h1
  have hne : A genMinus ≠ A genPlus := fun e => by
    rw [e, sub_self] at hsub
    norm_num at hsub
  have h1 := finsum_finrank_bigradedHomology_zero_of_unique M A (A genPlus) genPlus
    (eq_iff_eq_genPlus rfl hne)
  have h2 : ∃ x, A x = -A genPlus := by
    by_contra hcon
    push Not at hcon
    have h3 := finsum_finrank_bigradedHomology_of_forall_ne 0 M A (-A genPlus) hcon
    rw [← hsym, h1] at h3
    exact one_ne_zero h3
  obtain ⟨x, hx⟩ := h2
  rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
  · have h3 := congrFun hx 0
    simp only [Pi.neg_apply] at h3
    linarith
  · exfalso
    have h0 : A genPlus 0 = 0 := by
      have h3 := congrFun hx 0
      simp only [Pi.neg_apply] at h3
      linarith
    have h3 := finsum_finrank_bigradedHomology_zero_of_unique M A (A genMinus) genMinus
      (eq_iff_eq_genMinus rfl hne.symm)
    have h4 : ∀ x, A x ≠ -A genMinus := by
      intro x hx'
      have h5 := congrFun hx' 0
      simp only [Pi.neg_apply] at h5
      rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;> linarith
    have h5 := finsum_finrank_bigradedHomology_of_forall_ne 0 M A (-A genMinus) h4
    rw [← hsym, h3] at h5
    exact one_ne_zero h5

/-- **The gradings of the bigon complex.**  For the line and the punctured circle with one pair
of basepoints, `w` in the bigon and `z` off it, `∂⁻` sends the generator `-1` to `U` times the
generator `1`, and the Maslov grading and the Alexander grading are determined: the generator
`1` has bidegree `(0, 1/2)` and the generator `-1` has bidegree `(-1, -1/2)`. -/
theorem isGrading_bigon_iff (hw : ‖w 0‖ < 1) (hwi : 0 < (w 0).im)
    (hz : ‖z 0‖ < 1 ∧ (z 0).im < 0 ∨ 1 < ‖z 0‖ ∧ (z 0).im ≠ 0) :
    IsGrading.model q₁ realAxis puncturedCircle w z standardStructure id M A ↔
      M genPlus = 0 ∧ M genMinus = -1 ∧ A genPlus 0 = 1 / 2 ∧ A genMinus 0 = -(1 / 2) := by
  constructor
  · intro h
    have h1 := maslov_genPlus_of_isGrading_bigon hw hwi h
    have h2 := maslov_sub_of_isGrading_bigon hw hwi h
    have h3 := alexander_genPlus_of_isGrading_bigon hw hwi hz h
    have h4 := alexander_sub_of_isGrading_bigon hw hwi hz h
    exact ⟨h1, by linarith, h3, by linarith⟩
  · rintro ⟨hMp, hMm, hAp, hAm⟩
    have hext : ∀ s t : Fin 1 → ℚ, s 0 = t 0 → s = t := fun s t h => funext fun i => by
      rw [Subsingleton.elim i 0]
      exact h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y φ μ nw hμ hn
      have hn0 := hn 0
      have hsum : maslovDifference μ nw = μ - 2 * nw 0 := by simp [maslovDifference]
      rw [hsum]
      rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
        rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
      · rw [(hasClassMaslovIndex_same_iff (-1) φ μ).1 hμ,
          eq_zero_of_hasClassMultiplicity_same hw hwi hn0]
        simp
      · rw [(hasClassMaslovIndex_bigon_iff φ μ).1 hμ,
          eq_one_of_hasClassMultiplicity_bigon hw hwi hn0, hMp, hMm]
        norm_num
      · rw [(hasClassMaslovIndex_reversed_iff φ μ).1 hμ,
          eq_neg_one_of_hasClassMultiplicity_reversed hw hwi hn0, hMp, hMm]
        norm_num
      · rw [(hasClassMaslovIndex_same_iff 1 φ μ).1 hμ,
          eq_zero_of_hasClassMultiplicity_same hw hwi hn0]
        simp
    · intro x y φ j nw nz hnw hnz
      obtain rfl : j = 0 := Subsingleton.elim j 0
      have h1 := hnw 0 rfl
      have h2 := hnz 0 rfl
      rw [alexanderDifference_id]
      rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
        rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
      · rw [eq_zero_of_hasClassMultiplicity_same hw hwi h1,
          eq_zero_of_hasClassMultiplicity_off hz h2]
        simp
      · rw [eq_one_of_hasClassMultiplicity_bigon hw hwi h1,
          eq_zero_of_hasClassMultiplicity_off hz h2, hAp, hAm]
        norm_num
      · rw [eq_neg_one_of_hasClassMultiplicity_reversed hw hwi h1,
          eq_zero_of_hasClassMultiplicity_off hz h2, hAp, hAm]
        norm_num
      · rw [eq_zero_of_hasClassMultiplicity_same hw hwi h1,
          eq_zero_of_hasClassMultiplicity_off hz h2]
        simp
    · refine ⟨Finsupp.single genPlus 1, ?_, minusDifferential_genPlus w,
        single_genPlus_notMem_range hw hwi⟩
      have h1 := single_one_mem_maslovPiece (l := 1) M genPlus
      rwa [hMp] at h1
    · intro e he c hc _
      have hc0 : c = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hne
        rw [Finsupp.zero_apply] at hx
        obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hx)
        have h2 := (mem_maslovPiece_iff M e c).mp hc x m hm
        have h3 : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
        rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
        · rw [hMm] at h2
          linarith
        · rw [hMp] at h2
          linarith
      rw [hc0]
      exact Submodule.zero_mem _
    · intro s
      rw [hatFloerDifferential_eq_zero_of_inside hw hwi, alexanderReflection_id]
      have hpm : A genPlus ≠ A genMinus := fun e => by
        have h1 := congrFun e 0
        rw [hAp, hAm] at h1
        norm_num at h1
      by_cases hs1 : s 0 = 1 / 2
      · have e1 : A genPlus = s := hext _ _ (by rw [hAp, hs1])
        have e2 : A genMinus = -s := hext _ _ (by rw [Pi.neg_apply, hAm, hs1])
        rw [finsum_finrank_bigradedHomology_zero_of_unique M A s genPlus
            (eq_iff_eq_genPlus e1 (e1 ▸ hpm.symm)),
          finsum_finrank_bigradedHomology_zero_of_unique M A (-s) genMinus
            (eq_iff_eq_genMinus e2 (e2 ▸ hpm))]
      · by_cases hs2 : s 0 = -(1 / 2)
        · have e1 : A genMinus = s := hext _ _ (by rw [hAm, hs2])
          have e2 : A genPlus = -s := hext _ _ (by rw [Pi.neg_apply, hAp, hs2, neg_neg])
          rw [finsum_finrank_bigradedHomology_zero_of_unique M A s genMinus
              (eq_iff_eq_genMinus e1 (e1 ▸ hpm)),
            finsum_finrank_bigradedHomology_zero_of_unique M A (-s) genPlus
              (eq_iff_eq_genPlus e2 (e2 ▸ hpm.symm))]
        · have h1 : ∀ x, A x ≠ s := by
            intro x hx
            have h2 := congrFun hx 0
            rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
            · exact hs2 (by rw [← h2, hAm])
            · exact hs1 (by rw [← h2, hAp])
          have h2 : ∀ x, A x ≠ -s := by
            intro x hx
            have h3 := congrFun hx 0
            rw [Pi.neg_apply] at h3
            rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
            · exact hs1 (by rw [hAm] at h3; linarith)
            · exact hs2 (by rw [hAp] at h3; linarith)
          rw [finsum_finrank_bigradedHomology_of_forall_ne 0 M A s h1,
            finsum_finrank_bigradedHomology_of_forall_ne 0 M A (-s) h2]

/-- Value (the hat homology of the bigon complex).  With `w` in the bigon and `z` off it the
differential of the hat complex vanishes, and the hat homology has dimension one in the
bidegree `(0, 1/2)` of the generator `1` and in the bidegree `(-1, -1/2)` of the generator `-1`,
and is zero in every other bidegree. -/
theorem finrank_hatHomology_bigon (hw : ‖w 0‖ < 1) (hwi : 0 < (w 0).im)
    (hz : ‖z 0‖ < 1 ∧ (z 0).im < 0 ∨ 1 < ‖z 0‖ ∧ (z 0).im ≠ 0)
    (h : IsGrading.model q₁ realAxis puncturedCircle w z standardStructure id M A) (e : ℤ)
    (s : Fin 1 → ℚ) :
    Module.finrank (ZMod 2) (bigradedHomology
        (hatFloerDifferential q₁ realAxis puncturedCircle w z standardStructure) M A e s) =
      (if e = 0 ∧ s 0 = 1 / 2 then 1 else 0) + (if e = -1 ∧ s 0 = -(1 / 2) then 1 else 0) := by
  obtain ⟨hMp, hMm, hAp, hAm⟩ := (isGrading_bigon_iff hw hwi hz).1 h
  have hext : ∀ t : Fin 1 → ℚ, A genPlus = t ↔ t 0 = 1 / 2 := fun t =>
    ⟨fun e => by rw [← e, hAp], fun e => funext fun i => by
      rw [Subsingleton.elim i 0, hAp, e]⟩
  have hext' : ∀ t : Fin 1 → ℚ, A genMinus = t ↔ t 0 = -(1 / 2) := fun t =>
    ⟨fun e => by rw [← e, hAm], fun e => funext fun i => by
      rw [Subsingleton.elim i 0, hAm, e]⟩
  rw [hatFloerDifferential_eq_zero_of_inside hw hwi]
  by_cases h1 : e = 0 ∧ s 0 = 1 / 2
  · have h2 : ¬ (e = -1 ∧ s 0 = -(1 / 2)) := fun h2 => by omega
    rw [if_pos h1, if_neg h2, add_zero]
    refine finrank_bigradedHomology_zero_of_unique M A e s genPlus fun x => ?_
    rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
    · exact ⟨fun hx => by omega, fun hx => (genMinus_ne_genPlus hx).elim⟩
    · exact ⟨fun _ => rfl, fun _ => ⟨by rw [hMp, h1.1], (hext s).2 h1.2⟩⟩
  · by_cases h2 : e = -1 ∧ s 0 = -(1 / 2)
    · rw [if_neg h1, if_pos h2, zero_add]
      refine finrank_bigradedHomology_zero_of_unique M A e s genMinus fun x => ?_
      rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
      · exact ⟨fun _ => rfl, fun _ => ⟨by rw [hMm, h2.1], (hext' s).2 h2.2⟩⟩
      · exact ⟨fun hx => by omega, fun hx => (genMinus_ne_genPlus hx.symm).elim⟩
    · rw [if_neg h1, if_neg h2]
      have := subsingleton_bigradedHomology
        (0 : (↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ ZMod 2) →ₗ[ZMod 2] _) M A e s
        fun x hx => by
          rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
          · exact h2 ⟨by rw [← hx.1, hMm], (hext' s).1 hx.2⟩
          · exact h1 ⟨by rw [← hx.1, hMp], (hext s).1 hx.2⟩
      exact Module.finrank_zero_of_subsingleton

end Inside

/-! ##### Two pairs of basepoints on one component, the first basepoint in the bigon -/

section TwoPairs

variable {w z : Fin 2 → ℂ} {M : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → ℤ}
  {A : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → Fin 1 → ℚ}

/-- **The gradings of the bigon complex with two pairs of basepoints on one component.**  For
the line and the punctured circle with two pairs of basepoints on the one component of a knot,
`w_1` in the bigon and `w_2`, `z_1`, `z_2` off it, `∂⁻` sends the generator `-1` to `U_1` times
the generator `1`, and the gradings are determined: the generator `1` has bidegree `(0, 0)` and
the generator `-1` has bidegree `(-1, -1)`.  The Alexander gradings are symmetric about `-1/2`,
the centre of the symmetry `s ↦ -s - (2 - 1)`, and not about zero. -/
theorem isGrading_bigon_two_pairs_iff (hw : ‖w 0‖ < 1) (hwi : 0 < (w 0).im)
    (hw' : ‖w 1‖ < 1 ∧ (w 1).im < 0 ∨ 1 < ‖w 1‖ ∧ (w 1).im ≠ 0)
    (hz : ‖z 0‖ < 1 ∧ (z 0).im < 0 ∨ 1 < ‖z 0‖ ∧ (z 0).im ≠ 0)
    (hz' : ‖z 1‖ < 1 ∧ (z 1).im < 0 ∨ 1 < ‖z 1‖ ∧ (z 1).im ≠ 0) :
    IsGrading.model q₁ realAxis puncturedCircle w z standardStructure (fun _ : Fin 2 => (0 : Fin 1))
        M A ↔
      M genPlus = 0 ∧ M genMinus = -1 ∧ A genPlus 0 = 0 ∧ A genMinus 0 = -1 := by
  have hext : ∀ s t : Fin 1 → ℚ, s 0 = t 0 → s = t := fun s t h => funext fun i => by
    rw [Subsingleton.elim i 0]
    exact h
  have hhat : hatFloerDifferential q₁ realAxis puncturedCircle w z standardStructure = 0 :=
    hatFloerDifferential_eq_zero_of_inside hw hwi
  constructor
  · intro h
    have hnw : ∀ i, HasClassMultiplicity q₁ realAxis puncturedCircle (w i) bigonClass
        ((![1, 0] : Fin 2 → ℤ) i) := by
      intro i
      fin_cases i
      · exact (hasClassMultiplicity_bigonClass_iff hw hwi 1).2 rfl
      · exact (hasClassMultiplicity_bigonClass_iff_of_off hw' 0).2 rfl
    have hnz : ∀ i, HasClassMultiplicity q₁ realAxis puncturedCircle (z i) bigonClass
        ((![0, 0] : Fin 2 → ℤ) i) := by
      intro i
      fin_cases i
      · exact (hasClassMultiplicity_bigonClass_iff_of_off hz 0).2 rfl
      · exact (hasClassMultiplicity_bigonClass_iff_of_off hz' 0).2 rfl
    have hM : M genMinus - M genPlus = -1 := by
      rw [h.1 genMinus genPlus bigonClass 1 ![1, 0]
        ((hasClassMaslovIndex_bigon_iff bigonClass 1).2 rfl) hnw, maslovDifference_two]
      simp
    have hA : A genMinus 0 - A genPlus 0 = -1 := by
      rw [h.2.1 genMinus genPlus bigonClass 0 ![1, 0] ![0, 0] (fun i _ => hnw i)
        (fun i _ => hnz i), alexanderDifference_knot]
      simp
    have hMp : M genPlus = 0 := by
      obtain ⟨-, -, ⟨c, hc, hc0, hcr⟩, hpos, -⟩ := h
      apply le_antisymm
      · by_contra hlt
        exact single_genPlus_notMem_range_two hw hwi hw' (hpos (M genPlus) (not_le.1 hlt) _
          (single_one_mem_maslovPiece M genPlus) (minusDifferential_genPlus w))
      · rw [minusDifferential_apply_two_of_off hw hwi hw', Finsupp.single_eq_zero] at hc0
        have hm : c genMinus = 0 := (mul_eq_zero.1 hc0).resolve_right (MvPolynomial.X_ne_zero 0)
        have hp : c genPlus ≠ 0 := by
          intro hp
          apply hcr
          have : c = 0 := by
            rw [eq_single_add_single c, hm, hp]
            simp
          rw [this]
          exact Submodule.zero_mem _
        obtain ⟨m, hm'⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hp)
        have h2 := (mem_maslovPiece_iff M 0 c).mp hc genPlus m hm'
        have h3 : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
        linarith
    have hAp : A genPlus 0 = 0 := by
      have hsym : ∀ s : Fin 1 → ℚ,
          ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (bigradedHomology
            (0 : (↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ ZMod 2) →ₗ[ZMod 2] _)
            M A e s) =
          ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (bigradedHomology
            (0 : (↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ ZMod 2) →ₗ[ZMod 2] _)
            M A e (fun _ => -s 0 - 1)) := fun s => by
        have h1 := h.2.2.2.2 s
        rwa [hhat, alexanderReflection_two] at h1
      have hne : A genMinus ≠ A genPlus := fun e => by
        rw [e, sub_self] at hA
        norm_num at hA
      have h1 := finsum_finrank_bigradedHomology_zero_of_unique M A (A genPlus) genPlus
        (eq_iff_eq_genPlus rfl hne)
      have h2 : ∃ x, A x = fun _ => -A genPlus 0 - 1 := by
        by_contra hcon
        push Not at hcon
        have h3 := finsum_finrank_bigradedHomology_of_forall_ne 0 M A _ hcon
        rw [← hsym, h1] at h3
        exact one_ne_zero h3
      obtain ⟨x, hx⟩ := h2
      rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
      · have h3 := congrFun hx 0
        linarith
      · exfalso
        have h0 : A genPlus 0 = -(1 / 2) := by
          have h3 := congrFun hx 0
          linarith
        have h3 := finsum_finrank_bigradedHomology_zero_of_unique M A (A genMinus) genMinus
          (eq_iff_eq_genMinus rfl hne.symm)
        have h4 : ∀ x, A x ≠ fun _ => -A genMinus 0 - 1 := by
          intro x hx'
          have h5 := congrFun hx' 0
          rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;> linarith
        have h5 := finsum_finrank_bigradedHomology_of_forall_ne 0 M A _ h4
        rw [← hsym, h3] at h5
        exact one_ne_zero h5
    exact ⟨hMp, by linarith, hAp, by linarith⟩
  · rintro ⟨hMp, hMm, hAp, hAm⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y φ μ nw hμ hn
      have hn0 := hn 0
      have hn1 := hn 1
      rw [maslovDifference_two]
      rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
        rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
      · rw [(hasClassMaslovIndex_same_iff (-1) φ μ).1 hμ,
          eq_zero_of_hasClassMultiplicity_same hw hwi hn0,
          eq_zero_of_hasClassMultiplicity_off hw' hn1]
        simp
      · rw [(hasClassMaslovIndex_bigon_iff φ μ).1 hμ,
          eq_one_of_hasClassMultiplicity_bigon hw hwi hn0,
          eq_zero_of_hasClassMultiplicity_off hw' hn1, hMp, hMm]
        norm_num
      · rw [(hasClassMaslovIndex_reversed_iff φ μ).1 hμ,
          eq_neg_one_of_hasClassMultiplicity_reversed hw hwi hn0,
          eq_zero_of_hasClassMultiplicity_off hw' hn1, hMp, hMm]
        norm_num
      · rw [(hasClassMaslovIndex_same_iff 1 φ μ).1 hμ,
          eq_zero_of_hasClassMultiplicity_same hw hwi hn0,
          eq_zero_of_hasClassMultiplicity_off hw' hn1]
        simp
    · intro x y φ j nw nz hnw hnz
      obtain rfl : j = 0 := Subsingleton.elim j 0
      have h1 := hnw 0 rfl
      have h2 := hnw 1 rfl
      have h3 := hnz 0 rfl
      have h4 := hnz 1 rfl
      rw [alexanderDifference_knot, Fin.sum_univ_two, Fin.sum_univ_two]
      rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
        rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
      · rw [eq_zero_of_hasClassMultiplicity_same hw hwi h1,
          eq_zero_of_hasClassMultiplicity_off hw' h2, eq_zero_of_hasClassMultiplicity_off hz h3,
          eq_zero_of_hasClassMultiplicity_off hz' h4]
        simp
      · rw [eq_one_of_hasClassMultiplicity_bigon hw hwi h1,
          eq_zero_of_hasClassMultiplicity_off hw' h2, eq_zero_of_hasClassMultiplicity_off hz h3,
          eq_zero_of_hasClassMultiplicity_off hz' h4, hAp, hAm]
        norm_num
      · rw [eq_neg_one_of_hasClassMultiplicity_reversed hw hwi h1,
          eq_zero_of_hasClassMultiplicity_off hw' h2, eq_zero_of_hasClassMultiplicity_off hz h3,
          eq_zero_of_hasClassMultiplicity_off hz' h4, hAp, hAm]
        norm_num
      · rw [eq_zero_of_hasClassMultiplicity_same hw hwi h1,
          eq_zero_of_hasClassMultiplicity_off hw' h2, eq_zero_of_hasClassMultiplicity_off hz h3,
          eq_zero_of_hasClassMultiplicity_off hz' h4]
        simp
    · refine ⟨Finsupp.single genPlus 1, ?_, minusDifferential_genPlus w,
        single_genPlus_notMem_range_two hw hwi hw'⟩
      have h1 := single_one_mem_maslovPiece (l := 2) M genPlus
      rwa [hMp] at h1
    · intro e he c hc _
      have hc0 : c = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hne
        rw [Finsupp.zero_apply] at hx
        obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hx)
        have h2 := (mem_maslovPiece_iff M e c).mp hc x m hm
        have h3 : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
        rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
        · rw [hMm] at h2
          linarith
        · rw [hMp] at h2
          linarith
      rw [hc0]
      exact Submodule.zero_mem _
    · intro s
      rw [hhat, alexanderReflection_two]
      have hpm : A genPlus ≠ A genMinus := fun e => by
        have h1 := congrFun e 0
        rw [hAp, hAm] at h1
        norm_num at h1
      by_cases hs1 : s 0 = 0
      · have e1 : A genPlus = s := hext _ _ (by rw [hAp, hs1])
        have e2 : A genMinus = fun _ => -s 0 - 1 := hext _ _ (by rw [hAm, hs1]; norm_num)
        rw [finsum_finrank_bigradedHomology_zero_of_unique M A s genPlus
            (eq_iff_eq_genPlus e1 (e1 ▸ hpm.symm)),
          finsum_finrank_bigradedHomology_zero_of_unique M A _ genMinus
            (eq_iff_eq_genMinus e2 (e2 ▸ hpm))]
      · by_cases hs2 : s 0 = -1
        · have e1 : A genMinus = s := hext _ _ (by rw [hAm, hs2])
          have e2 : A genPlus = fun _ => -s 0 - 1 := hext _ _ (by rw [hAp, hs2]; norm_num)
          rw [finsum_finrank_bigradedHomology_zero_of_unique M A s genMinus
              (eq_iff_eq_genMinus e1 (e1 ▸ hpm)),
            finsum_finrank_bigradedHomology_zero_of_unique M A _ genPlus
              (eq_iff_eq_genPlus e2 (e2 ▸ hpm.symm))]
        · have h1 : ∀ x, A x ≠ s := by
            intro x hx
            have h2 := congrFun hx 0
            rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
            · exact hs2 (by rw [← h2, hAm])
            · exact hs1 (by rw [← h2, hAp])
          have h2 : ∀ x, A x ≠ fun _ => -s 0 - 1 := by
            intro x hx
            have h3 := congrFun hx 0
            rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
            · exact hs1 (by rw [hAm] at h3; linarith)
            · exact hs2 (by rw [hAp] at h3; linarith)
          rw [finsum_finrank_bigradedHomology_of_forall_ne 0 M A s h1,
            finsum_finrank_bigradedHomology_of_forall_ne 0 M A _ h2]

/-- With two pairs of basepoints on the one component of a knot, `w_1 = i/2` in the bigon and
`w_2`, `z_1`, `z_2` at `-i/2`, the bigon complex has a grading with the Alexander gradings `0`
and `-1` of its two generators: they are symmetric about `-1/2`, and not about zero. -/
theorem exists_isGrading_bigon_two_pairs :
    ∃ (M : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → ℤ)
      (A : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → Fin 1 → ℚ),
      IsGrading.model q₁ realAxis puncturedCircle ![I / 2, -(I / 2)] (fun _ => -(I / 2))
        standardStructure (fun _ : Fin 2 => (0 : Fin 1)) M A ∧
      A genPlus 0 = 0 ∧ A genMinus 0 = -1 := by
  classical
  have hin : ‖(I / 2 : ℂ)‖ < 1 := by
    simp only [norm_div, norm_I]
    norm_num
  have hini : 0 < (I / 2 : ℂ).im := by simp
  have hoff : ‖(-(I / 2) : ℂ)‖ < 1 ∧ (-(I / 2) : ℂ).im < 0 ∨
      1 < ‖(-(I / 2) : ℂ)‖ ∧ (-(I / 2) : ℂ).im ≠ 0 := by
    refine Or.inl ⟨?_, ?_⟩
    · simp only [norm_neg, norm_div, norm_I]
      norm_num
    · simp
  refine ⟨fun x => if x = genPlus then 0 else -1, fun x _ => if x = genPlus then 0 else -1,
    ?_, if_pos rfl, if_neg genMinus_ne_genPlus⟩
  exact (isGrading_bigon_two_pairs_iff (w := ![I / 2, -(I / 2)]) (z := fun _ => -(I / 2))
    hin hini hoff hoff hoff).2
    ⟨if_pos rfl, if_neg genMinus_ne_genPlus, if_pos rfl, if_neg genMinus_ne_genPlus⟩

/-- Value (the hat homology of a diagram with two pairs of basepoints on one component).  For
the line and the punctured circle with two pairs of basepoints on the one component of a knot,
`w_1` in the bigon and `w_2`, `z_1`, `z_2` off it, the hat homology has dimension one in the
bidegree `(0, 0)` of the generator `1` and in the bidegree `(-1, -1)` of the generator `-1`, and
is zero in every other bidegree.  The Alexander grading has one entry, for the one component,
and not one for each of the two pairs of basepoints. -/
theorem finrank_hatLinkHomology_bigon_two_pairs (hw : ‖w 0‖ < 1) (hwi : 0 < (w 0).im)
    (hw' : ‖w 1‖ < 1 ∧ (w 1).im < 0 ∨ 1 < ‖w 1‖ ∧ (w 1).im ≠ 0)
    (hz : ‖z 0‖ < 1 ∧ (z 0).im < 0 ∨ 1 < ‖z 0‖ ∧ (z 0).im ≠ 0)
    (hz' : ‖z 1‖ < 1 ∧ (z 1).im < 0 ∨ 1 < ‖z 1‖ ∧ (z 1).im ≠ 0)
    (h : IsGrading.model q₁ realAxis puncturedCircle w z standardStructure
      (fun _ : Fin 2 => (0 : Fin 1)) M A) (e : ℤ) (s : Fin 1 → ℚ) :
    Module.finrank (ZMod 2)
        (hatLinkHomology.model q₁ realAxis puncturedCircle w z standardStructure M A e s) =
      (if e = 0 ∧ s 0 = 0 then 1 else 0) + (if e = -1 ∧ s 0 = -1 then 1 else 0) := by
  obtain ⟨hMp, hMm, hAp, hAm⟩ := (isGrading_bigon_two_pairs_iff hw hwi hw' hz hz').1 h
  have hext : ∀ t : Fin 1 → ℚ, A genPlus = t ↔ t 0 = 0 := fun t =>
    ⟨fun e => by rw [← e, hAp], fun e => funext fun i => by
      rw [Subsingleton.elim i 0, hAp, e]⟩
  have hext' : ∀ t : Fin 1 → ℚ, A genMinus = t ↔ t 0 = -1 := fun t =>
    ⟨fun e => by rw [← e, hAm], fun e => funext fun i => by
      rw [Subsingleton.elim i 0, hAm, e]⟩
  change Module.finrank (ZMod 2) (bigradedHomology
    (hatFloerDifferential q₁ realAxis puncturedCircle w z standardStructure) M A e s) = _
  rw [hatFloerDifferential_eq_zero_of_inside hw hwi]
  by_cases h1 : e = 0 ∧ s 0 = 0
  · have h2 : ¬ (e = -1 ∧ s 0 = -1) := fun h2 => by omega
    rw [if_pos h1, if_neg h2, add_zero]
    refine finrank_bigradedHomology_zero_of_unique M A e s genPlus fun x => ?_
    rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
    · exact ⟨fun hx => by omega, fun hx => (genMinus_ne_genPlus hx).elim⟩
    · exact ⟨fun _ => rfl, fun _ => ⟨by rw [hMp, h1.1], (hext s).2 h1.2⟩⟩
  · by_cases h2 : e = -1 ∧ s 0 = -1
    · rw [if_neg h1, if_pos h2, zero_add]
      refine finrank_bigradedHomology_zero_of_unique M A e s genMinus fun x => ?_
      rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
      · exact ⟨fun _ => rfl, fun _ => ⟨by rw [hMm, h2.1], (hext' s).2 h2.2⟩⟩
      · exact ⟨fun hx => by omega, fun hx => (genMinus_ne_genPlus hx.symm).elim⟩
    · rw [if_neg h1, if_neg h2]
      have := subsingleton_bigradedHomology
        (0 : (↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ ZMod 2) →ₗ[ZMod 2] _)
        M A e s fun x hx => by
          rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
          · exact h2 ⟨by rw [← hx.1, hMm], (hext' s).1 hx.2⟩
          · exact h1 ⟨by rw [← hx.1, hMp], (hext s).1 hx.2⟩
      exact Module.finrank_zero_of_subsingleton

/-- Property (the comparison of the sources, for the unknot with two pairs of basepoints).  A
diagram with `k` pairs of basepoints on the one component of a knot has the hat homology of a
diagram with one pair tensored with `k - 1` copies of `V`.  The hat homology of the unknot is
one-dimensional, in the bidegree `(0, 0)`; so the hat homology of the bigon diagram with two pairs
has, in every bidegree, the dimension of `2 - 1` copies of `V`. -/
theorem finrank_hatLinkHomology_bigon_two_pairs_eq_vSpacePower (hw : ‖w 0‖ < 1)
    (hwi : 0 < (w 0).im) (hw' : ‖w 1‖ < 1 ∧ (w 1).im < 0 ∨ 1 < ‖w 1‖ ∧ (w 1).im ≠ 0)
    (hz : ‖z 0‖ < 1 ∧ (z 0).im < 0 ∨ 1 < ‖z 0‖ ∧ (z 0).im ≠ 0)
    (hz' : ‖z 1‖ < 1 ∧ (z 1).im < 0 ∨ 1 < ‖z 1‖ ∧ (z 1).im ≠ 0)
    (h : IsGrading.model q₁ realAxis puncturedCircle w z standardStructure
      (fun _ : Fin 2 => (0 : Fin 1)) M A)
    (e : ℤ) (s : Fin 1 → ℚ) :
    Module.finrank (ZMod 2)
        (hatLinkHomology.model q₁ realAxis puncturedCircle w z standardStructure M A e s) =
      Module.finrank (ZMod 2) (vSpacePower (fun _ : Fin 1 => 2 - 1) e s) := by
  have hm : (fun _ : Fin 1 => 2 - 1) = (Pi.single 0 1 : Fin 1 → ℕ) := funext fun i => by
    rw [Subsingleton.elim i 0, Pi.single_eq_same]
  have h0 : s = 0 ↔ s 0 = 0 :=
    ⟨fun hs => by rw [hs, Pi.zero_apply], fun hs => funext fun i => by
      rw [Subsingleton.elim i 0, hs, Pi.zero_apply]⟩
  have h1 : s = -Pi.single 0 1 ↔ s 0 = -1 :=
    ⟨fun hs => by rw [hs, Pi.neg_apply, Pi.single_eq_same], fun hs => funext fun i => by
      rw [Subsingleton.elim i 0, hs, Pi.neg_apply, Pi.single_eq_same]⟩
  rw [finrank_hatLinkHomology_bigon_two_pairs hw hwi hw' hz hz' h, hm,
    finrank_vSpacePower_single 0 e s]
  simp only [h0, h1]

end TwoPairs

/-! #### A line and a punctured circle meeting at unequal angles: the corners of the index -/

/-- There is a class of Whitney disks of Maslov index one from the left corner of the cap to the
right one: the class of a disk that sweeps the cap. -/
theorem exists_hasClassMaslovIndex_cap :
    ∃ φ : WhitneyClass (torus.model q₁ chordLine) (torus.model q₁ puncturedCircle) (fun _ => capLeft)
      (fun _ => capRight), HasClassMaslovIndex q₁ chordLine puncturedCircle φ 1 :=
  ⟨Quot.mk _ ⟨planeDisk capDisk, isWhitneyDisk_planeDisk_iff.2 isWhitneyDisk_capDisk⟩,
    planeDisk capDisk, isWhitneyDisk_planeDisk_iff.2 isWhitneyDisk_capDisk, rfl,
    hasMaslovIndex_capDisk⟩

/-! #### The cap: a holomorphic disk between curves that meet at unequal angles is counted

The map `capFun (x + iy) = a(y) x + i φ(y)` of the plane, with `φ` an increasing bijection of
the real line and `a` positive, is a diffeomorphism that preserves the orientation.  It carries
the real axis to the line of imaginary part `1 / 2`, the punctured circle to itself, and the
points `-1` and `1` to the corners of the cap, where the curves meet at the angles `π / 3` and
`2π / 3`.  The almost complex structure `capStructure` is the one that it makes of
multiplication by `i`.  So the holomorphic disks of the cap, for this structure, are the images
of those of the bigon, while their Maslov indices are computed from the curves of the cap, and
need the corner term.
-/

/-- Value (the corner term enters a count).  With one basepoint `w` in the cap, the part of
the open unit disc above the line, the differential of `CF⁻` for the structure of the cap sends
the generator at the left corner to `U` times the generator at the right corner: the image of
the bigon is the one holomorphic disk of Maslov index one from the left corner, up to
translation, and it crosses the basepoint once.  Along its boundary the tangent lines of the
two curves turn by `4π / 3` only; the corner angles give the missing `2π / 3`, so the disk has
Maslov index one and is counted. -/
theorem minusDifferential_genLeft_inside {w : Fin 1 → ℂ} (hw : ‖w 0‖ < 1)
    (hwi : 1 / 2 < (w 0).im) :
    minusDifferential.model q₁ chordLine puncturedCircle w capStructure
      (Finsupp.single genLeft 1) = Finsupp.single genRight (MvPolynomial.X 0) := by
  obtain ⟨h1, h2⟩ := capInv_mem_of_mem_cap hw hwi
  have h := minusDifferential_cap w (Finsupp.single genMinus 1)
  rw [minusDifferential_genMinus_inside (w := fun i => capInv (w i)) h1 h2,
    Finsupp.domLCongr_single, Finsupp.domLCongr_single, capGeneratorEquiv_gen.1,
    capGeneratorEquiv_gen.2] at h
  exact h

/-- **The gradings of the complex of the cap.**  For the line of imaginary part `1 / 2` and the
punctured circle with one pair of basepoints, `w` in the cap and `z` off it, and for the
structure of the cap, the Maslov grading and the Alexander grading are determined: the
generator at the right corner has bidegree `(0, 1/2)` and the generator at the left corner has
bidegree `(-1, -1/2)`.  The difference of the Maslov gradings is the Maslov index one of the
disk of the cap, which the corner angles `π / 3` and `2π / 3` complete, minus twice its
multiplicity at `w`. -/
theorem isGrading_cap_iff {w z : Fin 1 → ℂ} (hw : ‖w 0‖ < 1) (hwi : 1 / 2 < (w 0).im)
    (hz : ‖z 0‖ < 1 ∧ (z 0).im < 1 / 2 ∨ 1 < ‖z 0‖ ∧ (z 0).im ≠ 1 / 2)
    (M : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) → ℤ)
    (A : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) → Fin 1 → ℚ) :
    IsGrading.model q₁ chordLine puncturedCircle w z capStructure id M A ↔
      M genRight = 0 ∧ M genLeft = -1 ∧ A genRight 0 = 1 / 2 ∧ A genLeft 0 = -(1 / 2) := by
  obtain ⟨h1, h2⟩ := capInv_mem_of_mem_cap hw hwi
  rw [isGrading_cap_iff_bigon, ← capGeneratorEquiv_gen.1, ← capGeneratorEquiv_gen.2]
  exact isGrading_bigon_iff (w := fun i => capInv (w i)) (z := fun i => capInv (z i)) h1 h2
    (capInv_mem_of_off_cap hz)

/-- Without basepoints the complex of the cap has no grading: the disk of the cap is counted,
and the homology of `CF⁻` vanishes. -/
theorem not_isGrading_cap_of_no_basepoint (w z : Fin 0 → ℂ) {r : ℕ} (comp : Fin 0 → Fin r)
    (M : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) → ℤ)
    (A : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) → Fin r → ℚ) :
    ¬ IsGrading.model q₁ chordLine puncturedCircle w z capStructure comp M A := fun h =>
  not_isGrading_bigon_of_no_basepoint _ _ comp _ _ ((isGrading_cap_iff_bigon w z comp M A).1 h)

/-- Value (a hat complex with a non-zero differential and unequal corners).  For the line of
imaginary part `1 / 2` and the punctured circle with all basepoints off the cap, the disk of
the cap is counted: the differential of the hat complex sends the generator at the left corner
to the generator at the right corner.  With gradings that put the left generator one Maslov
grading above the right one and in the same Alexander multi-grading, as the disk asks, the two
generators cancel and the hat homology vanishes in every bidegree. -/
theorem subsingleton_hatLinkHomology_cap (w z : Fin l → ℂ)
    (hw : ∀ i, ‖w i‖ < 1 ∧ (w i).im < 1 / 2 ∨ 1 < ‖w i‖ ∧ (w i).im ≠ 1 / 2)
    (hz : ∀ i, ‖z i‖ < 1 ∧ (z i).im < 1 / 2 ∨ 1 < ‖z i‖ ∧ (z i).im ≠ 1 / 2)
    {M : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) → ℤ}
    {A : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) → Fin l → ℚ}
    (hM : M genLeft = M genRight + 1) (hA : A genLeft = A genRight) (e : ℤ) (s : Fin l → ℚ) :
    Subsingleton
      (hatLinkHomology.model q₁ chordLine puncturedCircle w z capStructure M A e s) := by
  have hsub := subsingleton_hatLinkHomology_bigon (fun i => capInv (w i))
    (fun i => capInv (z i))
    (fun i => ⟨hasClassMultiplicity_bigonClass_iff_of_off (capInv_mem_of_off_cap (hw i)),
      hasClassMultiplicity_bigonClass_iff_of_off (capInv_mem_of_off_cap (hz i))⟩)
    (M := M ∘ capGeneratorEquiv) (A := A ∘ capGeneratorEquiv)
    (by rw [Function.comp_apply, Function.comp_apply, capGeneratorEquiv_gen.1,
      capGeneratorEquiv_gen.2, hM])
    (by rw [Function.comp_apply, Function.comp_apply, capGeneratorEquiv_gen.1,
      capGeneratorEquiv_gen.2, hA]) e s
  obtain ⟨f⟩ := hatLinkHomology_cap_equiv w z M A e s
  exact @Equiv.subsingleton _ _ f.symm.toEquiv hsub

/-- Value.  With `w` in the cap and `z` off it, the hat homology of the complex of the cap
has dimension one in the bidegree `(0, 1/2)` and in the bidegree `(-1, -1/2)`, and is zero in
every other bidegree. -/
theorem finrank_hatLinkHomology_cap {w z : Fin 1 → ℂ} (hw : ‖w 0‖ < 1)
    (hwi : 1 / 2 < (w 0).im)
    (hz : ‖z 0‖ < 1 ∧ (z 0).im < 1 / 2 ∨ 1 < ‖z 0‖ ∧ (z 0).im ≠ 1 / 2)
    {M : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) → ℤ}
    {A : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) → Fin 1 → ℚ}
    (h : IsGrading.model q₁ chordLine puncturedCircle w z capStructure id M A) (e : ℤ)
    (s : Fin 1 → ℚ) :
    Module.finrank (ZMod 2)
        (hatLinkHomology.model q₁ chordLine puncturedCircle w z capStructure M A e s) =
      (if e = 0 ∧ s 0 = 1 / 2 then 1 else 0) + (if e = -1 ∧ s 0 = -(1 / 2) then 1 else 0) := by
  obtain ⟨h1, h2⟩ := capInv_mem_of_mem_cap hw hwi
  obtain ⟨f⟩ := hatLinkHomology_cap_equiv w z M A e s
  rw [← f.finrank_eq]
  exact finrank_hatHomology_bigon (w := fun i => capInv (w i))
    (z := fun i => capInv (z i)) h1 h2 (capInv_mem_of_off_cap hz)
    ((isGrading_cap_iff_bigon w z id M A).1 h) e s

end Plane

/-! ### The symmetric square of the plane: curves matched crosswise

In `ℂ²`, the symmetric square of the plane by the sum and the product of a pair, take the lines
`Im w = 0` and `Im w = 2` as the first family of curves and the line `Re w = 2` and the unit
circle without the point `-i` as the second.  The two tori meet in the unordered pairs
`{1, 2 + 2i}` and `{-1, 2 + 2i}`; each of them has one point on the first line and on the circle
and the other on the second line and on the vertical line, so the curves of the two families are
matched crosswise.  Here the quotient map of the symmetric product, the determinant of the images
of two tangent vectors and the sum of two corner angles enter the Maslov index.
-/

section SymmetricSquare

open Complex Metric VietaModel

open VietaModel (vieta)

/-- Every class of Whitney disks from `{-1, 2 + 2i}` to `{1, 2 + 2i}` has Maslov index one, and
no other Maslov index. -/
theorem hasClassMaslovIndex_pair_iff
    (φ : WhitneyClass (torus.model vieta twoLines) (torus.model vieta lineAndCircle)
      (vieta ![-1, 2 + 2 * I]) (vieta ![1, 2 + 2 * I])) (μ : ℤ) :
    HasClassMaslovIndex vieta twoLines lineAndCircle φ μ ↔ μ = 1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_iff_one_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_iff_one_of_isWhitneyDisk h).2 rfl⟩

/-- There is such a class: the class of the disk `z ↦ {f z, 2 + 2i}`, for `f` the conformal map
of the closed unit disk onto the upper half of the unit disk. -/
theorem exists_hasClassMaslovIndex_pair :
    ∃ φ : WhitneyClass (torus.model vieta twoLines) (torus.model vieta lineAndCircle)
      (vieta ![-1, 2 + 2 * I]) (vieta ![1, 2 + 2 * I]),
      HasClassMaslovIndex vieta twoLines lineAndCircle φ 1 :=
  ⟨Quot.mk _ ⟨pairDisk bigonDisk (2 + 2 * I), isWhitneyDisk_pairDisk_bigonDisk⟩,
    (hasClassMaslovIndex_pair_iff _ 1).2 rfl⟩

end SymmetricSquare

/-! ### The symmetric square of the plane: a disk through the diagonal

Take the lines `Im w = 0` and `Im w = 1 / 2` as the first family of curves, and the vertical
diameter of the open unit disk and the unit circle without the point `-i` as the second.  The
point `i / 2`, on the second line and on the diameter, lies inside the upper half disk, the bigon
between the first line and the circle with the corners `±1`.  A disk from `{-1, i / 2}` to
`{1, i / 2}` whose first point sweeps the bigon while the second stays at `i / 2` passes through
the diagonal of the symmetric square, where the two points of a pair coincide and the derivative
of the quotient map is not invertible.  Along its boundary the difference of the two points
turns once around zero.  This enters the rotation of the tangent planes of the tori through the
derivative of the quotient map and adds two to the Maslov index one of the bigon.
-/

section Diagonal

open Complex Metric VietaModel

open VietaModel (vieta)

/-- There is a Whitney disk from `{-1, i / 2}` to `{1, i / 2}` that passes through the diagonal
of the symmetric square: the disk `z ↦ {f z, i / 2}`, for `f` the conformal map of the closed
unit disk onto the upper half of the unit disk, takes the value `{i / 2, i / 2}` at the point
`-1 / 7`. -/
theorem exists_isWhitneyDisk_through_diagonal :
    ∃ U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ),
      IsWhitneyDisk (torus.model vieta closeLines) (torus.model vieta diameterAndCircle)
        (vieta ![-1, I / 2]) (vieta ![1, I / 2]) U ∧
      ∃ z, U z = vieta ![I / 2, I / 2] := by
  have hz : (-(1 / 7) : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_neg]
    norm_num
  exact ⟨pairDisk bigonDisk (I / 2), isWhitneyDisk_pairDisk_bigonDisk_inside,
    ⟨-(1 / 7), hz⟩, pairDisk_bigonDisk_inside_apply rfl⟩

/-- Every class of Whitney disks from `{-1, i / 2}` to `{1, i / 2}` has Maslov index three, and
no other Maslov index: one for the bigon swept by the first point and two for the diagonal,
which the disks of the class cross because the second point lies inside the bigon. -/
theorem hasClassMaslovIndex_inside_iff
    (φ : WhitneyClass (torus.model vieta closeLines) (torus.model vieta diameterAndCircle)
      (vieta ![-1, I / 2]) (vieta ![1, I / 2])) (μ : ℤ) :
    HasClassMaslovIndex vieta closeLines diameterAndCircle φ μ ↔ μ = 3 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_inside_iff_three_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_inside_iff_three_of_isWhitneyDisk h).2 rfl⟩

/-- There is such a class: the class of the disk `z ↦ {f z, i / 2}` through the diagonal. -/
theorem exists_hasClassMaslovIndex_inside :
    ∃ φ : WhitneyClass (torus.model vieta closeLines) (torus.model vieta diameterAndCircle)
      (vieta ![-1, I / 2]) (vieta ![1, I / 2]),
      HasClassMaslovIndex vieta closeLines diameterAndCircle φ 3 :=
  ⟨Quot.mk _ ⟨pairDisk bigonDisk (I / 2), isWhitneyDisk_pairDisk_bigonDisk_inside⟩,
    (hasClassMaslovIndex_inside_iff _ 3).2 rfl⟩

end Diagonal

/-! ### The symmetric square of the plane: the sum of two corner angles

Take the line `Im w = 1 / 2`, which cuts a cap from the unit disk, and the line `Im w = 2` as
the first family of curves, and the line `Re w = 2` and the unit circle without the point `-i`
as the second.  At the pair `{e, 2 + 2i}`, for `e` one of the corners `capLeft`, `capRight` of
the cap, the corner angle is the sum of the angle from the line to the circle at `e`, which is
`π / 3` on the left and `2π / 3` on the right, and of the right angle at `2 + 2i`.  Along a disk
from the left pair to the right pair the boundary arcs contribute `4π / 3` to `2π` times the
Maslov index and the corners the remaining `2π / 3`, all of it at the point of the pair on the
first line.  The two lines are listed in both orders, so that this point is the first or the
second of the pair: a corner term taken at one of the two points only would lose it in one of
the two cases.
-/

section CornerSum

open Complex Metric PlaneModel VietaModel

open VietaModel (vieta)

/-- There is such a class: the class of the disk made of a disk of the cap and of the point
`2 + 2i`. -/
theorem exists_hasClassMaslovIndex_chordAndLine :
    ∃ φ : WhitneyClass (torus.model vieta chordAndLine) (torus.model vieta lineAndCircle)
      (vieta ![capLeft, 2 + 2 * I]) (vieta ![capRight, 2 + 2 * I]),
      HasClassMaslovIndex vieta chordAndLine lineAndCircle φ 1 :=
  ⟨Quot.mk _ ⟨pairDisk capDisk (2 + 2 * I), isWhitneyDisk_pairDisk_capDisk⟩,
    (hasClassMaslovIndex_chordAndLine_iff _ 1).2 rfl⟩

/-- There is such a class as well: the class of the same disk. -/
theorem exists_hasClassMaslovIndex_lineAndChord :
    ∃ φ : WhitneyClass (torus.model vieta lineAndChord) (torus.model vieta lineAndCircle)
      (vieta ![2 + 2 * I, capLeft]) (vieta ![2 + 2 * I, capRight]),
      HasClassMaslovIndex vieta lineAndChord lineAndCircle φ 1 :=
  ⟨Quot.mk _ ⟨pairDisk capDisk (2 + 2 * I), isWhitneyDisk_pairDisk_capDisk_swap⟩,
    (hasClassMaslovIndex_lineAndChord_iff _ 1).2 rfl⟩

end CornerSum

/-! ### The relative Maslov grading in these models

With no basepoints, the first clause of a grading says that the Maslov gradings of two
generators differ by the Maslov index of every class of Whitney disks that joins them.  So the
values of the Maslov index found above are values of the relative Maslov grading of the
complexes without basepoints: in the plane for the cap, and in the symmetric square for the
curves matched crosswise, the disk through the diagonal, the rectangle of a grid, the two
corner angles in either order of the lines, and the two caps.
-/

section RelativeGrading

open Complex Metric PlaneModel VietaModel

open VietaModel (vieta)

variable {r : ℕ} {comp : Fin 0 → Fin r}

/-- Value (the cap in the plane).  For the line `Im w = 1 / 2` and the punctured unit circle,
without basepoints, the left corner of the cap lies one Maslov grading above the right corner:
the corner angles `π / 3` and `2π / 3` enter this value. -/
theorem maslov_sub_cap {w z : Fin 0 → ℂ}
    {J : ℝ → ∀ x : Fin 1 → ℂ,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
    {M : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) → ℤ}
    {A : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) → Fin r → ℚ}
    (h : IsGrading.model q₁ chordLine puncturedCircle w z J comp M A)
    {x y : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle)}
    (hx : (x : Fin 1 → ℂ) = fun _ => capLeft) (hy : (y : Fin 1 → ℂ) = fun _ => capRight) :
    M x - M y = 1 :=
  maslov_sub_eq_of_isGrading h exists_hasClassMaslovIndex_cap hx hy

variable {J : ℝ → ∀ x : Fin 2 → ℂ,
  TangentSpace 𝓘(ℝ, Fin 2 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 2 → ℂ) x} {w z : Fin 0 → ℂ}

/-- Value (curves matched crosswise).  In the symmetric square, for the lines `Im w = 0`,
`Im w = 2` and for the line `Re w = 2` and the punctured circle, without basepoints, the pair
`{-1, 2 + 2i}` lies one Maslov grading above the pair `{1, 2 + 2i}`. -/
theorem maslov_sub_pair {M : ↥(torus.model vieta twoLines ∩ torus.model vieta lineAndCircle) → ℤ}
    {A : ↥(torus.model vieta twoLines ∩ torus.model vieta lineAndCircle) → Fin r → ℚ}
    (h : IsGrading.model vieta twoLines lineAndCircle w z J comp M A)
    {x y : ↥(torus.model vieta twoLines ∩ torus.model vieta lineAndCircle)}
    (hx : (x : Fin 2 → ℂ) = vieta ![-1, 2 + 2 * I])
    (hy : (y : Fin 2 → ℂ) = vieta ![1, 2 + 2 * I]) : M x - M y = 1 :=
  maslov_sub_eq_of_isGrading h exists_hasClassMaslovIndex_pair hx hy

/-- Value (a disk through the diagonal).  For the lines `Im w = 0`, `Im w = 1 / 2` and for the
vertical diameter of the unit disk and the punctured circle, without basepoints, the pair
`{-1, i / 2}` lies three Maslov gradings above the pair `{1, i / 2}`: one for the bigon and two
for the diagonal of the symmetric square. -/
theorem maslov_sub_inside
    {M : ↥(torus.model vieta closeLines ∩ torus.model vieta diameterAndCircle) → ℤ}
    {A : ↥(torus.model vieta closeLines ∩ torus.model vieta diameterAndCircle) → Fin r → ℚ}
    (h : IsGrading.model vieta closeLines diameterAndCircle w z J comp M A)
    {x y : ↥(torus.model vieta closeLines ∩ torus.model vieta diameterAndCircle)}
    (hx : (x : Fin 2 → ℂ) = vieta ![-1, I / 2]) (hy : (y : Fin 2 → ℂ) = vieta ![1, I / 2]) :
    M x - M y = 3 :=
  maslov_sub_eq_of_isGrading h exists_hasClassMaslovIndex_inside hx hy

/-- Value (a rectangle of a grid).  For the horizontal lines `Im w = 0`, `Im w = 1` and the
vertical lines `Re w = 0`, `Re w = 1`, without basepoints, the pair `{0, 1 + i}` of opposite
corners of the unit square lies one Maslov grading above the pair `{1, i}`. -/
theorem maslov_sub_rectangle
    {M : ↥(torus.model vieta horizontalLines ∩ torus.model vieta verticalLines) → ℤ}
    {A : ↥(torus.model vieta horizontalLines ∩ torus.model vieta verticalLines) → Fin r → ℚ}
    (h : IsGrading.model vieta horizontalLines verticalLines w z J comp M A)
    {x y : ↥(torus.model vieta horizontalLines ∩ torus.model vieta verticalLines)}
    (hx : (x : Fin 2 → ℂ) = vieta ![0, 1 + I]) (hy : (y : Fin 2 → ℂ) = vieta ![1, I]) :
    M x - M y = 1 :=
  maslov_sub_eq_of_isGrading h exists_hasClassMaslovIndex_rectangle hx hy

/-- Value (two corner angles, the cap first).  For the line `Im w = 1 / 2` of the cap and the
line `Im w = 2`, and for the line `Re w = 2` and the punctured circle, without basepoints, the
pair `{capLeft, 2 + 2i}` lies one Maslov grading above the pair `{capRight, 2 + 2i}`. -/
theorem maslov_sub_chordAndLine
    {M : ↥(torus.model vieta chordAndLine ∩ torus.model vieta lineAndCircle) → ℤ}
    {A : ↥(torus.model vieta chordAndLine ∩ torus.model vieta lineAndCircle) → Fin r → ℚ}
    (h : IsGrading.model vieta chordAndLine lineAndCircle w z J comp M A)
    {x y : ↥(torus.model vieta chordAndLine ∩ torus.model vieta lineAndCircle)}
    (hx : (x : Fin 2 → ℂ) = vieta ![capLeft, 2 + 2 * I])
    (hy : (y : Fin 2 → ℂ) = vieta ![capRight, 2 + 2 * I]) : M x - M y = 1 :=
  maslov_sub_eq_of_isGrading h exists_hasClassMaslovIndex_chordAndLine hx hy

/-- Value (two corner angles, the cap second).  With the two lines in the other order the value
is the same: the pair `{2 + 2i, capLeft}` lies one Maslov grading above the pair
`{2 + 2i, capRight}`. -/
theorem maslov_sub_lineAndChord
    {M : ↥(torus.model vieta lineAndChord ∩ torus.model vieta lineAndCircle) → ℤ}
    {A : ↥(torus.model vieta lineAndChord ∩ torus.model vieta lineAndCircle) → Fin r → ℚ}
    (h : IsGrading.model vieta lineAndChord lineAndCircle w z J comp M A)
    {x y : ↥(torus.model vieta lineAndChord ∩ torus.model vieta lineAndCircle)}
    (hx : (x : Fin 2 → ℂ) = vieta ![2 + 2 * I, capLeft])
    (hy : (y : Fin 2 → ℂ) = vieta ![2 + 2 * I, capRight]) : M x - M y = 1 :=
  maslov_sub_eq_of_isGrading h exists_hasClassMaslovIndex_lineAndChord hx hy

/-- Value (two caps at once).  For the lines `Im w = 1 / 2`, `Im w = 11 / 2` and for the
punctured unit circle and its translate by `10 + 5i`, without basepoints, the pair of the left
corners of the two caps lies two Maslov gradings above the pair of their right corners. -/
theorem maslov_sub_twoCaps {M : ↥(torus.model vieta twoChords ∩ torus.model vieta twoCircles) → ℤ}
    {A : ↥(torus.model vieta twoChords ∩ torus.model vieta twoCircles) → Fin r → ℚ}
    (h : IsGrading.model vieta twoChords twoCircles w z J comp M A)
    {x y : ↥(torus.model vieta twoChords ∩ torus.model vieta twoCircles)}
    (hx : (x : Fin 2 → ℂ) = vieta ![capLeft, 10 + 5 * I + capLeft])
    (hy : (y : Fin 2 → ℂ) = vieta ![capRight, 10 + 5 * I + capRight]) : M x - M y = 2 :=
  maslov_sub_eq_of_isGrading h exists_hasClassMaslovIndex_twoCaps hx hy

end RelativeGrading

/-! ### Classes whose Maslov index depends on the representative

The differential `∂⁻` counts a class of disks only when one is its only Maslov index and when
its multiplicity at every basepoint `w_i` is the same for all its representatives.  For the
curves of a diagram this is no condition: see `coeff_minusDifferential_single_of_plane`,
`coeff_minusDifferential_single_of_crosses` and `hatFloerDifferential_single_of_crosses`.  Here
is a family of curves for which it is one.
-/

section SeveralIndices

open Complex Metric PlaneModel

/-- Non-example (classes with several Maslov indices).  With the whole plane in place of both
curves every disk has every integer as a Maslov index.  No class has one Maslov index only, so
no class is counted and `∂⁻` vanishes, whatever the path of almost complex structures. -/
theorem minusDifferential_univ {l : ℕ} (w : Fin l → ℂ)
    (J : ℝ → ∀ x : Fin 1 → ℂ,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) :
    minusDifferential.model q₁ (fun _ => Set.univ) (fun _ => Set.univ) w J = 0 := by
  unfold minusDifferential.model
  have h : (fun x : ↥(torus.model q₁ (fun _ => Set.univ) ∩ torus.model q₁ (fun _ => Set.univ)) =>
      ∑ᶠ y : ↥(torus.model q₁ (fun _ => Set.univ) ∩ torus.model q₁ (fun _ => Set.univ)), Finsupp.single y
        (∑ᶠ k : Fin l →₀ ℕ, MvPolynomial.monomial k
          (diskCount q₁ (fun _ => Set.univ) (fun _ => Set.univ) J (x : Fin 1 → ℂ)
            (y : Fin 1 → ℂ) fun φ =>
            (∀ μ, HasClassMaslovIndex q₁ (fun _ => Set.univ) (fun _ => Set.univ) φ μ → μ = 1) ∧
              ∀ i n, HasClassMultiplicity q₁ (fun _ => Set.univ) (fun _ => Set.univ) (w i) φ n ↔
                n = k i))) = 0 := by
    funext x
    have : ∀ (y : ↥(torus.model q₁ (fun _ => Set.univ) ∩ torus.model q₁ (fun _ => Set.univ)))
        (k : Fin l →₀ ℕ),
        diskCount q₁ (fun _ => Set.univ) (fun _ => Set.univ) J (x : Fin 1 → ℂ) (y : Fin 1 → ℂ)
          (fun φ =>
            (∀ μ, HasClassMaslovIndex q₁ (fun _ => Set.univ) (fun _ => Set.univ) φ μ → μ = 1) ∧
              ∀ i n, HasClassMultiplicity q₁ (fun _ => Set.univ) (fun _ => Set.univ) (w i) φ n ↔
                n = k i) = 0 := by
      intro y k
      unfold diskCount
      refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg ?_
      rintro ⟨-, hμ, -⟩
      induction φ using Quot.ind with
      | _ uh =>
        obtain ⟨U, hU⟩ := uh
        have h0 := hμ 0 ⟨U, hU, rfl, by
          rw [← planeDisk_eval U]
          exact hasMaslovIndex_univ _ _ _ 0⟩
        exact zero_ne_one h0
    simp [this]
  rw [h, Finsupp.linearCombination_zero]

end SeveralIndices

/-! ### One generator and no disk -/

section UniqueGenerator

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d l : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  (q : (Fin d → S) → X) (a b : Fin d → Set S) (w z : Fin l → S)
  (J : ℝ → ∀ x : X,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (M : ↥(torus.model q a ∩ torus.model q b) → ℤ)
  (A : ↥(torus.model q a ∩ torus.model q b) → Fin l → ℚ)

/-- With one generator, vanishing differentials, and classes of index zero and multiplicity
zero, one pair of basepoints on every component, the gradings are exactly the zero functions:
the relative formulas leave the two additive constants free, and the two normalisations fix
them. -/
theorem isGrading_iff_of_unique_generator [Unique ↥(torus.model q a ∩ torus.model q b)]
    (hminus : minusDifferential.model q a b w J = 0)
    (hhat : hatFloerDifferential q a b w z J = 0)
    (hindex : ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)) (μ : ℤ),
      HasClassMaslovIndex q a b φ μ → μ = 0)
    (hmult : ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)) (i : Fin l) (n : ℤ),
      HasClassMultiplicity q a b (w i) φ n ∨ HasClassMultiplicity q a b (z i) φ n → n = 0) :
    IsGrading.model q a b w z J id M A ↔ M = 0 ∧ A = 0 := by
  classical
  have hx₀ : (Finsupp.single (default : ↥(torus.model q a ∩ torus.model q b)) 1 :
      ↥(torus.model q a ∩ torus.model q b) →₀ MvPolynomial (Fin l) (ZMod 2)) ≠ 0 := by
    rw [Ne, Finsupp.single_eq_zero]
    exact one_ne_zero
  have hpos : ∀ (N : ↥(torus.model q a ∩ torus.model q b) → ℤ) (e : ℤ)
      (c : ↥(torus.model q a ∩ torus.model q b) →₀ MvPolynomial (Fin l) (ZMod 2)),
      c ∈ maslovPiece N e → c ≠ 0 → e ≤ N default := by
    intro N e c hc hc0
    obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hc0
    rw [Finsupp.zero_apply] at hx
    obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hx)
    have h2 := (mem_maslovPiece_iff N e c).mp hc x m hm
    rw [Unique.eq_default x] at h2
    have h3 : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
    linarith
  unfold IsGrading.model
  rw [hminus, hhat]
  constructor
  · rintro ⟨-, -, ⟨c, hc, -, hcr⟩, htop, hsym⟩
    have hM : M default = 0 := by
      apply le_antisymm
      · by_contra hlt
        have h1 := htop (M default) (not_le.mp hlt) _ (single_one_mem_maslovPiece M default)
          (LinearMap.zero_apply _)
        rw [LinearMap.range_zero, Submodule.mem_bot] at h1
        exact hx₀ h1
      · exact hpos M 0 c hc fun h => hcr (h ▸ Submodule.zero_mem _)
    have hA : A default = 0 := by
      by_contra hne
      have h1 := finsum_finrank_bigradedHomology_zero_of_unique M A (A default) default
        fun x => by simp [Unique.eq_default x]
      have h2 := finsum_finrank_bigradedHomology_of_forall_ne
        (0 : (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2) →ₗ[ZMod 2]
          (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2)) M A
        (-(A default)) fun x hx => hne (by
          rw [Unique.eq_default x] at hx
          have h3 : (2 : ℚ) • A default = 0 := by
            rw [two_smul]
            nth_rewrite 1 [hx]
            exact neg_add_cancel _
          exact (smul_eq_zero.mp h3).resolve_left two_ne_zero)
      have h3 := hsym (A default)
      rw [alexanderReflection_id, h1, h2] at h3
      exact one_ne_zero h3
    exact ⟨funext fun x => by rw [Unique.eq_default x, hM, Pi.zero_apply],
      funext fun x => by rw [Unique.eq_default x, hA, Pi.zero_apply]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y φ μ nw hμ hw
      rw [hindex x y φ μ hμ]
      have : ∀ i, nw i = 0 := fun i => hmult x y φ i (nw i) (Or.inl (hw i))
      simp [maslovDifference, this]
    · intro x y φ j nw nz hw hz
      rw [alexanderDifference, Finset.sum_eq_zero]
      · simp
      · intro i hi
        have hij : id i = j := (Finset.mem_filter.mp hi).2
        rw [hmult x y φ i (nw i) (Or.inl (hw i hij)), hmult x y φ i (nz i) (Or.inr (hz i hij))]
        simp
    · refine ⟨Finsupp.single default 1, ?_, LinearMap.zero_apply _, ?_⟩
      · exact single_one_mem_maslovPiece
          (0 : ↥(torus.model q a ∩ torus.model q b) → ℤ) default
      · rw [LinearMap.range_zero, Submodule.mem_bot]
        exact hx₀
    · intro e he c hc _
      rw [LinearMap.range_zero, Submodule.mem_bot]
      by_contra hc0
      have := hpos 0 e c hc hc0
      simp only [Pi.zero_apply] at this
      linarith
    · intro s
      rw [alexanderReflection_id]
      by_cases hs : s = 0
      · rw [hs, neg_zero]
      · have h := fun (t : Fin l → ℚ) (ht : t ≠ 0) =>
          finsum_finrank_bigradedHomology_of_forall_ne
            (0 : (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2) →ₗ[ZMod 2]
              (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2)) 0 0 t fun x hx => ht hx.symm
        rw [h s hs, h (-s) (neg_ne_zero.mpr hs)]

end UniqueGenerator

/-! ### One-point models, and the zero-fold symmetric product -/

section OnePoint

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {l : ℕ}
  {X : Type*} [TopologicalSpace X] [Subsingleton X] [ChartedSpace (Fin 0 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ X]
  (q : (Fin 0 → S) → X) (a b : Fin 0 → Set S) (w z : Fin l → S)
  (J : ℝ → ∀ x : X,
    TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)
  (M : ↥(torus.model q a ∩ torus.model q b) → ℤ)
  (A : ↥(torus.model q a ∩ torus.model q b) → Fin l → ℚ)

/-- In every model of the zero-fold symmetric product that has one point, with one pair of
basepoints on every component, the Maslov grading and the Alexander multi-grading are the zero
functions, and no others: the relative formulas leave the two additive constants free, and the
two normalisations fix them. -/
theorem isGrading_iff_of_subsingleton : IsGrading.model q a b w z J id M A ↔ M = 0 ∧ A = 0 := by
  obtain ⟨hU⟩ := PointModel.nonempty_unique_generator q a b
  exact isGrading_iff_of_unique_generator q a b w z J M A
    (minusDifferential_of_subsingleton q a b w J) (hatFloerDifferential_of_subsingleton q a b w z J)
    (fun x y φ μ h => (PointModel.hasClassMaslovIndex_iff q a b φ μ).mp h)
    fun x y φ i n h => h.elim (PointModel.hasClassMultiplicity_iff q a b (w i) φ n).mp
      (PointModel.hasClassMultiplicity_iff q a b (z i) φ n).mp

/-- The hat homology of a one-point model with one pair of basepoints, tensored with `N` copies
of `V`, has dimension `N choose k` in the bidegree `(-k, -k)`: the summand of bidegree `(0, 0)`
is the only one of the hat homology. -/
theorem finrank_gradedTensor_vSpacePower_of_subsingleton (w z : Fin 1 → S) (N k : ℕ) :
    Module.finrank (ZMod 2) (GradedModule.GradedTensor (ZMod 2)
      (fun p : ℤ × (Fin 1 → ℚ) => hatLinkHomology.model q a b w z J 0 0 p.1 p.2)
      (fun p : ℤ × (Fin 1 → ℚ) => vSpacePower (fun _ : Fin 1 => N) p.1 p.2)
      (-(k : ℤ), fun _ => -(k : ℚ))) = N.choose k := by
  obtain ⟨hU⟩ := PointModel.nonempty_unique_generator q a b
  have hA : ∀ p : ℤ × (Fin 1 → ℚ), p ≠ 0 →
      Subsingleton (hatLinkHomology.model q a b w z J 0 0 p.1 p.2) := fun p hp =>
    subsingleton_bigradedHomology _ 0 0 p.1 p.2
      fun x hx => hp (Prod.ext hx.1.symm hx.2.symm)
  obtain ⟨f⟩ := GradedModule.GradedTensorSanity.nonempty_gradedTensor_index_equiv (ZMod 2)
    (fun p : ℤ × (Fin 1 → ℚ) => hatLinkHomology.model q a b w z J 0 0 p.1 p.2)
    (fun p : ℤ × (Fin 1 → ℚ) => vSpacePower (fun _ : Fin 1 => N) p.1 p.2) 0
    (-(k : ℤ), fun _ => -(k : ℚ)) hA
  have h1 : Module.finrank (ZMod 2) (hatLinkHomology.model q a b w z J 0 0
      (0 : ℤ × (Fin 1 → ℚ)).1 (0 : ℤ × (Fin 1 → ℚ)).2) = 1 :=
    (finrank_hatHomology_of_subsingleton q a b w z J 0 0).trans (if_pos ⟨rfl, rfl⟩)
  rw [f.finrank_eq, Module.finrank_tensorProduct, h1, one_mul, sub_zero,
    finrank_vSpacePower_knot N k]

end OnePoint

/-! ### The symmetric product itself: diagrams of genus zero -/

section GenusZeroDiagram

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {l : ℕ} (a b : Fin 0 → Set S) (w z : Fin l → S)
  (J : ℝ → ∀ x : SymmetricProductSpace S 0,
    TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)

/-- In the zero-fold symmetric product of a Riemann surface every class of Whitney disks has
Maslov index zero, and no other Maslov index. -/
theorem isMaslovIndex_genus_zero_iff {x y : SymmetricProductSpace S 0}
    (φ : WhitneyClass (torus a) (torus b) x y) (μ : ℤ) : IsMaslovIndex a b φ μ ↔ μ = 0 :=
  PointModel.hasClassMaslovIndex_iff _ a b φ μ

/-- The differential of `CF⁻` of a diagram of genus zero vanishes, whatever the basepoints and
the path of almost complex structures. -/
theorem minusDifferential_genus_zero : minusDifferential a b w J = 0 :=
  minusDifferential_of_subsingleton _ a b w J

/-- For a diagram of genus zero with one pair of basepoints on every component, the Maslov
grading and the Alexander multi-grading are the zero functions, and no others. -/
theorem isGrading_genus_zero_iff (M : ↥(torus a ∩ torus b) → ℤ)
    (A : ↥(torus a ∩ torus b) → Fin l → ℚ) :
    IsGrading a b w z J id M A ↔ M = 0 ∧ A = 0 :=
  isGrading_iff_of_subsingleton _ a b w z J M A

/-- The hat homology of a diagram of genus zero with one pair of basepoints on every component:
dimension one in the bidegree `(0, 0)` and zero in all other bidegrees. -/
theorem finrank_hatLinkHomology_genus_zero {M : ↥(torus a ∩ torus b) → ℤ}
    {A : ↥(torus a ∩ torus b) → Fin l → ℚ} (h : IsGrading a b w z J id M A) (e : ℤ)
    (s : Fin l → ℚ) :
    Module.finrank (ZMod 2) (hatLinkHomology a b w z J h e s) =
      if e = 0 ∧ s = 0 then 1 else 0 := by
  obtain ⟨rfl, rfl⟩ := (isGrading_genus_zero_iff a b w z J M A).1 h
  exact finrank_hatHomology_of_subsingleton _ a b w z J e s

/-- The hat knot Floer homology of the unknot, from its diagram of genus zero on any Riemann
surface, tensored with `N` copies of `V`, has dimension `N choose k` in the bidegree
`(-k, -k)`. -/
theorem finrank_gradedTensor_genus_zero_unknot (w z : Fin 1 → S)
    (h : IsGrading a b w z J id (0 : ↥(torus a ∩ torus b) → ℤ)
      (0 : ↥(torus a ∩ torus b) → Fin 1 → ℚ)) (N k : ℕ) :
    Module.finrank (ZMod 2) (GradedModule.GradedTensor (ZMod 2)
      (fun p : ℤ × (Fin 1 → ℚ) => hatLinkHomology a b w z J h p.1 p.2)
      (fun p : ℤ × (Fin 1 → ℚ) => vSpacePower (fun _ : Fin 1 => N) p.1 p.2)
      (-(k : ℤ), fun _ => -(k : ℚ))) = N.choose k :=
  finrank_gradedTensor_vSpacePower_of_subsingleton _ a b J w z N k

end GenusZeroDiagram

/-! ### The symmetric product itself: disks in the plane and in its symmetric square

The plane is its own first symmetric product, and `ℂ²` is the symmetric square of the plane by
the sum and the product of a pair: the quotient map `SymmetricProductSpace.mk` of the symmetric
product `Sym^d(ℂ)` is the quotient map of the model followed by a diffeomorphism of complex
manifolds.  Such a diffeomorphism carries Whitney disks to Whitney disks and classes to
classes, and it keeps the Maslov index.  So the Maslov indices found above in the two models
are the Maslov indices of the classes of disks in the symmetric products themselves.
-/

section PlaneItself

open Complex Metric PlaneModel VietaModel

open VietaModel (vieta)

/-! #### The first symmetric product of the plane -/

/-- For the real and the imaginary axis the differential of `CF⁻`, taken in the first symmetric
product of the plane itself, vanishes, whatever the basepoints and the path of almost complex
structures: no class of disks has Maslov index one. -/
theorem minusDifferential_plane_axes {l : ℕ} (w : Fin l → ℂ)
    (J : ℝ → ∀ x : SymmetricProductSpace ℂ 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) :
    minusDifferential realAxis imagAxis w J = 0 :=
  VanishingDifferential.minusDifferential_eq_zero J
    (fun x y φ hφ => one_ne_zero ((isMaslovIndex_axes_iff x.2 y.2 φ 1).mp hφ)) w

/-- In the first symmetric product of the plane, every class of Whitney disks from `{-1}` to
`{1}`, for the real axis and the unit circle without `-i`, has Maslov index one, and no other
Maslov index: the index of the bigon. -/
theorem isMaslovIndex_bigon_iff
    (φ : WhitneyClass (torus realAxis) (torus puncturedCircle)
      (SymmetricProductSpace.mk fun _ => -1) (SymmetricProductSpace.mk fun _ => 1)) (μ : ℤ) :
    IsMaslovIndex realAxis puncturedCircle φ μ ↔ μ = 1 :=
  MaslovTransport.forall_hasClassMaslovIndex_iff (CoefficientDiffeomorph.plane 1) (q := q₁)
    (CoefficientDiffeomorph.plane_apply 1) realAxis puncturedCircle hasClassMaslovIndex_bigon_iff
    (CoefficientDiffeomorph.plane_apply 1 _) (CoefficientDiffeomorph.plane_apply 1 _) φ μ

/-- There is such a class: the class of the bigon. -/
theorem exists_isMaslovIndex_bigon :
    ∃ φ : WhitneyClass (torus realAxis) (torus puncturedCircle)
      (SymmetricProductSpace.mk fun _ => -1) (SymmetricProductSpace.mk fun _ => 1),
      IsMaslovIndex realAxis puncturedCircle φ 1 :=
  MaslovTransport.exists_hasClassMaslovIndex (CoefficientDiffeomorph.plane 1) (q := q₁)
    (CoefficientDiffeomorph.plane_apply 1) realAxis puncturedCircle
    ⟨bigonClass, (hasClassMaslovIndex_bigon_iff bigonClass 1).2 rfl⟩
    (CoefficientDiffeomorph.plane_apply 1 _) (CoefficientDiffeomorph.plane_apply 1 _)

/-- In the other direction, from `{1}` to `{-1}`, every class has Maslov index minus one, and
no other Maslov index. -/
theorem isMaslovIndex_bigon_reversed_iff
    (φ : WhitneyClass (torus realAxis) (torus puncturedCircle)
      (SymmetricProductSpace.mk fun _ => 1) (SymmetricProductSpace.mk fun _ => -1)) (μ : ℤ) :
    IsMaslovIndex realAxis puncturedCircle φ μ ↔ μ = -1 :=
  MaslovTransport.forall_hasClassMaslovIndex_iff (CoefficientDiffeomorph.plane 1) (q := q₁)
    (CoefficientDiffeomorph.plane_apply 1) realAxis puncturedCircle
    hasClassMaslovIndex_reversed_iff
    (CoefficientDiffeomorph.plane_apply 1 _) (CoefficientDiffeomorph.plane_apply 1 _) φ μ

/-- From a point to itself, every class has Maslov index zero, and no other Maslov index. -/
theorem isMaslovIndex_bigon_same_iff (x : ℂ)
    (φ : WhitneyClass (torus realAxis) (torus puncturedCircle)
      (SymmetricProductSpace.mk fun _ => x) (SymmetricProductSpace.mk fun _ => x)) (μ : ℤ) :
    IsMaslovIndex realAxis puncturedCircle φ μ ↔ μ = 0 :=
  MaslovTransport.forall_hasClassMaslovIndex_iff (CoefficientDiffeomorph.plane 1) (q := q₁)
    (CoefficientDiffeomorph.plane_apply 1) realAxis puncturedCircle
    (hasClassMaslovIndex_same_iff x)
    (CoefficientDiffeomorph.plane_apply 1 _) (CoefficientDiffeomorph.plane_apply 1 _) φ μ

/-- The Maslov index depends on the class, not only on its two ends: for the unit circle and
the imaginary axis there are, in the first symmetric product of the plane, a class of Whitney
disks from `{-i}` to `{i}` whose only Maslov index is one, the class of the bigon on the side of
`1`, and a class whose only Maslov index is minus one, the class of the bigon on the side of
`-1` run backwards. -/
theorem exists_isMaslovIndex_circle :
    (∃ φ : WhitneyClass (torus unitCircle) (torus imagAxis)
        (SymmetricProductSpace.mk fun _ => -I) (SymmetricProductSpace.mk fun _ => I),
        ∀ μ, IsMaslovIndex unitCircle imagAxis φ μ ↔ μ = 1) ∧
      ∃ φ : WhitneyClass (torus unitCircle) (torus imagAxis)
        (SymmetricProductSpace.mk fun _ => -I) (SymmetricProductSpace.mk fun _ => I),
        ∀ μ, IsMaslovIndex unitCircle imagAxis φ μ ↔ μ = -1 :=
  ⟨MaslovTransport.exists_forall_hasClassMaslovIndex_iff (CoefficientDiffeomorph.plane 1)
      (q := q₁) (CoefficientDiffeomorph.plane_apply 1) unitCircle imagAxis
      ⟨rightClass, hasClassMaslovIndex_rightClass_iff⟩
      (CoefficientDiffeomorph.plane_apply 1 _) (CoefficientDiffeomorph.plane_apply 1 _),
    MaslovTransport.exists_forall_hasClassMaslovIndex_iff (CoefficientDiffeomorph.plane 1)
      (q := q₁) (CoefficientDiffeomorph.plane_apply 1) unitCircle imagAxis
      ⟨leftClass, hasClassMaslovIndex_leftClass_iff⟩
      (CoefficientDiffeomorph.plane_apply 1 _) (CoefficientDiffeomorph.plane_apply 1 _)⟩

/-- Corners with different angles, in the first symmetric product of the plane: every class of
Whitney disks from the left corner of the cap to the right one, for the line `Im w = 1 / 2` and
the unit circle without `-i`, has Maslov index one, and no other Maslov index.  The boundary
arcs give two thirds of it and the corner term one third. -/
theorem isMaslovIndex_cap_iff
    (φ : WhitneyClass (torus chordLine) (torus puncturedCircle)
      (SymmetricProductSpace.mk fun _ => capLeft) (SymmetricProductSpace.mk fun _ => capRight))
    (μ : ℤ) : IsMaslovIndex chordLine puncturedCircle φ μ ↔ μ = 1 :=
  MaslovTransport.forall_hasClassMaslovIndex_iff (CoefficientDiffeomorph.plane 1) (q := q₁)
    (CoefficientDiffeomorph.plane_apply 1) chordLine puncturedCircle hasClassMaslovIndex_cap_iff
    (CoefficientDiffeomorph.plane_apply 1 _) (CoefficientDiffeomorph.plane_apply 1 _) φ μ

/-- There is such a class: the class of a disk that sweeps the cap. -/
theorem exists_isMaslovIndex_cap :
    ∃ φ : WhitneyClass (torus chordLine) (torus puncturedCircle)
      (SymmetricProductSpace.mk fun _ => capLeft) (SymmetricProductSpace.mk fun _ => capRight),
      IsMaslovIndex chordLine puncturedCircle φ 1 :=
  MaslovTransport.exists_hasClassMaslovIndex (CoefficientDiffeomorph.plane 1) (q := q₁)
    (CoefficientDiffeomorph.plane_apply 1) chordLine puncturedCircle
    exists_hasClassMaslovIndex_cap
    (CoefficientDiffeomorph.plane_apply 1 _) (CoefficientDiffeomorph.plane_apply 1 _)

/-! #### The symmetric square of the plane -/

/-- In the symmetric square of the plane, for the lines `Im w = 0`, `Im w = 2` and for the line
`Re w = 2` and the unit circle without `-i`, every class of Whitney disks from the unordered
pair `{-1, 2 + 2i}` to `{1, 2 + 2i}` has Maslov index one, and no other Maslov index. -/
theorem isMaslovIndex_pair_iff
    (φ : WhitneyClass (torus twoLines) (torus lineAndCircle)
      (SymmetricProductSpace.mk ![-1, 2 + 2 * I]) (SymmetricProductSpace.mk ![1, 2 + 2 * I]))
    (μ : ℤ) : IsMaslovIndex twoLines lineAndCircle φ μ ↔ μ = 1 :=
  MaslovTransport.forall_hasClassMaslovIndex_iff (CoefficientDiffeomorph.square 1) (q := vieta)
    (CoefficientDiffeomorph.square_vieta 1) twoLines lineAndCircle hasClassMaslovIndex_pair_iff
    (CoefficientDiffeomorph.square_vieta 1 _) (CoefficientDiffeomorph.square_vieta 1 _) φ μ

/-- A disk through the diagonal, in the symmetric square of the plane itself: for the lines
`Im w = 0`, `Im w = 1 / 2` and for the vertical diameter of the open unit disk and the unit
circle without `-i`, every class of Whitney disks from `{-1, i / 2}` to `{1, i / 2}` has Maslov
index three, and no other Maslov index: one for the bigon and two for the diagonal. -/
theorem isMaslovIndex_inside_iff
    (φ : WhitneyClass (torus closeLines) (torus diameterAndCircle)
      (SymmetricProductSpace.mk ![-1, I / 2]) (SymmetricProductSpace.mk ![1, I / 2])) (μ : ℤ) :
    IsMaslovIndex closeLines diameterAndCircle φ μ ↔ μ = 3 :=
  MaslovTransport.forall_hasClassMaslovIndex_iff (CoefficientDiffeomorph.square 1) (q := vieta)
    (CoefficientDiffeomorph.square_vieta 1) closeLines diameterAndCircle
    hasClassMaslovIndex_inside_iff
    (CoefficientDiffeomorph.square_vieta 1 _) (CoefficientDiffeomorph.square_vieta 1 _) φ μ

/-- There is such a class: the class of a disk that passes through the diagonal. -/
theorem exists_isMaslovIndex_inside :
    ∃ φ : WhitneyClass (torus closeLines) (torus diameterAndCircle)
      (SymmetricProductSpace.mk ![-1, I / 2]) (SymmetricProductSpace.mk ![1, I / 2]),
      IsMaslovIndex closeLines diameterAndCircle φ 3 :=
  MaslovTransport.exists_hasClassMaslovIndex (CoefficientDiffeomorph.square 1) (q := vieta)
    (CoefficientDiffeomorph.square_vieta 1) closeLines diameterAndCircle
    exists_hasClassMaslovIndex_inside
    (CoefficientDiffeomorph.square_vieta 1 _) (CoefficientDiffeomorph.square_vieta 1 _)

/-- A rectangle of a grid, in the symmetric square of the plane itself: for the horizontal
lines `Im w = 0`, `Im w = 1` and the vertical lines `Re w = 0`, `Re w = 1`, every class of
Whitney disks from the pair `{0, 1 + i}` of opposite corners of the unit square to the pair
`{1, i}` has Maslov index one, and no other Maslov index. -/
theorem isMaslovIndex_rectangle_iff
    (φ : WhitneyClass (torus horizontalLines) (torus verticalLines)
      (SymmetricProductSpace.mk ![0, 1 + I]) (SymmetricProductSpace.mk ![1, I])) (μ : ℤ) :
    IsMaslovIndex horizontalLines verticalLines φ μ ↔ μ = 1 :=
  MaslovTransport.forall_hasClassMaslovIndex_iff (CoefficientDiffeomorph.square 1) (q := vieta)
    (CoefficientDiffeomorph.square_vieta 1) horizontalLines verticalLines
    hasClassMaslovIndex_rectangle_iff
    (CoefficientDiffeomorph.square_vieta 1 _) (CoefficientDiffeomorph.square_vieta 1 _) φ μ

/-- There is such a class: the class of a disk whose domain is the unit square. -/
theorem exists_isMaslovIndex_rectangle :
    ∃ φ : WhitneyClass (torus horizontalLines) (torus verticalLines)
      (SymmetricProductSpace.mk ![0, 1 + I]) (SymmetricProductSpace.mk ![1, I]),
      IsMaslovIndex horizontalLines verticalLines φ 1 :=
  MaslovTransport.exists_hasClassMaslovIndex (CoefficientDiffeomorph.square 1) (q := vieta)
    (CoefficientDiffeomorph.square_vieta 1) horizontalLines verticalLines
    exists_hasClassMaslovIndex_rectangle
    (CoefficientDiffeomorph.square_vieta 1 _) (CoefficientDiffeomorph.square_vieta 1 _)

/-- In the other direction, from `{1, i}` to `{0, 1 + i}`, every class has Maslov index minus
one, and no other Maslov index. -/
theorem isMaslovIndex_rectangle_reversed_iff
    (φ : WhitneyClass (torus horizontalLines) (torus verticalLines)
      (SymmetricProductSpace.mk ![1, I]) (SymmetricProductSpace.mk ![0, 1 + I])) (μ : ℤ) :
    IsMaslovIndex horizontalLines verticalLines φ μ ↔ μ = -1 :=
  MaslovTransport.forall_hasClassMaslovIndex_iff (CoefficientDiffeomorph.square 1) (q := vieta)
    (CoefficientDiffeomorph.square_vieta 1) horizontalLines verticalLines
    hasClassMaslovIndex_rectangle_reversed_iff
    (CoefficientDiffeomorph.square_vieta 1 _) (CoefficientDiffeomorph.square_vieta 1 _) φ μ

/-- Two caps at once, in the symmetric square of the plane itself: for the lines
`Im w = 1 / 2`, `Im w = 11 / 2` and for the unit circle without `-i` and its translate by
`10 + 5i`, every class of Whitney disks from the pair of the left corners of the two caps to
the pair of their right corners has Maslov index two, and no other Maslov index. -/
theorem isMaslovIndex_twoCaps_iff
    (φ : WhitneyClass (torus twoChords) (torus twoCircles)
      (SymmetricProductSpace.mk ![capLeft, 10 + 5 * I + capLeft])
      (SymmetricProductSpace.mk ![capRight, 10 + 5 * I + capRight])) (μ : ℤ) :
    IsMaslovIndex twoChords twoCircles φ μ ↔ μ = 2 :=
  MaslovTransport.forall_hasClassMaslovIndex_iff (CoefficientDiffeomorph.square 1) (q := vieta)
    (CoefficientDiffeomorph.square_vieta 1) twoChords twoCircles hasClassMaslovIndex_twoCaps_iff
    (CoefficientDiffeomorph.square_vieta 1 _) (CoefficientDiffeomorph.square_vieta 1 _) φ μ

/-- There is such a class: the class of the disk whose two points sweep the two caps at the
same time. -/
theorem exists_isMaslovIndex_twoCaps :
    ∃ φ : WhitneyClass (torus twoChords) (torus twoCircles)
      (SymmetricProductSpace.mk ![capLeft, 10 + 5 * I + capLeft])
      (SymmetricProductSpace.mk ![capRight, 10 + 5 * I + capRight]),
      IsMaslovIndex twoChords twoCircles φ 2 :=
  MaslovTransport.exists_hasClassMaslovIndex (CoefficientDiffeomorph.square 1) (q := vieta)
    (CoefficientDiffeomorph.square_vieta 1) twoChords twoCircles
    exists_hasClassMaslovIndex_twoCaps
    (CoefficientDiffeomorph.square_vieta 1 _) (CoefficientDiffeomorph.square_vieta 1 _)

/-! #### The bigon complex in the first symmetric product of the plane

A holomorphic diffeomorphism over the quotient maps also carries the holomorphic disks for the
complex structure of the one model to those of the other, orbit by orbit.  So the complexes of
the real axis and the punctured circle in the first symmetric product of the plane itself, for
its complex structure, are those of the plane.
-/

/-- In the first symmetric product of the plane itself, with one basepoint `w` in the bigon, the
differential of `CF⁻` for the complex structure sends the generator `{-1}` to `U` times the
generator `{1}`: the bigon is the one holomorphic disk of Maslov index one from `{-1}`, up to
translation, and it crosses the basepoint once. -/
theorem minusDifferential_sym_genMinus_inside {w : Fin 1 → ℂ} (hw : ‖w 0‖ < 1)
    (hwi : 0 < (w 0).im) :
    minusDifferential realAxis puncturedCircle w symStructure (Finsupp.single symMinus 1) =
      Finsupp.single symPlus (MvPolynomial.X 0) := by
  have h := ComplexTransport.minusDifferential_model_domLCongr (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) realAxis puncturedCircle
    (ModuliTransport.intertwines_smul_I _) w (Finsupp.single genMinus 1)
  rw [minusDifferential_genMinus_inside hw hwi, Finsupp.domLCongr_single,
    Finsupp.domLCongr_single] at h
  rw [← planeGen_genMinus, ← planeGen_genPlus]
  exact h

/-- Value, in the symmetric product itself (a hat complex with a non-zero differential).  In the
first symmetric product of the plane, for the real axis and the punctured circle with every
basepoint off the bigon, the one holomorphic disk is counted: the differential of the hat
complex sends the generator `{-1}` to the generator `{1}`.  With gradings that put the generator
`{-1}` one Maslov grading above the generator `{1}` and in the same Alexander multi-grading, as
the bigon asks, the two generators cancel and the hat homology vanishes in every bidegree. -/
theorem subsingleton_hatLinkHomology_sym_bigon {l : ℕ} (w z : Fin l → ℂ)
    (hw : ∀ i, ‖w i‖ < 1 ∧ (w i).im < 0 ∨ 1 < ‖w i‖ ∧ (w i).im ≠ 0)
    (hz : ∀ i, ‖z i‖ < 1 ∧ (z i).im < 0 ∨ 1 < ‖z i‖ ∧ (z i).im ≠ 0)
    {M : ↥(torus realAxis ∩ torus puncturedCircle) → ℤ}
    {A : ↥(torus realAxis ∩ torus puncturedCircle) → Fin l → ℚ}
    (hM : M symMinus = M symPlus + 1) (hA : A symMinus = A symPlus) (e : ℤ) (s : Fin l → ℚ) :
    Subsingleton (hatLinkHomology.model SymmetricProductSpace.mk realAxis puncturedCircle w z
      symStructure M A e s) := by
  have hsub := subsingleton_hatLinkHomology_bigon w z
    (fun i => ⟨hasClassMultiplicity_bigonClass_iff_of_off (hw i),
      hasClassMultiplicity_bigonClass_iff_of_off (hz i)⟩)
    (M := M ∘ planeGen) (A := A ∘ planeGen)
    (by rw [Function.comp_apply, Function.comp_apply, planeGen_genMinus, planeGen_genPlus, hM])
    (by rw [Function.comp_apply, Function.comp_apply, planeGen_genMinus, planeGen_genPlus, hA])
    e s
  exact @Equiv.subsingleton _ _ (ComplexTransport.hatLinkHomologyEquiv
    (CoefficientDiffeomorph.plane ω) (CoefficientDiffeomorph.plane_apply ω) realAxis
    puncturedCircle (ModuliTransport.intertwines_smul_I _) w z M A e s).symm.toEquiv hsub

/-- **The gradings of the bigon complex in the symmetric product itself.**  In the first
symmetric product of the plane, for the real axis and the punctured circle with one pair of
basepoints, `w` in the bigon and `z` off it, and for the complex structure, the Maslov grading
and the Alexander grading are determined: the generator `{1}` has bidegree `(0, 1/2)` and the
generator `{-1}` has bidegree `(-1, -1/2)`. -/
theorem isGrading_sym_bigon_iff {w z : Fin 1 → ℂ} (hw : ‖w 0‖ < 1) (hwi : 0 < (w 0).im)
    (hz : ‖z 0‖ < 1 ∧ (z 0).im < 0 ∨ 1 < ‖z 0‖ ∧ (z 0).im ≠ 0)
    (M : ↥(torus realAxis ∩ torus puncturedCircle) → ℤ)
    (A : ↥(torus realAxis ∩ torus puncturedCircle) → Fin 1 → ℚ) :
    IsGrading realAxis puncturedCircle w z symStructure id M A ↔
      M symPlus = 0 ∧ M symMinus = -1 ∧ A symPlus 0 = 1 / 2 ∧ A symMinus 0 = -(1 / 2) := by
  rw [← planeGen_genMinus, ← planeGen_genPlus]
  exact (ComplexTransport.isGrading_model_iff (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) realAxis puncturedCircle
    (ModuliTransport.intertwines_smul_I _) w z id M A).trans (isGrading_bigon_iff hw hwi hz)

/-- Without basepoints there is no grading in the symmetric product either: the bigon is
counted, and the homology of `CF⁻` vanishes. -/
theorem not_isGrading_sym_bigon_of_no_basepoint (w z : Fin 0 → ℂ) {r : ℕ}
    (comp : Fin 0 → Fin r) (M : ↥(torus realAxis ∩ torus puncturedCircle) → ℤ)
    (A : ↥(torus realAxis ∩ torus puncturedCircle) → Fin r → ℚ) :
    ¬ IsGrading realAxis puncturedCircle w z symStructure comp M A := fun h =>
  not_isGrading_bigon_of_no_basepoint w z comp _ _
    ((ComplexTransport.isGrading_model_iff (CoefficientDiffeomorph.plane ω)
      (CoefficientDiffeomorph.plane_apply ω) realAxis puncturedCircle
      (ModuliTransport.intertwines_smul_I _) w z comp M A).1 h)

/-- Value, in the symmetric product itself.  With `w` in the bigon and `z` off it, the hat
homology of the bigon complex in the first symmetric product of the plane has dimension one in
the bidegree `(0, 1/2)` and in the bidegree `(-1, -1/2)`, and is zero in every other bidegree. -/
theorem finrank_hatLinkHomology_sym_bigon {w z : Fin 1 → ℂ} (hw : ‖w 0‖ < 1)
    (hwi : 0 < (w 0).im) (hz : ‖z 0‖ < 1 ∧ (z 0).im < 0 ∨ 1 < ‖z 0‖ ∧ (z 0).im ≠ 0)
    {M : ↥(torus realAxis ∩ torus puncturedCircle) → ℤ}
    {A : ↥(torus realAxis ∩ torus puncturedCircle) → Fin 1 → ℚ}
    (h : IsGrading realAxis puncturedCircle w z symStructure id M A) (e : ℤ) (s : Fin 1 → ℚ) :
    Module.finrank (ZMod 2)
        (hatLinkHomology realAxis puncturedCircle w z symStructure h e s) =
      (if e = 0 ∧ s 0 = 1 / 2 then 1 else 0) + (if e = -1 ∧ s 0 = -(1 / 2) then 1 else 0) :=
  (ComplexTransport.finrank_hatLinkHomology_model (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) realAxis puncturedCircle
    (ModuliTransport.intertwines_smul_I _) w z M A e s).trans
    (finrank_hatHomology_bigon hw hwi hz
      ((ComplexTransport.isGrading_model_iff (CoefficientDiffeomorph.plane ω)
        (CoefficientDiffeomorph.plane_apply ω) realAxis puncturedCircle
        (ModuliTransport.intertwines_smul_I _) w z id M A).1 h) e s)

/-- **The gradings with two pairs of basepoints on one component, in the symmetric product
itself.**  In the first symmetric product of the plane, for the real axis and the punctured
circle with two pairs of basepoints on the one component of a knot, `w_1` in the bigon and
`w_2`, `z_1`, `z_2` off it, and for the complex structure, the gradings are determined: the
generator `{1}` has bidegree `(0, 0)` and the generator `{-1}` has bidegree `(-1, -1)`. -/
theorem isGrading_sym_bigon_two_pairs_iff {w z : Fin 2 → ℂ} (hw : ‖w 0‖ < 1)
    (hwi : 0 < (w 0).im) (hw' : ‖w 1‖ < 1 ∧ (w 1).im < 0 ∨ 1 < ‖w 1‖ ∧ (w 1).im ≠ 0)
    (hz : ‖z 0‖ < 1 ∧ (z 0).im < 0 ∨ 1 < ‖z 0‖ ∧ (z 0).im ≠ 0)
    (hz' : ‖z 1‖ < 1 ∧ (z 1).im < 0 ∨ 1 < ‖z 1‖ ∧ (z 1).im ≠ 0)
    (M : ↥(torus realAxis ∩ torus puncturedCircle) → ℤ)
    (A : ↥(torus realAxis ∩ torus puncturedCircle) → Fin 1 → ℚ) :
    IsGrading realAxis puncturedCircle w z symStructure (fun _ : Fin 2 => (0 : Fin 1)) M A ↔
      M symPlus = 0 ∧ M symMinus = -1 ∧ A symPlus 0 = 0 ∧ A symMinus 0 = -1 := by
  rw [← planeGen_genMinus, ← planeGen_genPlus]
  exact (ComplexTransport.isGrading_model_iff (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) realAxis puncturedCircle
    (ModuliTransport.intertwines_smul_I _) w z (fun _ : Fin 2 => (0 : Fin 1)) M A).trans
    (isGrading_bigon_two_pairs_iff hw hwi hw' hz hz')

/-- **Several pairs of basepoints on one component, in the symmetric product itself.**  For the
real axis and the punctured circle in the first symmetric product of the plane, with two pairs
of basepoints on the one component of a knot, `w_1` in the bigon and `w_2`, `z_1`, `z_2` off
it, the hat homology has dimension one in the bidegrees `(0, 0)` and `(-1, -1)` and is zero in
every other bidegree.  The Alexander grading has one entry, for the one component, and not one
for each of the two pairs of basepoints. -/
theorem finrank_hatLinkHomology_sym_bigon_two_pairs {w z : Fin 2 → ℂ} (hw : ‖w 0‖ < 1)
    (hwi : 0 < (w 0).im) (hw' : ‖w 1‖ < 1 ∧ (w 1).im < 0 ∨ 1 < ‖w 1‖ ∧ (w 1).im ≠ 0)
    (hz : ‖z 0‖ < 1 ∧ (z 0).im < 0 ∨ 1 < ‖z 0‖ ∧ (z 0).im ≠ 0)
    (hz' : ‖z 1‖ < 1 ∧ (z 1).im < 0 ∨ 1 < ‖z 1‖ ∧ (z 1).im ≠ 0)
    {M : ↥(torus realAxis ∩ torus puncturedCircle) → ℤ}
    {A : ↥(torus realAxis ∩ torus puncturedCircle) → Fin 1 → ℚ}
    (h : IsGrading realAxis puncturedCircle w z symStructure (fun _ : Fin 2 => (0 : Fin 1)) M A)
    (e : ℤ) (s : Fin 1 → ℚ) :
    Module.finrank (ZMod 2)
        (hatLinkHomology realAxis puncturedCircle w z symStructure h e s) =
      (if e = 0 ∧ s 0 = 0 then 1 else 0) + (if e = -1 ∧ s 0 = -1 then 1 else 0) :=
  (ComplexTransport.finrank_hatLinkHomology_model (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) realAxis puncturedCircle
    (ModuliTransport.intertwines_smul_I _) w z M A e s).trans
    (finrank_hatLinkHomology_bigon_two_pairs hw hwi hw' hz hz'
      ((ComplexTransport.isGrading_model_iff (CoefficientDiffeomorph.plane ω)
        (CoefficientDiffeomorph.plane_apply ω) realAxis puncturedCircle
        (ModuliTransport.intertwines_smul_I _) w z (fun _ : Fin 2 => (0 : Fin 1)) M A).1 h) e s)

/-- **The comparison of the sources, for the unknot with two pairs of basepoints.**  A diagram
with `k` pairs of basepoints on the one component of a knot has the hat homology of a diagram
with one pair tensored with `k - 1` copies of `V`, and that of the unknot is one-dimensional.
Here, in every bidegree, the hat homology of the real axis and the punctured circle in the first
symmetric product of the plane, with two pairs of basepoints on the one component, has the
dimension of `2 - 1` copies of `V`. -/
theorem finrank_hatLinkHomology_sym_bigon_two_pairs_eq_vSpacePower {w z : Fin 2 → ℂ}
    (hw : ‖w 0‖ < 1) (hwi : 0 < (w 0).im)
    (hw' : ‖w 1‖ < 1 ∧ (w 1).im < 0 ∨ 1 < ‖w 1‖ ∧ (w 1).im ≠ 0)
    (hz : ‖z 0‖ < 1 ∧ (z 0).im < 0 ∨ 1 < ‖z 0‖ ∧ (z 0).im ≠ 0)
    (hz' : ‖z 1‖ < 1 ∧ (z 1).im < 0 ∨ 1 < ‖z 1‖ ∧ (z 1).im ≠ 0)
    {M : ↥(torus realAxis ∩ torus puncturedCircle) → ℤ}
    {A : ↥(torus realAxis ∩ torus puncturedCircle) → Fin 1 → ℚ}
    (h : IsGrading realAxis puncturedCircle w z symStructure (fun _ : Fin 2 => (0 : Fin 1)) M A)
    (e : ℤ) (s : Fin 1 → ℚ) :
    Module.finrank (ZMod 2)
        (hatLinkHomology realAxis puncturedCircle w z symStructure h e s) =
      Module.finrank (ZMod 2) (vSpacePower (fun _ : Fin 1 => 2 - 1) e s) :=
  (ComplexTransport.finrank_hatLinkHomology_model (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) realAxis puncturedCircle
    (ModuliTransport.intertwines_smul_I _) w z M A e s).trans
    (finrank_hatLinkHomology_bigon_two_pairs_eq_vSpacePower hw hwi hw' hz hz'
      ((ComplexTransport.isGrading_model_iff (CoefficientDiffeomorph.plane ω)
        (CoefficientDiffeomorph.plane_apply ω) realAxis puncturedCircle
        (ModuliTransport.intertwines_smul_I _) w z (fun _ : Fin 2 => (0 : Fin 1)) M A).1 h) e s)

end PlaneItself

/-! ### The Riemann sphere: two great circles and two pairs of basepoints

A diagram of the three-sphere on the closed surface of genus zero: the real line with `∞` and
the unit circle cut the sphere into four bigons, numbered `0, 1, 2, 3` for the upper and the
lower half of the disc and of its outside.  The four bigons are the holomorphic disks of Maslov
index one, two from `-1` to `1` and two from `1` to `-1`, so every entry of a differential is a
sum over two classes. -/

section SphereCircles

open SphereMaslov

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface
  SphereMaslov.powerCharted SphereMaslov.power_isManifold SphereMaslov.power_isManifold_real

variable {w z : Fin 2 → ℂ}

/-- Value (two classes cancel).  The differential sends `1` to zero: the two bigons from `1` to
`-1` contain no `w_i`, and their two disks are `1 + 1 = 0` modulo two. -/
theorem minusDifferential_sphPlus (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1)) :
    minusDifferential.model qS realCircle SphereMaslov.unitCircle (onSphere w) sphereJ
      (Finsupp.single sphPlus 1) = 0 := by
  classical
  unfold minusDifferential.model
  rw [Finsupp.linearCombination_single, one_smul]
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  rw [Finsupp.single_eq_zero]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  rcases eq_sphMinus_or_eq_sphPlus y with rfl | rfl
  · rw [diskCount_eq_add (i := 1) (j := 2) (by decide) isWhitneyDisk_bigon_one
      isWhitneyDisk_bigon_two (fun i hi => eq_or_eq_of_pt_corner_one hi.symm)]
    simp only [minusPredicate_bigonClass_iff hw₀ hw₁, show (1 : Fin 4) ≠ 0 by decide,
      show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 3 by decide, if_false, CharTwo.add_self_eq_zero, map_zero]
  · rw [diskCount_self, map_zero]

/-- The differential of the two circles: the coefficient of `-1` times `U_1 + U_2`, at `1`. -/
theorem minusDifferential_sphere_apply (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    (c : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) →₀ MvPolynomial (Fin 2) (ZMod 2)) :
    minusDifferential.model qS realCircle SphereMaslov.unitCircle (onSphere w) sphereJ c =
      Finsupp.single sphPlus (c sphMinus * (MvPolynomial.X 0 + MvPolynomial.X 1)) := by
  have hs : ∀ (x : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle))
      (α : MvPolynomial (Fin 2) (ZMod 2)),
      Finsupp.single x α = α • Finsupp.single x (1 : MvPolynomial (Fin 2) (ZMod 2)) :=
    fun x α => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [eq_sphMinus_add_sphPlus c]
  rw [map_add, hs sphMinus, hs sphPlus, map_smul, map_smul, minusDifferential_sphMinus hw₀ hw₁,
    minusDifferential_sphPlus hw₀ hw₁, smul_zero, add_zero, Finsupp.smul_single, smul_eq_mul]

/-- Value (the homology at `U_1 = U_2 = 0`).  Every coefficient of the differential has constant
term zero, so the complex with the variables set to zero has two homology classes: in the
gradings `0` and `-1` of `isGrading_sphere_knot_iff`, the homology of the circle lowered by one,
as (8) of the source asks for two pairs of basepoints. -/
theorem constantCoeff_minusDifferential_sphere (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    (c : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) →₀ MvPolynomial (Fin 2) (ZMod 2))
    (y : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle)) :
    MvPolynomial.constantCoeff
      (minusDifferential.model qS realCircle SphereMaslov.unitCircle (onSphere w) sphereJ c y) = 0 := by
  rw [minusDifferential_sphere_apply hw₀ hw₁]
  rcases eq_sphMinus_or_eq_sphPlus y with rfl | rfl
  · rw [Finsupp.single_eq_of_ne sphMinus_ne_sphPlus, map_zero]
  · simp

/-- The three clauses on the Maslov grading, for any basepoints `z` and any components: they hold
exactly for the gradings `0` of `1` and `-1` of `-1`. -/
theorem maslov_clauses_sphere_iff (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    (M : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) → ℤ) :
    ((∀ (x y : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle))
      (φ : WhitneyClass (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle)
        (x : Fin 1 → OnePoint ℂ) (y : Fin 1 → OnePoint ℂ)) (μ : ℤ) (nw : Fin 2 → ℤ),
      HasClassMaslovIndex qS realCircle SphereMaslov.unitCircle φ μ →
      (∀ i, HasClassMultiplicity qS realCircle SphereMaslov.unitCircle (onSphere w i) φ (nw i)) →
      M x - M y = maslovDifference μ nw) ∧
    (∃ c ∈ maslovPiece M 0,
      minusDifferential.model qS realCircle SphereMaslov.unitCircle (onSphere w) sphereJ c = 0 ∧
      c ∉ LinearMap.range (minusDifferential.model qS realCircle SphereMaslov.unitCircle (onSphere w) sphereJ)) ∧
    ∀ e : ℤ, 0 < e → ∀ c ∈ maslovPiece M e,
      minusDifferential.model qS realCircle SphereMaslov.unitCircle (onSphere w) sphereJ c = 0 →
      c ∈ LinearMap.range (minusDifferential.model qS realCircle SphereMaslov.unitCircle (onSphere w) sphereJ)) ↔
      M sphPlus = 0 ∧ M sphMinus = -1 := by
  have hX : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) ≠ 0 := fun h => by
    have := congrArg (MvPolynomial.eval ![1, 0]) h
    simp at this
  have hnot : (Finsupp.single sphPlus 1 : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle)
      →₀ MvPolynomial (Fin 2) (ZMod 2)) ∉
      LinearMap.range (minusDifferential.model qS realCircle SphereMaslov.unitCircle (onSphere w) sphereJ) := by
    rintro ⟨c, hc⟩
    have h1 := congrArg (fun f : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) →₀
      MvPolynomial (Fin 2) (ZMod 2) => MvPolynomial.constantCoeff (f sphPlus)) hc
    simp only [constantCoeff_minusDifferential_sphere hw₀ hw₁, Finsupp.single_eq_same, map_one] at h1
    exact zero_ne_one h1
  constructor
  · rintro ⟨hrel, ⟨c, hc, hc0, hcr⟩, hpos⟩
    have hdiff : M sphMinus - M sphPlus = -1 := by
      rw [hrel sphMinus sphPlus (SphereMaslov.bigonClass 0 isWhitneyDisk_bigon_zero) 1 ![1, 0]
        ((SphereMaslov.hasClassMaslovIndex_bigonClass_iff isWhitneyDisk_bigon_zero 1).2 rfl)
        (Fin.forall_fin_two.2 ⟨(SphereMaslov.hasClassMultiplicity_bigonClass_iff isWhitneyDisk_bigon_zero
            hw₀.1 hw₀.2.1 hw₀.2.2 1).2 (by simp),
          (SphereMaslov.hasClassMultiplicity_bigonClass_iff isWhitneyDisk_bigon_zero
            hw₁.1 hw₁.2.1 hw₁.2.2 0).2 (by simp)⟩), maslovDifference_two]
      simp
    have hMp : M sphPlus = 0 := by
      apply le_antisymm
      · by_contra hlt
        exact hnot (hpos (M sphPlus) (not_le.1 hlt) _ (single_one_mem_maslovPiece M sphPlus)
          (minusDifferential_sphPlus hw₀ hw₁))
      · rw [minusDifferential_sphere_apply hw₀ hw₁, Finsupp.single_eq_zero] at hc0
        have hm : c sphMinus = 0 := (mul_eq_zero.1 hc0).resolve_right hX
        have hp : c sphPlus ≠ 0 := by
          intro hp
          apply hcr
          have : c = 0 := by
            rw [eq_sphMinus_add_sphPlus c, hm, hp]
            simp
          rw [this]
          exact Submodule.zero_mem _
        obtain ⟨m, hm'⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hp)
        have h2 := (mem_maslovPiece_iff M 0 c).mp hc sphPlus m hm'
        have h3 : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
        linarith
    exact ⟨hMp, by linarith⟩
  · rintro ⟨hMp, hMm⟩
    refine ⟨?_, ⟨Finsupp.single sphPlus 1, ?_, minusDifferential_sphPlus hw₀ hw₁, hnot⟩, ?_⟩
    · intro x y φ μ nw hμ hn'
      induction φ using Quot.ind with
      | _ u =>
        choose n hn using fun i => exists_turns (im_regionPoint_ne_zero i)
          (norm_regionPoint_ne_one i) u.2
        rw [maslovDifference_two, (hasClassMaslovIndex_mk_iff u.2 hn μ).1 hμ,
          eq_turns_of_hasClassMultiplicity u.2 hw₀.1 hw₀.2.1 hw₀.2.2 (hn 0) (hn' 0),
          eq_turns_of_hasClassMultiplicity u.2 hw₁.1 hw₁.2.1 hw₁.2.2 (hn 3) (hn' 1),
          turns_relation_sphere x y u.2 hn M hMp hMm, Fin.sum_univ_four]
        ring
    · simpa [hMp] using single_one_mem_maslovPiece (l := 2) M sphPlus
    · intro e he c hc _
      have hc0 : c = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hne
        rw [Finsupp.zero_apply] at hx
        obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hx)
        have h2 := (mem_maslovPiece_iff M e c).mp hc x m hm
        have h3 : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
        rcases eq_sphMinus_or_eq_sphPlus x with rfl | rfl
        · rw [hMm] at h2
          linarith
        · rw [hMp] at h2
          linarith
      rw [hc0]
      exact Submodule.zero_mem _

/-- **The gradings of a closed diagram of the unknot with two pairs of basepoints.**  With
`w_1`, `z_1`, `w_2`, `z_2` in the bigons `0`, `2`, `3`, `1` the two great circles are a diagram of
the unknot, and the gradings are determined: `1` has bidegree `(0, 0)` and `-1` has bidegree
`(-1, -1)`.  Modulo two `T^0 + T^(-1)` is the Alexander polynomial `1` of the unknot times
`1 - T^(-1)`, the normalisation (6) of the source. -/
theorem isGrading_sphere_knot_iff (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    (hz₀ : InBigon 2 (z 0)) (hz₁ : InBigon 1 (z 1))
    (M : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) → ℤ)
    (A : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) → Fin 1 → ℚ) :
    IsGrading.model qS realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) sphereJ
        (fun _ : Fin 2 => (0 : Fin 1)) M A ↔
      M sphPlus = 0 ∧ M sphMinus = -1 ∧ A sphPlus 0 = 0 ∧ A sphMinus 0 = -1 := by
  classical
  have hhat := hatFloerDifferential_sphere hw₀ hw₁ (Or.inl ⟨hz₀, hz₁⟩)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨hMp, hMm⟩ := (maslov_clauses_sphere_iff hw₀ hw₁ M).1 ⟨h1, h3, h4⟩
    have hb := isWhitneyDisk_bigon_zero
    have hA : A sphMinus 0 - A sphPlus 0 = -1 := by
      rw [h2 sphMinus sphPlus (SphereMaslov.bigonClass 0 hb) 0 ![1, 0] ![0, 0], alexanderDifference_knot]
      · simp
      · intro i _
        fin_cases i
        · exact (SphereMaslov.hasClassMultiplicity_bigonClass_iff hb hw₀.1 hw₀.2.1 hw₀.2.2 1).2 (by simp)
        · exact (SphereMaslov.hasClassMultiplicity_bigonClass_iff hb hw₁.1 hw₁.2.1 hw₁.2.2 0).2 (by simp)
      · intro i _
        fin_cases i
        · exact (SphereMaslov.hasClassMultiplicity_bigonClass_iff hb hz₀.1 hz₀.2.1 hz₀.2.2 0).2 (by simp)
        · exact (SphereMaslov.hasClassMultiplicity_bigonClass_iff hb hz₁.1 hz₁.2.1 hz₁.2.2 0).2 (by simp)
    have hMne : M sphMinus ≠ M sphPlus := by rw [hMp, hMm]; decide
    rw [hhat] at h5
    simp only [finsum_finrank_bigradedHomology_sphere A hMne, alexanderReflection_two,
      eq_iff_apply_zero] at h5
    have hsA := h5 (A sphPlus)
    have hsB := h5 (A sphMinus)
    have hAp : A sphPlus 0 = 0 := by
      by_contra hne
      rw [if_pos rfl, if_neg (by linarith : A sphMinus 0 ≠ A sphPlus 0)] at hsA
      rw [if_pos rfl, if_neg (by linarith : A sphPlus 0 ≠ A sphMinus 0)] at hsB
      split_ifs at hsA hsB <;> first | omega | exact hne (by linarith)
    exact ⟨hMp, hMm, hAp, by linarith⟩
  · rintro ⟨hMp, hMm, hAp, hAm⟩
    obtain ⟨h1, h3, h4⟩ := (maslov_clauses_sphere_iff hw₀ hw₁ M).2 ⟨hMp, hMm⟩
    refine ⟨h1, ?_, h3, h4, fun s => ?_⟩
    · intro x y φ j nw nz hnw hnz
      obtain rfl : j = 0 := Subsingleton.elim j 0
      induction φ using Quot.ind with
      | _ u =>
        choose n hn using fun i => exists_turns (im_regionPoint_ne_zero i)
          (norm_regionPoint_ne_one i) u.2
        rw [alexanderDifference_knot, Fin.sum_univ_two, Fin.sum_univ_two,
          eq_turns_of_hasClassMultiplicity u.2 hw₀.1 hw₀.2.1 hw₀.2.2 (hn 0) (hnw 0 rfl),
          eq_turns_of_hasClassMultiplicity u.2 hw₁.1 hw₁.2.1 hw₁.2.2 (hn 3) (hnw 1 rfl),
          eq_turns_of_hasClassMultiplicity u.2 hz₀.1 hz₀.2.1 hz₀.2.2 (hn 2) (hnz 0 rfl),
          eq_turns_of_hasClassMultiplicity u.2 hz₁.1 hz₁.2.1 hz₁.2.2 (hn 1) (hnz 1 rfl)]
        have hAM : ∀ v, A v 0 = (M v : ℚ) := fun v => by
          rcases eq_sphMinus_or_eq_sphPlus v with rfl | rfl <;> simp [hMp, hMm, hAp, hAm]
        rw [hAM, hAM, ← Int.cast_sub, turns_relation_sphere x y u.2 hn M hMp hMm]
        push_cast
        ring
    · have hMne : M sphMinus ≠ M sphPlus := by rw [hMp, hMm]; decide
      rw [hhat]
      simp only [finsum_finrank_bigradedHomology_sphere A hMne, alexanderReflection_two,
        eq_iff_apply_zero, hAp, hAm]
      rw [add_comm]
      congr 1 <;> refine if_congr ?_ rfl rfl <;> constructor <;> intro h <;> linarith

/-- **The gradings of a closed diagram of the two-component unlink.**  With `w_i`, `z_i` in one
bigon, `0` for the first pair and `3` for the second, both Alexander gradings vanish at both
generators and the Maslov gradings are `0` at `1` and `-1` at `-1`. -/
theorem isGrading_sphere_unlink_iff (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    (hz₀ : InBigon 0 (z 0)) (hz₁ : InBigon 3 (z 1))
    (M : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) → ℤ)
    (A : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) → Fin 2 → ℚ) :
    IsGrading.model qS realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) sphereJ id M A ↔
      M sphPlus = 0 ∧ M sphMinus = -1 ∧ A = 0 := by
  classical
  have hhat := hatFloerDifferential_sphere hw₀ hw₁ (Or.inr ⟨hz₀, hz₁⟩)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨hMp, hMm⟩ := (maslov_clauses_sphere_iff hw₀ hw₁ M).1 ⟨h1, h3, h4⟩
    have hb := isWhitneyDisk_bigon_zero
    have hA : A sphMinus = A sphPlus := funext fun j => sub_eq_zero.1 (by
      rw [h2 sphMinus sphPlus (SphereMaslov.bigonClass 0 hb) j ![1, 0] ![1, 0], alexanderDifference_id, sub_self]
      · intro i _
        fin_cases i
        · exact (SphereMaslov.hasClassMultiplicity_bigonClass_iff hb hw₀.1 hw₀.2.1 hw₀.2.2 1).2 (by simp)
        · exact (SphereMaslov.hasClassMultiplicity_bigonClass_iff hb hw₁.1 hw₁.2.1 hw₁.2.2 0).2 (by simp)
      · intro i _
        fin_cases i
        · exact (SphereMaslov.hasClassMultiplicity_bigonClass_iff hb hz₀.1 hz₀.2.1 hz₀.2.2 1).2 (by simp)
        · exact (SphereMaslov.hasClassMultiplicity_bigonClass_iff hb hz₁.1 hz₁.2.1 hz₁.2.2 0).2 (by simp))
    have hMne : M sphMinus ≠ M sphPlus := by rw [hMp, hMm]; decide
    rw [hhat] at h5
    simp only [finsum_finrank_bigradedHomology_sphere A hMne, alexanderReflection_id, hA] at h5
    have hneg : A sphPlus = -A sphPlus := by
      by_contra hne
      have := h5 (A sphPlus)
      rw [if_pos rfl, if_neg hne] at this
      omega
    have hzero : A sphPlus = 0 := funext fun i => by
      have := congrFun hneg i
      rw [Pi.neg_apply] at this
      rw [Pi.zero_apply]
      linarith
    refine ⟨hMp, hMm, funext fun x => ?_⟩
    rcases eq_sphMinus_or_eq_sphPlus x with rfl | rfl
    exacts [hA.trans hzero, hzero]
  · rintro ⟨hMp, hMm, rfl⟩
    obtain ⟨h1, h3, h4⟩ := (maslov_clauses_sphere_iff hw₀ hw₁ M).2 ⟨hMp, hMm⟩
    refine ⟨h1, ?_, h3, h4, fun s => ?_⟩
    · intro x y φ j nw nz hnw hnz
      induction φ using Quot.ind with
      | _ u =>
        choose n hn using fun i => exists_turns (im_regionPoint_ne_zero i)
          (norm_regionPoint_ne_one i) u.2
        rw [alexanderDifference_id]
        have hwz : nw j = nz j := by
          fin_cases j
          · exact (eq_turns_of_hasClassMultiplicity u.2 hw₀.1 hw₀.2.1 hw₀.2.2 (hn 0) (hnw 0 rfl)).trans
              (eq_turns_of_hasClassMultiplicity u.2 hz₀.1 hz₀.2.1 hz₀.2.2 (hn 0) (hnz 0 rfl)).symm
          · exact (eq_turns_of_hasClassMultiplicity u.2 hw₁.1 hw₁.2.1 hw₁.2.2 (hn 3) (hnw 1 rfl)).trans
              (eq_turns_of_hasClassMultiplicity u.2 hz₁.1 hz₁.2.1 hz₁.2.2 (hn 3) (hnz 1 rfl)).symm
        simp [hwz]
    · have hMne : M sphMinus ≠ M sphPlus := by rw [hMp, hMm]; decide
      rw [hhat]
      simp only [finsum_finrank_bigradedHomology_sphere _ hMne, alexanderReflection_id,
        Pi.zero_apply]
      have : (0 : Fin 2 → ℚ) = s ↔ (0 : Fin 2 → ℚ) = -s :=
        ⟨fun h => by rw [← h, neg_zero], fun h => by rw [← neg_neg s, ← h, neg_zero]⟩
      simp only [this]

/-- Value (the hat homology of the closed diagram of the unknot): dimension one in the bidegrees
`(0, 0)` and `(-1, -1)`, that of the unknot tensored with one copy of `V`. -/
theorem finrank_hatLinkHomology_sphere_knot (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    (hz₀ : InBigon 2 (z 0)) (hz₁ : InBigon 1 (z 1))
    {M : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) → ℤ}
    {A : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) → Fin 1 → ℚ}
    (h : IsGrading.model qS realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) sphereJ
      (fun _ : Fin 2 => (0 : Fin 1)) M A) (e : ℤ) (s : Fin 1 → ℚ) :
    Module.finrank (ZMod 2)
        (hatLinkHomology.model qS realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) sphereJ
          M A e s) =
      (if e = 0 ∧ s 0 = 0 then 1 else 0) + (if e = -1 ∧ s 0 = -1 then 1 else 0) := by
  obtain ⟨hMp, hMm, hAp, hAm⟩ := (isGrading_sphere_knot_iff hw₀ hw₁ hz₀ hz₁ M A).1 h
  change Module.finrank (ZMod 2) (bigradedHomology (hatFloerDifferential qS realCircle
    SphereMaslov.unitCircle (onSphere w) (onSphere z) sphereJ) M A e s) = _
  rw [hatFloerDifferential_sphere hw₀ hw₁ (Or.inl ⟨hz₀, hz₁⟩),
    finrank_bigradedHomology_sphere A (by rw [hMp, hMm]; decide) e s]
  simp only [eq_iff_apply_zero, hMp, hMm, hAp, hAm, eq_comm (b := e), eq_comm (b := s 0)]

/-! #### The two circles in the symmetric product itself -/

/-- Value, in the symmetric product itself (two classes are summed): `∂⁻{-1} = (U_1 + U_2){1}`
and `∂⁻{1} = 0` for the complex structure of `Sym¹` of the Riemann sphere. -/
theorem minusDifferential_sphere (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1)) :
    minusDifferential realCircle SphereMaslov.unitCircle (onSphere w) symSphereJ
        (Finsupp.single (sphGen sphMinus) 1) =
      Finsupp.single (sphGen sphPlus) (MvPolynomial.X 0 + MvPolynomial.X 1) ∧
    minusDifferential realCircle SphereMaslov.unitCircle (onSphere w) symSphereJ
        (Finsupp.single (sphGen sphPlus) 1) = 0 := by
  have h := fun v => ComplexTransport.minusDifferential_model_domLCongr
    (FirstPower.symmDiffeomorph (OnePoint ℂ))
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle
    (ModuliTransport.intertwines_smul_I _) (onSphere w) v
  constructor
  · have h1 := h (Finsupp.single sphMinus 1)
    rw [minusDifferential_sphMinus hw₀ hw₁, Finsupp.domLCongr_single, Finsupp.domLCongr_single]
      at h1
    exact h1
  · have h1 := h (Finsupp.single sphPlus 1)
    rw [minusDifferential_sphPlus hw₀ hw₁, Finsupp.domLCongr_single, map_zero] at h1
    exact h1

/-- The gradings of the diagram of the unknot on the sphere, in the symmetric product itself. -/
theorem isGrading_sphere_iff (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    (hz₀ : InBigon 2 (z 0)) (hz₁ : InBigon 1 (z 1))
    (M : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → ℤ)
    (A : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → Fin 1 → ℚ) :
    IsGrading realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) symSphereJ
        (fun _ : Fin 2 => (0 : Fin 1)) M A ↔
      M (sphGen sphPlus) = 0 ∧ M (sphGen sphMinus) = -1 ∧ A (sphGen sphPlus) 0 = 0 ∧
        A (sphGen sphMinus) 0 = -1 :=
  (ComplexTransport.isGrading_model_iff (FirstPower.symmDiffeomorph (OnePoint ℂ))
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle
    (ModuliTransport.intertwines_smul_I _) (onSphere w) (onSphere z)
    (fun _ : Fin 2 => (0 : Fin 1)) M A).trans (isGrading_sphere_knot_iff hw₀ hw₁ hz₀ hz₁ _ _)

/-- The gradings of the diagram of the unlink on the sphere, in the symmetric product itself. -/
theorem isGrading_sphere_unlink_sym_iff (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    (hz₀ : InBigon 0 (z 0)) (hz₁ : InBigon 3 (z 1))
    (M : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → ℤ)
    (A : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → Fin 2 → ℚ) :
    IsGrading realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) symSphereJ id M A ↔
      M (sphGen sphPlus) = 0 ∧ M (sphGen sphMinus) = -1 ∧ A = 0 := by
  refine ((ComplexTransport.isGrading_model_iff (FirstPower.symmDiffeomorph (OnePoint ℂ))
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle
    (ModuliTransport.intertwines_smul_I _) (onSphere w) (onSphere z) id M A).trans
    (isGrading_sphere_unlink_iff hw₀ hw₁ hz₀ hz₁ _ _)).trans ?_
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h => funext fun y => ?_, fun h => ?_⟩)
  · obtain ⟨x, rfl⟩ := sphGen.surjective y
    exact congrFun h x
  · subst h
    rfl

/-- The hat homology of the diagram of the unknot on the sphere, in the symmetric product
itself: `HFK` of the unknot tensored with one copy of `V`. -/
theorem finrank_hatLinkHomology_sphere (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    (hz₀ : InBigon 2 (z 0)) (hz₁ : InBigon 1 (z 1))
    {M : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → ℤ}
    {A : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → Fin 1 → ℚ}
    (h : IsGrading realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) symSphereJ
      (fun _ : Fin 2 => (0 : Fin 1)) M A) (e : ℤ) (s : Fin 1 → ℚ) :
    Module.finrank (ZMod 2)
        (hatLinkHomology realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) symSphereJ
          h e s) =
      (if e = 0 ∧ s 0 = 0 then 1 else 0) + (if e = -1 ∧ s 0 = -1 then 1 else 0) :=
  (ComplexTransport.finrank_hatLinkHomology_model (FirstPower.symmDiffeomorph (OnePoint ℂ))
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle
    (ModuliTransport.intertwines_smul_I _) (onSphere w) (onSphere z) M A e s).trans
    (finrank_hatLinkHomology_sphere_knot hw₀ hw₁ hz₀ hz₁
      ((ComplexTransport.isGrading_model_iff (FirstPower.symmDiffeomorph (OnePoint ℂ))
        (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle
        (ModuliTransport.intertwines_smul_I _) (onSphere w) (onSphere z)
        (fun _ : Fin 2 => (0 : Fin 1)) M A).1 h) e s)

/-- An example of the source's kind: basepoints `i/2`, `-2i` and `2i`, `-i/2` on the sphere give
a diagram of the unknot that has gradings. -/
theorem exists_isGrading_sphere :
    ∃ (M : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → ℤ)
      (A : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → Fin 1 → ℚ),
      IsGrading realCircle SphereMaslov.unitCircle (onSphere ![Complex.I / 2, -(2 * Complex.I)])
        (onSphere ![2 * Complex.I, -(Complex.I / 2)]) symSphereJ (fun _ : Fin 2 => (0 : Fin 1)) M A := by
  classical
  have hin : ∀ j, InBigon j (regionPoint j) := fun j =>
    ⟨im_regionPoint_ne_zero j, norm_regionPoint_ne_one j, sameRegion_regionPoint_iff.2 rfl⟩
  have hne : sphGen sphMinus ≠ sphGen sphPlus := fun h =>
    sphMinus_ne_sphPlus (sphGen.injective h)
  refine ⟨fun x => if x = sphGen sphPlus then 0 else -1,
    fun x _ => if x = sphGen sphPlus then 0 else -1, ?_⟩
  exact (isGrading_sphere_iff (hin 0) (hin 3) (hin 2) (hin 1) _ _).2
    ⟨if_pos rfl, if_neg hne, if_pos rfl, if_neg hne⟩

end SphereCircles

/-! ### The torus: the diagram of genus one of the unknot

A meridian and a longitude of the torus of two angles cross once: the diagram of genus one of
the three-sphere, which with one pair of basepoints is a diagram of the unknot. -/

section TorusDiagram

open TorusModel

variable {x₀ y₀ : ℝ}

variable (w z : Fin 1 → AngleTorus)
  (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)

/-- **The gradings of the diagram of genus one of the unknot.**  With `w`, `z` off the two
circles the Maslov grading and the Alexander grading of the one generator are zero, and no
other values are gradings. -/
theorem isGrading_angleTorus_iff (hw : OffAxes x₀ y₀ (w 0)) (hz : OffAxes x₀ y₀ (z 0))
    (M : ↥(torus (meridian (Circle.exp y₀)) ∩ torus (longitude (Circle.exp x₀))) → ℤ)
    (A : ↥(torus (meridian (Circle.exp y₀)) ∩ torus (longitude (Circle.exp x₀))) → Fin 1 → ℚ) :
    IsGrading (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) w z J id M A ↔
      M = 0 ∧ A = 0 := by
  obtain ⟨hU⟩ := generators_angleTorus_unique (x₀ := x₀) (y₀ := y₀)
  exact @isGrading_iff_of_unique_generator _ _ _ _ _ _ _ _ _ SymmetricProductSpace.mk
    (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) w z J M A hU
    (minusDifferential_angleTorus w J) (hatFloerDifferential_angleTorus w z J)
    (fun x y φ μ h => (isMaslovIndex_iff x.2 y.2 φ μ).1 h)
    fun x y φ i n h => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact h.elim (eq_zero_of_hasClassMultiplicity_angleTorus hw)
        (eq_zero_of_hasClassMultiplicity_angleTorus hz)

/-- Value (the complex `CFK⁻` of the unknot).  With the gradings of the diagram of genus one,
`U^n` times the generator lies in the Maslov grading `-2n` and in the Alexander level `s` exactly
when `-n ≤ s`, and it is a cycle and not a boundary: the filtered complex of the unknot,
`F₂[U]`. -/
theorem cfkMinus_angleTorus (hw : OffAxes x₀ y₀ (w 0)) (hz : OffAxes x₀ y₀ (z 0))
    {M : ↥(torus (meridian (Circle.exp y₀)) ∩ torus (longitude (Circle.exp x₀))) → ℤ}
    {A : ↥(torus (meridian (Circle.exp y₀)) ∩ torus (longitude (Circle.exp x₀))) → Fin 1 → ℚ}
    (h : IsGrading (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) w z J id M A)
    (x : ↥(torus (meridian (Circle.exp y₀)) ∩ torus (longitude (Circle.exp x₀)))) (n : ℕ)
    (s : Fin 1 → ℚ) :
    Finsupp.single x (MvPolynomial.monomial (Finsupp.single 0 n) 1) ∈
        maslovPiece (l := 1) M (-2 * n) ∧
      (Finsupp.single x (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) n) (1 : ZMod 2)) ∈
        alexanderLevel id A s ↔ -(n : ℚ) ≤ s 0) ∧
      minusDifferential (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) w J
        (Finsupp.single x (MvPolynomial.monomial (Finsupp.single 0 n) 1)) = 0 ∧
      Finsupp.single x (MvPolynomial.monomial (Finsupp.single 0 n) 1) ∉
        LinearMap.range
          (minusDifferential (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) w J) := by
  obtain ⟨rfl, rfl⟩ := (isGrading_angleTorus_iff w z J hw hz M A).1 h
  rw [minusDifferential_angleTorus w J, LinearMap.range_zero, Submodule.mem_bot]
  refine ⟨?_, ?_, LinearMap.zero_apply _, ?_⟩
  · rw [single_monomial_mem_maslovPiece_iff]
    simp
  · rw [single_monomial_mem_alexanderLevel_id_iff]
    simp [Fin.forall_fin_one]
  · rw [Finsupp.single_eq_zero, MvPolynomial.monomial_eq_zero]
    exact one_ne_zero

/-- Value (the hat homology of the diagram of genus one): dimension one in the bidegree `(0, 0)`
and zero elsewhere, the knot Floer homology of the unknot. -/
theorem finrank_hatLinkHomology_angleTorus (hw : OffAxes x₀ y₀ (w 0))
    (hz : OffAxes x₀ y₀ (z 0))
    {M : ↥(torus (meridian (Circle.exp y₀)) ∩ torus (longitude (Circle.exp x₀))) → ℤ}
    {A : ↥(torus (meridian (Circle.exp y₀)) ∩ torus (longitude (Circle.exp x₀))) → Fin 1 → ℚ}
    (h : IsGrading (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) w z J id M A)
    (e : ℤ) (s : Fin 1 → ℚ) :
    Module.finrank (ZMod 2)
        (hatLinkHomology (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) w z J h e s) =
      if e = 0 ∧ s = 0 then 1 else 0 := by
  obtain ⟨rfl, rfl⟩ := (isGrading_angleTorus_iff w z J hw hz M A).1 h
  obtain ⟨hU⟩ := generators_angleTorus_unique (x₀ := x₀) (y₀ := y₀)
  change Module.finrank (ZMod 2) (bigradedHomology (hatFloerDifferential SymmetricProductSpace.mk
    (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) w z J) 0 0 e s) = _
  rw [hatFloerDifferential_angleTorus w z J]
  split_ifs with h'
  · exact finrank_bigradedHomology_zero_of_unique _ _ e s default fun x =>
      iff_of_true ⟨h'.1.symm, h'.2.symm⟩ (Unique.eq_default x)
  · have := subsingleton_bigradedHomology
      (0 : (↥(torus.model SymmetricProductSpace.mk (meridian (Circle.exp y₀)) ∩
          torus.model SymmetricProductSpace.mk (longitude (Circle.exp x₀))) →₀ ZMod 2)
        →ₗ[ZMod 2] _) 0 0 e s fun x hx => h' ⟨hx.1.symm, hx.2.symm⟩
    exact Module.finrank_zero_of_subsingleton

end TorusDiagram

/-! ### Multiplicities that are not negative, and finitely many classes

The convention that a class with a negative multiplicity gives no monomial loses nothing: such a
class has no holomorphic disk. -/

section Positivity

open Metric

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface
  SphereMaslov.powerCharted SphereMaslov.power_isManifold SphereMaslov.power_isManifold_real

/-- Property (`n_p ≥ 0`, in any symmetric product).  For a path of structures that are the
complex structure at the tuples through `p`, as a nearly symmetric path is near the marked
points, a holomorphic disk with a multiplicity at `p` has one that is not negative; so when this
is the only multiplicity of its class, the class gives a monomial. -/
theorem nonneg_of_mem_moduliSpace {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (a b : Fin d → Set S)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {p : S}
    (hJ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace S d,
      p ∈ SymmetricProductSpace.points x → ∀ v : Fin d → ℂ, J s x v = Complex.I • v)
    {x y : SymmetricProductSpace S d} {φ : WhitneyClass (torus a) (torus b) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ) {n : ℤ}
    (hn : HasMultiplicity SymmetricProductSpace.mk p u n) :
    0 ≤ n ∧ HasClassMultiplicity SymmetricProductSpace.mk a b p φ n :=
  ⟨MultiplicityPositive.nonneg_of_hasMultiplicity hu.2.choose_spec.2 hJ hn,
    u, hu.2.choose, hu.2.choose_spec.1, hn⟩

open SphereMaslov in
/-- Property (`n_p ≥ 0`, on the sphere).  A class between the two great circles with a
holomorphic disk has no negative multiplicity off the circles. -/
theorem nonneg_of_moduliSpace_nonempty_sphere {x y : Fin 1 → OnePoint ℂ}
    {φ : WhitneyClass (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle) x y}
    (hne : (moduliSpace 𝓘(ℝ, Fin 1 → ℂ) sphereJ (torus.model qS realCircle)
      (torus.model qS SphereMaslov.unitCircle) x y φ).Nonempty)
    {p : ℂ} (hr : p.im ≠ 0) (hn : ‖p‖ ≠ 1) {n : ℤ}
    (hc : HasClassMultiplicity qS realCircle SphereMaslov.unitCircle (p : OnePoint ℂ) φ n) :
    0 ≤ n := by
  obtain ⟨u, -, hu, rfl, hh⟩ := hne
  obtain ⟨v, hv, hvu, hvn⟩ := hc
  exact (turns_nonneg hu hh hr
    ((turns_iff_of_class_eq hr hn hv hu hvu n).1 (turns_of_hasMultiplicity hvn))).1

open SphereMaslov in
/-- Property (the sum of the formula is finite).  Between two points only finitely many classes
of Maslov index one of the two great circles have holomorphic disks. -/
theorem finite_classes_sphere (x y : Fin 1 → OnePoint ℂ) :
    {φ : WhitneyClass (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle) x y |
      HasClassMaslovIndex qS realCircle SphereMaslov.unitCircle φ 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) sphereJ (torus.model qS realCircle)
          (torus.model qS SphereMaslov.unitCircle) x y φ).ncard ≠ 0}.Finite := by
  refine ((Set.finite_range fun i : {i : Fin 4 // IsWhitneyDisk (torus.model qS realCircle)
    (torus.model qS SphereMaslov.unitCircle) x y (bigon i)} => SphereMaslov.bigonClass i.1 i.2)).subset ?_
  rintro φ ⟨hμ, hne⟩
  obtain ⟨i, hi, -, -, rfl⟩ := exists_eq_bigonClass hμ hne
  exact ⟨⟨i, hi⟩, rfl⟩

end Positivity

/-! ### The uniqueness clauses on a Riemann surface

For two crossing families of closed curves, as in every Heegaard diagram, and basepoints off the
curves, the index and the multiplicities of a class are unique, so both differentials are the
sums of the sources.
-/

section RiemannSurfaceClasses

open CurveFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} {a b : Fin d → Circle → S} {w z : Fin l → S}

/-- Property (the index is a function of the class).  For crossing families of closed curves on
any Riemann surface every class of Whitney disks has exactly one Maslov index, whatever
representative and trivialisation are used. -/
theorem existsUnique_isMaslovIndex_of_crosses (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus fun j => Set.range (a j)) (torus fun j => Set.range (b j)) x y) :
    ∃! μ, IsMaslovIndex (fun j => Set.range (a j)) (fun j => Set.range (b j)) φ μ :=
  DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ

/-- Property (the differential of the sources).  For crossing families of curves on any Riemann
surface and basepoints off them, the coefficient of `U^k · y` in `∂⁻ x` counts the disks of the
classes of index one with multiplicity `k_i` at `w_i`, with no further condition. -/
theorem coeff_minusDifferential_single_of_crosses (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hwa : ∀ i j, w i ∉ Set.range (a j)) (hwb : ∀ i j, w i ∉ Set.range (b j))
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    [Finite ↥(torus.model SymmetricProductSpace.mk (fun j => Set.range (a j)) ∩
      torus.model SymmetricProductSpace.mk fun j => Set.range (b j))]
    (hfin : ∀ x y : ↥(torus.model SymmetricProductSpace.mk (fun j => Set.range (a j)) ∩
      torus.model SymmetricProductSpace.mk fun j => Set.range (b j)),
      (Function.support fun k : Fin l →₀ ℕ => diskCount SymmetricProductSpace.mk
        (fun j => Set.range (a j)) (fun j => Set.range (b j)) J (x : SymmetricProductSpace S d) y
        fun φ => ∀ i, HasClassMultiplicity SymmetricProductSpace.mk
          (fun j => Set.range (a j)) (fun j => Set.range (b j)) (w i) φ (k i)).Finite)
    (x y : ↥(torus.model SymmetricProductSpace.mk (fun j => Set.range (a j)) ∩
      torus.model SymmetricProductSpace.mk fun j => Set.range (b j)))
    (k : Fin l →₀ ℕ) :
    MvPolynomial.coeff k (minusDifferential (fun j => Set.range (a j))
      (fun j => Set.range (b j)) w J (Finsupp.single x 1) y) =
      diskCount SymmetricProductSpace.mk (fun j => Set.range (a j)) (fun j => Set.range (b j)) J
        (x : SymmetricProductSpace S d) y fun φ => ∀ i, HasClassMultiplicity
          SymmetricProductSpace.mk (fun j => Set.range (a j)) (fun j => Set.range (b j))
          (w i) φ (k i) := by
  have key : ∀ (x y : ↥(torus.model SymmetricProductSpace.mk (fun j => Set.range (a j)) ∩
      torus.model SymmetricProductSpace.mk fun j => Set.range (b j)))
      (k : Fin l →₀ ℕ),
      diskCount SymmetricProductSpace.mk (fun j => Set.range (a j)) (fun j => Set.range (b j)) J
        (x : SymmetricProductSpace S d) y (fun φ =>
          (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (fun j => Set.range (a j))
            (fun j => Set.range (b j)) φ μ → μ = 1) ∧
          ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk (fun j => Set.range (a j))
            (fun j => Set.range (b j)) (w i) φ n ↔ n = k i) =
      diskCount SymmetricProductSpace.mk (fun j => Set.range (a j)) (fun j => Set.range (b j)) J
        (x : SymmetricProductSpace S d) y fun φ => ∀ i, HasClassMultiplicity
          SymmetricProductSpace.mk (fun j => Set.range (a j)) (fun j => Set.range (b j))
          (w i) φ (k i) := fun x y k =>
    diskCount_congr _ _ _ J fun φ h1 => ⟨fun h i => (h.2 i _).2 rfl, fun h =>
      ⟨fun μ hμ => (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique hμ h1,
        fun i n => ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique (hwa i) (hwb i) hn (h i),
          fun hn => hn ▸ h i⟩⟩⟩
  refine (coeff_minusDifferential_single _ _ _ w J (fun x y => ?_) x y k).trans (key x y k)
  exact (hfin x y).subset fun k hk => by
    simpa only [Function.mem_support, key x y k] using hk

/-- Property (the hat differential of the sources).  For crossing families of curves on any
Riemann surface and basepoints off them, the coefficient of `y` in the hat differential of `x`
counts the disks of the classes of index one that miss every `w_i` and every `z_i`. -/
theorem hatFloerDifferential_single_of_crosses (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hwa : ∀ i j, w i ∉ Set.range (a j)) (hwb : ∀ i j, w i ∉ Set.range (b j))
    (hza : ∀ i j, z i ∉ Set.range (a j)) (hzb : ∀ i j, z i ∉ Set.range (b j))
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    [Finite ↥(torus.model SymmetricProductSpace.mk (fun j => Set.range (a j)) ∩
      torus.model SymmetricProductSpace.mk fun j => Set.range (b j))]
    (x y : ↥(torus.model SymmetricProductSpace.mk (fun j => Set.range (a j)) ∩
      torus.model SymmetricProductSpace.mk fun j => Set.range (b j))) :
    hatFloerDifferential SymmetricProductSpace.mk (fun j => Set.range (a j))
      (fun j => Set.range (b j)) w z J (Finsupp.single x 1) y =
      diskCount SymmetricProductSpace.mk (fun j => Set.range (a j)) (fun j => Set.range (b j)) J
        (x : SymmetricProductSpace S d) y fun φ => ∀ i,
          HasClassMultiplicity SymmetricProductSpace.mk (fun j => Set.range (a j))
            (fun j => Set.range (b j)) (w i) φ 0 ∧
          HasClassMultiplicity SymmetricProductSpace.mk (fun j => Set.range (a j))
            (fun j => Set.range (b j)) (z i) φ 0 := by
  classical
  have := Fintype.ofFinite ↥(torus.model SymmetricProductSpace.mk (fun j => Set.range (a j)) ∩
      torus.model SymmetricProductSpace.mk fun j => Set.range (b j))
  unfold hatFloerDifferential
  rw [Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype,
    Finsupp.finsetSum_apply, Finset.sum_eq_single y (fun v _ hv => Finsupp.single_eq_of_ne hv.symm)
      (fun h => absurd (Finset.mem_univ y) h), Finsupp.single_eq_same]
  exact diskCount_congr _ _ _ J fun φ h1 => ⟨fun h i => ⟨((h.2 i).1 _).2 rfl, ((h.2 i).2 _).2 rfl⟩,
    fun h => ⟨fun μ hμ => (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique hμ h1,
      fun i => ⟨fun n => ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique (hwa i) (hwb i) hn
          (h i).1, fun hn => hn ▸ (h i).1⟩,
        fun n => ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique (hza i) (hzb i) hn
          (h i).2, fun hn => hn ▸ (h i).2⟩⟩⟩⟩

end RiemannSurfaceClasses

/-! ### The normalisation of the Maslov grading by the homology of a torus -/

section TorusNormalisation

open MaslovNormalisation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d n r : ℕ} {a b : Fin d → Set S} {w z : Fin (n + 1) → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- Property (the normalisation of Manolescu, Ozsváth and Sarkar).  Let the complex with every `U_i`
set to zero have the homology of the torus `T^n` up to a shift, as it has for a diagram of the
three-sphere with `n + 1` basepoints `w_i`.  Then the gradings are those for which this homology is
`H_{e + n}(T^n; F₂)` in Maslov grading `e`; the clauses on the differences and on the symmetry of
the Alexander multi-grading stay. -/
theorem isGrading_iff_hasTorusHomology [Finite ↥(torus a ∩ torus b)]
    (hδ : ∀ c, minusDifferential a b w J (minusDifferential a b w J c) = 0)
    {comp : Fin (n + 1) → Fin r} {M : ↥(torus a ∩ torus b) → ℤ}
    {A : ↥(torus a ∩ torus b) → Fin r → ℚ}
    (hT : ∃ s, HasTorusHomology (hatFloerDifferential SymmetricProductSpace.mk a b w w J) M n s) :
    IsGrading a b w z J comp M A ↔
      (∀ (x y : ↥(torus a ∩ torus b))
        (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
        (nw : Fin (n + 1) → ℤ), HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ →
        (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
          M x - M y = maslovDifference μ nw) ∧
      (∀ (x y : ↥(torus a ∩ torus b))
        (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (j : Fin r)
        (nw nz : Fin (n + 1) → ℤ),
        (∀ i, comp i = j → HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
        (∀ i, comp i = j → HasClassMultiplicity SymmetricProductSpace.mk a b (z i) φ (nz i)) →
          A x j - A y j = alexanderDifference comp nw nz j) ∧
      HasTorusHomology (hatFloerDifferential SymmetricProductSpace.mk a b w w J) M n n ∧
      ∀ s : Fin r → ℚ,
        ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
            (hatLinkHomology.model SymmetricProductSpace.mk a b w z J M A e s) =
          ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
            (hatLinkHomology.model SymmetricProductSpace.mk a b w z J M A e
              (alexanderReflection comp s)) :=
  MaslovNormalisation.isGrading_iff_hasTorusHomology a b w z J hδ hT

end TorusNormalisation

end LinkComplexSanity

end HeegaardFloer
