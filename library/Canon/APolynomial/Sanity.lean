/-
Tests of the deformation variety and the A-polynomial of a knot, and of the eigenvalue set, the
deformation variety and the A-polynomial of a group with two marked elements beneath them.
-/
import Canon.APolynomial
import Canon.Algebra.NewtonPolygon
import Canon.CharacterVariety.InvariantRing
import Canon.Knot.FigureEight
import Canon.Knot.PeripheralPair.Sanity
import Canon.Lemmas.APolynomial.Basic
import Canon.Lemmas.APolynomial.CommutingPair
import Canon.Lemmas.APolynomial.Examples
import Canon.Lemmas.APolynomial.FigureEight
import Canon.Lemmas.APolynomial.GreatCircle
import Canon.Lemmas.APolynomial.Knot
import Canon.Lemmas.APolynomial.LineFactor
import Canon.Lemmas.APolynomial.Reciprocal
import Canon.Lemmas.APolynomial.TrefoilKnots
import Canon.Lemmas.AlgebraicSet.Basic
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.FigureEightPeripheral
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Mathlib.Tactic.NormNum

/-!
# Tests of the A-polynomial

* The eigenvalue set: its points have non-zero coordinates and are the pairs of eigenvalues on a
  common eigenvector; it is the image of an algebraic subset of the representation variety; for
  commuting elements it is the lift of the image of the restriction map on characters; it is
  invariant under isomorphisms, conjugation and the field automorphisms of `ℂ`; it transforms as
  expected under inversion and change of basis; it is computed for the trivial pair, for the
  groups of the unknot, of the trefoil, also with the meridian inverted as for the mirror image,
  and of the figure-eight knot, for the trefoil knot `T(2, 3)` in the 3-sphere with the meridian
  and the preferred longitude of a tube, and for the group of the torus; it contains the line of
  the abelian representations, and for the figure-eight knot the point `(-1, 1)` of the complete
  hyperbolic structure.
* The deformation variety: the smallest plane algebraic set containing the eigenvalue set, stable
  under the field automorphisms of `ℂ`, reciprocal when the two elements commute, computed for
  the trivial pair, the unknot, the trefoil, the figure-eight knot and the torus.
* The A-polynomial: every group with two chosen elements has one, and it is unique up to sign, so
  that the sides of its Newton polygon are well defined; it depends only on the eigenvalue set;
  the unknot has A-polynomial `X 0 - 1` and the trefoil `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)`, both for
  the presented group and for the knot in the 3-sphere with a peripheral pair in the sense of
  `Knot.IsPeripheralPair`; the trefoil with the meridian inverted has `(X 0 - 1) * (X 0 + X 1 ^ 6)`
  and the figure-eight knot `(X 0 - 1) * P` with
  `P = X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) + X 0 ^ 2 * X 1 ^ 4`;
  the trivial pair and the torus have A-polynomial `1`, their deformation varieties having no
  component of dimension one; several polynomials that are not A-polynomials of the unknot, of
  the trefoil or of the figure-eight knot.
* Knots in the 3-sphere (`Knot.deformationVariety`, `Knot.IsAPolynomial`): the deformation variety
  of a knot is the eigenvalue set, and its A-polynomials are the A-polynomials, of its group with
  any peripheral pair at any base point, and the A-polynomials are those of the fundamental group
  of the knot exterior; the deformation variety lies in `(ℂˣ)²`, consists of the pairs of
  eigenvalues on a common eigenvector, and is the lift of the image of the restriction map from the
  characters of the group of the knot to those of the peripheral subgroup; its Zariski closure is
  the closed deformation variety of the group, whose one-dimensional components the A-polynomials
  cut out; they are invariants of the isotopy class; every knot has an A-polynomial, unique up to
  sign, so that the sides of its Newton polygon are well defined; the deformation variety of
  every knot is reciprocal and contains the points with `m ≠ 0` of the line `l = 1` of the abelian
  representations, and its closure contains that line; the mirror rule: the deformation variety
  of the image of a knot under a diffeomorphism of the 3-sphere that reverses the orientation is
  that of the knot with `m` inverted; an A-polynomial of a knot is divisible by `X 0 - 1` unless
  it is `±1`; the unknot has deformation variety the line `l = 1` without the point `(1, 0)`,
  with closure the whole line, and A-polynomial `X 0 - 1`, but neither its square nor its double,
  nor `1`, which is an A-polynomial of its group with the trivial pair in place of a peripheral
  one; the right-handed trefoil has `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)`, the left-handed trefoil
  `(X 0 - 1) * (X 0 + X 1 ^ 6)` and the figure-eight knot, also as a closed braid,
  `(X 0 - 1) * P`; the deformation varieties of the two trefoils and of the figure-eight knot,
  with their closures, points on them and off them; polynomials that are not A-polynomials of
  these knots.
-/

namespace APolynomial

open Matrix MvPolynomial SL2Triangular PlaneLocus Topology

variable {G : Type*} [Group G]

/-- Property. The coordinates of a point of the eigenvalue set are not zero. -/
theorem ne_zero_of_mem_eigenvalueSet {ℓ μ : G} {x : Fin 2 → ℂ} (hx : x ∈ eigenvalueSet G ℓ μ) :
    x 0 ≠ 0 ∧ x 1 ≠ 0 := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := hx
  exact ⟨h3 ▸ apply_zero_zero_ne_zero h1, h4 ▸ apply_zero_zero_ne_zero h2⟩

/-- Characterisation. A point `(l, m)` lies in the eigenvalue set exactly when some
representation has a common eigenvector of the images of `ℓ` and `μ` with eigenvalues `l` and
`m`. -/
theorem mem_eigenvalueSet_iff_exists_eigenvector {ℓ μ : G} {x : Fin 2 → ℂ} :
    x ∈ eigenvalueSet G ℓ μ ↔ ∃ (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) (v : Fin 2 → ℂ), v ≠ 0 ∧
      (ρ ℓ).1 *ᵥ v = x 0 • v ∧ (ρ μ).1 *ᵥ v = x 1 • v := by
  constructor
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    refine ⟨ρ, ![1, 0], ?_, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← h3]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact h1
    · ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← h4]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact h2
  · rintro ⟨ρ, v, hv, hℓ, hμ⟩
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hcon
      simp only [not_or, not_not] at hcon
      apply hv
      ext i
      fin_cases i
      · exact hcon.1
      · exact hcon.2
    obtain ⟨P, hP0, hP1⟩ := exists_first_column (v 0) (v 1) hv'
    have eℓ0 := congrFun hℓ 0
    have eℓ1 := congrFun hℓ 1
    have eμ0 := congrFun hμ 0
    have eμ1 := congrFun hμ 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      at eℓ0 eℓ1 eμ0 eμ1
    have cℓ := conj_apply_of_eigenvector (ρ ℓ) P (x 0) (by rw [hP0, hP1]; exact eℓ0)
      (by rw [hP0, hP1]; exact eℓ1)
    have cμ := conj_apply_of_eigenvector (ρ μ) P (x 1) (by rw [hP0, hP1]; exact eμ0)
      (by rw [hP0, hP1]; exact eμ1)
    refine ⟨(MulAut.conj P⁻¹).toMonoidHom.comp ρ, ?_, ?_, ?_, ?_⟩
    · simpa [MulAut.conj_apply] using cℓ.1
    · simpa [MulAut.conj_apply] using cμ.1
    · simpa [MulAut.conj_apply] using cℓ.2
    · simpa [MulAut.conj_apply] using cμ.2

/-- Property. The eigenvalue set is the image of an algebraic subset of the representation
variety of `G`: the representations that send `ℓ` and `μ` to upper triangular matrices are the
common zeros of the two regular functions `ρ ↦ (ρ ℓ) 1 0` and `ρ ↦ (ρ μ) 1 0`, so a closed set of
the Zariski topology of `CharacterVariety.coordinateRing G`, and the eigenvalue set is the image
of that set under the map that records the two upper left entries. -/
theorem isClosed_setOf_upperTriangular_and_eigenvalueSet_eq_image (ℓ μ : G) :
    IsClosed[AlgebraicSet.zariskiTopology (CharacterVariety.coordinateRing G)]
        {ρ : G →* SpecialLinearGroup (Fin 2) ℂ | (ρ ℓ) 1 0 = 0 ∧ (ρ μ) 1 0 = 0} ∧
      eigenvalueSet G ℓ μ =
        (fun ρ : G →* SpecialLinearGroup (Fin 2) ℂ => ![(ρ ℓ) 0 0, (ρ μ) 0 0]) ''
          {ρ | (ρ ℓ) 1 0 = 0 ∧ (ρ μ) 1 0 = 0} := by
  constructor
  · have hmem : ∀ g : G, (fun ρ : G →* SpecialLinearGroup (Fin 2) ℂ => (ρ g) 1 0) ∈
        CharacterVariety.coordinateRing G := fun g =>
      Algebra.subset_adjoin ⟨(g, 1, 0), rfl⟩
    refine (AlgebraicSet.isClosed_iff _ _).2 ⟨{⟨_, hmem ℓ⟩, ⟨_, hmem μ⟩}, ?_⟩
    ext ρ
    simp [AlgebraicSet.zeroLocus]
  · ext x
    constructor
    · rintro ⟨ρ, h1, h2, h3, h4⟩
      refine ⟨ρ, ⟨h1, h2⟩, ?_⟩
      ext i
      fin_cases i
      · exact h3
      · exact h4
    · rintro ⟨ρ, ⟨h1, h2⟩, rfl⟩
      exact ⟨ρ, h1, h2, rfl, rfl⟩

/-- Property. The eigenvalue set pulls back along a homomorphism of groups. -/
theorem eigenvalueSet_map_subset {H : Type*} [Group H] (φ : G →* H) (ℓ μ : G) :
    eigenvalueSet H (φ ℓ) (φ μ) ⊆ eigenvalueSet G ℓ μ :=
  fun _ hx => mem_eigenvalueSet_of_mem_map φ hx

/-- Property. An isomorphism of groups carrying one pair of elements to the other preserves the
eigenvalue set. -/
theorem eigenvalueSet_mulEquiv {H : Type*} [Group H] (φ : G ≃* H) (ℓ μ : G) :
    eigenvalueSet H (φ ℓ) (φ μ) = eigenvalueSet G ℓ μ :=
  eigenvalueSet_map_mulEquiv φ ℓ μ

/-- Property. Conjugating both elements by the same element of the group does not change the
eigenvalue set. -/
theorem eigenvalueSet_conj (g ℓ μ : G) :
    eigenvalueSet G (g * ℓ * g⁻¹) (g * μ * g⁻¹) = eigenvalueSet G ℓ μ := by
  have h := eigenvalueSet_mulEquiv (MulAut.conj g) ℓ μ
  simpa [MulAut.conj_apply] using h

/-- Property. The eigenvalue set is stable under the field automorphisms of `ℂ`, applied to both
coordinates; for instance it is symmetric under complex conjugation. -/
theorem ringEquiv_mem_eigenvalueSet {ℓ μ : G} (σ : ℂ ≃+* ℂ) {x : Fin 2 → ℂ}
    (hx : x ∈ eigenvalueSet G ℓ μ) : (fun i => σ (x i)) ∈ eigenvalueSet G ℓ μ :=
  comp_ringEquiv_mem_eigenvalueSet σ hx

/-- Property. Passing to the inverses of both elements inverts both coordinates. -/
theorem mem_eigenvalueSet_inv_inv {ℓ μ : G} {x : Fin 2 → ℂ} :
    x ∈ eigenvalueSet G ℓ⁻¹ μ⁻¹ ↔ (fun i => (x i)⁻¹) ∈ eigenvalueSet G ℓ μ := by
  constructor
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    rw [map_inv] at h1 h2 h3 h4
    have h1' : (ρ ℓ) 1 0 = 0 := by
      have := inv_apply_one_zero_eq_zero h1
      rwa [inv_inv] at this
    have h2' : (ρ μ) 1 0 = 0 := by
      have := inv_apply_one_zero_eq_zero h2
      rwa [inv_inv] at this
    refine ⟨ρ, h1', h2', ?_, ?_⟩
    · show (ρ ℓ) 0 0 = (x 0)⁻¹
      rw [← h3, inv_apply_zero_zero_eq_inv h1', inv_inv]
    · show (ρ μ) 0 0 = (x 1)⁻¹
      rw [← h4, inv_apply_zero_zero_eq_inv h2', inv_inv]
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    refine ⟨ρ, ?_, ?_, ?_, ?_⟩
    · rw [map_inv]; exact inv_apply_one_zero_eq_zero h1
    · rw [map_inv]; exact inv_apply_one_zero_eq_zero h2
    · rw [map_inv, inv_apply_zero_zero_eq_inv h1, h3]
      exact inv_inv _
    · rw [map_inv, inv_apply_zero_zero_eq_inv h2, h4]
      exact inv_inv _

/-- Property. Replacing the second element by its inverse inverts the second coordinate: for a
knot this is the effect of reversing the orientation of the ambient space. -/
theorem mem_eigenvalueSet_inv_right {ℓ μ : G} {x : Fin 2 → ℂ} :
    x ∈ eigenvalueSet G ℓ μ⁻¹ ↔ ![x 0, (x 1)⁻¹] ∈ eigenvalueSet G ℓ μ :=
  mem_eigenvalueSet_inv_right_iff

/-- Property. A relation `ℓ ^ a * μ ^ b = 1` between the two elements holds for the coordinates of
every point of the eigenvalue set. -/
theorem zpow_mul_zpow_eq_one_of_mem_eigenvalueSet {ℓ μ : G} {x : Fin 2 → ℂ}
    (hx : x ∈ eigenvalueSet G ℓ μ) {a b : ℤ} (h : ℓ ^ a * μ ^ b = 1) :
    x 0 ^ a * x 1 ^ b = 1 := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := hx
  have hρ : ρ ℓ ^ a * ρ μ ^ b = 1 := by
    rw [← map_zpow, ← map_zpow, ← map_mul, h, map_one]
  have h00 : (ρ ℓ ^ a * ρ μ ^ b) 0 0 = (1 : SpecialLinearGroup (Fin 2) ℂ) 0 0 := by rw [hρ]
  rw [mul_apply_zero_zero _ (zpow_apply h2 b).1, (zpow_apply h1 a).2, (zpow_apply h2 b).2, h3, h4]
    at h00
  simpa using h00

/-- Property. Under a change of basis `(ℓ, μ) ↦ (ℓ ^ a * μ ^ b, ℓ ^ c * μ ^ d)` a point `(l, m)` of
the eigenvalue set goes to the point `(l ^ a * m ^ b, l ^ c * m ^ d)`. -/
theorem changeBasis_mem_eigenvalueSet {ℓ μ : G} {x : Fin 2 → ℂ}
    (hx : x ∈ eigenvalueSet G ℓ μ) (a b c d : ℤ) :
    ![x 0 ^ a * x 1 ^ b, x 0 ^ c * x 1 ^ d] ∈ eigenvalueSet G (ℓ ^ a * μ ^ b) (ℓ ^ c * μ ^ d) := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := hx
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, map_zpow, map_zpow]
    exact mul_apply_one_zero (zpow_apply h1 a).1 (zpow_apply h2 b).1
  · rw [map_mul, map_zpow, map_zpow]
    exact mul_apply_one_zero (zpow_apply h1 c).1 (zpow_apply h2 d).1
  · rw [map_mul, map_zpow, map_zpow, mul_apply_zero_zero _ (zpow_apply h2 b).1,
      (zpow_apply h1 a).2, (zpow_apply h2 b).2, h3, h4]
    simp
  · rw [map_mul, map_zpow, map_zpow, mul_apply_zero_zero _ (zpow_apply h2 d).1,
      (zpow_apply h1 c).2, (zpow_apply h2 d).2, h3, h4]
    simp

/-- Value. For the trivial pair `(1, 1)` of any group the eigenvalue set is the point `(1, 1)`. -/
theorem eigenvalueSet_one_one : eigenvalueSet G 1 1 = {x | x 0 = 1 ∧ x 1 = 1} :=
  Set.ext (exists_hom_one_one_iff G)

/-- Value. For the infinite cyclic group with `ℓ = 1` and `μ` a generator, which is the group of the
unknot with its longitude and meridian, the eigenvalue set is the line `l = 1` without the point
`m = 0`. -/
theorem eigenvalueSet_int :
    eigenvalueSet (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1) = {x | x 0 = 1 ∧ x 1 ≠ 0} :=
  Set.ext exists_hom_int_iff

/-- Property. The abelian representations: when a homomorphism from `G` to the infinite cyclic
group kills `ℓ` and sends `μ` to a generator, as the abelianisation of a knot group does with the
longitude and a meridian, the eigenvalue set contains the points of the line `l = 1` with
`m ≠ 0`. -/
theorem line_subset_eigenvalueSet_of_hom_int (φ : G →* Multiplicative ℤ) {ℓ μ : G}
    (hℓ : φ ℓ = 1) (hμ : φ μ = Multiplicative.ofAdd 1) :
    {x : Fin 2 → ℂ | x 0 = 1 ∧ x 1 ≠ 0} ⊆ eigenvalueSet G ℓ μ := by
  have h := eigenvalueSet_map_subset φ ℓ μ
  rwa [hℓ, hμ, eigenvalueSet_int] at h

/-- Value. For the infinite cyclic group with both elements equal to a generator, the eigenvalue
set is the diagonal `l = m` without the origin. -/
theorem eigenvalueSet_int_self :
    eigenvalueSet (Multiplicative ℤ) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      {x | x 0 = x 1 ∧ x 1 ≠ 0} :=
  Set.ext exists_hom_int_self_iff

/-- Value. For the group `⟨x, y | x ^ 2 = y ^ 3⟩` of the trefoil knot, with the meridian
`y⁻¹ * x` and the longitude `x ^ 2 * (y⁻¹ * x)⁻¹ ^ 6`, the eigenvalue set consists of the points
with `m ≠ 0` of the line `l = 1`, which come from the abelian representations, and of the curve
`l * m ^ 6 = -1`, which come from the irreducible ones. -/
theorem eigenvalueSet_trefoil :
    eigenvalueSet
      (PresentedGroup ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))))
      (PresentedGroup.of 0 ^ 2 * ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0)⁻¹ ^ 6)
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0)
      = {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 * x 1 ^ 6 = -1)} :=
  Set.ext TrefoilPresentation.exists_hom_iff

/-- Value. For the group of the trefoil knot with the inverse of the meridian, the pair that the
mirror image of the knot gives, the eigenvalue set consists of the points with `m ≠ 0` of the
line `l = 1` and of the curve `l + m ^ 6 = 0`. -/
theorem eigenvalueSet_trefoil_inv_meridian :
    eigenvalueSet
      (PresentedGroup ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))))
      (PresentedGroup.of 0 ^ 2 * ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0)⁻¹ ^ 6)
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0)⁻¹
      = {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 + x 1 ^ 6 = 0)} :=
  eigenvalueSet_inv_right_of_eq_trefoil eigenvalueSet_trefoil

/-- Value. The trefoil knot `T(2, 3)` in the 3-sphere, with the meridian class and the parallel
class of its tube twisted `-6` times relative to the Clifford torus.  This tube is zero-framed, so
the parallel class is the preferred longitude.  The eigenvalue set of the group of the knot
consists of the points with `m ≠ 0` of the line `l = 1` and of the curve `l * m ^ 6 = -1`. -/
theorem eigenvalueSet_torusKnot_two_three :
    eigenvalueSet
      (FundamentalGroup (Knot.torusKnot 2 3 (by decide)).complement
        ((Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).basePoint 0))
      ((Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).parallelClass 0)
      ((Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).meridianClass 0) =
      {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 * x 1 ^ 6 = -1)} :=
  TrefoilKnot.eigenvalueSet_eq

/-- Value. For the group `⟨a, b | a⁻¹ b a b⁻¹ a b = b a⁻¹ b a⟩` of the figure-eight knot, with the
meridian `a` and the longitude `b⁻¹ a b a⁻¹ a⁻¹ b a b⁻¹`, the eigenvalue set consists of the points
with `m ≠ 0` of the line `l = 1`, which come from the abelian representations, and of the curve
`m ^ 4 + l * (-1 + m ^ 2 + 2 * m ^ 4 + m ^ 6 - m ^ 8) + l ^ 2 * m ^ 4 = 0`, which come from the
other ones. -/
theorem eigenvalueSet_figureEight :
    eigenvalueSet
      (PresentedGroup ({(FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 *
        (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
        (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0)⁻¹} :
        Set (FreeGroup (Fin 2))))
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 1 *
        (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1 *
        PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹)
      (PresentedGroup.of 0) =
      {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 1 ^ 4 + x 0 * (-1 + x 1 ^ 2 + 2 * x 1 ^ 4 + x 1 ^ 6 - x 1 ^ 8) +
        x 0 ^ 2 * x 1 ^ 4 = 0)} :=
  Set.ext FigureEightPresentation.exists_hom_iff

/-- Example. The group `⟨a, b | a⁻¹ b a b⁻¹ a b = b a⁻¹ b a⟩` of the figure-eight knot, with the
meridian `a` and the longitude `ℓ = b⁻¹ a b a⁻¹ a⁻¹ b a b⁻¹`: the longitude commutes with the
meridian, and the point `(l, m) = (-1, 1)` lies in the eigenvalue set.  It comes from the
representation by the parabolic matrices with rows `(1, 1), (0, 1)` and `(1, 0), (ω, 1)`, for a
primitive sixth root of unity `ω`, the holonomy of the complete hyperbolic structure. -/
theorem mem_eigenvalueSet_figureEight
    (ℓ : PresentedGroup ({(FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
      (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0)⁻¹} :
      Set (FreeGroup (Fin 2))))
    (hℓ : ℓ = (PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 1 *
      (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1 *
      PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹) :
    Commute ℓ (PresentedGroup.of 0) ∧ ![-1, 1] ∈ eigenvalueSet _ ℓ (PresentedGroup.of 0) := by
  subst hℓ
  refine ⟨FigureEightPresentation.commute_longitude, ?_⟩
  rw [eigenvalueSet_figureEight]
  norm_num

/-- Value. For the free abelian group of rank two with its two generators, the group of the torus,
the eigenvalue set consists of all points with both coordinates different from zero. -/
theorem eigenvalueSet_int_prod_int :
    eigenvalueSet (Multiplicative ℤ × Multiplicative ℤ) (Multiplicative.ofAdd 1, 1)
      (1, Multiplicative.ofAdd 1) = {x | x 0 ≠ 0 ∧ x 1 ≠ 0} :=
  Set.ext exists_hom_int_prod_int_iff

/-- Property. When the two elements commute, the eigenvalue set is invariant under inverting both
coordinates: the pair of eigenvalues on the other common eigenvector also occurs. -/
theorem inv_mem_eigenvalueSet_of_commute {ℓ μ : G} (hc : Commute ℓ μ) {x : Fin 2 → ℂ}
    (hx : x ∈ eigenvalueSet G ℓ μ) : (fun i => (x i)⁻¹) ∈ eigenvalueSet G ℓ μ := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := hx
  have hAB : ρ ℓ * ρ μ = ρ μ * ρ ℓ := by
    rw [← map_mul, ← map_mul, hc.eq]
  have hstar : (ρ ℓ) 0 0 * (ρ μ) 0 1 + (ρ ℓ) 0 1 * (ρ μ) 1 1 =
      (ρ μ) 0 0 * (ρ ℓ) 0 1 + (ρ μ) 0 1 * (ρ ℓ) 1 1 := by
    have h01 : (ρ ℓ * ρ μ) 0 1 = (ρ μ * ρ ℓ) 0 1 := by rw [hAB]
    rwa [coe_mul_apply, coe_mul_apply] at h01
  have hA : (x 0)⁻¹ = (ρ ℓ) 1 1 := by
    rw [← h3]
    exact (eq_inv_of_mul_eq_one_right (apply_zero_zero_mul_apply_one_one h1)).symm
  have hB : (x 1)⁻¹ = (ρ μ) 1 1 := by
    rw [← h4]
    exact (eq_inv_of_mul_eq_one_right (apply_zero_zero_mul_apply_one_one h2)).symm
  by_cases hAne : (ρ ℓ) 0 0 = (ρ ℓ) 1 1
  · by_cases hBne : (ρ μ) 0 0 = (ρ μ) 1 1
    · refine ⟨ρ, h1, h2, ?_, ?_⟩
      · show (ρ ℓ) 0 0 = (x 0)⁻¹
        rw [hA, hAne]
      · show (ρ μ) 0 0 = (x 1)⁻¹
        rw [hB, hBne]
    · rw [mem_eigenvalueSet_iff_exists_eigenvector]
      refine ⟨ρ, ![-(ρ μ) 0 1, (ρ μ) 0 0 - (ρ μ) 1 1], ?_, ?_, ?_⟩
      · intro h
        have := congrFun h 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at this
        exact hBne (sub_eq_zero.1 this)
      · ext i
        fin_cases i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, hA]
          linear_combination (-1 : ℂ) * hstar
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one, hA]
          linear_combination (-(ρ μ) 0 1) * h1
      · ext i
        fin_cases i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, hB]
          ring
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one, hB]
          linear_combination (-(ρ μ) 0 1) * h2
  · rw [mem_eigenvalueSet_iff_exists_eigenvector]
    refine ⟨ρ, ![-(ρ ℓ) 0 1, (ρ ℓ) 0 0 - (ρ ℓ) 1 1], ?_, ?_, ?_⟩
    · intro h
      have := congrFun h 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at this
      exact hAne (sub_eq_zero.1 this)
    · ext i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, hA]
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one, hA]
        linear_combination (-(ρ ℓ) 0 1) * h1
    · ext i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, hB]
        linear_combination hstar
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one, hB]
        linear_combination (-(ρ ℓ) 0 1) * h2

/-- Property. When the two elements commute, inverting both of them does not change the eigenvalue
set: for a knot this is the effect of reversing the orientation of the knot. -/
theorem eigenvalueSet_inv_inv_of_commute {ℓ μ : G} (hc : Commute ℓ μ) :
    eigenvalueSet G ℓ⁻¹ μ⁻¹ = eigenvalueSet G ℓ μ := by
  ext x
  rw [mem_eigenvalueSet_inv_inv]
  constructor
  · intro h
    have h1 := inv_mem_eigenvalueSet_of_commute hc h
    simpa using h1
  · exact inv_mem_eigenvalueSet_of_commute hc

/-- Characterisation. When `ℓ` and `μ` commute, a point `(l, m)` with non-zero coordinates lies in
the eigenvalue set exactly when some representation `ρ` has, on the subgroup generated by `ℓ` and
`μ`, the character of the diagonal representation with eigenvalues `l` and `m`: the trace of
`ρ (ℓ ^ a * μ ^ b)` is `l ^ a * m ^ b + (l ^ a * m ^ b)⁻¹` for all integers `a` and `b`. So the
eigenvalue set is the lift, to the pairs of non-zero numbers, of the image of the restriction map
on characters. -/
theorem mem_eigenvalueSet_iff_trace {ℓ μ : G} (hc : Commute ℓ μ) {x : Fin 2 → ℂ} :
    x ∈ eigenvalueSet G ℓ μ ↔ x 0 ≠ 0 ∧ x 1 ≠ 0 ∧
      ∃ ρ : G →* SpecialLinearGroup (Fin 2) ℂ, ∀ a b : ℤ,
        Matrix.trace (ρ (ℓ ^ a * μ ^ b)).1 = x 0 ^ a * x 1 ^ b + (x 0 ^ a * x 1 ^ b)⁻¹ := by
  constructor
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    refine ⟨h3 ▸ apply_zero_zero_ne_zero h1, h4 ▸ apply_zero_zero_ne_zero h2, ρ, fun a b => ?_⟩
    have hA := zpow_apply h1 a
    have hB := zpow_apply h2 b
    have h10 : (ρ (ℓ ^ a * μ ^ b)) 1 0 = 0 := by
      rw [map_mul, map_zpow, map_zpow]
      exact mul_apply_one_zero hA.1 hB.1
    have h00 : (ρ (ℓ ^ a * μ ^ b)) 0 0 = x 0 ^ a * x 1 ^ b := by
      rw [map_mul, map_zpow, map_zpow, mul_apply_zero_zero _ hB.1, hA.2, hB.2, h3, h4]
    have h11 := apply_zero_zero_mul_apply_one_one h10
    rw [h00] at h11
    rw [Matrix.trace_fin_two]
    show (ρ (ℓ ^ a * μ ^ b)) 0 0 + (ρ (ℓ ^ a * μ ^ b)) 1 1 = _
    rw [h00, eq_inv_of_mul_eq_one_right h11]
  · rintro ⟨h0, h1, ρ, htr⟩
    have hA : (ρ ℓ) 0 0 + (ρ ℓ) 1 1 = x 0 + (x 0)⁻¹ := by
      have h := htr 1 0
      rw [Matrix.trace_fin_two] at h
      simpa using h
    have hB : (ρ μ) 0 0 + (ρ μ) 1 1 = x 1 + (x 1)⁻¹ := by
      have h := htr 0 1
      rw [Matrix.trace_fin_two] at h
      simpa using h
    have hP : (ρ ℓ * ρ μ) 0 0 + (ρ ℓ * ρ μ) 1 1 = x 0 * x 1 + (x 0 * x 1)⁻¹ := by
      have h := htr 1 1
      rw [Matrix.trace_fin_two] at h
      simpa using h
    obtain ⟨P, h10, h10', h | h⟩ := exists_conj_of_commute_of_trace (ρ ℓ) (ρ μ)
      (by rw [← map_mul, ← map_mul, hc.eq]) h0 h1 hA hB hP
    · refine ⟨(MulAut.conj P⁻¹).toMonoidHom.comp ρ, ?_, ?_, ?_, ?_⟩
      · simpa [MulAut.conj_apply] using h10
      · simpa [MulAut.conj_apply] using h10'
      · simpa [MulAut.conj_apply] using h.1
      · simpa [MulAut.conj_apply] using h.2
    · have hy : (fun i => (x i)⁻¹) ∈ eigenvalueSet G ℓ μ := by
        refine ⟨(MulAut.conj P⁻¹).toMonoidHom.comp ρ, ?_, ?_, ?_, ?_⟩
        · simpa [MulAut.conj_apply] using h10
        · simpa [MulAut.conj_apply] using h10'
        · simpa [MulAut.conj_apply] using h.1
        · simpa [MulAut.conj_apply] using h.2
      have h2 := inv_mem_eigenvalueSet_of_commute hc hy
      simpa using h2

/-- Characterisation. A point lies in the deformation variety exactly when every polynomial that
vanishes on the eigenvalue set vanishes at it. -/
theorem mem_deformationVariety_iff {ℓ μ : G} {x : Fin 2 → ℂ} :
    x ∈ deformationVariety G ℓ μ ↔
      ∀ p : MvPolynomial (Fin 2) ℂ, (∀ y ∈ eigenvalueSet G ℓ μ, aeval y p = 0) → aeval x p = 0 := by
  rw [deformationVariety, mem_zeroLocus_iff]
  constructor
  · intro h p hp
    exact h p ((mem_vanishingIdeal_iff).2 hp)
  · intro h p hp
    exact h p ((mem_vanishingIdeal_iff).1 hp)

/-- Property. The deformation variety contains the eigenvalue set. -/
theorem eigenvalueSet_subset_deformationVariety (ℓ μ : G) :
    eigenvalueSet G ℓ μ ⊆ deformationVariety G ℓ μ := by
  intro x hx
  rw [mem_deformationVariety_iff]
  intro p hp
  exact hp x hx

/-- Property. The deformation variety is the smallest algebraic set containing the eigenvalue set:
it lies in every zero set that contains the eigenvalue set. -/
theorem deformationVariety_subset_zeroLocus {ℓ μ : G} {I : Ideal (MvPolynomial (Fin 2) ℂ)}
    (h : eigenvalueSet G ℓ μ ⊆ zeroLocus ℂ I) : deformationVariety G ℓ μ ⊆ zeroLocus ℂ I := by
  intro x hx p hp
  rw [mem_deformationVariety_iff] at hx
  exact hx p fun y hy => h hy p hp

/-- Property. The deformation variety is Zariski closed. -/
theorem zeroLocus_vanishingIdeal_deformationVariety (ℓ μ : G) :
    zeroLocus ℂ (vanishingIdeal ℂ (deformationVariety G ℓ μ)) = deformationVariety G ℓ μ := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_deformationVariety_iff]
    intro p hp
    refine hx p ((mem_vanishingIdeal_iff).2 fun y hy => ?_)
    rw [mem_deformationVariety_iff] at hy
    exact hy p hp
  · intro x hx p hp
    exact (mem_vanishingIdeal_iff).1 hp x hx

/-- Property. The deformation variety is stable under the field automorphisms of `ℂ`, applied to
both coordinates, as a set cut out by polynomials with rational coefficients is. -/
theorem ringEquiv_mem_deformationVariety {ℓ μ : G} (σ : ℂ ≃+* ℂ) {x : Fin 2 → ℂ}
    (hx : x ∈ deformationVariety G ℓ μ) : (fun i => σ (x i)) ∈ deformationVariety G ℓ μ := by
  intro p hp
  have h := aeval_comp_map (σ.symm : ℂ →+* ℂ) (fun i => σ (x i)) p
  simp only [RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at h
  have h0 : aeval x (map (σ.symm : ℂ →+* ℂ) p) = 0 :=
    hx _ (map_mem_vanishingIdeal (fun τ y hy => ringEquiv_mem_eigenvalueSet τ hy) σ.symm hp)
  rw [h0] at h
  exact (map_eq_zero_iff σ.symm σ.symm.injective).1 h.symm

/-- Property. An isomorphism of groups carrying one pair of elements to the other preserves the
deformation variety. -/
theorem deformationVariety_mulEquiv {H : Type*} [Group H] (φ : G ≃* H) (ℓ μ : G) :
    deformationVariety H (φ ℓ) (φ μ) = deformationVariety G ℓ μ := by
  rw [deformationVariety, deformationVariety, eigenvalueSet_mulEquiv]

/-- Property. When the two elements commute, the deformation variety is reciprocal: with a point
`(l, m)` off the two axes it contains the point `(1 / l, 1 / m)`. -/
theorem inv_mem_deformationVariety_of_commute {ℓ μ : G} (hc : Commute ℓ μ) {x : Fin 2 → ℂ}
    (hx : x ∈ deformationVariety G ℓ μ) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    (fun i => (x i)⁻¹) ∈ deformationVariety G ℓ μ :=
  inv_mem_zeroLocus_vanishingIdeal
    (fun _ hy => ⟨(ne_zero_of_mem_eigenvalueSet hy).1, (ne_zero_of_mem_eigenvalueSet hy).2,
      inv_mem_eigenvalueSet_of_commute hc hy⟩) hx h0 h1

/-- Value. For the trivial pair `(1, 1)` of any group the deformation variety is the point
`(1, 1)`. -/
theorem deformationVariety_one_one : deformationVariety G 1 1 = {x | x 0 = 1 ∧ x 1 = 1} := by
  rw [deformationVariety, eigenvalueSet_one_one, zeroLocus_vanishingIdeal_point]

/-- Value. For the group of the unknot the deformation variety is the whole line `l = 1`: the
point with `m = 0`, which is not in the eigenvalue set, lies in its closure. -/
theorem deformationVariety_int :
    deformationVariety (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1) = {x | x 0 = 1} := by
  rw [deformationVariety, eigenvalueSet_int, zeroLocus_vanishingIdeal_puncturedLine]

/-- Property. When a homomorphism from `G` to the infinite cyclic group kills `ℓ` and sends `μ` to
a generator, the deformation variety contains the whole line `l = 1`: the component of the
abelian representations, which accounts for the factor `l - 1` of the A-polynomial of a knot. -/
theorem line_subset_deformationVariety_of_hom_int (φ : G →* Multiplicative ℤ) {ℓ μ : G}
    (hℓ : φ ℓ = 1) (hμ : φ μ = Multiplicative.ofAdd 1) :
    {x : Fin 2 → ℂ | x 0 = 1} ⊆ deformationVariety G ℓ μ := by
  intro x hx
  rw [← zeroLocus_vanishingIdeal_puncturedLine] at hx
  rw [mem_deformationVariety_iff]
  intro p hp
  exact hx p (mem_vanishingIdeal_iff.2 fun y hy =>
    hp y (line_subset_eigenvalueSet_of_hom_int φ hℓ hμ hy))

/-- Value. For the infinite cyclic group with both elements equal to a generator, the deformation
variety is the diagonal `l = m`. -/
theorem deformationVariety_int_self :
    deformationVariety (Multiplicative ℤ) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      {x | x 0 = x 1} := by
  rw [deformationVariety, eigenvalueSet_int_self, zeroLocus_vanishingIdeal_puncturedDiagonal]

/-- Value. For the group of the trefoil knot the deformation variety is the union of the line
`l = 1` and the curve `l * m ^ 6 = -1`. -/
theorem deformationVariety_trefoil :
    deformationVariety
      (PresentedGroup ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))))
      (PresentedGroup.of 0 ^ 2 * ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0)⁻¹ ^ 6)
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0) = {x | x 0 = 1 ∨ x 0 * x 1 ^ 6 = -1} := by
  rw [deformationVariety, eigenvalueSet_trefoil, zeroLocus_vanishingIdeal_trefoil]

/-- Value. For the group of the figure-eight knot the deformation variety is the union of the line
`l = 1` and the curve `m ^ 4 + l * (-1 + m ^ 2 + 2 * m ^ 4 + m ^ 6 - m ^ 8) + l ^ 2 * m ^ 4 = 0`:
the closure adds the two points `(1, 0)` and `(0, 0)` to the eigenvalue set. -/
theorem deformationVariety_figureEight :
    deformationVariety
      (PresentedGroup ({(FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 *
        (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
        (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0)⁻¹} :
        Set (FreeGroup (Fin 2))))
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 1 *
        (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1 *
        PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹)
      (PresentedGroup.of 0) =
      {x | x 0 = 1 ∨ x 1 ^ 4 + x 0 * (-1 + x 1 ^ 2 + 2 * x 1 ^ 4 + x 1 ^ 6 - x 1 ^ 8) +
        x 0 ^ 2 * x 1 ^ 4 = 0} := by
  rw [deformationVariety, eigenvalueSet_figureEight, zeroLocus_vanishingIdeal_figureEight]

/-- Value. For the group of the torus the deformation variety is the whole plane. -/
theorem deformationVariety_int_prod_int :
    deformationVariety (Multiplicative ℤ × Multiplicative ℤ) (Multiplicative.ofAdd 1, 1)
      (1, Multiplicative.ofAdd 1) = Set.univ := by
  rw [deformationVariety, eigenvalueSet_int_prod_int, zeroLocus_vanishingIdeal_torus]

end APolynomial

namespace IsAPolynomial

open MvPolynomial PlaneLocus APolynomial

variable {G : Type*} [Group G] {ℓ μ : G} {A B : MvPolynomial (Fin 2) ℤ}

/-- Property. Two A-polynomials of the same group and pair of elements are equal up to sign. -/
theorem eq_or_eq_neg (hA : IsAPolynomial G ℓ μ A) (hB : IsAPolynomial G ℓ μ B) :
    B = A ∨ B = -A :=
  eq_or_eq_neg_of_isAPolynomial hA hB

/-- Property. The opposite of an A-polynomial is an A-polynomial. -/
theorem neg (hA : IsAPolynomial G ℓ μ A) : IsAPolynomial G ℓ μ (-A) := by
  refine ⟨fun d hd => hA.1 d ((dvd_neg).1 hd), ?_, ?_⟩
  · rw [map_neg]
    intro y hy
    exact hA.2.1 y ((dvd_neg).1 hy)
  · rw [map_neg, Ideal.span_singleton_neg]
    exact hA.2.2

/-- Property. An A-polynomial is not zero. -/
theorem ne_zero (hA : IsAPolynomial G ℓ μ A) : A ≠ 0 := by
  rintro rfl
  exact not_isUnit_zero (hA.1 0 (dvd_zero _))

/-- Characterisation. Once one A-polynomial `A` is known, the A-polynomials are `A` and `-A`. -/
theorem iff_eq_or_eq_neg (hA : IsAPolynomial G ℓ μ A) :
    IsAPolynomial G ℓ μ B ↔ B = A ∨ B = -A := by
  constructor
  · exact hA.eq_or_eq_neg
  · rintro (rfl | rfl)
    · exact hA
    · exact hA.neg

/-- Property. The sides of the Newton polygon do not depend on the A-polynomial chosen: two
A-polynomials of the same group and pair of elements have the same sides. -/
theorem isNewtonSide_iff (hA : IsAPolynomial G ℓ μ A) (hB : IsAPolynomial G ℓ μ B)
    (u v : ℤ × ℤ) : B.IsNewtonSide u v ↔ A.IsNewtonSide u v := by
  rcases hA.eq_or_eq_neg hB with rfl | rfl
  · rfl
  · unfold MvPolynomial.IsNewtonSide MvPolynomial.newtonPolygon
    rw [support_neg]

end IsAPolynomial

namespace APolynomial

open MvPolynomial PlaneLocus
open scoped Manifold

variable {G : Type*} [Group G]

/-- Existence. Every group with two chosen elements has an A-polynomial: the eigenvalue set is
stable under the field automorphisms of `ℂ`, so the one-dimensional part of its Zariski closure is
cut out by a polynomial with rational coefficients, which is scaled to integer coefficients
without common divisor. -/
theorem exists_isAPolynomial (ℓ μ : G) : ∃ A : MvPolynomial (Fin 2) ℤ, IsAPolynomial G ℓ μ A :=
  IsAPolynomial.exists_polynomial ℓ μ

/-- Existence and uniqueness. Every group with two chosen elements has an A-polynomial `A`, and
its A-polynomials are `A` and `-A` and no others. -/
theorem exists_isAPolynomial_and_forall_iff (ℓ μ : G) :
    ∃ A : MvPolynomial (Fin 2) ℤ, IsAPolynomial G ℓ μ A ∧
      ∀ B : MvPolynomial (Fin 2) ℤ, IsAPolynomial G ℓ μ B ↔ B = A ∨ B = -A := by
  obtain ⟨A, hA⟩ := exists_isAPolynomial ℓ μ
  exact ⟨A, hA, fun B => hA.iff_eq_or_eq_neg⟩

/-- Property. An isomorphism of groups carrying one pair of elements to the other preserves the
A-polynomials. -/
theorem isAPolynomial_mulEquiv {H : Type*} [Group H] (φ : G ≃* H) (ℓ μ : G)
    (A : MvPolynomial (Fin 2) ℤ) :
    IsAPolynomial H (φ ℓ) (φ μ) A ↔ IsAPolynomial G ℓ μ A :=
  IsAPolynomial.mulEquiv_iff φ

/-- Property. Conjugating both elements by the same element of the group does not change the
A-polynomials, so that the A-polynomial of a knot does not depend on the choice of the meridian
and longitude within their conjugacy class. -/
theorem isAPolynomial_conj (g ℓ μ : G) (A : MvPolynomial (Fin 2) ℤ) :
    IsAPolynomial G (g * ℓ * g⁻¹) (g * μ * g⁻¹) A ↔ IsAPolynomial G ℓ μ A :=
  IsAPolynomial.conj_iff g

/-- Link. For a tube `T` of a link `L`, the fundamental group of the exterior of `T` has the same
A-polynomials as the group of the link, the two elements being carried along the inclusion of the
exterior in the complement: the complement retracts by deformation onto the exterior. -/
theorem isAPolynomial_map_exterior_iff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) (b : ↥T.exterior) (f : C(↥T.exterior, ↥L.complement))
    (hf : ∀ y : ↥T.exterior, ((f y : ↥L.complement) : M) = y)
    (ℓ μ : FundamentalGroup ↥T.exterior b) (A : MvPolynomial (Fin 2) ℤ) :
    IsAPolynomial (FundamentalGroup ↥L.complement (f b)) (FundamentalGroup.map f b ℓ)
        (FundamentalGroup.map f b μ) A ↔
      IsAPolynomial (FundamentalGroup ↥T.exterior b) ℓ μ A := by
  have h : f = T.exteriorHomotopyEquiv.toFun := by
    ext y
    exact hf y
  subst h
  exact isAPolynomial_mulEquiv
    (MulEquiv.ofBijective _ (FundamentalGroup.map_bijective_of_homotopyEquiv
      T.exteriorHomotopyEquiv b)) ℓ μ A

/-- Property. The A-polynomials of a pair depend only on its eigenvalue set. -/
theorem isAPolynomial_congr {H : Type*} [Group H] {ℓ μ : G} {ℓ' μ' : H}
    (h : eigenvalueSet G ℓ μ = eigenvalueSet H ℓ' μ') (A : MvPolynomial (Fin 2) ℤ) :
    IsAPolynomial G ℓ μ A ↔ IsAPolynomial H ℓ' μ' A :=
  IsAPolynomial.congr h

/-- Property. When the two elements commute, inverting both of them does not change the
A-polynomials: the A-polynomial of a knot does not depend on the orientation of the knot. -/
theorem isAPolynomial_inv_inv_of_commute {ℓ μ : G} (hc : Commute ℓ μ)
    (A : MvPolynomial (Fin 2) ℤ) :
    IsAPolynomial G ℓ⁻¹ μ⁻¹ A ↔ IsAPolynomial G ℓ μ A := by
  rw [IsAPolynomial, IsAPolynomial, deformationVariety, deformationVariety,
    eigenvalueSet_inv_inv_of_commute hc]

/-- Example. The group of the unknot, infinite cyclic with trivial longitude and a generator as
meridian, has A-polynomial `X 0 - 1`, that is `l - 1`. -/
theorem isAPolynomial_int :
    IsAPolynomial (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1) (X 0 - 1) := by
  refine ⟨fun d hd => isUnit_of_C_dvd_X_sub_one hd, ?_, ?_⟩
  · rw [map_X_sub_one]
    exact squarefree_X_sub_one
  · rw [map_X_sub_one, deformationVariety, eigenvalueSet_int, purePart_one_puncturedLine]

/-- Example. The polynomial `1 - X 0` is also an A-polynomial of the group of the unknot. -/
theorem isAPolynomial_int_one_sub :
    IsAPolynomial (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1) (1 - X 0) := by
  have h := isAPolynomial_int.neg
  rwa [neg_sub] at h

/-- Example. The infinite cyclic group with both elements equal to a generator has A-polynomial
`X 0 - X 1`, that is `l - m`: this is the group of the unknot after the change of basis that
replaces the longitude by its product with the meridian. -/
theorem isAPolynomial_int_self :
    IsAPolynomial (Multiplicative ℤ) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (X 0 - X 1) := by
  refine ⟨fun d hd => isUnit_of_C_dvd_X_sub_X hd, ?_, ?_⟩
  · rw [map_X_sub_X]
    exact squarefree_X_sub_X
  · rw [map_X_sub_X, deformationVariety, eigenvalueSet_int_self, purePart_one_puncturedDiagonal]

/-- Example. The group `⟨x, y | x ^ 2 = y ^ 3⟩` of the trefoil knot, with the meridian `y⁻¹ * x`
and the longitude `x ^ 2 * (y⁻¹ * x)⁻¹ ^ 6`, has A-polynomial `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)`,
that is `(l - 1) * (l * m ^ 6 + 1)`: the factor `l - 1` of the abelian representations times the
polynomial `l * m ^ 6 + 1` of the sources' tables. -/
theorem isAPolynomial_trefoil :
    IsAPolynomial
      (PresentedGroup ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))))
      (PresentedGroup.of 0 ^ 2 * ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0)⁻¹ ^ 6)
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0) ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1)) :=
  isAPolynomial_of_eigenvalueSet_eq_trefoil eigenvalueSet_trefoil

/-- Non-example. The polynomial `X 0 - 1` of the unknot is not an A-polynomial of the trefoil
group. -/
theorem not_isAPolynomial_trefoil_X_sub_one :
    ¬ IsAPolynomial
      (PresentedGroup ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))))
      (PresentedGroup.of 0 ^ 2 * ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0)⁻¹ ^ 6)
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0) (X 0 - 1) := by
  intro h
  rcases isAPolynomial_trefoil.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2

/-- Non-example. Without the factor `X 0 - 1` of the abelian representations, the polynomial
`X 0 * X 1 ^ 6 + 1` is not an A-polynomial of the trefoil group. -/
theorem not_isAPolynomial_trefoil_without_factor :
    ¬ IsAPolynomial
      (PresentedGroup ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))))
      (PresentedGroup.of 0 ^ 2 * ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0)⁻¹ ^ 6)
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0) (X 0 * X 1 ^ 6 + 1) := by
  intro h
  rcases isAPolynomial_trefoil.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2

/-- Non-example. The polynomial `(X 0 - 1) * (X 0 + X 1 ^ 6)`, obtained by replacing `m` by its
inverse, which belongs to the mirror image, is not an A-polynomial of the trefoil group. -/
theorem not_isAPolynomial_trefoil_mirror :
    ¬ IsAPolynomial
      (PresentedGroup ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))))
      (PresentedGroup.of 0 ^ 2 * ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0)⁻¹ ^ 6)
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0) ((X 0 - 1) * (X 0 + X 1 ^ 6)) := by
  intro h
  rcases isAPolynomial_trefoil.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 2]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 2]) h1
    norm_num at h2

/-- Example. The group of the trefoil knot with the inverse of the meridian, the pair that the
mirror image of the knot gives, has A-polynomial `(X 0 - 1) * (X 0 + X 1 ^ 6)`, that is
`(l - 1) * (l + m ^ 6)`. -/
theorem isAPolynomial_trefoil_inv_meridian :
    IsAPolynomial
      (PresentedGroup ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))))
      (PresentedGroup.of 0 ^ 2 * ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0)⁻¹ ^ 6)
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0)⁻¹ ((X 0 - 1) * (X 0 + X 1 ^ 6)) :=
  isAPolynomial_of_eigenvalueSet_eq_trefoil_mirror eigenvalueSet_trefoil_inv_meridian

/-- Example. The group `⟨a, b | a⁻¹ b a b⁻¹ a b = b a⁻¹ b a⟩` of the figure-eight knot, with the
meridian `a` and the longitude `b⁻¹ a b a⁻¹ a⁻¹ b a b⁻¹`, has A-polynomial `(X 0 - 1) * P` with
`P = X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) + X 0 ^ 2 * X 1 ^ 4`: the
factor `l - 1` of the abelian representations times the entry
`-2 + m ^ 4 + m⁻¹ ^ 4 - m ^ 2 - m⁻¹ ^ 2 - l - l⁻¹` of the sources' tables multiplied by
`-l * m ^ 4`. -/
theorem isAPolynomial_figureEight :
    IsAPolynomial
      (PresentedGroup ({(FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 *
        (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
        (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0)⁻¹} :
        Set (FreeGroup (Fin 2))))
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 1 *
        (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1 *
        PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹)
      (PresentedGroup.of 0)
      ((X 0 - 1) * (X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) +
        X 0 ^ 2 * X 1 ^ 4)) :=
  isAPolynomial_of_eigenvalueSet_eq_figureEight eigenvalueSet_figureEight

/-- Non-example. Without the factor `X 0 - 1` of the abelian representations, the polynomial
`X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) + X 0 ^ 2 * X 1 ^ 4` is not an
A-polynomial of the figure-eight group. -/
theorem not_isAPolynomial_figureEight_without_factor :
    ¬ IsAPolynomial
      (PresentedGroup ({(FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 *
        (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
        (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0)⁻¹} :
        Set (FreeGroup (Fin 2))))
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 1 *
        (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1 *
        PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹)
      (PresentedGroup.of 0)
      (X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) + X 0 ^ 2 * X 1 ^ 4) := by
  intro h
  rcases isAPolynomial_figureEight.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2

/-- Example. The trefoil knot `T(2, 3)` in the 3-sphere: the group of the knot, with the parallel
class of the zero-framed tube as longitude and its meridian class as meridian, has A-polynomial
`(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)`, that is `(l - 1) * (l * m ^ 6 + 1)`. -/
theorem isAPolynomial_torusKnot_two_three :
    IsAPolynomial
      (FundamentalGroup (Knot.torusKnot 2 3 (by decide)).complement
        ((Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).basePoint 0))
      ((Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).parallelClass 0)
      ((Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).meridianClass 0)
      ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1)) :=
  isAPolynomial_of_eigenvalueSet_eq_trefoil eigenvalueSet_torusKnot_two_three

/-- Example. The trefoil knot `T(2, 3)` in the 3-sphere has a peripheral pair `(μ, ℓ)`, a meridian
with the preferred longitude in the sense of `Knot.IsPeripheralPair`, for which the group of the
knot has A-polynomial `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)`: the longitude is the first marked element
and the meridian the second. -/
theorem exists_isPeripheralPair_isAPolynomial_torusKnot_two_three :
    ∃ (x : (Knot.torusKnot 2 3 (by decide)).complement) (μ ℓ : FundamentalGroup _ x),
      Knot.IsPeripheralPair (Knot.torusKnot 2 3 (by decide)) μ ℓ ∧
        IsAPolynomial (FundamentalGroup _ x) ℓ μ ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1)) :=
  ⟨_, _, _, TrefoilKnot.isPeripheralPair, isAPolynomial_torusKnot_two_three⟩

/-- Example. The exterior of the trefoil knot `T(2, 3)` for its zero-framed tube, with the base
point of the tube: its fundamental group has two elements that the inclusion in the complement
carries to a peripheral pair of the knot, and with them it has A-polynomial
`(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)`. -/
theorem exists_isPeripheralPair_isAPolynomial_exterior_torusKnot_two_three :
    ∃ (b : ↥(Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).exterior)
      (μ ℓ : FundamentalGroup _ b),
      (∃ f : C(↥(Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).exterior,
          ↥(Knot.torusKnot 2 3 (by decide)).complement),
        (∀ y, ((f y : ↥(Knot.torusKnot 2 3 (by decide)).complement) :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y) ∧
        Knot.IsPeripheralPair (Knot.torusKnot 2 3 (by decide)) (FundamentalGroup.map f b μ)
          (FundamentalGroup.map f b ℓ)) ∧
      IsAPolynomial (FundamentalGroup _ b) ℓ μ ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1)) := by
  set T := Knot.TorusKnotTube.tube 2 3 (by decide) (-6) with hT
  have hb : (T.basePoint 0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.exterior :=
    (T.apply_mem_exterior_iff (i := 0) (t := 0) (w := 1)).2 (by simp)
  have hbij := FundamentalGroup.map_bijective_of_homotopyEquiv T.exteriorHomotopyEquiv
    ⟨_, hb⟩
  obtain ⟨μ, hμ⟩ := hbij.2 (T.meridianClass 0)
  obtain ⟨ℓ, hℓ⟩ := hbij.2 (T.parallelClass 0)
  refine ⟨⟨_, hb⟩, μ, ℓ, ⟨T.exteriorHomotopyEquiv.toFun, fun y => rfl, ?_⟩, ?_⟩
  · rw [hμ, hℓ]
    exact TrefoilKnot.isPeripheralPair
  · rw [← isAPolynomial_map_exterior_iff T _ T.exteriorHomotopyEquiv.toFun (fun y => rfl), hμ, hℓ]
    exact isAPolynomial_torusKnot_two_three

/-- Non-example. Without the factor `X 0 - 1` of the abelian representations, the polynomial
`X 0 * X 1 ^ 6 + 1` is not an A-polynomial of the trefoil knot in the 3-sphere with its meridian
and preferred longitude. -/
theorem not_isAPolynomial_torusKnot_two_three_without_factor :
    ¬ IsAPolynomial
      (FundamentalGroup (Knot.torusKnot 2 3 (by decide)).complement
        ((Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).basePoint 0))
      ((Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).parallelClass 0)
      ((Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).meridianClass 0)
      (X 0 * X 1 ^ 6 + 1) := by
  intro h
  rcases isAPolynomial_torusKnot_two_three.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2

/-- Example. For the trivial pair `(1, 1)` of any group the constant `1` is an A-polynomial: the
deformation variety is a point and has no component of dimension one. -/
theorem isAPolynomial_one_one : IsAPolynomial G 1 1 1 := by
  refine ⟨fun d hd => ?_, ?_, ?_⟩
  · rw [C_dvd_iff_dvd_coeff] at hd
    have h := hd 0
    rw [coeff_zero_one] at h
    exact isUnit_of_dvd_one h
  · rw [map_one]
    exact squarefree_one
  · rw [map_one, deformationVariety, eigenvalueSet_one_one, purePart_one_point, zeroLocus_span_one]

/-- Example. The trivial pair of the infinite cyclic group has A-polynomial `1`. -/
theorem isAPolynomial_int_one_one : IsAPolynomial (Multiplicative ℤ) 1 1 1 :=
  isAPolynomial_one_one

/-- Example. For the group of the torus with its two generators the constant `1` is an
A-polynomial: the deformation variety is the whole plane, of dimension two, and has no component of
dimension one. -/
theorem isAPolynomial_int_prod_int :
    IsAPolynomial (Multiplicative ℤ × Multiplicative ℤ) (Multiplicative.ofAdd 1, 1)
      (1, Multiplicative.ofAdd 1) 1 := by
  refine ⟨isAPolynomial_int_one_one.1, isAPolynomial_int_one_one.2.1, ?_⟩
  rw [map_one, deformationVariety, eigenvalueSet_int_prod_int, purePart_one_torus,
    zeroLocus_span_one]

/-- Non-example. The zero polynomial is never an A-polynomial. -/
theorem not_isAPolynomial_zero (ℓ μ : G) : ¬ IsAPolynomial G ℓ μ 0 :=
  fun h => h.ne_zero rfl

/-- Non-example. The square `(X 0 - 1) ^ 2` has the right zero set but a repeated factor: it is
not an A-polynomial of the group of the unknot. -/
theorem not_isAPolynomial_int_sq :
    ¬ IsAPolynomial (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1) ((X 0 - 1) ^ 2) := by
  intro h
  rcases isAPolynomial_int.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2

/-- Non-example. The multiple `2 * (X 0 - 1)` has the right zero set but is not primitive: it is
not an A-polynomial of the group of the unknot. -/
theorem not_isAPolynomial_int_two_mul :
    ¬ IsAPolynomial (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1) (C 2 * (X 0 - 1)) := by
  intro h
  rcases isAPolynomial_int.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2

/-- Non-example. The polynomial `X 1 - 1`, with the two variables exchanged, is not an
A-polynomial of the group of the unknot. -/
theorem not_isAPolynomial_int_X_one_sub_one :
    ¬ IsAPolynomial (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1) (X 1 - 1) := by
  intro h
  rcases isAPolynomial_int.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2

/-- Non-example. The constant `1` is not an A-polynomial of the group of the unknot. -/
theorem not_isAPolynomial_int_one :
    ¬ IsAPolynomial (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1) 1 := by
  intro h
  rcases isAPolynomial_int.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2

/-- Non-example. The polynomial `X 0 - 1` is not an A-polynomial of the trivial pair. -/
theorem not_isAPolynomial_int_one_one :
    ¬ IsAPolynomial (Multiplicative ℤ) 1 1 (X 0 - 1) := by
  intro h
  rcases isAPolynomial_int_one_one.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2

end APolynomial

namespace Knot

open Metric MvPolynomial
open scoped Manifold

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Link. The deformation variety of a knot is the eigenvalue set of the group of the knot with
any peripheral pair, at any base point: the choice of the base point, of the meridian and of the
longitude does not matter. -/
theorem deformationVariety_eq_of_isPeripheralPair {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K μ ℓ) :
    deformationVariety K =
      APolynomial.eigenvalueSet (FundamentalGroup K.complement x) ℓ μ :=
  deformationVariety_eq hp

/-- Property. Both coordinates of a point of the deformation variety of a knot are nonzero: the
deformation variety lies in `(ℂˣ)²`. -/
theorem ne_zero_of_mem_deformationVariety {p : Fin 2 → ℂ} (hp : p ∈ deformationVariety K) :
    p 0 ≠ 0 ∧ p 1 ≠ 0 := by
  obtain ⟨x, μ, ℓ, -, hx⟩ := hp
  exact APolynomial.ne_zero_of_mem_eigenvalueSet hx

/-- Characterisation. For a peripheral pair `(μ, ℓ)` of a knot `K`, a point `(l, m)` lies in the
deformation variety of `K` exactly when some representation of the group of `K` in `SL₂(ℂ)` has
a common eigenvector of the images of `ℓ` and `μ` with eigenvalues `l` and `m`. -/
theorem mem_deformationVariety_iff_exists_eigenvector {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K μ ℓ) {p : Fin 2 → ℂ} :
    p ∈ deformationVariety K ↔
      ∃ (ρ : FundamentalGroup K.complement x →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
        (v : Fin 2 → ℂ), v ≠ 0 ∧ Matrix.mulVec (ρ ℓ).1 v = p 0 • v ∧
          Matrix.mulVec (ρ μ).1 v = p 1 • v := by
  rw [deformationVariety_eq hp]
  exact APolynomial.mem_eigenvalueSet_iff_exists_eigenvector

/-- Characterisation by characters. For a peripheral pair `(μ, ℓ)` of a knot `K`, the deformation
variety of `K` is the set of the pairs `(l, m)` of non-zero numbers such that some representation
`ρ` of the group of `K` in `SL₂(ℂ)` has, on the peripheral subgroup, the character of the
diagonal representation `ℓ ↦ diag(l, l⁻¹)`, `μ ↦ diag(m, m⁻¹)`: the trace of
`ρ (ℓ ^ a * μ ^ b)` is `l ^ a * m ^ b + (l ^ a * m ^ b)⁻¹` for all integers `a` and `b`. So the
deformation variety is the lift, to the pairs of non-zero numbers, of the image of the
restriction map from the characters of the group of the knot to the characters of the peripheral
subgroup. -/
theorem deformationVariety_eq_setOf_trace {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K μ ℓ) :
    deformationVariety K = {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
      ∃ ρ : FundamentalGroup K.complement x →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
        ∀ a b : ℤ, Matrix.trace (ρ (ℓ ^ a * μ ^ b)).1 =
          p 0 ^ a * p 1 ^ b + (p 0 ^ a * p 1 ^ b)⁻¹} := by
  rw [deformationVariety_eq hp]
  ext p
  exact APolynomial.mem_eigenvalueSet_iff_trace hp.commute.symm

/-- Link. The Zariski closure in `ℂ²` of the deformation variety of a knot is the closed
deformation variety `APolynomial.deformationVariety` of the group of the knot with any peripheral
pair, the set whose one-dimensional components the A-polynomials cut out. -/
theorem zeroLocus_vanishingIdeal_deformationVariety_eq {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K μ ℓ) :
    zeroLocus ℂ (vanishingIdeal ℂ (deformationVariety K)) =
      APolynomial.deformationVariety (FundamentalGroup K.complement x) ℓ μ :=
  zeroLocus_vanishingIdeal_deformationVariety hp

/-- Characterisation of the closure. For a peripheral pair `(μ, ℓ)` of a knot `K`, a point of
`ℂ²` lies in the Zariski closure of the deformation variety of `K` exactly when every polynomial
that vanishes at the pairs `(l, m)` of upper left entries of `ρ ℓ` and `ρ μ`, for the
representations `ρ` of the group of `K` in `SL₂(ℂ)` making both upper triangular, vanishes at
it. -/
theorem mem_zeroLocus_vanishingIdeal_deformationVariety_iff {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K μ ℓ) {p : Fin 2 → ℂ} :
    p ∈ zeroLocus ℂ (vanishingIdeal ℂ (deformationVariety K)) ↔
      ∀ f : MvPolynomial (Fin 2) ℂ,
        (∀ (ρ : FundamentalGroup K.complement x →* Matrix.SpecialLinearGroup (Fin 2) ℂ),
          (ρ ℓ) 1 0 = 0 → (ρ μ) 1 0 = 0 → aeval ![(ρ ℓ) 0 0, (ρ μ) 0 0] f = 0) →
          aeval p f = 0 := by
  rw [zeroLocus_vanishingIdeal_deformationVariety hp, APolynomial.mem_deformationVariety_iff]
  refine forall_congr' fun f => imp_congr_left ⟨fun h ρ h1 h2 => ?_, ?_⟩
  · exact h _ ⟨ρ, h1, h2, rfl, rfl⟩
  · rintro h y ⟨ρ, h1, h2, h3, h4⟩
    have hy : y = ![(ρ ℓ) 0 0, (ρ μ) 0 0] := by
      ext i
      fin_cases i
      · exact h3.symm
      · exact h4.symm
    rw [hy]
    exact h ρ h1 h2

/-- Link. The A-polynomials of a knot are the A-polynomials of the group of the knot with any
peripheral pair, at any base point: the choice of the base point, of the meridian and of the
longitude does not matter. -/
theorem isAPolynomial_iff_of_isPeripheralPair {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K μ ℓ)
    (A : MvPolynomial (Fin 2) ℤ) :
    IsAPolynomial K A ↔ _root_.IsAPolynomial (FundamentalGroup K.complement x) ℓ μ A :=
  isAPolynomial_iff hp

/-- Characterisation. A polynomial `A` with integer coefficients is an A-polynomial of a knot `K`
exactly when its coefficients have no common divisor other than `±1`, it has no repeated factor
over `ℂ`, and its zero set is the union of the one-dimensional irreducible components of the
Zariski closure of the deformation variety of `K`. -/
theorem isAPolynomial_iff_zeroLocus_eq_purePart (A : MvPolynomial (Fin 2) ℤ) :
    IsAPolynomial K A ↔ (∀ d : ℤ, C d ∣ A → IsUnit d) ∧
      Squarefree (map (Int.castRingHom ℂ) A) ∧
      zeroLocus ℂ (Ideal.span {map (Int.castRingHom ℂ) A}) =
        purePart ℂ 1 (deformationVariety K) := by
  obtain ⟨x, μ, ℓ, hp⟩ := exists_basePoint_isPeripheralPair K
  rw [isAPolynomial_iff hp, ← purePart_zeroLocus_vanishingIdeal 1 (deformationVariety K),
    zeroLocus_vanishingIdeal_deformationVariety hp]
  rfl

/-- Link. The knot exterior in place of the complement: for a tube `T` of `K`, a base point `b`
of the exterior of `T` and elements `μ` and `ℓ` of the fundamental group of the exterior that the
inclusion in the complement carries to a peripheral pair of `K`, the A-polynomials of `K` are the
A-polynomials of the fundamental group of the exterior with `ℓ` and `μ`. -/
theorem isAPolynomial_iff_exterior (T : Tube K) (b : ↥T.exterior)
    (f : C(↥T.exterior, ↥K.complement))
    (hf : ∀ y : ↥T.exterior, ((f y : ↥K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y)
    (μ ℓ : FundamentalGroup ↥T.exterior b)
    (hp : IsPeripheralPair K (FundamentalGroup.map f b μ) (FundamentalGroup.map f b ℓ))
    (A : MvPolynomial (Fin 2) ℤ) :
    IsAPolynomial K A ↔ _root_.IsAPolynomial (FundamentalGroup ↥T.exterior b) ℓ μ A := by
  rw [isAPolynomial_iff hp]
  exact APolynomial.isAPolynomial_map_exterior_iff T b f hf ℓ μ A

/-- Property. Isotopic knots have the same deformation variety. -/
theorem deformationVariety_eq_of_isotopic (h : K.IsotopicB K') :
    deformationVariety K = deformationVariety K' :=
  h.deformationVariety_eq

/-- Property. Isotopic knots have the same A-polynomials. -/
theorem isAPolynomial_iff_of_isotopic (h : K.IsotopicB K') (A : MvPolynomial (Fin 2) ℤ) :
    IsAPolynomial K A ↔ IsAPolynomial K' A :=
  h.isAPolynomial_iff

/-- Existence and uniqueness. Every knot in the 3-sphere has an A-polynomial `A`, and its
A-polynomials are `A` and `-A` and no others. -/
theorem exists_isAPolynomial_and_forall_iff
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ A : MvPolynomial (Fin 2) ℤ, IsAPolynomial K A ∧
      ∀ B : MvPolynomial (Fin 2) ℤ, IsAPolynomial K B ↔ B = A ∨ B = -A := by
  obtain ⟨A, hA⟩ := exists_isAPolynomial K
  refine ⟨A, hA, fun B => ⟨hA.eq_or_eq_neg, ?_⟩⟩
  rintro (rfl | rfl)
  · exact hA
  · obtain ⟨x, μ, ℓ, hp, hA'⟩ := hA
    exact ⟨x, μ, ℓ, hp, hA'.neg⟩

/-- Property. The sides of the Newton polygon of the A-polynomial of a knot are well defined: two
A-polynomials of one knot have the same sides. -/
theorem IsAPolynomial.isNewtonSide_iff {A B : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial K A)
    (hB : IsAPolynomial K B) (u v : ℤ × ℤ) : B.IsNewtonSide u v ↔ A.IsNewtonSide u v := by
  obtain ⟨x, μ, ℓ, hp, hA'⟩ := hA
  exact _root_.IsAPolynomial.isNewtonSide_iff hA' ((isAPolynomial_iff hp).1 hB) u v

/-- Property. The deformation variety of every knot in the 3-sphere contains the points with
`m ≠ 0` of the line `l = 1`: the abelian representations send a meridian to any diagonal matrix
and the longitude, which is null-homologous, to the identity. -/
theorem line_subset_deformationVariety
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    {x : Fin 2 → ℂ | x 0 = 1 ∧ x 1 ≠ 0} ⊆ deformationVariety K := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T, hz, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  have hp : IsPeripheralPair K (T.meridianClass 0) (T.parallelClass 0) :=
    ⟨T, hz, ho, Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
  rw [deformationVariety_eq hp]
  have hψ : Function.Bijective (zpowersHom _ (Abelianization.of (T.meridianClass 0))) := by
    refine ⟨fun a b h => ?_, fun a => ?_⟩
    · simp only [zpowersHom_apply] at h
      exact Multiplicative.toAdd.injective (T.of_meridianClass_zpow_injective h)
    · have ha : a ∈ Subgroup.zpowers (Abelianization.of (T.meridianClass 0)) := by
        rw [T.zpowers_of_meridianClass]
        trivial
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ha
      exact ⟨Multiplicative.ofAdd k, by simpa [zpowersHom_apply] using hk⟩
  refine APolynomial.line_subset_eigenvalueSet_of_hom_int
    ((MulEquiv.ofBijective _ hψ).symm.toMonoidHom.comp Abelianization.of) ?_ ?_
  · show (MulEquiv.ofBijective _ hψ).symm (Abelianization.of (T.parallelClass 0)) = 1
    rw [hp.abelianization_of_eq_one, map_one]
  · show (MulEquiv.ofBijective _ hψ).symm (Abelianization.of (T.meridianClass 0)) =
      Multiplicative.ofAdd 1
    rw [MulEquiv.symm_apply_eq]
    simp [zpowersHom_apply]

/-- Property. The Zariski closure of the deformation variety of every knot in the 3-sphere
contains the whole line `l = 1`, the component of the abelian representations. -/
theorem line_subset_zeroLocus_vanishingIdeal_deformationVariety
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    {x : Fin 2 → ℂ | x 0 = 1} ⊆ zeroLocus ℂ (vanishingIdeal ℂ (deformationVariety K)) := by
  rw [← PlaneLocus.zeroLocus_vanishingIdeal_puncturedLine]
  exact zeroLocus_anti_mono (vanishingIdeal_anti_mono (line_subset_deformationVariety K))

/-- Property. An A-polynomial of a knot is divisible by `X 0 - 1`, that is by `l - 1`, unless it
is `±1`: the line `l = 1` of the abelian representations is an irreducible component of the
deformation variety, unless that variety is the whole plane. -/
theorem IsAPolynomial.eq_one_or_eq_neg_one_or_X_sub_one_dvd {A : MvPolynomial (Fin 2) ℤ}
    (hA : IsAPolynomial K A) : A = 1 ∨ A = -1 ∨ (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ∣ A := by
  obtain ⟨x, μ, ℓ, hp, hA'⟩ := hA
  refine hA'.eq_one_or_eq_neg_one_or_X_sub_one_dvd ?_
  rw [← zeroLocus_vanishingIdeal_deformationVariety hp]
  exact line_subset_zeroLocus_vanishingIdeal_deformationVariety K

/-- Property. The deformation variety of a knot is reciprocal: with a point `(l, m)` it contains
the point `(1 / l, 1 / m)`, the pair of eigenvalues on the other common eigenvector of the images
of the longitude and the meridian, which commute. -/
theorem inv_mem_deformationVariety {p : Fin 2 → ℂ} (hp : p ∈ deformationVariety K) :
    (fun i => (p i)⁻¹) ∈ deformationVariety K := by
  obtain ⟨x, μ, ℓ, hpair, hx⟩ := hp
  exact ⟨x, μ, ℓ, hpair, APolynomial.inv_mem_eigenvalueSet_of_commute hpair.commute.symm hx⟩

open scoped ContDiff in
/-- Property (mirror rule). Let `Φ` be a diffeomorphism of the 3-sphere that reverses the
orientation. The deformation variety of the mirror image `Φ ∘ K` is that of `K` with the
eigenvalue of the meridian inverted: `(l, m)` lies in the first exactly when `(l, 1 / m)` lies in
the second. -/
theorem mem_deformationVariety_mapDiffeo_of_reverses
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Reverses (Manifold.sphereOrientation 3) Φ)
    {p : Fin 2 → ℂ} :
    p ∈ deformationVariety (K.mapDiffeo Φ) ↔ ![p 0, (p 1)⁻¹] ∈ deformationVariety K := by
  obtain ⟨-, x, μ, ℓ, hp, -⟩ := exists_isAPolynomial K
  obtain ⟨-, x', μ', ℓ', hp', -⟩ := exists_isAPolynomial (K.mapDiffeo Φ)
  obtain ⟨e, he1, he2⟩ := hp.exists_mulEquiv_mapDiffeo_of_reverses Φ hΦ hp'
  rw [deformationVariety_eq hp, deformationVariety_eq hp',
    ← APolynomial.mem_eigenvalueSet_inv_right, ← APolynomial.eigenvalueSet_mulEquiv e,
    he2, map_inv, he1, inv_inv]

/-- Example. The unknot, the great circle of the 3-sphere, has deformation variety the line
`l = 1` without its point `m = 0`. -/
theorem deformationVariety_greatCircle :
    deformationVariety SphereTube.greatCircle = {x | x 0 = 1 ∧ x 1 ≠ 0} := by
  rw [deformationVariety_eq SphereTube.isPeripheralPair_tube_zero]
  exact Set.ext SphereTube.exists_hom_tube_zero_iff

/-- Non-example. The point `(1, 0)` of the line `l = 1` and the point `(2, 2)` are not in the
deformation variety of the unknot; the point `(1, 2)` is. -/
theorem not_mem_deformationVariety_greatCircle :
    (![1, 0] : Fin 2 → ℂ) ∉ deformationVariety SphereTube.greatCircle ∧
      (![2, 2] : Fin 2 → ℂ) ∉ deformationVariety SphereTube.greatCircle ∧
      (![1, 2] : Fin 2 → ℂ) ∈ deformationVariety SphereTube.greatCircle := by
  rw [deformationVariety_greatCircle]
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- Value. The Zariski closure of the deformation variety of the unknot is the whole line
`l = 1`: it contains the point `(1, 0)`, which is not in the deformation variety. -/
theorem zeroLocus_vanishingIdeal_deformationVariety_greatCircle :
    zeroLocus ℂ (vanishingIdeal ℂ (deformationVariety SphereTube.greatCircle)) = {x | x 0 = 1} := by
  rw [deformationVariety_greatCircle, PlaneLocus.zeroLocus_vanishingIdeal_puncturedLine]

/-- Example. The unknot, the great circle of the 3-sphere, has A-polynomial `X 0 - 1`, that is
`l - 1`. -/
theorem isAPolynomial_greatCircle : IsAPolynomial SphereTube.greatCircle (X 0 - 1) := by
  have hp := (SphereTube.isPeripheralPair_greatCircle_iff
    ((SphereTube.groupEquiv ((SphereTube.tube 0).basePoint 0)).symm (Multiplicative.ofAdd 1)) 1).2
    ⟨MulEquiv.apply_symm_apply _ _, rfl⟩
  rw [isAPolynomial_iff hp, ← _root_.IsAPolynomial.mulEquiv_iff (SphereTube.groupEquiv _), map_one,
    MulEquiv.apply_symm_apply]
  exact APolynomial.isAPolynomial_int

/-- Non-example. The constant `1` is not an A-polynomial of the unknot. -/
theorem not_isAPolynomial_greatCircle_one : ¬ IsAPolynomial SphereTube.greatCircle 1 := by
  intro h
  rcases isAPolynomial_greatCircle.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2

/-- Non-example and example. The peripheral pair matters, and isolated points of a deformation
variety are discarded: the constant `1` is not an A-polynomial of the unknot, but it is an
A-polynomial of the group of the unknot, at every base point, with the trivial pair `(1, 1)` in
place of a meridian and the longitude. The deformation variety of the trivial pair is the single
point `(1, 1)`, which has no component of dimension one. -/
theorem not_isAPolynomial_greatCircle_one_and_isAPolynomial_one_one
    (x : SphereTube.greatCircle.complement) :
    ¬ IsAPolynomial SphereTube.greatCircle 1 ∧
      _root_.IsAPolynomial (FundamentalGroup SphereTube.greatCircle.complement x) 1 1 1 :=
  ⟨not_isAPolynomial_greatCircle_one, APolynomial.isAPolynomial_one_one⟩

/-- Non-example. The polynomial `X 1 - 1`, with the two variables exchanged, is not an
A-polynomial of the unknot: the variable `X 0` belongs to the longitude. -/
theorem not_isAPolynomial_greatCircle_X_one_sub_one :
    ¬ IsAPolynomial SphereTube.greatCircle (X 1 - 1) := by
  intro h
  rcases isAPolynomial_greatCircle.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2

/-- Non-example. The square `(X 0 - 1) ^ 2` is not an A-polynomial of the unknot: an A-polynomial
has no repeated factor. -/
theorem not_isAPolynomial_greatCircle_sq :
    ¬ IsAPolynomial SphereTube.greatCircle ((X 0 - 1) ^ 2) := by
  intro h
  rcases isAPolynomial_greatCircle.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2

/-- Non-example. The multiple `2 * (X 0 - 1)` is not an A-polynomial of the unknot: the
coefficients of an A-polynomial have no common divisor other than `±1`. -/
theorem not_isAPolynomial_greatCircle_two_mul :
    ¬ IsAPolynomial SphereTube.greatCircle (2 * (X 0 - 1)) := by
  intro h
  rcases isAPolynomial_greatCircle.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 0]) h1
    norm_num at h2

/-- Example. The right-handed trefoil knot `T(2, 3)` in the 3-sphere has A-polynomial
`(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)`, that is `(l - 1) * (l * m ^ 6 + 1)`. -/
theorem isAPolynomial_torusKnot_two_three :
    IsAPolynomial (torusKnot 2 3 (by decide)) ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1)) :=
  ⟨_, _, _, TrefoilKnot.isPeripheralPair, APolynomial.isAPolynomial_torusKnot_two_three⟩

/-- Example. The deformation variety of the right-handed trefoil knot `T(2, 3)` in the 3-sphere
consists of the points with `m ≠ 0` of the line `l = 1` and of the curve `l * m ^ 6 = -1`. -/
theorem deformationVariety_torusKnot_two_three :
    deformationVariety (torusKnot 2 3 (by decide)) =
      {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 * x 1 ^ 6 = -1)} := by
  rw [deformationVariety_eq TrefoilKnot.isPeripheralPair, TrefoilKnot.eigenvalueSet_eq]

/-- Value. The Zariski closure of the deformation variety of the right-handed trefoil knot
`T(2, 3)` is the union of the line `l = 1` and the curve `l * m ^ 6 = -1`, the zero set of its
A-polynomial. -/
theorem zeroLocus_vanishingIdeal_deformationVariety_torusKnot_two_three :
    zeroLocus ℂ (vanishingIdeal ℂ (deformationVariety (torusKnot 2 3 (by decide)))) =
      {x | x 0 = 1 ∨ x 0 * x 1 ^ 6 = -1} := by
  rw [deformationVariety_torusKnot_two_three, PlaneLocus.zeroLocus_vanishingIdeal_trefoil]

/-- Property. The deformation variety of the trefoil knot `T(2, 3)`, a torus knot, is not
contained in the line `l = 1` of the abelian representations: it contains the point
`(-1 / m ^ 6, m)` for every `m ≠ 0`, so a curve. -/
theorem mem_deformationVariety_torusKnot_two_three {m : ℂ} (hm : m ≠ 0) :
    (![-(m ^ 6)⁻¹, m] : Fin 2 → ℂ) ∈ deformationVariety (torusKnot 2 3 (by decide)) := by
  rw [deformationVariety_torusKnot_two_three]
  refine ⟨by simpa using hm, Or.inr ?_⟩
  have h6 : m ^ 6 ≠ 0 := pow_ne_zero 6 hm
  simp [h6]

/-- Example. The left-handed trefoil knot `T(2, -3)` in the 3-sphere, the mirror image, has
A-polynomial `(X 0 - 1) * (X 0 + X 1 ^ 6)`, that is `(l - 1) * (l + m ^ 6)`. -/
theorem isAPolynomial_torusKnot_two_neg_three :
    IsAPolynomial (torusKnot 2 (-3) (by decide)) ((X 0 - 1) * (X 0 + X 1 ^ 6)) :=
  APolynomial.exists_isPeripheralPair_isAPolynomial_leftTrefoil

/-- Example. The deformation variety of the left-handed trefoil knot `T(2, -3)` in the 3-sphere
consists of the points with `m ≠ 0` of the line `l = 1` and of the curve `l + m ^ 6 = 0`: the
mirror image of a knot has the deformation variety with `m` replaced by its inverse. -/
theorem deformationVariety_torusKnot_two_neg_three :
    deformationVariety (torusKnot 2 (-3) (by decide)) =
      {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 + x 1 ^ 6 = 0)} := by
  have hp : IsPeripheralPair (torusKnot 2 (-3) (by decide))
      ((TorusKnotTube.tube 2 (-3) (by decide) 6).meridianClass 0)
      ((TorusKnotTube.tube 2 (-3) (by decide) 6).parallelClass 0) :=
    ⟨_, (TorusKnotTube.isZeroFramed_tube_iff 2 (-3) (by decide) 6).2 (by norm_num),
      TorusKnotTube.preservesOrientation_tube 2 (-3) (by decide) _, Path.refl _,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
  rw [deformationVariety_eq hp, APolynomial.eigenvalueSet_leftTrefoil]

/-- Non-example. The deformation variety tells the two trefoil knots apart: the point `(-1, 1)`
lies in both, but the point `(-1 / 64, 2)` of the right-handed trefoil is not in the deformation
variety of the left-handed one. -/
theorem not_mem_deformationVariety_torusKnot_two_neg_three :
    (![-(2 ^ 6)⁻¹, 2] : Fin 2 → ℂ) ∈ deformationVariety (torusKnot 2 3 (by decide)) ∧
      (![-(2 ^ 6)⁻¹, 2] : Fin 2 → ℂ) ∉ deformationVariety (torusKnot 2 (-3) (by decide)) := by
  refine ⟨mem_deformationVariety_torusKnot_two_three two_ne_zero, ?_⟩
  rw [deformationVariety_torusKnot_two_neg_three]
  rintro ⟨-, h | h⟩
  · norm_num at h
  · norm_num at h

/-- Non-example. The A-polynomial tells the two trefoil knots apart: the polynomial
`(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)` of the right-handed trefoil is not an A-polynomial of the
left-handed one. -/
theorem not_isAPolynomial_torusKnot_two_neg_three :
    ¬ IsAPolynomial (torusKnot 2 (-3) (by decide)) ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1)) := by
  intro h
  rcases isAPolynomial_torusKnot_two_neg_three.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 2]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 2]) h1
    norm_num at h2

/-- Non-example. Without the factor `X 0 - 1` of the abelian representations, the polynomial
`X 0 * X 1 ^ 6 + 1` is not an A-polynomial of the trefoil knot. -/
theorem not_isAPolynomial_torusKnot_two_three_without_factor :
    ¬ IsAPolynomial (torusKnot 2 3 (by decide)) (X 0 * X 1 ^ 6 + 1) := by
  intro h
  rcases isAPolynomial_torusKnot_two_three.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2

/-- Non-example. The trefoil knot is not the unknot: the polynomial `X 0 - 1` is not an
A-polynomial of the trefoil knot, and the point `(-1, 1)` of its deformation variety is not on
the line `l = 1`. -/
theorem not_isAPolynomial_torusKnot_two_three_X_sub_one :
    ¬ IsAPolynomial (torusKnot 2 3 (by decide)) (X 0 - 1) ∧
      (![-1, 1] : Fin 2 → ℂ) ∈ deformationVariety (torusKnot 2 3 (by decide)) := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases isAPolynomial_torusKnot_two_three.eq_or_eq_neg h with h1 | h1
    · have h2 := congrArg (eval ![3, 1]) h1
      norm_num at h2
    · have h2 := congrArg (eval ![3, 1]) h1
      norm_num at h2
  · rw [deformationVariety_torusKnot_two_three]
    exact ⟨by simp, Or.inr (by simp)⟩

/-- Example. The figure-eight knot: a knot of `ℝ³` that is the closed braid of the word
`σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands, seen in the 3-sphere, has A-polynomial `(X 0 - 1) * P` with
`P = X 1 ^ 4 * X 0 ^ 2 - (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4`, that
is `(l - 1) (m⁴ l² - (m⁸ - m⁶ - 2 m⁴ - m² + 1) l + m⁴)`. -/
theorem isAPolynomial_of_isClosedBraid_figureEightWord
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : Braid.IsClosedBraid Braid.figureEightWord L) :
    IsAPolynomial L.toSphere ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
      (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4)) := by
  obtain ⟨x, μ, ℓ, Θ, hp, hμ, hℓ⟩ := hL.exists_isPeripheralPair_figureEight
  exact ⟨x, μ, ℓ, hp, (_root_.IsAPolynomial.mulEquiv_iff Θ).1
    (APolynomial.isAPolynomial_figureEight_artin (Θ μ) (Θ ℓ) hμ hℓ)⟩

/-- Link. The figure-eight knot `t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` is
isotopic to a closed braid of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands. -/
theorem exists_isClosedBraid_figureEightWord_isotopic :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid Braid.figureEightWord L ∧ L.IsotopicB figureEight := by
  obtain ⟨w, L', hw, hL', hiso⟩ := Braid.ClosedBraid.isClosure_figureEight
  obtain ⟨L, hL, hiso'⟩ := hL'.exists_isotopic_of_mk_eq (w' := Braid.figureEightWord)
    (hw.trans Braid.ClosedBraid.mk_figureEightWord.symm)
  exact ⟨L, hL, hiso'.symm.trans hiso⟩

/-- Example. The figure-eight knot in the 3-sphere, a hyperbolic knot, has A-polynomial
`(X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 - (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4)`,
that is `(l - 1) (m⁴ l² - (m⁸ - m⁶ - 2 m⁴ - m² + 1) l + m⁴)`: the factor `l - 1` times `-l m⁴`
times the Laurent polynomial `-2 + m⁴ + m⁻⁴ - m² - m⁻² - l - l⁻¹`. -/
theorem isAPolynomial_figureEight :
    IsAPolynomial figureEight.toSphere ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
      (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4)) := by
  obtain ⟨L, hL, hiso⟩ := exists_isClosedBraid_figureEightWord_isotopic
  rw [← isAPolynomial_iff_of_isotopic hiso.toSphere]
  exact isAPolynomial_of_isClosedBraid_figureEightWord hL

/-- Example. The deformation variety of the figure-eight knot in the 3-sphere consists of the
points with `m ≠ 0` of the line `l = 1` and of the curve
`m⁴ + l (-1 + m² + 2 m⁴ + m⁶ - m⁸) + l² m⁴ = 0`. -/
theorem deformationVariety_figureEight :
    deformationVariety figureEight.toSphere =
      {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 1 ^ 4 + x 0 * (-1 + x 1 ^ 2 + 2 * x 1 ^ 4 + x 1 ^ 6 - x 1 ^ 8) +
        x 0 ^ 2 * x 1 ^ 4 = 0)} := by
  obtain ⟨L, hL, hiso⟩ := exists_isClosedBraid_figureEightWord_isotopic
  obtain ⟨x, μ, ℓ, Θ, hp, hμ, hℓ⟩ := hL.exists_isPeripheralPair_figureEight
  rw [← deformationVariety_eq_of_isotopic hiso.toSphere, deformationVariety_eq hp,
    ← APolynomial.eigenvalueSet_mulEquiv Θ,
    APolynomial.eigenvalueSet_figureEight_artin (Θ μ) (Θ ℓ) hμ hℓ]

/-- Value. The Zariski closure of the deformation variety of the figure-eight knot is the union of
the line `l = 1` and the curve `m⁴ + l (-1 + m² + 2 m⁴ + m⁶ - m⁸) + l² m⁴ = 0`, the zero set of
its A-polynomial: the closure adds the two points `(1, 0)` and `(0, 0)`. -/
theorem zeroLocus_vanishingIdeal_deformationVariety_figureEight :
    zeroLocus ℂ (vanishingIdeal ℂ (deformationVariety figureEight.toSphere)) =
      {x | x 0 = 1 ∨ x 1 ^ 4 + x 0 * (-1 + x 1 ^ 2 + 2 * x 1 ^ 4 + x 1 ^ 6 - x 1 ^ 8) +
        x 0 ^ 2 * x 1 ^ 4 = 0} := by
  rw [deformationVariety_figureEight, PlaneLocus.zeroLocus_vanishingIdeal_figureEight]

/-- Example. The point `(-1, 1)` of the complete hyperbolic structure of the figure-eight knot
lies in its deformation variety, off the line `l = 1` of the abelian representations. -/
theorem neg_one_one_mem_deformationVariety_figureEight :
    (![-1, 1] : Fin 2 → ℂ) ∈ deformationVariety figureEight.toSphere := by
  rw [deformationVariety_figureEight]
  refine ⟨by simp, Or.inr ?_⟩
  simp
  norm_num

/-- Non-example. The polynomial `X 0 - 1` of the unknot is not an A-polynomial of the figure-eight
knot. -/
theorem not_isAPolynomial_figureEight_X_sub_one :
    ¬ IsAPolynomial figureEight.toSphere (X 0 - 1) := by
  intro h
  rcases isAPolynomial_figureEight.eq_or_eq_neg h with h1 | h1
  · have h2 := congrArg (eval ![2, 1]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![2, 1]) h1
    norm_num at h2

end Knot
