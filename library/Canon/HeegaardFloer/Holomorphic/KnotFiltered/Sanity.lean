/-
Tests for the knot-filtered Heegaard Floer complex.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Alexander.NormalizedPolynomial.Sanity
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface.Sanity
import Canon.HeegaardFloer.Holomorphic.LinkComplex.Sanity
import Canon.Manifold3.KnotDiagram.Sanity
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.HeegaardFloer.BigonDifferential
import Canon.Lemmas.HeegaardFloer.CrossingTransverse
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.FoldedDisk
import Canon.Lemmas.HeegaardFloer.MonomialSpan
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.SlitDisk
import Canon.Lemmas.HeegaardFloer.SphereDiagram
import Canon.Lemmas.HeegaardFloer.StandardPath
import Canon.Lemmas.HeegaardFloer.StripObstruction
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Lemmas.HeegaardFloer.VanishingDifferential
import Canon.Lemmas.Knot.CliffordUnknot
import Canon.Lemmas.Knot.LinkAmbient
import Canon.Lemmas.KnotFloer.CliffordTriple
import Canon.Lemmas.Manifold3.CliffordKnotDiagram
import Mathlib.Tactic

/-!
# Tests for `HeegaardFloer.IsKnotFilteredComplex`

* The gradings of the module: an element lies in the level `s` of the knot filtration exactly
  when each of its monomials `U^i x` has `A(x) - i ≤ s`; the element `U^i x` has Alexander
  grading `A(x) - i` and Maslov grading `M(x) - 2i`; the levels increase, exhaust the module,
  and `U` lowers the level by exactly one; the levels are those of the Alexander filtration of
  the link Floer complex for one component and one variable.
* The sum `∑ₓ (-1)^{M(x)} t^{A(x)}`: its value for the bidegrees of the three generators of the
  genus one diagram of the trefoil is `t - 1 + t⁻¹`, for those of the figure eight knot
  `-t + 3 - t⁻¹`; a shift of the Maslov grading by one changes its sign, and two generators of
  the same Alexander grading and different parity cancel.
* Homology `F₂` in grading zero: for one generator and the zero differential, exactly when the
  generator has grading zero; never for two generators and the zero differential, nor when
  every cycle is a boundary; for three generators of which two cancel, exactly when the third
  has grading zero.
* The hat differential is the hat differential of the link Floer complex in which both
  basepoints are `w`; gradings of the link Floer complex for one component and one pair of
  basepoints are relative gradings of the knot-filtered complex.
* The path: it is a smooth path of almost complex structures, and nothing more is asked when
  the tori do not meet; the identity of the tangent spaces of the plane is excluded, whatever
  the curves; multiplication by `i` has finite moduli spaces for a line and a punctured circle
  in the plane, where the class of the bigon has one holomorphic disk and the other classes of
  Maslov index one have none, and it has not when the whole plane is taken for both curves,
  where a class of Maslov index one has infinitely many unparametrised holomorphic disks; with
  no curves every family of endomorphisms qualifies; and so does multiplication by `i` for a half
  line that crosses the unit circle once, although a class of index two has infinitely many
  unparametrised holomorphic disks there, the discs with a slit.
* Transversality: the constant disk at the origin of the plane, with the real axis as both
  curves, is not cut out transversally, its linearised equation not being onto; nor is the
  constant disk when the whole plane is taken for both curves, whose class has Maslov index one
  among others, so that multiplication by `i` has then no transversally cut out moduli spaces;
  with no curves the moduli space of the one class is not empty and is cut out transversally;
  in dimension one, the moduli space of a class between the real and the imaginary axis holds
  the constant disk and is cut out transversally, its sections being real on both edges.
* The diagram: the Riemann sphere with no curves and the basepoints `0` and `∞` is a Heegaard
  diagram of the unknot, of genus zero; one point cannot serve as both basepoints; the
  basepoints lie off the curves; a surface that is not compact, such as the plane of the tests
  below, carries no diagram; exchanging the basepoints reverses the knot.
* The Maslov index and the multiplicities: on a diagram of a knot every class of Whitney disks
  has exactly one index and exactly one multiplicity at each basepoint, and the angles at the
  corners do not depend on the coordinates of the surface.
* The knot: a knot-filtered complex lives on a compact surface, its generators are the
  unordered tuples with a point on each curve of either family, its path is a smooth path of
  almost complex structures for which the linearised equation at a holomorphic disk of Maslov
  index one is always solvable, its differential is `∂⁻` for one basepoint, and its two basepoints
  differ; the sum `∑ₓ (-1)^{M(x)} t^{A(x)}` of a knot-filtered complex of a knot is its
  normalised Alexander polynomial, whatever the diagram: `1` for the unknot, `t - 1 + t⁻¹` for
  the trefoil, `t² - t + 1 - t⁻¹ + t⁻²` for the torus knot `T(2, 5)`; the element `U^i x` lies
  in the level `s` exactly when `A(x) - i ≤ s` and in the Maslov piece `M(x) - 2i`; the
  differential lowers the Maslov grading by one, and at `U = 0` its homology is that of the
  three-sphere, in Maslov grading zero; exchanging the basepoints turns `A` into `-A` and `M`
  into `M - 2A`, up to constants.
* Genus zero, in the one-point model of the symmetric product: the hat differential vanishes,
  every family of endomorphisms is a path with finite moduli spaces, and every pair of
  functions is a pair of relative gradings; the laws of the complex hold for a knot exactly
  when the differential vanishes, the generator has Maslov grading zero and the monomial of its
  Alexander grading is the normalised Alexander polynomial of the knot: for the unknot, when
  both gradings and the differential vanish; for the trefoil, never.
* Genus zero, in the symmetric product itself: on a Riemann surface with no curves the data are
  the knot-filtered complex of a knot exactly when the surface with its two basepoints is a
  diagram of the knot, the generator has Maslov grading zero, the monomial of its Alexander
  grading is the normalised Alexander polynomial of the knot and the differential vanishes.  The
  Riemann sphere with the basepoints `0` and `∞` carries the knot-filtered complex of the unknot,
  with its generator in bidegree `(0, 0)`, for every family of endomorphisms of the tangent
  spaces of the one-point symmetric product; for the unknot both gradings and the differential
  must vanish; and no surface without curves carries a knot-filtered complex of the trefoil.
* Genus one: the diagram of the round unknot through the Clifford torus carries a knot-filtered
  complex for a nearly symmetric path, and in every one both gradings and the differential
  vanish.
* The laws on curves in the plane, which are not Heegaard diagrams.  A line and a punctured
  circle, with two generators joined by one holomorphic bigon: the relative gradings are the
  functions with `M(-1) - M(1) = 1 - 2 n_w` and `A(-1) - A(1) = n_z - n_w`, where `n_w`, `n_z`
  count how often the bigon crosses the basepoints; the hat differential counts the bigon
  exactly when it avoids `w`; and in either case the homology of the hat complex is not `F₂`.
* The unit circle and a segment that ends on it, with one generator and a disk from it to
  itself that opens a half disc to the whole disc: with one basepoint inside the circle and
  one outside there is no Alexander grading; with both basepoints outside, the laws of the
  differential and of the Maslov grading say that the differential vanishes and the generator
  has grading zero.
-/

namespace HeegaardFloer
namespace KnotFilteredSanity

open scoped Manifold ContDiff LaurentPolynomial

open Metric (sphere)

open IsKnotFilteredComplex

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface

/-- The free module over `F₂[U]` on a set `G` of generators: the module of `CF⁻`. -/
abbrev Chains (G : Type*) : Type _ := G →₀ MvPolynomial (Fin 1) (ZMod 2)

/-! ### The knot filtration of a free module -/

section Filtration

variable {G : Type*} (A : G → ℤ)

/-- Property. An element lies in the level `s` of the knot filtration exactly when each of its
monomials `U^i · x` has `A(x) - i ≤ s`. -/
theorem mem_level_iff (s : ℤ) (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    c ∈ level A s ↔ ∀ x, ∀ m ∈ (c x).support, A x - (m 0 : ℤ) ≤ s :=
  MonomialSpan.mem_span_iff (fun x i => A x - (i : ℤ) ≤ s) c

/-- Value. The element `U^i · x` lies in the level `s` exactly when `A(x) - i ≤ s`: its
Alexander grading is `A(x) - i`. -/
theorem single_X_pow_mem_level_iff (s : ℤ) (x : G) (i : ℕ) :
    (Finsupp.single x (MvPolynomial.X 0 ^ i) : G →₀ MvPolynomial (Fin 1) (ZMod 2)) ∈
      level A s ↔ A x - (i : ℤ) ≤ s :=
  MonomialSpan.single_X_pow_mem_span_iff (fun x i => A x - (i : ℤ) ≤ s) x i

/-- Value. A generator `x` lies in the level `s` exactly when `A(x) ≤ s`. -/
theorem single_one_mem_level_iff (s : ℤ) (x : G) :
    (Finsupp.single x 1 : G →₀ MvPolynomial (Fin 1) (ZMod 2)) ∈ level A s ↔
      A x ≤ s := by
  have h := single_X_pow_mem_level_iff A s x 0
  rwa [pow_zero, Nat.cast_zero, sub_zero] at h

/-- Value. The element `U^i · x` has Maslov grading `M(x) - 2i`, and no other. -/
theorem single_X_pow_mem_maslovPiece_iff (M : G → ℤ) (e : ℤ) (x : G) (i : ℕ) :
    (Finsupp.single x (MvPolynomial.X 0 ^ i) : G →₀ MvPolynomial (Fin 1) (ZMod 2)) ∈
      maslovPiece M e ↔ M x - 2 * (i : ℤ) = e := by
  rw [MvPolynomial.X_pow_eq_monomial, LinkComplexSanity.single_monomial_mem_maslovPiece_iff,
    Fin.sum_univ_one, Finsupp.single_eq_same]

/-- Property. The levels increase with `s`. -/
theorem level_mono {s t : ℤ} (h : s ≤ t) :
    level A s ≤ level A t := by
  intro c hc
  rw [mem_level_iff] at hc ⊢
  exact fun x m hm => (hc x m hm).trans h

/-- Property. The variable `U` lowers the level by exactly one: `U · c` lies in the level
`s - 1` exactly when `c` lies in the level `s`. -/
theorem X_smul_mem_level_iff (s : ℤ) (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c ∈ level A (s - 1) ↔
      c ∈ level A s := by
  classical
  rw [mem_level_iff, mem_level_iff]
  constructor
  · intro h x m hm
    have hm' : Finsupp.single 0 1 + m ∈
        (((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c) x).support := by
      rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.support_X_mul]
      exact Finset.mem_map.mpr ⟨m, hm, rfl⟩
    have := h x _ hm'
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one] at this
    linarith
  · intro h x m hm
    rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.support_X_mul] at hm
    obtain ⟨m', hm', rfl⟩ := Finset.mem_map.mp hm
    have := h x m' hm'
    simp only [addLeftEmbedding_apply, Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add,
      Nat.cast_one]
    linarith

/-- Property. The filtration is exhaustive: every element lies in some level. -/
theorem exists_mem_level (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    ∃ s, c ∈ level A s := by
  classical
  refine ⟨∑ x ∈ c.support, |A x|, ?_⟩
  rw [mem_level_iff]
  intro x m hm
  have hx : x ∈ c.support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    rw [h0] at hm
    simp at hm
  have h1 : |A x| ≤ ∑ x ∈ c.support, |A x| :=
    Finset.single_le_sum (f := fun x => |A x|) (fun _ _ => abs_nonneg _) hx
  have h2 := le_abs_self (A x)
  have h3 : (0 : ℤ) ≤ (m 0 : ℤ) := Int.natCast_nonneg _
  linarith

/-- Link. The level `s` of the knot filtration has the same elements as the level `s` of the
Alexander filtration of the link Floer complex for one component and one variable: the
subspace spanned over the field with two elements is a submodule over `F₂[U]`. -/
theorem coe_level (s : ℤ) :
    (level A s : Set (G →₀ MvPolynomial (Fin 1) (ZMod 2))) =
      alexanderLevel (fun _ : Fin 1 => ()) (fun x _ => (A x : ℚ)) (fun _ => (s : ℚ)) := by
  ext c
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_level_iff,
    LinkComplexSanity.mem_alexanderLevel_iff]
  constructor
  · intro h x m hm j
    have := h x m hm
    simp only [Finset.filter_true, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact_mod_cast this
  · intro h x m hm
    have := h x m hm ()
    simp only [Finset.filter_true, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at this
    exact_mod_cast this

end Filtration

/-! ### The sum `∑ₓ (-1)^{M(x)} t^{A(x)}` -/

section EulerSum

/-- Value. For one generator the sum is the one term `(-1)^M t^A`. -/
theorem eulerSum_unique {G : Type*} [Unique G] (M A : G → ℤ) :
    eulerSum M A =
      ((M default).negOnePow : ℤ) • (LaurentPolynomial.T (A default) : ℤ[T;T⁻¹]) :=
  finsum_unique _

/-- Value. For a finite set of generators the sum runs over all of them. -/
theorem eulerSum_eq_sum {G : Type*} [Fintype G] (M A : G → ℤ) :
    eulerSum M A =
      ∑ x, ((M x).negOnePow : ℤ) • (LaurentPolynomial.T (A x) : ℤ[T;T⁻¹]) :=
  finsum_eq_sum_of_fintype _

/-- Value. The three generators of the genus one diagram of the right handed trefoil have the
bidegrees `(0, 1)`, `(-1, 0)`, `(-2, -1)`, and the sum is `t - 1 + t⁻¹`, the symmetrised
Alexander polynomial of the trefoil. -/
theorem eulerSum_trefoil :
    eulerSum (![0, -1, -2] : Fin 3 → ℤ) ![1, 0, -1] =
      (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) := by
  rw [eulerSum_eq_sum, Fin.sum_univ_three]
  have h1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
  have h2 : ((-2 : ℤ).negOnePow : ℤ) = 1 := by decide
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Int.negOnePow_zero, Units.val_one, one_smul, h1, h2, neg_smul,
    LaurentPolynomial.T_zero]
  ring

/-- Link. The sum of these three generators is the normalised Alexander polynomial of the
trefoil knot, the torus knot `T(2, 3)` of the three-sphere: the bidegrees satisfy the clause of
the knot-filtered complex that fixes the Alexander grading. -/
theorem isNormalizedAlexanderPolynomial_eulerSum_trefoil (h : Int.gcd 2 3 = 1) :
    Alexander.IsNormalizedAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement
      (eulerSum (![0, -1, -2] : Fin 3 → ℤ) ![1, 0, -1]) := by
  rw [eulerSum_trefoil]
  exact (Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h _).mpr
    rfl

/-- Non-example. The same three generators with the Alexander gradings shifted by one give the
sum `t² - t + 1`, which is not symmetric, and do not satisfy the clause: the Alexander grading
may not be shifted. -/
theorem not_isNormalizedAlexanderPolynomial_eulerSum_shift (h : Int.gcd 2 3 = 1) :
    eulerSum (![0, -1, -2] : Fin 3 → ℤ) ![2, 1, 0] =
        (LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 : ℤ[T;T⁻¹]) ∧
      ¬ Alexander.IsNormalizedAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement
        (eulerSum (![0, -1, -2] : Fin 3 → ℤ) ![2, 1, 0]) := by
  have hval : eulerSum (![0, -1, -2] : Fin 3 → ℤ) ![2, 1, 0] =
      (LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 : ℤ[T;T⁻¹]) := by
    rw [eulerSum_eq_sum, Fin.sum_univ_three]
    have e1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
    have e2 : ((-2 : ℤ).negOnePow : ℤ) = 1 := by decide
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Int.negOnePow_zero, Units.val_one, one_smul, e1, e2, neg_smul,
      LaurentPolynomial.T_zero]
    ring
  refine ⟨hval, fun h' => ?_⟩
  rw [hval] at h'
  have h1 := (Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h
    _).mp h'
  have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 2) h1
  have c1 : ∀ m : ℤ, m ≠ 0 → (1 : ℤ[T;T⁻¹]).coeff m = 0 := by
    intro m hm
    rw [← LaurentPolynomial.single_zero_one_eq_one, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_neg (Ne.symm hm)]
  simp [c1] at h2

/-- Value. Five generators with the bidegrees of the knot Floer homology of the figure eight
knot, `(1, 1)`, three times `(0, 0)` and `(-1, -1)`, give `-t + 3 - t⁻¹`. -/
theorem eulerSum_figureEight :
    eulerSum (![1, 0, 0, 0, -1] : Fin 5 → ℤ) ![1, 0, 0, 0, -1] =
      (-LaurentPolynomial.T 1 + 3 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) := by
  rw [eulerSum_eq_sum, Fin.sum_univ_five]
  have h1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
  have h2 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four, Int.negOnePow_zero,
    Units.val_one, one_smul, h1, h2, neg_smul, LaurentPolynomial.T_zero]
  ring

/-- Property. Raising the Maslov grading of every generator by one changes the sign of the
sum. -/
theorem eulerSum_add_one {G : Type*} (M A : G → ℤ) :
    eulerSum (fun x => M x + 1) A = -eulerSum M A := by
  unfold eulerSum
  rw [← finsum_neg_distrib]
  refine finsum_congr fun x => ?_
  rw [Int.negOnePow_succ, Units.val_neg, neg_smul]

/-- Non-example. The sum does not see the Maslov grading only through the number of generators:
two generators of the same Alexander grading and Maslov gradings of different parity cancel. -/
theorem eulerSum_cancel :
    eulerSum (![0, 1] : Fin 2 → ℤ) ![0, 0] = 0 := by
  rw [eulerSum_eq_sum, Fin.sum_univ_two]
  have h2 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.negOnePow_zero, Units.val_one,
    one_smul, h2, neg_smul, LaurentPolynomial.T_zero]
  ring

end EulerSum

/-! ### Homology `F₂` in grading zero -/

section SphereHomology

variable {G : Type*}

/-- Example. For one generator and the zero differential the homology is `F₂` in grading zero
exactly when the generator has grading zero. -/
theorem isSphereHomology_zero_iff_of_unique [Unique G] (M : G → ℤ) :
    IsSphereHomology (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) M ↔ M default = 0 := by
  constructor
  · rintro ⟨c, hc, -, hnot, -⟩
    have hc0 : c ≠ 0 := fun h0 => hnot (h0 ▸ Submodule.zero_mem _)
    obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hc0
    rw [Finsupp.zero_apply] at hx
    have hmem := (Finsupp.mem_supported (ZMod 2) c).mp hc (Finsupp.mem_support_iff.mpr hx)
    rw [Unique.eq_default x] at hmem
    exact hmem
  · intro h
    have hs : ∀ c : G →₀ ZMod 2, c = Finsupp.single default (c default) := fun c =>
      Finsupp.ext fun x => by rw [Unique.eq_default x, Finsupp.single_eq_same]
    refine ⟨Finsupp.single default 1, ?_, LinearMap.zero_apply _, ?_, fun c' _ => ?_⟩
    · rw [Finsupp.mem_supported]
      intro x hx
      rw [Unique.eq_default x]
      exact h
    · rintro ⟨d, hd⟩
      rw [LinearMap.zero_apply] at hd
      have := congrArg (fun c : G →₀ ZMod 2 => c default) hd
      simp at this
    · by_cases h0 : c' default = 0
      · left
        rw [hs c', h0, Finsupp.single_zero]
        exact Submodule.zero_mem _
      · right
        rw [hs c', LinkComplexSanity.eq_one_of_ne_zero _ h0, sub_self]
        exact Submodule.zero_mem _

/-- Non-example. With two different generators and the zero differential the homology has more
than two elements, whatever the gradings. -/
theorem not_isSphereHomology_zero_of_ne {x y : G} (hxy : x ≠ y) (M : G → ℤ) :
    ¬ IsSphereHomology (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) M := by
  classical
  rintro ⟨c, -, -, -, h⟩
  have hr : ∀ c' : G →₀ ZMod 2,
      c' ∈ LinearMap.range (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) → c' = 0 := by
    rintro c' ⟨d, rfl⟩
    exact LinearMap.zero_apply d
  have key : ∀ c' : G →₀ ZMod 2, c' = 0 ∨ c' = c := fun c' =>
    (h c' (LinearMap.zero_apply c')).imp (hr c') fun h' => sub_eq_zero.mp (hr _ h')
  have hx : (Finsupp.single x 1 : G →₀ ZMod 2) ≠ 0 := by simp
  have hy : (Finsupp.single y 1 : G →₀ ZMod 2) ≠ 0 := by simp
  have e1 := (key (Finsupp.single x 1)).resolve_left hx
  have e2 := (key (Finsupp.single y 1)).resolve_left hy
  have e3 : (Finsupp.single x (1 : ZMod 2)) x = (Finsupp.single y (1 : ZMod 2)) x := by
    rw [e1, e2]
  rw [Finsupp.single_eq_same, Finsupp.single_apply, if_neg hxy.symm] at e3
  exact one_ne_zero e3

/-- Non-example. When every cycle is a boundary the homology vanishes and is not `F₂`. -/
theorem not_isSphereHomology_of_ker_le_range {hatD : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    (h : LinearMap.ker hatD ≤ LinearMap.range hatD) (M : G → ℤ) : ¬ IsSphereHomology hatD M := by
  rintro ⟨c, -, hc, hnot, -⟩
  exact hnot (h (LinearMap.mem_ker.mpr hc))

/-- Example. Three generators, the first sent to the second and the others to zero, as in the
hat complex of a diagram of the three-sphere with one bigon that avoids the basepoint: the
homology is spanned by the third generator, and it is `F₂` in grading zero exactly when the
third generator has grading zero, whatever the gradings of the two that cancel. -/
theorem isSphereHomology_three_iff (M : Fin 3 → ℤ) :
    IsSphereHomology (Finsupp.linearCombination (ZMod 2)
      (![Finsupp.single 1 1, 0, 0] : Fin 3 → (Fin 3 →₀ ZMod 2))) M ↔ M 2 = 0 := by
  have hD : ∀ c : Fin 3 →₀ ZMod 2, Finsupp.linearCombination (ZMod 2)
      (![Finsupp.single 1 1, 0, 0] : Fin 3 → (Fin 3 →₀ ZMod 2)) c = Finsupp.single 1 (c 0) := by
    intro c
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype c
      (fun i a => a • (![Finsupp.single 1 1, 0, 0] : Fin 3 → (Fin 3 →₀ ZMod 2)) i)
      (fun i => zero_smul _ _), Fin.sum_univ_three]
    simp
  have hrange : ∀ c : Fin 3 →₀ ZMod 2, c 0 = 0 → c 2 = 0 →
      c ∈ LinearMap.range (Finsupp.linearCombination (ZMod 2)
        (![Finsupp.single 1 1, 0, 0] : Fin 3 → (Fin 3 →₀ ZMod 2))) := by
    intro c h0 h2
    refine ⟨Finsupp.single 0 (c 1), ?_⟩
    rw [hD, Finsupp.single_eq_same]
    refine Finsupp.ext fun i => ?_
    fin_cases i
    · simp [h0]
    · simp
    · simp [h2]
  constructor
  · rintro ⟨c, hc, hcyc, hnot, -⟩
    rw [hD, Finsupp.single_eq_zero] at hcyc
    have h2 : c 2 ≠ 0 := fun h2 => hnot (hrange c hcyc h2)
    exact (Finsupp.mem_supported (ZMod 2) c).mp hc (Finsupp.mem_support_iff.mpr h2)
  · intro h
    refine ⟨Finsupp.single 2 1, ?_, ?_, ?_, fun c' hc' => ?_⟩
    · rw [Finsupp.mem_supported]
      intro x hx
      have hx2 : x = 2 := by
        by_contra hne
        rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at hx
        exact hx rfl
      rw [hx2]
      exact h
    · rw [hD]
      simp
    · rintro ⟨d, hd⟩
      rw [hD] at hd
      have := congrArg (fun c : Fin 3 →₀ ZMod 2 => c 2) hd
      simp at this
    · rw [hD, Finsupp.single_eq_zero] at hc'
      by_cases h2 : c' 2 = 0
      · exact Or.inl (hrange c' hc' h2)
      · refine Or.inr (hrange _ ?_ ?_)
        · simp [hc']
        · simp [LinkComplexSanity.eq_one_of_ne_zero _ h2]

/-- The value at `U = 0` of an element of the free module over `F₂[U]`. -/
noncomputable def atZero (c : Chains G) : G →₀ ZMod 2 :=
  Finsupp.mapRange MvPolynomial.constantCoeff (map_zero _) c

/-- Property. When the homology of the differential at `U = 0` is `F₂` in grading zero, some `c` of
Maslov grading zero is a cycle at `U = 0`, and there the cycles are the boundaries and the sums of
`c` and a boundary. -/
theorem exists_mem_maslovPiece_of_isSphereHomology {δ : Chains G →+ Chains G}
    {hatD : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {M : G → ℤ}
    (hδ : ∀ c, atZero (δ c) = hatD (atZero c)) (h : IsSphereHomology hatD M) :
    ∃ c ∈ maslovPiece (l := 1) M 0, atZero (δ c) = 0 ∧ (∀ e, atZero c ≠ atZero (δ e)) ∧
      ∀ c', atZero (δ c') = 0 → ∃ e, atZero c' = atZero (δ e) ∨ atZero c' = atZero (c + δ e) := by
  have hadd : ∀ c c' : Chains G, atZero (c + c') = atZero c + atZero c' :=
    Finsupp.mapRange_add (map_add _)
  have hs : ∀ v : G →₀ ZMod 2, atZero (Finsupp.mapRange MvPolynomial.C (map_zero _) v) = v :=
    fun v => Finsupp.ext fun x => MvPolynomial.constantCoeff_C _ _
  obtain ⟨c, hc, hc0, hcr, hall⟩ := h
  refine ⟨Finsupp.mapRange MvPolynomial.C (map_zero _) c, ?_, ?_, fun e he => hcr ⟨atZero e, ?_⟩,
    fun c' hc' => ?_⟩
  · rw [LinkComplexSanity.mem_maslovPiece_iff]
    intro x m hm
    rw [Finsupp.mapRange_apply, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    obtain ⟨rfl, hx⟩ := (ite_ne_right_iff (a := c x) (b := 0)).1 hm
    simpa using hc (Finsupp.mem_support_iff.2 hx)
  · rw [hδ, hs, hc0]
  · rw [← hδ, ← he, hs]
  · rw [hδ] at hc'
    rcases hall _ hc' with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact ⟨Finsupp.mapRange MvPolynomial.C (map_zero _) v, Or.inl (by rw [hδ, hs, hv])⟩
    · exact ⟨Finsupp.mapRange MvPolynomial.C (map_zero _) v, Or.inr (by
        rw [hadd, hδ, hs, hs, hv, add_sub_cancel])⟩

end SphereHomology

/-! ### The hat differential and the gradings of the link Floer complex -/

section Hat

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (w : S)
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- Link. When the Maslov index and the multiplicity at `w` of a class do not depend on the
representative, the differential of the hat complex for the basepoint `w` is the hat
differential of the link Floer complex in which both basepoints are `w`: the disks that avoid
`w` are counted. -/
theorem hatDifferential_eq_hatFloerDifferential
    (hu : ∀ (x y : X) (φ : WhitneyClass (torus.model q a) (torus.model q b) x y),
      (∀ μ μ', HasClassMaslovIndex q a b φ μ → HasClassMaslovIndex q a b φ μ' → μ = μ') ∧
        ∀ n n', HasClassMultiplicity q a b w φ n → HasClassMultiplicity q a b w φ n' → n = n') :
    IsKnotFilteredComplex.hatDifferential q a b w J =
      hatFloerDifferential q a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => w) J := by
  unfold IsKnotFilteredComplex.hatDifferential hatFloerDifferential diskCount
  refine congrArg (Finsupp.linearCombination (ZMod 2)) (funext fun x => finsum_congr fun y => ?_)
  congr 1
  refine finsum_congr fun φ => ?_
  congr 1
  have hn : HasClassMultiplicity q a b w φ 0 →
      ∀ n, HasClassMultiplicity q a b w φ n ↔ n = 0 := fun h n =>
    ⟨fun h' => (hu _ _ φ).2 _ _ h' h, fun h' => h' ▸ h⟩
  exact propext ⟨fun h => ⟨h.1, fun μ hμ => (hu _ _ φ).1 _ _ hμ h.1, fun _ => ⟨hn h.2, hn h.2⟩⟩,
    fun h => ⟨h.1, ((h.2.2 0).1 0).2 rfl⟩⟩

/-- Link. A Maslov grading and an Alexander grading of the link Floer complex of a link with
one component and one pair of basepoints `w`, `z` are relative gradings of the knot-filtered
complex: the two complexes have the same differences `μ - 2 n_w` and `n_z - n_w`. -/
theorem isRelativeGrading_of_isGrading {z : S} {M A : ↥(torus.model q a ∩ torus.model q b) → ℤ}
    (h : IsGrading.model q a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J
      (fun _ : Fin 1 => (0 : Fin 1)) M fun x _ => (A x : ℚ)) :
    IsRelativeGrading q a b w z M A := by
  obtain ⟨h₁, h₂, -⟩ := h
  refine ⟨fun x y φ μ n hμ hn => ?_, fun x y φ nw nz hw hz => ?_⟩
  · simpa [maslovDifference] using h₁ x y φ μ (fun _ => n) hμ fun _ => hn
  · have := h₂ x y φ 0 (fun _ => nw) (fun _ => nz) (fun _ _ => hw) fun _ _ => hz
    simp [alexanderDifference] at this
    exact_mod_cast this

/-- Link. At `U = 0` the differential `∂⁻` for one basepoint is the differential of the hat
complex, when the generators are finitely many, every class of disks has one Maslov index and one
multiplicity at `w`, and there is a relative Maslov grading. -/
theorem atZero_minusDifferential [Finite ↥(torus.model q a ∩ torus.model q b)]
    (hμ : ∀ (x y : X) (φ : WhitneyClass (torus.model q a) (torus.model q b) x y),
      ∃! μ, HasClassMaslovIndex q a b φ μ)
    (hn : ∀ (x y : X) (φ : WhitneyClass (torus.model q a) (torus.model q b) x y),
      ∃! n, HasClassMultiplicity q a b w φ n)
    {z : S} {M A : ↥(torus.model q a ∩ torus.model q b) → ℤ}
    (hM : IsRelativeGrading q a b w z M A) (c : Chains ↥(torus.model q a ∩ torus.model q b)) :
    atZero (minusDifferential.model q a b (fun _ : Fin 1 => w) J c) =
      IsKnotFilteredComplex.hatDifferential q a b w J (atZero c) := by
  rw [hatDifferential_eq_hatFloerDifferential _ _ _ _ _ fun x y φ =>
    ⟨fun _ _ h h' => (hμ x y φ).unique h h', fun _ _ h h' => (hn x y φ).unique h h'⟩]
  have hfin : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      (Function.support fun k : Fin 1 →₀ ℕ => diskCount q a b J (x : X) (y : X) fun φ =>
        (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
          ∀ (i : Fin 1) n, HasClassMultiplicity q a b w φ n ↔ n = k i).Finite := by
    intro x y
    refine Set.Subsingleton.finite fun k hk k' hk' => ?_
    obtain ⟨φ, h1, -, h⟩ := LinkComplexSanity.exists_class_of_diskCount_ne_zero q a b J hk
    obtain ⟨φ', h1', -, h'⟩ := LinkComplexSanity.exists_class_of_diskCount_ne_zero q a b J hk'
    have e := hM.1 x y φ 1 (k 0) h1 ((h 0 _).2 rfl)
    have e' := hM.1 x y φ' 1 (k' 0) h1' ((h' 0 _).2 rfl)
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    omega
  ext y
  induction c using Finsupp.induction_linear with
  | zero => simp [atZero]
  | add c c' hc hc' =>
    have hadd : atZero (c + c') = atZero c + atZero c' := Finsupp.mapRange_add (map_add _) c c'
    rw [hadd, map_add, map_add, Finsupp.add_apply, ← hc, ← hc']
    exact map_add MvPolynomial.constantCoeff _ _
  | single x p =>
    have h1 : Finsupp.single x p = p • (Finsupp.single x 1 : Chains _) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 : atZero (Finsupp.single x p) =
        MvPolynomial.constantCoeff p • (Finsupp.single x 1 : _ →₀ ZMod 2) := by
      rw [atZero, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h2, map_smul, Finsupp.smul_apply, h1, map_smul,
      ← LinkComplexSanity.constantCoeff_minusDifferential_single q a b _ J hfin]
    exact map_mul MvPolynomial.constantCoeff _ _

end Hat

/-! ### The path of almost complex structures -/

section Path

open Complex Metric PlaneModel

open LinkComplexSanity (q₁)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {q : (Fin d → S) → X} {a b : Fin d → Set S}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- Value. When the two tori do not meet there is no generator and no moduli space to count:
the paths with finite moduli spaces are then the smooth paths of almost complex structures. -/
theorem hasFiniteModuli_iff_of_isEmpty [IsEmpty ↥(torus.model q a ∩ torus.model q b)] :
    HasFiniteModuli q a b J ↔ IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J :=
  ⟨fun h => h.1, fun h => ⟨h, fun x => isEmptyElim x⟩⟩

/-- Non-example. The identity of the tangent spaces of the plane, whose square is not `-1`, is
not a path with finite moduli spaces, whatever the curves. -/
theorem not_hasFiniteModuli_id (a b : Fin 1 → Set ℂ) :
    ¬ HasFiniteModuli q₁ a b (fun _ _ => ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) :=
  fun h => not_isAlmostComplexPath_id h.1

/-- Non-example. At the constant disk at the origin of the plane, with the real axis as both
curves, the linearised equation is not onto: the class of this disk is not cut out
transversally. -/
theorem not_isTransverseClass_line :
    ¬ IsTransverseClass q₁ (fun _ => {w : ℂ | w.im = 0}) (fun _ => {w : ℂ | w.im = 0})
      standardStructure StripObstruction.lineClass := by
  intro h
  obtain ⟨r, hr, hmap, hlin, hsurj⟩ := h _ StripObstruction.const_mem_moduliSpace
  refine StripObstruction.not_surjOn_operator r hr (fun p hp => ?_) hlin hsurj
  rw [hmap p hp]
  simp [diskExtension]

/-- Example. Where the real and the imaginary axis of the plane cross, multiplication by `i` cuts
out the moduli space of each class transversally, and the moduli space is not empty: it holds the
constant disk, along which every right-hand side is met by a section real on both edges. -/
theorem isTransverseClass_axes
    (φ : WhitneyClass (torus.model q₁ LinkComplexSanity.realAxis)
      (torus.model q₁ LinkComplexSanity.imagAxis) (0 : Fin 1 → ℂ) 0) :
    IsTransverseClass q₁ LinkComplexSanity.realAxis LinkComplexSanity.imagAxis standardStructure
        φ ∧
      (moduliSpace 𝓘(ℝ, Fin 1 → ℂ) standardStructure (torus.model q₁ LinkComplexSanity.realAxis)
        (torus.model q₁ LinkComplexSanity.imagAxis) 0 0 φ).Nonempty := by
  have ha : torus.model q₁ LinkComplexSanity.realAxis = FloerAnalysis.Orientation.realAxis := by
    rw [torus_eq]
    rfl
  have hb : torus.model q₁ LinkComplexSanity.imagAxis =
      FloerAnalysis.Orientation.imaginaryAxis := by
    rw [torus_eq]
    rfl
  refine ⟨fun u hu => exists_surjOn_operator_crossing ha hb φ hu, ContinuousMap.const _ 0,
    isAlmostComplexPath_standardStructure, ?_, ?_, isHolomorphicDisk_constDisk _ _⟩
  · rw [ha, hb]
    exact FloerAnalysis.Orientation.isWhitneyDisk_crossing
  · exact (WhitneyClass.subsingleton_of_convex
      (ha.symm ▸ convex_hyperplane (f := fun w : Fin 1 → ℂ => (w 0).im)
        ⟨fun _ _ => Complex.add_im _ _, fun c w => by simp⟩ 0)
      (hb.symm ▸ convex_hyperplane (f := fun w : Fin 1 → ℂ => (w 0).re)
        ⟨fun _ _ => Complex.add_re _ _, fun c w => by simp⟩ 0) 0 0).elim _ _

/-- Non-example. When the whole plane is taken for both curves, multiplication by `i` has no
transversally cut out moduli spaces: the class of the constant disk at the origin has Maslov
index one among others, and no frame along this disk carries the real vectors onto all
vectors. -/
theorem not_hasTransverseModuli_univ :
    ¬ HasTransverseModuli q₁ (fun _ => Set.univ) (fun _ => Set.univ) standardStructure := by
  intro h
  have hT : torus.model q₁ (fun _ : Fin 1 => (Set.univ : Set ℂ)) = Set.univ :=
    Set.eq_univ_of_forall fun p => ⟨p, fun _ => trivial, rfl⟩
  let U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ) := planeDisk (ContinuousMap.const _ 0)
  have hW : IsWhitneyDisk (torus.model q₁ fun _ : Fin 1 => (Set.univ : Set ℂ))
      (torus.model q₁ fun _ : Fin 1 => (Set.univ : Set ℂ)) 0 0 U :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hT ▸ trivial, fun _ _ _ => hT ▸ trivial⟩
  have hU : U = ContinuousMap.const _ 0 := rfl
  obtain ⟨r, hr, -, -, -⟩ := h ⟨0, hT ▸ ⟨trivial, trivial⟩⟩ ⟨0, hT ▸ ⟨trivial, trivial⟩⟩
    (Quot.mk _ ⟨U, hW⟩) ⟨U, hW, rfl, hasMaslovIndex_univ _ _ _ 1⟩ U
    ⟨isAlmostComplexPath_standardStructure, hW, rfl, hU ▸ isHolomorphicDisk_constDisk _ _⟩
  have hall : ∀ v : Fin 1 → ℂ, ∃ c : ℝ, r.frame (1, 0) (fun _ => (c : ℂ)) = v := fun v => by
    obtain ⟨w, hw, hwv⟩ : v ∈ r.frame (1, 0) '' realVectors 1 := by
      rw [(hr.2.2.2.2.1 0).1]
      refine ⟨fun τ : ℝ => r.map (1, 0) + τ • v,
        contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_id.smul contDiff_const)),
        hT ▸ Set.subset_univ _, by simp, ?_⟩
      rw [mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun (((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add _).fderiv
        (1 : ℝ)).trans (by simp)
    refine ⟨(w 0).re, ?_⟩
    rw [← hwv]
    congr 1
    funext k
    rw [Subsingleton.elim k 0]
    exact Complex.ext rfl (by simp [hw 0])
  obtain ⟨c, hc⟩ := hall fun _ => 1
  obtain ⟨c', hc'⟩ := hall fun _ => I
  have e : ∀ t : ℝ, (fun _ : Fin 1 => (t : ℂ)) = t • fun _ => (1 : ℂ) := fun t => by
    funext k
    simp
  rw [e, map_smul] at hc hc'
  have h1 := congrArg (fun z : Fin 1 → ℂ => (z 0).im) hc
  have h2 := congrArg (fun z : Fin 1 → ℂ => (z 0).re) hc
  have h3 := congrArg (fun z : Fin 1 → ℂ => (z 0).im) hc'
  simp at h1 h2 h3
  rcases h1 with h1 | h1
  · simp [h1] at h2
  · simp [h1] at h3

/-- Non-example. When the whole plane is taken for both curves, multiplication by `i` is not a
path with finite moduli spaces, although it is a smooth path of almost complex structures.  The
disks from `0` to `0` form one class, which has Maslov index one among others, and the
holomorphic disks `z ↦ n (z² + 1)` lie in it, no two of them in one orbit of the translations:
the `n`-th one takes the value `2n` and no value of larger modulus. -/
theorem not_hasFiniteModuli_univ :
    ¬ HasFiniteModuli q₁ (fun _ => Set.univ) (fun _ => Set.univ) standardStructure := by
  rintro ⟨hac, h⟩
  have hT : torus.model q₁ (fun _ : Fin 1 => (Set.univ : Set ℂ)) = Set.univ :=
    Set.eq_univ_of_forall fun p => ⟨p, fun _ => trivial, rfl⟩
  let u : ℕ → C(closedBall (0 : ℂ) 1, ℂ) := fun n =>
    ⟨fun z => (n : ℂ) * ((z : ℂ) ^ 2 + 1), by fun_prop⟩
  have hW : ∀ n, IsWhitneyDisk (torus.model q₁ fun _ : Fin 1 => (Set.univ : Set ℂ))
      (torus.model q₁ fun _ : Fin 1 => (Set.univ : Set ℂ)) 0 0 (planeDisk (u n)) := by
    intro n
    rw [isWhitneyDisk_planeDisk_iff]
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    · show (n : ℂ) * ((z : ℂ) ^ 2 + 1) = 0
      rw [hz]
      simp
    · show (n : ℂ) * ((z : ℂ) ^ 2 + 1) = 0
      rw [hz]
      simp
  have hsub : Subsingleton (WhitneyClass (torus.model q₁ fun _ : Fin 1 => (Set.univ : Set ℂ))
      (torus.model q₁ fun _ : Fin 1 => (Set.univ : Set ℂ)) 0 0) := by
    rw [hT]
    exact WhitneyClass.subsingleton_of_convex convex_univ convex_univ 0 0
  have key : ∀ m n : ℕ, IsTranslate (u m) (u n) → n ≤ m := by
    rintro m n ⟨c, -, hc⟩
    have hd : (1 : ℂ) + I * c ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
    have hconj : (1 : ℂ) - I * c = (starRingEnd ℂ) (1 + I * c) := by
      simp [Complex.ext_iff]
    have hnorm : ‖((1 : ℂ) - I * c) / (1 + I * c)‖ = 1 := by
      rw [norm_div, hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hd)]
    have h1 := hc ⟨1, by simp⟩ ⟨((1 : ℂ) - I * c) / (1 + I * c),
      by rw [mem_closedBall, dist_zero_right, hnorm]⟩ (by
      simp only [mul_one]
      exact div_mul_cancel₀ _ hd)
    have h2 : (n : ℂ) * ((1 : ℂ) ^ 2 + 1) =
        (m : ℂ) * ((((1 : ℂ) - I * c) / (1 + I * c)) ^ 2 + 1) := h1
    have h3 := congrArg norm h2
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at h3
    have h4 : ‖(1 : ℂ) ^ 2 + 1‖ = 2 := by norm_num
    have h5 : ‖(((1 : ℂ) - I * c) / (1 + I * c)) ^ 2 + 1‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow, hnorm]
      norm_num
    rw [h4] at h3
    have h6 : (n : ℝ) * 2 ≤ (m : ℝ) * 2 := by
      rw [h3]
      exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg m)
    exact_mod_cast le_of_mul_le_mul_right h6 (by norm_num : (0 : ℝ) < 2)
  have hμ : HasClassMaslovIndex q₁ (fun _ => Set.univ) (fun _ => Set.univ)
      (Quot.mk _ ⟨planeDisk (u 0), hW 0⟩ : WhitneyClass (torus.model q₁ fun _ : Fin 1 =>
        (Set.univ : Set ℂ)) (torus.model q₁ fun _ : Fin 1 => (Set.univ : Set ℂ)) 0 0) 1 :=
    ⟨planeDisk (u 0), hW 0, rfl, hasMaslovIndex_univ 0 0 (u 0) 1⟩
  have h0 : (0 : Fin 1 → ℂ) ∈ torus.model q₁ (fun _ : Fin 1 => (Set.univ : Set ℂ)) ∩
      torus.model q₁ fun _ : Fin 1 => (Set.univ : Set ℂ) := by
    rw [hT]
    exact ⟨trivial, trivial⟩
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => {V | IsTranslate (planeDisk (u n)) V}) (fun m n hmn => ?_) (fun n => ?_)
    (h ⟨0, h0⟩ ⟨0, h0⟩ _ hμ)
  · have h1 : IsTranslate (planeDisk (u n)) (planeDisk (u m)) :=
      (Set.ext_iff.1 hmn (planeDisk (u m))).1 (IsTranslate.refl _)
    have h2 : IsTranslate (planeDisk (u m)) (planeDisk (u n)) :=
      (Set.ext_iff.1 hmn (planeDisk (u n))).2 (IsTranslate.refl _)
    exact le_antisymm (key n m (isTranslate_planeDisk_iff.1 h1))
      (key m n (isTranslate_planeDisk_iff.1 h2))
  · refine ⟨planeDisk (u n), ⟨hac, hW n, hsub.elim _ _,
      (isHolomorphicDisk_planeDisk_iff (u n)).2 ?_⟩, rfl⟩
    have hdiff : DifferentiableOn ℂ (fun z : ℂ => (n : ℂ) * (z ^ 2 + 1)) (ball 0 1) := by
      fun_prop
    exact hdiff.congr fun z hz => diskExtension_of_mem (u n) (ball_subset_closedBall hz)

end Path

/-! ### The diagram -/

section Diagram

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {d : ℕ}
  {a b : Fin d → Set S} {w z : S} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Example. The Riemann sphere `ℂ ∪ {∞}` with no curves and the basepoints `0` and `∞` is a
Heegaard diagram of the unknot, of genus zero: stereographic projection embeds it onto the
equatorial 2-sphere of the three-sphere, which the great circle crosses at the images of the
two points. -/
theorem isDiagramOf_sphere_unknot (a b : Fin 0 → Set (OnePoint ℂ)) :
    IsDiagramOf a b ((0 : ℂ) : OnePoint ℂ) (OnePoint.infty : OnePoint ℂ) Knot.unknot.toSphere :=
  SphereDiagram.exists_diagram a b

/-- Non-example. One point cannot serve as both basepoints of a diagram of a knot. -/
theorem not_isDiagramOf_self : ¬ IsDiagramOf a b w w K := by
  rintro ⟨H₁, H₂, α, β, ι, h, -⟩
  exact h.disjoint_basepoints.ne_of_mem (Set.mem_range_self 0) (Set.mem_range_self 0) rfl

/-- Property. The basepoints of a diagram lie off the curves. -/
theorem IsDiagramOf.notMem (h : IsDiagramOf a b w z K) (k : Fin d) :
    w ∉ a k ∧ w ∉ b k ∧ z ∉ a k ∧ z ∉ b k := by
  obtain ⟨H₁, H₂, α, β, ι, hk, hc, ha, hb⟩ := h
  have hw := (hk.isPointed.1.basepoint_mem 0).2
  have hz := (hk.isPointed.2.basepoint_mem 0).2
  rw [ha k, hb k]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    exact hw (Or.inl (Manifold3.mem_circleSet.2 ⟨k, s, by
      rw [hs, Matrix.cons_val_fin_one]⟩))
  · rintro ⟨s, hs⟩
    exact hw (Or.inr (Manifold3.mem_circleSet.2 ⟨k, s, by
      rw [hs, Matrix.cons_val_fin_one]⟩))
  · rintro ⟨s, hs⟩
    exact hz (Or.inl (Manifold3.mem_circleSet.2 ⟨k, s, by
      rw [hs, Matrix.cons_val_fin_one]⟩))
  · rintro ⟨s, hs⟩
    exact hz (Or.inr (Manifold3.mem_circleSet.2 ⟨k, s, by
      rw [hs, Matrix.cons_val_fin_one]⟩))

/-- Value. The angle at a corner is the same in every holomorphic coordinate: a change of
coordinate multiplies the two tangent lines by one complex number, as does a complex
trivialisation of the tangent space. -/
theorem lineAngle_mul_left {c : ℂ} (hc : c ≠ 0) (u v : ℂ) :
    lineAngle (c * u) (c * v) = lineAngle u v := by
  rw [lineAngle, lineAngle, mul_div_mul_left _ _ hc]

/-- The curves of a diagram of a knot are two families of disjoint smooth circles that cross
wherever they meet. -/
theorem IsDiagramOf.exists_isCurveFamily [RiemannSurface S] [Nonempty S]
    (h : IsDiagramOf a b w z K) :
    ∃ α β : Fin d → Circle → S, CurveFamily.IsCurveFamily α ∧ CurveFamily.IsCurveFamily β ∧
      CurveFamily.Crosses α β ∧ (a = fun k => Set.range (α k)) ∧
        b = fun k => Set.range (β k) := by
  obtain ⟨H₁, H₂, α, β, ι, -, hc, ha, hb⟩ := h
  have hα : ∀ k u, ∃ p, ι p = α k u := fun k u => by
    rw [← Set.mem_range, hc.complexStructure.range_eq]
    exact hc.isPointed.lower_subset k ⟨u, rfl⟩
  have hβ : ∀ k u, ∃ p, ι p = β k u := fun k u => by
    rw [← Set.mem_range, hc.complexStructure.range_eq]
    exact hc.isPointed.upper_subset k ⟨u, rfl⟩
  choose α₀ hα₀ using hα
  choose β₀ hβ₀ using hβ
  obtain ⟨h₁, h₂, h₁₂⟩ := DiagramClasses.isCurveFamily_and_crosses (a := α₀) (b := β₀) hc
    fun k u => ⟨hα₀ k u, hβ₀ k u⟩
  refine ⟨α₀, β₀, h₁, h₂, h₁₂, funext fun k => ?_, funext fun k => ?_⟩
  · rw [ha k, show α k = ι ∘ α₀ k from funext fun u => (hα₀ k u).symm, Set.range_comp,
      Set.preimage_image_eq _ hc.complexStructure.isEmbedding.injective]
  · rw [hb k, show β k = ι ∘ β₀ k from funext fun u => (hβ₀ k u).symm, Set.range_comp,
      Set.preimage_image_eq _ hc.complexStructure.isEmbedding.injective]

/-- Property. On a diagram of a knot every class of Whitney disks between the two tori has
exactly one Maslov index: the boundary angles in a trivialisation and the angles at the corners
fit into one integer, the same for every trivialisation and every representative of the class. -/
theorem IsDiagramOf.existsUnique_hasClassMaslovIndex [RiemannSurface S] [Nonempty S]
    (h : IsDiagramOf a b w z K) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus.model SymmetricProductSpace.mk a)
      (torus.model SymmetricProductSpace.mk b) x y) :
    ∃! μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ := by
  obtain ⟨α, β, h₁, h₂, h₁₂, rfl, rfl⟩ := IsDiagramOf.exists_isCurveFamily h
  exact DiagramClasses.existsUnique_hasClassMaslovIndex h₁ h₂ h₁₂ φ

/-- Property. On a diagram of a knot every class of Whitney disks between the two tori has
exactly one multiplicity at each of the two basepoints. -/
theorem IsDiagramOf.existsUnique_hasClassMultiplicity [RiemannSurface S] [Nonempty S]
    (h : IsDiagramOf a b w z K) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus.model SymmetricProductSpace.mk a)
      (torus.model SymmetricProductSpace.mk b) x y) :
    (∃! n, HasClassMultiplicity SymmetricProductSpace.mk a b w φ n) ∧
      ∃! n, HasClassMultiplicity SymmetricProductSpace.mk a b z φ n :=
  ⟨FloerAnalysis.CLS.existsUnique_hasClassMultiplicity (fun k => (IsDiagramOf.notMem h k).1)
      (fun k => (IsDiagramOf.notMem h k).2.1) φ,
    FloerAnalysis.CLS.existsUnique_hasClassMultiplicity (fun k => (IsDiagramOf.notMem h k).2.2.1)
      (fun k => (IsDiagramOf.notMem h k).2.2.2) φ⟩

/-- Non-example. A surface that is not compact carries no Heegaard diagram of a knot. -/
theorem not_isDiagramOf_of_noncompactSpace [NoncompactSpace S] : ¬ IsDiagramOf a b w z K := by
  rintro ⟨H₁, H₂, α, β, ι, -, hc, -⟩
  exact not_compactSpace_iff.2 inferInstance hc.complexStructure.compactSpace

/-- Non-example. Curves and basepoints in the plane are not a Heegaard diagram of a knot: the
plane models of the tests below exercise the laws of the complex, not the diagram. -/
theorem not_isDiagramOf_plane (a b : Fin d → Set ℂ) (w z : ℂ)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsDiagramOf a b w z K :=
  not_isDiagramOf_of_noncompactSpace

/-- Property (orientation). Exchanging the two basepoints gives a diagram of the knot with the
opposite orientation: the knot leaves the first handlebody at the first basepoint. -/
theorem IsDiagramOf.reverse (h : IsDiagramOf a b w z K) : IsDiagramOf a b z w K.reverse := by
  obtain ⟨H₁, H₂, α, β, ι, hk, hc, ha, hb⟩ := h
  exact ⟨H₁, H₂, α, β, ι, hk.reverse, { hc with isPointed := hk.isPointed.2 }, ha, hb⟩

end Diagram

/-! ### The knot and its Alexander polynomial -/

section Knot

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {M A : ↥(torus a ∩ torus b) → ℤ}
  {δ : Chains ↥(torus a ∩ torus b) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    Chains ↥(torus a ∩ torus b)}
  {C : ℤ → AddSubgroup (Chains ↥(torus a ∩ torus b))}
  {F : ℤ → Submodule (ZMod 2) (Chains ↥(torus a ∩ torus b))}

/-- Property. The sum `∑ₓ (-1)^{M(x)} t^{A(x)}` of a knot-filtered complex of the knot `K` is
the normalised Alexander polynomial of `K`, whatever the diagram: it is equal to every
normalised Alexander polynomial of the complement of `K`, and there is exactly one. -/
theorem eulerSum_eq_of_isKnotFilteredComplex
    (h : IsKnotFilteredComplex a b w z J K M A δ C F) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) : eulerSum M A = Δ :=
  Alexander.IsConwayNormalized.eq_of_isAlexanderPolynomial h.euler.2 hΔ.2 h.euler.1 hΔ.1

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Link. The generators of a knot-filtered complex are the unordered tuples of points of the
surface with one point on each curve of the first family and, in some order, one point on each
curve of the second family. -/
theorem generator_of_isKnotFilteredComplex (x : ↥(torus a ∩ torus b)) :
    (∃ p : Fin d → S, (∀ k, p k ∈ a k) ∧ SymmetricProductSpace.mk p = (x : _)) ∧
      ∃ p : Fin d → S, (∀ k, p k ∈ b k) ∧ SymmetricProductSpace.mk p = (x : _) :=
  ⟨x.2.1, x.2.2⟩

/-- Link. The path of a knot-filtered complex is a smooth path of almost complex structures on
the symmetric product. -/
theorem isAlmostComplexPath_of_isKnotFilteredComplex
    (h : IsKnotFilteredComplex a b w z J K M A δ C F) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J :=
  h.finite_moduli.1

/-- Property. In a knot-filtered complex the linearised equation at each holomorphic disk `u` of a
class of Maslov index one has a solution for every right-hand side `η`. -/
theorem exists_operator_eq_of_isKnotFilteredComplex
    (h : IsKnotFilteredComplex a b w z J K M A δ C F) {x y : ↥(torus a ∩ torus b)}
    {φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y}
    (hφ : HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1) {u}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) (x : _) (y : _) φ) :
    ∃ r : StripRep d (SymmetricProductSpace S d), r.IsOver φ ∧
      (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) ∧ r.IsLinearization J ∧
        ∀ η ∈ stripTargets d, ∃ ξ ∈ stripSections d, r.operator J ξ = η :=
  h.transverse x y φ hφ u hu

/-- Link. The differential of a knot-filtered complex is the differential `∂⁻` of the link
Floer complex of the diagram, with the one basepoint `w` and the one variable `U`. -/
theorem differential_of_isKnotFilteredComplex
    (h : IsKnotFilteredComplex a b w z J K M A δ C F) :
    δ = minusDifferential a b (fun _ : Fin 1 => w) J :=
  h.differential_eq

/-- Property. A knot-filtered complex lives on a compact Riemann surface, the Heegaard surface
of its diagram. -/
theorem compactSpace_of_isKnotFilteredComplex
    (h : IsKnotFilteredComplex a b w z J K M A δ C F) : CompactSpace S := by
  obtain ⟨H₁, H₂, α, β, ι, -, hc, -⟩ := h.diagram
  exact hc.complexStructure.compactSpace

/-- Non-example. With one point as both basepoints there is no knot-filtered complex, whatever
the knot and the other data. -/
theorem not_isKnotFilteredComplex_self :
    ¬ IsKnotFilteredComplex a b w w J K M A δ C F :=
  fun h => not_isDiagramOf_self h.diagram

/-- Value. For the unknot the sum is `1`, on every diagram. -/
theorem eulerSum_of_isKnotFilteredComplex_unknot
    (h : IsKnotFilteredComplex a b w z J Knot.unknot.toSphere M A δ C F) :
    eulerSum M A = 1 :=
  (Alexander.isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff _).mp h.euler

/-- Value. For the trefoil knot, the torus knot `T(2, 3)`, the sum is `t - 1 + t⁻¹`, on every
diagram. -/
theorem eulerSum_of_isKnotFilteredComplex_trefoil (h23 : Int.gcd 2 3 = 1)
    (h : IsKnotFilteredComplex a b w z J (Knot.torusKnot 2 3 h23) M A δ C F) :
    eulerSum M A = LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1) :=
  (Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h23 _).mp
    h.euler

/-- Value. For the torus knot `T(2, 5)` the sum is `t² - t + 1 - t⁻¹ + t⁻²`, on every
diagram. -/
theorem eulerSum_of_isKnotFilteredComplex_torusKnot_two_five (h25 : Int.gcd 2 5 = 1)
    (h : IsKnotFilteredComplex a b w z J (Knot.torusKnot 2 5 h25) M A δ C F) :
    eulerSum M A = LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 - LaurentPolynomial.T (-1) +
      LaurentPolynomial.T (-2) :=
  (Alexander.isAlexanderPolynomial_torusKnot_two_five_and_isConwayNormalized_iff h25 _).mp
    h.euler

/-- Value. In a knot-filtered complex the element `U^i · x` lies in the level `s` of the knot
filtration exactly when `A(x) - i ≤ s`. -/
theorem single_X_pow_mem_level_of_isKnotFilteredComplex
    (h : IsKnotFilteredComplex a b w z J K M A δ C F) (x : ↥(torus a ∩ torus b)) (i : ℕ)
    (s : ℤ) :
    (Finsupp.single x (MvPolynomial.X 0 ^ i) : Chains ↥(torus a ∩ torus b)) ∈ F s ↔
      A x - i ≤ s := by
  rw [h.level_eq, single_X_pow_mem_level_iff]

/-- Value. In a knot-filtered complex the element `U^i · x` lies in the piece of Maslov grading
`M(x) - 2i`, and in no other. -/
theorem single_X_pow_mem_piece_of_isKnotFilteredComplex
    (h : IsKnotFilteredComplex a b w z J K M A δ C F) (x : ↥(torus a ∩ torus b)) (i : ℕ)
    (e : ℤ) :
    (Finsupp.single x (MvPolynomial.X 0 ^ i) : Chains ↥(torus a ∩ torus b)) ∈ C e ↔
      M x - 2 * i = e := by
  rw [h.piece_eq, single_X_pow_mem_maslovPiece_iff]

/-- Property. The differential of a knot-filtered complex lowers the Maslov grading by one: a
disk of Maslov index one and multiplicity `n` at `w` contributes `U^n · y` to `∂x`, of grading
`M(y) - 2n = M(x) - 1`. -/
theorem differential_mem_piece_of_isKnotFilteredComplex
    (h : IsKnotFilteredComplex a b w z J K M A δ C F) {e : ℤ}
    {c : Chains ↥(torus a ∩ torus b)} (hc : c ∈ C e) : δ c ∈ C (e - 1) := by
  rw [h.piece_eq] at hc ⊢
  rw [h.differential_eq]
  refine LinkComplexSanity.minusDifferential_mem_maslovPiece_of_difference
    SymmetricProductSpace.mk a b (fun _ : Fin 1 => w) J M (fun x y φ μ nw hμ hn => ?_) e c hc
  simpa [maslovDifference] using h.relative.1 x y φ μ (nw 0) hμ (hn 0)

/-- Property. Exchanging the two basepoints turns the Alexander grading into its negative and the
Maslov grading `M` into `M - 2A`, up to constants: so the gradings of two knot-filtered complexes
with the same curves and exchanged basepoints compare on any two generators that a class of
Whitney disks joins. -/
theorem gradings_of_isKnotFilteredComplex_exchange
    {J' : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {K' M' A' δ' C' F'}
    (h : IsKnotFilteredComplex a b w z J K M A δ C F)
    (h' : IsKnotFilteredComplex a b z w J' K' M' A' δ' C' F') {x y : ↥(torus a ∩ torus b)}
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) :
    A' x - A' y = A y - A x ∧ M' x - M' y = (M x - 2 * A x) - (M y - 2 * A y) := by
  obtain ⟨μ, hμ, -⟩ := IsDiagramOf.existsUnique_hasClassMaslovIndex h.diagram φ
  obtain ⟨⟨n, hn, -⟩, m, hm, -⟩ :=
    IsDiagramOf.existsUnique_hasClassMultiplicity h.diagram φ
  have h₁ := h.relative.1 x y φ μ n hμ hn
  have h₂ := h.relative.2 x y φ n m hn hm
  have h₃ := h'.relative.1 x y φ μ m hμ hm
  have h₄ := h'.relative.2 x y φ m n hm hn
  constructor <;> linarith

/-- Property. At `U = 0` the homology of a knot-filtered complex is that of the three-sphere, in
Maslov grading zero: there is an element `c` of this grading whose differential vanishes at
`U = 0`, which is not a boundary there, and every such cycle is there a boundary or the sum of `c`
and a boundary. -/
theorem homology_atZero_of_isKnotFilteredComplex (h : IsKnotFilteredComplex a b w z J K M A δ C F) :
    ∃ c ∈ C 0, atZero (δ c) = 0 ∧ (∀ e, atZero c ≠ atZero (δ e)) ∧
      ∀ c', atZero (δ c') = 0 → ∃ e, atZero c' = atZero (δ e) ∨ atZero c' = atZero (c + δ e) := by
  have hfin : Finite ↥(torus.model (SymmetricProductSpace.mk : (Fin d → S) → _) a ∩
      torus.model SymmetricProductSpace.mk b) := by
    obtain ⟨α, β, h₁, h₂, h₁₂, rfl, rfl⟩ := IsDiagramOf.exists_isCurveFamily h.diagram
    exact (FloerAnalysis.finite_generators h₁ h₂ h₁₂).to_subtype
  rw [h.piece_eq]
  refine exists_mem_maslovPiece_of_isSphereHomology (δ := δ.toAddMonoidHom) (fun c => ?_)
    h.hat_homology
  rw [h.differential_eq]
  exact atZero_minusDifferential SymmetricProductSpace.mk a b w J
    (fun _ _ φ => IsDiagramOf.existsUnique_hasClassMaslovIndex h.diagram φ)
    (fun _ _ φ => (IsDiagramOf.existsUnique_hasClassMultiplicity h.diagram φ).1) h.relative c

end Knot

/-! ### The diagram of genus zero of the unknot -/

section GenusZero

open LinkComplexSanity

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (a b : Fin 0 → Set S) (w z : S)
  (J : ℝ → ∀ x : Fin 0 → ℂ, TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)

/-- The set of generators of the diagram of genus zero: the points of `T_α ∩ T_β` in the
one-point symmetric product. -/
abbrev Gen₀ (a b : Fin 0 → Set S) : Type _ := ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b)

/-- Value. The differential of the hat complex of the diagram of genus zero vanishes: there is
no class of Maslov index one. -/
theorem hatDifferential_q₀ : IsKnotFilteredComplex.hatDifferential (q₀ S) a b w J = 0 := by
  rw [hatDifferential_eq_hatFloerDifferential _ _ _ _ _ fun x y φ =>
    ⟨fun μ μ' h h' => ((hasClassMaslovIndex_q₀_iff a b φ μ).mp h).trans
        ((hasClassMaslovIndex_q₀_iff a b φ μ').mp h').symm,
      fun n n' h h' => ((hasClassMultiplicity_q₀_iff a b w φ n).mp h).trans
        ((hasClassMultiplicity_q₀_iff a b w φ n').mp h').symm⟩]
  exact hatFloerDifferential_q₀ a b _ _ J

/-- Value. On the diagram of genus zero every family of endomorphisms is a path with finite
moduli spaces: the tangent spaces of the one-point symmetric product are zero, and no class has
Maslov index one. -/
theorem hasFiniteModuli_q₀ : HasFiniteModuli (q₀ S) a b J := by
  have hJ : J = fun _ _ => (0 : (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ)) := by
    funext s p
    exact ContinuousLinearMap.ext fun v => Subsingleton.elim (α := Fin 0 → ℂ) _ _
  refine ⟨?_, fun x y φ h => absurd ((hasClassMaslovIndex_q₀_iff a b φ 1).mp h) one_ne_zero⟩
  rw [hJ]
  exact PlaneModel.isAlmostComplexPath_constFamily 0
    fun v => Subsingleton.elim (α := Fin 0 → ℂ) _ _

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- Example. On the diagram of genus zero, where the one class of Whitney disks has a disk for
every path, the moduli space of this class is cut out transversally. -/
theorem isTransverseClass_q₀ {x y : Fin 0 → ℂ}
    (φ : WhitneyClass (torus.model (q₀ S) a) (torus.model (q₀ S) b) x y) :
    IsTransverseClass (q₀ S) a b J φ ∧
      (moduliSpace 𝓘(ℝ, Fin 0 → ℂ) J (torus.model (q₀ S) a) (torus.model (q₀ S) b) x y
        φ).Nonempty := by
  have : Subsingleton ((Fin 0 → ℂ) →L[ℝ] Fin 0 → ℂ) :=
    ⟨fun f g => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩
  refine ⟨fun u hu => ⟨(fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0), ?_⟩,
    ⟨_, PointModel.isAlmostComplexPath J, PointModel.isWhitneyDisk_disk _ a b x y,
      PointModel.whitneyClass_eq _ a b x y _ _, ?_⟩⟩
  · obtain ⟨-, hW, hq, -⟩ := hu
    have hend : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton F]
        (f : ℝ × ℝ → F) (l : ℝ → F) (σ : ℤˣ), ConvergesAtEnd f l σ := fun F _ _ _ f l σ n =>
      ⟨1, one_pos, 0, 0, fun p _ _ => by simp [Subsingleton.elim (fun q => f q - l q.1) 0]⟩
    refine ⟨⟨⟨u, hW, hq, fun _ _ => Subsingleton.elim _ _⟩,
      fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_, contDiffOn_const,
      fun t => ⟨?_, ?_⟩, ?_, ?_⟩, fun _ _ => Subsingleton.elim _ _, fun _ _ _ _ =>
        Subsingleton.elim (α := Fin 0 → ℂ) _ _,
      fun f hf => ⟨0, ⟨⟨fun _ _ => rfl, contDiffOn_const, fun n => ⟨1, one_pos, 0, fun p _ => by
        simp⟩⟩, fun _ => ⟨fun k => k.elim0, fun k => k.elim0⟩⟩, Subsingleton.elim _ _⟩⟩
    · exact ContMDiff.contMDiffOn fun z => contMDiffAt_const.congr_of_eventuallyEq
        (.of_forall fun w => (Bundle.TotalSpace.ext (Subsingleton.elim _ _)
          (heq_of_eq (Subsingleton.elim (α := Fin 0 → ℂ) _ _)) :
            _ = (⟨0, 0⟩ : TangentBundle 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ))))
    iterate 2
      refine Set.Subset.antisymm (fun v _ => ⟨fun _ => 0, contMDiff_const, ?_,
        Subsingleton.elim _ _, Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩)
        fun v _ => ⟨0, fun k => k.elim0, Subsingleton.elim _ _⟩
      rw [PointModel.torus_model]
      exact Set.subset_univ _
    iterate 2
      exact ⟨fun _ => 0, fun _ => 0, fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
        contDiffOn_const, ⟨0, fun p _ _ => by simp [chartAt_self_eq]⟩, hend _ _ _ _,
        hend _ _ _ _, hend _ _ _ _⟩
  · exact PlaneModel.isHolomorphicDisk_constDisk J _

/-- Property. On the diagram of genus zero every pair of functions is a pair of relative
gradings: there is one generator, and every class has Maslov index zero and multiplicity zero
at the basepoints. -/
theorem isRelativeGrading_q₀ (M A : Gen₀ a b → ℤ) :
    IsRelativeGrading (q₀ S) a b w z M A := by
  obtain ⟨hU⟩ := generators_unique a b
  refine ⟨fun x y φ μ n hμ hn => ?_, fun x y φ nw nz hw hz => ?_⟩
  · rw [(hasClassMaslovIndex_q₀_iff a b φ μ).mp hμ, (hasClassMultiplicity_q₀_iff a b w φ n).mp hn,
      Subsingleton.elim x y]
    ring
  · rw [(hasClassMultiplicity_q₀_iff a b w φ nw).mp hw,
      (hasClassMultiplicity_q₀_iff a b z φ nz).mp hz, Subsingleton.elim x y]
    ring

variable {a b w z J} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {M A : Gen₀ a b → ℤ}
  {δ : Chains (Gen₀ a b) →ₗ[MvPolynomial (Fin 1) (ZMod 2)] Chains (Gen₀ a b)}

/-- **The laws of the complex on a diagram of genus zero.**  On a surface with no curves, in the
one-point model of the symmetric product, the laws of the differential, of the path, of the
gradings and of their normalisation hold exactly when the differential vanishes, the one
generator has Maslov grading zero and the monomial `t^A` of its Alexander grading is the
normalised Alexander polynomial of `K`. -/
theorem laws_q₀_iff :
    (δ = minusDifferential.model (q₀ S) a b (fun _ : Fin 1 => w) J ∧
        HasFiniteModuli (q₀ S) a b J ∧ IsRelativeGrading (q₀ S) a b w z M A ∧
        IsSphereHomology (IsKnotFilteredComplex.hatDifferential (q₀ S) a b w J) M ∧
        Alexander.IsNormalizedAlexanderPolynomial ↥K.complement (eulerSum M A)) ↔
      δ = 0 ∧ (∀ x, M x = 0) ∧
        ∀ x, Alexander.IsNormalizedAlexanderPolynomial ↥K.complement
          (LaurentPolynomial.T (A x)) := by
  obtain ⟨hU⟩ := generators_unique a b
  constructor
  · rintro ⟨hδ, -, -, h1, h2⟩
    have hM : M default = 0 := by
      rw [hatDifferential_q₀] at h1
      exact (isSphereHomology_zero_iff_of_unique M).mp h1
    refine ⟨hδ.trans (minusDifferential_q₀ a b _ J), fun x => ?_, fun x => ?_⟩
    · rw [Unique.eq_default x, hM]
    · rw [eulerSum_unique, hM, Int.negOnePow_zero, Units.val_one, one_smul] at h2
      rw [Unique.eq_default x]
      exact h2
  · rintro ⟨hδ, hM, hΔ⟩
    refine ⟨hδ.trans (minusDifferential_q₀ a b _ J).symm, hasFiniteModuli_q₀ a b J,
      isRelativeGrading_q₀ a b w z M A, ?_, ?_⟩
    · rw [hatDifferential_q₀]
      exact (isSphereHomology_zero_iff_of_unique M).mpr (hM default)
    · rw [eulerSum_unique, hM, Int.negOnePow_zero, Units.val_one, one_smul]
      exact hΔ default

/-- The powers of the variable of the Laurent polynomials are distinct. -/
theorem T_injective : Function.Injective (LaurentPolynomial.T : ℤ → ℤ[T;T⁻¹]) := fun m n h => by
  have h1 := congrArg LaurentPolynomial.degree h
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h1
  exact_mod_cast h1

/-- **The laws for the unknot.**  On a surface with no curves the laws hold for the unknot of
the three-sphere exactly when both gradings of the generator and the differential vanish: the
Alexander polynomial `1` of the unknot fixes the Alexander grading. -/
theorem laws_q₀_unknot_iff :
    (δ = minusDifferential.model (q₀ S) a b (fun _ : Fin 1 => w) J ∧
        HasFiniteModuli (q₀ S) a b J ∧ IsRelativeGrading (q₀ S) a b w z M A ∧
        IsSphereHomology (IsKnotFilteredComplex.hatDifferential (q₀ S) a b w J) M ∧
        Alexander.IsNormalizedAlexanderPolynomial ↥(Knot.unknot.toSphere.complement)
          (eulerSum M A)) ↔
      δ = 0 ∧ M = 0 ∧ A = 0 := by
  rw [laws_q₀_iff]
  have key : ∀ x, Alexander.IsNormalizedAlexanderPolynomial
      ↥(Knot.unknot.toSphere.complement) (LaurentPolynomial.T (A x)) ↔ A x = 0 := fun x =>
    (Alexander.isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff _).trans
      ⟨fun h => T_injective (h.trans LaurentPolynomial.T_zero.symm),
        fun h => by rw [h, LaurentPolynomial.T_zero]⟩
  refine and_congr Iff.rfl (and_congr funext_iff.symm ?_)
  exact (forall_congr' key).trans funext_iff.symm

/-- Non-example. On a surface with no curves the laws fail for the trefoil knot, whatever the
gradings: the complex has one generator, and the Alexander polynomial `t - 1 + t⁻¹` of the
trefoil is not a monomial. -/
theorem not_laws_q₀_trefoil (h : Int.gcd 2 3 = 1) :
    ¬ (IsSphereHomology (IsKnotFilteredComplex.hatDifferential (q₀ S) a b w J) M ∧
      Alexander.IsNormalizedAlexanderPolynomial ↥((Knot.torusKnot 2 3 h).complement)
        (eulerSum M A)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hU⟩ := generators_unique a b
  have hM : M default = 0 := by
    rw [hatDifferential_q₀] at h1
    exact (isSphereHomology_zero_iff_of_unique M).mp h1
  rw [eulerSum_unique, hM, Int.negOnePow_zero, Units.val_one, one_smul] at h2
  have h0 := (Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h
    _).mp h2
  have h1 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 1) h0
  have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (-1)) h0
  simp [← LaurentPolynomial.T_zero] at h1 h2
  omega

end GenusZero

/-! ### The knot-filtered complex of a diagram of genus zero -/

section Sphere

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b : Fin 0 → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S 0,
    TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {M A : ↥(torus a ∩ torus b) → ℤ}
  {δ : Chains ↥(torus a ∩ torus b) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    Chains ↥(torus a ∩ torus b)}
  {C : ℤ → AddSubgroup (Chains ↥(torus a ∩ torus b))}
  {F : ℤ → Submodule (ZMod 2) (Chains ↥(torus a ∩ torus b))}

/-- **The knot-filtered complex on a diagram of genus zero.**  On a Riemann surface with no
curves the symmetric product is a point and the complex has one generator.  The data are the
knot-filtered complex of `K` exactly when the surface with the two basepoints is a Heegaard
diagram of `K`, the generator has Maslov grading zero, the monomial `t^A` of its Alexander
grading is the normalised Alexander polynomial of `K`, and the differential vanishes; the pieces
and the levels are then those of these gradings. -/
theorem isKnotFilteredComplex_zero_iff :
    IsKnotFilteredComplex a b w z J K M A δ C F ↔
      IsDiagramOf a b w z K ∧ (∀ x, M x = 0) ∧
        (∀ x, Alexander.IsNormalizedAlexanderPolynomial ↥K.complement
          (LaurentPolynomial.T (A x))) ∧
        δ = 0 ∧ (∀ e, C e = maslovPiece M e) ∧ ∀ s, F s = level A s := by
  obtain ⟨hU⟩ := PointModel.nonempty_unique_torus_inter a b
  have hidx : ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S 0) y),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 :=
    fun x y φ h1 => one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h1)
  have hh : IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk a b w J = 0 :=
    VanishingDifferential.linearCombination_diskCount_eq_zero J hidx
      fun _ _ φ => HasClassMultiplicity SymmetricProductSpace.mk a b w φ 0
  have hδ0 : minusDifferential a b (fun _ : Fin 1 => w) J = 0 :=
    VanishingDifferential.minusDifferential_eq_zero J hidx _
  constructor
  · intro h
    have hM : M default = 0 := by
      have h1 := h.hat_homology
      rw [hh] at h1
      exact (isSphereHomology_zero_iff_of_unique M).mp h1
    refine ⟨h.diagram, fun x => ?_, fun x => ?_, h.differential_eq.trans hδ0, h.piece_eq,
      h.level_eq⟩
    · rw [Unique.eq_default x, hM]
    · have h1 := h.euler
      rw [eulerSum_unique, hM, Int.negOnePow_zero, Units.val_one, one_smul] at h1
      rw [Unique.eq_default x]
      exact h1
  · rintro ⟨hD, hM, hΔ, hδ, hC, hF⟩
    refine ⟨hD, hδ.trans hδ0.symm,
      ⟨PointModel.isAlmostComplexPath J, fun x y φ h1 => absurd h1 (hidx x y φ)⟩,
      fun x y φ h1 => absurd h1 (hidx x y φ),
      ⟨fun x y φ μ n hμ hn => ?_, fun x y φ nw nz hw hz => ?_⟩, ?_, ?_, hC, hF⟩
    · rw [(PointModel.hasClassMaslovIndex_iff _ a b φ μ).mp hμ,
        (PointModel.hasClassMultiplicity_iff _ a b w φ n).mp hn, Subsingleton.elim x y]
      ring
    · rw [(PointModel.hasClassMultiplicity_iff _ a b w φ nw).mp hw,
        (PointModel.hasClassMultiplicity_iff _ a b z φ nz).mp hz, Subsingleton.elim x y]
      ring
    · rw [hh]
      exact (isSphereHomology_zero_iff_of_unique M).mpr (hM default)
    · rw [eulerSum_unique, hM, Int.negOnePow_zero, Units.val_one, one_smul]
      exact hΔ default

/-- **The knot-filtered complex of the unknot on a diagram of genus zero.**  On a Riemann
surface with no curves the data are the knot-filtered complex of the unknot of the three-sphere
exactly when the surface with the two basepoints is a diagram of the unknot and both gradings of
the generator and the differential vanish: the Alexander polynomial `1` of the unknot fixes the
Alexander grading. -/
theorem isKnotFilteredComplex_zero_unknot_iff :
    IsKnotFilteredComplex a b w z J Knot.unknot.toSphere M A δ C F ↔
      IsDiagramOf a b w z Knot.unknot.toSphere ∧ M = 0 ∧ A = 0 ∧ δ = 0 ∧
        (∀ e, C e = maslovPiece M e) ∧ ∀ s, F s = level A s := by
  rw [isKnotFilteredComplex_zero_iff]
  have key : ∀ x, Alexander.IsNormalizedAlexanderPolynomial
      ↥(Knot.unknot.toSphere.complement) (LaurentPolynomial.T (A x)) ↔ A x = 0 := fun x =>
    (Alexander.isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff _).trans
      ⟨fun h => T_injective (h.trans LaurentPolynomial.T_zero.symm),
        fun h => by rw [h, LaurentPolynomial.T_zero]⟩
  refine and_congr Iff.rfl (and_congr funext_iff.symm (and_congr ?_ Iff.rfl))
  exact (forall_congr' key).trans funext_iff.symm

/-- Example. The knot-filtered complex of the unknot on its diagram of genus zero, the Riemann
sphere with the basepoints `0` and `∞`: for every family `J` of endomorphisms of the tangent
spaces of the one-point symmetric product, the generator has bidegree `(0, 0)` and the
differential vanishes. -/
theorem isKnotFilteredComplex_sphere_unknot (a b : Fin 0 → Set (OnePoint ℂ))
    (J : ℝ → ∀ x : SymmetricProductSpace (OnePoint ℂ) 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x) :
    IsKnotFilteredComplex a b ((0 : ℂ) : OnePoint ℂ) (OnePoint.infty : OnePoint ℂ) J
      Knot.unknot.toSphere 0 0 0 (maslovPiece 0) (level 0) :=
  isKnotFilteredComplex_zero_unknot_iff.mpr
    ⟨isDiagramOf_sphere_unknot a b, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- Value. For the unknot the gradings of a diagram of genus zero are determined: both vanish,
and so does the differential. -/
theorem eq_zero_of_isKnotFilteredComplex_zero
    (h : IsKnotFilteredComplex a b w z J Knot.unknot.toSphere M A δ C F) :
    M = 0 ∧ A = 0 ∧ δ = 0 := by
  obtain ⟨-, hM, hA, hδ, -, -⟩ := isKnotFilteredComplex_zero_unknot_iff.mp h
  exact ⟨hM, hA, hδ⟩

/-- Non-example. A surface with no curves carries no knot-filtered complex of the trefoil knot:
the complex has one generator, and the Alexander polynomial `t - 1 + t⁻¹` of the trefoil is not
a monomial. -/
theorem not_isKnotFilteredComplex_zero_trefoil (h : Int.gcd 2 3 = 1) :
    ¬ IsKnotFilteredComplex a b w z J (Knot.torusKnot 2 3 h) M A δ C F := by
  intro h'
  obtain ⟨hU⟩ := PointModel.nonempty_unique_torus_inter a b
  obtain ⟨-, -, hΔ, -⟩ := isKnotFilteredComplex_zero_iff.mp h'
  have h0 := (Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h
    _).mp (hΔ default)
  have h1 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 1) h0
  have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (-1)) h0
  simp [← LaurentPolynomial.T_zero] at h1 h2
  omega

end Sphere

/-! ### A line and a punctured circle in the plane: the gradings across a bigon -/

section Bigon

open Complex PlaneModel

open LinkComplexSanity (q₁ realAxis puncturedCircle)

/-- The bigon between the real axis and the unit circle crosses the point `p` off the two
curves `n` times: once when `p` lies in the open upper half of the unit disc, and not at all
when `p` lies in the open lower half or outside the closed disc. -/
def Crossed (p : ℂ) (n : ℤ) : Prop :=
  (‖p‖ < 1 ∧ 0 < p.im) ∧ n = 1 ∨ (‖p‖ < 1 ∧ p.im < 0 ∨ 1 < ‖p‖ ∧ p.im ≠ 0) ∧ n = 0

/-- A point off the real axis and off the unit circle is crossed once or not at all. -/
theorem exists_crossed {p : ℂ} (him : p.im ≠ 0) (hp : ‖p‖ ≠ 1) : ∃ n, Crossed p n := by
  rcases lt_or_gt_of_ne hp with h1 | h1
  · rcases lt_or_gt_of_ne him with h2 | h2
    · exact ⟨0, Or.inr ⟨Or.inl ⟨h1, h2⟩, rfl⟩⟩
    · exact ⟨1, Or.inl ⟨⟨h1, h2⟩, rfl⟩⟩
  · exact ⟨0, Or.inr ⟨Or.inr ⟨h1, him⟩, rfl⟩⟩

/-- The set of the two generators of the real axis and the punctured unit circle. -/
abbrev GenBigon : Type := ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle)

variable {w z : ℂ} {nw nz : ℤ} {M A : GenBigon → ℤ}

/-- The class of the bigon has multiplicity `n` at a point that the bigon crosses `n` times,
and no other multiplicity. -/
theorem hasClassMultiplicity_bigonClass_iff {p : ℂ} {n : ℤ} (hp : Crossed p n) (k : ℤ) :
    HasClassMultiplicity q₁ realAxis puncturedCircle p bigonClass k ↔ k = n := by
  rcases hp with ⟨⟨h1, h2⟩, rfl⟩ | ⟨h, rfl⟩
  · exact hasClassMultiplicity_bigonClass_iff_of_im_pos h1 h2
  · exact hasClassMultiplicity_bigonClass_iff_of_off h

/-- Every class from the generator `-1` to the generator `1` has the multiplicity of the
bigon. -/
theorem eq_of_hasClassMultiplicity_bigon {p : ℂ} {n : ℤ} (hp : Crossed p n)
    {φ : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => -1) (fun _ => 1)}
    {k : ℤ} (h : HasClassMultiplicity q₁ realAxis puncturedCircle p φ k) : k = n := by
  rcases hp with ⟨⟨h1, h2⟩, rfl⟩ | ⟨h', rfl⟩
  · exact eq_one_of_hasClassMultiplicity_of_im_pos h1 h2 h
  · exact eq_zero_of_hasClassMultiplicity_of_off h' h

/-- Every class from the generator `1` to the generator `-1` has the opposite multiplicity. -/
theorem eq_neg_of_hasClassMultiplicity_reversed {p : ℂ} {n : ℤ} (hp : Crossed p n)
    {φ : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => 1) (fun _ => -1)}
    {k : ℤ} (h : HasClassMultiplicity q₁ realAxis puncturedCircle p φ k) : k = -n := by
  rcases hp with ⟨⟨h1, h2⟩, rfl⟩ | ⟨h', rfl⟩
  · exact eq_neg_one_of_hasClassMultiplicity_of_im_pos h1 h2 h
  · rw [neg_zero]
    exact eq_zero_of_hasClassMultiplicity_of_off h' h

/-- Every class from a generator to itself has multiplicity zero. -/
theorem eq_zero_of_hasClassMultiplicity_same {p : ℂ} {n : ℤ} (hp : Crossed p n) {x : ℂ}
    {φ : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => x) (fun _ => x)}
    {k : ℤ} (h : HasClassMultiplicity q₁ realAxis puncturedCircle p φ k) : k = 0 := by
  rcases hp with ⟨⟨h1, h2⟩, rfl⟩ | ⟨h', rfl⟩
  · exact eq_zero_of_hasClassMultiplicity_of_im_pos h1 h2 h
  · exact eq_zero_of_hasClassMultiplicity_of_off h' h

/-- Every class from the generator `1` to the generator `-1` has Maslov index minus one. -/
theorem eq_neg_one_of_hasClassMaslovIndex_reversed
    {φ : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => 1) (fun _ => -1)}
    {μ : ℤ} (h : HasClassMaslovIndex q₁ realAxis puncturedCircle φ μ) : μ = -1 := by
  obtain ⟨U, hU, -, hμ⟩ := h
  exact (hasMaslovIndex_iff_neg_one_of_isWhitneyDisk hU).1 hμ

/-- **The relative gradings across the bigon.**  When the bigon from the generator `-1` to the
generator `1` crosses the basepoint `w` `n_w` times and the basepoint `z` `n_z` times, the
relative gradings are the functions with `M(-1) - M(1) = 1 - 2 n_w` and
`A(-1) - A(1) = n_z - n_w`. -/
theorem isRelativeGrading_bigon_iff (hw : Crossed w nw) (hz : Crossed z nz) :
    IsRelativeGrading q₁ realAxis puncturedCircle w z M A ↔
      M genMinus - M genPlus = 1 - 2 * nw ∧ A genMinus - A genPlus = nz - nw := by
  constructor
  · intro h
    exact ⟨h.1 genMinus genPlus bigonClass 1 nw ((hasClassMaslovIndex_bigon_iff bigonClass 1).2 rfl)
        ((hasClassMultiplicity_bigonClass_iff hw nw).2 rfl),
      h.2 genMinus genPlus bigonClass nw nz ((hasClassMultiplicity_bigonClass_iff hw nw).2 rfl)
        ((hasClassMultiplicity_bigonClass_iff hz nz).2 rfl)⟩
  · rintro ⟨hM, hA⟩
    refine ⟨fun x y φ μ n hμ hn => ?_, fun x y φ n n' hn hn' => ?_⟩
    · rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
        rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
      · rw [(hasClassMaslovIndex_same_iff (-1) φ μ).1 hμ,
          eq_zero_of_hasClassMultiplicity_same hw hn]
        ring
      · rw [(hasClassMaslovIndex_bigon_iff φ μ).1 hμ, eq_of_hasClassMultiplicity_bigon hw hn]
        exact hM
      · rw [eq_neg_one_of_hasClassMaslovIndex_reversed hμ,
          eq_neg_of_hasClassMultiplicity_reversed hw hn]
        linarith
      · rw [(hasClassMaslovIndex_same_iff 1 φ μ).1 hμ, eq_zero_of_hasClassMultiplicity_same hw hn]
        ring
    · rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
        rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
      · rw [eq_zero_of_hasClassMultiplicity_same hw hn, eq_zero_of_hasClassMultiplicity_same hz hn']
        ring
      · rw [eq_of_hasClassMultiplicity_bigon hw hn, eq_of_hasClassMultiplicity_bigon hz hn']
        exact hA
      · rw [eq_neg_of_hasClassMultiplicity_reversed hw hn,
          eq_neg_of_hasClassMultiplicity_reversed hz hn']
        linarith
      · rw [eq_zero_of_hasClassMultiplicity_same hw hn, eq_zero_of_hasClassMultiplicity_same hz hn']
        ring

/-- Value. With `w` in the bigon and `z` off it, both gradings drop by one from the generator
`1` to the generator `-1`: the bigon has Maslov index one and crosses `w` once. -/
theorem isRelativeGrading_bigon_iff_of_inside_of_off (hw : ‖w‖ < 1) (hwi : 0 < w.im)
    (hz : ‖z‖ < 1 ∧ z.im < 0 ∨ 1 < ‖z‖ ∧ z.im ≠ 0) :
    IsRelativeGrading q₁ realAxis puncturedCircle w z M A ↔
      M genMinus - M genPlus = -1 ∧ A genMinus - A genPlus = -1 := by
  rw [isRelativeGrading_bigon_iff (Or.inl ⟨⟨hw, hwi⟩, rfl⟩) (Or.inr ⟨hz, rfl⟩)]
  norm_num

/-- Value. With `z` in the bigon and `w` off it, both gradings drop by one from the generator
`-1` to the generator `1`: the bigon has Maslov index one and crosses `z` once. -/
theorem isRelativeGrading_bigon_iff_of_off_of_inside
    (hw : ‖w‖ < 1 ∧ w.im < 0 ∨ 1 < ‖w‖ ∧ w.im ≠ 0) (hz : ‖z‖ < 1) (hzi : 0 < z.im) :
    IsRelativeGrading q₁ realAxis puncturedCircle w z M A ↔
      M genMinus - M genPlus = 1 ∧ A genMinus - A genPlus = 1 := by
  rw [isRelativeGrading_bigon_iff (Or.inr ⟨hw, rfl⟩) (Or.inl ⟨⟨hz, hzi⟩, rfl⟩)]
  norm_num

/-- Example. Multiplication by `i` is a path with finite moduli spaces for the real axis and
the punctured unit circle of the plane: the class of the bigon has one unparametrised
holomorphic disk, the other classes from the generator `-1` to the generator `1` and the classes
in the opposite direction have none, and the classes from a generator to itself have Maslov
index zero. -/
theorem hasFiniteModuli_bigon :
    HasFiniteModuli q₁ realAxis puncturedCircle standardStructure := by
  refine ⟨isAlmostComplexPath_smul_I 1, fun x y φ hμ => ?_⟩
  rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
  · exact absurd ((hasClassMaslovIndex_same_iff (-1) φ 1).1 hμ) one_ne_zero
  · by_cases hφ : φ = bigonClass
    · rw [hφ]
      exact unparametrizedModuli_bigonClass ▸ Set.finite_singleton _
    · exact unparametrizedModuli_eq_empty_of_ne_bigonClass hφ ▸ Set.finite_empty
  · exact unparametrizedModuli_reversed_eq_empty φ ▸ Set.finite_empty
  · exact absurd ((hasClassMaslovIndex_same_iff 1 φ 1).1 hμ) one_ne_zero

/-- Value. With the basepoint `w` off the bigon, the differential of the hat complex sends the
generator `-1` to the generator `1`: the bigon is counted. -/
theorem hatDifferential_genMinus_of_off (hw : ‖w‖ < 1 ∧ w.im < 0 ∨ 1 < ‖w‖ ∧ w.im ≠ 0) :
    IsKnotFilteredComplex.hatDifferential q₁ realAxis puncturedCircle w standardStructure
      (Finsupp.single genMinus 1) = Finsupp.single genPlus 1 :=
  countingMap_genMinus_of_pos
    (P := fun _ _ φ => HasClassMultiplicity q₁ realAxis puncturedCircle w φ 0)
    ((hasClassMultiplicity_bigonClass_iff_of_off hw).2 rfl)

/-- Value. With the basepoint `w` in the bigon, the differential of the hat complex vanishes:
the one holomorphic disk crosses `w`. -/
theorem hatDifferential_eq_zero_of_inside (hw : ‖w‖ < 1) (hwi : 0 < w.im) :
    IsKnotFilteredComplex.hatDifferential q₁ realAxis puncturedCircle w standardStructure = 0 :=
  countingMap_eq_zero_of_neg
    (P := fun _ _ φ => HasClassMultiplicity q₁ realAxis puncturedCircle w φ 0)
    fun h => zero_ne_one ((hasClassMultiplicity_bigonClass_iff_of_im_pos hw hwi).1 h)

/-- Non-example. For the real axis and the punctured unit circle of the plane, with a basepoint
`w` off the two curves, the homology of the hat complex is not that of the three-sphere,
whatever the Maslov grading: with `w` off the bigon the two generators cancel and the homology
of the hat complex vanishes, and with `w` in the bigon the hat differential vanishes and the
homology has rank two. -/
theorem not_isSphereHomology_hatDifferential_bigon (hwi : w.im ≠ 0) (hw : ‖w‖ ≠ 1) :
    ¬ IsSphereHomology
      (IsKnotFilteredComplex.hatDifferential q₁ realAxis puncturedCircle w standardStructure)
      M := by
  intro h1
  obtain ⟨n, ⟨⟨h2, h3⟩, -⟩ | ⟨h2, -⟩⟩ := exists_crossed hwi hw
  · rw [hatDifferential_eq_zero_of_inside h2 h3] at h1
    exact not_isSphereHomology_zero_of_ne genMinus_ne_genPlus M h1
  · exact not_isSphereHomology_of_ker_le_range (ker_countingMap_le_range_of_pos
      (P := fun _ _ φ => HasClassMultiplicity q₁ realAxis puncturedCircle w φ 0)
      ((hasClassMultiplicity_bigonClass_iff_of_off h2).2 rfl)) M h1

end Bigon

/-! ### The unit circle and a segment that ends on it: basepoints separated by a class -/

section CircleSegment

open Complex Metric FoldedDisk

open LinkComplexSanity (q₁ unitCircle)

/-- The segment `[-1, 0]` of the real axis, as a family of one curve in the plane. -/
abbrev negSegment : Fin 1 → Set ℂ := fun _ => {v : ℂ | v.im = 0 ∧ -1 ≤ v.re ∧ v.re ≤ 0}

/-- The set of generators of the unit circle and the segment `[-1, 0]`: the one point `-1`. -/
abbrev GenFold : Type := ↥(torus.model q₁ unitCircle ∩ torus.model q₁ negSegment)

variable {ζ₀ w z : ℂ}
  {J : ℝ → ∀ x : Fin 1 → ℂ, TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M A : GenFold → ℤ}
  {δ : Chains GenFold →ₗ[MvPolynomial (Fin 1) (ZMod 2)] Chains GenFold}
  {C : ℤ → AddSubgroup (Chains GenFold)} {F : ℤ → Submodule (ZMod 2) (Chains GenFold)}

/-- Non-example. The unit circle and the segment `[-1, 0]` meet in one point, and the disk that
opens the right half of the unit disc to the whole disc runs from this generator to itself.
It crosses a point inside the circle once and does not cross a point `w` outside: with these
two basepoints no function is an Alexander grading, since `A(x) - A(x)` is not `1 - 0`. -/
theorem not_isRelativeGrading_circle_segment (h₀ : 0 < ζ₀.re) (h₁ : ‖ζ₀‖ < 1) (hw : 1 < ‖w‖) :
    ¬ IsRelativeGrading q₁ unitCircle negSegment w (ζ₀ ^ 2) M A := by
  intro h
  have h2 := h.2 gen gen foldClass 0 1 (hasClassMultiplicity_foldClass_of_outside hw)
    (hasClassMultiplicity_foldClass_of_inside h₀ h₁)
  norm_num at h2

/-- Property. With both basepoints outside the unit circle every pair of functions is a pair
of relative gradings for the circle and the segment: there is one generator, no class has a
Maslov index, and every class has multiplicity zero at the basepoints. -/
theorem isRelativeGrading_circle_segment (hw : 1 < ‖w‖) (hz : 1 < ‖z‖) :
    IsRelativeGrading q₁ unitCircle negSegment w z M A := by
  obtain ⟨hU⟩ := nonempty_unique_generator
  refine ⟨fun x y φ μ n hμ _ => (not_hasClassMaslovIndex x y φ μ hμ).elim,
    fun x y φ nw nz hnw hnz => ?_⟩
  rw [eq_zero_of_hasClassMultiplicity_of_one_lt hw hnw,
    eq_zero_of_hasClassMultiplicity_of_one_lt hz hnz, Subsingleton.elim x y]
  ring

/-- Value. With both basepoints outside the unit circle, the laws of the differential and of
the Maslov grading, for the circle and the segment `[-1, 0]`, say that the differential vanishes
and that the one generator has Maslov grading zero: no class has a Maslov index, so no disk is
counted, in `CF⁻` or in the hat complex. -/
theorem differential_and_grading_circle_segment_iff (hw : 1 < ‖w‖) (hz : 1 < ‖z‖) :
    (δ = minusDifferential.model q₁ unitCircle negSegment (fun _ : Fin 1 => w) J ∧
        IsRelativeGrading q₁ unitCircle negSegment w z M A ∧
        IsSphereHomology (IsKnotFilteredComplex.hatDifferential q₁ unitCircle negSegment w J) M) ↔
      δ = 0 ∧ ∀ x, M x = 0 := by
  obtain ⟨hU⟩ := nonempty_unique_generator
  have hd : minusDifferential.model q₁ unitCircle negSegment (fun _ : Fin 1 => w) J = 0 :=
    VanishingDifferential.minusDifferential_eq_zero J
      (fun x y φ => not_hasClassMaslovIndex x y φ 1) _
  have hh : IsKnotFilteredComplex.hatDifferential q₁ unitCircle negSegment w J = 0 :=
    VanishingDifferential.linearCombination_diskCount_eq_zero J
      (fun x y φ => not_hasClassMaslovIndex x y φ 1)
      fun _ _ φ => HasClassMultiplicity q₁ unitCircle negSegment w φ 0
  rw [hd, hh, isSphereHomology_zero_iff_of_unique]
  constructor
  · rintro ⟨hδ, -, hM⟩
    exact ⟨hδ, fun x => by rw [Unique.eq_default x, hM]⟩
  · rintro ⟨hδ, hM⟩
    exact ⟨hδ, isRelativeGrading_circle_segment hw hz, hM default⟩

end CircleSegment

/-! ### A half line and the unit circle -/

section HalfLine

open SlitDisk LinkComplexSanity PlaneModel

/-- The half line `]-1, ∞[` of the real axis, as a family of one curve in the plane. -/
abbrev halfLine : Fin 1 → Set ℂ := fun _ => {v : ℂ | v.im = 0 ∧ -1 < v.re}

/-- Example. Only the classes of Maslov index one are asked to have finite moduli spaces.  A half
line of the real axis crosses the unit circle in the point `1` only.  The unit disc with a slit from
`1` into its inside is a holomorphic disk from this generator to itself, of Maslov index two, and
the slit can be made longer or shorter in its class, which so has infinitely many unparametrised
disks.  But no class has index one, as every index is even, and multiplication by `i` is a path with
finite moduli spaces. -/
theorem hasFiniteModuli_halfLine_circle :
    HasFiniteModuli q₁ halfLine unitCircle standardStructure := by
  refine ⟨isAlmostComplexPath_standardStructure, fun x y φ hμ => ?_⟩
  have h (x : ↥(torus.model q₁ halfLine ∩ torus.model q₁ unitCircle)) :
      x = ⟨fun _ => 1, halfLineTorus_inter_circleTorus ▸ rfl⟩ :=
    Subtype.ext (halfLineTorus_inter_circleTorus.subset x.2)
  obtain rfl := h x
  obtain rfl := h y
  exact absurd (even_of_hasClassMaslovIndex hμ) Int.not_even_one

end HalfLine

/-! ### Genus one -/

section GenusOne

open HeegaardFloer.TorusModel Real

/-- Isotopic knots have homeomorphic complements, so the Alexander polynomial `1` of the unknot is
that of the round unknot through the Clifford torus. -/
theorem isNormalizedAlexanderPolynomial_one_cliffordUnknot :
    Alexander.IsNormalizedAlexanderPolynomial ↥(Knot.cliffordUnknot.complement) 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, -, -, -, hφ⟩ :=
    Knot.isotopic_unknot_toSphere_cliffordUnknot.exists_homeomorph_family_sphere
  have hh : ↥Knot.unknot.toSphere.complement ≃ₜ ↥Knot.cliffordUnknot.complement :=
    (φ 1).subtype fun x => by
      simp only [Knot.Link.mem_complement, ← hφ, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  obtain ⟨h1, h2⟩ :=
    (Alexander.isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff 1).2 rfl
  exact ⟨h1.of_homeomorph hh, h2⟩

/-- The meridian, the longitude and the two basepoints are the diagram of the round unknot. -/
theorem isDiagramOf_clifford :
    IsKnotFilteredComplex.IsDiagramOf (meridian (Circle.exp π)) (longitude (Circle.exp π))
      (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) (AngleTorus.mk (Circle.exp (π / 2)) 1)
      Knot.cliffordUnknot := by
  obtain ⟨ι, -, α, β, hι, -, hα, hβ⟩ := HeegaardFloer.exists_clifford_data
  have hw : (ι (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) : EuclideanSpace ℝ (Fin 4)) =
      !₂[1 / √2, 0, 0, -1 / √2] := by
    rw [hι, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hz : (ι (AngleTorus.mk (Circle.exp (π / 2)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[0, 1 / √2, 1 / √2, 0] := by
    rw [hι, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hcd := HeegaardFloer.isComplexHeegaardDiagram_clifford hι hα hβ hw
  have hinj : Function.Injective ι := hcd.complexStructure.isEmbedding.injective
  refine ⟨_, _, α, β, ι, Manifold3.isKnotDiagram_cliffordUnknot hα hβ hw hz, hcd,
    fun k => ?_, fun k => ?_⟩
  · ext q
    refine ⟨fun hq => ⟨q.1, ?_⟩, fun ⟨u, hu⟩ => ?_⟩
    · rw [← (HeegaardFloer.clifford_curves hι hα hβ k q.1).1]
      exact congrArg ι (Prod.ext rfl (show q.2 = _ from hq).symm)
    · rw [← (HeegaardFloer.clifford_curves hι hα hβ k u).1] at hu
      exact (congrArg Prod.snd (hinj hu)).symm
  · ext q
    refine ⟨fun hq => ⟨q.2, ?_⟩, fun ⟨u, hu⟩ => ?_⟩
    · rw [← (HeegaardFloer.clifford_curves hι hα hβ k q.2).2]
      exact congrArg ι (Prod.ext (show q.1 = _ from hq).symm rfl)
    · rw [← (HeegaardFloer.clifford_curves hι hα hβ k u).2] at hu
      exact (congrArg Prod.fst (hinj hu)).symm

/-- The two basepoints of the diagram of the round unknot lie off its meridian and longitude. -/
theorem offAxes_clifford :
    LinkComplexSanity.OffAxes π π (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) ∧
      LinkComplexSanity.OffAxes π π (AngleTorus.mk (Circle.exp (π / 2)) 1) := by
  have key : ∀ u : Circle, -1 < (u : ℂ).re → u ≠ Circle.exp π := by
    rintro u hu rfl
    rw [Manifold3.circle_exp_pi_re] at hu
    exact lt_irrefl _ hu
  have h1 : -1 < ((1 : Circle) : ℂ).re := by norm_num
  have h2 : ∀ t : ℝ, Real.cos t = 0 → -1 < ((Circle.exp t : Circle) : ℂ).re := fun t ht => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ht]
    norm_num
  exact ⟨⟨key _ (h2 _ (by rw [Real.cos_neg, Real.cos_pi_div_two])), key _ h1⟩,
    key _ h1, key _ (h2 _ Real.cos_pi_div_two)⟩

/-- With the meridian and the longitude as curves no class has Maslov index one, so the hat
differential is zero for every path. -/
theorem hatDifferential_clifford (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) :
    IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk (meridian (Circle.exp π))
      (longitude (Circle.exp π)) (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) J = 0 :=
  VanishingDifferential.linearCombination_diskCount_eq_zero J
    (fun x y φ h => one_ne_zero ((isMaslovIndex_iff x.2 y.2 φ 1).1 h))
    fun _ _ φ => HasClassMultiplicity SymmetricProductSpace.mk _ _ _ φ 0

/-- Example. The diagram of genus one of the round unknot through the Clifford torus carries a
knot-filtered complex for a nearly symmetric path of almost complex structures: one generator,
with both gradings and the differential zero. -/
theorem exists_isKnotFilteredComplex_clifford :
    ∃ (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
        TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x),
      IsKnotFilteredComplex (meridian (Circle.exp π)) (longitude (Circle.exp π))
        (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) (AngleTorus.mk (Circle.exp (π / 2)) 1) J
        Knot.cliffordUnknot 0 0 0 (maslovPiece 0) (level 0) := by
  obtain ⟨J, hJ⟩ : ∃ J₀, IsNearlySymmetric (meridian (Circle.exp π)) (longitude (Circle.exp π))
      CliffordTriple.markedPoint CliffordTriple.nearSet AngleTorus.flatMetric J₀ :=
    ⟨_, CliffordTriple.isNearlySymmetric⟩
  obtain ⟨hU⟩ := LinkComplexSanity.generators_angleTorus_unique (x₀ := π) (y₀ := π)
  have : Unique ↥(torus (meridian (Circle.exp π)) ∩ torus (longitude (Circle.exp π))) := hU
  have hidx : ∀ (x y : ↥(torus (meridian (Circle.exp π)) ∩ torus (longitude (Circle.exp π))))
      (φ : WhitneyClass (torus (meridian (Circle.exp π))) (torus (longitude (Circle.exp π)))
        (x : SymmetricProductSpace AngleTorus 1) y),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk (meridian (Circle.exp π))
        (longitude (Circle.exp π)) φ 1 :=
    fun x y φ h1 => one_ne_zero ((isMaslovIndex_iff x.2 y.2 φ 1).1 h1)
  refine ⟨fun _ => J, isDiagramOf_clifford,
    (VanishingDifferential.minusDifferential_eq_zero _ hidx _).symm,
    ⟨?_, fun x y φ h1 => absurd h1 (hidx x y φ)⟩, fun x y φ h1 => absurd h1 (hidx x y φ),
    ⟨fun x y φ μ n hμ hn => ?_, fun x y φ nw nz hw hz => ?_⟩, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · exact hJ.2.1
  · rw [(isMaslovIndex_iff x.2 y.2 φ μ).1 hμ,
      LinkComplexSanity.eq_zero_of_hasClassMultiplicity_angleTorus offAxes_clifford.1 hn]
    rfl
  · rw [LinkComplexSanity.eq_zero_of_hasClassMultiplicity_angleTorus offAxes_clifford.1 hw,
      LinkComplexSanity.eq_zero_of_hasClassMultiplicity_angleTorus offAxes_clifford.2 hz]
    rfl
  · rw [hatDifferential_clifford]
    exact (isSphereHomology_zero_iff_of_unique 0).2 rfl
  · rw [eulerSum_unique]
    simpa using isNormalizedAlexanderPolynomial_one_cliffordUnknot

/-- Value. In every knot-filtered complex of the round unknot on its diagram of genus one both
gradings and the differential vanish. -/
theorem eq_zero_of_isKnotFilteredComplex_clifford
    {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
    {M A : ↥(torus (meridian (Circle.exp π)) ∩ torus (longitude (Circle.exp π))) → ℤ} {δ C F}
    (h : IsKnotFilteredComplex (meridian (Circle.exp π)) (longitude (Circle.exp π))
      (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) (AngleTorus.mk (Circle.exp (π / 2)) 1) J
      Knot.cliffordUnknot M A δ C F) :
    M = 0 ∧ A = 0 ∧ δ = 0 := by
  obtain ⟨hU⟩ := LinkComplexSanity.generators_angleTorus_unique (x₀ := π) (y₀ := π)
  have : Unique ↥(torus (meridian (Circle.exp π)) ∩ torus (longitude (Circle.exp π))) := hU
  have hM : M default = 0 :=
    (isSphereHomology_zero_iff_of_unique M).1 (hatDifferential_clifford J ▸ h.hat_homology)
  have hA : A default = 0 := by
    have h1 := h.euler
    rw [eulerSum_unique, hM, Int.negOnePow_zero, Units.val_one, one_smul] at h1
    exact T_injective ((Alexander.NormalizedPolynomialSanity.eq_of_isNormalizedAlexanderPolynomial
      h1 isNormalizedAlexanderPolynomial_one_cliffordUnknot).trans LaurentPolynomial.T_zero.symm)
  exact ⟨funext fun x => by rw [Unique.eq_default x, hM]; rfl,
    funext fun x => by rw [Unique.eq_default x, hA]; rfl,
    h.differential_eq.trans (LinkComplexSanity.minusDifferential_angleTorus _ J)⟩

end GenusOne

end KnotFilteredSanity
end HeegaardFloer
