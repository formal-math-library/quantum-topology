import Canon.AlgebraicGeometry.EtaleCohomology.CupProduct.BettiNumber
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.CharZeroRank
import Canon.Lemmas.SingularHomology.HurewiczCircle
import Canon.Lemmas.SingularHomology.RationalCochain
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.SingularHomology.SphereTopology
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Tests for the Betti numbers of a space and of a complex variety

Values and properties of `TopCat.bettiNumber`, the dimension of rational singular cohomology.

* Over the field `ℚ` cohomology is dual to homology, so the Betti number in degree `r` is the
  dimension of `H_r(T; ℚ)`, and also the rank of the abelian group `H_r(T; ℤ)`: the natural
  number of `AlgebraicTopology.bettiNumber`.
* Homotopy equivalent spaces have the same Betti numbers; `β^0` counts the path components;
  contractible and totally disconnected spaces have no higher Betti numbers.
* Spaces of complex points of varieties: finite sets of points, such as the zero set of
  `z² - 1` in `ℂ`; the affine spaces `ℂ^n`, which are contractible; the punctured line
  `ℂ ∖ {0}`, which retracts onto the unit circle, and the curve `xy = 1` in `ℂ²` homeomorphic to
  it, with Betti numbers `1, 1, 0, …`; the sphere `S^2`, the space of the projective line, with
  Betti numbers `1, 0, 1, 0, …`; the torus `S^1 × S^1`, the space of an elliptic curve, with
  `β^0 = 1` and `β^1 = 2`; the punctured plane `ℂ² ∖ {0}`, which has the homotopy type of the
  sphere `S^3`, with Betti numbers `1, 0, 0, 1, 0, …`.
* The discrete space `ℕ` has infinite-dimensional `H^0`, and `β^0 = 0` there by the convention
  of `Module.finrank`.

The space `X(ℂ)` of `AlgebraicGeometry.Scheme.ComplexPoint` and the Betti numbers
`AlgebraicGeometry.Scheme.bettiNumber` of a scheme `X` over `ℂ`.

* The complex points of `Spec A` are the homomorphisms `A → ℂ` of `ℂ`-algebras, with the
  topology of pointwise convergence. For `A = ℂ[x₁, …, xₙ]/I` the space of complex points is
  the zero set of `I` in `ℂⁿ` with the topology induced from `ℂⁿ`, and the Betti numbers of
  `Spec A` are those of that zero set.
* A morphism over `Spec ℂ` gives a continuous map of complex points, and isomorphic schemes over
  `Spec ℂ` have the same Betti numbers.
* An open immersion over `Spec ℂ` gives an open embedding of complex points: the space of complex
  points of an open subscheme `U` of `X` is the open subspace of `X(ℂ)` of the points that lie in
  `U`, and the Betti numbers of `U` are those of that subspace.
* Values: affine `n`-space has the connected space of complex points `ℂⁿ` and Betti numbers
  `1, 0, 0, …`; the curve `xy = 1` has Betti numbers `1, 1, 0, …`; `Spec ℂ` has one complex
  point, `β^0 = 1` and `β^1 = 0`; the variety `z² = 1` has `β^0 = 2`; the punctured affine
  line, the open subscheme of the affine line where `x` is invertible, has the space of complex
  points `ℂ ∖ {0}` and Betti numbers `1, 1, 0, …`; the punctured affine plane, an open
  subscheme of the affine plane that is not affine, has the space of complex points `ℂ² ∖ {0}`
  and Betti numbers `1, 0, 0, 1, 0, …`.
-/

namespace TopCat.bettiNumber

open CategoryTheory Limits Opposite AlgebraicTopology

section Properties

/-- Universal coefficients over `ℚ`: the Betti number in degree `r` is the dimension of the
rational singular homology `H_r(T; ℚ)`. -/
theorem eq_finrank_homology (T : TopCat.{0}) (r : ℕ) :
    TopCat.bettiNumber T r = Module.finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj (ModuleCat.of ℚ ℚ)).obj T) :=
  TopCat.finrank_homology_singularCochainComplex T r

variable (X : Type) [TopologicalSpace X]

/-- The Betti number in degree `r` is the natural number of the rank of the integral homology
group `H_r(X; ℤ)`, the cardinal `AlgebraicTopology.bettiNumber r X`. -/
theorem eq_toNat_bettiNumber (r : ℕ) :
    TopCat.bettiNumber (TopCat.of X) r = (AlgebraicTopology.bettiNumber r X).toNat := by
  rw [← finrank_homology_of_charZero ℚ X r, eq_finrank_homology]
  exact (singularHomologyLinearEquivOfCoefficients (R := ℚ) (A := ModuleCat.of ℚ ℚ)
    (B := ModuleCat.of ℚ (ULift.{0} ℚ)) ULift.moduleEquiv.symm r X).finrank_eq

/-- The Betti number in degree `r` is the `finrank` of the abelian group `H_r(X; ℤ)`: torsion
classes do not count. -/
theorem eq_finrank_homology_int (r : ℕ) :
    TopCat.bettiNumber (TopCat.of X) r = Module.finrank ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of X)) :=
  (eq_toNat_bettiNumber X r).trans (toNat_bettiNumber r X)

variable {X} in
/-- Homotopy equivalent spaces have the same Betti numbers. -/
theorem eq_of_homotopyEquiv {Y : Type} [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (r : ℕ) :
    TopCat.bettiNumber (TopCat.of X) r = TopCat.bettiNumber (TopCat.of Y) r := by
  rw [eq_finrank_homology, eq_finrank_homology]
  exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℚ ℚ) r e).finrank_eq

variable {X} in
/-- Homeomorphic spaces have the same Betti numbers. -/
theorem eq_of_homeomorph {Y : Type} [TopologicalSpace Y] (e : X ≃ₜ Y) (r : ℕ) :
    TopCat.bettiNumber (TopCat.of X) r = TopCat.bettiNumber (TopCat.of Y) r :=
  eq_of_homotopyEquiv e.toHomotopyEquiv r

/-- The Betti number in degree `0` is the number of path components (`0` when there are
infinitely many). -/
theorem zero_eq_card_zerothHomotopy :
    TopCat.bettiNumber (TopCat.of X) 0 = Nat.card (ZerothHomotopy X) := by
  rw [eq_finrank_homology,
    (singularHomologyZeroLinearEquiv (ModuleCat.of ℚ ℚ) X).finrank_eq]
  exact Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne (R := ℚ))

/-- A path connected space has `β^0 = 1`. -/
theorem zero_of_pathConnected [PathConnectedSpace X] :
    TopCat.bettiNumber (TopCat.of X) 0 = 1 := by
  rw [eq_finrank_homology,
    (singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of ℚ ℚ) X).finrank_eq]
  exact Module.finrank_self ℚ

/-- A contractible space has no Betti numbers in positive degrees. -/
theorem succ_of_contractible [ContractibleSpace X] (r : ℕ) :
    TopCat.bettiNumber (TopCat.of X) (r + 1) = 0 := by
  have := subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℚ ℚ)
    r.succ_ne_zero X
  rw [eq_finrank_homology]
  exact Module.finrank_zero_of_subsingleton

/-- For a totally disconnected space, `β^0` is the number of points (`0` when there are
infinitely many). -/
theorem zero_of_totallyDisconnected [TotallyDisconnectedSpace X] :
    TopCat.bettiNumber (TopCat.of X) 0 = Nat.card X := by
  rw [eq_finrank_homology,
    (singularHomologyZeroLinearEquivOfTotallyDisconnected (ModuleCat.of ℚ ℚ) X).finrank_eq]
  exact Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne (R := ℚ))

/-- A totally disconnected space has no Betti numbers in positive degrees. -/
theorem succ_of_totallyDisconnected [TotallyDisconnectedSpace X] (r : ℕ) :
    TopCat.bettiNumber (TopCat.of X) (r + 1) = 0 := by
  have := subsingleton_singularHomology_of_totallyDisconnectedSpace (ModuleCat.of ℚ ℚ)
    r.succ_ne_zero X
  rw [eq_finrank_homology]
  exact Module.finrank_zero_of_subsingleton

end Properties

section Values

/-- The point, the space of complex points of `Spec ℂ`, has `β^0 = 1`. -/
theorem point_zero : TopCat.bettiNumber (TopCat.of PUnit.{1}) 0 = 1 :=
  zero_of_pathConnected PUnit

/-- The point has `β^1 = 0`. -/
theorem point_one : TopCat.bettiNumber (TopCat.of PUnit.{1}) 1 = 0 :=
  succ_of_totallyDisconnected PUnit 0

/-- Two points have `β^0 = 2`. -/
theorem bool_zero : TopCat.bettiNumber (TopCat.of Bool) 0 = 2 := by
  rw [zero_of_totallyDisconnected, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- A discrete space of `n` points, the space of a variety of dimension zero with `n` points,
has `β^0 = n`. -/
theorem fin_zero (n : ℕ) : TopCat.bettiNumber (TopCat.of (Fin n)) 0 = n := by
  rw [zero_of_totallyDisconnected, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The discrete space `ℕ` has infinitely many components: its `H^0` is not finite-dimensional
and the value of `β^0` is `0`. -/
theorem nat_zero : TopCat.bettiNumber (TopCat.of ℕ) 0 = 0 := by
  rw [zero_of_totallyDisconnected, Nat.card_eq_zero_of_infinite]

/-- The complex line `ℂ`, the space of complex points of the affine line, has `β^0 = 1`. -/
theorem complex_zero : TopCat.bettiNumber (TopCat.of ℂ) 0 = 1 :=
  zero_of_pathConnected ℂ

/-- The complex line has no Betti numbers in positive degrees. -/
theorem complex_succ (r : ℕ) : TopCat.bettiNumber (TopCat.of ℂ) (r + 1) = 0 :=
  succ_of_contractible ℂ r

/-- The space `ℂ^n` of complex points of affine `n`-space has `β^0 = 1`. -/
theorem affineSpace_zero (n : ℕ) : TopCat.bettiNumber (TopCat.of (Fin n → ℂ)) 0 = 1 :=
  zero_of_pathConnected (Fin n → ℂ)

/-- The space `ℂ^n` has no Betti numbers in positive degrees. -/
theorem affineSpace_succ (n r : ℕ) : TopCat.bettiNumber (TopCat.of (Fin n → ℂ)) (r + 1) = 0 :=
  succ_of_contractible (Fin n → ℂ) r

/-- The circle has `β^0 = 1`. -/
theorem circle_zero : TopCat.bettiNumber (TopCat.of Circle) 0 = 1 :=
  zero_of_pathConnected Circle

/-- The circle has `β^1 = 1`. -/
theorem circle_one : TopCat.bettiNumber (TopCat.of Circle) 1 = 1 := by
  rw [eq_finrank_homology, (Hurewicz.circleHomologyOneEquiv (R := ℚ)
    (A₀ := ModuleCat.of ℚ ℚ) (LinearEquiv.refl ℚ ℚ)).finrank_eq]
  exact Module.finrank_self ℚ

/-- The circle has no Betti numbers in degrees `2` and above. -/
theorem circle_add_two (r : ℕ) : TopCat.bettiNumber (TopCat.of Circle) (r + 2) = 0 := by
  have e : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype
      (p := fun z => z ∈ Submonoid.unitSphere ℂ)
      (q := fun y => y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun z => by
        simp [Submonoid.unitSphere])
  have := subsingleton_singularHomology_sphere (M := ModuleCat.of ℚ ℚ) (k := r + 2) (d := 1)
    (by omega) (by omega)
  rw [eq_of_homeomorph e, eq_finrank_homology]
  exact Module.finrank_zero_of_subsingleton

/-- A nonzero complex number divided by its norm lies on the unit circle. -/
theorem div_norm_mem_unitSphere {z : ℂ} (hz : z ≠ 0) :
    z / ((‖z‖ : ℝ) : ℂ) ∈ Submonoid.unitSphere ℂ := by
  show z / ((‖z‖ : ℝ) : ℂ) ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 hz)]

/-- The retraction `z ↦ z / ‖z‖` of the punctured complex line onto the unit circle. -/
noncomputable def puncturedLineToCircle : C({z : ℂ // z ≠ 0}, Circle) where
  toFun z := ⟨(z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ), div_norm_mem_unitSphere z.2⟩
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.div
    (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
    fun z => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2))
    fun z => div_norm_mem_unitSphere z.2

/-- The inclusion of the unit circle into the punctured complex line. -/
noncomputable def circleToPuncturedLine : C(Circle, {z : ℂ // z ≠ 0}) where
  toFun c := ⟨(c : ℂ), c.coe_ne_zero⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

/-- The deformation of the punctured complex line onto the unit circle: at time `t` the point
`z` is moved to `(t + (1 - t) / ‖z‖) z`. -/
noncomputable def puncturedLineDeformation :
    C(unitInterval × {z : ℂ // z ≠ 0}, {z : ℂ // z ≠ 0}) where
  toFun p := ⟨((((p.1 : ℝ) + (1 - (p.1 : ℝ)) / ‖(p.2 : ℂ)‖ : ℝ) : ℂ)) * (p.2 : ℂ),
    mul_ne_zero (Complex.ofReal_ne_zero.2 (by
      have h1 : 0 < ‖(p.2 : ℂ)‖ := norm_pos_iff.2 p.2.2
      have h2 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have h3 : (p.1 : ℝ) ≤ 1 := p.1.2.2
      rcases eq_or_lt_of_le h3 with h4 | h4
      · rw [h4]
        simp
      · have h5 : 0 < (1 - (p.1 : ℝ)) / ‖(p.2 : ℂ)‖ := div_pos (by linarith) h1
        exact (by linarith : 0 < (p.1 : ℝ) + (1 - (p.1 : ℝ)) / ‖(p.2 : ℂ)‖).ne')) p.2.2⟩
  continuous_toFun := by
    have h1 : Continuous fun p : unitInterval × {z : ℂ // z ≠ 0} => (p.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    have h2 : Continuous fun p : unitInterval × {z : ℂ // z ≠ 0} => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact Continuous.subtype_mk ((Complex.continuous_ofReal.comp
      (h2.add ((continuous_const.sub h2).div h1.norm
        fun p => (norm_pos_iff.2 p.2.2).ne'))).mul h1) _

/-- The punctured complex line `ℂ ∖ {0}`, the space of complex points of the multiplicative
group, is homotopy equivalent to the unit circle. -/
noncomputable def puncturedLineHomotopyEquiv :
    ContinuousMap.HomotopyEquiv {z : ℂ // z ≠ 0} Circle where
  toFun := puncturedLineToCircle
  invFun := circleToPuncturedLine
  left_inv := ⟨
    { toContinuousMap := puncturedLineDeformation
      map_zero_left := fun z => by
        apply Subtype.ext
        show ((((0 : ℝ) + (1 - (0 : ℝ)) / ‖(z : ℂ)‖ : ℝ) : ℂ)) * (z : ℂ) =
          (z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ)
        simp
        field_simp
      map_one_left := fun z => by
        apply Subtype.ext
        show ((((1 : ℝ) + (1 - (1 : ℝ)) / ‖(z : ℂ)‖ : ℝ) : ℂ)) * (z : ℂ) = z
        simp }⟩
  right_inv := by
    have h : puncturedLineToCircle.comp circleToPuncturedLine = ContinuousMap.id Circle := by
      ext1 c
      apply Circle.ext
      show (c : ℂ) / ((‖(c : ℂ)‖ : ℝ) : ℂ) = c
      rw [Circle.norm_coe]
      simp
    rw [h]

/-- The punctured complex line `ℂ ∖ {0}` has `β^0 = 1`. -/
theorem puncturedLine_zero : TopCat.bettiNumber (TopCat.of {z : ℂ // z ≠ 0}) 0 = 1 :=
  (eq_of_homotopyEquiv puncturedLineHomotopyEquiv 0).trans circle_zero

/-- The punctured complex line `ℂ ∖ {0}` has `β^1 = 1`. -/
theorem puncturedLine_one : TopCat.bettiNumber (TopCat.of {z : ℂ // z ≠ 0}) 1 = 1 :=
  (eq_of_homotopyEquiv puncturedLineHomotopyEquiv 1).trans circle_one

/-- The punctured complex line `ℂ ∖ {0}` has no Betti numbers in degrees `2` and above. -/
theorem puncturedLine_add_two (r : ℕ) :
    TopCat.bettiNumber (TopCat.of {z : ℂ // z ≠ 0}) (r + 2) = 0 :=
  (eq_of_homotopyEquiv puncturedLineHomotopyEquiv (r + 2)).trans (circle_add_two r)

/-- The complex points of the affine curve `xy = 1`, with the topology induced from `ℂ²`, form a
space homeomorphic to the punctured complex line, by the first coordinate. -/
noncomputable def hyperbolaHomeomorph : {p : ℂ × ℂ // p.1 * p.2 = 1} ≃ₜ {z : ℂ // z ≠ 0} where
  toFun p := ⟨p.1.1, left_ne_zero_of_mul_eq_one p.2⟩
  invFun z := ⟨(z.1, z.1⁻¹), mul_inv_cancel₀ z.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (eq_inv_of_mul_eq_one_right p.2).symm)
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.prodMk (continuous_subtype_val.inv₀ fun z => z.2)) _

/-- The affine curve `xy = 1` in `ℂ²`, the variety of the multiplicative group, has `β^0 = 1`. -/
theorem hyperbola_zero : TopCat.bettiNumber (TopCat.of {p : ℂ × ℂ // p.1 * p.2 = 1}) 0 = 1 :=
  (eq_of_homeomorph hyperbolaHomeomorph 0).trans puncturedLine_zero

/-- The affine curve `xy = 1` in `ℂ²` has `β^1 = 1`. -/
theorem hyperbola_one : TopCat.bettiNumber (TopCat.of {p : ℂ × ℂ // p.1 * p.2 = 1}) 1 = 1 :=
  (eq_of_homeomorph hyperbolaHomeomorph 1).trans puncturedLine_one

/-- The affine curve `xy = 1` in `ℂ²` has no Betti numbers in degrees `2` and above. -/
theorem hyperbola_add_two (r : ℕ) :
    TopCat.bettiNumber (TopCat.of {p : ℂ × ℂ // p.1 * p.2 = 1}) (r + 2) = 0 :=
  (eq_of_homeomorph hyperbolaHomeomorph (r + 2)).trans (puncturedLine_add_two r)

/-- The zero set of `z² - 1` in `ℂ`, a variety of dimension zero with the two points `1` and
`-1`, has `β^0 = 2`. -/
theorem sqrtOne_zero : TopCat.bettiNumber (TopCat.of {z : ℂ // z ^ 2 = 1}) 0 = 2 := by
  have e : {z : ℂ // z ^ 2 = 1} ≃ Bool :=
    { toFun := fun z => decide (z.1 = 1)
      invFun := fun b => if b then ⟨1, one_pow 2⟩ else ⟨-1, by norm_num⟩
      left_inv := fun z => by
        apply Subtype.ext
        rcases sq_eq_one_iff.1 z.2 with h | h
        · simp [h]
        · have : ¬ ((-1 : ℂ) = 1) := by norm_num
          simp [h, this]
      right_inv := fun b => by
        cases b
        · have : ¬ ((-1 : ℂ) = 1) := by norm_num
          simp [this]
        · simp }
  have : Finite {z : ℂ // z ^ 2 = 1} := Finite.of_equiv Bool e.symm
  rw [zero_of_totallyDisconnected, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The sphere `S^2`, the space of complex points of the projective line, has `β^0 = 1`. It is
taken as the unit sphere of `ℝ³` about any point. -/
theorem sphere_zero (c : EuclideanSpace ℝ (Fin 3)) :
    TopCat.bettiNumber (TopCat.of (Metric.sphere c 1)) 0 = 1 := by
  have := EuclideanSpace.pathConnectedSpace_sphere 1
  rw [eq_of_homeomorph (Metric.sphereHomeomorphSphereZero c 1)]
  exact zero_of_pathConnected _

/-- The sphere `S^2` has `β^1 = 0`. -/
theorem sphere_one (c : EuclideanSpace ℝ (Fin 3)) :
    TopCat.bettiNumber (TopCat.of (Metric.sphere c 1)) 1 = 0 := by
  have := subsingleton_singularHomology_sphere (M := ModuleCat.of ℚ ℚ) (k := 1) (d := 2)
    (by omega) (by omega)
  rw [eq_of_homeomorph (Metric.sphereHomeomorphSphereZero c 1), eq_finrank_homology]
  exact Module.finrank_zero_of_subsingleton

/-- The sphere `S^2` has `β^2 = 1`. -/
theorem sphere_two (c : EuclideanSpace ℝ (Fin 3)) :
    TopCat.bettiNumber (TopCat.of (Metric.sphere c 1)) 2 = 1 := by
  obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of ℚ ℚ) (d := 2)
    (by omega)
  rw [eq_of_homeomorph (Metric.sphereHomeomorphSphereZero c 1), eq_finrank_homology,
    e.finrank_eq]
  exact Module.finrank_self ℚ

/-- The sphere `S^2` has no Betti numbers in degrees `3` and above. -/
theorem sphere_add_three (c : EuclideanSpace ℝ (Fin 3)) (r : ℕ) :
    TopCat.bettiNumber (TopCat.of (Metric.sphere c 1)) (r + 3) = 0 := by
  have := subsingleton_singularHomology_sphere (M := ModuleCat.of ℚ ℚ) (k := r + 3) (d := 2)
    (by omega) (by omega)
  rw [eq_of_homeomorph (Metric.sphereHomeomorphSphereZero c 1), eq_finrank_homology]
  exact Module.finrank_zero_of_subsingleton

/-- The torus `S^1 × S^1`, the space of complex points of an elliptic curve, has `β^0 = 1`. -/
theorem torus_zero : TopCat.bettiNumber (TopCat.of (Circle × Circle)) 0 = 1 :=
  zero_of_pathConnected (Circle × Circle)

/-- The torus `S^1 × S^1` has `β^1 = 2`. -/
theorem torus_one : TopCat.bettiNumber (TopCat.of (Circle × Circle)) 1 = 2 := by
  rw [eq_finrank_homology_int, (Hurewicz.homologyOneTorusLinearEquiv
    (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv).finrank_eq, Module.finrank_prod,
    Module.finrank_self]

/-- The punctured complex plane `ℂ² ∖ {0}` is homotopy equivalent to the sphere `S^3`. -/
theorem nonempty_homotopyEquiv_puncturedPlane_sphere :
    Nonempty (ContinuousMap.HomotopyEquiv {p : Fin 2 → ℂ // p ≠ 0}
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have h : Module.finrank ℝ (Fin 2 → ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [Module.finrank_pi_fintype, finrank_euclideanSpace_fin]
    simp [Complex.finrank_real_complex]
  let L : (Fin 2 → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := ContinuousLinearEquiv.ofFinrankEq h
  obtain ⟨e⟩ := Metric.nonempty_homotopyEquiv_compl_zero_sphere (F := EuclideanSpace ℝ (Fin 4))
  exact ⟨(L.toHomeomorph.subtype fun p ↦ by simp).toHomotopyEquiv.trans e⟩

/-- The punctured complex plane `ℂ² ∖ {0}` has `β^0 = 1`. -/
theorem puncturedPlane_zero :
    TopCat.bettiNumber (TopCat.of {p : Fin 2 → ℂ // p ≠ 0}) 0 = 1 := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_puncturedPlane_sphere
  have := EuclideanSpace.pathConnectedSpace_sphere 2
  rw [eq_of_homotopyEquiv e]
  exact zero_of_pathConnected _

/-- The punctured complex plane `ℂ² ∖ {0}` has `β^1 = 0`. -/
theorem puncturedPlane_one :
    TopCat.bettiNumber (TopCat.of {p : Fin 2 → ℂ // p ≠ 0}) 1 = 0 := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_puncturedPlane_sphere
  have := subsingleton_singularHomology_sphere (M := ModuleCat.of ℚ ℚ) (k := 1) (d := 3)
    (by omega) (by omega)
  rw [eq_of_homotopyEquiv e, eq_finrank_homology]
  exact Module.finrank_zero_of_subsingleton

/-- The punctured complex plane `ℂ² ∖ {0}` has `β^2 = 0`. -/
theorem puncturedPlane_two :
    TopCat.bettiNumber (TopCat.of {p : Fin 2 → ℂ // p ≠ 0}) 2 = 0 := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_puncturedPlane_sphere
  have := subsingleton_singularHomology_sphere (M := ModuleCat.of ℚ ℚ) (k := 2) (d := 3)
    (by omega) (by omega)
  rw [eq_of_homotopyEquiv e, eq_finrank_homology]
  exact Module.finrank_zero_of_subsingleton

/-- The punctured complex plane `ℂ² ∖ {0}` has `β^3 = 1`. -/
theorem puncturedPlane_three :
    TopCat.bettiNumber (TopCat.of {p : Fin 2 → ℂ // p ≠ 0}) 3 = 1 := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_puncturedPlane_sphere
  obtain ⟨l⟩ := nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of ℚ ℚ) (d := 3)
    (by omega)
  rw [eq_of_homotopyEquiv e, eq_finrank_homology, l.finrank_eq]
  exact Module.finrank_self ℚ

/-- The punctured complex plane `ℂ² ∖ {0}` has no Betti numbers in degrees `4` and above. -/
theorem puncturedPlane_add_four (r : ℕ) :
    TopCat.bettiNumber (TopCat.of {p : Fin 2 → ℂ // p ≠ 0}) (r + 4) = 0 := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_puncturedPlane_sphere
  have := subsingleton_singularHomology_sphere (M := ModuleCat.of ℚ ℚ) (k := r + 4) (d := 3)
    (by omega) (by omega)
  rw [eq_of_homotopyEquiv e, eq_finrank_homology]
  exact Module.finrank_zero_of_subsingleton

end Values

end TopCat.bettiNumber

namespace AlgebraicGeometry.Scheme

open CategoryTheory

section Affine

variable (A : Type) [CommRing A] [Algebra ℂ A]

/-- The complex points of `Spec A` are the homomorphisms `A → ℂ` of `ℂ`-algebras. -/
noncomputable def ComplexPoint.specEquiv :
    (A →ₐ[ℂ] ℂ) ≃ (Spec (CommRingCat.of A)).ComplexPoint where
  toFun := ComplexPoint.ofAlgHom (𝟙 _) (by rw [Category.id_comp, specOverSpec_over])
  invFun := fun ⟨f, hf⟩ ↦
    { toRingHom := (Spec.preimage f).hom
      commutes' := fun c ↦ by
        have h : f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) = 𝟙 _ := hf
        rw [← Spec.map_preimage f, ← Spec.map_comp, ← Spec.map_id] at h
        exact congrArg (fun g ↦ g.hom c) (Spec.map_injective h) }
  left_inv φ := by
    ext a
    simp [ComplexPoint.ofAlgHom]
  right_inv := fun ⟨f, hf⟩ ↦ by
    apply Subtype.ext
    simp [ComplexPoint.ofAlgHom]

variable {A} in
/-- The complex point that `φ : B → ℂ` cuts out of a morphism `Spec B ⟶ Spec A` over `Spec ℂ`
is the composite of `φ` with the homomorphism `A → B` of the morphism. -/
theorem ComplexPoint.specEquiv_symm_ofAlgHom {B : Type} [CommRing B] [Algebra ℂ B]
    (j : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A))
    (hj : j ≫ (Spec (CommRingCat.of A) ↘ Spec (CommRingCat.of ℂ)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) (φ : B →ₐ[ℂ] ℂ) (a : A) :
    (specEquiv A).symm (ofAlgHom j hj φ) a = φ ((Spec.preimage j).hom a) := by
  have h : Spec.preimage (Spec.map (CommRingCat.ofHom (φ : B →+* ℂ)) ≫ j) =
      Spec.preimage j ≫ CommRingCat.ofHom (φ : B →+* ℂ) :=
    Spec.map_injective (by simp)
  exact congrArg (fun g ↦ g.hom a) h

/-- The complex topology on the complex points `Hom_ℂ(A, ℂ)` of `Spec A` is the topology
induced from the product `ℂ^A`: the topology of pointwise convergence. -/
theorem ComplexPoint.isInducing_specEquiv_symm :
    Topology.IsInducing fun x : (Spec (CommRingCat.of A)).ComplexPoint ↦
      ((specEquiv A).symm x : A → ℂ) := by
  let τ : TopologicalSpace (A →ₐ[ℂ] ℂ) := .induced (fun φ ↦ (φ : A → ℂ)) inferInstance
  have key : (inferInstance : TopologicalSpace (Spec (CommRingCat.of A)).ComplexPoint) =
      .coinduced (specEquiv A) τ := by
    apply le_antisymm
    · refine iSup_le fun B ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun j ↦ iSup_le fun hj ↦ ?_
      let _ : TopologicalSpace (B →ₐ[ℂ] ℂ) := .induced (fun φ ↦ (φ : B → ℂ)) inferInstance
      let _ : TopologicalSpace (A →ₐ[ℂ] ℂ) := τ
      refine continuous_iff_coinduced_le.1 ?_
      rw [← (specEquiv A).induced_symm]
      refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_pi fun a ↦ ?_))
      simp_rw [Function.comp_def, specEquiv_symm_ofAlgHom]
      exact (continuous_apply _).comp continuous_induced_dom
    · exact le_iSup_of_le A <| le_iSup_of_le _ <| le_iSup_of_le _ <| le_iSup_of_le (𝟙 _) <|
        le_iSup_of_le (by rw [Category.id_comp, specOverSpec_over]) le_rfl
  exact ⟨key.trans (by rw [← (specEquiv A).induced_symm, induced_compose]; rfl)⟩

end Affine

section ZeroLocus

variable {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}
  (π : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hπ : Function.Surjective π)

/-- For a `ℂ`-algebra `A` with generators `π(x₁), …, π(xₙ)`, the space of complex points of
`Spec A` is the zero set in `ℂⁿ` of the polynomials that vanish in `A`, with the topology induced
from `ℂⁿ`: a point `x`, a homomorphism `A → ℂ`, goes to the values of `x` at the generators. -/
noncomputable def ComplexPoint.zeroLocusHomeomorph :
    (Spec (CommRingCat.of A)).ComplexPoint ≃ₜ
      {a : Fin n → ℂ // ∀ p ∈ RingHom.ker π, MvPolynomial.eval a p = 0} where
  toFun x := ⟨fun i ↦ (specEquiv A).symm x (π (MvPolynomial.X i)), fun p hp ↦ by
    have h : ((specEquiv A).symm x).comp π =
        MvPolynomial.aeval fun i ↦ (specEquiv A).symm x (π (MvPolynomial.X i)) :=
      MvPolynomial.algHom_ext fun i ↦ by simp
    rw [← MvPolynomial.aeval_eq_eval, ← h, AlgHom.comp_apply, (RingHom.mem_ker).1 hp, map_zero]⟩
  invFun a := specEquiv A (AlgHom.liftOfSurjective π hπ (MvPolynomial.aeval a.1) fun p hp ↦ by
    rw [RingHom.mem_ker] at hp ⊢
    exact a.2 p hp)
  left_inv x := by
    rw [← Equiv.eq_symm_apply]
    refine AlgHom.ext fun q ↦ ?_
    obtain ⟨p, rfl⟩ := hπ q
    have h : ((specEquiv A).symm x).comp π =
        MvPolynomial.aeval fun i ↦ (specEquiv A).symm x (π (MvPolynomial.X i)) :=
      MvPolynomial.algHom_ext fun i ↦ by simp
    rw [AlgHom.liftOfSurjective_apply, ← h, AlgHom.comp_apply]
  right_inv a := by
    refine Subtype.ext (funext fun i ↦ ?_)
    simp
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦
    (continuous_apply _).comp (isInducing_specEquiv_symm A).continuous) _
  continuous_invFun := by
    rw [(isInducing_specEquiv_symm A).continuous_iff]
    refine continuous_pi fun q ↦ ?_
    obtain ⟨p, rfl⟩ := hπ q
    simp only [Function.comp_def, Equiv.symm_apply_apply, AlgHom.liftOfSurjective_apply]
    exact (MvPolynomial.continuous_eval p).comp continuous_subtype_val

end ZeroLocus

section Functoriality

variable {X Y : Scheme.{0}} [X.Over (Spec (CommRingCat.of ℂ))] [Y.Over (Spec (CommRingCat.of ℂ))]

/-- A morphism `f : X ⟶ Y` over `Spec ℂ` sends the complex points of `X` to complex points of
`Y`. -/
noncomputable def ComplexPoint.map (f : X ⟶ Y)
    (hf : f ≫ (Y ↘ Spec (CommRingCat.of ℂ)) = X ↘ Spec (CommRingCat.of ℂ)) :
    X.ComplexPoint → Y.ComplexPoint :=
  fun x ↦ ⟨x.1 ≫ f, by rw [Category.assoc, hf, x.2]⟩

/-- The map `X(ℂ) → Y(ℂ)` of a morphism `X ⟶ Y` over `Spec ℂ` is continuous for the complex
topologies. -/
theorem ComplexPoint.continuous_map (f : X ⟶ Y)
    (hf : f ≫ (Y ↘ Spec (CommRingCat.of ℂ)) = X ↘ Spec (CommRingCat.of ℂ)) :
    Continuous (ComplexPoint.map f hf) := by
  refine continuous_iSup_dom.2 fun A ↦ continuous_iSup_dom.2 fun _ ↦ continuous_iSup_dom.2
    fun _ ↦ continuous_iSup_dom.2 fun j ↦ continuous_iSup_dom.2 fun hj ↦
      continuous_coinduced_dom.2 ?_
  have h : map f hf ∘ ofAlgHom j hj = ofAlgHom (j ≫ f) (by rw [Category.assoc, hf, hj]) :=
    funext fun φ ↦ Subtype.ext (Category.assoc _ _ _)
  rw [h]
  exact continuous_iff_coinduced_le.2 (le_iSup_of_le A <| le_iSup_of_le _ <| le_iSup_of_le _ <|
    le_iSup_of_le (j ≫ f) <| le_iSup_of_le _ le_rfl)

/-- The Betti numbers of a scheme over `ℂ` are those of its space of complex points. -/
theorem bettiNumber_eq (r : ℕ) :
    X.bettiNumber r = TopCat.bettiNumber (TopCat.of X.ComplexPoint) r :=
  rfl

/-- The Betti number of a scheme `X` over `ℂ` in degree `r` is the natural number of the rank of
the integral homology group `H_r(X(ℂ); ℤ)`, the cardinal `AlgebraicTopology.bettiNumber r X(ℂ)`. -/
theorem bettiNumber_eq_toNat_bettiNumber (r : ℕ) :
    X.bettiNumber r = (AlgebraicTopology.bettiNumber r X.ComplexPoint).toNat :=
  TopCat.bettiNumber.eq_toNat_bettiNumber X.ComplexPoint r

/-- Schemes that are isomorphic over `Spec ℂ` have the same Betti numbers. -/
theorem bettiNumber_eq_of_iso (e : X ≅ Y)
    (he : e.hom ≫ (Y ↘ Spec (CommRingCat.of ℂ)) = X ↘ Spec (CommRingCat.of ℂ)) (r : ℕ) :
    X.bettiNumber r = Y.bettiNumber r :=
  TopCat.bettiNumber.eq_of_homeomorph
    { toFun := ComplexPoint.map e.hom he
      invFun := ComplexPoint.map e.inv (by rw [← he, Iso.inv_hom_id_assoc])
      left_inv := fun x ↦ Subtype.ext (by simp [ComplexPoint.map])
      right_inv := fun x ↦ Subtype.ext (by simp [ComplexPoint.map])
      continuous_toFun := ComplexPoint.continuous_map _ _
      continuous_invFun := ComplexPoint.continuous_map _ _ } r

end Functoriality

section OpenImmersion

/-- The topology of pointwise convergence on the set `Hom_ℂ(A, ℂ)` of complex points of
`Spec A`, the one induced from the product `ℂ^A`. -/
noncomputable local instance algHomPointwiseTopology (A : Type) [CommRing A] [Algebra ℂ A] :
    TopologicalSpace (A →ₐ[ℂ] ℂ) :=
  .induced (fun φ ↦ (φ : A → ℂ)) inferInstance

/-- A homomorphism `φ : A → ℂ` of `ℂ`-algebras with `φ(a) ≠ 0` extends to the localisation
`A[1/a]`. -/
theorem exists_comp_algebraMap_away_eq {A : Type} [CommRing A] [Algebra ℂ A] {a : A}
    {φ : A →ₐ[ℂ] ℂ} (hφ : φ a ≠ 0) :
    ∃ ψ : Localization.Away a →ₐ[ℂ] ℂ,
      ψ.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away a)) = φ := by
  have hu : ∀ y : Submonoid.powers a, IsUnit (φ y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact (IsUnit.mk0 _ hφ).pow n
  refine ⟨IsLocalization.liftAlgHom (S := Localization.Away a) hu, ?_⟩
  ext x
  simp

/-- Restriction along `A → A[1/a]` is an open embedding of `Hom_ℂ(A[1/a], ℂ)` into
`Hom_ℂ(A, ℂ)` for the topologies of pointwise convergence: its image is the set of the `φ` with
`φ(a) ≠ 0`, and `ψ(x / aⁿ) = ψ(x) / ψ(a)ⁿ` depends continuously on the restriction of `ψ`. -/
theorem isOpenEmbedding_comp_algebraMap_away (A : Type) [CommRing A] [Algebra ℂ A] (a : A) :
    Topology.IsOpenEmbedding fun ψ : Localization.Away a →ₐ[ℂ] ℂ ↦
      ψ.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away a)) := by
  have hunit : ∀ ψ : Localization.Away a →ₐ[ℂ] ℂ, ψ (algebraMap A _ a) ≠ 0 := fun ψ ↦
    ((IsLocalization.Away.algebraMap_isUnit a).map ψ).ne_zero
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · apply le_antisymm
    · refine continuous_iff_le_induced.1 ?_
      exact continuous_induced_rng.2 (continuous_pi fun x ↦
        (continuous_apply (algebraMap A (Localization.Away a) x)).comp continuous_induced_dom)
    · refine continuous_iff_le_induced.1 (?_ :
        @Continuous _ _ (.induced (fun ψ : Localization.Away a →ₐ[ℂ] ℂ ↦
          ψ.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away a))) inferInstance) _
          (fun φ : Localization.Away a →ₐ[ℂ] ℂ ↦ (φ : Localization.Away a → ℂ)))
      let _ : TopologicalSpace (Localization.Away a →ₐ[ℂ] ℂ) :=
        .induced (fun ψ : Localization.Away a →ₐ[ℂ] ℂ ↦
          ψ.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away a))) inferInstance
      have hc : ∀ x : A, Continuous fun ψ : Localization.Away a →ₐ[ℂ] ℂ ↦
          ψ (algebraMap A _ x) := fun x ↦
        (((continuous_apply x).comp continuous_induced_dom :
          Continuous fun φ : A →ₐ[ℂ] ℂ ↦ φ x).comp
          (continuous_induced_dom : Continuous fun ψ : Localization.Away a →ₐ[ℂ] ℂ ↦
            ψ.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away a))))
      refine continuous_pi fun b ↦ ?_
      obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers a) b
      have h : (fun ψ : Localization.Away a →ₐ[ℂ] ℂ ↦ ψ b) = fun ψ ↦
          ψ (algebraMap A _ x) / ψ (algebraMap A _ a) ^ n := by
        funext ψ
        rw [eq_div_iff (pow_ne_zero n (hunit ψ)), ← map_pow, ← map_pow, ← map_mul]
        exact congrArg ψ hb
      rw [h]
      exact (hc x).div ((hc a).pow n) fun ψ ↦ pow_ne_zero n (hunit ψ)
  · intro ψ₁ ψ₂ h
    refine IsLocalization.algHom_ext (Submonoid.powers a) ?_
    exact h
  · have h : Set.range (fun ψ : Localization.Away a →ₐ[ℂ] ℂ ↦
        ψ.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away a))) = {φ | φ a ≠ 0} := by
      ext φ
      constructor
      · rintro ⟨ψ, rfl⟩
        exact hunit ψ
      · exact exists_comp_algebraMap_away_eq
    rw [h]
    exact isOpen_ne.preimage ((continuous_apply a).comp continuous_induced_dom)

variable {X Y : Scheme.{0}} [X.Over (Spec (CommRingCat.of ℂ))] [Y.Over (Spec (CommRingCat.of ℂ))]

/-- An open immersion `X ⟶ Y` over `Spec ℂ` gives an open embedding `X(ℂ) → Y(ℂ)` for the complex
topologies. -/
theorem ComplexPoint.isOpenEmbedding_map (f : X ⟶ Y) [IsOpenImmersion f]
    (hf : f ≫ (Y ↘ Spec (CommRingCat.of ℂ)) = X ↘ Spec (CommRingCat.of ℂ)) :
    Topology.IsOpenEmbedding (ComplexPoint.map f hf) := by
  refine .of_continuous_injective_isOpenMap (continuous_map f hf) (fun x y h ↦ Subtype.ext ?_) ?_
  · exact (cancel_mono f).1 (congrArg Subtype.val h)
  intro V hV
  refine isOpen_iSup_iff.2 fun A ↦ isOpen_iSup_iff.2 fun _ ↦ isOpen_iSup_iff.2 fun _ ↦
    isOpen_iSup_iff.2 fun j ↦ isOpen_iSup_iff.2 fun hj ↦ isOpen_coinduced.2 ?_
  change IsOpen (ofAlgHom j hj ⁻¹' (map f hf '' V))
  refine isOpen_iff_forall_mem_open.2 fun φ hφ ↦ ?_
  obtain ⟨x, hxV, hx⟩ := hφ
  have hx' : x.1 ≫ f = Spec.map (CommRingCat.ofHom (φ : A →+* ℂ)) ≫ j := congrArg Subtype.val hx
  obtain ⟨pt⟩ : Nonempty (Spec (CommRingCat.of ℂ)) := inferInstance
  have hp : j (Spec.map (CommRingCat.ofHom (φ : A →+* ℂ)) pt) ∈ f.opensRange :=
    ⟨x.1 pt, by rw [← Scheme.Hom.comp_apply, hx']; rfl⟩
  obtain ⟨_, ⟨a, rfl⟩, hpa, haU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1
    PrimeSpectrum.isBasis_basic_opens (U := j ⁻¹ᵁ f.opensRange) hp
  have hφa : φ a ≠ 0 := fun h0 ↦ hpa (by
    change φ a ∈ pt.asIdeal
    rw [h0]
    exact zero_mem _)
  have hι : Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) ≫ j) ⊆
      Set.range f := by
    rintro _ ⟨q, rfl⟩
    refine haU ?_
    rw [← Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) a]
    exact ⟨q, rfl⟩
  have hgf := IsOpenImmersion.lift_fac f _ hι
  generalize IsOpenImmersion.lift f _ hι = g at hgf
  have hg : g ≫ (X ↘ Spec (CommRingCat.of ℂ)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away a))) := by
    rw [← hf, ← Category.assoc, hgf, Category.assoc, hj, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hcont : Continuous (ofAlgHom g hg) :=
    continuous_iff_coinduced_le.2 (le_iSup_of_le _ <| le_iSup_of_le _ <| le_iSup_of_le _ <|
      le_iSup_of_le g <| le_iSup_of_le hg le_rfl)
  have key : ∀ ψ : Localization.Away a →ₐ[ℂ] ℂ, (ofAlgHom g hg ψ).1 ≫ f =
      (ofAlgHom j hj (ψ.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away a)))).1 := by
    intro ψ
    change (Spec.map (CommRingCat.ofHom (ψ : _ →+* ℂ)) ≫ g) ≫ f =
      Spec.map (CommRingCat.ofHom ((ψ.comp (IsScalarTower.toAlgHom ℂ A
        (Localization.Away a)) : A →ₐ[ℂ] ℂ) : A →+* ℂ)) ≫ j
    rw [Category.assoc, hgf, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  refine ⟨(fun ψ : Localization.Away a →ₐ[ℂ] ℂ ↦
    ψ.comp (IsScalarTower.toAlgHom ℂ A (Localization.Away a))) '' (ofAlgHom g hg ⁻¹' V), ?_,
    (isOpenEmbedding_comp_algebraMap_away A a).isOpenMap _ (hV.preimage hcont), ?_⟩
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨ofAlgHom g hg ψ, hψ, Subtype.ext (key ψ)⟩
  · obtain ⟨ψ, rfl⟩ := exists_comp_algebraMap_away_eq hφa
    refine ⟨ψ, ?_, rfl⟩
    have : ofAlgHom g hg ψ = x := Subtype.ext ((cancel_mono f).1 ((key ψ).trans hx'.symm))
    rw [Set.mem_preimage, this]
    exact hxV

/-- The complex points of an open subscheme `U` of a scheme `X` over `ℂ` are the complex points of
`X` that lie in `U`. -/
theorem ComplexPoint.mem_range_map_ι {U : X.Opens} {x : X.ComplexPoint} :
    x ∈ Set.range (ComplexPoint.map U.ι (U.ι_comp_over _)) ↔ Set.range x.1 ⊆ U := by
  constructor
  · rintro ⟨u, rfl⟩ _ ⟨pt, rfl⟩
    exact (u.1 pt).2
  · intro h
    have hU : Set.range x.1 ⊆ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
    refine ⟨⟨IsOpenImmersion.lift U.ι x.1 hU, ?_⟩, Subtype.ext (IsOpenImmersion.lift_fac _ _ hU)⟩
    rw [← U.ι_comp_over, ← Category.assoc, IsOpenImmersion.lift_fac, x.2]

/-- A complex point of `Spec A`, a homomorphism `φ : A → ℂ` of `ℂ`-algebras, lies in the basic
open set of `a ∈ A` exactly when `φ(a) ≠ 0`. -/
theorem ComplexPoint.apply_mem_basicOpen_iff {A : Type} [CommRing A] [Algebra ℂ A]
    (x : (Spec (CommRingCat.of A)).ComplexPoint) (pt : Spec (CommRingCat.of ℂ)) (a : A) :
    x.1 pt ∈ PrimeSpectrum.basicOpen a ↔ (specEquiv A).symm x a ≠ 0 := by
  have h : x.1 pt = Spec.map (Spec.preimage x.1) pt := by rw [Spec.map_preimage]
  have hpt : pt.asIdeal = ⊥ := @Ideal.eq_bot_of_prime _ _ _ pt.isPrime
  rw [h]
  change ¬ ((Spec.preimage x.1).hom a ∈ pt.asIdeal) ↔ (Spec.preimage x.1).hom a ≠ 0
  rw [hpt, Ideal.mem_bot]

/-- The Betti numbers of an open subscheme `U` of a scheme `X` over `ℂ` are those of the subspace
of `X(ℂ)` of the complex points that lie in `U`. -/
theorem bettiNumber_opens_eq (U : X.Opens) (r : ℕ) :
    (U : Scheme).bettiNumber r =
      TopCat.bettiNumber (TopCat.of {x : X.ComplexPoint // Set.range x.1 ⊆ U}) r :=
  TopCat.bettiNumber.eq_of_homeomorph
    ((ComplexPoint.isOpenEmbedding_map _ (U.ι_comp_over _)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (Set.ext fun _ ↦ ComplexPoint.mem_range_map_ι))) r

end OpenImmersion

section Values

open MvPolynomial

/-- The Betti numbers of the affine variety `Spec A`, for `A = ℂ[x₁, …, xₙ]/I` with `I` the
kernel of `π`, are the Betti numbers of the zero set of `I` in `ℂⁿ`. -/
theorem bettiNumber_spec_eq_zeroLocus {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}
    (π : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hπ : Function.Surjective π) (r : ℕ) :
    (Spec (CommRingCat.of A)).bettiNumber r = TopCat.bettiNumber
      (TopCat.of {a : Fin n → ℂ // ∀ p ∈ RingHom.ker π, eval a p = 0}) r :=
  TopCat.bettiNumber.eq_of_homeomorph (ComplexPoint.zeroLocusHomeomorph π hπ) r

/-- The space of complex points of affine `n`-space `Spec ℂ[x₁, …, xₙ]` is `ℂⁿ`. -/
noncomputable def ComplexPoint.affineSpaceHomeomorph (n : ℕ) :
    (Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))).ComplexPoint ≃ₜ (Fin n → ℂ) :=
  (zeroLocusHomeomorph (AlgHom.id ℂ _) Function.surjective_id).trans
    { toFun := Subtype.val
      invFun := fun a ↦ ⟨a, fun p hp ↦ by rw [show p = 0 from hp, map_zero]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }

/-- Affine `n`-space over `ℂ` has `β^0 = 1`. -/
theorem bettiNumber_affineSpace_zero (n : ℕ) :
    (Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))).bettiNumber 0 = 1 :=
  (TopCat.bettiNumber.eq_of_homeomorph (ComplexPoint.affineSpaceHomeomorph n) 0).trans
    (TopCat.bettiNumber.affineSpace_zero n)

/-- Affine `n`-space over `ℂ` has no Betti numbers in positive degrees. -/
theorem bettiNumber_affineSpace_succ (n r : ℕ) :
    (Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))).bettiNumber (r + 1) = 0 :=
  (TopCat.bettiNumber.eq_of_homeomorph (ComplexPoint.affineSpaceHomeomorph n) (r + 1)).trans
    (TopCat.bettiNumber.affineSpace_succ n r)

/-- The space of complex points of affine `n`-space is connected in the complex topology. -/
theorem connectedSpace_complexPoint_affineSpace (n : ℕ) :
    ConnectedSpace (Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))).ComplexPoint :=
  (ComplexPoint.affineSpaceHomeomorph n).symm.surjective.connectedSpace
    (ComplexPoint.affineSpaceHomeomorph n).symm.continuous

/-- The space of complex points of the curve `xy = 1` in the affine plane, the multiplicative
group, is the set of the pairs `(x, y)` in `ℂ²` with `xy = 1`. -/
noncomputable def ComplexPoint.hyperbolaHomeomorph :
    (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ ⧸
      Ideal.span {(X 0 * X 1 - 1 : MvPolynomial (Fin 2) ℂ)}))).ComplexPoint ≃ₜ
      {p : ℂ × ℂ // p.1 * p.2 = 1} :=
  (zeroLocusHomeomorph (Ideal.Quotient.mkₐ ℂ _) (Ideal.Quotient.mkₐ_surjective ℂ _)).trans
    (Homeomorph.finTwoArrow.subtype fun a ↦ by
      constructor
      · intro h
        have h1 := h (X 0 * X 1 - 1) (by
          rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span rfl)
        simpa [sub_eq_zero] using h1
      · intro h p hp
        rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton'] at hp
        obtain ⟨c, rfl⟩ := hp
        have h1 : a 0 * a 1 = 1 := h
        simp [h1])

/-- The curve `xy = 1` has `β^0 = 1`. -/
theorem bettiNumber_hyperbola_zero :
    (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ ⧸
      Ideal.span {(X 0 * X 1 - 1 : MvPolynomial (Fin 2) ℂ)}))).bettiNumber 0 = 1 :=
  (TopCat.bettiNumber.eq_of_homeomorph ComplexPoint.hyperbolaHomeomorph 0).trans
    TopCat.bettiNumber.hyperbola_zero

/-- The curve `xy = 1` has `β^1 = 1`: its space of complex points is a punctured line. -/
theorem bettiNumber_hyperbola_one :
    (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ ⧸
      Ideal.span {(X 0 * X 1 - 1 : MvPolynomial (Fin 2) ℂ)}))).bettiNumber 1 = 1 :=
  (TopCat.bettiNumber.eq_of_homeomorph ComplexPoint.hyperbolaHomeomorph 1).trans
    TopCat.bettiNumber.hyperbola_one

/-- The curve `xy = 1` has no Betti numbers in degrees at least `2`. -/
theorem bettiNumber_hyperbola_add_two (r : ℕ) :
    (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ ⧸
      Ideal.span {(X 0 * X 1 - 1 : MvPolynomial (Fin 2) ℂ)}))).bettiNumber (r + 2) = 0 :=
  (TopCat.bettiNumber.eq_of_homeomorph ComplexPoint.hyperbolaHomeomorph (r + 2)).trans
    (TopCat.bettiNumber.hyperbola_add_two r)

/-- The scheme `Spec ℂ` has exactly one complex point. -/
theorem nonempty_unique_complexPoint_spec :
    Nonempty (Unique (Spec (CommRingCat.of ℂ)).ComplexPoint) :=
  ⟨@Equiv.unique _ _ ⟨⟨AlgHom.id ℂ ℂ⟩, fun φ ↦ Subsingleton.elim φ _⟩
    (ComplexPoint.specEquiv ℂ).symm⟩

/-- The point `Spec ℂ` has `β^0 = 1`. -/
theorem bettiNumber_spec_complex_zero : (Spec (CommRingCat.of ℂ)).bettiNumber 0 = 1 := by
  obtain ⟨_⟩ := nonempty_unique_complexPoint_spec
  exact (TopCat.bettiNumber.eq_of_homeomorph (Homeomorph.homeomorphOfUnique _ _) 0).trans
    TopCat.bettiNumber.point_zero

/-- The point `Spec ℂ` has `β^1 = 0`. -/
theorem bettiNumber_spec_complex_one : (Spec (CommRingCat.of ℂ)).bettiNumber 1 = 0 := by
  obtain ⟨_⟩ := nonempty_unique_complexPoint_spec
  exact (TopCat.bettiNumber.eq_of_homeomorph (Homeomorph.homeomorphOfUnique _ _) 1).trans
    TopCat.bettiNumber.point_one

/-- The space of complex points of the variety `z² = 1` in the affine line is the set of the
two square roots of `1` in `ℂ`. -/
noncomputable def ComplexPoint.sqrtOneHomeomorph :
    (Spec (CommRingCat.of (MvPolynomial (Fin 1) ℂ ⧸
      Ideal.span {(X 0 ^ 2 - 1 : MvPolynomial (Fin 1) ℂ)}))).ComplexPoint ≃ₜ
      {z : ℂ // z ^ 2 = 1} :=
  (zeroLocusHomeomorph (Ideal.Quotient.mkₐ ℂ _) (Ideal.Quotient.mkₐ_surjective ℂ _)).trans
    ((Homeomorph.funUnique (Fin 1) ℂ).subtype fun a ↦ by
      constructor
      · intro h
        have h1 := h (X 0 ^ 2 - 1) (by
          rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span rfl)
        simpa [sub_eq_zero] using h1
      · intro h p hp
        rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton'] at hp
        obtain ⟨c, rfl⟩ := hp
        have h1 : a 0 ^ 2 = 1 := h
        simp [h1])

/-- The variety `z² = 1`, two points, has `β^0 = 2`. -/
theorem bettiNumber_sqrtOne_zero :
    (Spec (CommRingCat.of (MvPolynomial (Fin 1) ℂ ⧸
      Ideal.span {(X 0 ^ 2 - 1 : MvPolynomial (Fin 1) ℂ)}))).bettiNumber 0 = 2 :=
  (TopCat.bettiNumber.eq_of_homeomorph ComplexPoint.sqrtOneHomeomorph 0).trans
    TopCat.bettiNumber.sqrtOne_zero

/-- The space of complex points of the punctured affine line, the open subscheme `U` of
`Spec ℂ[x]` where `x` is invertible, is `ℂ ∖ {0}` with the topology induced from `ℂ`. -/
noncomputable def ComplexPoint.puncturedLineHomeomorph
    {U : (Spec (CommRingCat.of (MvPolynomial (Fin 1) ℂ))).Opens}
    (hU : U = PrimeSpectrum.basicOpen (X 0)) : (U : Scheme).ComplexPoint ≃ₜ {z : ℂ // z ≠ 0} :=
  (isOpenEmbedding_map _ (Scheme.Opens.ι_comp_over _ _)).isEmbedding.toHomeomorph.trans
    (((affineSpaceHomeomorph 1).trans (Homeomorph.funUnique (Fin 1) ℂ)).subtype fun x ↦ by
      rw [mem_range_map_ι, hU]
      constructor
      · intro h
        obtain ⟨pt⟩ : Nonempty (Spec (CommRingCat.of ℂ)) := inferInstance
        exact (apply_mem_basicOpen_iff x pt (X 0)).1 (h ⟨pt, rfl⟩)
      · rintro h _ ⟨pt, rfl⟩
        exact (apply_mem_basicOpen_iff x pt (X 0)).2 h)

/-- The punctured affine line over `ℂ`, the open subscheme `U` of the affine line where `x` is
invertible, has `β^0 = 1`: its space of complex points is connected in the complex topology. -/
theorem bettiNumber_puncturedLine_zero
    {U : (Spec (CommRingCat.of (MvPolynomial (Fin 1) ℂ))).Opens}
    (hU : U = PrimeSpectrum.basicOpen (X 0)) : (U : Scheme).bettiNumber 0 = 1 :=
  (TopCat.bettiNumber.eq_of_homeomorph (ComplexPoint.puncturedLineHomeomorph hU) 0).trans
    TopCat.bettiNumber.puncturedLine_zero

/-- The punctured affine line over `ℂ` has `β^1 = 1`: the complex topology on its points is that
of `ℂ ∖ {0}`, which has the homotopy type of a circle. -/
theorem bettiNumber_puncturedLine_one
    {U : (Spec (CommRingCat.of (MvPolynomial (Fin 1) ℂ))).Opens}
    (hU : U = PrimeSpectrum.basicOpen (X 0)) : (U : Scheme).bettiNumber 1 = 1 :=
  (TopCat.bettiNumber.eq_of_homeomorph (ComplexPoint.puncturedLineHomeomorph hU) 1).trans
    TopCat.bettiNumber.puncturedLine_one

/-- The punctured affine line over `ℂ` has no Betti numbers in degrees `2` and above. -/
theorem bettiNumber_puncturedLine_add_two
    {U : (Spec (CommRingCat.of (MvPolynomial (Fin 1) ℂ))).Opens}
    (hU : U = PrimeSpectrum.basicOpen (X 0)) (r : ℕ) : (U : Scheme).bettiNumber (r + 2) = 0 :=
  (TopCat.bettiNumber.eq_of_homeomorph (ComplexPoint.puncturedLineHomeomorph hU) (r + 2)).trans
    (TopCat.bettiNumber.puncturedLine_add_two r)

/-- The space of complex points of the punctured affine plane, the open subscheme of
`Spec ℂ[x, y]` where `x` or `y` does not vanish, is `ℂ² ∖ {0}`. -/
noncomputable def ComplexPoint.puncturedPlaneHomeomorph :
    ((PrimeSpectrum.basicOpen (X 0 : MvPolynomial (Fin 2) ℂ) ⊔
      PrimeSpectrum.basicOpen (X 1) :
      (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ))).Opens) : Scheme).ComplexPoint ≃ₜ
      {p : Fin 2 → ℂ // p ≠ 0} :=
  (isOpenEmbedding_map _ (Scheme.Opens.ι_comp_over _ _)).isEmbedding.toHomeomorph.trans
    ((affineSpaceHomeomorph 2).subtype fun x ↦ by
      rw [mem_range_map_ι]
      have key : ∀ (pt : Spec (CommRingCat.of ℂ)) (i : Fin 2),
          x.1 pt ∈ PrimeSpectrum.basicOpen (X i : MvPolynomial (Fin 2) ℂ) ↔
            affineSpaceHomeomorph 2 x i ≠ 0 := fun pt i ↦ apply_mem_basicOpen_iff x pt _
      constructor
      · intro h h0
        obtain ⟨pt⟩ : Nonempty (Spec (CommRingCat.of ℂ)) := inferInstance
        rcases h ⟨pt, rfl⟩ with h1 | h1
        · exact (key pt 0).1 h1 (congrFun h0 0)
        · exact (key pt 1).1 h1 (congrFun h0 1)
      · rintro h _ ⟨pt, rfl⟩
        obtain ⟨i, hi⟩ := Function.ne_iff.1 h
        fin_cases i
        · exact Or.inl ((key pt 0).2 hi)
        · exact Or.inr ((key pt 1).2 hi))

/-- The punctured affine plane over `ℂ`, a scheme that is not affine, has `β^0 = 1`. -/
theorem bettiNumber_puncturedPlane_zero :
    ((PrimeSpectrum.basicOpen (X 0 : MvPolynomial (Fin 2) ℂ) ⊔
      PrimeSpectrum.basicOpen (X 1) :
      (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ))).Opens) : Scheme).bettiNumber 0 = 1 :=
  (TopCat.bettiNumber.eq_of_homeomorph ComplexPoint.puncturedPlaneHomeomorph 0).trans
    TopCat.bettiNumber.puncturedPlane_zero

/-- The punctured affine plane over `ℂ` has `β^1 = 0`. -/
theorem bettiNumber_puncturedPlane_one :
    ((PrimeSpectrum.basicOpen (X 0 : MvPolynomial (Fin 2) ℂ) ⊔
      PrimeSpectrum.basicOpen (X 1) :
      (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ))).Opens) : Scheme).bettiNumber 1 = 0 :=
  (TopCat.bettiNumber.eq_of_homeomorph ComplexPoint.puncturedPlaneHomeomorph 1).trans
    TopCat.bettiNumber.puncturedPlane_one

/-- The punctured affine plane over `ℂ` has `β^2 = 0`. -/
theorem bettiNumber_puncturedPlane_two :
    ((PrimeSpectrum.basicOpen (X 0 : MvPolynomial (Fin 2) ℂ) ⊔
      PrimeSpectrum.basicOpen (X 1) :
      (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ))).Opens) : Scheme).bettiNumber 2 = 0 :=
  (TopCat.bettiNumber.eq_of_homeomorph ComplexPoint.puncturedPlaneHomeomorph 2).trans
    TopCat.bettiNumber.puncturedPlane_two

/-- The punctured affine plane over `ℂ` has `β^3 = 1`: its space of complex points `ℂ² ∖ {0}`
has the homotopy type of the sphere `S^3`. An affine variety of dimension `2` has `β^3 = 0`. -/
theorem bettiNumber_puncturedPlane_three :
    ((PrimeSpectrum.basicOpen (X 0 : MvPolynomial (Fin 2) ℂ) ⊔
      PrimeSpectrum.basicOpen (X 1) :
      (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ))).Opens) : Scheme).bettiNumber 3 = 1 :=
  (TopCat.bettiNumber.eq_of_homeomorph ComplexPoint.puncturedPlaneHomeomorph 3).trans
    TopCat.bettiNumber.puncturedPlane_three

/-- The punctured affine plane over `ℂ` has no Betti numbers in degrees `4` and above. -/
theorem bettiNumber_puncturedPlane_add_four (r : ℕ) :
    ((PrimeSpectrum.basicOpen (X 0 : MvPolynomial (Fin 2) ℂ) ⊔
      PrimeSpectrum.basicOpen (X 1) :
      (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ))).Opens) : Scheme).bettiNumber (r + 4) = 0 :=
  (TopCat.bettiNumber.eq_of_homeomorph ComplexPoint.puncturedPlaneHomeomorph (r + 4)).trans
    (TopCat.bettiNumber.puncturedPlane_add_four r)

end Values

end AlgebraicGeometry.Scheme
