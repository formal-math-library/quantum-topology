/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/LinearAlgebra/CliffordAlgebra/Grading.lean
  Copyright (c) 2021 Eric Wieser. Authors: Eric Wieser
-/
import Canon.Algebra.Superalgebra.SuperAlgebra
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Cardinality

/-!
# Tests for superalgebras

The tests of `Canon.Algebra.Superalgebra.SuperAlgebra`.

* Real superalgebras: the laws of the structure, an example and a family that is not a grading;
  the even part of a real superalgebra holds the real scalars, among them a square root of `2`,
  and a real superalgebra need not hold a square root of `-1`.
* The scalars as a superalgebra with everything even: the real ones are uncountable, hold a
  square root of `2` and no square root of `-1`; the rational ones hold no square root of `2`
  and the complex ones hold a square root of `-1`.
* Superalgebras over a commutative ring: the unit and the scalars are even, degrees add under
  products, every element is in exactly one way the sum of an even and an odd element, and the
  unit of a nonzero superalgebra is not odd.
* Examples: an algebra with everything even; the Clifford algebra of a quadratic form with its
  even and odd parts, in which the vectors are odd; the Clifford algebra of `-x²` on `ℝ`, in
  which the generator is odd, not even, and squares to `-1`.
* No further law holds: odd elements need neither commute nor anticommute, an odd element that is
  not zero may have square zero, and the dimension may be infinite.
* The complex numbers as a real superalgebra: a real superalgebra structure on `ℂ` with `i` odd
  is the parity grading, with the real axis even and the imaginary axis odd; the real Clifford
  superalgebra `Cliff_{-1}` is `ℂ` with this grading, the super division algebra `D(-1)` of the
  ten-fold way; its odd part is not zero and every nonzero element of it is invertible; it is
  not the real superalgebra `ℂ` with everything even, so the grading is part of the object; the
  real numbers carry only the purely even structure.
-/

namespace TenfoldWaySanity

open TenfoldWay

section RealCase

/-- The purely even grading has everything in degree `0`. -/
theorem pureEvenGrading_zero (R B : Type*) [CommRing R] [Ring B] [Algebra R B] :
    pureEvenGrading R B 0 = ⊤ :=
  if_pos rfl

/-- The purely even grading has nothing but `0` in degree `1`. -/
theorem pureEvenGrading_one (R B : Type*) [CommRing R] [Ring B] [Algebra R B] :
    pureEvenGrading R B 1 = ⊥ :=
  if_neg (by decide)

/-- In a real superalgebra the unit is even. -/
theorem one_mem_grading_zero (A : SuperAlgebra ℝ) : (1 : A.carrier) ∈ A.grading 0 :=
  SetLike.GradedOne.one_mem

/-- In a real superalgebra the product of homogeneous elements of degrees `i` and `j` has degree
`i + j`; in particular the product of two odd elements is even. -/
theorem mul_mem_grading (A : SuperAlgebra ℝ) {i j : ZMod 2} {x y : A.carrier}
    (hx : x ∈ A.grading i) (hy : y ∈ A.grading j) : x * y ∈ A.grading (i + j) :=
  SetLike.GradedMul.mul_mem hx hy

/-- A real superalgebra is the direct sum of its even and its odd part. -/
theorem isCompl_grading (A : SuperAlgebra ℝ) : IsCompl (A.grading 0) (A.grading 1) :=
  (DirectSum.Decomposition.isInternal A.grading).isCompl zero_ne_one <| by
    have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := rfl
    simpa using congr_arg ((↑) : Finset (ZMod 2) → Set (ZMod 2)) this

/-- Example: the real numbers, purely even. -/
noncomputable def realEven : SuperAlgebra ℝ where
  carrier := ℝ
  grading := pureEvenGrading ℝ ℝ

/-- In the purely even superalgebra `ℝ` everything is even and only `0` is odd. -/
theorem realEven_grading : realEven.grading 0 = ⊤ ∧ realEven.grading 1 = ⊥ :=
  ⟨pureEvenGrading_zero ℝ ℝ, pureEvenGrading_one ℝ ℝ⟩

/-- The family of subspaces of `ℝ` with everything in odd degree. -/
def pureOdd (i : ZMod 2) : Submodule ℝ ℝ :=
  if i = 1 then ⊤ else ⊥

/-- Non-example: declaring all of `ℝ` odd is not a grading of the algebra `ℝ`, since the unit
must be even. -/
theorem isEmpty_gradedAlgebra_pureOdd : IsEmpty (GradedAlgebra pureOdd) := by
  refine ⟨fun h => ?_⟩
  have h1 : (1 : ℝ) ∈ pureOdd 0 := SetLike.GradedOne.one_mem
  rw [pureOdd, if_neg (by decide), Submodule.mem_bot] at h1
  exact one_ne_zero h1

end RealCase

section SuperAlgebra

variable {𝕜 : Type} [CommRing 𝕜]

/-- The unit of a superalgebra over any commutative ring is even. -/
theorem superAlgebra_one_mem_grading_zero (A : SuperAlgebra 𝕜) : (1 : A.carrier) ∈ A.grading 0 :=
  SetLike.GradedOne.one_mem

/-- The scalars of a superalgebra are even. -/
theorem algebraMap_mem_grading_zero (A : SuperAlgebra 𝕜) (r : 𝕜) :
    algebraMap 𝕜 A.carrier r ∈ A.grading 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r SetLike.GradedOne.one_mem

/-- In a superalgebra the product of homogeneous elements of degrees `i` and `j` has degree
`i + j`. -/
theorem superAlgebra_mul_mem_grading (A : SuperAlgebra 𝕜) {i j : ZMod 2} {x y : A.carrier}
    (hx : x ∈ A.grading i) (hy : y ∈ A.grading j) : x * y ∈ A.grading (i + j) :=
  SetLike.GradedMul.mul_mem hx hy

/-- The product of two odd elements of a superalgebra is even. -/
theorem mul_mem_grading_zero_of_mem_grading_one (A : SuperAlgebra 𝕜) {x y : A.carrier}
    (hx : x ∈ A.grading 1) (hy : y ∈ A.grading 1) : x * y ∈ A.grading 0 :=
  superAlgebra_mul_mem_grading A hx hy

/-- A superalgebra is the direct sum of its even and its odd part. -/
theorem superAlgebra_isCompl_grading (A : SuperAlgebra 𝕜) :
    IsCompl (A.grading 0) (A.grading 1) :=
  (DirectSum.Decomposition.isInternal A.grading).isCompl zero_ne_one <| by
    have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := rfl
    simpa using congr_arg ((↑) : Finset (ZMod 2) → Set (ZMod 2)) this

/-- Every element of a superalgebra is, in exactly one way, the sum of an even and an odd
element. -/
theorem existsUnique_even_add_odd (A : SuperAlgebra 𝕜) (x : A.carrier) :
    ∃! p : A.carrier × A.carrier, p.1 ∈ A.grading 0 ∧ p.2 ∈ A.grading 1 ∧ p.1 + p.2 = x := by
  have hc := superAlgebra_isCompl_grading A
  have hx : x ∈ A.grading 0 ⊔ A.grading 1 := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
  refine ⟨(a, b), ⟨ha, hb, hab⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨ha', hb', hab'⟩
  have hd : a' - a = b - b' := by
    have h : a' + b' = a + b := hab'.trans hab.symm
    rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
  have hz : a' - a = 0 := by
    have h0 : a' - a ∈ A.grading 0 := Submodule.sub_mem _ ha' ha
    have h1 : a' - a ∈ A.grading 1 := hd ▸ Submodule.sub_mem _ hb hb'
    exact (Submodule.disjoint_def.1 hc.disjoint) _ h0 h1
  have hz' : b - b' = 0 := hd ▸ hz
  rw [sub_eq_zero.1 hz, ← sub_eq_zero.1 hz']

/-- The unit of a superalgebra that is not zero is not odd. -/
theorem one_notMem_grading_one (A : SuperAlgebra 𝕜) [Nontrivial A.carrier] :
    (1 : A.carrier) ∉ A.grading 1 := fun h =>
  one_ne_zero ((Submodule.disjoint_def.1 (superAlgebra_isCompl_grading A).disjoint) _
    (superAlgebra_one_mem_grading_zero A) h)

/-- Example: an algebra with everything even. -/
noncomputable def evenAlgebra (𝕜 B : Type) [CommRing 𝕜] [Ring B] [Algebra 𝕜 B] :
    SuperAlgebra 𝕜 where
  carrier := B
  grading := pureEvenGrading 𝕜 B

/-- In the algebra with everything even the even part is everything and the odd part is zero. -/
theorem evenAlgebra_grading (B : Type) [Ring B] [Algebra 𝕜 B] :
    (evenAlgebra 𝕜 B).grading 0 = ⊤ ∧ (evenAlgebra 𝕜 B).grading 1 = ⊥ :=
  ⟨pureEvenGrading_zero 𝕜 B, pureEvenGrading_one 𝕜 B⟩

/-- Example: the Clifford algebra of a quadratic form, with its even and its odd part. -/
noncomputable def clifford {M : Type} [AddCommGroup M] [Module 𝕜 M] (Q : QuadraticForm 𝕜 M) :
    SuperAlgebra 𝕜 where
  carrier := CliffordAlgebra Q
  grading := CliffordAlgebra.evenOdd Q

/-- In the Clifford superalgebra every vector is odd. -/
theorem ι_mem_clifford_grading_one {M : Type} [AddCommGroup M] [Module 𝕜 M]
    (Q : QuadraticForm 𝕜 M) (m : M) : CliffordAlgebra.ι Q m ∈ (clifford Q).grading 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one Q m

/-- In the Clifford superalgebra the square of a vector `m` is the even scalar `Q m`. -/
theorem ι_mul_ι_clifford {M : Type} [AddCommGroup M] [Module 𝕜 M] (Q : QuadraticForm 𝕜 M)
    (m : M) : (CliffordAlgebra.ι Q m * CliffordAlgebra.ι Q m : (clifford Q).carrier) =
      algebraMap 𝕜 (clifford Q).carrier (Q m) :=
  CliffordAlgebra.ι_sq_scalar Q m

/-- The Clifford superalgebra of the form `-x²` on `ℝ`, that is, `ℂ` with `i` odd: it has an odd
element of square `-1`, and this element is not even. -/
theorem exists_mem_grading_one_mul_self_eq_neg_one :
    ∃ e ∈ (clifford (-QuadraticMap.sq (R := ℝ))).grading 1,
      e * e = -1 ∧ e ∉ (clifford (-QuadraticMap.sq (R := ℝ))).grading 0 := by
  have hsq : CliffordAlgebra.ι (-QuadraticMap.sq (R := ℝ)) 1 *
      CliffordAlgebra.ι (-QuadraticMap.sq (R := ℝ)) 1 = -1 := by
    rw [CliffordAlgebra.ι_sq_scalar]
    simp
  refine ⟨CliffordAlgebra.ι _ 1, ι_mem_clifford_grading_one _ 1, hsq, fun h0 => ?_⟩
  have hz : CliffordAlgebra.ι (-QuadraticMap.sq (R := ℝ)) 1 = 0 :=
    (Submodule.disjoint_def.1 (superAlgebra_isCompl_grading
      (clifford (-QuadraticMap.sq (R := ℝ)))).disjoint) _ h0 (ι_mem_clifford_grading_one _ 1)
  rw [hz, mul_zero] at hsq
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hne : (1 : CliffordAlgebra (-QuadraticMap.sq (R := ℝ))) ≠ 0 := one_ne_zero
  exact hne (neg_eq_zero.1 hsq.symm)

/-- The even part of a real superalgebra holds a square root of `2`: the real scalar `√2`.  So
the scalars of a real superalgebra are the real numbers, not the rational ones. -/
theorem exists_mem_grading_zero_mul_self_eq_two (A : SuperAlgebra ℝ) :
    ∃ y ∈ A.grading 0, y * y = 2 := by
  refine ⟨algebraMap ℝ A.carrier (√2), algebraMap_mem_grading_zero A _, ?_⟩
  rw [← map_mul, Real.mul_self_sqrt (by norm_num), map_ofNat]

/-- A real superalgebra need not hold a square root of `-1`: in the real numbers with everything
even no element has square `-1`. So the scalars of a real superalgebra are the real numbers and
not the complex ones, whose scalar `i` would be such a root in every superalgebra. -/
theorem exists_forall_mul_self_ne_neg_one :
    ∃ A : SuperAlgebra ℝ, ∀ x : A.carrier, x * x ≠ -1 := by
  have key : ∀ y : ℝ, y * y ≠ -1 := fun y h => by nlinarith [mul_self_nonneg y]
  exact ⟨realEven, fun x => key x⟩

/-- Two odd elements need neither commute nor anticommute: in the quaternions, the Clifford
algebra of a plane, `i` and `i + j` are odd, and their product is neither the product in the other
order nor its negative. -/
theorem exists_mem_grading_one_mul_ne :
    ∃ A : SuperAlgebra ℝ, ∃ e ∈ A.grading 1, ∃ f ∈ A.grading 1,
      e * f ≠ f * e ∧ e * f ≠ -(f * e) := by
  let Q := CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1)
  let q := CliffordAlgebraQuaternion.toQuaternion (c₁ := (-1 : ℝ)) (c₂ := -1)
  have hq : ∀ a b c d : ℝ, q (CliffordAlgebra.ι Q (a, b) * CliffordAlgebra.ι Q (c, d)) =
      ⟨-(a * c) + -(b * d), 0, 0, a * d - b * c⟩ := fun a b c d => by
    rw [map_mul, CliffordAlgebraQuaternion.toQuaternion_ι,
      CliffordAlgebraQuaternion.toQuaternion_ι]
    ext <;> simp
  refine ⟨clifford Q, CliffordAlgebra.ι Q (1, 0), ι_mem_clifford_grading_one Q _,
    CliffordAlgebra.ι Q (1, 1), ι_mem_clifford_grading_one Q _, fun h => ?_, fun h => ?_⟩
  · have h' := (hq 1 0 1 1).symm.trans ((congrArg q h).trans (hq 1 1 1 0))
    have := congrArg QuaternionAlgebra.imK h'
    norm_num at this
  · have h' := (hq 1 0 1 1).symm.trans ((congrArg q h).trans
      ((map_neg q _).trans (congrArg Neg.neg (hq 1 1 1 0))))
    have := congrArg QuaternionAlgebra.re h'
    norm_num at this

/-- An odd element that is not zero may have square zero. -/
theorem exists_mem_grading_one_ne_zero_mul_self_eq_zero :
    ∃ A : SuperAlgebra ℝ, ∃ e ∈ A.grading 1, e ≠ 0 ∧ e * e = 0 := by
  have h0 : (CliffordAlgebra.ι (0 : QuadraticForm ℝ ℝ) 1) ≠ 0 := fun h => by
    have h' := congrArg CliffordAlgebraDualNumber.equiv h
    rw [CliffordAlgebraDualNumber.equiv_ι, map_zero] at h'
    simpa using congrArg TrivSqZeroExt.snd h'
  refine ⟨clifford (0 : QuadraticForm ℝ ℝ), CliffordAlgebra.ι _ 1, ι_mem_clifford_grading_one _ _,
    h0, (ι_mul_ι_clifford _ _).trans (map_zero _)⟩

/-- A superalgebra may have infinite dimension. -/
theorem exists_not_finite : ∃ A : SuperAlgebra ℝ, ¬ Module.Finite ℝ A.carrier :=
  ⟨evenAlgebra ℝ (Polynomial ℝ), Polynomial.not_finite⟩

end SuperAlgebra

section Scalars

/-- Example: the scalars as a superalgebra over themselves, with everything even. -/
noncomputable abbrev scalarAlgebra (𝕜 : Type) [CommRing 𝕜] : SuperAlgebra 𝕜 where
  carrier := 𝕜
  grading := pureEvenGrading 𝕜 𝕜

/-- The scalars of the real superalgebras, as a real superalgebra with everything even. -/
noncomputable abbrev realScalars : SuperAlgebra ℝ :=
  scalarAlgebra _

/-- The scalars of the real superalgebras are uncountable. -/
theorem uncountable_realScalars : Uncountable realScalars.carrier :=
  inferInstanceAs (Uncountable ℝ)

/-- The scalars of the real superalgebras hold an even square root of `2`. -/
theorem exists_mem_grading_zero_realScalars_mul_self_eq_two :
    ∃ y ∈ realScalars.grading 0, y * y = 2 :=
  exists_mem_grading_zero_mul_self_eq_two realScalars

/-- No scalar of the real superalgebras has square `-1`. -/
theorem forall_realScalars_mul_self_ne_neg_one : ∀ y : realScalars.carrier, y * y ≠ -1 := by
  have key : ∀ y : ℝ, y * y ≠ -1 := fun y h => by nlinarith [mul_self_nonneg y]
  exact key

/-- Over the rational numbers the scalars hold no square root of `2`. -/
theorem not_exists_mem_grading_zero_rat_mul_self_eq_two :
    ¬ ∃ y ∈ (scalarAlgebra ℚ).grading 0, y * y = 2 := by
  rintro ⟨y, -, hy⟩
  obtain ⟨q, hq⟩ : ∃ q : ℚ, q * q = 2 := ⟨y, hy⟩
  have h2 : ((|q| : ℚ) : ℝ) = √2 := by
    rw [← Real.sqrt_mul_self (Rat.cast_nonneg.2 (abs_nonneg q)), ← Rat.cast_mul, abs_mul_abs_self,
      hq]
    norm_num
  exact irrational_sqrt_two ⟨|q|, h2⟩

/-- Over the complex numbers the scalar `i` has square `-1`. -/
theorem not_forall_complex_mul_self_ne_neg_one :
    ¬ ∀ y : (scalarAlgebra ℂ).carrier, y * y ≠ -1 :=
  fun h => h Complex.I Complex.I_mul_I

end Scalars

section Complex

/-- A real superalgebra structure on the complex numbers in which `i` is odd is the parity
grading. Let `A` be a real superalgebra with an isomorphism `φ` of real algebras onto `ℂ` that
carries an odd element to `i`. Then the even part of `A` corresponds to the real axis and the odd
part to the imaginary axis. -/
theorem grading_of_algEquiv_complex (A : SuperAlgebra ℝ) (φ : A.carrier ≃ₐ[ℝ] ℂ)
    {e : A.carrier} (he : e ∈ A.grading 1) (hφ : φ e = Complex.I) :
    (∀ x, x ∈ A.grading 0 ↔ (φ x).im = 0) ∧ ∀ x, x ∈ A.grading 1 ↔ (φ x).re = 0 := by
  have hdec : ∀ x : A.carrier, x = algebraMap ℝ A.carrier (φ x).re + (φ x).im • e := by
    intro x
    apply φ.injective
    rw [map_add, AlgEquiv.commutes, map_smul, hφ]
    exact Complex.ext (by simp) (by simp)
  have hc := superAlgebra_isCompl_grading A
  have h0 : ∀ r : ℝ, algebraMap ℝ A.carrier r ∈ A.grading 0 := algebraMap_mem_grading_zero A
  have h1 : ∀ r : ℝ, r • e ∈ A.grading 1 := fun r => Submodule.smul_mem _ r he
  have hI : ∀ r : ℝ, r • e = 0 → r = 0 := by
    intro r hr
    have h := congrArg φ hr
    rw [map_smul, hφ, map_zero] at h
    simpa using congrArg Complex.im h
  have hR : ∀ r : ℝ, algebraMap ℝ A.carrier r = 0 → r = 0 := by
    intro r hr
    have h := congrArg φ hr
    rw [AlgEquiv.commutes, map_zero] at h
    simpa using congrArg Complex.re h
  refine ⟨fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · refine hI _ ((Submodule.disjoint_def.1 hc.disjoint) _ ?_ (h1 _))
    have h : (φ x).im • e = x - algebraMap ℝ A.carrier (φ x).re := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact (hdec x).symm
    rw [h]
    exact Submodule.sub_mem _ hx (h0 _)
  · rw [hdec x, hx, zero_smul, add_zero]
    exact h0 _
  · refine hR _ ((Submodule.disjoint_def.1 hc.disjoint) _ (h0 _) ?_)
    have h : algebraMap ℝ A.carrier (φ x).re = x - (φ x).im • e := by
      rw [eq_sub_iff_add_eq]
      exact (hdec x).symm
    rw [h]
    exact Submodule.sub_mem _ hx (h1 _)
  · rw [hdec x, hx, map_zero, zero_add]
    exact h1 _

/-- Example: the real Clifford superalgebra `Cliff_{-1}` on one odd generator of square `-1`, the
Clifford algebra of the form `-x²` on `ℝ` with its even and its odd part. -/
noncomputable def cliffNegOne : SuperAlgebra ℝ :=
  clifford CliffordAlgebraComplex.Q

/-- The real superalgebra `Cliff_{-1}` is `ℂ` with its parity grading: an isomorphism of real
algebras onto `ℂ` carries the odd generator, whose square is `-1`, to `i`, the even part onto the
real axis and the odd part onto the imaginary axis. -/
theorem exists_algEquiv_complex_cliffNegOne :
    ∃ φ : cliffNegOne.carrier ≃ₐ[ℝ] ℂ,
      (∃ e ∈ cliffNegOne.grading 1, e * e = -1 ∧ φ e = Complex.I) ∧
      (∀ x, x ∈ cliffNegOne.grading 0 ↔ (φ x).im = 0) ∧
      ∀ x, x ∈ cliffNegOne.grading 1 ↔ (φ x).re = 0 := by
  have he : CliffordAlgebra.ι CliffordAlgebraComplex.Q 1 ∈ cliffNegOne.grading 1 :=
    ι_mem_clifford_grading_one _ 1
  have hsq : CliffordAlgebra.ι CliffordAlgebraComplex.Q 1 *
      CliffordAlgebra.ι CliffordAlgebraComplex.Q 1 = -1 := by
    rw [CliffordAlgebra.ι_sq_scalar, CliffordAlgebraComplex.Q_apply]
    simp
  have hI : CliffordAlgebraComplex.equiv (CliffordAlgebra.ι CliffordAlgebraComplex.Q 1) =
      Complex.I := by
    have h : ∀ x : CliffordAlgebra CliffordAlgebraComplex.Q,
        CliffordAlgebraComplex.equiv x = CliffordAlgebraComplex.toComplex x := fun _ => rfl
    rw [h, CliffordAlgebraComplex.toComplex_ι, one_smul]
  exact ⟨CliffordAlgebraComplex.equiv, ⟨_, he, hsq, hI⟩,
    grading_of_algEquiv_complex cliffNegOne CliffordAlgebraComplex.equiv he hI⟩

/-- The odd part of `Cliff_{-1}` is not zero. -/
theorem cliffNegOne_grading_one_ne_bot : cliffNegOne.grading 1 ≠ ⊥ := by
  obtain ⟨φ, ⟨e, he, -, hI⟩, -⟩ := exists_algEquiv_complex_cliffNegOne
  intro h
  rw [h, Submodule.mem_bot] at he
  rw [he, map_zero] at hI
  exact Complex.I_ne_zero hI.symm

/-- `Cliff_{-1}` is a super division algebra: every element that is not zero, in particular
every even and every odd one, is invertible. -/
theorem isUnit_of_ne_zero_cliffNegOne {x : cliffNegOne.carrier} (hx : x ≠ 0) : IsUnit x := by
  obtain ⟨φ, -⟩ := exists_algEquiv_complex_cliffNegOne
  exact (isUnit_map_iff φ x).1 (isUnit_iff_ne_zero.2 fun h => hx (by simpa using h))

/-- The grading is part of a real superalgebra. The complex numbers with everything even are a
real superalgebra on the real algebra `ℂ` as well, but it is not `Cliff_{-1}`: no isomorphism of
real algebras from `Cliff_{-1}` onto it carries odd elements to odd elements. -/
theorem not_exists_algEquiv_evenAlgebra_complex :
    ¬ ∃ φ : cliffNegOne.carrier ≃ₐ[ℝ] (evenAlgebra ℝ ℂ : SuperAlgebra ℝ).carrier,
      ∀ x ∈ cliffNegOne.grading 1, φ x ∈ (evenAlgebra ℝ ℂ).grading 1 := by
  rintro ⟨φ, hφ⟩
  obtain ⟨-, ⟨e, he, hee, -⟩, -⟩ := exists_algEquiv_complex_cliffNegOne
  have h0 : φ e = 0 := by
    have := hφ e he
    rwa [(evenAlgebra_grading (𝕜 := ℝ) ℂ).2, Submodule.mem_bot] at this
  have h1 : φ (e * e) = 0 := by rw [map_mul, h0, mul_zero]
  rw [hee, map_neg, map_one] at h1
  exact absurd (show (-1 : ℂ) = 0 from h1) (by norm_num)

/-- The real numbers carry only one structure of a real superalgebra, the purely even one: in a
real superalgebra whose algebra is isomorphic to `ℝ` the odd part is zero. So the odd generator
of `Cliff_{-1}` needs the second dimension of `ℂ`. -/
theorem grading_one_eq_bot_of_algEquiv_real (A : SuperAlgebra ℝ) (φ : A.carrier ≃ₐ[ℝ] ℝ) :
    A.grading 1 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hx0 : x ∈ A.grading 0 := by
    have h : x = algebraMap ℝ A.carrier (φ x) := by
      apply φ.injective
      rw [AlgEquiv.commutes]
      rfl
    rw [h]
    exact algebraMap_mem_grading_zero A _
  exact (Submodule.disjoint_def.1 (superAlgebra_isCompl_grading A).disjoint) _ hx0 hx

end Complex

end TenfoldWaySanity
