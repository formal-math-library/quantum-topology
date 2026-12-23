/-
Tests for the vanishing of the Casson–Gordon invariant `τ`.
-/
import Canon.Knot.CassonGordonTau
import Canon.GroupTheory.Metabolizer
import Canon.Knot.CassonGordonSignature.Sanity
import Canon.Lemmas.CassonGordon.SliceExterior.VanishingSignature
import Canon.Lemmas.CassonGordon.Uniqueness.Main
import Canon.Lemmas.FurtherTheory.CassonGordonTau.Discriminant
import Canon.Lemmas.FurtherTheory.CassonGordonTau.Independence
import Canon.Lemmas.FurtherTheory.CassonGordonTau.LinkingCharacter
import Canon.Lemmas.FurtherTheory.CassonGordonTau.TrefoilTriple.Surgery
import Canon.Lemmas.BranchedCover.UnknotSmoothCover
import Canon.Lemmas.Knot.CharacterPair
import Canon.Lemmas.Knot.MetabolicSignature
import Canon.Lemmas.Knot.SphereSqSurgery
import Canon.Lemmas.Knot.UnknotBoundingPair
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for `τ = 0`

The invariant of the great circle with the zero character is zero.  The forms `⟨1⟩ - ⟨1⟩` and the
hyperbolic plane are metabolic, and so is every multiple of the first; `⟨1⟩` and the positive
multiples of `⟨1⟩ + ⟨1⟩` are not.  A character of order zero, or a
covering that misses the knot, has no vanishing invariant.  If the invariant is zero then all
the signature invariants are zero, for a cover of prime power order whatever bounding pair they
are computed from.  So the double cover of the trefoil has a character of order three whose
invariant is not zero, while the triple cover of the trefoil has a nonzero character of order two
whose invariant is zero.

* The choices are harmless: each single bounding pair, with any matrix, any signature and any
  number of copies, decides whether the invariant is zero; two pairs always decide alike; zero
  invariant is the vanishing of all signature invariants; reading the values of the character at a
  larger order changes nothing.
* A pair which is a root cover of a homology circle, as for a slice disc exterior, gives zero.
* The linking characters `χ_x`: linking with a class killed by `s` is one character into `ℤ/s`;
  a nonsingular pairing gives every character; one coming from a class of a metabolizer kills it,
  so has invariant zero once the signatures of such characters vanish.
* Discriminants: zero invariant makes `(-1) ^ d det` of every difference a norm.  The form
  `t + c + t⁻¹` minus `⟨1⟩` is metabolic for `c > 2`, and no multiple of it is for `c < 2`.
-/

namespace Knot.CassonGordonTauSanity

open scoped Manifold ContDiff LaurentPolynomial
open CategoryTheory AlgebraicTopology Metric HasZeroCassonGordonTau LaurentPolynomial
open SphereSquareCover

noncomputable section

/-- The value of a Laurent polynomial at a point of the unit circle. -/
def circleValue (u : Circle) : ℂ[T;T⁻¹] →+* ℂ :=
  eval₂ (RingHom.id ℂ) (Circle.toUnits u)

theorem circleValue_C_mul_T (u : Circle) (c : ℂ) (k : ℤ) :
    circleValue u (C c * T k) = c * (u : ℂ) ^ k := by
  rw [circleValue, eval₂_C_mul_T, RingHom.id_apply, Units.val_zpow_eq_zpow_val]
  rfl

/-- On the circle the involution is complex conjugation. -/
theorem circleValue_conjugate (u : Circle) (f : ℂ[T;T⁻¹]) :
    circleValue u (IsTwistedIntersectionMatrix.conjugate f) = starRingEnd ℂ (circleValue u f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, ← hp, ← hq, ← map_add]
    simp [IsTwistedIntersectionMatrix.conjugate]
  | C_mul_T n a =>
    rw [circleValue_C_mul_T, ← single_eq_C_mul_T, IsTwistedIntersectionMatrix.conjugate,
      AddMonoidAlgebra.mapRingHom_single, single_eq_C_mul_T, map_mul, invert_C, invert_T,
      circleValue_C_mul_T, map_mul, map_zpow₀, zpow_neg, ← inv_zpow, ← Circle.coe_inv,
      Circle.coe_inv_eq_conj]

/-- A Laurent polynomial that vanishes on the circle is zero. -/
theorem eq_zero_of_circleValue (f : ℂ[T;T⁻¹]) (h : ∀ u, circleValue u f = 0) : f = 0 := by
  obtain ⟨n, p, hp⟩ := exists_T_pow f
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (Set.Infinite.mono ?_
      ((Set.Ioo_infinite (zero_lt_one' ℝ)).image (f := fun t => (Circle.exp t : ℂ)) ?_))
    swap
    · intro a ha b hb hab
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.ext hab)
      have hk0 : k = 0 := by
        by_contra hk0
        have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have h2 : |a - b| = |(k : ℝ)| * (2 * Real.pi) := by
          rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos]
        have h3 : |a - b| < 1 := abs_sub_lt_iff.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
        nlinarith [Real.two_le_pi]
      simp [hk, hk0]
    rintro _ ⟨t, -, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : Circle, u = Circle.exp t := ⟨_, rfl⟩
    show Polynomial.IsRoot p (Circle.exp t : ℂ)
    rw [← hu]
    have h1 := congrArg (circleValue u) hp
    rw [map_mul, h u, zero_mul, circleValue, eval₂_toLaurent] at h1
    exact h1
  rw [hp0, map_zero] at hp
  exact (IsUnit.mul_left_eq_zero (isUnit_T (n : ℤ))).1 hp.symm

/-- The hyperbolic plane is metabolic. -/
theorem isMetabolicForm_hyperbolic : IsMetabolicForm (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ[T;T⁻¹]) := by
  refine ⟨by simp [Matrix.det_fin_two], 1, fun _ => ![1, 0], by simp, ?_, fun i j => ?_⟩
  · exact linearIndependent_unique_iff.2 fun h => by simpa using congrFun h 0
  · simp [hermitianValue, Fin.sum_univ_two, IsTwistedIntersectionMatrix.conjugate]

/-- The form `⟨1⟩` minus a form of signature one is metabolic. -/
theorem isMetabolicForm_difference_cancel :
    IsMetabolicForm (differenceMatrix (!![1] : Matrix (Fin 1) (Fin 1) ℂ[T;T⁻¹]) 1 1) := by
  have hd : differenceMatrix (!![1] : Matrix (Fin 1) (Fin 1) ℂ[T;T⁻¹]) 1 1 =
      Matrix.diagonal fun x => Sum.elim (fun _ => 1) (fun _ => -1) x.2 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rcases b with b | b <;> rcases d with d | d
    · obtain rfl : b = d := Subsingleton.elim _ _
      simp [differenceMatrix, Matrix.diagonal, Fin.eq_zero]
    · simp [differenceMatrix, Matrix.diagonal]
    · simp [differenceMatrix, Matrix.diagonal]
    · obtain rfl : b = d := Fin.ext (by
        have := b.2; have := d.2; simp only [Int.natAbs_one] at *; omega)
      simp [differenceMatrix, Matrix.diagonal, Fin.eq_zero]
  have hne : ∀ x : Fin 1 × (Fin 1 ⊕ Fin (Int.natAbs 1)),
      Sum.elim (fun _ => (1 : ℂ[T;T⁻¹])) (fun _ => -1) x.2 ≠ 0 := by
    rintro ⟨a, b | b⟩ <;> simp
  refine ⟨by rw [hd, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun x _ => hne x,
    1, fun _ _ => 1, by simp, ?_, fun i j => ?_⟩
  · exact linearIndependent_unique_iff.2 fun h => by simpa using congrFun h (0, .inl 0)
  · simp [hd, hermitianValue, Matrix.diagonal, Fintype.sum_prod_type,
      IsTwistedIntersectionMatrix.conjugate]

/-- The form `⟨1⟩`, of odd rank, is not metabolic. -/
theorem not_isMetabolicForm_one :
    ¬ IsMetabolicForm (!![1] : Matrix (Fin 1) (Fin 1) ℂ[T;T⁻¹]) := by
  rintro ⟨-, d, v, hd, -⟩
  simp at hd

/-- The positive form `⟨1⟩ + ⟨1⟩` is not metabolic. -/
theorem not_isMetabolicForm_definite : ¬ IsMetabolicForm (1 : Matrix (Fin 2) (Fin 2) ℂ[T;T⁻¹]) := by
  rintro ⟨-, d, v, hd, hv, h⟩
  obtain rfl : d = 1 := by simpa using hd
  refine hv.ne_zero 0 (funext fun i => eq_zero_of_circleValue _ fun u => ?_)
  have h1 := congrArg (circleValue u) (h 0 0)
  simp only [hermitianValue, Fin.sum_univ_two, Matrix.one_apply_eq, ne_eq, zero_ne_one,
    one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, mul_one, mul_zero, zero_mul, add_zero,
    zero_add, map_add, map_mul, map_zero, circleValue_conjugate, Complex.mul_conj] at h1
  rw [← Complex.ofReal_add, Complex.ofReal_eq_zero, add_eq_zero_iff_of_nonneg
    (Complex.normSq_nonneg _) (Complex.normSq_nonneg _), Complex.normSq_eq_zero,
    Complex.normSq_eq_zero] at h1
  fin_cases i
  exacts [h1.1, h1.2]

/-- Copies of a diagonal difference form. -/
theorem differenceMatrix_one {s : ℤ} (hs : s.natAbs = 1) (N : ℕ) :
    differenceMatrix (!![1] : Matrix (Fin 1) (Fin 1) ℂ[T;T⁻¹]) s N =
      Matrix.diagonal fun x => Sum.elim (fun _ => 1) (fun _ => -(s.sign : ℂ[T;T⁻¹])) x.2 := by
  have : Subsingleton (Fin s.natAbs) := by rw [hs]; infer_instance
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases hac : a = c
  · subst hac
    rcases b with b | b <;> rcases d with d | d
    · obtain rfl : b = d := Subsingleton.elim _ _
      simp [differenceMatrix, Matrix.diagonal, Fin.eq_zero]
    · simp [differenceMatrix, Matrix.diagonal]
    · simp [differenceMatrix, Matrix.diagonal]
    · obtain rfl : b = d := Subsingleton.elim _ _
      simp [differenceMatrix, Matrix.diagonal]
  · simp [differenceMatrix, Matrix.diagonal, hac]

/-- Every multiple of `⟨1⟩ - ⟨1⟩` is metabolic, each copy with its own null vector. -/
theorem isMetabolicForm_difference_copies (N : ℕ) :
    IsMetabolicForm (differenceMatrix (!![1] : Matrix (Fin 1) (Fin 1) ℂ[T;T⁻¹]) 1 N) := by
  rw [differenceMatrix_one rfl]
  refine ⟨by rw [Matrix.det_diagonal]
             exact Finset.prod_ne_zero_iff.2 fun x _ => by rcases x.2 with b | b <;> simp,
    N, fun a x => if x.1 = a then 1 else 0, by simp [two_mul, mul_two], ?_, fun i j => ?_⟩
  · refine Fintype.linearIndependent_iff.2 fun c hc a => ?_
    simpa [Finset.sum_apply] using congrFun hc (a, .inl 0)
  · simp only [hermitianValue, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Fintype.sum_prod_type, Fintype.sum_sum_type]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hai : a = i
    · subst hai
      by_cases hij : a = j <;> simp [hij, IsTwistedIntersectionMatrix.conjugate]
    · simp [hai]

/-- No positive multiple of `⟨1⟩ + ⟨1⟩`, the difference of `⟨1⟩` and a form of signature `-1`,
is metabolic: a difference with that form is not zero after rationalisation either. -/
theorem not_isMetabolicForm_difference_copies {N : ℕ} (hN : 0 < N) :
    ¬ IsMetabolicForm (differenceMatrix (!![1] : Matrix (Fin 1) (Fin 1) ℂ[T;T⁻¹]) (-1) N) := by
  have hd : differenceMatrix (!![1] : Matrix (Fin 1) (Fin 1) ℂ[T;T⁻¹]) (-1) N = 1 := by
    rw [differenceMatrix_one rfl, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun x => ?_)
    rcases x.2 with b | b <;> simp
  rw [hd]
  rintro ⟨-, d, v, hcard, hv, h⟩
  have hd0 : 0 < d := by simp at hcard; omega
  refine hv.ne_zero ⟨0, hd0⟩ (funext fun x => eq_zero_of_circleValue _ fun u => ?_)
  have h1 := congrArg (circleValue u) (h ⟨0, hd0⟩ ⟨0, hd0⟩)
  simp only [hermitianValue, map_sum, map_zero, Matrix.one_apply, mul_ite, ite_mul, mul_one,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_mul,
    circleValue_conjugate, Complex.mul_conj, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h1
  exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun y _ => Complex.normSq_nonneg _).1 h1 x (Finset.mem_univ _))

/-- With no copy at all every form would be metabolic, so a positive number of copies is asked. -/
theorem isMetabolicForm_zero_copies {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) (s : ℤ) :
    IsMetabolicForm (differenceMatrix A s 0) :=
  ⟨by rw [Matrix.det_isEmpty]; exact one_ne_zero, 0, Fin.elim0, by simp,
    linearIndependent_empty_type, fun i => i.elim0⟩

/-- The invariant of the double cover branched along the great circle with the zero character is
zero. -/
theorem exists_hasZeroCassonGordonTau_greatCircle :
    HasZeroCassonGordonTau SphereTube.greatCircle (Manifold.sphereOrientation 3)
      BranchedCover.sphereSq
      (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →+ ZMod 2) := by
  obtain ⟨oN, z, hc, h, -⟩ := IsCassonGordonBoundingPair.exists_pair_double_cover
  obtain ⟨-, -, -, -, -, N, _, _, _, oN', f, μ, d, g, zN, b, -, -, -, -, -, hz, -⟩ := id h
  have : IsEmpty (Fin 1 × (Fin 0 ⊕ Fin (Int.natAbs 0))) :=
    ⟨fun x => x.2.elim Fin.elim0 fun i => Fin.elim0 (by simpa using i)⟩
  refine ⟨⟨2, Nat.prime_two.isPrimePow, hc⟩, Nat.prime_two.isPrimePow, _, inferInstance,
    inferInstance, inferInstance, _, 2, z,
    UnknotSurgery.cylinderCochain 2, 0, 0, 0, 1, h,
    ⟨inferInstance, inferInstance, hz,
      UnknotSurgery.isTwistedIntersectionMatrix_empty two_pos z⟩,
    UnknotSurgery.isSignature_zero hz, one_pos, by rw [Matrix.det_isEmpty]; exact one_ne_zero,
    0, fun i => i.elim0, by simp, linearIndependent_empty_type, fun i => i.elim0⟩

open UnknotSurgery in
/-- For every prime power `m` the zero character into `ℤ/m` of the double cover branched along the
great circle has invariant zero. -/
theorem exists_hasZero_greatCircle_prime_pow {m : ℕ} (hm : IsPrimePow m) :
    HasZeroCassonGordonTau SphereTube.greatCircle (Manifold.sphereOrientation 3)
      BranchedCover.sphereSq
      (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →+ ZMod m) := by
  have hc := isSmoothCyclicBranchedCover_greatCircle_sphereSq
  obtain ⟨oN, hN⟩ := exists_isLiftMeridian_sphereSq hc
  obtain ⟨g, zN, z, hinj, hran, hsm, hz, hzN, hdz, hg⟩ :=
    exists_cylinder_copies (closed oN) turnOver
      (preserves_neg_turnOver oN)
  have hang : ∀ j, cylinderAngle.comp (g j) = angle :=
    fun j => ContinuousMap.ext fun x => (hg j x).elim (fun h => congrArg angle h)
      fun h => (congrArg angle h).trans (angle_turnOver x)
  have : IsEmpty (Fin 1 × (Fin 0 ⊕ Fin (Int.natAbs 0))) :=
    ⟨fun x => x.2.elim Fin.elim0 fun i => Fin.elim0 (by simpa using i)⟩
  refine ⟨⟨2, Nat.prime_two.isPrimePow, hc⟩, hm, _, inferInstance, inferInstance, inferInstance,
    (BordismB.cylinder (closed oN)).orientation, 2, z,
    cylinderCochain m, 0, 0, 0, 1,
    ⟨hm.pos, two_pos, inferInstance, inferInstance, cylinderCochain_mem m,
      Carrier, inferInstance, inferInstance, inferInstance, oN,
      inclusion.comp sphereSqSame, _,
      windingNumber angle, g, zN, 0, hN,
      windingNumber_angle_meridian, hinj, hran, hsm, hz, hzN, zero_mem _,
      by rw [hdz, map_zero, add_zero], fun j c hc => ?_⟩,
    ⟨inferInstance, inferInstance, hz, isTwistedIntersectionMatrix_empty hm.pos z⟩,
    isSignature_zero hz, one_pos, by rw [Matrix.det_isEmpty]; exact one_ne_zero,
    0, fun i => i.elim0, by simp, linearIndependent_empty_type, fun i => i.elim0⟩
  have ha : (cylinderCochain m : singularCochain (Cylinder oN)
      (ZMod m × ℤ) 1) = pairCochain (0 : ℤ →+ ZMod m × ℤ)
        (AddMonoidHom.inr (ZMod m) ℤ) cylinderAngle
        cylinderAngle := funext fun σ => by
    change ((0 : ZMod m), _) = _ + AddMonoidHom.inr (ZMod m) ℤ _
    simp only [AddMonoidHom.zero_apply, zero_add, AddMonoidHom.inr_apply]
    rfl
  rw [ha, linearCombination_pairCochain _ _ _ _ _ hc,
    ← ContinuousMap.comp_assoc, hang, windingNumber_chainImage _ _ hc]
  simp

/-- The identity of the sphere is the cover of degree one branched along the great circle, which is
not of prime power degree: it has no invariant. -/
theorem not_hasZero_degree_one (o : Manifold.Orientation (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) {m : ℕ}
    (χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →+ ZMod m) :
    ¬ HasZeroCassonGordonTau SphereTube.greatCircle o id χ := by
  rintro ⟨⟨q, hq, hc⟩, -⟩
  have hx : id (crossing 0) ∈ SphereTube.greatCircle.carrier := by
    rw [carrier_sphereTubeGreatCircle]
    exact crossing_zero_mem
  obtain rfl : q = 1 :=
    (hasBranchingIndex_of_isSmoothCyclicBranchedCover hc hx).2.unique
      (hasBranchingIndex_of_isSmoothCyclicBranchedCover
        isSmoothCyclicBranchedCover_one_id hx).2
  exact not_isPrimePow_one hq

/-- The order of a character with an invariant is a prime power, so six is none. -/
theorem not_hasZero_order_six {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod 6) : ¬ HasZeroCassonGordonTau K o p χ := fun h => by
  obtain ⟨q, -, hu⟩ := isPrimePow_iff_unique_prime_dvd.1 h.2.1
  have h2 := hu 2 ⟨Nat.prime_two, by norm_num⟩
  have h3 := hu 3 ⟨Nat.prime_three, by norm_num⟩
  omega

/-- There is no vanishing invariant for a character of order zero. -/
theorem order_pos {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {m : ℕ}
    {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m} (h : HasZeroCassonGordonTau K o p χ) : 0 < m := by
  obtain ⟨-, -, W, _, _, _, oW, r, z, a, k, A, s, N, hW, -⟩ := h
  exact (IsCassonGordonBoundingPair.pos_order_and_copies hW).1

/-- A covering that misses the knot has no vanishing invariant. -/
theorem not_hasZero_of_preimage_empty {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {m : ℕ}
    {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m} (hp : p ⁻¹' K.carrier = ∅) :
    ¬ HasZeroCassonGordonTau K o p χ := by
  rintro ⟨-, -, W, _, _, _, oW, r, z, a, k, A, s, N,
    ⟨-, -, -, -, -, P, _, _, _, oN, f, μ, d, g, zN, b, ⟨-, ν, ψ, γ, ⟨-, hcore, -⟩, -⟩, -⟩, -⟩
  have : ν (Circle.exp 0, 0) ∈ p ⁻¹' K.carrier := by
    rw [Set.mem_preimage, hcore]
    exact Set.mem_iUnion.2 ⟨0, 0, rfl⟩
  simp [hp] at this

/-- For a cyclic branched cover of prime power order the vanishing of `τ`, though read from one
bounding pair, makes every signature invariant zero, from whatever bounding pair. -/
theorem signature_eq_zero_of_hasZero {m : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m}
    (h : HasZeroCassonGordonTau K o p χ) {ζ : Circle} {σ : ℚ}
    (hσ : IsCassonGordonSignature K o p χ ζ σ) : σ = 0 :=
  let ⟨_, hn, hc⟩ := h.1
  hσ.unique hn hc (isCassonGordonSignature_zero h ζ)

/-- A nonzero signature invariant of a cover of prime power order shows `τ(K, χ) ≠ 0`. -/
theorem not_hasZero_of_signature_ne_zero {m : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m}
    {ζ : Circle} {σ : ℚ} (hσ : IsCassonGordonSignature K o p χ ζ σ) (h0 : σ ≠ 0) :
    ¬ HasZeroCassonGordonTau K o p χ :=
  fun h => h0 (signature_eq_zero_of_hasZero h hσ)

/-- The double cover of the trefoil has a nonzero character of order three with `τ ≠ 0`. -/
theorem exists_not_hasZeroCassonGordonTau :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (o : Manifold.Orientation (𝓡 3) M) (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of M) →+ ZMod 3),
      IsSmoothCyclicBranchedCover 2 K o p ∧ χ ≠ 0 ∧ ¬ HasZeroCassonGordonTau K o p χ := by
  obtain ⟨M, _, _, _, K, o, p, χ, hc, hχ, h⟩ :=
    Knot.exists_isCassonGordonSignature_eq_neg_two_thirds
  exact ⟨M, inferInstance, inferInstance, inferInstance, K, o, p, χ, hc, hχ,
    not_hasZero_of_signature_ne_zero ((h 1 _).2 rfl)
      (by norm_num)⟩

/-- The triple cover of the trefoil has a nonzero character of order two with `τ = 0`: its surgery
has an orientation reversing symmetry which keeps the character and the degree. -/
theorem exists_hasZero_nonzero_character :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (o : Manifold.Orientation (𝓡 3) M) (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of M) →+ ZMod 2),
      IsSmoothCyclicBranchedCover 3 K o p ∧ χ ≠ 0 ∧ HasZeroCassonGordonTau K o p χ := by
  obtain ⟨o, χ, h⟩ := FurtherTheory.CassonGordonTau.Triple.exists_hasZero_character
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, o, _, χ, h⟩

section Independence

open SingularHomology (integralH1)
open FurtherTheory.CassonGordonTau

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {n m : ℕ}
  {χ : integralH1 M →+ ZMod m}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {z : singularChain W 4}
  {a : singularCochain W (ZMod m × ℤ) 1} {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]} {s : ℤ}

/-- **Independence**: whichever bounding pair, twisted matrix and number of copies are taken,
that single choice decides whether `τ` is zero. -/
theorem hasZero_iff_of_pair (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p)
    (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (hA : IsTwistedIntersectionMatrix oW a z A) (hs : Manifold.IsSignature 1 oW s)
    {N : ℕ} (hN : 0 < N) :
    HasZeroCassonGordonTau K o p χ ↔ IsMetabolicForm (differenceMatrix A s N) :=
  hasZero_iff_isMetabolicForm hn hm hc h hA hs hN

/-- Two bounding pairs of the same character, of whatever numbers of copies, decide alike. -/
theorem isMetabolicForm_difference_iff_of_two_pairs (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p)
    (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (hA : IsTwistedIntersectionMatrix oW a z A) (hs : Manifold.IsSignature 1 oW s)
    {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
    [IsManifold (𝓡∂ 4) ∞ W'] {oW' : Manifold.Orientation (𝓡∂ 4) W'} {r' : ℕ}
    {z' : singularChain W' 4} {a' : singularCochain W' (ZMod m × ℤ) 1} {k' : ℕ}
    {A' : Matrix (Fin k') (Fin k') ℂ[T;T⁻¹]} {s' : ℤ}
    (h' : IsCassonGordonBoundingPair K o p χ oW' r' z' a')
    (hA' : IsTwistedIntersectionMatrix oW' a' z' A') (hs' : Manifold.IsSignature 1 oW' s') :
    IsMetabolicForm (differenceMatrix A s 1) ↔ IsMetabolicForm (differenceMatrix A' s' 1) :=
  (hasZero_iff_of_pair hn hm hc h hA hs one_pos).symm.trans
    (hasZero_iff_of_pair hn hm hc h' hA' hs' one_pos)

/-- `τ(K, χ) = 0` says the same as: all the signature invariants `σ_ζ(K, χ)` are zero. -/
theorem hasZero_iff_signature_eq_zero (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p) :
    HasZeroCassonGordonTau K o p χ ↔ ∀ ζ, IsCassonGordonSignature K o p χ ζ 0 :=
  hasZero_iff_forall_isCassonGordonSignature_zero hn hm hc

/-- Reading the values of the character in a larger cyclic group changes nothing. -/
theorem hasZero_larger_order_iff {m' j : ℕ} (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hm' : IsPrimePow m') (hc : IsSmoothCyclicBranchedCover n K o p) (hj : j ≠ 0)
    (hjm : m' = j * m) (ι : ZMod m →+ ZMod m') (hι : ∀ x, ι x = ((j * x.val : ℕ) : ZMod m'))
    (h : IsCassonGordonBoundingPair K o p χ oW r z a) :
    HasZeroCassonGordonTau K o p (ι.comp χ) ↔ HasZeroCassonGordonTau K o p χ :=
  hasZero_comp_inclusion_iff hn hm hm' hc hj hjm ι hι fun ζ =>
    h.exists_isCassonGordonSignature hn hm hc ζ

/-- **The filling of the proof of the slice theorem**: a bounding pair of any character whose
manifold is a root cover of a homology circle, as the cover of a slice disc exterior is, makes
`τ` zero. -/
theorem hasZero_of_rootCover (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p)
    (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hX : ∀ x : X, ∃ (C : Set V), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
    {u : C(X, Circle)} (hu : Function.Bijective (integralH1.map u))
    (hX₂ : ∀ i, 2 ≤ i → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)))
    {q : C(W, X)} {v : C(W, Circle)} (hv : ∀ w, v w ^ n = u (q w))
    (hW : Function.Bijective fun w =>
      (⟨(q w, v w), hv w⟩ : {y : X × Circle // y.2 ^ n = u y.1}))
    (d₀ : integralH1 Circle ≃+ ℤ)
    (had : ∀ c : singularChain W 1, singularChainBoundary W 1 c = 0 →
      (Finsupp.linearCombination ℤ a c).2 =
        d₀ (integralH1.map v (IsZeroSurgeryOfLift.chainClass c))) :
    HasZeroCassonGordonTau K o p χ :=
  (hasZero_iff_signature_eq_zero hn hm hc).2 fun ζ =>
    h.isCassonGordonSignature_zero_of_rootCover hc hn hm hX hu hX₂ hv hW d₀ had ζ

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- **The character `χ_x`**: linking with a class killed by `s` is one character into `ℤ/s`, the
value `j` standing for `j / s` in `ℚ/ℤ`; if the class has self-linking zero it is killed by it. -/
theorem existsUnique_chi {l : AddCommGroup.torsion (integralH1 M) →+
      AddCommGroup.torsion (integralH1 M) →+ AddCircle (1 : ℚ)}
    [Finite (integralH1 M)] {q : ℕ} [NeZero q] {x : AddCommGroup.torsion (integralH1 M)}
    (hx : q • x = 0) :
    ∃! θ : integralH1 M →+ ZMod q, ∀ y : AddCommGroup.torsion (integralH1 M),
      fraction q (θ y) = l y x :=
  existsUnique_linkingCharacter (fun y => isOfFinAddOrder_of_finite y) l hx

/-- The residue `j` stands for `j / q`, faithfully. -/
theorem fraction_values (q : ℕ) [NeZero q] (j : ℤ) :
    fraction q (j : ZMod q) = (((j : ℚ) / q : ℚ) : AddCircle (1 : ℚ)) ∧
      Function.Injective (fraction q) :=
  ⟨fraction_apply q j, fraction_injective q⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- For a nonsingular symmetric linking pairing every character is some `χ_x`. -/
theorem exists_eq_chi {l : AddCommGroup.torsion (integralH1 M) →+
      AddCommGroup.torsion (integralH1 M) →+ AddCircle (1 : ℚ)}
    (hl : Function.Bijective l) (hsymm : ∀ x y, l x y = l y x) {q : ℕ} [NeZero q]
    (θ : integralH1 M →+ ZMod q) :
    ∃ x, ∀ y : AddCommGroup.torsion (integralH1 M), fraction q (θ y) = l y x :=
  exists_eq_linkingCharacter l hl.2 hsymm θ

/-- **`τ(M_q, χ_x) = 0` on a metabolizer.**  When, as the obstruction theorem gives for a slice
knot, `P` is a metabolizer of the linking pairing on which killing makes all signature
invariants vanish, the linking character of every class of prime power order in `P` has
invariant zero, and vanishes on that class. -/
theorem hasZero_chi_of_metabolizer (hn : IsPrimePow n) (hc : IsSmoothCyclicBranchedCover n K o p)
    {l : AddCommGroup.torsion (integralH1 M) →+
      AddCommGroup.torsion (integralH1 M) →+ AddCircle (1 : ℚ)}
    {P : AddSubgroup (AddCommGroup.torsion (integralH1 M))} (hP : AddMonoidHom.IsMetabolizer l P)
    (hex : ∀ (q : ℕ), IsPrimePow q → ∀ (θ : integralH1 M →+ ZMod q) (ζ : Circle),
      ∃! σ : ℚ, IsCassonGordonSignature K o p θ ζ σ)
    (hvan : ∀ (q : ℕ), IsPrimePow q → ∀ θ : integralH1 M →+ ZMod q, (∀ y ∈ P, θ y.1 = 0) →
      ∀ (ζ : Circle) (σ : ℚ), IsCassonGordonSignature K o p θ ζ σ → σ = 0)
    {q : ℕ} [NeZero q] (hq : IsPrimePow q) {x : AddCommGroup.torsion (integralH1 M)} (hx : x ∈ P)
    {θ : integralH1 M →+ ZMod q}
    (hθ : ∀ y : AddCommGroup.torsion (integralH1 M), fraction q (θ y) = l y x) :
    θ x.1 = 0 ∧ HasZeroCassonGordonTau K o p θ := by
  have hk := eq_zero_of_linkingCharacter l hθ fun y hy => hP.2.1 y hy x hx
  exact ⟨hk x hx, hasZero_of_forall_eq_zero hn hq hc (fun ζ => (hex q hq θ ζ).exists)
    (hvan q hq θ hk)⟩

/-- **Discriminants**: if `τ` is zero then for every bounding pair the discriminant
`(-1) ^ d det` of the difference, of rank `2 d`, is a norm `f f̄` up to a norm. -/
theorem exists_discriminant_norm_of_hasZero (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p)
    (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (hA : IsTwistedIntersectionMatrix oW a z A) (hs : Manifold.IsSignature 1 oW s)
    (h0 : HasZeroCassonGordonTau K o p χ) :
    ∃ (d : ℕ) (f g : ℂ[T;T⁻¹]), 2 * d = k + s.natAbs ∧ f ≠ 0 ∧ g ≠ 0 ∧
      (-1) ^ d * (differenceMatrix A s 1).det *
          (g * IsTwistedIntersectionMatrix.conjugate g) =
        f * IsTwistedIntersectionMatrix.conjugate f := by
  have hAh := IsTwistedIntersectionMatrix.isHermitian hA.2.2.1.2.1 hA.2.2.2
  have hh : ∀ x y, IsTwistedIntersectionMatrix.conjugate (differenceMatrix A s 1 y x) =
      differenceMatrix A s 1 x y := by
    rintro ⟨a, b⟩ ⟨c, e⟩
    obtain rfl : a = c := Subsingleton.elim _ _
    rcases b with b | b <;> rcases e with e | e
    · simpa [differenceMatrix] using hAh b e
    · simp [differenceMatrix, ← IsTwistedIntersectionMatrix.conjugateHom_apply]
    · simp [differenceMatrix, ← IsTwistedIntersectionMatrix.conjugateHom_apply]
    · rcases eq_or_ne b e with rfl | hbe
      · simp [differenceMatrix, ← IsTwistedIntersectionMatrix.conjugateHom_apply]
      · simp [differenceMatrix, hbe, hbe.symm,
          ← IsTwistedIntersectionMatrix.conjugateHom_apply]
  obtain ⟨d, f, g, hd, hf, hg, he⟩ :=
    exists_discriminant_eq_norm hh ((hasZero_iff_of_pair hn hm hc h hA hs one_pos).1 h0)
  exact ⟨d, f, g, by simpa using hd, hf, hg, he⟩

end Independence

/-- The symmetric polynomial `t + c + t⁻¹` takes the value `2 cos x + c` at `exp (i x)`. -/
theorem circleValue_quadratic (c x : ℝ) :
    circleValue (Circle.exp x) (T 1 + C (c : ℂ) + T (-1)) = ((2 * Real.cos x + c : ℝ) : ℂ) := by
  rw [map_add, map_add, ← one_mul (T 1), ← one_mul (T (-1)), ← map_one C,
    circleValue_C_mul_T, circleValue_C_mul_T, circleValue, eval₂_C, RingHom.id_apply]
  simp [Circle.coe_exp, ← Complex.exp_neg, Complex.cos]
  ring

/-- The form `t + c + t⁻¹` is hermitian. -/
theorem conjugate_quadratic (c : ℝ) :
    IsTwistedIntersectionMatrix.conjugate (T 1 + C (c : ℂ) + T (-1)) =
      T 1 + C (c : ℂ) + T (-1) := by
  refine sub_eq_zero.1 (eq_zero_of_circleValue _ fun u => ?_)
  obtain ⟨x, rfl⟩ := Circle.exp_surjective u
  rw [map_sub, circleValue_conjugate, circleValue_quadratic, Complex.conj_ofReal, sub_self]

/-- A nonconstant metabolic difference: for `c > 2` the form `t + c + t⁻¹` is positive on the
whole circle and every multiple of its difference with `⟨1⟩` is metabolic. -/
theorem isMetabolicForm_quadratic {c : ℝ} (hc : 2 < c) (N : ℕ) :
    IsMetabolicForm (differenceMatrix
      (!![T 1 + C (c : ℂ) + T (-1)] : Matrix (Fin 1) (Fin 1) ℂ[T;T⁻¹]) 1 N) := by
  have hpos : ∀ x, 0 < 2 * Real.cos x + c := fun x => by linarith [Real.neg_one_le_cos x]
  refine FarTopology.CG.WittCircle.isMetabolicForm_differenceMatrix (fun i j => ?_) ?_
    (Filter.Eventually.of_forall fun x => ?_) N
  · fin_cases i; fin_cases j
    simpa using conjugate_quadratic c
  · rw [Matrix.det_fin_one]
    intro h
    have := congrArg (circleValue (Circle.exp 0)) h
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      circleValue_quadratic, map_zero, Complex.ofReal_eq_zero] at this
    linarith [hpos 0]
  · rw [IsCassonGordonSignature.hermitianSignature_one, Matrix.map_apply]
    have hv : FarTopology.CG.WittCircle.ev x (T 1 + C (c : ℂ) + T (-1)) = _ :=
      circleValue_quadratic c x
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, hv, Complex.ofReal_re]
    rw [if_pos (hpos x), if_neg (not_lt.2 (hpos x).le)]
    norm_num

/-- For `c < 2` the same form is negative at some points of the circle, and no positive multiple
of its difference with `⟨1⟩` is metabolic: roots on the circle are seen, whatever the multiple. -/
theorem not_isMetabolicForm_quadratic {c : ℝ} (h2 : c < 2) {N : ℕ} (hN : 0 < N) :
    ¬ IsMetabolicForm (differenceMatrix
      (!![T 1 + C (c : ℂ) + T (-1)] : Matrix (Fin 1) (Fin 1) ℂ[T;T⁻¹]) 1 N) := by
  rintro ⟨-, d, v, hcard, hv, h⟩
  have hd0 : 0 < d := by simp at hcard; omega
  refine hv.ne_zero ⟨0, hd0⟩ (funext fun x => ?_)
  by_contra hne
  have key : ∀ᶠ θ in nhds Real.pi, 2 * Real.cos θ + c < 0 :=
    ((Real.continuous_cos.const_mul 2).add continuous_const).tendsto Real.pi |>.eventually
      (Iio_mem_nhds (show 2 * Real.cos Real.pi + c < 0 by rw [Real.cos_pi]; linarith))
  obtain ⟨θ, hθ, hθv⟩ := ((key.filter_mono nhdsWithin_le_nhds).and
    (IsCassonGordonSignature.eventually_eval_exp_ne_zero hne Real.pi)).exists
  refine hθv ?_
  have hev : ∀ e : Fin N × (Fin 1 ⊕ Fin (Int.natAbs 1)),
      circleValue (Circle.exp θ) (differenceMatrix
        (!![T 1 + C (c : ℂ) + T (-1)] : Matrix (Fin 1) (Fin 1) ℂ[T;T⁻¹]) 1 N e e) =
      ((Sum.elim (fun _ => 2 * Real.cos θ + c) (fun _ => -1) e.2 : ℝ) : ℂ) := by
    rintro ⟨a, b | b⟩
    · simpa [differenceMatrix, Fin.eq_zero] using circleValue_quadratic c θ
    · simp [differenceMatrix]
  have hoff : ∀ e e' : Fin N × (Fin 1 ⊕ Fin (Int.natAbs 1)), e ≠ e' → differenceMatrix
      (!![T 1 + C (c : ℂ) + T (-1)] : Matrix (Fin 1) (Fin 1) ℂ[T;T⁻¹]) 1 N e e' = 0 := by
    rintro ⟨a, b | b⟩ ⟨a', b' | b'⟩ hee
    · simp [differenceMatrix, show a ≠ a' from fun e => hee (by rw [e, Subsingleton.elim b b'])]
    · simp [differenceMatrix]
    · simp [differenceMatrix]
    · have : Subsingleton (Fin (Int.natAbs 1)) := by rw [Int.natAbs_one]; infer_instance
      simp [differenceMatrix, show a ≠ a' from fun e => hee (by rw [e, Subsingleton.elim b b'])]
  have h1 := congrArg (circleValue (Circle.exp θ)) (h ⟨0, hd0⟩ ⟨0, hd0⟩)
  have hsum : ∑ e : Fin N × (Fin 1 ⊕ Fin (Int.natAbs 1)),
      (Sum.elim (fun _ => 2 * Real.cos θ + c) (fun _ => -1) e.2 : ℝ) *
        Complex.normSq (circleValue (Circle.exp θ) (v ⟨0, hd0⟩ e)) = 0 := by
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_sum, Complex.ofReal_zero, ← map_zero (circleValue (Circle.exp θ)), ← h1,
      hermitianValue, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_sum, Finset.sum_eq_single e (fun e' _ he' => by rw [hoff e e' he'.symm]; simp)
      (fun he => absurd (Finset.mem_univ e) he), map_mul, map_mul, hev, circleValue_conjugate,
      Complex.ofReal_mul, ← Complex.mul_conj]
    ring
  have hx := (Finset.sum_eq_zero_iff_of_nonpos fun e _ => mul_nonpos_of_nonpos_of_nonneg
    (by rcases e.2 with b | b <;> simp [hθ.le]) (Complex.normSq_nonneg _)).1 hsum x
    (Finset.mem_univ _)
  refine Complex.normSq_eq_zero.1 ((mul_eq_zero.1 hx).resolve_left ?_)
  rcases x.2 with b | b <;> simp [hθ.ne]

end

end Knot.CassonGordonTauSanity
