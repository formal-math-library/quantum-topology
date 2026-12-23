import Canon.Lemmas.Cluster.SeedCoordinates
import Canon.Lemmas.Cluster.XChart
import Canon.Lemmas.QuantumTeichmuller.ScaledCoordinateChange
import Canon.Lemmas.QuantumTorus.FractionFieldRestrict
import Canon.Lemmas.RingTheory.SubtractionFreeClosure
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Skew fields of quantum tori over Laurent polynomials with rational coefficients

The skew field of fractions of the quantum torus of a skew-symmetric integer matrix over the
ring `ℚ[T;T⁻¹]` is generated, as a skew field, by the cluster coordinates and by the image of
`T`; so a ring homomorphism from it to a division ring is determined by its values on these.
This gives the uniqueness of the anti-involution that fixes the coordinates and inverts `T`,
that it is an involution, and a criterion for a ring homomorphism to commute with the
anti-involutions.
-/

namespace Cluster

namespace LaurentSkewField

open LaurentPolynomial MulOpposite Skein.QuantumTorus XMutationModel

/-- The powers of a unit of the Laurent polynomials whose value is the variable `T` are the
monomials `T ^ n`. -/
theorem val_zpow_of_val_eq_T {R : Type*} [CommRing R] {q : R[T;T⁻¹]ˣ}
    (hq : (q : R[T;T⁻¹]) = T 1) (n : ℤ) : ((q ^ n : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T n := by
  have hinv : ((q⁻¹ : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hq, ← T_add, add_neg_cancel, T_zero])
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, T_zero]
  | succ m ih => rw [zpow_add_one, Units.val_mul, ih, hq, ← T_add]
  | pred m ih => rw [zpow_sub_one, Units.val_mul, ih, hinv, ← T_add, sub_eq_add_neg]

/-- The monomials `T ^ n` of the Laurent polynomials over a nontrivial ring are distinct. -/
theorem T_injective {R : Type*} [CommRing R] [Nontrivial R] :
    Function.Injective (T : ℤ → R[T;T⁻¹]) := fun m n h => by
  have h' := congrArg LaurentPolynomial.degree h
  rw [degree_T, degree_T] at h'
  exact WithBot.coe_injective h'

section Scalars

variable {D : Type*} [DivisionRing D] [Algebra ℚ[T;T⁻¹] D]

/-- The image of a constant Laurent polynomial in a division ring is the rational number. -/
theorem algebraMap_C (a : ℚ) : algebraMap ℚ[T;T⁻¹] D (C a) = (a : D) :=
  eq_ratCast ((algebraMap ℚ[T;T⁻¹] D).comp C) a

/-- The image of the monomial `T ^ n` is the `n`-th power of the image of `T`. -/
theorem algebraMap_T (n : ℤ) :
    algebraMap ℚ[T;T⁻¹] D (T n) = algebraMap ℚ[T;T⁻¹] D (T 1) ^ n := by
  have h1 : algebraMap ℚ[T;T⁻¹] D (T 1) * algebraMap ℚ[T;T⁻¹] D (T (-1)) = 1 := by
    rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  have h0 : algebraMap ℚ[T;T⁻¹] D (T 1) ≠ 0 := left_ne_zero_of_mul_eq_one h1
  induction n using Int.induction_on with
  | zero => rw [T_zero, map_one, zpow_zero]
  | succ m ih => rw [T_add, map_mul, ih, zpow_add_one₀ h0]
  | pred m ih =>
    rw [sub_eq_add_neg, T_add, map_mul, ih, ← sub_eq_add_neg, zpow_sub_one₀ h0,
      eq_inv_of_mul_eq_one_right h1]

/-- The image of `T` is not zero. -/
theorem algebraMap_T_ne_zero (n : ℤ) : algebraMap ℚ[T;T⁻¹] D (T n) ≠ 0 := by
  have h1 : algebraMap ℚ[T;T⁻¹] D (T n) * algebraMap ℚ[T;T⁻¹] D (T (-n)) = 1 := by
    rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  exact left_ne_zero_of_mul_eq_one h1

/-- Two ring homomorphisms from a division ring over `ℚ[T;T⁻¹]` to a division ring that agree
on the image of `T` agree on the image of every Laurent polynomial. -/
theorem ringHom_algebraMap_eq {L : Type*} [DivisionRing L] {f g : D →+* L}
    (h : f (algebraMap ℚ[T;T⁻¹] D (T 1)) = g (algebraMap ℚ[T;T⁻¹] D (T 1))) (r : ℚ[T;T⁻¹]) :
    f (algebraMap ℚ[T;T⁻¹] D r) = g (algebraMap ℚ[T;T⁻¹] D r) := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, map_mul, map_mul, algebraMap_C, map_ratCast, map_ratCast, algebraMap_T,
      map_zpow₀, map_zpow₀, h]

end Scalars

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℚ[T;T⁻¹]ˣ} {S : Matrix ι ι ℤ}

/-- A ring homomorphism from the skew field of fractions of the quantum torus of a
skew-symmetric matrix over `ℚ[T;T⁻¹]` to a division ring is determined by its values on the
cluster coordinates and on the image of `T`. -/
theorem ringHom_ext (hS : ∀ k l, S k l = -S l k) {L : Type*} [DivisionRing L]
    {f g : FractionField ℚ[T;T⁻¹] q (TorusModel.form S) →+* L}
    (hX : ∀ k, f (xCoord q S k) = g (xCoord q S k))
    (hT : f (algebraMap ℚ[T;T⁻¹] _ (T 1)) = g (algebraMap ℚ[T;T⁻¹] _ (T 1))) : f = g := by
  have hle : Subfield.closure (Set.range (algebraMap ℚ[T;T⁻¹]
      (FractionField ℚ[T;T⁻¹] q (TorusModel.form S))) ∪ Set.range (xCoord q S)) ≤
      RingHom.eqLocusField f g := by
    rw [Subfield.closure_le]
    rintro _ (⟨r, rfl⟩ | ⟨k, rfl⟩)
    · exact ringHom_algebraMap_eq hT r
    · exact hX k
  rw [closure_xCoord q hS] at hle
  exact RingHom.ext fun x => hle (Subfield.mem_top x)

/-- The embedding of the scalars in the skew field of fractions of a quantum torus is
injective. -/
theorem algebraMap_injective {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ) {Λ : Type*}
    [AddCommGroup Λ] [UniqueSums Λ] (ω : Λ →+ Λ →+ ℤ) :
    Function.Injective (algebraMap R (FractionField R q ω)) := by
  intro c c' h
  refine smul_toFractionField_e_injective q ω 0 ?_
  change c • toFractionField q ω (e q ω 0) = c' • toFractionField q ω (e q ω 0)
  rw [e_zero, map_one, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, h]

section Star

variable {hσi : Function.Injective
    ((invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]) : ℚ[T;T⁻¹] →+* ℚ[T;T⁻¹])}
  {hσ : ((invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]) : ℚ[T;T⁻¹] →+* ℚ[T;T⁻¹]) (q : ℚ[T;T⁻¹]) =
    ((q⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹])}
  {hω : ∀ x, TorusModel.form S x x = 0}

omit [DecidableEq ι] in
/-- The anti-involution of the skew field that fixes the generators and inverts `T` sends the
image of a Laurent polynomial `r` to the image of `r (T⁻¹)`. -/
theorem antiHom_algebraMap (r : ℚ[T;T⁻¹]) :
    FractionField.antiHom _ hσi hσ hω (algebraMap ℚ[T;T⁻¹] _ r) =
      op (algebraMap ℚ[T;T⁻¹] _ (invert r)) := by
  rw [Algebra.algebraMap_eq_smul_one, FractionField.antiHom_smul, map_one,
    Algebra.algebraMap_eq_smul_one, op_smul, op_one]
  rfl

omit [DecidableEq ι] in
/-- The anti-involution sends the image of `T` to the image of `T⁻¹`. -/
theorem antiHom_algebraMap_T (n : ℤ) :
    FractionField.antiHom _ hσi hσ hω (algebraMap ℚ[T;T⁻¹] _ (T n)) =
      op (algebraMap ℚ[T;T⁻¹] _ (T (-n))) := by
  rw [antiHom_algebraMap, invert_T]

/-- The anti-involution fixes the cluster coordinates. -/
theorem antiHom_xCoord (k : ι) :
    FractionField.antiHom _ hσi hσ hω (xCoord q S k) = op (xCoord q S k) :=
  FractionField.antiHom_toFractionField_e _ hσi hσ hω _

/-- A ring homomorphism from the skew field to its opposite that fixes the cluster coordinates
and sends the image of `T` to that of `T⁻¹` is the anti-involution: there is only one
involution `*` with `*X k = X k` and `*T = T⁻¹`. -/
theorem eq_antiHom (hS : ∀ k l, S k l = -S l k)
    {s : FractionField ℚ[T;T⁻¹] q (TorusModel.form S) →+*
      (FractionField ℚ[T;T⁻¹] q (TorusModel.form S))ᵐᵒᵖ}
    (hX : ∀ k, s (xCoord q S k) = op (xCoord q S k))
    (hT : s (algebraMap ℚ[T;T⁻¹] _ (T 1)) = op (algebraMap ℚ[T;T⁻¹] _ (T (-1)))) :
    s = FractionField.antiHom _ hσi hσ hω :=
  ringHom_ext hS (fun k => (hX k).trans (antiHom_xCoord k).symm)
    (hT.trans (antiHom_algebraMap_T 1).symm)

/-- A ring homomorphism between two such skew fields commutes with the anti-involutions as soon
as it does so on the cluster coordinates and on the image of `T`. -/
theorem antiHom_comm {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {q' : ℚ[T;T⁻¹]ˣ}
    {S' : Matrix ι' ι' ℤ}
    {hσ' : ((invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]) : ℚ[T;T⁻¹] →+* ℚ[T;T⁻¹]) (q' : ℚ[T;T⁻¹]) =
      ((q'⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹])}
    {hω' : ∀ x, TorusModel.form S' x x = 0} (hS : ∀ k l, S k l = -S l k)
    (φ : FractionField ℚ[T;T⁻¹] q (TorusModel.form S) →+*
      FractionField ℚ[T;T⁻¹] q' (TorusModel.form S'))
    (hX : ∀ k, FractionField.antiHom _ hσi hσ' hω' (φ (xCoord q S k)) = op (φ (xCoord q S k)))
    (hT : FractionField.antiHom _ hσi hσ' hω' (φ (algebraMap ℚ[T;T⁻¹] _ (T 1))) =
      op (φ (algebraMap ℚ[T;T⁻¹] _ (T (-1)))))
    (x : FractionField ℚ[T;T⁻¹] q (TorusModel.form S)) :
    FractionField.antiHom _ hσi hσ' hω' (φ x) =
      op (φ (FractionField.antiHom _ hσi hσ hω x).unop) := by
  have h : (FractionField.antiHom _ hσi hσ' hω').comp φ =
      (RingHom.op φ).comp (FractionField.antiHom _ hσi hσ hω) :=
    ringHom_ext hS
      (fun k => by
        rw [RingHom.comp_apply, RingHom.comp_apply, hX k, antiHom_xCoord]
        rfl)
      (by
        rw [RingHom.comp_apply, RingHom.comp_apply, hT, antiHom_algebraMap_T]
        rfl)
  exact congrArg (fun f => f x) h

/-- The anti-involution is an involution. -/
theorem antiHom_antiHom (hS : ∀ k l, S k l = -S l k)
    (x : FractionField ℚ[T;T⁻¹] q (TorusModel.form S)) :
    (FractionField.antiHom _ hσi hσ hω (FractionField.antiHom _ hσi hσ hω x).unop).unop = x := by
  have h : ((RingEquiv.opOp (FractionField ℚ[T;T⁻¹] q (TorusModel.form S))).symm :
      _ →+* FractionField ℚ[T;T⁻¹] q (TorusModel.form S)).comp
      ((RingHom.op (FractionField.antiHom _ hσi hσ hω)).comp
        (FractionField.antiHom _ hσi hσ hω)) = RingHom.id _ :=
    ringHom_ext hS
      (fun k => by
        rw [RingHom.comp_apply, RingHom.comp_apply, antiHom_xCoord]
        change (FractionField.antiHom _ hσi hσ hω (xCoord q S k)).unop = xCoord q S k
        rw [antiHom_xCoord, unop_op])
      (by
        rw [RingHom.comp_apply, RingHom.comp_apply, antiHom_algebraMap_T]
        change (FractionField.antiHom _ hσi hσ hω
          (algebraMap ℚ[T;T⁻¹] _ (T (-1)))).unop = algebraMap ℚ[T;T⁻¹] _ (T 1)
        rw [antiHom_algebraMap_T, unop_op, neg_neg])
  exact congrArg (fun f => f x) h

end Star

section Scale

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι ℤ}

/-- The automorphism of the skew field of fractions of a quantum torus that multiplies the
cluster coordinate `X k` by a unit `c` of the scalars and fixes the other coordinates. -/
theorem exists_algEquiv_xCoord_smul (c : Rˣ) (k : ι) :
    ∃ φ : FractionField R q (TorusModel.form S) ≃ₐ[R] FractionField R q (TorusModel.form S),
      φ (xCoord q S k) = (c : R) • xCoord q S k ∧ ∀ l, l ≠ k → φ (xCoord q S l) = xCoord q S l := by
  have hχ : ∀ a b : ι → ℤ, c ^ (a + b) k = c ^ a k * c ^ b k := fun a b => by
    rw [Pi.add_apply, zpow_add]
  have h : ∀ l, FractionField.congr (scaleEquiv (q := q) (ω := TorusModel.form S)
      (fun a => c ^ a k) hχ) (xCoord q S l) =
      ((c ^ (Pi.single l (1 : ℤ) : ι → ℤ) k : Rˣ) : R) • xCoord q S l := fun l => by
    rw [xCoord, FractionField.congr_toFractionField, scaleEquiv_e, map_smul]
  refine ⟨FractionField.congr (scaleEquiv (fun a => c ^ a k) hχ), ?_, fun l hl => ?_⟩
  · rw [h, Pi.single_eq_same, zpow_one]
  · rw [h, Pi.single_eq_of_ne' hl, zpow_zero, Units.val_one, one_smul]

end Scale

section Zero

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℚ[T;T⁻¹]ˣ} {S : Matrix ι ι ℤ}

omit [DecidableEq ι] in
/-- The quantum torus of the zero matrix is commutative. -/
theorem mul_comm_of_eq_zero (hS : ∀ k l, S k l = 0)
    (x y : Skein.QuantumTorus ℚ[T;T⁻¹] q (TorusModel.form S)) : x * y = y * x := by
  have h0 : ∀ a b : ι → ℤ, TorusModel.form S a b = 0 := fun a b => by
    have hS' : S = 0 := Matrix.ext hS
    rw [TorusModel.form_apply, hS', Matrix.zero_mulVec, dotProduct_zero]
  have he : ∀ a b : ι → ℤ, e q (TorusModel.form S) a * e q (TorusModel.form S) b =
      e q (TorusModel.form S) b * e q (TorusModel.form S) a := fun a b => by
    rw [e_mul_e, e_mul_e, h0, h0, add_comm]
  have h1 : ∀ a : ι → ℤ, LinearMap.mulLeft ℚ[T;T⁻¹] (e q (TorusModel.form S) a) =
      LinearMap.mulRight ℚ[T;T⁻¹] (e q (TorusModel.form S) a) := fun a =>
    linearMap_ext fun b => he a b
  have h2 : LinearMap.mulRight ℚ[T;T⁻¹] y = LinearMap.mulLeft ℚ[T;T⁻¹] y :=
    linearMap_ext fun a => by
      rw [LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
      exact congrArg (fun f => f y) (h1 a)
  exact congrArg (fun f => f x) h2

/-- A positivity certificate for the quantum torus of the zero matrix: there is a ring
homomorphism from the quantum torus to the rational numbers, the evaluation of every generator
and of `T` at `1`, such that every subtraction-free expression `x` in the cluster coordinates
and in `T` has the following property: whenever `x * Q = P` for elements `P`, `Q` of the
quantum torus with `Q` of positive value, the value of `P` is positive. -/
theorem exists_ringHom_pos (hS : ∀ k l, S k l = 0) :
    ∃ ev : Skein.QuantumTorus ℚ[T;T⁻¹] q (TorusModel.form S) →+* ℚ,
      (∀ a, ev (e q (TorusModel.form S) a) = 1) ∧
      ∀ x ∈ DivisionRing.subtractionFreeClosure (Set.range (xCoord q S) ∪
        {algebraMap ℚ[T;T⁻¹] (FractionField ℚ[T;T⁻¹] q (TorusModel.form S)) (T 1)}),
        ∀ P Q, x * toFractionField q (TorusModel.form S) Q =
          toFractionField q (TorusModel.form S) P → 0 < ev Q → 0 < ev P := by
  have h0 : ∀ a b : ι → ℤ, TorusModel.form S a b = 0 := fun a b => by
    have hS' : S = 0 := Matrix.ext hS
    rw [TorusModel.form_apply, hS', Matrix.zero_mulVec, dotProduct_zero]
  let : Algebra ℚ[T;T⁻¹] ℚ := (eval₂ (RingHom.id ℚ) (1 : ℚˣ)).toAlgebra
  have hT : ∀ n : ℤ, algebraMap ℚ[T;T⁻¹] ℚ (T n) = 1 := fun n => by
    change eval₂ (RingHom.id ℚ) (1 : ℚˣ) (T n) = 1
    rw [eval₂_T, one_zpow, Units.val_one]
  let ev : Skein.QuantumTorus ℚ[T;T⁻¹] q (TorusModel.form S) →ₐ[ℚ[T;T⁻¹]] ℚ :=
    Skein.QuantumTorus.lift (fun _ => 1)
      (fun a b => by rw [h0, zpow_zero, Units.val_one, one_smul, one_mul]) rfl
  have hev : ∀ a, ev (e q (TorusModel.form S) a) = 1 := fun a => lift_e _ _ _ a
  set F := toFractionField q (TorusModel.form S) with hF
  have hinj : Function.Injective F := toFractionField_injective
  have hcomm : ∀ P Q : Skein.QuantumTorus ℚ[T;T⁻¹] q (TorusModel.form S), F P * F Q = F Q * F P :=
    fun P Q => by rw [← map_mul, ← map_mul, mul_comm_of_eq_zero hS]
  -- the set of fractions of elements of positive value
  let Spos : Set (FractionField ℚ[T;T⁻¹] q (TorusModel.form S)) :=
    {x | ∃ P Q, 0 < ev P ∧ 0 < ev Q ∧ x * F Q = F P}
  have hne : ∀ P : Skein.QuantumTorus ℚ[T;T⁻¹] q (TorusModel.form S), 0 < ev P → F P ≠ 0 :=
    fun P hP h => by
      rw [(map_eq_zero_iff F hinj).1 h, map_zero] at hP
      exact lt_irrefl _ hP
  have hsub : DivisionRing.subtractionFreeClosure (Set.range (xCoord q S) ∪
      {algebraMap ℚ[T;T⁻¹] (FractionField ℚ[T;T⁻¹] q (TorusModel.form S)) (T 1)}) ⊆ Spos := by
    refine DivisionRing.subtractionFreeClosure_subset ?_ ?_ ?_ ?_
    · rintro _ (⟨k, rfl⟩ | rfl)
      · refine ⟨e q (TorusModel.form S) (Pi.single k 1), 1, ?_, ?_, ?_⟩
        · rw [hev]; exact one_pos
        · rw [map_one]; exact one_pos
        · rw [map_one, mul_one]; rfl
      · refine ⟨algebraMap ℚ[T;T⁻¹] _ (T 1), 1, ?_, ?_, ?_⟩
        · rw [AlgHom.commutes, hT]; exact one_pos
        · rw [map_one]; exact one_pos
        · rw [map_one, mul_one, hF, AlgHom.commutes]
    · rintro x ⟨P, Q, hP, hQ, h⟩ y ⟨P', Q', hP', hQ', h'⟩
      refine ⟨P * Q' + P' * Q, Q * Q', ?_, ?_, ?_⟩
      · rw [map_add, map_mul, map_mul]; positivity
      · rw [map_mul]; positivity
      · rw [map_add, map_mul, map_mul, map_mul, add_mul, ← mul_assoc, h, hcomm Q Q',
          ← mul_assoc, h']
    · rintro x ⟨P, Q, hP, hQ, h⟩ y ⟨P', Q', hP', hQ', h'⟩
      refine ⟨P * P', Q * Q', ?_, ?_, ?_⟩
      · rw [map_mul]; positivity
      · rw [map_mul]; positivity
      · rw [map_mul, map_mul, hcomm Q Q', mul_assoc, ← mul_assoc y, h', hcomm P' Q,
          ← mul_assoc, h]
    · rintro x ⟨P, Q, hP, hQ, h⟩
      refine ⟨Q, P, hQ, hP, ?_⟩
      have hx : x = F P * (F Q)⁻¹ := by
        rw [← h, mul_assoc, mul_inv_cancel₀ (hne Q hQ), mul_one]
      rw [hx, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel₀ (hne P hP), mul_one]
  refine ⟨ev, hev, fun x hx P Q h hQ => ?_⟩
  obtain ⟨P₀, Q₀, hP₀, hQ₀, h₀⟩ := hsub hx
  have h1 : F (P₀ * Q) = F (P * Q₀) := by
    rw [map_mul, map_mul, ← h₀, ← h, mul_assoc, mul_assoc, hcomm Q₀ Q]
  have h2 : ev P₀ * ev Q = ev P * ev Q₀ := by
    rw [← map_mul, ← map_mul, hinj h1]
  by_contra hP
  have hP' : ev P ≤ 0 := not_lt.1 hP
  have h3 : 0 < ev P₀ * ev Q := mul_pos hP₀ hQ
  have h4 : ev P * ev Q₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hP' hQ₀.le
  rw [h2] at h3
  exact lt_irrefl _ (lt_of_lt_of_le h3 h4)

/-- In the skew field of fractions of the quantum torus of the zero matrix, the opposite of a
cluster coordinate is not a subtraction-free expression in the cluster coordinates and `T`. -/
theorem neg_xCoord_notMem_subtractionFreeClosure (hS : ∀ k l, S k l = 0) (k : ι) :
    -xCoord q S k ∉ DivisionRing.subtractionFreeClosure (Set.range (xCoord q S) ∪
      {algebraMap ℚ[T;T⁻¹] (FractionField ℚ[T;T⁻¹] q (TorusModel.form S)) (T 1)}) := by
  obtain ⟨ev, hev, hpos⟩ := exists_ringHom_pos (q := q) hS
  intro hmem
  have h := hpos _ hmem (-e q (TorusModel.form S) (Pi.single k 1)) 1
    (by rw [map_one, mul_one, map_neg]; rfl) (by rw [map_one]; exact one_pos)
  rw [map_neg, hev] at h
  exact absurd h (by norm_num)

/-- In the skew field of fractions of the quantum torus of the zero matrix, zero is not a
subtraction-free expression in the cluster coordinates and `T`. -/
theorem zero_notMem_subtractionFreeClosure (hS : ∀ k l, S k l = 0) :
    (0 : FractionField ℚ[T;T⁻¹] q (TorusModel.form S)) ∉
      DivisionRing.subtractionFreeClosure (Set.range (xCoord q S) ∪
        {algebraMap ℚ[T;T⁻¹] (FractionField ℚ[T;T⁻¹] q (TorusModel.form S)) (T 1)}) := by
  obtain ⟨ev, -, hpos⟩ := exists_ringHom_pos (q := q) hS
  intro hmem
  have h := hpos _ hmem 0 1 (by rw [map_one, mul_one, map_zero]) (by rw [map_one]; exact one_pos)
  rw [map_zero] at h
  exact lt_irrefl _ h

end Zero

section Mutation

variable {R : Type*} [CommRing R] {D D' : Type*} [DivisionRing D] [Algebra R D]
  [DivisionRing D'] [Algebra R D'] {ι : Type*} [DecidableEq ι] {q : Rˣ} {ε : Matrix ι ι ℤ}
  {k : ι} {X : ι → D} {X' : ι → D'} {μ : D' ≃ₐ[R] D}

/-- A quantum mutation is subtraction-free: it sends every cluster coordinate to a
subtraction-free expression in the cluster coordinates and in `q`. -/
theorem isXChartMutation_apply_mem_subtractionFreeClosure (h : IsXChartMutation q ε k X X' μ)
    (l : ι) : μ (X' l) ∈
      DivisionRing.subtractionFreeClosure (Set.range X ∪ {algebraMap R D (q : R)}) := by
  have hX : ∀ l, X l ∈ DivisionRing.subtractionFreeClosure
      (Set.range X ∪ {algebraMap R D (q : R)}) := fun l =>
    DivisionRing.subset_subtractionFreeClosure (Or.inl ⟨l, rfl⟩)
  have hq : algebraMap R D (q : R) ∈ DivisionRing.subtractionFreeClosure
      (Set.range X ∪ {algebraMap R D (q : R)}) :=
    DivisionRing.subset_subtractionFreeClosure (Or.inr rfl)
  have hq0 : algebraMap R D (q : R) ≠ 0 := by
    have hu : algebraMap R D (q : R) * algebraMap R D ((q⁻¹ : Rˣ) : R) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    exact left_ne_zero_of_mul_eq_one hu
  have h1 := DivisionRing.one_mem_subtractionFreeClosure hq hq0
  have hfac : ∀ y : D, y ∈ DivisionRing.subtractionFreeClosure
      (Set.range X ∪ {algebraMap R D (q : R)}) → ∀ n : ℕ,
      ((List.range n).map fun a : ℕ => 1 + (q : R) ^ (2 * a + 1) • y).prod ∈
        DivisionRing.subtractionFreeClosure (Set.range X ∪ {algebraMap R D (q : R)}) :=
    fun y hy n => DivisionRing.list_prod_mem_subtractionFreeClosure h1 fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      rw [Algebra.smul_def, map_pow, ← zpow_natCast]
      exact DivisionRing.add_mem_subtractionFreeClosure h1
        (DivisionRing.mul_mem_subtractionFreeClosure
          (DivisionRing.zpow_mem_subtractionFreeClosure hq hq0 _) hy)
  by_cases hl : l = k
  · rw [hl, h.2.2.2.1]
    exact DivisionRing.inv_mem_subtractionFreeClosure (hX k)
  · rcases le_total (ε l k) 0 with hle | hge
    · rw [(h.2.2.2.2 l hl).1 hle]
      exact DivisionRing.mul_mem_subtractionFreeClosure (hX l) (hfac _ (hX k) _)
    · rw [(h.2.2.2.2 l hl).2 hge]
      exact DivisionRing.mul_mem_subtractionFreeClosure (hX l)
        (DivisionRing.inv_mem_subtractionFreeClosure
          (hfac _ (DivisionRing.inv_mem_subtractionFreeClosure (hX k)) _))

end Mutation

section Relabel

variable {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ) {ι ι' : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S : Matrix ι ι ℤ} {S' : Matrix ι' ι' ℤ}

/-- A relabelling of the index set with inversions: for a bijection `σ` of the index sets and
signs `u` such that `S' (σ a) (σ b) = u a * u b * S a b`, there is a homomorphism from the skew
field of fractions of the quantum torus of `S'` to that of `S` which sends the cluster
coordinate of `σ a` to the cluster coordinate of `a` or to its inverse, according to the sign
`u a`. -/
theorem exists_algHom_xCoord_zpow (hSk : ∀ k l, S k l = -S l k) (σ : ι ≃ ι') (u : ι → ℤˣ)
    (hS : ∀ a b, S' (σ a) (σ b) = u a * u b * S a b) :
    ∃ φ : FractionField R q (TorusModel.form S') →ₐ[R] FractionField R q (TorusModel.form S),
      ∀ a, φ (xCoord q S' (σ a)) = xCoord q S a ^ ((u a : ℤˣ) : ℤ) := by
  let N : (ι' → ℤ) →+ (ι → ℤ) :=
    { toFun := fun b a => ((u a : ℤˣ) : ℤ) * b (σ a)
      map_zero' := by
        funext a
        rw [Pi.zero_apply, mul_zero, Pi.zero_apply]
      map_add' := fun b b' => by
        funext a
        rw [Pi.add_apply, mul_add, Pi.add_apply] }
  have hN : ∀ b a, N b a = ((u a : ℤˣ) : ℤ) * b (σ a) := fun _ _ => rfl
  have hform : ∀ b b', TorusModel.form S (N b) (N b') = TorusModel.form S' b b' := fun b b' => by
    rw [TorusModel.form_apply, TorusModel.form_apply]
    simp only [dotProduct, Matrix.mulVec]
    rw [← Equiv.sum_comp σ (fun c => b c * ∑ c', S' c c' * b' c')]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp σ (fun c' => S' (σ a) c' * b' c'), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [hS, hN, hN]
    ring
  have hinj : Function.Injective N := fun b b' h => by
    funext c
    have h1 := congrFun h (σ.symm c)
    rw [hN, hN, Equiv.apply_symm_apply] at h1
    exact mul_left_cancel₀ (Units.ne_zero _) h1
  refine ⟨FractionField.mapLattice N hform hinj, fun a => ?_⟩
  have hsingle : N (Pi.single (σ a) 1) = Pi.single a ((u a : ℤˣ) : ℤ) := by
    funext a'
    rw [hN]
    by_cases h : a' = a
    · rw [h, Pi.single_eq_same, Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h' => h (σ.injective h')), mul_zero]
  rw [xCoord, FractionField.mapLattice_toFractionField_e, hsingle]
  rcases Int.units_eq_one_or (u a) with h | h
  · rw [h, Units.val_one, zpow_one]
    rfl
  · rw [h, Units.val_neg, Units.val_one, zpow_neg_one, inv_xCoord q hSk, Pi.single_neg]

end Relabel

end LaurentSkewField

end Cluster
