import Canon.Kuperberg.Invariant
import Canon.Kuperberg.Contraction.Sanity
import Canon.Hopf.DualHopfAlgCat
import Canon.Lemmas.Kuperberg.CodeUnique
import Canon.Lemmas.Kuperberg.DisjointUnion
import Canon.Lemmas.Kuperberg.DualValue
import Canon.Lemmas.Kuperberg.Duality
import Canon.Lemmas.Kuperberg.GroupAlgebra
import Canon.Lemmas.Kuperberg.Orientation
import Canon.Lemmas.Kuperberg.Relabel
import Canon.Lemmas.Kuperberg.Rotation
import Canon.Lemmas.Kuperberg.TensorProduct
import Canon.Lemmas.Kuperberg.ThreeCrossings
import Canon.Lemmas.Kuperberg.TwoCrossings
import Canon.Lemmas.Hopf.GroupSum
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.HeegaardFinger
import Canon.Lemmas.Manifold3.HeegaardProjective
import Canon.Lemmas.Manifold3.HeegaardSphereCircle
import Canon.Manifold.Orientation.Sanity
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus
import Canon.Lemmas.Hopf.InvolutoryIntegral
import Canon.Lemmas.Hopf.SweedlerIntegral
import Mathlib.Algebra.Field.ZMod
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for Kuperberg's invariant as a relation

The scalar of a code, `Kuperberg.IsValue.codeValue`:

* Its values for an arbitrary Hopf algebra, an arbitrary element on the lower circles and an
  arbitrary form on the upper circles: the codes of the standard diagrams of the 3-sphere and
  of `S² × S¹`; one crossing of either sign, which shows that the antipode sits at the crossings
  of sign `-1`; a cancelling pair of crossings of opposite signs, in both orders, whose value is
  that of the two circles pulled apart; two crossings of equal sign.
* The value of a valid code does not depend on the basis, nor on the names of the crossings, and
  passing to the dual Hopf algebra exchanges the roles of the lower and the upper circles.
* For the integrals of a finite-dimensional involutory Hopf algebra whose dimension is not zero
  in the field, the value does not depend on the base points of the circles, and the code of
  two crossings of equal sign has the value `Tr(S)`, the trace of the antipode.
* For the group algebra of a finite group the value of a code counts colourings of the crossings
  by group elements; for the code of the lens space `L(p, 1)` this is the number of elements of
  order dividing `p`. Two crossings of opposite signs give the order of the group, two
  crossings of equal sign the number of elements of square `1`: `6` and `4` for the symmetric
  group on three letters.
* The tensors of the source. With the trace of left multiplication on the upper circles of a
  group algebra, the product tensor of the source, the value is `|G|` to the number of upper
  circles times the number of colourings. For an involutory Hopf algebra a power `S ^ n` of the
  antipode at a crossing acts through the parity of `n`.
* Three crossings met in opposite orders by the two circles with the signs `1, -1, 1`, the code
  of the finger diagram of the 3-sphere: the value is `μ(Λ)` in an involutory Hopf algebra,
  while with all signs `1` a group algebra gives the number of elements with `g ^ 3 = 1`, which
  is `3` and not `1` for the symmetric group on three letters.
* The value of the code of a connected sum of diagrams is the product of the values; two copies
  of the diagram of real projective three-space give the square of the number of involutions.
* For the tensor product of two Hopf algebras, with tensor products of the elements and of the
  forms on the circles, the value of a code is the product of its values for the two factors.
* For a cocommutative Hopf algebra the value of a code does not change when the lists of the
  lower circles are reversed.

The relation `Kuperberg.IsValue`:

* The 3-sphere, split into two hemispheres, has the value `1` for every finite-dimensional
  involutory Hopf algebra whose dimension is not zero in the field, in particular for the group
  algebra of a finite group in characteristic zero.
* The standard Heegaard diagram of genus one of the 3-sphere, with its one positive crossing,
  has the value `1` of the diagram of genus zero.
* The finger diagram of the 3-sphere on the Clifford torus, whose two circles cross three
  times with the signs `1, -1, 1`, again has the value `1`: the antipode at the negative
  crossing cancels two of the three crossings. This is a diagram with crossings of both signs.
  For the opposite orientation of the sphere its signs are `-1, 1, -1` and its value is again
  `1`. The antipode is needed for this: for the group algebra of the symmetric group on three
  letters the same three crossings read without it give `3`.
* The product of the 2-sphere and the circle has the value `dim A`, so the invariant tells it
  from the 3-sphere as soon as `dim A` is not `1` in the field; for the group algebra of a
  finite group `G` this is the order of `G`, the number of homomorphisms from the fundamental
  group `ℤ` to `G`.
* Real projective three-space has a Heegaard diagram of genus one whose two circles cross
  twice, with equal signs. For each orientation the value of its code is a value of the
  invariant, and it is the trace of the antipode. For the group algebra of a finite group `G`
  it is the number of `g` with `g ^ 2 = 1`, the number of homomorphisms from the fundamental
  group of order two to `G`: `2` for the group of order two, `4` for the symmetric group on
  three letters.
* Outside the setting there is no value: a Hopf algebra that is not involutory, such as
  Sweedler's four-dimensional Hopf algebra, or whose dimension vanishes in the field, such as
  the group algebra of the group of order two in characteristic two; a manifold that is not
  compact, such as the Euclidean space, or not of dimension three, such as the 2-sphere, or
  that has boundary, or that is not connected, such as the empty manifold.
* For the group algebra of a finite group over the rational numbers every value of every
  manifold is a positive integer.
* Over a field of characteristic zero, the setting of the source, the condition on the
  dimension holds by itself.
* The integrals of the definition are two-sided, and in the setting the definition can be
  stated with two-sided integrals.
* The values do not depend on the integrals and on the basis: any normalised pair of
  integrals and any basis compute all values. They do not depend on the code of a diagram
  either: a scalar is a value exactly when some Heegaard diagram has a code and every code of
  this diagram has the scalar as its value. Every code of the diagram of real projective
  three-space has both signs `1` and the value `Tr(S)`.
* For the one-dimensional Hopf algebra every value is `1`.
* The dual Hopf algebra has the same values.
* A Heegaard diagram gives for the tensor product of two Hopf algebras the product of its
  values for the two factors; so the values are multiplicative under tensor products as soon as
  one factor has only one value on the manifold.
* The values of the manifold with the opposite orientation are the values of the manifold for
  the co-opposite Hopf algebra. For a cocommutative Hopf algebra, in particular a group algebra,
  the values do not depend on the orientation.
-/

namespace Kuperberg

open scoped Manifold ContDiff
open Module
open IsValue (codeValue)

/-! ### The scalar of a code -/

section Code

open WithConv Coalgebra TensorProduct

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι : Type*} [Fintype ι]

/-- Value (the 3-sphere, genus zero). The code without circles has the value `1`. -/
theorem codeValue_empty (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) (ε : Fin 0 → ℤˣ) :
    codeValue b Λ μ [] [] ε = 1 :=
  contraction_empty b _

/-- Value (`S² × S¹`, genus one). The code of one lower and one upper circle which do not meet
has the value `ε(Λ) * μ(1)`. -/
theorem codeValue_no_crossing (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) (ε : Fin 0 → ℤˣ) :
    codeValue b Λ μ [[]] [[]] ε = counit Λ * μ 1 :=
  contraction_no_crossing b Λ μ _

/-- Value (the 3-sphere, genus one). The code of one lower and one upper circle crossing once,
with sign `1`, has the value `μ(Λ)`: no antipode at a positive crossing. -/
theorem codeValue_one_crossing_pos (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) :
    codeValue b Λ μ [[0]] [[0]] (fun _ : Fin 1 => 1) = μ Λ := by
  unfold codeValue
  rw [List.map_singleton, List.map_singleton, contraction_one_crossing]
  simp

/-- Value. The code of one lower and one upper circle crossing once, with sign `-1`, has the
value `μ(S Λ)`: the antipode sits at a negative crossing. -/
theorem codeValue_one_crossing_neg (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) :
    codeValue b Λ μ [[0]] [[0]] (fun _ : Fin 1 => -1) = μ (HopfAlgebra.antipode k Λ) := by
  unfold codeValue
  rw [List.map_singleton, List.map_singleton, contraction_one_crossing]
  have h : ¬ ((-1 : ℤˣ) = 1) := by decide
  simp [h]

/-- Value (a cancelling pair). One lower and one upper circle crossing twice, with the signs
`-1` and `1`, give the value `ε(Λ) * μ(1)` of the two circles pulled apart: the antipode law
`∑ S(Λ₁) * Λ₂ = ε(Λ)`. -/
theorem codeValue_cancelling_pair (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) :
    codeValue b Λ μ [[0, 1]] [[0, 1]] ![-1, 1] = counit Λ * μ 1 := by
  unfold codeValue
  rw [List.map_singleton, List.map_singleton, contraction_two_crossings]
  have h : ¬ ((-1 : ℤˣ) = 1) := by decide
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h, if_false, if_true]
  rw [← LinearMap.rTensor_def, HopfAlgebra.mul_antipode_rTensor_comul_apply,
    Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]

/-- Value (a cancelling pair, the other way). With the signs `1` and `-1` the value is again
`ε(Λ) * μ(1)`: the antipode law `∑ Λ₁ * S(Λ₂) = ε(Λ)`. -/
theorem codeValue_cancelling_pair' (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) :
    codeValue b Λ μ [[0, 1]] [[0, 1]] ![1, -1] = counit Λ * μ 1 := by
  unfold codeValue
  rw [List.map_singleton, List.map_singleton, contraction_two_crossings]
  have h : ¬ ((-1 : ℤˣ) = 1) := by decide
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h, if_false, if_true]
  rw [← LinearMap.lTensor_def, HopfAlgebra.mul_antipode_lTensor_comul_apply,
    Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]

/-- Value (two crossings of equal sign). One lower and one upper circle crossing twice, in the
same order along both circles and with both signs `1`, give the value `∑ μ(Λ₁ Λ₂)`: the
coproduct of `Λ` along the lower circle, the product along the upper circle, no antipode. -/
theorem codeValue_two_crossings_pos (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) :
    codeValue b Λ μ [[0, 1]] [[0, 1]] (fun _ : Fin 2 => 1) = μ (LinearMap.mul' k H (comul Λ)) :=
  codeValue_pair_one b Λ μ

/-- Property (the names of the crossings). The value of a code does not change when the
crossings are renamed through a bijection. -/
theorem codeValue_relabel {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) (e : X ≃ Y) (lower upper : List (List X))
    (ε : Y → ℤˣ) :
    codeValue b Λ μ (lower.map (List.map e)) (upper.map (List.map e)) ε =
      codeValue b Λ μ lower upper (ε ∘ e) :=
  codeValue_map_equiv b Λ μ e lower upper ε

/-- Property. The value of a code in which every crossing occurs exactly once on the lower and
exactly once on the upper circles does not depend on the basis. -/
theorem codeValue_basis_independent {ι' X : Type*} [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] [Fintype X] [DecidableEq X] (b : Basis ι k H) (b' : Basis ι' k H) (Λ : H)
    (μ : H →ₗ[k] k) (lower upper : List (List X)) (ε : X → ℤˣ)
    (hl : ∀ x, lower.flatten.count x = 1) (hu : ∀ x, upper.flatten.count x = 1) :
    codeValue b Λ μ lower upper ε = codeValue b' Λ μ lower upper ε :=
  codeValue_eq_of_basis b b' Λ μ lower upper ε hl hu

/-- Value (the finger diagram of the 3-sphere, crossings of both signs). One lower and one upper
circle crossing three times, the upper circle meeting the crossings in the opposite order, with
the signs `1, -1, 1`: in an involutory Hopf algebra the value is `μ(Λ)`, the value of the code
with one positive crossing. The antipode at the crossing of sign `-1` cancels two of the three
crossings, by the law `∑ Λ₂ * S(Λ₁) = ε(Λ)`. -/
theorem codeValue_finger_eq (hS : Hopf.IsInvolutory k H) (b : Basis ι k H) (Λ : H)
    (μ : H →ₗ[k] k) :
    codeValue b Λ μ [[0, 1, 2]] [[2, 1, 0]] ![1, -1, 1] = μ Λ :=
  codeValue_finger_of_isInvolutory hS b Λ μ

/-- Property (connected sum of diagrams). The connected sum of two Heegaard diagrams has the
circles and the crossings of both and no further crossing, so its code is the disjoint union of
the two codes, with crossings `X ⊕ Y`. Its value is the product of the values of the two
codes. -/
theorem codeValue_connected_sum {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) (lower₁ upper₁ : List (List X))
    (ε₁ : X → ℤˣ) (lower₂ upper₂ : List (List Y)) (ε₂ : Y → ℤˣ) :
    codeValue b Λ μ (lower₁.map (List.map Sum.inl) ++ lower₂.map (List.map Sum.inr))
        (upper₁.map (List.map Sum.inl) ++ upper₂.map (List.map Sum.inr)) (Sum.elim ε₁ ε₂) =
      codeValue b Λ μ lower₁ upper₁ ε₁ * codeValue b Λ μ lower₂ upper₂ ε₂ :=
  codeValue_sum b Λ μ lower₁ upper₁ ε₁ lower₂ upper₂ ε₂

end Code

section CodeTests

open WithConv Coalgebra TensorProduct

section CodeDuality

variable {k A : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A] [Module.Free k A]
  [Module.Finite k A]
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

/-- Property (duality). For the dual Hopf algebra, with the form `μ` read as an element of the
dual, the evaluation at `Λ` as a form on the dual, the dual basis, and the lower and upper
circles exchanged, a valid code has the same value as for the Hopf algebra itself. -/
theorem codeValue_dual_hopfAlgebra (b : Basis ι k A) (Λ : A) (μ : A →ₗ[k] k)
    (lower upper : List (List X)) (ε : X → ℤˣ) (hl : ∀ x, lower.flatten.count x = 1)
    (hu : ∀ x, upper.flatten.count x = 1) :
    codeValue (H := Hopf.Dual k A) (b.dualBasis.map (WithConv.linearEquiv k (A →ₗ[k] k)).symm)
        (toConv μ) (Hopf.Dual.eval k A Λ) upper lower ε =
      codeValue b Λ μ lower upper ε :=
  codeValue_dual b Λ μ lower upper ε hl hu

end CodeDuality

section CodeIntegral

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
variable {ι : Type*} [Fintype ι]

/-- Value (real projective three-space). For a left integral `Λ` in a finite-dimensional
involutory Hopf algebra whose dimension is not zero in the field and a left integral `μ` on it
with `μ Λ = 1`, the code of one lower and one upper circle crossing twice, in the same order
along both circles and with equal signs, has the value `Tr(S)`, the trace of the antipode. -/
theorem codeValue_two_crossings_eq_trace_antipode (hS : Hopf.IsInvolutory k A)
    (hd : (finrank k A : k) ≠ 0) (b : Basis ι k A) {Λ : A} {μ : A →ₗ[k] k}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hμ : Hopf.IsLeftIntegralOn k μ) (h1 : μ Λ = 1) (e : ℤˣ) :
    codeValue b Λ μ [[0, 1]] [[0, 1]] (fun _ : Fin 2 => e) =
      LinearMap.trace k A (HopfAlgebra.antipode k) :=
  codeValue_pair_eq_trace_antipode hS hd b hΛ hμ h1 e

/-- Property (the base points of the upper circles are harmless). For a left integral `μ` on a
finite-dimensional involutory Hopf algebra whose dimension is not zero in the field, the value
of a code does not change when the list of the crossings of an upper circle is rotated, that
is, when the base point of the circle is moved across crossings. -/
theorem codeValue_rotate_upper_of_isLeftIntegralOn (hS : Hopf.IsInvolutory k A)
    (hd : (finrank k A : k) ≠ 0) {n : ℕ} (b : Basis (Fin n) k A) (Λ : A) {μ : A →ₗ[k] k}
    (hμ : Hopf.IsLeftIntegralOn k μ) {c : ℕ} (lower u₁ u₂ : List (List (Fin c)))
    (w : List (Fin c)) (r : ℕ) (ε : Fin c → ℤˣ) :
    codeValue b Λ μ lower (u₁ ++ w.rotate r :: u₂) ε =
      codeValue b Λ μ lower (u₁ ++ w :: u₂) ε :=
  codeValue_rotate_upper_of_isInvolutory hS hd b Λ hμ lower u₁ u₂ w r ε

/-- Property (the base points of the lower circles are harmless). For a left integral `Λ` in a
finite-dimensional involutory Hopf algebra whose dimension is not zero in the field, the value
of a code does not change when the list of the crossings of a lower circle is rotated. -/
theorem codeValue_rotate_lower_of_isLeftIntegral (hS : Hopf.IsInvolutory k A)
    (hd : (finrank k A : k) ≠ 0) {n : ℕ} (b : Basis (Fin n) k A) {Λ : A}
    (hΛ : Hopf.IsLeftIntegral k Λ) (μ : A →ₗ[k] k) {c : ℕ} (l₁ l₂ : List (List (Fin c)))
    (w : List (Fin c)) (r : ℕ) (upper : List (List (Fin c))) (ε : Fin c → ℤˣ) :
    codeValue b Λ μ (l₁ ++ w.rotate r :: l₂) upper ε =
      codeValue b Λ μ (l₁ ++ w :: l₂) upper ε :=
  codeValue_rotate_lower_of_isInvolutory hS hd b hΛ μ l₁ l₂ w r upper ε

end CodeIntegral

section CodeGroupAlgebra

variable {k G : Type*} [CommSemiring k] [Group G] [DecidableEq G]
variable {X : Type*}

/-- Example (group algebras). For the group algebra of a finite group `G`, with the sum of the
group on the lower circles and the coefficient of the unit on the upper circles, the value of a
code whose lower circles all have a crossing is the number of ways of attaching an element of
`G` to every crossing so that the element is constant along every lower circle and the product
along every upper circle, of the elements or their inverses according to the signs, is `1`. -/
theorem codeValue_groupAlgebra [Fintype G] [Fintype X] [DecidableEq X] (lower upper : List (List X))
    (ε : X → ℤˣ) (hl : ∀ c ∈ lower, c ≠ []) :
    codeValue (MonoidAlgebra.basis G k) (Hopf.groupSum k G) (Hopf.coeffOne k G) lower upper ε =
      ((Finset.univ.filter fun a : X → G =>
          (∀ c ∈ lower, ∀ x ∈ c, ∀ y ∈ c, a x = a y) ∧
            ∀ c ∈ upper, (c.map fun x => a x ^ ((ε x : ℤˣ) : ℤ)).prod = 1).card : k) :=
  codeValue_groupAlgebra_eq_card lower upper ε hl

/-- Example (lens spaces). For the group algebra of a finite group, the code of the genus one
diagram of the lens space `L(p, 1)`, one lower and one upper circle crossing `p ≥ 1` times with
all signs `1`, has as value the number of elements `g` of the group with `g ^ p = 1`, that is,
the number of homomorphisms from the cyclic group of order `p` to the group. -/
theorem codeValue_groupAlgebra_lens [Fintype G] (p : ℕ) (hp : p ≠ 0) :
    codeValue (MonoidAlgebra.basis G k) (Hopf.groupSum k G) (Hopf.coeffOne k G)
        [List.finRange p] [List.finRange p] (fun _ : Fin p => 1) =
      ((Finset.univ.filter fun g : G => g ^ p = 1).card : k) :=
  codeValue_groupAlgebra_finRange_eq_card p hp

/-- Value. For the group algebra of a finite group `G`, with the sum of the group and the
coefficient of the unit, the code of two crossings of equal sign met by one lower and one upper
circle has as value the number of `g` in `G` with `g ^ 2 = 1`, whichever the common sign. -/
theorem codeValue_groupAlgebra_two_crossings (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (e : ℤˣ) :
    codeValue (MonoidAlgebra.basis G ℚ) (Hopf.groupSum ℚ G) (Hopf.coeffOne ℚ G)
        [[(0 : Fin 2), 1]] [[(0 : Fin 2), 1]] (fun _ => e) =
      ((Finset.univ.filter fun g : G => g ^ 2 = 1).card : ℚ) := by
  rw [codeValue_groupAlgebra _ _ _ (by simp)]
  congr 1
  have he : ∀ g : G, g ^ ((e : ℤˣ) : ℤ) * g ^ ((e : ℤˣ) : ℤ) = 1 ↔ g ^ 2 = 1 := by
    intro g
    rcases Int.units_eq_one_or e with rfl | rfl
    · simp [sq]
    · simp [sq, ← mul_inv_rev]
  refine Finset.card_nbij' (fun a => a 0) (fun g _ => g) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, forall_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one] at ha ⊢
    rw [← he]
    have h01 : a 1 = a 0 := ha.1.2.1
    rw [h01] at ha
    exact ha.2
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, forall_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hg ⊢
    exact (he g).2 hg
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, forall_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one] at ha
    funext x
    fin_cases x
    · rfl
    · exact ha.1.2.1.symm
  · intro g _
    rfl

/-- Value. For the group of order two, the code of the standard diagram of real projective
space `L(2, 1)` has the value `2`, while the codes of the 3-sphere have the value `1`. -/
theorem codeValue_groupAlgebra_projectiveSpace :
    codeValue (MonoidAlgebra.basis (Equiv.Perm (Fin 2)) ℚ)
        (Hopf.groupSum ℚ (Equiv.Perm (Fin 2))) (Hopf.coeffOne ℚ (Equiv.Perm (Fin 2)))
        [List.finRange 2] [List.finRange 2] (fun _ : Fin 2 => 1) = 2 := by
  rw [codeValue_groupAlgebra_lens 2 two_ne_zero]
  have : (Finset.univ.filter fun g : Equiv.Perm (Fin 2) => g ^ 2 = 1).card = 2 := by
    decide
  rw [this]
  norm_num

/-- Value (group algebras, a cancelling pair). For the group algebra of a finite group `G`, with
the sum of the group and the coefficient of the unit, the code of two crossings of opposite
signs met by one lower and one upper circle has the value `|G|`: the antipode at the negative
crossing turns the condition `g * g = 1` of two crossings of equal sign into `g⁻¹ * g = 1`. -/
theorem codeValue_groupAlgebra_cancelling_pair (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    codeValue (MonoidAlgebra.basis G ℚ) (Hopf.groupSum ℚ G) (Hopf.coeffOne ℚ G)
        [[(0 : Fin 2), 1]] [[(0 : Fin 2), 1]] ![-1, 1] = (Fintype.card G : ℚ) := by
  rw [codeValue_cancelling_pair, Hopf.counit_groupSum, Hopf.coeffOne_apply,
    MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_one]

/-- Value. For the symmetric group on three letters the cancelling pair has the value `6`, and
the two crossings of equal sign have the value `4`: the sign of a crossing matters. -/
theorem codeValue_groupAlgebra_perm_three_signs :
    codeValue (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ) (Hopf.groupSum ℚ (Equiv.Perm (Fin 3)))
        (Hopf.coeffOne ℚ (Equiv.Perm (Fin 3))) [[(0 : Fin 2), 1]] [[(0 : Fin 2), 1]] ![-1, 1] = 6 ∧
      codeValue (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ)
        (Hopf.groupSum ℚ (Equiv.Perm (Fin 3))) (Hopf.coeffOne ℚ (Equiv.Perm (Fin 3)))
        [[(0 : Fin 2), 1]] [[(0 : Fin 2), 1]] ![1, 1] = 4 := by
  constructor
  · rw [codeValue_groupAlgebra_cancelling_pair]
    simp [Fintype.card_perm, Nat.factorial]
  · have h : (![1, 1] : Fin 2 → ℤˣ) = fun _ => 1 := by
      funext i; fin_cases i <;> rfl
    rw [h, codeValue_groupAlgebra_two_crossings]
    have : (Finset.univ.filter fun g : Equiv.Perm (Fin 3) => g ^ 2 = 1).card = 4 := by decide
    rw [this]
    norm_num

end CodeGroupAlgebra

section FingerGroupAlgebra

/-- Value (the sign rule matters). For the group algebra of a finite group `G`, with the sum of
the group and the coefficient of the unit, the three crossings of the finger diagram read with
all signs `1` have as value the number of `g` in `G` with `g ^ 3 = 1`: without the antipode at
the middle crossing nothing cancels. -/
theorem codeValue_groupAlgebra_three_crossings_pos (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] :
    codeValue (MonoidAlgebra.basis G ℚ) (Hopf.groupSum ℚ G) (Hopf.coeffOne ℚ G)
        [[(0 : Fin 3), 1, 2]] [[(2 : Fin 3), 1, 0]] (fun _ => 1) =
      ((Finset.univ.filter fun g : G => g ^ 3 = 1).card : ℚ) := by
  rw [codeValue_groupAlgebra _ _ _ (by simp)]
  congr 1
  refine Finset.card_nbij' (fun a => a 0) (fun g _ => g) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, forall_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Units.val_one, zpow_one] at ha ⊢
    have h01 : a 1 = a 0 := ha.1.2.1.1
    have h02 : a 2 = a 0 := ha.1.2.2.1
    have h := ha.2
    rw [h01, h02] at h
    rw [pow_succ, pow_two, mul_assoc]
    exact h
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, forall_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Units.val_one, zpow_one] at hg ⊢
    rw [pow_succ, pow_two, mul_assoc] at hg
    exact hg
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, forall_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one] at ha
    funext x
    fin_cases x
    · rfl
    · exact ha.1.1.1
    · exact ha.1.1.2
  · intro g _
    rfl

/-- Value. For the symmetric group on three letters the code of the finger diagram of the
3-sphere, with its signs `1, -1, 1`, has the value `1` of the 3-sphere, while the same three
crossings read with all signs `1` give `3`: a rule without the antipode at the negative
crossings would give the two diagrams of the 3-sphere different values. -/
theorem codeValue_groupAlgebra_finger_perm_three :
    codeValue (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ)
        (Hopf.groupSum ℚ (Equiv.Perm (Fin 3))) (Hopf.coeffOne ℚ (Equiv.Perm (Fin 3)))
        [[(0 : Fin 3), 1, 2]] [[(2 : Fin 3), 1, 0]] ![1, -1, 1] = 1 ∧
    codeValue (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ)
        (Hopf.groupSum ℚ (Equiv.Perm (Fin 3))) (Hopf.coeffOne ℚ (Equiv.Perm (Fin 3)))
        [[(0 : Fin 3), 1, 2]] [[(2 : Fin 3), 1, 0]] (fun _ => 1) = 3 := by
  refine ⟨?_, ?_⟩
  · rw [codeValue_finger_of_isInvolutory Hopf.isInvolutory_groupAlgebra]
    exact Hopf.groupSum_coeff (1 : Equiv.Perm (Fin 3))
  · rw [codeValue_groupAlgebra_three_crossings_pos]
    have hc : (Finset.univ.filter fun g : Equiv.Perm (Fin 3) => g ^ 3 = 1).card = 3 := by
      decide
    rw [hc]
    norm_num

end FingerGroupAlgebra

section CodeConnectedSum

/-- Value (connected sum of two real projective spaces). For the group algebra of a finite
group `G` the code of the connected sum of two standard diagrams of real projective
three-space, two lower and two upper circles with two crossings on each pair, has as value the
square of the number of `g` with `g ^ 2 = 1`: the number of homomorphisms to `G` from the free
product of two groups of order two, the fundamental group of the connected sum. -/
theorem codeValue_groupAlgebra_projectiveSpace_connected_sum (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] :
    codeValue (MonoidAlgebra.basis G ℚ) (Hopf.groupSum ℚ G) (Hopf.coeffOne ℚ G)
        [[Sum.inl (0 : Fin 2), Sum.inl 1], [Sum.inr (0 : Fin 2), Sum.inr 1]]
        [[Sum.inl (0 : Fin 2), Sum.inl 1], [Sum.inr (0 : Fin 2), Sum.inr 1]] (fun _ => 1) =
      ((Finset.univ.filter fun g : G => g ^ 2 = 1).card : ℚ) ^ 2 := by
  have h := codeValue_sum (MonoidAlgebra.basis G ℚ) (Hopf.groupSum ℚ G) (Hopf.coeffOne ℚ G)
    [[(0 : Fin 2), 1]] [[(0 : Fin 2), 1]] (fun _ => 1) [[(0 : Fin 2), 1]] [[(0 : Fin 2), 1]]
    (fun _ => 1)
  rw [codeValue_groupAlgebra_two_crossings G 1] at h
  rw [pow_two, ← h]
  congr 1
  funext z
  cases z <;> rfl

end CodeConnectedSum

section CodeTensorProduct

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B] [HopfAlgebra k A]
  [HopfAlgebra k B]
variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [Fintype X] [DecidableEq X]

/-- Property (tensor products of Hopf algebras). For the tensor product of two Hopf algebras,
with the tensor product of the two elements on the lower circles, the tensor product of the two
forms on the upper circles and the tensor product of the two bases, the value of a code is the
product of its values for the two Hopf algebras. -/
theorem codeValue_tensorProduct (bA : Basis ι k A) (bB : Basis κ k B) (ΛA : A) (ΛB : B)
    (μA : A →ₗ[k] k) (μB : B →ₗ[k] k) (lower upper : List (List X)) (ε : X → ℤˣ) :
    codeValue (bA.tensorProduct bB) (ΛA ⊗ₜ[k] ΛB) (dualDistrib k A B (μA ⊗ₜ μB)) lower upper ε =
      codeValue bA ΛA μA lower upper ε * codeValue bB ΛB μB lower upper ε :=
  codeValue_tmul bA bB ΛA ΛB μA μB lower upper ε

end CodeTensorProduct

section CodeCocommutative

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- Property (cocommutative Hopf algebras). For a cocommutative Hopf algebra, such as a group
algebra, the value of a code does not change when the lists of the lower circles are reversed:
the order of the tensor factors of an iterated coproduct does not matter. -/
theorem codeValue_reverse_lower_of_isCocomm (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k)
    (lower upper : List (List X)) (ε : X → ℤˣ) :
    codeValue b Λ μ (lower.map List.reverse) upper ε = codeValue b Λ μ lower upper ε :=
  codeValue_map_reverse_of_isCocomm b Λ μ lower upper ε

end CodeCocommutative

section CodeSource

/-- Example (the source's tensors for a group algebra). Put on every lower circle the sum of a
finite group `G`, on every upper circle the trace of left multiplication, whose product tensor
is `|G|` when the product of the indices is `1`, and the antipode on the crossings of sign
`-1`. The value of a code whose lower circles all have a crossing is `|G|` to the number of
upper circles times the number of ways of attaching an element of `G` to every lower circle so
that along every upper circle the product of the elements or of their inverses, according to
the signs, is `1`. -/
theorem codeValue_groupAlgebra_trace {k G X : Type*} [CommSemiring k] [Group G] [DecidableEq G]
    [Fintype G] [Fintype X] [DecidableEq X] (lower upper : List (List X)) (ε : X → ℤˣ)
    (hl : ∀ c ∈ lower, c ≠ []) :
    codeValue (MonoidAlgebra.basis G k) (Hopf.groupSum k G)
        ((LinearMap.trace k (MonoidAlgebra k G)).comp (LinearMap.mul k (MonoidAlgebra k G)))
        lower upper ε =
      (Fintype.card G : k) ^ upper.length *
        ((Finset.univ.filter fun a : X → G =>
          (∀ c ∈ lower, ∀ x ∈ c, ∀ y ∈ c, a x = a y) ∧
            ∀ c ∈ upper, (c.map fun x => a x ^ ((ε x : ℤˣ) : ℤ)).prod = 1).card : k) := by
  have htr : (LinearMap.trace k (MonoidAlgebra k G)).comp (LinearMap.mul k (MonoidAlgebra k G)) =
      (Fintype.card G : k) • Hopf.coeffOne k G := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, ← trace_mulLeft_groupAlgebra]
    rfl
  rw [htr, ← codeValue_groupAlgebra lower upper ε hl]
  have h := codeValue_smul (MonoidAlgebra.basis G k) 1 (Fintype.card G : k) (Hopf.groupSum k G)
    (Hopf.coeffOne k G) lower upper ε
  rw [one_smul, one_pow, one_mul] at h
  exact h

/-- Property (the source's rule at the crossings). For an involutory Hopf algebra, the
contraction with one element `Λ` on all lower circles, one form `μ` on all upper circles and
the power `S ^ n x` of the antipode at every crossing `x` is the value of the code whose
crossing `x` has the sign `(-1) ^ n x`: only the parity of the exponent matters. -/
theorem contraction_antipode_pow {k H ι X : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
    [Fintype ι] [Fintype X] [DecidableEq X] (hS : Hopf.IsInvolutory k H) (b : Basis ι k H)
    (Λ : H) (μ : H →ₗ[k] k) (lower upper : List (List X)) (n : X → ℕ) :
    contraction b (lower.map fun c => (Λ, c)) (upper.map fun c => (μ, c))
        (fun x => (HopfAlgebra.antipode k : H →ₗ[k] H) ^ n x) =
      codeValue b Λ μ lower upper (fun x => (-1) ^ n x) := by
  have h2 : (HopfAlgebra.antipode k : H →ₗ[k] H) ^ 2 = 1 := by
    refine LinearMap.ext fun x => ?_
    rw [pow_two, Module.End.mul_apply, Module.End.one_apply]
    exact hS x
  unfold codeValue
  congr 1
  funext x
  rcases Nat.even_or_odd (n x) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have he : ((-1 : ℤˣ)) ^ n x = 1 := by rw [hm, ← two_mul, pow_mul]; simp
    rw [if_pos he, hm, ← two_mul, pow_mul, h2, one_pow]
    rfl
  · have he : ¬ ((-1 : ℤˣ)) ^ n x = 1 := by
      rw [hm, pow_succ, pow_mul]
      simp
    rw [if_neg he, hm, pow_succ, pow_mul, h2, one_pow, one_mul]

end CodeSource

end CodeTests

/-! ### The relation -/

section General

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Property. A Hopf algebra with a value on some manifold is involutory. -/
theorem IsValue.isInvolutory {o : Manifold.Orientation I M} {z : k} (h : IsValue k A o z) :
    Hopf.IsInvolutory k A :=
  h.1

/-- Property. The dimension of a Hopf algebra with a value on some manifold is not zero in the
field. -/
theorem IsValue.finrank_ne_zero {o : Manifold.Orientation I M} {z : k} (h : IsValue k A o z) :
    (finrank k A : k) ≠ 0 :=
  h.2.1

/-- Property. A Hopf algebra with a value on some manifold is unimodular. -/
theorem IsValue.isUnimodular {o : Manifold.Orientation I M} {z : k} (h : IsValue k A o z) :
    Hopf.IsUnimodular k A :=
  Hopf.isUnimodular_of_isInvolutory h.isInvolutory h.finrank_ne_zero

/-- Property. A Hopf algebra with a value on some manifold is a semisimple algebra. -/
theorem IsValue.isSemisimpleRing {o : Manifold.Orientation I M} {z : k} (h : IsValue k A o z) :
    IsSemisimpleRing A :=
  Hopf.isSemisimpleRing_of_involutive h.isInvolutory h.finrank_ne_zero

/-- Property. A manifold with a value is connected, and in particular not empty: it is the
union of two handlebodies glued along their connected boundary. -/
theorem IsValue.connectedSpace {o : Manifold.Orientation I M} {z : k} (h : IsValue k A o z) :
    ConnectedSpace M := by
  obtain ⟨-, -, -, -, -, Λ, μ, -, -, -, n, b, g, H₁, H₂, α, β, c, lower, upper, ε, hcode, -⟩ := h
  exact hcode.1.isHeegaardSplitting.connectedSpace

/-- Non-example. A manifold that is not connected has no value; the empty manifold has none. -/
theorem not_isValue_of_not_connectedSpace (h : ¬ ConnectedSpace M)
    (o : Manifold.Orientation I M) (z : k) : ¬ IsValue k A o z :=
  fun hz => h hz.connectedSpace

/-- Non-example. A manifold whose dimension is not three has no value. -/
theorem not_isValue_of_finrank_ne_three (h : finrank ℝ E ≠ 3) (o : Manifold.Orientation I M)
    (z : k) : ¬ IsValue k A o z :=
  fun hz => h hz.2.2.1

/-- Non-example. A manifold that is not compact has no value. -/
theorem not_isValue_of_not_compactSpace (h : ¬ CompactSpace M) (o : Manifold.Orientation I M)
    (z : k) : ¬ IsValue k A o z :=
  fun hz => h hz.2.2.2.1

/-- Non-example. A manifold with a boundary point has no value. -/
theorem not_isValue_of_mem_boundary {x : M} (h : x ∈ I.boundary M)
    (o : Manifold.Orientation I M) (z : k) : ¬ IsValue k A o z := by
  intro hz
  have hb : BoundarylessManifold I M := hz.2.2.2.2.1
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h

/-- Property (the source's setting). Over a field of characteristic zero the condition on the
dimension holds by itself, and the definition reads as in the source: the Hopf algebra is
involutory, the manifold is closed of dimension three, and the scalar is the value of a code of
a Heegaard diagram for a normalised pair of integrals. -/
theorem isValue_iff_of_charZero [CharZero k] (o : Manifold.Orientation I M) (z : k) :
    IsValue k A o z ↔ Hopf.IsInvolutory k A ∧ finrank ℝ E = 3 ∧ CompactSpace M ∧
      BoundarylessManifold I M ∧ ∃ (Λ : A) (μ : A →ₗ[k] k),
        Hopf.IsLeftIntegral k Λ ∧ Hopf.IsLeftIntegralOn k μ ∧ μ Λ = 1 ∧
        ∃ (n : ℕ) (b : Basis (Fin n) k A) (g : ℕ) (H₁ H₂ : Set M) (α β : Fin g → Circle → M)
          (c : ℕ) (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ),
          Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε ∧
          z = codeValue b Λ μ (List.ofFn lower) (List.ofFn upper) ε := by
  have hA : Nontrivial A := ⟨⟨1, 0, fun h => by
    simpa using congrArg (Coalgebra.counit (R := k) (A := A)) h⟩⟩
  have hd : (finrank k A : k) ≠ 0 := Nat.cast_ne_zero.2 (finrank_pos (R := k) (M := A)).ne'
  constructor
  · rintro ⟨hS, -, h⟩
    exact ⟨hS, h⟩
  · rintro ⟨hS, h⟩
    exact ⟨hS, hd, h⟩

/-- Property (two-sided integrals). In the setting of the definition, a scalar is a value
exactly when it is the value of a code of a Heegaard diagram for an element `Λ` which is a left
and a right integral in `A` and a form `μ` which is a left and a right integral on `A`, with
`μ Λ = 1`. -/
theorem isValue_iff_twoSided (hS : Hopf.IsInvolutory k A) (hd : (finrank k A : k) ≠ 0)
    (h3 : finrank ℝ E = 3) [CompactSpace M] [BoundarylessManifold I M]
    (o : Manifold.Orientation I M) (z : k) :
    IsValue k A o z ↔ ∃ (Λ : A) (μ : A →ₗ[k] k),
      (Hopf.IsLeftIntegral k Λ ∧ Hopf.IsRightIntegral k Λ) ∧
      (Hopf.IsLeftIntegralOn k μ ∧ Hopf.IsRightIntegralOn k μ) ∧ μ Λ = 1 ∧
      ∃ (n : ℕ) (b : Basis (Fin n) k A) (g : ℕ) (H₁ H₂ : Set M) (α β : Fin g → Circle → M)
        (c : ℕ) (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ),
        Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε ∧
        z = codeValue b Λ μ (List.ofFn lower) (List.ofFn upper) ε := by
  constructor
  · rintro ⟨-, -, -, -, -, Λ, μ, hΛ, hμ, h1, hcode⟩
    exact ⟨Λ, μ, ⟨hΛ, (Hopf.isLeftIntegral_iff_isRightIntegral_of_isInvolutory hS hd Λ).1 hΛ⟩,
      ⟨hμ, (Hopf.isLeftIntegralOn_iff_isRightIntegralOn_of_isInvolutory hS hd μ).1 hμ⟩, h1,
      hcode⟩
  · rintro ⟨Λ, μ, ⟨hΛ, -⟩, ⟨hμ, -⟩, h1, hcode⟩
    exact ⟨hS, hd, h3, inferInstance, inferInstance, Λ, μ, hΛ, hμ, h1, hcode⟩

/-- Property (the choices of integrals and basis are harmless). In the setting of the
definition, fix a left integral `Λ₀` in `A`, a left integral `μ₀` on `A` with `μ₀ Λ₀ = 1` and a
basis `b₀`. Then the values are exactly the values of the codes of Heegaard diagrams computed
with `Λ₀`, `μ₀` and `b₀`. -/
theorem isValue_iff_of_integrals (hS : Hopf.IsInvolutory k A) (hd : (finrank k A : k) ≠ 0)
    (h3 : finrank ℝ E = 3) [CompactSpace M] [BoundarylessManifold I M]
    {Λ₀ : A} {μ₀ : A →ₗ[k] k} (hΛ : Hopf.IsLeftIntegral k Λ₀)
    (hμ : Hopf.IsLeftIntegralOn k μ₀) (h1 : μ₀ Λ₀ = 1) {n₀ : ℕ} (b₀ : Basis (Fin n₀) k A)
    (o : Manifold.Orientation I M) (z : k) :
    IsValue k A o z ↔ ∃ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin g → Circle → M) (c : ℕ)
      (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ),
      Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε ∧
      z = codeValue b₀ Λ₀ μ₀ (List.ofFn lower) (List.ofFn upper) ε := by
  have hΛ0 : Λ₀ ≠ 0 := by
    rintro rfl
    simp at h1
  have hμ0 : μ₀ ≠ 0 := by
    rintro rfl
    simp at h1
  constructor
  · rintro ⟨-, -, -, -, -, Λ, μ, hl, hm, h2, n, b, g, H₁, H₂, α, β, c, lower, upper, ε, hcode,
      rfl⟩
    refine ⟨g, H₁, H₂, α, β, c, lower, upper, ε, hcode, ?_⟩
    obtain ⟨r, rfl⟩ := hΛ.exists_eq_smul hΛ0 hl
    obtain ⟨s, rfl⟩ := hμ.exists_eq_smul hμ0 hm
    have hrs : r * s = 1 := by
      rw [LinearMap.smul_apply, map_smul, h1] at h2
      simpa [mul_comm] using h2
    rw [codeValue_smul, List.length_ofFn, List.length_ofFn, ← mul_pow, hrs, one_pow, one_mul]
    exact codeValue_eq_of_basis _ _ _ _ _ _ _ hcode.count_lower hcode.count_upper
  · rintro ⟨g, H₁, H₂, α, β, c, lower, upper, ε, hcode, rfl⟩
    exact ⟨hS, hd, h3, inferInstance, inferInstance, Λ₀, μ₀, hΛ, hμ, h1, n₀, b₀, g, H₁, H₂, α,
      β, c, lower, upper, ε, hcode, rfl⟩

/-- Property (duality). For an involutory Hopf algebra whose dimension is not zero in the field,
the dual Hopf algebra has the same values as the Hopf algebra, on every oriented manifold. -/
theorem isValue_dualHopfAlgebra_iff (hS : Hopf.IsInvolutory k A) (hd : (finrank k A : k) ≠ 0)
    (o : Manifold.Orientation I M) (z : k) :
    IsValue k (Hopf.dualHopfAlgebra k A) o z ↔ IsValue k A o z :=
  isValue_dual_iff_of_isInvolutory hS hd o z

/-- Property (tensor products of Hopf algebras, on one diagram). If `zA` is a value of `M` for
`A` and `B` has a value on `M`, then `B` has a value `z` on `M`, the one that the diagram of
`zA` gives, such that `zA * z` is a value of `M` for the tensor product of `A` and `B`. -/
theorem IsValue.exists_isValue_tensorProduct {B : Type*} [Ring B] [HopfAlgebra k B]
    [FiniteDimensional k B] {o : Manifold.Orientation I M} {zA zB : k}
    (hA : IsValue k A o zA) (hB : IsValue k B o zB) :
    ∃ z, IsValue k B o z ∧ IsValue k (TensorProduct k A B) o (zA * z) :=
  hA.exists_isValue_mul hB

/-- Property (multiplicative under tensor products of Hopf algebras). If `zA` is a value of `M`
for `A` and `zB` is the only value of `M` for `B`, then `zA * zB` is a value of `M` for the
tensor product of `A` and `B`. That a manifold has only one value is the invariance theorem,
which is not proved here; it is a hypothesis of this test. -/
theorem IsValue.tensorProduct_of_forall_eq {B : Type*} [Ring B] [HopfAlgebra k B]
    [FiniteDimensional k B] {o : Manifold.Orientation I M} {zA zB : k}
    (hA : IsValue k A o zA) (hB : IsValue k B o zB) (hu : ∀ z, IsValue k B o z → z = zB) :
    IsValue k (TensorProduct k A B) o (zA * zB) :=
  hA.mul_of_forall_eq hB hu

/-- Property (orientation reversal). The values of the manifold with the opposite orientation
are the values of the manifold for the co-opposite Hopf algebra `Hopf.Cop k A`: the algebra `A`
with the two legs of its coproduct exchanged. Reversing the orientation changes the signs of
all crossings; running the lower circles backwards changes them back and reverses the order of
the crossings on every lower circle. -/
theorem isValue_cop_iff (o : Manifold.Orientation I M) (z : k) :
    IsValue k (Hopf.Cop k A) o z ↔ IsValue k A (-o) z :=
  isValue_cop_iff_neg_orientation o z

/-- Property (orientation, cocommutative Hopf algebras). For a cocommutative Hopf algebra the
values do not depend on the orientation of the manifold. -/
theorem isValue_neg_iff_of_isCocomm [Coalgebra.IsCocomm k A] (o : Manifold.Orientation I M)
    (z : k) : IsValue k A (-o) z ↔ IsValue k A o z :=
  isValue_neg_orientation_iff_of_isCocomm o z

/-- Property (orientation, group algebras). For the group algebra of a finite group the values
do not depend on the orientation of the manifold. -/
theorem isValue_neg_iff_groupAlgebra (G : Type*) [Group G] [Finite G]
    (o : Manifold.Orientation I M) (z : k) :
    IsValue k (MonoidAlgebra k G) (-o) z ↔ IsValue k (MonoidAlgebra k G) o z :=
  isValue_neg_orientation_iff_of_isCocomm o z

end General

section CodeUnique

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [T2Space M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Property (the code is harmless). In the setting of the definition, on a manifold modelled on
a normed space, fix a normalised pair of integrals and a basis. A scalar is a value exactly when
some Heegaard diagram has a code and every code of this diagram has the scalar as its value:
the names of the crossings, the angles and the straightening maps which a code hides do not
matter, and the signs of the crossings are determined by the diagram. -/
theorem isValue_iff_forall_code (hS : Hopf.IsInvolutory k A) (hd : (finrank k A : k) ≠ 0)
    (h3 : finrank ℝ E = 3) [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, E) M]
    {Λ₀ : A} {μ₀ : A →ₗ[k] k} (hΛ : Hopf.IsLeftIntegral k Λ₀)
    (hμ : Hopf.IsLeftIntegralOn k μ₀) (h1 : μ₀ Λ₀ = 1) {n₀ : ℕ} (b₀ : Basis (Fin n₀) k A)
    (o : Manifold.Orientation 𝓘(ℝ, E) M) (z : k) :
    IsValue k A o z ↔ ∃ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin g → Circle → M),
      (∃ (c : ℕ) (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ),
        Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε) ∧
      ∀ (c : ℕ) (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ),
        Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε →
          z = codeValue b₀ Λ₀ μ₀ (List.ofFn lower) (List.ofFn upper) ε := by
  rw [isValue_iff_of_integrals hS hd h3 hΛ hμ h1 b₀ o z]
  constructor
  · rintro ⟨g, H₁, H₂, α, β, c, lower, upper, ε, hcode, rfl⟩
    exact ⟨g, H₁, H₂, α, β, ⟨c, lower, upper, ε, hcode⟩, fun c' lower' upper' ε' hcode' =>
      (codeValue_eq_of_isHeegaardCode hcode hcode' b₀ Λ₀ μ₀).symm⟩
  · rintro ⟨g, H₁, H₂, α, β, ⟨c, lower, upper, ε, hcode⟩, hall⟩
    exact ⟨g, H₁, H₂, α, β, c, lower, upper, ε, hcode, hall c lower upper ε hcode⟩

end CodeUnique

section Sphere

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

/-- Example (the 3-sphere). For a finite-dimensional involutory Hopf algebra whose dimension is
not zero in the field, the 3-sphere has the value `1`, for each of its orientations: the two
closed hemispheres form a Heegaard splitting of genus zero, whose diagram has no circles. -/
theorem isValue_sphere (hS : Hopf.IsInvolutory k A) (hd : (finrank k A : k) ≠ 0)
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsValue k A o 1 := by
  classical
  obtain ⟨Λ, μ, hΛ, -, hμ, -, -, -, h1⟩ := Hopf.exists_integral_pair_of_involutive hS hd
  have hsplit := Manifold3.isHeegaardSplitting_hemispheres
    (E := EuclideanSpace ℝ (Fin 4)) (by simp) (EuclideanSpace.single 0 1) (by simp)
  refine ⟨hS, hd, by simp, inferInstance, inferInstance, Λ, μ, hΛ, hμ, h1, finrank k A,
    finBasis k A, 0, _, _, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0, Fin.elim0,
    hsplit.isHeegaardCode_zero o _ _ _ _ _, ?_⟩
  simp [codeValue, contraction, circleWeight]

/-- Value (the 3-sphere, genus one). The 3-sphere has a Heegaard diagram of genus one with one
crossing of sign `1` for the standard orientation: the two solid tori bounded by the Clifford
torus of the unit sphere of `ℝ⁴`, with a meridian of each
(`Manifold3.isHeegaardCode_clifford_exp_pi`). For a normalised pair of integrals the value of
its code is a value of the invariant, and it is `μ(Λ) = 1`, the value of the diagram of genus
zero. -/
theorem isValue_sphere_genus_one (hS : Hopf.IsInvolutory k A) (hd : (finrank k A : k) ≠ 0)
    {n : ℕ} (b : Basis (Fin n) k A) {Λ : A} {μ : A →ₗ[k] k} (hΛ : Hopf.IsLeftIntegral k Λ)
    (hμ : Hopf.IsLeftIntegralOn k μ) (h1 : μ Λ = 1) :
    (∃ (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsHeegaardCode (Manifold.sphereOrientation 3) H₁ H₂ α β
        (fun _ => [(0 : Fin 1)]) (fun _ => [(0 : Fin 1)]) (fun _ => 1)) ∧
    IsValue k A (Manifold.sphereOrientation 3)
      (codeValue b Λ μ [[(0 : Fin 1)]] [[(0 : Fin 1)]] (fun _ => 1)) ∧
    codeValue b Λ μ [[(0 : Fin 1)]] [[(0 : Fin 1)]] (fun _ => 1) = 1 := by
  obtain ⟨α, β, hα, hβ⟩ := Manifold3.exists_clifford_circles (Circle.exp Real.pi)
    (Circle.exp Real.pi)
  have hα' : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0] := fun i u => by
    rw [hα, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div]
  have hβ' : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2] := fun j u => by
    rw [hβ, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div]
  have hcode := Manifold3.isHeegaardCode_clifford_exp_pi hα' hβ' (X := Fin 1)
  refine ⟨⟨_, _, α, β, hcode⟩, ⟨hS, hd, by simp, inferInstance, inferInstance, Λ, μ, hΛ, hμ,
    h1, n, b, 1, _, _, α, β, 1, _, _, _, hcode, rfl⟩, ?_⟩
  rw [← h1, ← codeValue_singleton_one b Λ μ]

end Sphere

section SphereCircle

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

/-- Value (the product of the 2-sphere and the circle). For a finite-dimensional involutory Hopf
algebra `A` whose dimension is not zero in the field, the product of the 2-sphere and the circle
has the value `dim A`, for each of its orientations. The equator of the sphere splits the
product into two solid tori, a Heegaard splitting of genus one, and the equators over two
different points of the circle form a Heegaard diagram without crossings. Its value is the
counit of `Λ` times `μ 1`, which is `dim A` for a normalised pair of integrals. -/
theorem isValue_sphere_prod_circle (hS : Hopf.IsInvolutory k A) (hd : (finrank k A : k) ≠ 0)
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) :
    IsValue k A o (finrank k A : k) := by
  classical
  obtain ⟨Λ, μ, hΛ, -, hμ, -, hε, hμ1, h1⟩ := Hopf.exists_integral_pair_of_involutive hS hd
  obtain ⟨α, hα₁, hα₂⟩ := Manifold3.exists_sphereCircle_equator 1
  obtain ⟨β, hβ₁, hβ₂⟩ := Manifold3.exists_sphereCircle_equator (Circle.exp Real.pi)
  have hab : (1 : Circle) ≠ Circle.exp Real.pi := fun h => by
    have h2 := congrArg (fun u : Circle => (u : ℂ)) h
    simp at h2
    norm_num at h2
  refine ⟨hS, hd, by simp, inferInstance, inferInstance, Λ, μ, hΛ, hμ, h1, finrank k A,
    finBasis k A, 1, _, _, α, β, 0, _, _, Fin.elim0,
    Manifold3.isHeegaardCode_sphereCircle hab o hα₁ hα₂ hβ₁ hβ₂ _, ?_⟩
  simp [codeValue, contraction, circleWeight, hε, hμ1]

end SphereCircle

section GroupAlgebra

/-- Example (group algebras). For the group algebra of a finite group over the rational numbers,
the 3-sphere has the value `1`, the number of homomorphisms from its trivial fundamental group
to the group. -/
theorem isValue_sphere_groupAlgebra (G : Type*) [Group G] [Fintype G]
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsValue ℚ (MonoidAlgebra ℚ G) o 1 := by
  refine isValue_sphere Hopf.isInvolutory_groupAlgebra ?_ o
  rw [finrank_eq_card_basis (MonoidAlgebra.basis G ℚ)]
  simp

/-- Value (group algebras, the product of the 2-sphere and the circle). For the group algebra of
a finite group `G` over the rational numbers, the product of the 2-sphere and the circle, with
the product of the standard orientations, has the value `|G|`: the number of homomorphisms from
its fundamental group `ℤ` to `G`. -/
theorem isValue_sphere_prod_circle_groupAlgebra (G : Type*) [Group G] [Fintype G] :
    IsValue ℚ (MonoidAlgebra ℚ G)
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) (Fintype.card G : ℚ) := by
  have hd : (finrank ℚ (MonoidAlgebra ℚ G) : ℚ) = Fintype.card G := by
    rw [finrank_eq_card_basis (MonoidAlgebra.basis G ℚ)]
  rw [← hd]
  refine isValue_sphere_prod_circle Hopf.isInvolutory_groupAlgebra ?_ _
  rw [hd]
  simp

/-- Property (group algebras). For the group algebra of a finite group over the rational
numbers, every value of every manifold is a positive integer: the contraction counts colourings
of the crossings by group elements, among them the trivial one, as the number of homomorphisms
from the fundamental group must. -/
theorem IsValue.exists_nat_of_groupAlgebra (G : Type*) [Group G] [Fintype G]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold I ∞ M] {o : Manifold.Orientation I M} {z : ℚ}
    (h : IsValue ℚ (MonoidAlgebra ℚ G) o z) : ∃ n : ℕ, 0 < n ∧ z = n := by
  classical
  have hc : CompactSpace M := h.2.2.2.1
  have hb : BoundarylessManifold I M := h.2.2.2.2.1
  have h1 : Hopf.coeffOne ℚ G (Hopf.groupSum ℚ G) = 1 := Hopf.groupSum_coeff 1
  obtain ⟨g, H₁, H₂, α, β, c, lower, upper, ε, hcode, rfl⟩ :=
    (isValue_iff_of_integrals h.isInvolutory h.finrank_ne_zero h.2.2.1
      Hopf.isLeftIntegral_groupSum Hopf.isLeftIntegralOn_coeffOne h1
      ((MonoidAlgebra.basis G ℚ).reindex (Fintype.equivFin G)) o z).1 h
  rw [codeValue_eq_of_basis _ (MonoidAlgebra.basis G ℚ) _ _ _ _ _ hcode.count_lower
    hcode.count_upper]
  exact exists_nat_codeValue_groupAlgebra _ _ _

end GroupAlgebra

section ProjectiveSpace

open Manifold3

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

/-- Value (real projective three-space). The images of the two solid tori bounded by the
Clifford torus of the 3-sphere form a Heegaard splitting of genus one of real projective
three-space, and the images of a lower and of an upper circle of the torus form a Heegaard
diagram whose circles cross twice. For the orientation coming from the standard orientation of
the sphere both crossings have sign `1`, and both circles meet them in the same order. So for a
normalised pair of integrals the value of the code with the identity at both crossings is a
value of the invariant, and for the opposite orientation the value of the code with the
antipode at both crossings. -/
theorem isValue_projectiveSpace_codeValue (hS : Hopf.IsInvolutory k A)
    (hd : (finrank k A : k) ≠ 0) {n : ℕ} (b : Basis (Fin n) k A) {Λ : A} {μ : A →ₗ[k] k}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hμ : Hopf.IsLeftIntegralOn k μ) (h1 : μ Λ = 1) :
    IsValue k A projectiveOrientation
        (codeValue b Λ μ [[(0 : Fin 2), 1]] [[(0 : Fin 2), 1]] fun _ => 1) ∧
      IsValue k A (-projectiveOrientation)
        (codeValue b Λ μ [[(0 : Fin 2), 1]] [[(0 : Fin 2), 1]] fun _ => -1) := by
  have hcode := isHeegaardCode_projectiveCover
  have hb : BoundarylessManifold (𝓡 3) (SphereQuotient Quaternion.signSubgroup) :=
    SphereQuotient.boundarylessManifold _
  exact ⟨⟨hS, hd, by simp, inferInstance, hb, Λ, μ, hΛ, hμ, h1, n, b, 1, _, _, _, _, 2, _, _,
    _, hcode, rfl⟩, ⟨hS, hd, by simp, inferInstance, hb, Λ, μ, hΛ, hμ, h1, n, b, 1, _, _, _, _,
    2, _, _, _, hcode.neg_orientation, rfl⟩⟩

/-- Value (real projective three-space). For a finite-dimensional involutory Hopf algebra whose
dimension is not zero in the field, real projective three-space has, for each of its
orientations, the value `Tr(S)`, the trace of the antipode: this is `∑ μ(Λ₁ Λ₂)`, the value of
the code of its diagram with two crossings. -/
theorem isValue_projectiveSpace (hS : Hopf.IsInvolutory k A) (hd : (finrank k A : k) ≠ 0)
    (o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)) :
    IsValue k A o (LinearMap.trace k A (HopfAlgebra.antipode k)) := by
  classical
  obtain ⟨Λ, μ, hΛ, -, hμ, -, -, -, h1⟩ := Hopf.exists_integral_pair_of_involutive hS hd
  have h := isValue_projectiveSpace_codeValue hS hd (finBasis k A) hΛ hμ h1
  rw [codeValue_pair_eq_trace_antipode hS hd _ hΛ hμ h1,
    codeValue_pair_eq_trace_antipode hS hd _ hΛ hμ h1] at h
  rcases o.eq_or_eq_neg_of_preconnectedSpace projectiveOrientation with rfl | rfl
  · exact h.1
  · exact h.2

/-- Value (real projective three-space, every code). Take a Heegaard diagram of real projective
three-space that has, for the orientation coming from the sphere, the code of two crossings
of sign `1` met in the same order by both circles, such as the standard diagram
(`Manifold3.isHeegaardCode_projectiveCover`). Then every code of this diagram has all signs
`1`, and its value for a normalised pair of integrals, a value of the invariant, is the trace
of the antipode: no code of this diagram carries a sign `-1`. -/
theorem isValue_projectiveSpace_of_isHeegaardCode (hS : Hopf.IsInvolutory k A)
    (hd : (finrank k A : k) ≠ 0) {n : ℕ} (b : Basis (Fin n) k A) {Λ : A} {μ : A →ₗ[k] k}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hμ : Hopf.IsLeftIntegralOn k μ) (h1 : μ Λ = 1)
    {H₁ H₂ : Set (SphereQuotient Quaternion.signSubgroup)}
    {α β : Fin 1 → Circle → SphereQuotient Quaternion.signSubgroup}
    (h0 : IsHeegaardCode projectiveOrientation H₁ H₂ α β (fun _ => [(0 : Fin 2), 1])
      (fun _ => [(0 : Fin 2), 1]) (fun _ => 1))
    {c : ℕ} {lower upper : Fin 1 → List (Fin c)} {ε : Fin c → ℤˣ}
    (h : IsHeegaardCode projectiveOrientation H₁ H₂ α β lower upper ε) :
    IsValue k A projectiveOrientation
        (codeValue b Λ μ (List.ofFn lower) (List.ofFn upper) ε) ∧
      (∀ x, ε x = 1) ∧
      codeValue b Λ μ (List.ofFn lower) (List.ofFn upper) ε =
        LinearMap.trace k A (HopfAlgebra.antipode k) := by
  have hb : BoundarylessManifold (𝓡 3) (SphereQuotient Quaternion.signSubgroup) :=
    SphereQuotient.boundarylessManifold _
  obtain ⟨e, -, -, hε⟩ := h.exists_equiv h0
  refine ⟨⟨hS, hd, by simp, inferInstance, hb, Λ, μ, hΛ, hμ, h1, n, b, 1, _, _, _, _, c, _, _,
    _, h, rfl⟩, fun x => (hε x).symm, ?_⟩
  rw [codeValue_eq_of_isHeegaardCode h0 h b Λ μ]
  exact codeValue_pair_eq_trace_antipode hS hd b hΛ hμ h1 1

/-- Value (group algebras, real projective three-space). For the group algebra of a finite
group `G` over the rational numbers, real projective three-space has, for each of its
orientations, the value `#{g : g ^ 2 = 1}`: the number of homomorphisms from its fundamental
group, of order two, to `G`. -/
theorem isValue_projectiveSpace_groupAlgebra (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)) :
    IsValue ℚ (MonoidAlgebra ℚ G) o ((Finset.univ.filter fun g : G => g ^ 2 = 1).card : ℚ) := by
  have hS : Hopf.IsInvolutory ℚ (MonoidAlgebra ℚ G) := Hopf.isInvolutory_groupAlgebra
  have hd : (finrank ℚ (MonoidAlgebra ℚ G) : ℚ) ≠ 0 := by
    rw [finrank_eq_card_basis (MonoidAlgebra.basis G ℚ)]
    simp
  have h1 : Hopf.coeffOne ℚ G (Hopf.groupSum ℚ G) = 1 := Hopf.groupSum_coeff 1
  have h := isValue_projectiveSpace_codeValue hS hd (finBasis ℚ (MonoidAlgebra ℚ G))
    Hopf.isLeftIntegral_groupSum Hopf.isLeftIntegralOn_coeffOne h1
  have hb : ∀ e : ℤˣ, codeValue (finBasis ℚ (MonoidAlgebra ℚ G)) (Hopf.groupSum ℚ G)
      (Hopf.coeffOne ℚ G) [[(0 : Fin 2), 1]] [[(0 : Fin 2), 1]] (fun _ => e) =
        ((Finset.univ.filter fun g : G => g ^ 2 = 1).card : ℚ) := fun e => by
    rw [codeValue_eq_of_basis _ (MonoidAlgebra.basis G ℚ) _ _ _ _ _ (by decide) (by decide),
      codeValue_groupAlgebra_two_crossings]
  rw [hb, hb] at h
  rcases o.eq_or_eq_neg_of_preconnectedSpace projectiveOrientation with rfl | rfl
  · exact h.1
  · exact h.2

/-- Value. For the group of order two, real projective three-space has the value `2`, for
each of its orientations, while the 3-sphere has the value `1`. -/
theorem isValue_projectiveSpace_groupAlgebra_perm_two
    (o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)) :
    IsValue ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 2))) o 2 := by
  have h := isValue_projectiveSpace_groupAlgebra (Equiv.Perm (Fin 2)) o
  have hc : (Finset.univ.filter fun g : Equiv.Perm (Fin 2) => g ^ 2 = 1).card = 2 := by
    decide
  rw [hc] at h
  exact_mod_cast h

/-- Value. For the symmetric group on three letters, real projective three-space has the value
`4`, for each of its orientations: the unit and the three transpositions. The 3-sphere has the
value `1` and the product of the 2-sphere and the circle the value `6`. -/
theorem isValue_projectiveSpace_groupAlgebra_perm_three
    (o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)) :
    IsValue ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) o 4 := by
  have h := isValue_projectiveSpace_groupAlgebra (Equiv.Perm (Fin 3)) o
  have hc : (Finset.univ.filter fun g : Equiv.Perm (Fin 3) => g ^ 2 = 1).card = 4 := by
    decide
  rw [hc] at h
  exact_mod_cast h

end ProjectiveSpace

section Finger

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

/-- Value (the 3-sphere, a diagram with crossings of both signs). The 3-sphere has a Heegaard
diagram of genus one whose two circles cross three times, with the signs `1, -1, 1` for the
standard orientation: on the Clifford torus of the unit sphere of `ℝ⁴`, push each circle of
the standard diagram across the other (`Manifold3.isHeegaardCode_finger`). The lower circle
reads the crossings `0, 1, 2`, the upper circle reads them `2, 1, 0`. For a normalised pair of
integrals the value of this code is a value of the invariant, and it is `1`, the value of the
diagrams of genus zero and one: the antipode at the negative crossing cancels two of the three
crossings. -/
theorem isValue_sphere_finger (hS : Hopf.IsInvolutory k A) (hd : (finrank k A : k) ≠ 0)
    {n : ℕ} (b : Basis (Fin n) k A) {Λ : A} {μ : A →ₗ[k] k} (hΛ : Hopf.IsLeftIntegral k Λ)
    (hμ : Hopf.IsLeftIntegralOn k μ) (h1 : μ Λ = 1) :
    (∃ (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsHeegaardCode (Manifold.sphereOrientation 3) H₁ H₂ α β
        (fun _ => [(0 : Fin 3), 1, 2]) (fun _ => [(2 : Fin 3), 1, 0]) ![1, -1, 1]) ∧
    IsValue k A (Manifold.sphereOrientation 3)
      (codeValue b Λ μ [[(0 : Fin 3), 1, 2]] [[(2 : Fin 3), 1, 0]] ![1, -1, 1]) ∧
    codeValue b Λ μ [[(0 : Fin 3), 1, 2]] [[(2 : Fin 3), 1, 0]] ![1, -1, 1] = 1 := by
  obtain ⟨α, β, hcode⟩ := Manifold3.exists_isHeegaardCode_finger
  refine ⟨⟨_, _, α, β, hcode⟩, ⟨hS, hd, by simp, inferInstance, inferInstance, Λ, μ, hΛ, hμ,
    h1, n, b, 1, _, _, α, β, 3, _, _, _, hcode, rfl⟩, ?_⟩
  rw [← h1, ← codeValue_finger_of_isInvolutory hS b Λ μ]

/-- Value (the 3-sphere, the finger diagram for the opposite orientation). For the opposite
orientation of the 3-sphere the same diagram has the signs `-1, 1, -1`: now the antipode sits
at the two outer crossings. The value of this code is again a value of the invariant, and it
is again `1`. -/
theorem isValue_sphere_finger_neg (hS : Hopf.IsInvolutory k A) (hd : (finrank k A : k) ≠ 0)
    {n : ℕ} (b : Basis (Fin n) k A) {Λ : A} {μ : A →ₗ[k] k} (hΛ : Hopf.IsLeftIntegral k Λ)
    (hμ : Hopf.IsLeftIntegralOn k μ) (h1 : μ Λ = 1) :
    (∃ (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsHeegaardCode (-Manifold.sphereOrientation 3) H₁ H₂ α β
        (fun _ => [(0 : Fin 3), 1, 2]) (fun _ => [(2 : Fin 3), 1, 0]) ![-1, 1, -1]) ∧
    IsValue k A (-Manifold.sphereOrientation 3)
      (codeValue b Λ μ [[(0 : Fin 3), 1, 2]] [[(2 : Fin 3), 1, 0]] ![-1, 1, -1]) ∧
    codeValue b Λ μ [[(0 : Fin 3), 1, 2]] [[(2 : Fin 3), 1, 0]] ![-1, 1, -1] = 1 := by
  obtain ⟨α, β, hcode⟩ := Manifold3.exists_isHeegaardCode_finger
  have hcode := hcode.neg_orientation
  have he : (fun x => -(![1, -1, 1] : Fin 3 → ℤˣ) x) = ![-1, 1, -1] := by
    funext x
    fin_cases x <;> rfl
  rw [he] at hcode
  refine ⟨⟨_, _, α, β, hcode⟩, ⟨hS, hd, by simp, inferInstance, inferInstance, Λ, μ, hΛ, hμ,
    h1, n, b, 1, _, _, α, β, 3, _, _, _, hcode, rfl⟩, ?_⟩
  have hμS := LinearMap.congr_fun (hμ.comp_antipode_eq_of_isInvolutory hS hd hΛ h1) Λ
  rw [LinearMap.comp_apply] at hμS
  rw [← h1, ← hμS, ← codeValue_finger_neg_of_isInvolutory hS b Λ μ]

/-- Value (the antipode at the negative crossing matters). For the group algebra of the
symmetric group on three letters over the rational numbers, with the sum of the group and the
coefficient of the unit, the code of the finger diagram of the 3-sphere, with its signs
`1, -1, 1`, has a value of the invariant of the 3-sphere as its value, and this value is `1`.
The same three crossings read with the identity at every crossing, that is with all signs `1`,
give `3`, the number of `g` with `g ^ 3 = 1`: a rule that drops the antipode would give the
diagrams of the 3-sphere different scalars. -/
theorem isValue_sphere_finger_groupAlgebra_perm_three :
    IsValue ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) (Manifold.sphereOrientation 3)
      (codeValue (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ)
        (Hopf.groupSum ℚ (Equiv.Perm (Fin 3))) (Hopf.coeffOne ℚ (Equiv.Perm (Fin 3)))
        [[(0 : Fin 3), 1, 2]] [[(2 : Fin 3), 1, 0]] ![1, -1, 1]) ∧
    codeValue (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ)
      (Hopf.groupSum ℚ (Equiv.Perm (Fin 3))) (Hopf.coeffOne ℚ (Equiv.Perm (Fin 3)))
      [[(0 : Fin 3), 1, 2]] [[(2 : Fin 3), 1, 0]] ![1, -1, 1] = 1 ∧
    codeValue (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ)
      (Hopf.groupSum ℚ (Equiv.Perm (Fin 3))) (Hopf.coeffOne ℚ (Equiv.Perm (Fin 3)))
      [[(0 : Fin 3), 1, 2]] [[(2 : Fin 3), 1, 0]] (fun _ => 1) = 3 := by
  have hS : Hopf.IsInvolutory ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) :=
    Hopf.isInvolutory_groupAlgebra
  have hd : (finrank ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) : ℚ) ≠ 0 := by
    rw [finrank_eq_card_basis (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ)]
    simp
  have h1 : Hopf.coeffOne ℚ (Equiv.Perm (Fin 3)) (Hopf.groupSum ℚ (Equiv.Perm (Fin 3))) = 1 :=
    Hopf.groupSum_coeff (1 : Equiv.Perm (Fin 3))
  obtain ⟨hv, hv'⟩ := codeValue_groupAlgebra_finger_perm_three
  refine ⟨?_, hv, hv'⟩
  have h := (isValue_sphere_finger hS hd
    ((MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ).reindex (Fintype.equivFin _))
    Hopf.isLeftIntegral_groupSum Hopf.isLeftIntegralOn_coeffOne h1).2
  rw [hv]
  rw [h.2] at h
  exact h.1

end Finger

section Self

variable {k : Type*} [Field k]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Value (the one-dimensional Hopf algebra). For the field as a Hopf algebra over itself every
value of every manifold is `1`: the scalar factors of the two integrals cancel, because a
Heegaard diagram has as many lower as upper circles and `μ Λ = 1`. -/
theorem isValue_self_eq_one {o : Manifold.Orientation I M} {z : k} (h : IsValue k k o z) :
    z = 1 := by
  have hΛ : Hopf.IsLeftIntegral k (1 : k) := fun x => by simp
  have hμ : Hopf.IsLeftIntegralOn k (LinearMap.id : k →ₗ[k] k) := fun x => by simp
  have hc : CompactSpace M := h.2.2.2.1
  have hb : BoundarylessManifold I M := h.2.2.2.2.1
  obtain ⟨g, H₁, H₂, α, β, c, lower, upper, ε, -, rfl⟩ :=
    (isValue_iff_of_integrals h.isInvolutory h.finrank_ne_zero h.2.2.1 hΛ hμ rfl
      (Basis.singleton (Fin 1) k) o z).1 h
  exact codeValue_self _ _ _

end Self

section NonExamples

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Non-example. Sweedler's four-dimensional Hopf algebra over the rational numbers is not
involutory, and not unimodular, so it has no value on any manifold. -/
theorem not_isValue_sweedler (o : Manifold.Orientation I M) (z : ℚ) :
    ¬ IsValue ℚ (Hopf.Sweedler ℚ) o z := by
  intro h
  have hU := h.isUnimodular
  have h1 := (hU _).1 (Hopf.Sweedler.mul_x_add_gx (R := ℚ)) Hopf.Sweedler.g
  exact Hopf.Sweedler.x_add_gx_mul_g_ne (R := ℚ) two_ne_zero (by simpa using h1)

/-- Non-example. The group algebra of the group of order two over the field with two elements
is involutory, but its dimension `2` is zero in the field, so it has no value on any
manifold. -/
theorem not_isValue_groupAlgebra_zmod_two (o : Manifold.Orientation I M) (z : ZMod 2) :
    ¬ IsValue (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) o z := by
  intro h
  refine h.finrank_ne_zero ?_
  rw [finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) (ZMod 2))]
  decide

/-- Non-example. The Euclidean space of dimension three is not compact, so it has no value. -/
theorem not_isValue_euclideanSpace {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (z : k) : ¬ IsValue k A o z :=
  not_isValue_of_not_compactSpace (fun h => by
    have := h
    exact not_compactSpace_iff.2 inferInstance this) o z

/-- Non-example. The 2-sphere is a closed manifold of dimension two, so it has no value. -/
theorem not_isValue_sphere_two {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A]
    (o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (z : k) :
    ¬ IsValue k A o z :=
  not_isValue_of_finrank_ne_three (by simp) o z

end NonExamples

end Kuperberg
