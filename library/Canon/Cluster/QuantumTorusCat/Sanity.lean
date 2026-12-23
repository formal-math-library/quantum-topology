/-
Tests for the category of quantum torus algebras of feeds.
-/
import Canon.Cluster.QuantumTorusCat
import Canon.Cluster.FeedQuantumTorus.Sanity
import Canon.Lemmas.Cluster.LaurentSkewField
import Canon.Lemmas.Cluster.QuantumTorusCat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `Cluster.QuantumTorusCat.category`

Throughout `X k` and `q ^ (1 / N)` are the elements `Cluster.Feed.SkewField.X i k` and
`Cluster.Feed.SkewField.qRoot i` of the skew field of a feed `i`, and `N * ε̂ k l` is the integer
`Cluster.Feed.QuantumTorus.scaledSkew i k l`.

* The algebra. The generators satisfy the relation of the source (`qRoot_zpow_mul_X_mul_X`,
  `qRoot_zpow_mul_X_mul_X_of_cast`, `X_mul_X`) and no other (`linearIndependent_prod_zpow_X`);
  `q ^ (1 / N)` is central, invertible and satisfies no polynomial relation over `ℚ`
  (`qRoot_central`, `algebraMap_injective`, `qRoot_zpow_injective`); the skew field is generated
  by the generators and `q ^ (1 / N)` (`closure_X_qRoot`), these properties determine it
  (`exists_algEquiv_X`), and it receives the algebra `Cluster.Feed.QuantumTorus` given by
  generators and relations (`exists_ringHom_quantumTorus`). The feeds `b2` and `half` show the
  part of `N` and of the `d k` in the exponents (`b2_X_mul_X`, `half_X_mul_X`,
  `torusForm_single`).
* The involution fixes the generators, inverts `q ^ (1 / N)`, reverses products, is of order
  two and is determined by these values (`star_X`, `star_qRoot`, `star_mul`, `star_star`,
  `star_unique`).
* The subtraction-free elements form the smallest set containing the generators and
  `q ^ (1 / N)` that is closed under sums, products and inverses (`subtractionFree_subset`);
  positive rational numbers are subtraction-free (`ratCast_mem_subtractionFree`), and for
  `ε = 0` neither `0` nor `-X k` is (`zero_notMem_subtractionFree`,
  `neg_X_notMem_subtractionFree`).
* The morphisms are the ring homomorphisms whose values on the generators are subtraction-free
  and fixed by the involution, and whose value on `q ^ (1 / N)` is subtraction-free and
  inverted by it (`exists_hom_iff`); they are determined by these values (`hom_ext`), injective
  and linear over `ℚ`.
* Examples: the quantum mutations are isomorphisms of the category (`exists_iso_mutation`,
  `a2_exists_iso`), and so are the isomorphisms of feeds (`exists_iso_relabel`); for `ε = 0`
  the inversion of generators is a morphism (`exists_hom_inv`). Non-examples: a
  subtraction-free automorphism that does not commute with the involution
  (`exists_ringHom_qRoot_mul_X`, `not_exists_hom_qRoot_mul_X`) and an automorphism commuting
  with the involution that is not subtraction-free (`exists_ringHom_neg_X`,
  `not_exists_hom_neg_X`).
-/

namespace Cluster

namespace QuantumTorusCatSanity

open LaurentPolynomial MulOpposite CategoryTheory Feed Feed.SkewField XMutationModel

variable {I : Type} [Finite I]

section Algebra

/-- The commutation rule of the generators in the skew field of a feed:
`X k * X l = q ^ (2 * ε̂ k l) * (X l * X k)`, where `q ^ r` is the power of `q ^ (1 / N)` of
exponent `N * r`. -/
theorem X_mul_X (i : Feed I) (k l : I) :
    X i k * X i l = qRoot i ^ (2 * QuantumTorus.scaledSkew i k l) * (X i l * X i k) := by
  let : Fintype I := Fintype.ofFinite I
  classical
  have h := xCoord_mul_xCoord (R := ℚ[T;T⁻¹]) laurentRoot
    (ε := Matrix.of (QuantumTorus.scaledSkew i)) (QuantumTorus.scaledSkew_antisymm i) k l
  rw [LaurentSkewField.val_zpow_of_val_eq_T rfl, Algebra.smul_def,
    LaurentSkewField.algebraMap_T] at h
  exact h

/-- The element `q ^ (1 / N)` is not zero: it is invertible. -/
theorem qRoot_ne_zero (i : Feed I) : qRoot i ≠ 0 :=
  LaurentSkewField.algebraMap_T_ne_zero 1

/-- The element `q ^ (1 / N)` is central. -/
theorem qRoot_central (i : Feed I) (x : i.SkewField) : qRoot i * x = x * qRoot i :=
  Algebra.commutes _ _

/-- The generators `X k` are not zero: they are invertible. -/
theorem X_ne_zero (i : Feed I) (k : I) : X i k ≠ 0 := by
  let : Fintype I := Fintype.ofFinite I
  classical
  exact XChart.ne_zero_of_isXChart (XChart.isXChart_xCoord (R := ℚ[T;T⁻¹]) laurentRoot
    (ε := Matrix.of (QuantumTorus.scaledSkew i)) (QuantumTorus.scaledSkew_antisymm i)) k

/-- The relation of the source: `q ^ (-ε̂ k l) * X k * X l = q ^ (-ε̂ l k) * X l * X k`, with
the integers `N * ε̂ k l` as exponents of `q ^ (1 / N)`. -/
theorem qRoot_zpow_mul_X_mul_X (i : Feed I) (k l : I) :
    qRoot i ^ (-QuantumTorus.scaledSkew i k l) * X i k * X i l =
      qRoot i ^ (-QuantumTorus.scaledSkew i l k) * X i l * X i k := by
  rw [mul_assoc, X_mul_X, ← mul_assoc, ← zpow_add₀ (qRoot_ne_zero i), mul_assoc,
    QuantumTorus.scaledSkew_antisymm i l k]
  congr 2
  ring

/-- The relation of the source with its rational exponents:
`q ^ (-ε̂ k l) * X k * X l = q ^ (-ε̂ l k) * X l * X k`, where `ε̂ k l = ε k l / d l` and `q ^ r`
is the power of `q ^ (1 / N)` whose exponent is the integer `N * r`, for the least common
multiple `N` of the `d k`. -/
theorem qRoot_zpow_mul_X_mul_X_of_cast (i : Feed I) (k l : I) (n m : ℤ)
    (hn : (n : ℚ) = QuantumTorus.lcmD i * (-((i.ε k l : ℚ) / i.d l)))
    (hm : (m : ℚ) = QuantumTorus.lcmD i * (-((i.ε l k : ℚ) / i.d k))) :
    qRoot i ^ n * X i k * X i l = qRoot i ^ m * X i l * X i k := by
  have hn' : n = -QuantumTorus.scaledSkew i k l := by
    have h : (n : ℚ) = ((-QuantumTorus.scaledSkew i k l : ℤ) : ℚ) := by
      rw [hn, Int.cast_neg, QuantumTorus.cast_scaledSkew]
      ring
    exact_mod_cast h
  have hm' : m = -QuantumTorus.scaledSkew i l k := by
    have h : (m : ℚ) = ((-QuantumTorus.scaledSkew i l k : ℤ) : ℚ) := by
      rw [hm, Int.cast_neg, QuantumTorus.cast_scaledSkew]
      ring
    exact_mod_cast h
  rw [hn', hm', qRoot_zpow_mul_X_mul_X]

/-- The element `q ^ (1 / N)` satisfies no polynomial relation over `ℚ`: the Laurent
polynomials in it with rational coefficients embed in the skew field. -/
theorem algebraMap_injective (i : Feed I) :
    Function.Injective (algebraMap ℚ[T;T⁻¹] i.SkewField) :=
  LaurentSkewField.algebraMap_injective _ _

/-- The element `q ^ (1 / N)` is not a root of unity: its powers are distinct. -/
theorem qRoot_zpow_injective (i : Feed I) : Function.Injective fun n : ℤ => qRoot i ^ n := by
  intro m n h
  change qRoot i ^ m = qRoot i ^ n at h
  rw [qRoot, ← LaurentSkewField.algebraMap_T, ← LaurentSkewField.algebraMap_T] at h
  exact LaurentSkewField.T_injective (algebraMap_injective i h)

/-- The generators satisfy no relations but the commutation rules: for every enumeration
`k₁, …, kₙ` of the index set without repetition, the ordered monomials
`X k₁ ^ a₁ * ⋯ * X kₙ ^ aₙ` are linearly independent over the Laurent polynomials in
`q ^ (1 / N)`. -/
theorem linearIndependent_prod_zpow_X (i : Feed I) {l : List I} (hl : l.Nodup)
    (hmem : ∀ k, k ∈ l) :
    LinearIndependent ℚ[T;T⁻¹] fun a : I → ℤ => (l.map fun k => X i k ^ a k).prod := by
  let : Fintype I := Fintype.ofFinite I
  classical
  exact linearIndependent_prod_zpow_xCoord (R := ℚ[T;T⁻¹]) laurentRoot
    (ε := Matrix.of (QuantumTorus.scaledSkew i)) (QuantumTorus.scaledSkew_antisymm i) hl hmem

/-- The skew field of a feed is generated, as a skew field, by the generators `X k` and by
`q ^ (1 / N)`: it is the skew field of fractions of the algebra they generate. -/
theorem closure_X_qRoot (i : Feed I) :
    Subfield.closure (Set.range (X i) ∪ {qRoot i}) = ⊤ := by
  let : Fintype I := Fintype.ofFinite I
  classical
  have h := closure_xCoord (R := ℚ[T;T⁻¹]) laurentRoot
    (ε := Matrix.of (QuantumTorus.scaledSkew i)) (QuantumTorus.scaledSkew_antisymm i)
  have hq : qRoot i ∈ Subfield.closure (Set.range (X i) ∪ {qRoot i}) :=
    Subfield.subset_closure (Or.inr rfl)
  have hr : ∀ r : ℚ[T;T⁻¹], algebraMap ℚ[T;T⁻¹] i.SkewField r ∈
      Subfield.closure (Set.range (X i) ∪ {qRoot i}) := fun r => by
    induction r using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | C_mul_T n a =>
      rw [map_mul, LaurentSkewField.algebraMap_C, LaurentSkewField.algebraMap_T]
      exact mul_mem (SubfieldClass.ratCast_mem _ a) (Subfield.zpow_mem _ hq n)
  refine top_le_iff.1 (h.symm.le.trans ((Subfield.closure_le).2 ?_))
  rintro _ (⟨r, rfl⟩ | ⟨k, rfl⟩)
  · exact hr r
  · exact Subfield.subset_closure (Or.inl ⟨k, rfl⟩)

/-- The skew field of a feed is determined by these properties: a skew field over the Laurent
polynomials in `T = q ^ (1 / N)` with a family `Y` that satisfies the relations
`Y k * Y l = q ^ (2 * ε̂ k l) * (Y l * Y k)`, whose ordered monomials along one enumeration are
linearly independent, and which is generated by the family and the scalars, is isomorphic to
the skew field of the feed, by an isomorphism that sends every `X k` to `Y k`. -/
theorem exists_algEquiv_X (i : Feed I) {D : Type*} [DivisionRing D] [Algebra ℚ[T;T⁻¹] D]
    {Y : I → D}
    (hrel : ∀ k l, Y k * Y l = (T (2 * QuantumTorus.scaledSkew i k l) : ℚ[T;T⁻¹]) • (Y l * Y k))
    {l : List I} (hl : l.Nodup) (hmem : ∀ k, k ∈ l)
    (hind : LinearIndependent ℚ[T;T⁻¹] fun a : I → ℤ => (l.map fun k => Y k ^ a k).prod)
    (hgen : Subfield.closure (Set.range (algebraMap ℚ[T;T⁻¹] D) ∪ Set.range Y) = ⊤) :
    ∃ φ : i.SkewField ≃ₐ[ℚ[T;T⁻¹]] D, ∀ k, φ (X i k) = Y k := by
  let : Fintype I := Fintype.ofFinite I
  classical
  exact exists_algEquiv_xCoord (R := ℚ[T;T⁻¹]) laurentRoot
    (ε := Matrix.of (QuantumTorus.scaledSkew i)) (QuantumTorus.scaledSkew_antisymm i)
    (fun k l => by
      rw [LaurentSkewField.val_zpow_of_val_eq_T rfl]
      exact hrel k l) hl hmem hind hgen

end Algebra

section Star

/-- The involution fixes every generator `X k`. -/
theorem star_X (i : Feed I) (k : I) : star i (X i k) = op (X i k) :=
  Skein.QuantumTorus.FractionField.antiHom_toFractionField_e _ _ _ _ _

/-- The involution sends `q ^ (1 / N)` to its inverse `q ^ (-1 / N)`. -/
theorem star_qRoot (i : Feed I) : star i (qRoot i) = op (qRoot i)⁻¹ := by
  let : Fintype I := Fintype.ofFinite I
  have h := LaurentSkewField.antiHom_algebraMap_T (q := laurentRoot)
    (S := Matrix.of (QuantumTorus.scaledSkew i))
    (hσi := (invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]).injective) (hσ := invert_T 1)
    (hω := i.torusForm_self) 1
  rw [LaurentSkewField.algebraMap_T (-1), zpow_neg_one] at h
  exact h

/-- The involution reverses products: `*(x * y) = (*y) * (*x)`. -/
theorem star_mul (i : Feed I) (x y : i.SkewField) :
    (star i (x * y)).unop = (star i y).unop * (star i x).unop := by
  rw [map_mul, unop_mul]

/-- The involution fixes the rational numbers: it is linear over `ℚ`. -/
theorem star_ratCast (i : Feed I) (r : ℚ) : star i (r : i.SkewField) = op (r : i.SkewField) :=
  map_ratCast (star i) r

/-- The involution is of order two. -/
theorem star_star (i : Feed I) (x : i.SkewField) : (star i (star i x).unop).unop = x := by
  let : Fintype I := Fintype.ofFinite I
  classical
  exact LaurentSkewField.antiHom_antiHom (q := laurentRoot)
    (S := Matrix.of (QuantumTorus.scaledSkew i))
    (hσi := (invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]).injective) (hσ := invert_T 1)
    (hω := i.torusForm_self) (QuantumTorus.scaledSkew_antisymm i) x

/-- The involution is a bijection onto the opposite ring: it is an antiautomorphism. -/
theorem star_bijective (i : Feed I) : Function.Bijective (star i) :=
  ⟨fun x y h => by rw [← star_star i x, ← star_star i y, h],
    fun y => ⟨(star i y.unop).unop, unop_injective (star_star i y.unop)⟩⟩

/-- The involution is the only ring homomorphism to the opposite ring that fixes every `X k`
and sends `q ^ (1 / N)` to its inverse. -/
theorem star_unique (i : Feed I) (s : i.SkewField →+* i.SkewFieldᵐᵒᵖ)
    (hX : ∀ k, s (X i k) = op (X i k)) (hq : s (qRoot i) = op (qRoot i)⁻¹) : s = star i := by
  let : Fintype I := Fintype.ofFinite I
  classical
  refine LaurentSkewField.eq_antiHom (q := laurentRoot)
    (S := Matrix.of (QuantumTorus.scaledSkew i)) (QuantumTorus.scaledSkew_antisymm i) hX ?_
  rw [LaurentSkewField.algebraMap_T (-1), zpow_neg_one]
  exact hq

end Star

section SubtractionFree

/-- The generators `X k` are subtraction-free. -/
theorem X_mem_subtractionFree (i : Feed I) (k : I) : X i k ∈ subtractionFree i :=
  DivisionRing.subset_subtractionFreeClosure (Or.inl ⟨k, rfl⟩)

/-- The element `q ^ (1 / N)` is subtraction-free. -/
theorem qRoot_mem_subtractionFree (i : Feed I) : qRoot i ∈ subtractionFree i :=
  DivisionRing.subset_subtractionFreeClosure (Or.inr rfl)

/-- Sums of subtraction-free elements are subtraction-free. -/
theorem add_mem_subtractionFree (i : Feed I) {x y : i.SkewField} (hx : x ∈ subtractionFree i)
    (hy : y ∈ subtractionFree i) : x + y ∈ subtractionFree i :=
  DivisionRing.add_mem_subtractionFreeClosure hx hy

/-- Products of subtraction-free elements are subtraction-free. -/
theorem mul_mem_subtractionFree (i : Feed I) {x y : i.SkewField} (hx : x ∈ subtractionFree i)
    (hy : y ∈ subtractionFree i) : x * y ∈ subtractionFree i :=
  DivisionRing.mul_mem_subtractionFreeClosure hx hy

/-- Inverses of subtraction-free elements are subtraction-free. -/
theorem inv_mem_subtractionFree (i : Feed I) {x : i.SkewField} (hx : x ∈ subtractionFree i) :
    x⁻¹ ∈ subtractionFree i :=
  DivisionRing.inv_mem_subtractionFreeClosure hx

/-- The subtraction-free elements form the smallest set that contains the generators `X k` and
`q ^ (1 / N)` and is closed under sums, products and inverses. -/
theorem subtractionFree_subset (i : Feed I) (S : Set i.SkewField) (hX : ∀ k, X i k ∈ S)
    (hq : qRoot i ∈ S) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (hinv : ∀ x ∈ S, x⁻¹ ∈ S) : subtractionFree i ⊆ S := by
  refine DivisionRing.subtractionFreeClosure_subset ?_ hadd hmul hinv
  rintro _ (⟨k, rfl⟩ | rfl)
  · exact hX k
  · exact hq

/-- The inverse `q ^ (-1 / N)` of `q ^ (1 / N)` is subtraction-free. -/
theorem inv_qRoot_mem_subtractionFree (i : Feed I) : (qRoot i)⁻¹ ∈ subtractionFree i :=
  inv_mem_subtractionFree i (qRoot_mem_subtractionFree i)

/-- The unit is subtraction-free: it is `q ^ (1 / N) * q ^ (-1 / N)`. -/
theorem one_mem_subtractionFree (i : Feed I) : (1 : i.SkewField) ∈ subtractionFree i :=
  DivisionRing.one_mem_subtractionFreeClosure (qRoot_mem_subtractionFree i) (qRoot_ne_zero i)

/-- The positive rational numbers are subtraction-free. -/
theorem ratCast_mem_subtractionFree (i : Feed I) {r : ℚ} (hr : 0 < r) :
    (r : i.SkewField) ∈ subtractionFree i := by
  have hnat : ∀ n : ℕ, ((n + 1 : ℕ) : i.SkewField) ∈ subtractionFree i := fun n => by
    induction n with
    | zero =>
      rw [zero_add, Nat.cast_one]
      exact one_mem_subtractionFree i
    | succ m ih =>
      rw [Nat.cast_succ]
      exact add_mem_subtractionFree i ih (one_mem_subtractionFree i)
  have hnum : 0 < r.num := Rat.num_pos.2 hr
  obtain ⟨a, ha⟩ : ∃ a : ℕ, r.num = ((a + 1 : ℕ) : ℤ) := ⟨(r.num - 1).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, r.den = b + 1 := ⟨r.den - 1, by have := r.den_pos; omega⟩
  rw [Rat.cast_def, ha, hb, Int.cast_natCast, div_eq_mul_inv]
  exact mul_mem_subtractionFree i (hnat a) (inv_mem_subtractionFree i (hnat b))

/-- The factors of the quantum mutation are subtraction-free: the elements
`1 + q ^ (n / N) * X k` and their inverses. -/
theorem inv_one_add_mem_subtractionFree (i : Feed I) (k : I) (n : ℤ) :
    (1 + qRoot i ^ n * X i k)⁻¹ ∈ subtractionFree i :=
  inv_mem_subtractionFree i (add_mem_subtractionFree i (one_mem_subtractionFree i)
    (mul_mem_subtractionFree i
      (DivisionRing.zpow_mem_subtractionFreeClosure (qRoot_mem_subtractionFree i)
        (qRoot_ne_zero i) n) (X_mem_subtractionFree i k)))

/-- For a feed with `ε = 0`, whose quantum torus algebra is commutative, zero is not
subtraction-free. -/
theorem zero_notMem_subtractionFree (i : Feed I) (h0 : ∀ k l, i.ε k l = 0) :
    (0 : i.SkewField) ∉ subtractionFree i := by
  let : Fintype I := Fintype.ofFinite I
  classical
  exact LaurentSkewField.zero_notMem_subtractionFreeClosure (q := laurentRoot)
    (S := Matrix.of (QuantumTorus.scaledSkew i)) fun k l => by
      rw [Matrix.of_apply, QuantumTorus.scaledSkew, h0, zero_mul]

/-- For a feed with `ε = 0` the opposite `-X k` of a generator is not subtraction-free. -/
theorem neg_X_notMem_subtractionFree (i : Feed I) (h0 : ∀ k l, i.ε k l = 0) (k : I) :
    -X i k ∉ subtractionFree i := by
  let : Fintype I := Fintype.ofFinite I
  classical
  exact LaurentSkewField.neg_xCoord_notMem_subtractionFreeClosure (q := laurentRoot)
    (S := Matrix.of (QuantumTorus.scaledSkew i)) (fun k l => by
      rw [Matrix.of_apply, QuantumTorus.scaledSkew, h0, zero_mul]) k

/-- For a feed with `ε = 0` the number `-1` is not subtraction-free. -/
theorem neg_one_notMem_subtractionFree (i : Feed I) (h0 : ∀ k l, i.ε k l = 0) :
    (-1 : i.SkewField) ∉ subtractionFree i := fun h =>
  zero_notMem_subtractionFree i h0 (by
    have h1 := add_mem_subtractionFree i h (one_mem_subtractionFree i)
    rwa [neg_add_cancel] at h1)

end SubtractionFree

section Morphisms

variable {J : Type} [Finite J]

/-- The identity morphism is the identity map. -/
theorem id_apply (A : QuantumTorusCat) (x : A.2.SkewField) : TorusHom.toRingHom (𝟙 A) x = x :=
  rfl

/-- Morphisms are composed as maps. -/
theorem comp_apply {A B C : QuantumTorusCat} (f : A ⟶ B) (g : B ⟶ C) (x : A.2.SkewField) :
    TorusHom.toRingHom (f ≫ g) x = TorusHom.toRingHom g (TorusHom.toRingHom f x) :=
  rfl

/-- A morphism is injective, as a ring homomorphism of skew fields. -/
theorem hom_injective {A B : QuantumTorusCat} (f : A ⟶ B) :
    Function.Injective (TorusHom.toRingHom f) :=
  (TorusHom.toRingHom f).injective

/-- A morphism fixes the rational numbers: it is a homomorphism over `ℚ`. -/
theorem hom_ratCast {A B : QuantumTorusCat} (f : A ⟶ B) (r : ℚ) :
    TorusHom.toRingHom f (r : A.2.SkewField) = (r : B.2.SkewField) :=
  map_ratCast (TorusHom.toRingHom f) r

/-- A morphism commutes with the involutions: `φ (*x) = *(φ x)`. -/
theorem hom_star {A B : QuantumTorusCat} (f : A ⟶ B) (x : A.2.SkewField) :
    TorusHom.toRingHom f (star A.2 x).unop = (star B.2 (TorusHom.toRingHom f x)).unop :=
  (congrArg unop (f.2.1 x)).symm

/-- A morphism sends every generator `X k` to a subtraction-free element fixed by the
involution. -/
theorem hom_X_mem_subtractionFree {A B : QuantumTorusCat} (f : A ⟶ B) (k : A.1) :
    TorusHom.toRingHom f (X A.2 k) ∈ subtractionFree B.2 ∧
      star B.2 (TorusHom.toRingHom f (X A.2 k)) = op (TorusHom.toRingHom f (X A.2 k)) :=
  ⟨f.2.2 (X_mem_subtractionFree A.2 k), (f.2.1 _).trans (by rw [star_X, unop_op]; rfl)⟩

/-- Two morphisms that agree on the generators `X k` and on `q ^ (1 / N)` are equal. -/
theorem hom_ext {A B : QuantumTorusCat} {f g : A ⟶ B}
    (hX : ∀ k, TorusHom.toRingHom f (X A.2 k) = TorusHom.toRingHom g (X A.2 k))
    (hq : TorusHom.toRingHom f (qRoot A.2) = TorusHom.toRingHom g (qRoot A.2)) : f = g := by
  let : Fintype A.1 := Fintype.ofFinite A.1
  classical
  exact Subtype.ext (LaurentSkewField.ringHom_ext (q := laurentRoot)
    (S := Matrix.of (QuantumTorus.scaledSkew A.2))
    (QuantumTorus.scaledSkew_antisymm A.2) hX hq)

/-- The morphisms of `QTor*` between the quantum torus algebras of two feeds are the ring
homomorphisms of the skew fields that send every generator `X k` to a subtraction-free element
fixed by the involution, and `q ^ (1 / N)` to a subtraction-free element that the involution
sends to its inverse. -/
theorem exists_hom_iff (i : Feed I) (j : Feed J) (φ : i.SkewField →+* j.SkewField) :
    (∃ f : QuantumTorusCat.of i ⟶ QuantumTorusCat.of j, TorusHom.toRingHom f = φ) ↔
      ((∀ k, star j (φ (X i k)) = op (φ (X i k))) ∧
        star j (φ (qRoot i)) = op (φ (qRoot i))⁻¹) ∧
      (∀ k, φ (X i k) ∈ subtractionFree j) ∧ φ (qRoot i) ∈ subtractionFree j := by
  constructor
  · rintro ⟨f, rfl⟩
    have hstar : ∀ x : i.SkewField, star j (TorusHom.toRingHom f x) =
        op (TorusHom.toRingHom f (star i x).unop) := f.2.1
    have hsf : Set.MapsTo (TorusHom.toRingHom f) (subtractionFree i) (subtractionFree j) :=
      f.2.2
    refine ⟨⟨fun k => ?_, ?_⟩, fun k => hsf (X_mem_subtractionFree i k),
      hsf (qRoot_mem_subtractionFree i)⟩
    · rw [hstar, star_X, unop_op]
    · rw [hstar, star_qRoot, unop_op, map_inv₀]
  · rintro ⟨⟨hX, hq⟩, hXm, hqm⟩
    let : Fintype I := Fintype.ofFinite I
    let : Fintype J := Fintype.ofFinite J
    classical
    have hT : star j (φ (algebraMap ℚ[T;T⁻¹] i.SkewField (T 1))) =
        op (φ (algebraMap ℚ[T;T⁻¹] i.SkewField (T (-1)))) := by
      rw [LaurentSkewField.algebraMap_T (-1), zpow_neg_one, map_inv₀]
      exact hq
    refine ⟨⟨φ, fun x => ?_, ?_⟩, rfl⟩
    · exact LaurentSkewField.antiHom_comm (q := laurentRoot)
        (S := Matrix.of (QuantumTorus.scaledSkew i)) (QuantumTorus.scaledSkew_antisymm i) φ
        hX hT x
    · refine DivisionRing.mapsTo_subtractionFreeClosure φ ?_
      rintro _ (⟨k, rfl⟩ | rfl)
      · exact hXm k
      · exact hqm

/-- The images of the generators under a morphism obey the commutation rule of the source, with
the image of `q ^ (1 / N)` in the place of `q ^ (1 / N)`:
`φ (X k) * φ (X l) = φ (q ^ (1 / N)) ^ (2 * N * ε̂ k l) * (φ (X l) * φ (X k))`. For the identity
morphism this is the rule `X k * X l = q ^ (2 * ε̂ k l) * (X l * X k)`. -/
theorem hom_X_mul_hom_X {A B : QuantumTorusCat} (f : A ⟶ B) (k l : A.1) :
    TorusHom.toRingHom f (X A.2 k) * TorusHom.toRingHom f (X A.2 l) =
      TorusHom.toRingHom f (qRoot A.2) ^ (2 * QuantumTorus.scaledSkew A.2 k l) *
        (TorusHom.toRingHom f (X A.2 l) * TorusHom.toRingHom f (X A.2 k)) := by
  rw [← map_mul, X_mul_X, map_mul, map_zpow₀, map_mul]

/-- The image of `q ^ (1 / N)` under a morphism commutes with the image of every element. -/
theorem hom_qRoot_mul_hom {A B : QuantumTorusCat} (f : A ⟶ B) (x : A.2.SkewField) :
    TorusHom.toRingHom f (qRoot A.2) * TorusHom.toRingHom f x =
      TorusHom.toRingHom f x * TorusHom.toRingHom f (qRoot A.2) := by
  rw [← map_mul, qRoot_central, map_mul]

/-- The involution sends the image of `q ^ (1 / N)` under a morphism to its inverse, and it
reverses the products of images. -/
theorem star_hom_qRoot {A B : QuantumTorusCat} (f : A ⟶ B) (x y : A.2.SkewField) :
    star B.2 (TorusHom.toRingHom f (qRoot A.2)) = op (TorusHom.toRingHom f (qRoot A.2))⁻¹ ∧
      (star B.2 (TorusHom.toRingHom f (x * y))).unop =
        (star B.2 (TorusHom.toRingHom f y)).unop * (star B.2 (TorusHom.toRingHom f x)).unop := by
  refine ⟨?_, ?_⟩
  · have h := f.2.1 (qRoot A.2)
    rw [star_qRoot, unop_op] at h
    rw [← map_inv₀]
    exact h
  · rw [map_mul, star_mul]

/-- The inverse of the image of `q ^ (1 / N)` under a morphism is subtraction-free, and so is
the inverse of the image of every subtraction-free element: division is allowed. -/
theorem hom_inv_qRoot_mem_subtractionFree {A B : QuantumTorusCat} (f : A ⟶ B) :
    (TorusHom.toRingHom f (qRoot A.2))⁻¹ ∈ subtractionFree B.2 ∧
      ∀ x ∈ subtractionFree A.2, (TorusHom.toRingHom f x)⁻¹ ∈ subtractionFree B.2 := by
  have h : ∀ x ∈ subtractionFree A.2, (TorusHom.toRingHom f x)⁻¹ ∈ subtractionFree B.2 := by
    intro x hx
    rw [← map_inv₀]
    exact f.2.2 (inv_mem_subtractionFree A.2 hx)
  exact ⟨h _ (qRoot_mem_subtractionFree A.2), h⟩

end Morphisms

section Mutation

/-- The quantum mutations of Fock and Goncharov are isomorphisms of `QTor*`. For feeds `i` and
`i'` on the same index set with every `d l` equal to `1`, so that `N = 1` and `q ^ (1 / N)` is
`q`, such that the matrix of `i'` is the mutation of the matrix of `i` in the direction `k`,
there is an isomorphism from the quantum torus algebra of `i'` to that of `i` that fixes `q`,
sends `X' k` to `(X k)⁻¹` and, for `l ≠ k`, sends `X' l` to
`X l * ((1 + q X k) (1 + q ^ 3 X k) ⋯ (1 + q ^ (2 |ε l k| - 1) X k))` if `ε l k ≤ 0` and to
`X l * ((1 + q (X k)⁻¹) (1 + q ^ 3 (X k)⁻¹) ⋯ (1 + q ^ (2 |ε l k| - 1) (X k)⁻¹))⁻¹` if
`ε l k ≥ 0`. -/
theorem exists_iso_mutation [DecidableEq I] (i i' : Feed I) (k : I) (hd : ∀ l, i.d l = 1)
    (hd' : ∀ l, i'.d l = 1) (hε : i'.ε = matrixMutation id i.ε k) :
    ∃ μ : QuantumTorusCat.of i' ≅ QuantumTorusCat.of i,
      TorusHom.toRingHom μ.hom (qRoot i') = qRoot i ∧
      TorusHom.toRingHom μ.hom (X i' k) = (X i k)⁻¹ ∧
      ∀ l, l ≠ k →
        (i.ε l k ≤ 0 → TorusHom.toRingHom μ.hom (X i' l) = X i l *
          ((List.range (i.ε l k).natAbs).map fun a : ℕ =>
            1 + qRoot i ^ (2 * a + 1) * X i k).prod) ∧
        (0 ≤ i.ε l k → TorusHom.toRingHom μ.hom (X i' l) = X i l *
          (((List.range (i.ε l k).natAbs).map fun a : ℕ =>
            1 + qRoot i ^ (2 * a + 1) * (X i k)⁻¹).prod)⁻¹) := by
  let : Fintype I := Fintype.ofFinite I
  obtain rfl : ‹DecidableEq I› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  classical
  have hS : Matrix.of (QuantumTorus.scaledSkew i) = i.ε :=
    Matrix.ext fun a b => QuantumTorus.scaledSkew_eq_of_d_eq_one i hd a b
  have hS' : Matrix.of (QuantumTorus.scaledSkew i') = matrixMutation id i.ε k := by
    rw [← hε]
    exact Matrix.ext fun a b => QuantumTorus.scaledSkew_eq_of_d_eq_one i' hd' a b
  have hskew : ∀ a b, i.ε a b = -i.ε b a := fun a b => by
    rw [← hS]
    exact QuantumTorus.scaledSkew_antisymm i a b
  have hX : IsXChart laurentRoot (Matrix.of (QuantumTorus.scaledSkew i)) (X i) :=
    XChart.isXChart_xCoord laurentRoot (QuantumTorus.scaledSkew_antisymm i)
  have hX' : IsXChart laurentRoot (Matrix.of (QuantumTorus.scaledSkew i')) (X i') :=
    XChart.isXChart_xCoord laurentRoot (QuantumTorus.scaledSkew_antisymm i')
  rw [hS] at hX
  rw [hS'] at hX'
  obtain ⟨μ, hμ, -⟩ := XChart.existsUnique_isXChartMutation laurentRoot hskew k hX hX'
  have hstar : ∀ y, star i (μ y) = op (μ (star i' y).unop) :=
    XChart.star_comm hμ _ (invert_T 1) (star i) (star i')
      (fun r x => Skein.QuantumTorus.FractionField.antiHom_smul _ _ _ _ r x)
      (fun r x => Skein.QuantumTorus.FractionField.antiHom_smul _ _ _ _ r x) (star_X i)
      (star_X i')
  have hstar' : ∀ x, star i' (μ.symm x) = op (μ.symm (star i x).unop) := fun x => by
    have h := hstar (μ.symm x)
    rw [AlgEquiv.apply_symm_apply] at h
    rw [h, unop_op, AlgEquiv.symm_apply_apply, op_unop]
  have hq : μ (qRoot i') = qRoot i := μ.commutes (T 1)
  have hq' : μ.symm (qRoot i) = qRoot i' := μ.symm.commutes (T 1)
  have hsf : Set.MapsTo (μ : i'.SkewField →+* i.SkewField) (subtractionFree i')
      (subtractionFree i) := by
    refine DivisionRing.mapsTo_subtractionFreeClosure _ ?_
    rintro _ (⟨l, rfl⟩ | rfl)
    · exact LaurentSkewField.isXChartMutation_apply_mem_subtractionFreeClosure hμ l
    · change μ (qRoot i') ∈ subtractionFree i
      rw [hq]
      exact qRoot_mem_subtractionFree i
  have hsf' : Set.MapsTo (μ.symm : i.SkewField →+* i'.SkewField) (subtractionFree i)
      (subtractionFree i') := by
    refine DivisionRing.mapsTo_subtractionFreeClosure _ ?_
    rintro _ (⟨l, rfl⟩ | rfl)
    · exact LaurentSkewField.isXChartMutation_apply_mem_subtractionFreeClosure
        (XChart.symm hμ) l
    · change μ.symm (qRoot i) ∈ subtractionFree i'
      rw [hq']
      exact qRoot_mem_subtractionFree i'
  have hfun : ∀ y : i.SkewField, (fun a : ℕ =>
      1 + ((laurentRoot : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) ^ (2 * a + 1) • y) =
      fun a : ℕ => 1 + qRoot i ^ (2 * a + 1) * y := fun y => by
    funext a
    rw [Algebra.smul_def, map_pow]
    rfl
  refine ⟨⟨⟨(μ : i'.SkewField →+* i.SkewField), hstar, hsf⟩,
    ⟨(μ.symm : i.SkewField →+* i'.SkewField), hstar', hsf'⟩,
    Subtype.ext (RingHom.ext fun x => μ.symm_apply_apply x),
    Subtype.ext (RingHom.ext fun x => μ.apply_symm_apply x)⟩, hq, hμ.2.2.2.1,
    fun l hl => ⟨fun hle => ?_, fun hge => ?_⟩⟩
  · rw [← hfun]
    exact (hμ.2.2.2.2 l hl).1 hle
  · rw [← hfun]
    exact (hμ.2.2.2.2 l hl).2 hge

end Mutation

section Relabelling

variable {J : Type} [Finite J]

/-- An isomorphism of feeds gives an isomorphism of `QTor*`: a bijection `σ` of the index sets
that carries the matrix `ε` and the family `d` of the feed `i` to those of the feed `j` induces
an isomorphism from the quantum torus algebra of `j` to that of `i` that sends `q ^ (1 / N)` to
`q ^ (1 / N)` and every generator `X (σ a)` to `X a`. -/
theorem exists_iso_relabel (i : Feed I) (j : Feed J) (σ : I ≃ J)
    (hε : ∀ a b, j.ε (σ a) (σ b) = i.ε a b) (hd : ∀ a, j.d (σ a) = i.d a) :
    ∃ μ : QuantumTorusCat.of j ≅ QuantumTorusCat.of i,
      TorusHom.toRingHom μ.hom (qRoot j) = qRoot i ∧
        ∀ a, TorusHom.toRingHom μ.hom (X j (σ a)) = X i a := by
  obtain ⟨f, hfq, hf⟩ := QuantumTorusCat.exists_hom_relabel i j σ hε hd
  obtain ⟨g, hgq, hg⟩ := QuantumTorusCat.exists_hom_relabel j i σ.symm
    (fun c c' => by rw [← hε, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    (fun c => by rw [← hd, Equiv.apply_symm_apply])
  have hfg : ∀ c, TorusHom.toRingHom g (TorusHom.toRingHom f (X j c)) = X j c := fun c => by
    obtain ⟨a, rfl⟩ := σ.surjective c
    have h := hg (σ a)
    rw [Equiv.symm_apply_apply] at h
    rw [hf, h]
  have hgf : ∀ a, TorusHom.toRingHom f (TorusHom.toRingHom g (X i a)) = X i a := fun a => by
    have h := hg (σ a)
    rw [Equiv.symm_apply_apply] at h
    rw [h, hf]
  exact ⟨⟨f, g, hom_ext (fun c => hfg c) ((congrArg (TorusHom.toRingHom g) hfq).trans hgq),
    hom_ext (fun a => hgf a) ((congrArg (TorusHom.toRingHom f) hgq).trans hfq)⟩, hfq, hf⟩

/-- For a feed with `ε = 0`, whose quantum torus algebra is commutative, inverting the
generators of any set of indices is a morphism of `QTor*`. -/
theorem exists_hom_inv (i : Feed I) (h0 : ∀ k l, i.ε k l = 0) (s : Set I) :
    ∃ φ : QuantumTorusCat.of i ⟶ QuantumTorusCat.of i,
      TorusHom.toRingHom φ (qRoot i) = qRoot i ∧
        (∀ a ∈ s, TorusHom.toRingHom φ (X i a) = (X i a)⁻¹) ∧
        ∀ a, a ∉ s → TorusHom.toRingHom φ (X i a) = X i a :=
  QuantumTorusCat.exists_hom_relabel_inv i i (Equiv.refl I) h0 h0 s

end Relabelling

section NonExamples

/-- The two conditions on a morphism are independent (1): the ring automorphism of the skew
field that multiplies one generator `X k` by `q ^ (1 / N)` and fixes the others and
`q ^ (1 / N)` is subtraction-free. -/
theorem exists_ringHom_qRoot_mul_X (i : Feed I) (k : I) :
    ∃ φ : i.SkewField →+* i.SkewField, φ (X i k) = qRoot i * X i k ∧ φ (qRoot i) = qRoot i ∧
      Set.MapsTo φ (subtractionFree i) (subtractionFree i) := by
  let : Fintype I := Fintype.ofFinite I
  classical
  obtain ⟨φ, hk, hl⟩ : ∃ φ : i.SkewField ≃ₐ[ℚ[T;T⁻¹]] i.SkewField,
      φ (X i k) = ((laurentRoot : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) • X i k ∧
        ∀ l, l ≠ k → φ (X i l) = X i l :=
    LaurentSkewField.exists_algEquiv_xCoord_smul (q := laurentRoot)
      (S := Matrix.of (QuantumTorus.scaledSkew i)) laurentRoot k
  have hk' : φ (X i k) = qRoot i * X i k := by
    rw [hk, Algebra.smul_def]
    rfl
  have hq : φ (qRoot i) = qRoot i := φ.commutes (T 1)
  refine ⟨(φ : i.SkewField →+* i.SkewField), hk', hq,
    DivisionRing.mapsTo_subtractionFreeClosure _ ?_⟩
  rintro _ (⟨l, rfl⟩ | rfl)
  · change φ (X i l) ∈ subtractionFree i
    by_cases h : l = k
    · rw [h, hk']
      exact mul_mem_subtractionFree i (qRoot_mem_subtractionFree i) (X_mem_subtractionFree i k)
    · rw [hl l h]
      exact X_mem_subtractionFree i l
  · change φ (qRoot i) ∈ subtractionFree i
    rw [hq]
    exact qRoot_mem_subtractionFree i

/-- It is not a morphism of `QTor*`: no morphism sends a generator `X k` to
`q ^ (1 / N) * X k`, which the involution does not fix. -/
theorem not_exists_hom_qRoot_mul_X (i : Feed I) (k : I) :
    ¬∃ f : QuantumTorusCat.of i ⟶ QuantumTorusCat.of i,
      TorusHom.toRingHom f (X i k) = qRoot i * X i k := by
  rintro ⟨f, hf⟩
  have h : star i (TorusHom.toRingHom f (X i k)) =
      op (TorusHom.toRingHom f (star i (X i k)).unop) := f.2.1 (X i k)
  have hc : X i k * (qRoot i)⁻¹ = (qRoot i)⁻¹ * X i k := by
    rw [eq_inv_mul_iff_mul_eq₀ (qRoot_ne_zero i), ← mul_assoc, qRoot_central, mul_assoc,
      mul_inv_cancel₀ (qRoot_ne_zero i), mul_one]
  rw [star_X, unop_op, hf, map_mul, star_X, star_qRoot, ← op_mul, hc] at h
  have h1 := mul_right_cancel₀ (X_ne_zero i k) (op_injective h)
  have h2 : qRoot i ^ (-1 : ℤ) = qRoot i ^ (1 : ℤ) := by rw [zpow_neg_one, zpow_one, h1]
  exact absurd (qRoot_zpow_injective i h2) (by norm_num)

/-- The two conditions on a morphism are independent (2): the ring automorphism of the skew
field that changes the sign of one generator `X k` and fixes the others and `q ^ (1 / N)`
commutes with the involution. -/
theorem exists_ringHom_neg_X (i : Feed I) (k : I) :
    ∃ φ : i.SkewField →+* i.SkewField, φ (X i k) = -X i k ∧ φ (qRoot i) = qRoot i ∧
      ∀ x, star i (φ x) = op (φ (star i x).unop) := by
  let : Fintype I := Fintype.ofFinite I
  classical
  obtain ⟨φ, hk, hl⟩ : ∃ φ : i.SkewField ≃ₐ[ℚ[T;T⁻¹]] i.SkewField,
      φ (X i k) = ((-1 : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) • X i k ∧ ∀ l, l ≠ k → φ (X i l) = X i l :=
    LaurentSkewField.exists_algEquiv_xCoord_smul (q := laurentRoot)
      (S := Matrix.of (QuantumTorus.scaledSkew i)) (-1) k
  have hk' : φ (X i k) = -X i k := by
    rw [hk, Units.val_neg, Units.val_one, neg_one_smul]
  have hq : ∀ n, φ (algebraMap ℚ[T;T⁻¹] i.SkewField (T n)) =
      algebraMap ℚ[T;T⁻¹] i.SkewField (T n) := fun n => φ.commutes (T n)
  have hX : ∀ l, star i (φ (X i l)) = op (φ (X i l)) := fun l => by
    by_cases h : l = k
    · subst h
      rw [hk', map_neg, star_X, op_neg]
    · rw [hl l h, star_X]
  have hT : star i (φ (algebraMap ℚ[T;T⁻¹] i.SkewField (T 1))) =
      op (φ (algebraMap ℚ[T;T⁻¹] i.SkewField (T (-1)))) := by
    rw [hq, hq]
    exact LaurentSkewField.antiHom_algebraMap_T 1
  exact ⟨(φ : i.SkewField →+* i.SkewField), hk', hq 1, fun x =>
    LaurentSkewField.antiHom_comm (q := laurentRoot)
      (S := Matrix.of (QuantumTorus.scaledSkew i)) (QuantumTorus.scaledSkew_antisymm i)
      (φ : i.SkewField →+* i.SkewField) hX hT x⟩

/-- It is not a morphism of `QTor*`: for a feed with `ε = 0` no morphism sends a generator
`X k` to `-X k`, which is not subtraction-free. -/
theorem not_exists_hom_neg_X (i : Feed I) (h0 : ∀ k l, i.ε k l = 0) (k : I) :
    ¬∃ f : QuantumTorusCat.of i ⟶ QuantumTorusCat.of i,
      TorusHom.toRingHom f (X i k) = -X i k := by
  rintro ⟨f, hf⟩
  have h : TorusHom.toRingHom f (X i k) ∈ subtractionFree i :=
    f.2.2 (X_mem_subtractionFree i k)
  rw [hf] at h
  exact neg_X_notMem_subtractionFree i h0 k h

end NonExamples

section Presentation

/-- The skew field of a feed receives the quantum torus algebra `Cluster.Feed.QuantumTorus` of
the feed, the ring given by the generators and the relations of the source: there is a ring
homomorphism from it that sends the generators `X k` and `q ^ (1 / N)` to the elements of the
same names and commutes with the involutions. -/
theorem exists_ringHom_quantumTorus (i : Feed I) :
    ∃ φ : QuantumTorus.Carrier i →+* i.SkewField,
      (∀ k, φ (QuantumTorus.X i k) = X i k) ∧ φ (QuantumTorus.qRoot i) = qRoot i ∧
        ∀ x, star i (φ x) = op (φ (QuantumTorus.starHom i x).unop) := by
  let u : I → i.SkewFieldˣ := fun k => Units.mk0 (X i k) (X_ne_zero i k)
  let t : i.SkewFieldˣ := Units.mk0 (qRoot i) (qRoot_ne_zero i)
  have ht : ∀ k, Commute t (u k) := fun k => Units.ext (qRoot_central i (X i k))
  have hu : ∀ k l, t ^ (-QuantumTorus.scaledSkew i k l) * u k * u l =
      t ^ (-QuantumTorus.scaledSkew i l k) * u l * u k := fun k l => by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul,
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
    exact qRoot_zpow_mul_X_mul_X i k l
  have hX : ∀ k, QuantumTorus.lift i u t ht hu (QuantumTorus.X i k) = X i k :=
    QuantumTorus.lift_X i u t ht hu
  have hq : QuantumTorus.lift i u t ht hu (QuantumTorus.qRoot i) = qRoot i :=
    QuantumTorus.lift_qRoot i u t ht hu
  have h : (star i).comp (QuantumTorus.lift i u t ht hu) =
      (RingHom.op (QuantumTorus.lift i u t ht hu)).comp (QuantumTorus.starHom i) := by
    refine QuantumTorus.ringHom_ext i (fun k => ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, hX, star_X, QuantumTorus.star_X]
      exact congrArg op (hX k).symm
    · rw [RingHom.comp_apply, RingHom.comp_apply, hq, star_qRoot, QuantumTorus.star_qRoot]
      change _ = op (QuantumTorus.lift i u t ht hu ((QuantumTorus.qRoot i)⁻¹ :
        (QuantumTorus.Carrier i)ˣ))
      rw [map_units_inv, hq]
  exact ⟨QuantumTorus.lift i u t ht hu, hX, hq, fun x => congrArg (fun f => f x) h⟩

end Presentation

section Examples

/-- The form of a feed on the lattice `ℤ ^ I` has the Gram matrix `N * ε̂`: its value on the
`k`-th and the `l`-th vectors of the standard basis is the integer `N * ε̂ k l`, which is the
rational number `N * (ε k l / d l)`. -/
theorem torusForm_single [DecidableEq I] (i : Feed I) (k l : I) :
    ((i.torusForm (Pi.single k 1) (Pi.single l 1) : ℤ) : ℚ) =
      QuantumTorus.lcmD i * ((i.ε k l : ℚ) / i.d l) := by
  let : Fintype I := Fintype.ofFinite I
  rw [← QuantumTorus.cast_scaledSkew]
  exact congrArg Int.cast (TorusModel.form_single (Matrix.of (QuantumTorus.scaledSkew i)) k l)

/-- For the feed of type `B₂`, with the matrix `ε` of rows `0, 2` and `-1, 0` and with
`d = (1, 2)`, where `N = 2` and `ε̂ 0 1 = 1`, the relation is `X 0 * X 1 = q ^ 2 * (X 1 * X 0)`:
the exponent of `q ^ (1 / 2)` is `4`. -/
theorem b2_X_mul_X : X QuantumTorus.b2 0 * X QuantumTorus.b2 1 =
    qRoot QuantumTorus.b2 ^ (4 : ℤ) * (X QuantumTorus.b2 1 * X QuantumTorus.b2 0) := by
  rw [X_mul_X, QuantumTorus.scaledSkew, QuantumTorus.lcmD_b2]
  rfl

/-- For the feed with the matrix `ε` of rows `0, 1` and `-1, 0` and with `d = (2, 2)`, where
`N = 2` and `ε̂ 0 1 = 1 / 2`, the relation is `X 0 * X 1 = q * (X 1 * X 0)`: the exponent of
`q ^ (1 / 2)` is `2`. -/
theorem half_X_mul_X : X QuantumTorus.half 0 * X QuantumTorus.half 1 =
    qRoot QuantumTorus.half ^ (2 : ℤ) * (X QuantumTorus.half 1 * X QuantumTorus.half 0) := by
  rw [X_mul_X, QuantumTorus.scaledSkew, QuantumTorus.lcmD_half]
  rfl

/-- For the feed of type `B₂` the generators `X 0` and `X 1` do not commute. -/
theorem b2_X_mul_X_ne :
    X QuantumTorus.b2 0 * X QuantumTorus.b2 1 ≠ X QuantumTorus.b2 1 * X QuantumTorus.b2 0 := by
  rw [b2_X_mul_X]
  intro h
  have h1 : qRoot QuantumTorus.b2 ^ (4 : ℤ) = qRoot QuantumTorus.b2 ^ (0 : ℤ) := by
    rw [zpow_zero]
    exact mul_right_cancel₀ (mul_ne_zero (X_ne_zero _ 1) (X_ne_zero _ 0))
      (h.trans (one_mul _).symm)
  exact absurd (qRoot_zpow_injective _ h1) (by norm_num)

/-- The feed of type `A₂`: the matrix `ε` with rows `0, 1` and `-1, 0`, with `d = (1, 1)`. -/
def a2 : Feed (Fin 2) where
  ε := !![0, 1; -1, 0]
  d := ![1, 1]
  d_pos k := by fin_cases k <;> simp
  skew k l := by fin_cases k <;> fin_cases l <;> simp

/-- The mutation of the feed of type `A₂` in the direction `0`: the matrix `ε` with rows
`0, -1` and `1, 0`, with `d = (1, 1)`. -/
def a2' : Feed (Fin 2) where
  ε := !![0, -1; 1, 0]
  d := ![1, 1]
  d_pos k := by fin_cases k <;> simp
  skew k l := by fin_cases k <;> fin_cases l <;> simp

/-- The quantum mutation of the feed of type `A₂` in the direction `0`: an isomorphism of
`QTor*` that sends `X' 0` to `(X 0)⁻¹` and `X' 1` to `X 1 * (1 + q * X 0)`. -/
theorem a2_exists_iso :
    ∃ μ : QuantumTorusCat.of a2' ≅ QuantumTorusCat.of a2,
      TorusHom.toRingHom μ.hom (qRoot a2') = qRoot a2 ∧
      TorusHom.toRingHom μ.hom (X a2' 0) = (X a2 0)⁻¹ ∧
      TorusHom.toRingHom μ.hom (X a2' 1) = X a2 1 * (1 + qRoot a2 * X a2 0) := by
  have hε : a2'.ε = matrixMutation id a2.ε 0 := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [a2, a2', matrixMutation]
  have hd : ∀ l, a2.d l = 1 := fun l => by fin_cases l <;> rfl
  have hd' : ∀ l, a2'.d l = 1 := fun l => by fin_cases l <;> rfl
  obtain ⟨μ, hq, h0, h1⟩ := exists_iso_mutation a2 a2' 0 hd hd' hε
  refine ⟨μ, hq, h0, ?_⟩
  have h := (h1 1 (by decide)).1 (by simp [a2])
  have hn : (a2.ε 1 0).natAbs = 1 := by simp [a2]
  rw [hn] at h
  simpa using h

end Examples

end QuantumTorusCatSanity

end Cluster
