import Canon.Algebra.QuiverHeckeAlgebra
import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Matrix.Reflection
import Mathlib.Data.Fintype.Pi

/-!
# Tests for the quiver Hecke algebra `H_n(Q)`

* Values of polynomials: the helpers `evalAt` and `divDiffAt` on monomials, constants and
  variables; in a commutative algebra they are the usual value and the divided difference.
* The relations (1)–(8) hold in `H_n(Q)`; on two strands of the same colour relation (8) is
  that of the nil Hecke algebra, and for a zero diagonal their crossing has square zero.
* The universal property among algebras without unit (`existsUnique_hom`), and the algebra with
  a unit as `H_n(Q)` with a unit adjoined (`one_notMem`, `exists_eq_algebraMap_add`).
* Rouquier's remarks: the sum of the `1_ν` is a unit when `I` is finite, there is no unit for
  one strand and infinite `I`, and `H_0(Q) = k`.
* An example with three strands and two colours, acting on a module of rank `3`, where the
  right sides of the relations (5) and (7) are computed and are not zero.
* The algebra `QuiverHecke.algebra` of the library on 2-Kac–Moody algebras is this one.
-/

noncomputable section

namespace QuiverHeckeAlgebra

open MvPolynomial (X C monomial)

variable {k : Type*} [CommRing k] {I : Type*} {n : ℕ}

section Values

variable {A : Type*} [Ring A] [Algebra k A] (x y z e : A)

/-- The value of the monomial `c u ^ r v ^ s` at `(x, y)`, with `e` in the place of `1`, is
`c • (x ^ r * y ^ s * e)`. -/
theorem evalAt_monomial (m : Fin 2 →₀ ℕ) (c : k) :
    evalAt x y e (monomial m c) = c • (x ^ m 0 * y ^ m 1 * e) := by
  have h : monomial m c = c • MvPolynomial.basisMonomials (Fin 2) k m := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [evalAt, h, map_smul, Module.Basis.constr_basis]

/-- A constant `c` has the value `c • e`: constants are read as multiples of `e`. -/
theorem evalAt_C (c : k) : evalAt x y e (C c) = c • e := by
  have := evalAt_monomial x y e 0 c
  simpa using this

/-- The variable `u` has the value `x * e`. -/
theorem evalAt_X_zero : evalAt x y e (X 0 : MvPolynomial (Fin 2) k) = x * e := by
  have := evalAt_monomial (k := k) x y e (Finsupp.single 0 1) 1
  simpa [MvPolynomial.X] using this

/-- The variable `v` has the value `y * e`. -/
theorem evalAt_X_one : evalAt x y e (X 1 : MvPolynomial (Fin 2) k) = y * e := by
  have := evalAt_monomial (k := k) x y e (Finsupp.single 1 1) 1
  simpa [MvPolynomial.X] using this

/-- The divided difference of the monomial `c u ^ r v ^ s`. -/
theorem divDiffAt_monomial (m : Fin 2 →₀ ℕ) (c : k) :
    divDiffAt x y z e (monomial m c) =
      c • ((∑ p ∈ Finset.range (m 0), x ^ p * z ^ (m 0 - 1 - p)) * y ^ m 1 * e) := by
  have h : monomial m c = c • MvPolynomial.basisMonomials (Fin 2) k m := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [divDiffAt, h, map_smul, Module.Basis.constr_basis]

/-- The divided difference of a constant is `0`. -/
theorem divDiffAt_C (c : k) : divDiffAt x y z e (C c) = 0 := by
  have := divDiffAt_monomial x y z e 0 c
  simpa using this

/-- The divided difference of `u` is `e`: `(w - u) / (w - u) = 1`. -/
theorem divDiffAt_X_zero : divDiffAt x y z e (X 0 : MvPolynomial (Fin 2) k) = e := by
  have := divDiffAt_monomial (k := k) x y z e (Finsupp.single 0 1) 1
  simpa [MvPolynomial.X] using this

/-- The divided difference of `v` is `0`: `(v - v) / (w - u) = 0`. -/
theorem divDiffAt_X_one : divDiffAt x y z e (X 1 : MvPolynomial (Fin 2) k) = 0 := by
  have := divDiffAt_monomial (k := k) x y z e (Finsupp.single 1 1) 1
  simpa [MvPolynomial.X] using this

/-- With `0` in the place of `1` every value is `0`. -/
theorem evalAt_zero (P : MvPolynomial (Fin 2) k) : evalAt x y (0 : A) P = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c => simp [evalAt_monomial]
  | add p q hp hq => simp [hp, hq]

/-- With `0` in the place of `1` every divided difference is `0`. -/
theorem divDiffAt_zero (P : MvPolynomial (Fin 2) k) : divDiffAt x y z (0 : A) P = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c => simp [divDiffAt_monomial]
  | add p q hp hq => simp [hp, hq]

variable {B : Type*} [Ring B] [Algebra k B] (φ : A →ₐ[k] B)

/-- Homomorphisms of algebras commute with values of polynomials. -/
theorem map_evalAt (P : MvPolynomial (Fin 2) k) :
    φ (evalAt x y e P) = evalAt (φ x) (φ y) (φ e) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c => simp [evalAt_monomial]
  | add p q hp hq => simp [hp, hq]

/-- Homomorphisms of algebras commute with divided differences. -/
theorem map_divDiffAt (P : MvPolynomial (Fin 2) k) :
    φ (divDiffAt x y z e P) = divDiffAt (φ x) (φ y) (φ z) (φ e) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c => simp [divDiffAt_monomial]
  | add p q hp hq => simp [hp, hq]

end Values

section Commutative

variable {A : Type*} [CommRing A] [Algebra k A] (x y z e : A)

/-- In a commutative algebra the value is the usual one, times `e`: `P(x, y) e`. -/
theorem evalAt_eq_aeval (P : MvPolynomial (Fin 2) k) :
    evalAt x y e P = MvPolynomial.aeval ![x, y] P * e := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [evalAt_monomial, MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod_fintype _ _
      (fun i => pow_zero _)]
    simp [Fin.prod_univ_two, mul_assoc]
  | add p q hp hq => simp [hp, hq, add_mul]

/-- The divided difference is what its name says: multiplied by `z - x` it is
`P(z, y) e - P(x, y) e`. -/
theorem sub_mul_divDiffAt (P : MvPolynomial (Fin 2) k) :
    (z - x) * divDiffAt x y z e P = evalAt z y e P - evalAt x y e P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [divDiffAt_monomial, evalAt_monomial, evalAt_monomial, ← smul_sub, mul_smul_comm]
    congr 1
    have h := geom_sum₂_mul x z (m 0)
    rw [← sub_mul, ← sub_mul, ← neg_sub (x ^ m 0), ← h]
    ring
  | add p q hp hq => simp [hp, hq, mul_add]; abel

end Commutative

section Relations

variable (Q : Matrix I I (MvPolynomial (Fin 2) k))

namespace Relation

open FreeAlgebra

variable {Q}

open scoped Classical in
/-- Relation (1) is one of the defining relations. -/
theorem idem_mul_idem (ν ν' : Fin n → I) :
    Relation Q (ι k (.idem ν) * ι k (.idem ν')) (if ν = ν' then ι k (.idem ν) else 0) :=
  Or.inl ⟨ν, ν', rfl, rfl⟩

/-- Relation (2) is one of the defining relations. -/
theorem cross_eq (i : Fin (n - 1)) (ν : Fin n → I) :
    Relation Q (ι k (.cross i ν)) (ι k (.idem (ν ∘ swap i)) * ι k (.cross i ν) * ι k (.idem ν)) :=
  Or.inr <| Or.inl ⟨i, ν, rfl, rfl⟩

/-- Relation (3) is one of the defining relations. -/
theorem dot_eq (a : Fin n) (ν : Fin n → I) :
    Relation Q (ι k (.dot a ν)) (ι k (.idem ν) * ι k (.dot a ν) * ι k (.idem ν)) :=
  Or.inr <| Or.inr <| Or.inl ⟨a, ν, rfl, rfl⟩

/-- Relation (4) is one of the defining relations. -/
theorem dot_comm (a b : Fin n) (ν : Fin n → I) :
    Relation Q (ι k (.dot a ν) * ι k (.dot b ν)) (ι k (.dot b ν) * ι k (.dot a ν)) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨a, b, ν, rfl, rfl⟩

/-- Relation (5) is one of the defining relations. -/
theorem cross_mul_cross (i : Fin (n - 1)) (ν : Fin n → I) :
    Relation Q (ι k (.cross i (ν ∘ swap i)) * ι k (.cross i ν))
      (evalAt (ι k (.dot (fst i) ν)) (ι k (.dot (snd i) ν)) (ι k (.idem ν))
        (Q (ν (fst i)) (ν (snd i)))) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, ν, rfl, rfl⟩

/-- Relation (6) is one of the defining relations. -/
theorem cross_comm (i j : Fin (n - 1)) (ν : Fin n → I) (h : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    Relation Q (ι k (.cross i (ν ∘ swap j)) * ι k (.cross j ν))
      (ι k (.cross j (ν ∘ swap i)) * ι k (.cross i ν)) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, j, ν, h, rfl, rfl⟩

open scoped Classical in
/-- Relation (7) is one of the defining relations. -/
theorem braid (i j : Fin (n - 1)) (ν : Fin n → I) (h : j.1 = i.1 + 1) :
    Relation Q
      (ι k (.cross j (ν ∘ swap j ∘ swap i)) * ι k (.cross i (ν ∘ swap j)) * ι k (.cross j ν) -
        ι k (.cross i (ν ∘ swap i ∘ swap j)) * ι k (.cross j (ν ∘ swap i)) * ι k (.cross i ν))
      (if ν (fst i) = ν (snd j) then
        divDiffAt (ι k (.dot (fst i) ν)) (ι k (.dot (snd i) ν)) (ι k (.dot (snd j) ν))
          (ι k (.idem ν)) (Q (ν (fst i)) (ν (snd i)))
      else 0) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, j, ν, h, rfl, rfl⟩

open scoped Classical in
/-- Relation (8) is one of the defining relations. -/
theorem cross_mul_dot (i : Fin (n - 1)) (a : Fin n) (ν : Fin n → I) :
    Relation Q
      (ι k (.cross i ν) * ι k (.dot a ν) - ι k (.dot (swap i a) (ν ∘ swap i)) * ι k (.cross i ν))
      (if ν (fst i) = ν (snd i) then
        (if a = fst i then -ι k (.idem ν) else if a = snd i then ι k (.idem ν) else 0)
      else 0) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨i, a, ν, rfl, rfl⟩

end Relation

/-- A defining relation holds between the classes of its two sides. -/
theorem Envelope.mk_eq_of_relation {p q : FreeAlgebra k (Generator I n)} (h : Relation Q p q) :
    RingQuot.mkAlgHom k (Relation Q) p = RingQuot.mkAlgHom k (Relation Q) q :=
  RingQuot.mkAlgHom_rel k h

/-- The class of a generator of the free algebra is the generator of the presented algebra. -/
theorem Envelope.mk_ι (g : Generator I n) :
    RingQuot.mkAlgHom k (Relation Q) (FreeAlgebra.ι k g) = Envelope.gen Q g :=
  rfl

/-- The element `1_ν` of `H_n(Q)`, seen in the algebra with a unit. -/
theorem coe_idem (ν : Fin n → I) : (idem Q ν : Envelope Q n) = Envelope.gen Q (.idem ν) :=
  rfl

/-- The element `x_{a,ν}` of `H_n(Q)`, seen in the algebra with a unit. -/
theorem coe_dot (a : Fin n) (ν : Fin n → I) :
    (dot Q a ν : Envelope Q n) = Envelope.gen Q (.dot a ν) :=
  rfl

/-- The element `τ_{i,ν}` of `H_n(Q)`, seen in the algebra with a unit. -/
theorem coe_cross (i : Fin (n - 1)) (ν : Fin n → I) :
    (cross Q i ν : Envelope Q n) = Envelope.gen Q (.cross i ν) :=
  rfl

/-- Relation (1): the `1_ν` are orthogonal idempotents. -/
theorem idem_mul_idem [DecidableEq I] (ν ν' : Fin n → I) :
    idem Q ν * idem Q ν' = if ν = ν' then idem Q ν else 0 := by
  have h := Envelope.mk_eq_of_relation Q (Relation.idem_mul_idem (Q := Q) ν ν')
  apply Subtype.ext
  split_ifs with hν
  · simpa [hν, Envelope.mk_ι, coe_idem, coe_dot, coe_cross] using h
  · simpa [hν, Envelope.mk_ι, coe_idem, coe_dot, coe_cross] using h

/-- `1_ν` is an idempotent. -/
theorem idem_mul_self (ν : Fin n → I) : idem Q ν * idem Q ν = idem Q ν := by
  classical simp [idem_mul_idem]

/-- Relation (2): `τ_{i,ν}` goes from `ν` to `s_i(ν)`. -/
theorem cross_eq (i : Fin (n - 1)) (ν : Fin n → I) :
    cross Q i ν = idem Q (ν ∘ swap i) * cross Q i ν * idem Q ν :=
  Subtype.ext <| by
    simpa [Envelope.mk_ι, coe_idem, coe_dot, coe_cross] using
      Envelope.mk_eq_of_relation Q (Relation.cross_eq (Q := Q) i ν)

/-- Relation (3): `x_{a,ν}` goes from `ν` to `ν`. -/
theorem dot_eq (a : Fin n) (ν : Fin n → I) : dot Q a ν = idem Q ν * dot Q a ν * idem Q ν :=
  Subtype.ext <| by
    simpa [Envelope.mk_ι, coe_idem, coe_dot, coe_cross] using
      Envelope.mk_eq_of_relation Q (Relation.dot_eq (Q := Q) a ν)

/-- Relation (4): the dots on one sequence commute. -/
theorem dot_comm (a b : Fin n) (ν : Fin n → I) : dot Q a ν * dot Q b ν = dot Q b ν * dot Q a ν :=
  Subtype.ext <| by
    simpa [Envelope.mk_ι, coe_idem, coe_dot, coe_cross] using
      Envelope.mk_eq_of_relation Q (Relation.dot_comm (Q := Q) a b ν)

/-- Relation (5): `τ_{i,s_i(ν)} τ_{i,ν} = Q_{ν_i,ν_{i+1}}(x_{i,ν}, x_{i+1,ν})`, the value being
taken with `1_ν` in the place of `1`. -/
theorem cross_mul_cross (i : Fin (n - 1)) (ν : Fin n → I) :
    ((cross Q i (ν ∘ swap i) * cross Q i ν : QuiverHeckeAlgebra Q n) : Envelope Q n) =
      evalAt (dot Q (fst i) ν : Envelope Q n) (dot Q (snd i) ν) (idem Q ν)
        (Q (ν (fst i)) (ν (snd i))) := by
  simpa [Envelope.mk_ι, coe_idem, coe_dot, coe_cross, map_evalAt] using
    Envelope.mk_eq_of_relation Q (Relation.cross_mul_cross (Q := Q) i ν)

/-- Relation (6): crossings of disjoint pairs of strands commute. -/
theorem cross_comm (i j : Fin (n - 1)) (ν : Fin n → I) (h : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    cross Q i (ν ∘ swap j) * cross Q j ν = cross Q j (ν ∘ swap i) * cross Q i ν :=
  Subtype.ext <| by
    simpa [Envelope.mk_ι, coe_idem, coe_dot, coe_cross] using
      Envelope.mk_eq_of_relation Q (Relation.cross_comm (Q := Q) i j ν h)

/-- Relation (7): the braid relation holds up to the divided difference of `Q_{ν_i,ν_{i+1}}`
when `ν_i = ν_{i+2}`, and exactly otherwise. Here `j = i + 1`. -/
theorem braid [DecidableEq I] (i j : Fin (n - 1)) (ν : Fin n → I) (h : j.1 = i.1 + 1) :
    ((cross Q j (ν ∘ swap j ∘ swap i) * cross Q i (ν ∘ swap j) * cross Q j ν -
        cross Q i (ν ∘ swap i ∘ swap j) * cross Q j (ν ∘ swap i) * cross Q i ν :
        QuiverHeckeAlgebra Q n) : Envelope Q n) =
      if ν (fst i) = ν (snd j) then
        divDiffAt (dot Q (fst i) ν : Envelope Q n) (dot Q (snd i) ν) (dot Q (snd j) ν)
          (idem Q ν) (Q (ν (fst i)) (ν (snd i)))
      else 0 := by
  have h := Envelope.mk_eq_of_relation Q (Relation.braid (Q := Q) i j ν h)
  split_ifs with hν
  · simpa [hν, Envelope.mk_ι, coe_idem, coe_dot, coe_cross, map_divDiffAt] using h
  · simpa [hν, Envelope.mk_ι, coe_idem, coe_dot, coe_cross] using h

/-- Relation (8): a dot slides through a crossing, up to `∓1_ν` when the two strands have the
same colour. -/
theorem cross_mul_dot [DecidableEq I] (i : Fin (n - 1)) (a : Fin n) (ν : Fin n → I) :
    cross Q i ν * dot Q a ν - dot Q (swap i a) (ν ∘ swap i) * cross Q i ν =
      if ν (fst i) = ν (snd i) then
        (if a = fst i then -idem Q ν else if a = snd i then idem Q ν else 0)
      else 0 := by
  have h := Envelope.mk_eq_of_relation Q (Relation.cross_mul_dot (Q := Q) i a ν)
  apply Subtype.ext
  split_ifs with hν ha hb
  · rw [if_pos hν, if_pos ha] at h
    simpa [Envelope.mk_ι, coe_idem, coe_dot, coe_cross] using h
  · rw [if_pos hν, if_neg ha, if_pos hb] at h
    simpa [Envelope.mk_ι, coe_idem, coe_dot, coe_cross] using h
  · rw [if_pos hν, if_neg ha, if_neg hb] at h
    simpa [Envelope.mk_ι, coe_idem, coe_dot, coe_cross] using h
  · rw [if_neg hν] at h
    simpa [Envelope.mk_ι, coe_idem, coe_dot, coe_cross] using h

end Relations

section Universal

variable (Q : Matrix I I (MvPolynomial (Fin 2) k))

/-- Every element of `H_n(Q)` is made from the generators by sums, products and multiples: a
property that holds for the generators and is kept by these operations holds for all
elements. -/
theorem induction {p : QuiverHeckeAlgebra Q n → Prop} (gen : ∀ g, p (gen Q g))
    (add : ∀ x y, p x → p y → p (x + y)) (zero : p 0) (mul : ∀ x y, p x → p y → p (x * y))
    (smul : ∀ (c : k) (x), p x → p (c • x)) (h : QuiverHeckeAlgebra Q n) : p h := by
  obtain ⟨x, hx⟩ := h
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact gen g
  | add x y hx hy px py => exact add _ _ px py
  | zero => exact zero
  | mul x y hx hy px py => exact mul _ _ px py
  | smul c x hx px => exact smul c _ px

/-- Two homomorphisms from `H_n(Q)` that agree on the generators are equal. -/
theorem hom_ext {B : Type*} [NonUnitalNonAssocSemiring B] [Module k B]
    {φ ψ : QuiverHeckeAlgebra Q n →ₙₐ[k] B} (h : ∀ g, φ (gen Q g) = ψ (gen Q g)) : φ = ψ := by
  ext x
  induction x using induction Q with
  | gen g => exact h g
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | zero => rw [map_zero, map_zero]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | smul c x hx => rw [map_smul, map_smul, hx]

/-- A family `f` of elements of a `k`-algebra with a unit, indexed by the generators, satisfies
the relations of `H_n(Q)`. -/
def Satisfies {A : Type*} [Ring A] [Algebra k A] (f : Generator I n → A) : Prop :=
  ∀ ⦃p q⦄, Relation Q p q → FreeAlgebra.lift k f p = FreeAlgebra.lift k f q

variable {Q}

/-- The homomorphism from `H_n(Q)` to a `k`-algebra with a unit given by elements that satisfy
the relations. -/
def lift {A : Type*} [Ring A] [Algebra k A] (f : Generator I n → A) (hf : Satisfies Q f) :
    QuiverHeckeAlgebra Q n →ₙₐ[k] A :=
  (RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, hf⟩ : Envelope Q n →ₐ[k] A).toNonUnitalAlgHom.comp
    (NonUnitalSubalgebraClass.subtype (QuiverHeckeAlgebra Q n))

/-- The homomorphism given by `f` sends each generator to its image by `f`. -/
theorem lift_gen {A : Type*} [Ring A] [Algebra k A] (f : Generator I n → A) (hf : Satisfies Q f)
    (g : Generator I n) : lift f hf (gen Q g) = f g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k (FreeAlgebra.lift k f) hf (FreeAlgebra.ι k g)).trans
    (FreeAlgebra.lift_ι_apply f g)

/-- The generators of `H_n(Q)` satisfy the relations, in the algebra with a unit. -/
theorem satisfies_gen :
    Satisfies Q fun g => ((gen Q g : QuiverHeckeAlgebra Q n) : Envelope Q n) := by
  intro p q h
  have key : FreeAlgebra.lift k (fun g => ((gen Q g : QuiverHeckeAlgebra Q n) : Envelope Q n)) =
      RingQuot.mkAlgHom k (Relation Q) := by
    ext g
    simp [gen, Envelope.gen]
  rw [key]
  exact Envelope.mk_eq_of_relation Q h

/-- The universal property of `H_n(Q)` among the `k`-algebras without unit: elements `f g` of
such an algebra `B` that satisfy the relations, read in the algebra `B` with a unit adjoined,
are the images of the generators by exactly one homomorphism `H_n(Q) → B`. -/
theorem existsUnique_hom {B : Type*} [NonUnitalRing B] [Module k B] [IsScalarTower k B B]
    [SMulCommClass k B B] (f : Generator I n → B)
    (hf : Satisfies Q fun g => (f g : Unitization k B)) :
    ∃! φ : QuiverHeckeAlgebra Q n →ₙₐ[k] B, ∀ g, φ (gen Q g) = f g := by
  have hfst : ∀ h, (lift _ hf h).fst = 0 := by
    intro h
    induction h using induction Q with
    | gen g => rw [lift_gen, Unitization.fst_inr]
    | add x y hx hy => rw [map_add, Unitization.fst_add, hx, hy, add_zero]
    | zero => rw [map_zero, Unitization.fst_zero]
    | mul x y hx hy => rw [map_mul, Unitization.fst_mul, hx, hy, mul_zero]
    | smul c x hx => rw [map_smul, Unitization.fst_smul, hx, smul_zero]
  refine ⟨{ toFun := fun h => (lift _ hf h).snd
            map_smul' := fun c h => by simp
            map_zero' := by simp
            map_add' := fun x y => by simp
            map_mul' := fun x y => by simp [Unitization.snd_mul, hfst] }, fun g => ?_,
    fun ψ hψ => hom_ext Q fun g => ?_⟩
  · change (lift _ hf (gen Q g)).snd = f g
    rw [lift_gen, Unitization.snd_inr]
  · rw [hψ g]
    change f g = (lift _ hf (gen Q g)).snd
    rw [lift_gen, Unitization.snd_inr]

/-- The zero family satisfies the relations: none of them has a constant term. -/
theorem satisfies_zero {A : Type*} [Ring A] [Algebra k A] :
    Satisfies Q fun _ : Generator I n => (0 : A) := by
  intro p q h
  rcases h with ⟨ν, ν', rfl, rfl⟩ | ⟨i, ν, rfl, rfl⟩ | ⟨a, ν, rfl, rfl⟩ | ⟨a, b, ν, rfl, rfl⟩ |
    ⟨i, ν, rfl, rfl⟩ | ⟨i, j, ν, -, rfl, rfl⟩ | ⟨i, j, ν, -, rfl, rfl⟩ | ⟨i, a, ν, rfl, rfl⟩ <;>
    simp [apply_ite (FreeAlgebra.lift k _), map_evalAt, map_divDiffAt, evalAt_zero,
      divDiffAt_zero]

end Universal

section Unit

variable (Q : Matrix I I (MvPolynomial (Fin 2) k))

/-- The unit of the algebra with a unit is not in `H_n(Q)`: the presentation is one of algebras
without unit, and no unit is put in. -/
theorem one_notMem [Nontrivial k] : (1 : Envelope Q n) ∉ QuiverHeckeAlgebra Q n := by
  intro h1
  have key : ∀ h : QuiverHeckeAlgebra Q n, lift (fun _ => (0 : k)) satisfies_zero h = 0 := by
    intro h
    induction h using induction Q with
    | gen g => exact lift_gen _ _ g
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | zero => exact map_zero _
    | mul x y hx hy => rw [map_mul, hx, zero_mul]
    | smul c x hx => rw [map_smul, hx, smul_zero]
  have h0 := key ⟨1, h1⟩
  change (RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k _, satisfies_zero⟩ : Envelope Q n →ₐ[k] k) 1
    = 0 at h0
  rw [map_one] at h0
  exact one_ne_zero h0

/-- The algebra with a unit is `H_n(Q)` with a unit adjoined: each of its elements is a multiple
of `1` plus an element of `H_n(Q)`. -/
theorem exists_eq_algebraMap_add (z : Envelope Q n) :
    ∃ (c : k) (h : QuiverHeckeAlgebra Q n), z = algebraMap k (Envelope Q n) c + h := by
  obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective k (Relation Q (n := n)) z
  induction p using FreeAlgebra.induction with
  | grade0 c => exact ⟨c, 0, by simp⟩
  | grade1 g => exact ⟨0, gen Q g, by simp [gen, Envelope.gen]⟩
  | mul a b ha hb =>
    obtain ⟨c, h, hc⟩ := ha
    obtain ⟨d, h', hd⟩ := hb
    refine ⟨c * d, c • h' + d • h + h * h', ?_⟩
    rw [map_mul, hc, hd]
    simp only [map_mul, AddMemClass.coe_add, SetLike.val_smul, MulMemClass.coe_mul,
      Algebra.smul_def]
    have hcomm := Algebra.commutes d (h : Envelope Q n)
    rw [add_mul, mul_add, mul_add, ← hcomm]
    abel
  | add a b ha hb =>
    obtain ⟨c, h, hc⟩ := ha
    obtain ⟨d, h', hd⟩ := hb
    refine ⟨c + d, h + h', ?_⟩
    rw [map_add, hc, hd, map_add, AddMemClass.coe_add]
    abel

/-- Every element of `H_n(Q)` is killed on the right by all the `1_ν` but finitely many. -/
theorem exists_finset_mul_idem_eq_zero (h : QuiverHeckeAlgebra Q n) :
    ∃ S : Finset (Fin n → I), ∀ ν, ν ∉ S → h * idem Q ν = 0 := by
  classical
  induction h using induction Q with
  | gen g =>
    rcases g with μ | ⟨a, μ⟩ | ⟨i, μ⟩
    · refine ⟨{μ}, fun ν hν => ?_⟩
      change idem Q μ * idem Q ν = 0
      rw [idem_mul_idem, if_neg (fun h => hν (by simp [h]))]
    · refine ⟨{μ}, fun ν hν => ?_⟩
      change dot Q a μ * idem Q ν = 0
      rw [dot_eq, mul_assoc, idem_mul_idem, if_neg (fun h => hν (by simp [h])), mul_zero]
    · refine ⟨{μ}, fun ν hν => ?_⟩
      change cross Q i μ * idem Q ν = 0
      rw [cross_eq, mul_assoc, idem_mul_idem, if_neg (fun h => hν (by simp [h])), mul_zero]
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨T, hT⟩ := hy
    refine ⟨S ∪ T, fun ν hν => ?_⟩
    rw [Finset.mem_union, not_or] at hν
    rw [add_mul, hS ν hν.1, hT ν hν.2, add_zero]
  | zero => exact ⟨∅, fun ν _ => zero_mul _⟩
  | mul x y hx hy =>
    obtain ⟨T, hT⟩ := hy
    exact ⟨T, fun ν hν => by rw [mul_assoc, hT ν hν, mul_zero]⟩
  | smul c x hx =>
    obtain ⟨S, hS⟩ := hx
    exact ⟨S, fun ν hν => by rw [smul_mul_assoc, hS ν hν, smul_zero]⟩

variable [Fintype I]

/-- Rouquier's Remark 3.5, on the left: when `I` is finite, the sum of the `1_ν` is a unit of
`H_n(Q)`. -/
theorem sum_idem_mul (h : QuiverHeckeAlgebra Q n) : (∑ ν, idem Q ν) * h = h := by
  classical
  have key : ∀ ν : Fin n → I, (∑ μ, idem Q μ) * idem Q ν = idem Q ν := fun ν => by
    simp [Finset.sum_mul, idem_mul_idem]
  induction h using induction Q with
  | gen g =>
    rcases g with ν | ⟨a, ν⟩ | ⟨i, ν⟩
    · exact key ν
    · change _ * dot Q a ν = dot Q a ν
      rw [dot_eq, ← mul_assoc, ← mul_assoc, key]
    · change _ * cross Q i ν = cross Q i ν
      rw [cross_eq, ← mul_assoc, ← mul_assoc, key]
  | add x y hx hy => rw [mul_add, hx, hy]
  | zero => exact mul_zero _
  | mul x y hx hy => rw [← mul_assoc, hx]
  | smul c x hx => rw [mul_smul_comm, hx]

/-- Rouquier's Remark 3.5, on the right. -/
theorem mul_sum_idem (h : QuiverHeckeAlgebra Q n) : h * ∑ ν, idem Q ν = h := by
  classical
  have key : ∀ ν : Fin n → I, idem Q ν * ∑ μ, idem Q μ = idem Q ν := fun ν => by
    simp [Finset.mul_sum, idem_mul_idem]
  induction h using induction Q with
  | gen g =>
    rcases g with ν | ⟨a, ν⟩ | ⟨i, ν⟩
    · exact key ν
    · change dot Q a ν * _ = dot Q a ν
      rw [dot_eq, mul_assoc, key]
    · change cross Q i ν * _ = cross Q i ν
      rw [cross_eq, mul_assoc, key]
  | add x y hx hy => rw [add_mul, hx, hy]
  | zero => exact zero_mul _
  | mul x y hx hy => rw [mul_assoc, hy]
  | smul c x hx => rw [smul_mul_assoc, hx]

end Unit

section Small

variable (Q : Matrix I I (MvPolynomial (Fin 2) k))

/-- The elements `1` in the place of the only generator `1_∅` of `H_0(Q)` satisfy the
relations. -/
theorem satisfies_one : Satisfies Q fun _ : Generator I 0 => (1 : k) := by
  intro p q h
  rcases h with ⟨ν, ν', rfl, rfl⟩ | ⟨i, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨i, -⟩ | ⟨i, -⟩ | ⟨i, -⟩ | ⟨i, -⟩
  · simp [Subsingleton.elim ν ν']
  all_goals first | exact i.elim0 | exact a.elim0

/-- Without strands the algebra is the ring of scalars: `H_0(Q) = k`, as Rouquier puts it. -/
theorem exists_bijective_zero :
    ∃ ρ : QuiverHeckeAlgebra Q 0 →ₙₐ[k] k, Function.Bijective ρ := by
  refine ⟨lift _ (satisfies_one Q), ?_, fun c => ⟨c • idem Q ![], ?_⟩⟩
  · have key : ∀ h : QuiverHeckeAlgebra Q 0, h = lift _ (satisfies_one Q) h • idem Q ![] := by
      intro h
      induction h using induction Q with
      | gen g =>
        rw [lift_gen, one_smul]
        rcases g with ν | ⟨a, ν⟩ | ⟨i, ν⟩
        · rw [Subsingleton.elim ν ![]]
          rfl
        · exact a.elim0
        · exact i.elim0
      | add x y hx hy => rw [map_add, add_smul, ← hx, ← hy]
      | zero => rw [map_zero, zero_smul]
      | mul x y hx hy =>
        nth_rewrite 1 [hx, hy]
        rw [smul_mul_smul_comm, idem_mul_self, map_mul]
      | smul c x hx => rw [map_smul, smul_assoc, ← hx]
    intro x y hxy
    rw [key x, key y, hxy]
  · rw [map_smul]
    change c • lift _ (satisfies_one Q) (gen Q (.idem ![])) = c
    rw [lift_gen, smul_eq_mul, mul_one]

open Polynomial in
/-- On one strand, the polynomials `1` and `X` in the places of `1_ν₀` and `x_{1,ν₀}`, and `0`
in the places of the other generators, satisfy the relations. -/
theorem satisfies_polynomial [DecidableEq I] (ν₀ : Fin 1 → I) :
    Satisfies Q fun g : Generator I 1 =>
      match g with
      | .idem ν => if ν = ν₀ then (1 : k[X]) else 0
      | .dot _ ν => if ν = ν₀ then (X : k[X]) else 0
      | .cross _ _ => 0 := by
  intro p q h
  rcases h with ⟨ν, ν', rfl, rfl⟩ | ⟨i, -⟩ | ⟨a, ν, rfl, rfl⟩ | ⟨a, b, ν, rfl, rfl⟩ | ⟨i, -⟩ |
    ⟨i, -⟩ | ⟨i, -⟩ | ⟨i, -⟩
  · by_cases h : ν = ν'
    · subst h
      by_cases h' : ν = ν₀ <;> simp [h']
    · by_cases h' : ν = ν₀
      · subst h'
        simp [h, Ne.symm h]
      · simp [h, h']
  · exact i.elim0
  · by_cases h' : ν = ν₀ <;> simp [h']
  · simp
  all_goals exact i.elim0

open Polynomial in
/-- On one strand each `1_ν` is not zero and its dot is not nilpotent, whatever `Q` is: there is
a homomorphism to the polynomials with `1_ν₀ ↦ 1`, `x_{1,ν₀} ↦ X` and `1_ν ↦ 0` for the other
`ν`. -/
theorem exists_hom_polynomial [DecidableEq I] (ν₀ : Fin 1 → I) :
    ∃ ρ : QuiverHeckeAlgebra Q 1 →ₙₐ[k] k[X], ρ (idem Q ν₀) = 1 ∧ ρ (dot Q 0 ν₀) = Polynomial.X ∧
      ∀ ν, ν ≠ ν₀ → ρ (idem Q ν) = 0 := by
  refine ⟨lift _ (satisfies_polynomial Q ν₀), ?_, ?_, fun ν hν => ?_⟩
  · exact (lift_gen _ _ (.idem ν₀)).trans (if_pos rfl)
  · exact (lift_gen _ _ (.dot 0 ν₀)).trans (if_pos rfl)
  · exact (lift_gen _ _ (.idem ν)).trans (if_neg hν)

/-- `H_1(Q)` has no unit when `I` is infinite: the algebra is not unitary in general. -/
theorem not_exists_left_unit [Infinite I] [Nontrivial k] :
    ¬∃ e : QuiverHeckeAlgebra Q 1, ∀ h, e * h = h := by
  classical
  rintro ⟨e, he⟩
  obtain ⟨S, hS⟩ := exists_finset_mul_idem_eq_zero Q e
  obtain ⟨ν, hν⟩ := Infinite.exists_notMem_finset S
  obtain ⟨ρ, h1, -, -⟩ := exists_hom_polynomial Q ν
  have h0 := congrArg ρ ((he (idem Q ν)).symm.trans (hS ν hν))
  rw [h1, map_zero] at h0
  exact one_ne_zero h0

end Small

section ThreeStrands

/-- Two colours joined by an arrow: `Q_{0,1} = u - v`, `Q_{1,0} = v - u` and `Q_{i,i} = 0`. -/
def twoColours (k : Type*) [CommRing k] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  !![0, X 0 - X 1; X 1 - X 0, 0]

/-- Matrices for the generators of `H_3(Q)` with two colours `0`, `1`: a module of rank `3` with
a basis `u₀, u₁` of the part at `ν = (0, 0, 1)` and a basis `w` of the part at `(0, 1, 0)`; the
other `1_ν` act by `0`. On the first part `x_1 : u₀ ↦ u₁`, `x_2 = -x_1`, `x_3 = 0`,
`τ_1 : u₁ ↦ -u₀` and `τ_2 : u₀ ↦ w`; on the second part the dots are `0`, `τ_1 = 0` and
`τ_2 : w ↦ -u₁`. -/
def threeStrands : Generator (Fin 2) 3 → Matrix (Fin 3) (Fin 3) ℤ
  | .idem ν =>
    if ν 0 = 0 ∧ ν 1 = 0 ∧ ν 2 = 1 then !![1, 0, 0; 0, 1, 0; 0, 0, 0]
    else if ν 0 = 0 ∧ ν 1 = 1 ∧ ν 2 = 0 then !![0, 0, 0; 0, 0, 0; 0, 0, 1] else 0
  | .dot a ν =>
    if ν 0 = 0 ∧ ν 1 = 0 ∧ ν 2 = 1 then
      if a = 0 then !![0, 0, 0; 1, 0, 0; 0, 0, 0]
      else if a = 1 then !![0, 0, 0; -1, 0, 0; 0, 0, 0] else 0
    else 0
  | .cross i ν =>
    if ν 0 = 0 ∧ ν 1 = 0 ∧ ν 2 = 1 then
      if i.1 = 0 then !![0, -1, 0; 0, 0, 0; 0, 0, 0] else !![0, 0, 0; 0, 0, 0; 1, 0, 0]
    else if ν 0 = 0 ∧ ν 1 = 1 ∧ ν 2 = 0 then
      if i.1 = 0 then 0 else !![0, 0, 0; 0, 0, -1; 0, 0, 0]
    else 0

/-- The values of the entries of `twoColours`. -/
theorem evalAt_twoColours {A : Type*} [Ring A] [Algebra k A] (x y e : A) (i j : Fin 2) :
    evalAt x y e (twoColours k i j) =
      if i = 0 ∧ j = 1 then x * e - y * e else if i = 1 ∧ j = 0 then y * e - x * e else 0 := by
  fin_cases i <;> fin_cases j <;> simp [twoColours, evalAt_X_zero, evalAt_X_one]

/-- The divided differences of the entries of `twoColours`. -/
theorem divDiffAt_twoColours {A : Type*} [Ring A] [Algebra k A] (x y z e : A) (i j : Fin 2) :
    divDiffAt x y z e (twoColours k i j) =
      if i = 0 ∧ j = 1 then e else if i = 1 ∧ j = 0 then -e else 0 := by
  fin_cases i <;> fin_cases j <;> simp [twoColours, divDiffAt_X_zero, divDiffAt_X_one]

/-- A property of all sequences of three colours may be checked on the `![a, b, c]`. -/
theorem forall_seq {P : (Fin 3 → Fin 2) → Prop} (h : ∀ a b c, P ![a, b, c]) (ν : Fin 3 → Fin 2) :
    P ν := by
  have hν : ν = ![ν 0, ν 1, ν 2] := by
    ext i
    fin_cases i <;> rfl
  rw [hν]
  exact h _ _ _

set_option maxRecDepth 4000 in
/-- The matrices `threeStrands` satisfy the relations of `H_3(Q)` for `Q = twoColours`. -/
theorem satisfies_threeStrands : Satisfies (twoColours ℤ) threeStrands := by
  intro p q h
  rcases h with ⟨ν, ν', rfl, rfl⟩ | ⟨i, ν, rfl, rfl⟩ | ⟨a, ν, rfl, rfl⟩ | ⟨a, b, ν, rfl, rfl⟩ |
    ⟨i, ν, rfl, rfl⟩ | ⟨i, j, ν, h, rfl, rfl⟩ | ⟨i, j, ν, h, rfl, rfl⟩ | ⟨i, a, ν, rfl, rfl⟩
  · split_ifs with h
    · subst h
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      revert ν
      refine forall_seq ?_
      decide +kernel
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, map_zero]
      revert ν'
      refine forall_seq fun a b c => ?_
      revert ν
      refine forall_seq ?_
      revert a b c
      decide +kernel
  · simp only [map_mul, FreeAlgebra.lift_ι_apply]
    revert ν
    refine forall_seq ?_
    revert i
    decide +kernel
  · simp only [map_mul, FreeAlgebra.lift_ι_apply]
    revert ν
    refine forall_seq ?_
    revert a
    decide +kernel
  · simp only [map_mul, FreeAlgebra.lift_ι_apply]
    revert ν
    refine forall_seq ?_
    revert a b
    decide +kernel
  · simp only [evalAt_twoColours, apply_ite (FreeAlgebra.lift ℤ threeStrands), map_mul, map_sub,
      map_zero, FreeAlgebra.lift_ι_apply]
    revert ν
    refine forall_seq ?_
    revert i
    decide +kernel
  · exfalso
    have := i.2
    have := j.2
    omega
  · split_ifs with hν
    · simp only [divDiffAt_twoColours, apply_ite (FreeAlgebra.lift ℤ threeStrands), map_mul,
        map_sub, map_neg, map_zero, FreeAlgebra.lift_ι_apply]
      revert ν
      refine forall_seq ?_
      revert i j
      decide +kernel
    · simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, map_zero]
      revert ν
      refine forall_seq ?_
      revert i j
      decide +kernel
  · split_ifs with hν ha hb
    · simp only [map_mul, map_sub, map_neg, FreeAlgebra.lift_ι_apply]
      revert ν
      refine forall_seq ?_
      revert i a
      decide +kernel
    · simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply]
      revert ν
      refine forall_seq ?_
      revert i a
      decide +kernel
    · simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, map_zero]
      revert ν
      refine forall_seq ?_
      revert i a
      decide +kernel
    · simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, map_zero]
      revert ν
      refine forall_seq ?_
      revert i a
      decide +kernel

/-- An example with three strands and two colours joined by an arrow: `H_3(Q)` acts on a module
of rank `3` by the matrices `threeStrands`. -/
theorem exists_hom_threeStrands :
    ∃ ρ : QuiverHeckeAlgebra (twoColours ℤ) 3 →ₙₐ[ℤ] Matrix (Fin 3) (Fin 3) ℤ,
      ∀ g, ρ (gen (twoColours ℤ) g) = threeStrands g :=
  ⟨lift threeStrands satisfies_threeStrands, lift_gen _ _⟩

/-- In the example `1_{(0,1,0)}` is not zero. -/
theorem idem_ne_zero : idem (twoColours ℤ) ![0, 1, 0] ≠ 0 := by
  obtain ⟨ρ, hρ⟩ := exists_hom_threeStrands
  intro h
  have h' := congrArg ρ h
  rw [map_zero] at h'
  change ρ (gen (twoColours ℤ) (.idem ![0, 1, 0])) = 0 at h'
  rw [hρ] at h'
  revert h'
  decide +kernel

/-- Relation (7) computed in the example at `ν = (0, 1, 0)`: the divided difference of
`Q_{0,1} = u - v` is `1`, so the two sides of the braid relation differ by `1_ν`. -/
theorem braid_twoColours :
    cross (twoColours ℤ) (1 : Fin 2) ![0, 0, 1] * cross (twoColours ℤ) (0 : Fin 2) ![0, 0, 1] *
        cross (twoColours ℤ) (1 : Fin 2) ![0, 1, 0] -
      cross (twoColours ℤ) (0 : Fin 2) ![1, 0, 0] * cross (twoColours ℤ) (1 : Fin 2) ![1, 0, 0] *
        cross (twoColours ℤ) (0 : Fin 2) ![0, 1, 0] = idem (twoColours ℤ) ![0, 1, 0] := by
  have h := braid (twoColours ℤ) (n := 3) (0 : Fin 2) (1 : Fin 2) ![0, 1, 0] rfl
  have h₁ : (![0, 1, 0] : Fin 3 → Fin 2) ∘ swap (n := 3) (1 : Fin 2) = ![0, 0, 1] := by decide
  have h₂ : (![0, 0, 1] : Fin 3 → Fin 2) ∘ swap (n := 3) (0 : Fin 2) = ![0, 0, 1] := by decide
  have h₃ : (![0, 1, 0] : Fin 3 → Fin 2) ∘ swap (n := 3) (0 : Fin 2) = ![1, 0, 0] := by decide
  have h₄ : (![1, 0, 0] : Fin 3 → Fin 2) ∘ swap (n := 3) (1 : Fin 2) = ![1, 0, 0] := by decide
  rw [← Function.comp_assoc, ← Function.comp_assoc, h₁, h₂, h₃, h₄, if_pos (by decide),
    divDiffAt_twoColours, if_pos (by decide)] at h
  exact Subtype.ext h

/-- In the example the braid relation does not hold: `τ_2 τ_1 τ_2 ≠ τ_1 τ_2 τ_1` on
`1_{(0,1,0)}`. -/
theorem braid_ne :
    cross (twoColours ℤ) (1 : Fin 2) ![0, 0, 1] * cross (twoColours ℤ) (0 : Fin 2) ![0, 0, 1] *
        cross (twoColours ℤ) (1 : Fin 2) ![0, 1, 0] ≠
      cross (twoColours ℤ) (0 : Fin 2) ![1, 0, 0] * cross (twoColours ℤ) (1 : Fin 2) ![1, 0, 0] *
        cross (twoColours ℤ) (0 : Fin 2) ![0, 1, 0] := by
  intro h
  apply idem_ne_zero
  rw [← braid_twoColours]
  exact sub_eq_zero.mpr h

/-- Relation (5) computed in the example at `ν = (0, 0, 1)` for the last two strands, of
colours `0` and `1`: `τ_2 τ_2 = x_2 - x_3`, the value of `Q_{0,1} = u - v`. -/
theorem cross_mul_cross_twoColours :
    cross (twoColours ℤ) (1 : Fin 2) ![0, 1, 0] * cross (twoColours ℤ) (1 : Fin 2) ![0, 0, 1] =
      dot (twoColours ℤ) 1 ![0, 0, 1] - dot (twoColours ℤ) 2 ![0, 0, 1] := by
  have h := cross_mul_cross (twoColours ℤ) (n := 3) (1 : Fin 2) ![0, 0, 1]
  have h₁ : (![0, 0, 1] : Fin 3 → Fin 2) ∘ swap (n := 3) (1 : Fin 2) = ![0, 1, 0] := by decide
  have h₂ : fst (n := 3) (1 : Fin 2) = 1 := rfl
  have h₃ : snd (n := 3) (1 : Fin 2) = 2 := rfl
  rw [h₁, evalAt_twoColours, if_pos (by decide), h₂, h₃] at h
  apply Subtype.ext
  rw [h]
  have h₄ := dot_eq (twoColours ℤ) 1 ![0, 0, 1]
  have h₅ := dot_eq (twoColours ℤ) 2 ![0, 0, 1]
  have h₆ := idem_mul_self (twoColours ℤ) ![0, 0, 1]
  have e₁ : dot (twoColours ℤ) 1 ![0, 0, 1] * idem (twoColours ℤ) ![0, 0, 1] =
      dot (twoColours ℤ) 1 ![0, 0, 1] := by
    nth_rewrite 1 [h₄]
    rw [mul_assoc, h₆, ← h₄]
  have e₂ : dot (twoColours ℤ) 2 ![0, 0, 1] * idem (twoColours ℤ) ![0, 0, 1] =
      dot (twoColours ℤ) 2 ![0, 0, 1] := by
    nth_rewrite 1 [h₅]
    rw [mul_assoc, h₆, ← h₅]
  nth_rewrite 2 [← e₁]
  nth_rewrite 2 [← e₂]
  rfl

/-- In the example the two crossings of neighbouring pairs do not commute. -/
theorem cross_mul_cross_ne :
    cross (twoColours ℤ) (1 : Fin 2) ![0, 0, 1] * cross (twoColours ℤ) (0 : Fin 2) ![0, 0, 1] ≠
      cross (twoColours ℤ) (0 : Fin 2) ![0, 1, 0] *
        cross (twoColours ℤ) (1 : Fin 2) ![0, 0, 1] := by
  obtain ⟨ρ, hρ⟩ := exists_hom_threeStrands
  intro h
  have h' := congrArg ρ h
  rw [map_mul, map_mul] at h'
  change ρ (gen _ (.cross 1 ![0, 0, 1])) * ρ (gen _ (.cross 0 ![0, 0, 1])) =
    ρ (gen _ (.cross 0 ![0, 1, 0])) * ρ (gen _ (.cross 1 ![0, 0, 1])) at h'
  rw [hρ, hρ, hρ] at h'
  revert h'
  decide +kernel

end ThreeStrands

section Equal

variable (Q : Matrix I I (MvPolynomial (Fin 2) k))

/-- The two strands of a crossing are different. -/
theorem fst_ne_snd (i : Fin (n - 1)) : fst i ≠ snd i := fun h => by
  have := congrArg Fin.val h
  simp [fst, snd] at this

/-- Exchanging two equal neighbours does not change a sequence. -/
theorem comp_swap_of_eq (i : Fin (n - 1)) (ν : Fin n → I) (h : ν (fst i) = ν (snd i)) :
    ν ∘ swap i = ν := by
  funext a
  rw [Function.comp_apply, swap]
  by_cases h₁ : a = fst i
  · rw [h₁, Equiv.swap_apply_left, h]
  · by_cases h₂ : a = snd i
    · rw [h₂, Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- Relation (8) on two strands of the same colour, for the left one: `τ x_i - x_{i+1} τ = -1`,
the relation of the nil Hecke algebra with Rouquier's sign. -/
theorem cross_mul_dot_fst (i : Fin (n - 1)) (ν : Fin n → I) (h : ν (fst i) = ν (snd i)) :
    cross Q i ν * dot Q (fst i) ν - dot Q (snd i) ν * cross Q i ν = -idem Q ν := by
  classical
  have h' := cross_mul_dot Q i (fst i) ν
  rwa [if_pos h, if_pos rfl, comp_swap_of_eq i ν h, swap, Equiv.swap_apply_left] at h'

/-- Relation (8) on two strands of the same colour, for the right one: `τ x_{i+1} - x_i τ = 1`. -/
theorem cross_mul_dot_snd (i : Fin (n - 1)) (ν : Fin n → I) (h : ν (fst i) = ν (snd i)) :
    cross Q i ν * dot Q (snd i) ν - dot Q (fst i) ν * cross Q i ν = idem Q ν := by
  classical
  have h' := cross_mul_dot Q i (snd i) ν
  rwa [if_pos h, if_neg (fst_ne_snd i).symm, if_pos rfl, comp_swap_of_eq i ν h, swap,
    Equiv.swap_apply_right] at h'

/-- The source's case: when the diagonal of `Q` is zero, the crossing of two strands of the same
colour has square zero. -/
theorem cross_mul_cross_of_eq (hQ : ∀ i, Q i i = 0) (i : Fin (n - 1)) (ν : Fin n → I)
    (h : ν (fst i) = ν (snd i)) : cross Q i ν * cross Q i ν = 0 := by
  have h' := cross_mul_cross Q i ν
  rw [comp_swap_of_eq i ν h, h, hQ, map_zero] at h'
  exact Subtype.ext h'

end Equal

section Twin

variable {A : Type*} [Ring A] [Algebra k A] (x y z e : A)

/-- The value of a polynomial, as the other presentation writes it. -/
theorem evalAt_eq_evalMul (P : MvPolynomial (Fin 2) k) :
    evalAt x y e P = QuiverHecke.evalMul P ![x, y] e := by
  rw [evalAt, Module.Basis.constr_apply, QuiverHecke.evalMul]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rfl

/-- The divided difference, as the other presentation writes it. -/
theorem divDiffAt_eq_braidRHS (P : MvPolynomial (Fin 2) k) :
    divDiffAt x y z e P = QuiverHecke.braidRHS P x y z e := by
  rw [divDiffAt, Module.Basis.constr_apply, QuiverHecke.braidRHS]
  simp only [Finset.sum_mul, Finset.smul_sum]
  rfl

/-- The generator of the other presentation with the same name. -/
def toTwin : Generator I n → QuiverHecke.Gen I n
  | .idem ν => .idem ν
  | .dot a ν => .dot a ν
  | .cross i ν => .cross i ν

/-- The generator of this presentation with the same name. -/
def ofTwin : QuiverHecke.Gen I n → Generator I n
  | .idem ν => .idem ν
  | .dot a ν => .dot a ν
  | .cross i ν => .cross i ν

/-- The left strand of a crossing is the same in the two presentations. -/
theorem lft_eq (i : Fin (n - 1)) : QuiverHecke.lft i = fst i :=
  rfl

/-- The right strand of a crossing is the same in the two presentations. -/
theorem rgt_eq (i : Fin (n - 1)) : QuiverHecke.rgt i = snd i :=
  rfl

/-- The transposition of a crossing is the same in the two presentations. -/
theorem sw_eq (i : Fin (n - 1)) : QuiverHecke.sw i = swap i :=
  rfl

variable (Q : Matrix I I (MvPolynomial (Fin 2) k))

/-- A relation of the other presentation holds between the classes of its two sides. -/
theorem twin_mk_eq {p q : FreeAlgebra k (QuiverHecke.Gen I n)} (h : QuiverHecke.Rel Q p q) :
    RingQuot.mkAlgHom k (fun a b => QuiverHecke.Rel Q a b ∨ a ∈ (∅ : Set _) ∧ b = 0) p =
      RingQuot.mkAlgHom k _ q :=
  RingQuot.mkAlgHom_rel k (Or.inl h)

/-- The generators of the other presentation satisfy the relations of this one. -/
theorem twin_of_relation ⦃p q : FreeAlgebra k (Generator I n)⦄ (h : Relation Q p q) :
    FreeAlgebra.lift k (fun g => QuiverHecke.Hull.gen Q n ∅ (toTwin g)) p =
      FreeAlgebra.lift k (fun g => QuiverHecke.Hull.gen Q n ∅ (toTwin g)) q := by
  have key : FreeAlgebra.lift k (fun g => QuiverHecke.Hull.gen Q n ∅ (toTwin g)) =
      (RingQuot.mkAlgHom k _).comp (FreeAlgebra.lift k fun g => FreeAlgebra.ι k (toTwin g)) := by
    ext g
    simp [QuiverHecke.Hull.gen]
  rw [key]
  rcases h with ⟨ν, ν', rfl, rfl⟩ | ⟨i, ν, rfl, rfl⟩ | ⟨a, ν, rfl, rfl⟩ | ⟨a, b, ν, rfl, rfl⟩ |
    ⟨i, ν, rfl, rfl⟩ | ⟨i, j, ν, hij, rfl, rfl⟩ | ⟨i, j, ν, hij, rfl, rfl⟩ | ⟨i, a, ν, rfl, rfl⟩
  · have h := twin_mk_eq Q (QuiverHecke.Rel.idem (Q := Q) ν ν')
    simpa [toTwin, apply_ite] using h
  · have h := twin_mk_eq Q (QuiverHecke.Rel.cross (Q := Q) i ν)
    simpa [toTwin, sw_eq] using h
  · have h := twin_mk_eq Q (QuiverHecke.Rel.dot (Q := Q) a ν)
    simpa [toTwin] using h
  · have h := twin_mk_eq Q (QuiverHecke.Rel.dot_comm (Q := Q) a b ν)
    simpa [toTwin] using h
  · have h := twin_mk_eq Q (QuiverHecke.Rel.quad (Q := Q) i ν)
    rw [← evalAt_eq_evalMul] at h
    simpa [toTwin, sw_eq, lft_eq, rgt_eq, map_evalAt] using h
  · have h := twin_mk_eq Q (QuiverHecke.Rel.far (Q := Q) i j ν hij)
    simpa [toTwin, sw_eq] using h
  · have h := twin_mk_eq Q (QuiverHecke.Rel.braid (Q := Q) i j ν hij)
    rw [← divDiffAt_eq_braidRHS] at h
    by_cases hν : ν (fst i) = ν (snd j)
    · simpa [toTwin, map_divDiffAt, lft_eq, rgt_eq, sw_eq, hν] using h
    · simpa [toTwin, lft_eq, rgt_eq, sw_eq, hν] using h
  · have h := twin_mk_eq Q (QuiverHecke.Rel.mixed (Q := Q) i a ν)
    by_cases hν : ν (fst i) = ν (snd i)
    · by_cases ha : a = fst i
      · subst ha
        simpa [toTwin, lft_eq, rgt_eq, sw_eq, hν] using h
      · by_cases hb : a = snd i
        · subst hb
          simpa [toTwin, lft_eq, rgt_eq, sw_eq, hν, (fst_ne_snd i).symm] using h
        · simpa [toTwin, lft_eq, rgt_eq, sw_eq, hν, ha, hb] using h
    · simpa [toTwin, lft_eq, rgt_eq, sw_eq, hν] using h

/-- The generators of this presentation satisfy the relations of the other one. -/
theorem of_twin_relation ⦃p q : FreeAlgebra k (QuiverHecke.Gen I n)⦄
    (h : QuiverHecke.Rel Q p q ∨ p ∈ (∅ : Set (FreeAlgebra k (QuiverHecke.Gen I n))) ∧ q = 0) :
    FreeAlgebra.lift k (fun g => Envelope.gen Q (ofTwin g)) p =
      FreeAlgebra.lift k (fun g => Envelope.gen Q (ofTwin g)) q := by
  have key : FreeAlgebra.lift k (fun g => Envelope.gen Q (ofTwin g)) =
      (RingQuot.mkAlgHom k (Relation Q (n := n))).comp
        (FreeAlgebra.lift k fun g => FreeAlgebra.ι k (ofTwin g)) := by
    ext g
    simp [Envelope.gen]
  rw [key]
  rcases h with h | ⟨h, -⟩
  swap
  · exact absurd h (Set.notMem_empty p)
  cases h with
  | idem ν ν' =>
    have h := Envelope.mk_eq_of_relation Q (Relation.idem_mul_idem (Q := Q) ν ν')
    simpa [ofTwin, apply_ite] using h
  | dot a ν =>
    have h := Envelope.mk_eq_of_relation Q (Relation.dot_eq (Q := Q) a ν)
    simpa [ofTwin] using h
  | cross i ν =>
    have h := Envelope.mk_eq_of_relation Q (Relation.cross_eq (Q := Q) i ν)
    simpa [ofTwin, sw_eq] using h
  | dot_comm a b ν =>
    have h := Envelope.mk_eq_of_relation Q (Relation.dot_comm (Q := Q) a b ν)
    simpa [ofTwin] using h
  | quad i ν =>
    have h := Envelope.mk_eq_of_relation Q (Relation.cross_mul_cross (Q := Q) i ν)
    rw [← evalAt_eq_evalMul]
    simpa [ofTwin, sw_eq, lft_eq, rgt_eq, map_evalAt] using h
  | far i j ν hij =>
    have h := Envelope.mk_eq_of_relation Q (Relation.cross_comm (Q := Q) i j ν hij)
    simpa [ofTwin, sw_eq] using h
  | braid i j ν hij =>
    have h := Envelope.mk_eq_of_relation Q (Relation.braid (Q := Q) i j ν hij)
    rw [← divDiffAt_eq_braidRHS]
    by_cases hν : ν (fst i) = ν (snd j)
    · simpa [ofTwin, map_divDiffAt, lft_eq, rgt_eq, sw_eq, hν] using h
    · simpa [ofTwin, lft_eq, rgt_eq, sw_eq, hν] using h
  | mixed i a ν =>
    have h := Envelope.mk_eq_of_relation Q (Relation.cross_mul_dot (Q := Q) i a ν)
    by_cases hν : ν (fst i) = ν (snd i)
    · by_cases ha : a = fst i
      · subst ha
        simpa [ofTwin, lft_eq, rgt_eq, sw_eq, hν] using h
      · by_cases hb : a = snd i
        · subst hb
          simpa [ofTwin, lft_eq, rgt_eq, sw_eq, hν, (fst_ne_snd i).symm] using h
        · simpa [ofTwin, lft_eq, rgt_eq, sw_eq, hν, ha, hb] using h
    · simpa [ofTwin, lft_eq, rgt_eq, sw_eq, hν] using h

/-- The algebra `QuiverHecke.algebra Q n` of the library on 2-Kac–Moody algebras is this one:
the two algebras with a unit are isomorphic by a map that exchanges the generators of the same
name and carries `H_n(Q)` onto `QuiverHecke.algebra Q n`. -/
theorem exists_algEquiv_twin :
    ∃ φ : Envelope Q n ≃ₐ[k] QuiverHecke.Hull Q n ∅,
      (∀ g, φ (Envelope.gen Q g) = QuiverHecke.Hull.gen Q n ∅ (toTwin g)) ∧
        (QuiverHeckeAlgebra Q n).map (φ : Envelope Q n →ₐ[k] QuiverHecke.Hull Q n ∅) =
          QuiverHecke.algebra Q n := by
  let F : Envelope Q n →ₐ[k] QuiverHecke.Hull Q n ∅ :=
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun g => QuiverHecke.Hull.gen Q n ∅ (toTwin g),
      twin_of_relation Q⟩
  let G : QuiverHecke.Hull Q n ∅ →ₐ[k] Envelope Q n :=
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun g => Envelope.gen Q (ofTwin g),
      of_twin_relation Q⟩
  have hF : ∀ g, F (Envelope.gen Q g) = QuiverHecke.Hull.gen Q n ∅ (toTwin g) := fun g =>
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ (twin_of_relation Q) (FreeAlgebra.ι k g)).trans
      (FreeAlgebra.lift_ι_apply _ g)
  have hG : ∀ g, G (QuiverHecke.Hull.gen Q n ∅ g) = Envelope.gen Q (ofTwin g) := fun g =>
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ (of_twin_relation Q) (FreeAlgebra.ι k g)).trans
      (FreeAlgebra.lift_ι_apply _ g)
  have hFG : F.comp G = AlgHom.id k _ := by
    apply RingQuot.ringQuot_ext'
    ext g
    change F (G (QuiverHecke.Hull.gen Q n ∅ g)) = QuiverHecke.Hull.gen Q n ∅ g
    rw [hG, hF]
    cases g <;> rfl
  have hGF : G.comp F = AlgHom.id k _ := by
    apply RingQuot.ringQuot_ext'
    ext g
    change G (F (Envelope.gen Q g)) = Envelope.gen Q g
    rw [hF, hG]
    rcases g with ν | ⟨a, ν⟩ | ⟨i, ν⟩ <;> rfl
  refine ⟨AlgEquiv.ofAlgHom F G hFG hGF, hF, ?_⟩
  rw [QuiverHeckeAlgebra]
  rw [NonUnitalAlgHom.map_adjoin, QuiverHecke.algebra, ← Set.range_comp]
  congr 1
  ext z
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨toTwin g, (hF g).symm⟩
  · rintro ⟨g, rfl⟩
    refine ⟨ofTwin g, ?_⟩
    change F (Envelope.gen Q (ofTwin g)) = _
    rw [hF]
    cases g <;> rfl

end Twin

end QuiverHeckeAlgebra

end
