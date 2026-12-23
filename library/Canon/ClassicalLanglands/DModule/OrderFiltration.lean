import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The order filtration on differential operators and its graded ring

For a scheme `X` over `Spec k` and an open `U`, the operators in `D_X(U)` of order at most `p`
form the order filtration. Operators of orders `p` and `q` commute up to order `p + q - 1`, so
the associated graded ring is commutative. It is presented as the quotient of the Rees ring, the
polynomials whose `p`-th coefficient has order at most `p`, by those whose `p`-th coefficient
has order at most `p - 1`.
-/

universe u

noncomputable section

namespace DerivedGeometry.IsDifferentialOperatorLE

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

theorem neg {n : ℕ} {P : Module.End k A} (hP : IsDifferentialOperatorLE A n P) :
    IsDifferentialOperatorLE A n (-P) := by
  have e : -P = (-1 : k) • P := by ext; simp
  exact e ▸ hP.smul (-1 : k)

/-- The commutator of operators of orders at most `m` and `n` with `m + n ≤ s + 1` has order at
most `s`. -/
theorem commutator {m n : ℕ} {P Q : Module.End k A} (hP : IsDifferentialOperatorLE A m P)
    (hQ : IsDifferentialOperatorLE A n Q) {s : ℕ} (h : m + n ≤ s + 1) :
    IsDifferentialOperatorLE A s (P * Q - Q * P) := by
  have scalar : ∀ {R : Module.End k A}, IsDifferentialOperatorLE A 0 R → ∀ x, R x = R 1 * x := by
    intro R hR x
    simpa [mul_comm] using hR x 1
  induction s generalizing m n P Q with
  | zero =>
    rcases m with _ | m
    · have e : P * Q - Q * P = -DerivedGeometry.scalarCommutator Q (P 1) := by
        ext x
        simp only [DerivedGeometry.scalarCommutator_apply, LinearMap.sub_apply,
          LinearMap.neg_apply, Module.End.mul_apply, smul_eq_mul, neg_sub]
        rw [scalar hP (Q x), scalar hP x]
      rw [e]
      exact (hQ.mono (by omega : n ≤ 1) (P 1)).neg
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
      have e : P * Q - Q * P = DerivedGeometry.scalarCommutator P (Q 1) := by
        ext x
        simp only [DerivedGeometry.scalarCommutator_apply, LinearMap.sub_apply,
          Module.End.mul_apply, smul_eq_mul]
        rw [scalar hQ (P x), scalar hQ x]
      rw [e]
      exact hP (Q 1)
  | succ s ih =>
    intro a
    have e : DerivedGeometry.scalarCommutator (P * Q - Q * P) a =
        (DerivedGeometry.scalarCommutator P a * Q - Q * DerivedGeometry.scalarCommutator P a) +
          (P * DerivedGeometry.scalarCommutator Q a - DerivedGeometry.scalarCommutator Q a * P) := by
      ext x
      simp only [DerivedGeometry.scalarCommutator_apply, LinearMap.sub_apply,
        LinearMap.add_apply, Module.End.mul_apply, smul_eq_mul, map_sub, mul_sub]
      ring
    rw [e]
    refine add ?_ ?_
    · rcases m with _ | m
      · have h0 : DerivedGeometry.scalarCommutator P a = 0 := by ext x; simpa [sub_eq_zero] using hP a x
        rw [h0, zero_mul, mul_zero, sub_zero]
        exact zero s
      · exact ih (hP a) hQ (by omega)
    · rcases n with _ | n
      · have h0 : DerivedGeometry.scalarCommutator Q a = 0 := by ext x; simpa [sub_eq_zero] using hQ a x
        rw [h0, zero_mul, mul_zero, sub_zero]
        exact zero s
      · exact ih hP (hQ a) (by omega)

end DerivedGeometry.IsDifferentialOperatorLE

namespace ClassicalLanglands

open Polynomial

section Graded

variable {D : Type u} [Ring D] (F : ℕ → AddSubgroup D)

/-- The part of a filtration below `p`, zero for `p = 0`. -/
def belowDegree : ℕ → AddSubgroup D
  | 0 => ⊥
  | p + 1 => F p

/-- An increasing multiplicative filtration whose commutators drop the degree. -/
def IsCommutatorFiltration : Prop :=
  Monotone F ∧ (1 : D) ∈ F 0 ∧ (∀ {p q : ℕ} {P Q : D}, P ∈ F p → Q ∈ F q → P * Q ∈ F (p + q)) ∧
    ∀ {p q : ℕ} {P Q : D}, P ∈ F p → Q ∈ F q → P * Q - Q * P ∈ belowDegree F (p + q)

variable {F} (hF : IsCommutatorFiltration F)

namespace IsCommutatorFiltration

include hF

theorem one_mem : (1 : D) ∈ F 0 := hF.2.1

theorem mul_mem {p q : ℕ} {P Q : D} (hP : P ∈ F p) (hQ : Q ∈ F q) : P * Q ∈ F (p + q) :=
  hF.2.2.1 hP hQ

theorem commutator_mem {p q : ℕ} {P Q : D} (hP : P ∈ F p) (hQ : Q ∈ F q) :
    P * Q - Q * P ∈ belowDegree F (p + q) :=
  hF.2.2.2 hP hQ

theorem pow_mem {p : ℕ} {P : D} (hP : P ∈ F p) : ∀ m : ℕ, P ^ m ∈ F (m * p)
  | 0 => by simpa using hF.one_mem
  | m + 1 => by simpa [pow_succ, Nat.succ_mul] using hF.mul_mem (pow_mem hP m) hP

theorem mul_mem_belowDegree_left {p q : ℕ} {P Q : D} (hP : P ∈ F p)
    (hQ : Q ∈ belowDegree F q) : P * Q ∈ belowDegree F (p + q) := by
  cases q
  · obtain rfl : Q = 0 := hQ
    simp
  · exact hF.mul_mem hP hQ

theorem mul_mem_belowDegree_right {p q : ℕ} {P Q : D} (hP : P ∈ belowDegree F p)
    (hQ : Q ∈ F q) : P * Q ∈ belowDegree F (p + q) := by
  cases p
  · obtain rfl : P = 0 := hP
    simp
  · rw [Nat.succ_add]
    exact hF.mul_mem hP hQ

end IsCommutatorFiltration

/-- The Rees ring of a filtration: the polynomials whose `p`-th coefficient lies in the `p`-th
piece. -/
def reesSubring : Subring D[X] where
  carrier := {f | ∀ p, f.coeff p ∈ F p}
  mul_mem' {f g} hf hg p := by
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    exact (Finset.HasAntidiagonal.mem_antidiagonal.1 hx) ▸ hF.mul_mem (hf x.1) (hg x.2)
  one_mem' p := by
    rw [coeff_one]
    split_ifs with h
    · exact h ▸ hF.one_mem
    · exact zero_mem _
  add_mem' {f g} hf hg p := by rw [coeff_add]; exact add_mem (hf p) (hg p)
  zero_mem' p := by rw [coeff_zero]; exact zero_mem _
  neg_mem' {f} hf p := by rw [coeff_neg]; exact neg_mem (hf p)

/-- The elements of the Rees ring whose `p`-th coefficient lies below degree `p`. -/
def reesIdeal : Ideal (reesSubring hF) where
  carrier := {f | ∀ p, f.1.coeff p ∈ belowDegree F p}
  add_mem' {f g} hf hg p := by
    simpa only [Subring.coe_add, coeff_add] using add_mem (hf p) (hg p)
  zero_mem' p := by simp
  smul_mem' g f hf p := by
    rw [smul_eq_mul, Subring.coe_mul, coeff_mul]
    refine sum_mem fun x hx => ?_
    exact (Finset.HasAntidiagonal.mem_antidiagonal.1 hx) ▸
      hF.mul_mem_belowDegree_left (g.2 x.1) (hf x.2)

instance : (reesIdeal hF).IsTwoSided where
  mul_mem_of_left {f} g hf p := by
    rw [Subring.coe_mul, coeff_mul]
    refine sum_mem fun x hx => ?_
    exact (Finset.HasAntidiagonal.mem_antidiagonal.1 hx) ▸
      hF.mul_mem_belowDegree_right (hf x.1) (g.2 x.2)

/-- The associated graded ring `⨁_p F_p / F_{p-1}` of a filtration, presented as the Rees ring
modulo the elements of lower degree in each degree. -/
abbrev GradedQuotient : Type u :=
  reesSubring hF ⧸ reesIdeal hF

instance : CommRing (GradedQuotient hF) where
  mul_comm := by
    intro a b
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    intro p
    rw [AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_mul, coeff_sub, coeff_mul, coeff_mul]
    conv => arg 2; arg 2; rw [← Finset.HasAntidiagonal.map_swap_antidiagonal, Finset.sum_map]
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun x hx => ?_
    exact (Finset.HasAntidiagonal.mem_antidiagonal.1 hx) ▸ hF.commutator_mem (f.2 x.1) (g.2 x.2)

/-- An element of the `p`-th piece, placed in degree `p` of the Rees ring. -/
def reesMonomial {p : ℕ} (P : D) (hP : P ∈ F p) : reesSubring hF :=
  ⟨monomial p P, fun q => by
    rw [coeff_monomial]
    split_ifs with h
    · exact h ▸ hP
    · exact zero_mem _⟩

/-- The class of an element of the `p`-th piece in degree `p` of the associated graded ring. -/
def gradedClass {p : ℕ} (P : D) (hP : P ∈ F p) : GradedQuotient hF :=
  Ideal.Quotient.mk _ (reesMonomial hF P hP)

theorem gradedClass_mul {p q : ℕ} {P Q : D} (hP : P ∈ F p) (hQ : Q ∈ F q) :
    gradedClass hF P hP * gradedClass hF Q hQ = gradedClass hF (P * Q) (hF.mul_mem hP hQ) :=
  (map_mul (Ideal.Quotient.mk (reesIdeal hF)) _ _).symm.trans
    (congrArg _ (Subtype.ext (monomial_mul_monomial p q P Q)))

theorem gradedClass_pow {p : ℕ} {P : D} (hP : P ∈ F p) (m : ℕ) :
    gradedClass hF P hP ^ m = gradedClass hF (P ^ m) (hF.pow_mem hP m) := by
  refine (map_pow (Ideal.Quotient.mk (reesIdeal hF)) _ _).symm.trans (congrArg _ (Subtype.ext ?_))
  rw [SubmonoidClass.coe_pow]
  exact (monomial_pow p P m).trans (by rw [mul_comm]; rfl)

variable {E : Type u} [Ring E] {G : ℕ → AddSubgroup E} (hG : IsCommutatorFiltration G)

/-- The map of associated graded rings of a ring map respecting the filtrations. -/
def gradedMap (φ : D →+* E) (hφ : ∀ p, ∀ P ∈ F p, φ P ∈ G p) :
    GradedQuotient hF →+* GradedQuotient hG :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp
    (((Polynomial.mapRingHom φ).comp (reesSubring hF).subtype).codRestrict (reesSubring hG)
      fun f p => by simpa using hφ p _ (f.2 p))) fun f hf => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    intro p
    change (Polynomial.map φ f.1).coeff p ∈ _
    rw [coeff_map]
    cases p
    · have h0 : f.1.coeff 0 = 0 := hf 0
      simp [h0]
    · rename_i n
      exact hφ n _ (hf (n + 1))

@[simp]
theorem gradedMap_gradedClass (φ : D →+* E) (hφ : ∀ p, ∀ P ∈ F p, φ P ∈ G p) {p : ℕ} {P : D}
    (hP : P ∈ F p) : gradedMap hF hG φ hφ (gradedClass hF P hP) = gradedClass hG (φ P) (hφ p P hP) :=
  congrArg (Ideal.Quotient.mk _) (Subtype.ext (Polynomial.map_monomial φ))

/-- The elements of degree zero, in the associated graded ring. -/
def gradedDegreeZero {A : Type u} [Ring A] (ψ : A →+* D) (hψ : ∀ a, ψ a ∈ F 0) :
    A →+* GradedQuotient hF :=
  (Ideal.Quotient.mk _).comp ((Polynomial.C.comp ψ).codRestrict (reesSubring hF) fun a p => by
    rw [RingHom.comp_apply, coeff_C]
    split_ifs with h
    · exact h ▸ hψ a
    · exact zero_mem _)

end Graded

open AlgebraicGeometry CategoryTheory DerivedGeometry Polynomial

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The ring structure of `D_X(U)`, as a shortcut for instance search. -/
@[implicit_reducible]
def operatorsRing (U : X.left.Opens) : Ring (differentialOperatorsOn X U) :=
  inferInstance

attribute [local instance] operatorsRing

/-- The differential operators on `U` of order at most `p`: those that have order at most `p` on
every open contained in `U`.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities (lecture notes, Math 732, Winter 2023), Definitions 2.2
and 2.8; Theorem 2.21; Miličić, Lectures on Algebraic Theory of D-Modules; Stacks Project, Tag
09CH -/
def orderFiltration (U : X.left.Opens) (p : ℕ) : AddSubgroup (differentialOperatorsOn X U) where
  carrier := {P | ∀ V, IsDifferentialOperatorLE Γ(X.left, V.1) p (P.1 V)}
  add_mem' := fun hP hQ V => (hP V).add (hQ V)
  zero_mem' := fun _ => .zero p
  neg_mem' := fun hP V => (hP V).neg

variable {X} {U : X.left.Opens}

theorem mem_orderFiltration {p : ℕ} {P : differentialOperatorsOn X U} :
    P ∈ orderFiltration X U p ↔ ∀ V, IsDifferentialOperatorLE Γ(X.left, V.1) p (P.1 V) :=
  Iff.rfl

theorem orderFiltration_mono {p q : ℕ} (h : p ≤ q) :
    orderFiltration X U p ≤ orderFiltration X U q :=
  fun _ hP V => (hP V).mono h

theorem one_mem_orderFiltration : (1 : differentialOperatorsOn X U) ∈ orderFiltration X U 0 :=
  fun _ _ _ => rfl

theorem mul_mem_orderFiltration {p q : ℕ} {P Q : differentialOperatorsOn X U}
    (hP : P ∈ orderFiltration X U p) (hQ : Q ∈ orderFiltration X U q) :
    P * Q ∈ orderFiltration X U (p + q) :=
  fun V => (hP V).comp (hQ V)

theorem orderFiltration_isCommutatorFiltration :
    IsCommutatorFiltration (orderFiltration X U) := by
  refine ⟨fun _ _ h => orderFiltration_mono h, one_mem_orderFiltration, mul_mem_orderFiltration,
    fun {p q P Q} hP hQ => ?_⟩
  rcases e : p + q with _ | s
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 e
    change P * Q - Q * P = 0
    refine Subtype.ext (funext fun V => LinearMap.ext fun x => ?_)
    have a := hP V (Q.1 V 1) x
    have b := hP V x 1
    have c := hQ V (P.1 V 1) x
    have d := hQ V x 1
    simp only [smul_eq_mul, mul_one] at a b c d
    change P.1 V (Q.1 V x) - Q.1 V (P.1 V x) = 0
    rw [d, b, mul_comm x (Q.1 V 1), a, b, mul_comm x (P.1 V 1), c, d]
    ring
  · exact fun V => IsDifferentialOperatorLE.commutator (hP V) (hQ V) e.le

variable (X U) in
/-- The associated graded ring `gr D_X(U) = ⨁_p F_p D_X(U) / F_{p-1} D_X(U)` of the order
filtration, a commutative ring.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities (lecture notes, Math 732, Winter 2023), Definitions 2.2
and 2.8; Theorem 2.21; Miličić, Lectures on Algebraic Theory of D-Modules; Stacks Project, Tag 09CH
Convention: formed from the operators on `U`; the sheaf `gr D_X` is the sheafification of this presheaf of rings. -/
abbrev SymbolRing : Type u :=
  GradedQuotient (orderFiltration_isCommutatorFiltration (X := X) (U := U))

/-- The principal symbol of degree `p` of an operator of order at most `p`: its class in
`F_p / F_{p-1}`, in degree `p` of the associated graded ring.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities (lecture notes, Math 732, Winter 2023), Definitions 2.2
and 2.8; Theorem 2.21; Miličić, Lectures on Algebraic Theory of D-Modules; Stacks Project, Tag
09CH -/
def principalSymbol {p : ℕ} (P : differentialOperatorsOn X U) (hP : P ∈ orderFiltration X U p) :
    SymbolRing X U :=
  gradedClass (orderFiltration_isCommutatorFiltration (X := X) (U := U)) P hP

theorem principalSymbol_mul {p q : ℕ} {P Q : differentialOperatorsOn X U}
    (hP : P ∈ orderFiltration X U p) (hQ : Q ∈ orderFiltration X U q) :
    principalSymbol P hP * principalSymbol Q hQ =
      principalSymbol (P * Q) (mul_mem_orderFiltration hP hQ) :=
  gradedClass_mul _ hP hQ

theorem principalSymbol_pow {p : ℕ} {P : differentialOperatorsOn X U}
    (hP : P ∈ orderFiltration X U p) (m : ℕ) :
    principalSymbol P hP ^ m =
      principalSymbol (P ^ m) ((orderFiltration_isCommutatorFiltration (X := X) (U := U)).pow_mem hP m) :=
  gradedClass_pow _ hP m

variable (X) in
/-- Restriction of operators preserves the order. -/
theorem restrictOperators_mem_orderFiltration {U' : X.left.Opens} (h : U' ≤ U) {p : ℕ}
    {P : differentialOperatorsOn X U} (hP : P ∈ orderFiltration X U p) :
    restrictOperators X h P ∈ orderFiltration X U' p :=
  fun V => hP ⟨V.1, V.2.trans h⟩

variable (X) in
/-- Restriction on associated graded rings. -/
def restrictSymbols {U' : X.left.Opens} (h : U' ≤ U) : SymbolRing X U →+* SymbolRing X U' :=
  gradedMap _ _ (restrictOperators X h).toRingHom fun _ _ hP =>
    restrictOperators_mem_orderFiltration X h hP

@[simp]
theorem restrictSymbols_principalSymbol {U' : X.left.Opens} (h : U' ≤ U) {p : ℕ}
    {P : differentialOperatorsOn X U} (hP : P ∈ orderFiltration X U p) :
    restrictSymbols X h (principalSymbol P hP) =
      principalSymbol (restrictOperators X h P)
        (restrictOperators_mem_orderFiltration X h hP) :=
  gradedMap_gradedClass _ _ _ _ hP

variable (X U) in
/-- A function, as a symbol of degree zero. -/
def functionSymbol : Γ(X.left, U) →+* SymbolRing X U :=
  gradedDegreeZero _ (mulOn X U) fun _ _ => IsDifferentialOperatorLE.lsmul _

end ClassicalLanglands
