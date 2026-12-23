import Canon.Arrow.SixTerm
import Canon.Lemmas.WKnot.SixTermQuotient
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the 6T relation

The space `𝒜ᵛ` of `Arrow.SixTermSpace` on `n` strands and on the long line. On strands: the
6T relation holds in every context, arrows on four distinct strands commute, the weight
systems are the functions on couples that respect the relation, there is no relation in
degrees `0` and `1` nor on fewer than three strands, the skeleton permutation and the arrows
of a diagram are remembered, and on three strands neither tails nor heads commute. On the
line: the 6T relation of a triangle, its instance for three consecutive arcs, the link with
Polyak's groups `WKnot.SixTermQuotient`, and the failure of RI and TC.
-/

namespace Arrow.SixTermSpace.Sanity

open HorizontalDiagram

variable {n : ℕ}

/-! ### Fixtures -/

/-- The diagram `a_pq` for two given strands, their difference being checked by
evaluation. -/
def a (p q : Fin n) (h : p ≠ q := by decide) : HorizontalDiagram n :=
  arrow p q h

/-- The sum over all degrees `m` of the `m`-th power of the arrow `a_01` on two strands, with
the trivial skeleton permutation: a formal sum with a term in every degree. -/
noncomputable def geometric : SixTermSpace ℚ (.inl 2) :=
  ofFormalSum ℚ fun m => couple ℚ (a 0 1 ^ m) 1 m

/-- The transposition of the first two of four strands. -/
def transposition : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1

/-- The 3-cycle of three strands. -/
def cycle : Equiv.Perm (Fin 3) :=
  finRotate 3

/-! ### Horizontal arrow diagrams -/


theorem degree_one : (1 : HorizontalDiagram n).degree = 0 := by
  simp [degree]

theorem degree_mul (D E : HorizontalDiagram n) : (D * E).degree = D.degree + E.degree := by
  simp [degree]

theorem degree_ofWord (w : List (HorizontalArrow n)) : (ofWord w).degree = w.length := by
  induction w with
  | nil => exact degree_one
  | cons x w ih =>
    have h : ofWord (x :: w) = ofWord [x] * ofWord w := rfl
    rw [h, degree_mul, ih, List.length_cons, add_comm]
    rfl

theorem degree_arrow (p q : Fin n) (h : p ≠ q) : (arrow p q h).degree = 1 :=
  degree_ofWord _

theorem degree_pow (D : HorizontalDiagram n) (m : ℕ) : (D ^ m).degree = m * D.degree := by
  induction m with
  | zero => rw [pow_zero, degree_one, zero_mul]
  | succ m ih => rw [pow_succ, degree_mul, ih, Nat.succ_mul]

theorem exists_ofWord (D : HorizontalDiagram n) : ∃ w, D = ofWord w := by
  induction D using Con.induction_on with
  | H w => exact ⟨FreeMonoid.toList w, rfl⟩

theorem eq_one_of_degree_eq_zero {D : HorizontalDiagram n} (h : D.degree = 0) : D = 1 := by
  obtain ⟨w, rfl⟩ := exists_ofWord D
  rw [degree_ofWord, List.length_eq_zero_iff] at h
  subst h
  rfl

/-- Two arrows on four distinct strands commute. -/
theorem arrow_mul_arrow_comm {p q r s : Fin n} (hpq : p ≠ q) (hrs : r ≠ s)
    (h : p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s) :
    arrow p q hpq * arrow r s hrs = arrow r s hrs * arrow p q hpq :=
  (horizontalCon n).eq.2 (ConGen.Rel.of _ _ ⟨⟨(p, q), hpq⟩, ⟨(r, s), hrs⟩, h, rfl, rfl⟩)

/-- The multiset of the arrows of a horizontal arrow diagram. -/
def arrows : HorizontalDiagram n →* Multiplicative (Multiset (HorizontalArrow n)) :=
  (horizontalCon n).lift (FreeMonoid.lift fun x => Multiplicative.ofAdd {x}) <|
    Con.conGen_le.2 fun x y ⟨a, b, _, hx, hy⟩ =>
      (Con.ker_rel _).2 (by simp only [hx, hy, map_mul, mul_comm])

/-! ### The space `𝒜ᵛ` on strands: the terms of a formal sum -/

variable (k : Type*) [Field k]

theorem couple_of_degree {D : HorizontalDiagram n} {m : ℕ} (h : D.degree = m)
    (β : Equiv.Perm (Fin n)) :
    couple k D β m = Finsupp.single (Subtype.mk (p := fun d : HorizontalDiagram n ×
      Equiv.Perm (Fin n) => d.1.degree = m) (D, β) h) 1 :=
  dif_pos h

/-- The term of degree `m` of the class of a combination of diagrams with `m` arrows is its
class modulo the 6T relations of degree `m`. -/
theorem component_ofDegree {s : ℕ ⊕ Unit} (m : ℕ) (x : DegreeBasis s m →₀ k) :
    component k m (ofDegree k m x) = Submodule.Quotient.mk x :=
  Pi.single_eq_same ..

/-- The class of a combination of diagrams with `m` arrows has no term in the other
degrees. -/
theorem component_ofDegree_of_ne {s : ℕ ⊕ Unit} {m m' : ℕ} (h : m' ≠ m)
    (x : DegreeBasis s m →₀ k) : component k m' (ofDegree k m x) = 0 :=
  Pi.single_eq_of_ne h _

/-- `𝒜ᵛ` is the quotient `𝒟ᵛ/6T` of the completed direct sum: every element is the class of a
formal sum of combinations of diagrams, one in every degree. -/
theorem ofFormalSum_surjective (s : ℕ ⊕ Unit) :
    Function.Surjective (ofFormalSum k (s := s)) := fun y =>
  ⟨fun m => (Submodule.mkQ_surjective _ (y m)).choose,
    funext fun m => (Submodule.mkQ_surjective _ (y m)).choose_spec⟩

/-- The formal sums with class zero in `𝒜ᵛ` are those whose term of degree `m` lies, for
every `m`, in the span `R_m` of the 6T relations of degree `m`. -/
theorem ofFormalSum_eq_zero_iff {s : ℕ ⊕ Unit} (x : ∀ m : ℕ, DegreeBasis s m →₀ k) :
    ofFormalSum k x = 0 ↔ ∀ m, x m ∈ Submodule.span k (sixTermInstances k s m) := by
  refine ⟨fun h m => (Submodule.Quotient.mk_eq_zero _).1 (congrFun h m), fun h => ?_⟩
  exact funext fun m => (Submodule.Quotient.mk_eq_zero _).2 (h m)

/-- The class of a combination of diagrams with `m` arrows is the class of the formal sum
with this single term. -/
theorem ofFormalSum_single {s : ℕ ⊕ Unit} (m : ℕ) (x : DegreeBasis s m →₀ k) :
    ofFormalSum k (Pi.single m x) = ofDegree k m x := by
  funext m'
  change Submodule.Quotient.mk (Pi.single (M := fun m => DegreeBasis s m →₀ k) m x m') =
    Pi.single (M := fun m =>
      (DegreeBasis s m →₀ k) ⧸ Submodule.span k (sixTermInstances k s m)) m
        (Submodule.Quotient.mk x) m'
  by_cases h : m' = m
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Submodule.Quotient.mk_zero]

/-- The class of a couple `(D, β)` is concentrated in the degree of `D`. -/
theorem component_ofCouple_of_ne {D : HorizontalDiagram n} {m : ℕ} (h : m ≠ D.degree)
    (β : Equiv.Perm (Fin n)) : component k m (ofCouple k D β) = 0 :=
  component_ofDegree_of_ne k h _

/-- The class of the arrow `a_01` lies in degree `1`: its term of degree `1` is not zero
(see `component_ofCouple_ne_zero` below), and its other terms vanish. -/
theorem component_ofCouple_arrow_of_ne {m : ℕ} (h : m ≠ 1) :
    component ℚ m (ofCouple ℚ (a (n := 2) 0 1) 1) = 0 :=
  component_ofCouple_of_ne ℚ (by rwa [a, degree_arrow]) _

/-! ### Weight systems -/

/-- Weight systems of degree `m` are functionals on `𝒜ᵛ_n`: a function `g` on the couples
`(D, β)` with `m` arrows, with values in a vector space, that satisfies the 6T relation in
every context is induced by a linear map on `𝒜ᵛ_n`, which reads the term of degree `m`. -/
theorem exists_linearMap_ofCouple {m : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (g : HorizontalDiagram n → Equiv.Perm (Fin n) → M)
    (hg : ∀ (u v : HorizontalDiagram n) (p q r : Fin n) (hpq : p ≠ q) (hpr : p ≠ r)
      (hqr : q ≠ r) (β : Equiv.Perm (Fin n)), u.degree + v.degree + 2 = m →
      g (u * arrow p q hpq * arrow p r hpr * v) β + g (u * arrow p q hpq * arrow q r hqr * v) β +
        g (u * arrow p r hpr * arrow q r hqr * v) β =
      g (u * arrow p r hpr * arrow p q hpq * v) β + g (u * arrow q r hqr * arrow p q hpq * v) β +
        g (u * arrow q r hqr * arrow p r hpr * v) β) :
    ∃ φ : SixTermSpace k (.inl n) →ₗ[k] M,
      (∀ (D : HorizontalDiagram n) (β : Equiv.Perm (Fin n)), D.degree = m →
        φ (ofCouple k D β) = g D β) ∧
      ∀ x : SixTermSpace k (.inl n), component k m x = 0 → φ x = 0 := by
  have hle : Submodule.span k (sixTermInstances k (.inl n) m) ≤ LinearMap.ker
      (Finsupp.linearCombination k fun d : DegreeBasis (.inl n) m => g d.1.1 d.1.2) := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨u, v, p, q, r, hpq, hpr, hqr, β, hm, rfl⟩
    have hd : ∀ (x y : HorizontalDiagram n), x.degree = 1 → y.degree = 1 →
        (u * x * y * v).degree = m := fun x y hx hy => by
      rw [degree_mul, degree_mul, degree_mul, hx, hy]
      omega
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [couple_of_degree k (hd _ _ (degree_arrow _ _ _) (degree_arrow _ _ _)), map_add,
      map_sub, Finsupp.linearCombination_single, one_smul]
    rw [hg u v p q r hpq hpr hqr β hm]
    abel
  refine ⟨((Submodule.span k (sixTermInstances k (.inl n) m)).liftQ _ hle).comp
    (component k m), fun D β h => ?_, fun x hx => ?_⟩
  · subst h
    rw [LinearMap.comp_apply, ofCouple, component_ofDegree, Submodule.liftQ_apply,
      couple_of_degree k rfl, Finsupp.linearCombination_single, one_smul]
  · rw [LinearMap.comp_apply, hx, map_zero]

/-! ### The 6T relation on strands -/

theorem ofCouple_eq {D : HorizontalDiagram n} {m : ℕ} (h : D.degree = m)
    (β : Equiv.Perm (Fin n)) : ofCouple k D β = ofDegree k m (couple k D β m) := by
  subst h
  rfl

theorem ofDegree_eq_zero {s : ℕ ⊕ Unit} {m : ℕ} {x : DegreeBasis s m →₀ k}
    (h : x ∈ sixTermInstances k s m) : ofDegree k m x = 0 :=
  (congrArg (LinearMap.single k _ m)
    ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h))).trans (map_zero _)

/-- **The 6T relation** holds in `𝒜ᵛ_n`: for three distinct strands `p`, `q`, `r`, in any
order, any arrows `u` below and `v` above and any skeleton permutation `β`,
`a_pq a_pr + a_pq a_qr + a_pr a_qr = a_pr a_pq + a_qr a_pq + a_qr a_pr`. -/
theorem ofCouple_sixTerm (u v : HorizontalDiagram n) {p q r : Fin n} (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (β : Equiv.Perm (Fin n)) :
    ofCouple k (u * arrow p q hpq * arrow p r hpr * v) β +
        ofCouple k (u * arrow p q hpq * arrow q r hqr * v) β +
        ofCouple k (u * arrow p r hpr * arrow q r hqr * v) β =
      ofCouple k (u * arrow p r hpr * arrow p q hpq * v) β +
        ofCouple k (u * arrow q r hqr * arrow p q hpq * v) β +
        ofCouple k (u * arrow q r hqr * arrow p r hpr * v) β := by
  have hd : ∀ (x y : HorizontalDiagram n), x.degree = 1 → y.degree = 1 →
      (u * x * y * v).degree = u.degree + v.degree + 2 := fun x y hx hy => by
    rw [degree_mul, degree_mul, degree_mul, hx, hy]
    omega
  have h := ofDegree_eq_zero k (s := .inl n) (m := u.degree + v.degree + 2)
    ⟨u, v, p, q, r, hpq, hpr, hqr, β, rfl, rfl⟩
  simp only [map_sub, map_add] at h
  simp only [ofCouple_eq k (hd _ _ (degree_arrow _ _ _) (degree_arrow _ _ _))]
  rw [← sub_eq_zero, ← h]
  abel

/-- The 6T relation in commutator form: `[a_pq, a_pr] + [a_pq, a_qr] + [a_pr, a_qr] = 0`,
where `[x, y]` is the difference of the two diagrams with `x`, `y` inserted in the two
orders. -/
theorem ofCouple_sixTerm_commutator (u v : HorizontalDiagram n) {p q r : Fin n} (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (β : Equiv.Perm (Fin n)) :
    (ofCouple k (u * arrow p q hpq * arrow p r hpr * v) β -
        ofCouple k (u * arrow p r hpr * arrow p q hpq * v) β) +
      (ofCouple k (u * arrow p q hpq * arrow q r hqr * v) β -
        ofCouple k (u * arrow q r hqr * arrow p q hpq * v) β) +
      (ofCouple k (u * arrow p r hpr * arrow q r hqr * v) β -
        ofCouple k (u * arrow q r hqr * arrow p r hpr * v) β) = 0 := by
  rw [← sub_eq_zero.2 (ofCouple_sixTerm k u v hpq hpr hqr β)]
  abel

/-- The 6T relation on three strands, without further arrows. -/
theorem ofCouple_sixTerm_three (β : Equiv.Perm (Fin 3)) :
    ofCouple ℚ (a 0 1 * a 0 2) β + ofCouple ℚ (a 0 1 * a 1 2) β + ofCouple ℚ (a 0 2 * a 1 2) β =
      ofCouple ℚ (a 0 2 * a 0 1) β + ofCouple ℚ (a 1 2 * a 0 1) β +
        ofCouple ℚ (a 1 2 * a 0 2) β := by
  simpa only [one_mul, mul_one, a] using
    ofCouple_sixTerm ℚ 1 1 (p := (0 : Fin 3)) (q := 1) (r := 2) (by decide) (by decide)
      (by decide) β

/-- A 6T relation on four strands, for the strands `p = 2`, `q = 0`, `r = 3`, which are
neither adjacent nor in order, inside the context of an arrow `a_13` below and an arrow
`a_30` above, with a transposition as the skeleton permutation. -/
theorem ofCouple_sixTerm_four :
    ofCouple ℚ (a 1 3 * a 2 0 * a 2 3 * a 3 0) transposition +
        ofCouple ℚ (a 1 3 * a 2 0 * a 0 3 * a 3 0) transposition +
        ofCouple ℚ (a 1 3 * a 2 3 * a 0 3 * a 3 0) transposition =
      ofCouple ℚ (a 1 3 * a 2 3 * a 2 0 * a 3 0) transposition +
        ofCouple ℚ (a 1 3 * a 0 3 * a 2 0 * a 3 0) transposition +
        ofCouple ℚ (a 1 3 * a 0 3 * a 2 3 * a 3 0) transposition :=
  ofCouple_sixTerm ℚ (a 1 3) (a 3 0) (p := (2 : Fin 4)) (q := 0) (r := 3) (by decide)
    (by decide) (by decide) _

/-- Arrow diagrams are graph-theoretic objects: two arrows on four distinct strands may be
exchanged, in any context, without changing the couple. -/
theorem ofCouple_comm (u v : HorizontalDiagram n) {p q r s : Fin n} (hpq : p ≠ q)
    (hrs : r ≠ s) (h : p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s) (β : Equiv.Perm (Fin n)) :
    ofCouple k (u * arrow p q hpq * arrow r s hrs * v) β =
      ofCouple k (u * arrow r s hrs * arrow p q hpq * v) β := by
  rw [mul_assoc u, arrow_mul_arrow_comm hpq hrs h, ← mul_assoc u]

/-- On four strands the arrows `a_01` and `a_23` commute. -/
theorem ofCouple_comm_four :
    ofCouple ℚ (a (n := 4) 0 1 * a 2 3) 1 = ofCouple ℚ (a 2 3 * a 0 1) 1 := by
  simpa only [one_mul, mul_one, a] using
    ofCouple_comm ℚ 1 1 (p := (0 : Fin 4)) (q := 1) (r := 2) (s := 3) (by decide) (by decide)
      (by decide) 1

/-! ### What the relation does not identify -/

theorem arrows_arrow (p q : Fin n) (h : p ≠ q) :
    arrows (arrow p q h) = Multiplicative.ofAdd {⟨(p, q), h⟩} :=
  rfl

open Classical in
/-- The 6T relation only relates diagrams with the same number of arrows, the same skeleton
permutation and the same arrows: two couples with the same class in `𝒜ᵛ_n` agree in all
three. In particular the skeleton permutation is part of the couple. -/
theorem ofCouple_eq_ofCouple {D D' : HorizontalDiagram n} {β β' : Equiv.Perm (Fin n)}
    (h : ofCouple k D β = ofCouple k D' β') :
    D.degree = D'.degree ∧ β = β' ∧ arrows D = arrows D' := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_linearMap_ofCouple k (m := D.degree)
    (fun E γ => if γ = β ∧ arrows E = arrows D then (1 : k) else 0)
    (fun u v p q r hpq hpr hqr γ _ => by
      have e : ∀ x y : HorizontalDiagram n, arrows (u * x * y * v) = arrows (u * y * x * v) :=
        fun x y => by
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
            mul_right_comm _ (arrows x)]
      rw [e (arrow p q hpq) (arrow p r hpr), e (arrow p q hpq) (arrow q r hqr),
        e (arrow p r hpr) (arrow q r hqr)])
  have h1 := hφ D β rfl
  rw [if_pos ⟨rfl, rfl⟩, h] at h1
  by_cases hd : D.degree = D'.degree
  · rw [hφ D' β' hd.symm] at h1
    by_cases hc : β' = β ∧ arrows D' = arrows D
    · exact ⟨hd, hc.1.symm, hc.2.symm⟩
    · rw [if_neg hc] at h1
      exact absurd h1 zero_ne_one
  · rw [hφ' _ (component_ofCouple_of_ne k hd β')] at h1
    exact absurd h1 zero_ne_one

/-- No couple is zero in `𝒜ᵛ_n`: a 6T relation has three terms on each side. -/
theorem ofCouple_ne_zero (D : HorizontalDiagram n) (β : Equiv.Perm (Fin n)) :
    ofCouple k D β ≠ 0 := by
  obtain ⟨φ, hφ, -⟩ := exists_linearMap_ofCouple k (m := D.degree) (fun _ _ => (1 : k))
    (fun _ _ _ _ _ _ _ _ _ _ => rfl)
  intro h
  have h1 := hφ D β rfl
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- A single arrow keeps its direction: the class of `a_pq` is the class of the one-letter
word of an arrow `x` only if the tail of `x` is on the strand `p` and its head on `q`. -/
theorem tail_head_of_ofCouple_arrow_eq {p q : Fin n} (h : p ≠ q) {x : HorizontalArrow n}
    {β : Equiv.Perm (Fin n)} (e : ofCouple k (arrow p q h) β = ofCouple k (ofWord [x]) β) :
    x.tail = p ∧ x.head = q := by
  have h1 : ({⟨(p, q), h⟩} : Multiset (HorizontalArrow n)) = {x} :=
    (ofCouple_eq_ofCouple k e).2.2
  rw [← Multiset.singleton_inj.1 h1]
  exact ⟨rfl, rfl⟩

/-- On two strands the class of the arrow `a_01` is the class of a one-letter word only for
the letter with its tail on the strand `0` and its head on the strand `1`. -/
theorem tail_head_of_ofCouple_arrow_zero_one_eq (x : HorizontalArrow 2)
    (e : ofCouple ℚ (a 0 1) 1 = ofCouple ℚ (ofWord [x]) 1) : x.tail = 0 ∧ x.head = 1 :=
  tail_head_of_ofCouple_arrow_eq ℚ _ e

open Classical in
/-- There is no 6T relation among the diagrams with at most one arrow: in degrees `0` and `1`
two couples with the same class are equal. -/
theorem ofCouple_injective_of_degree_le_one {D D' : HorizontalDiagram n}
    {β β' : Equiv.Perm (Fin n)} (hD : D.degree ≤ 1) (h : ofCouple k D β = ofCouple k D' β') :
    D = D' ∧ β = β' := by
  obtain ⟨φ, hφ, -⟩ := exists_linearMap_ofCouple k (m := D.degree)
    (fun E γ => if E = D ∧ γ = β then (1 : k) else 0)
    (fun u v p q r hpq hpr hqr γ hm => by omega)
  have h1 := hφ D β rfl
  rw [if_pos ⟨rfl, rfl⟩, h, hφ D' β' (ofCouple_eq_ofCouple k h).1.symm] at h1
  by_cases hc : D' = D ∧ β' = β
  · exact ⟨hc.1.symm, hc.2.symm⟩
  · rw [if_neg hc] at h1
    exact absurd h1 zero_ne_one

/-- The arrow `a_01` and its reverse `a_10` have different classes. -/
theorem ofCouple_arrow_ne_reverse :
    ofCouple ℚ (a (n := 2) 0 1) 1 ≠ ofCouple ℚ (a 1 0) 1 := fun h =>
  absurd (tail_head_of_ofCouple_arrow_eq ℚ (x := ⟨(1, 0), by decide⟩) (by decide) h).1
    (by decide)

/-- The class of the arrow `a_01` has a non-zero term in degree `1`. -/
theorem component_one_ofCouple_arrow_ne_zero :
    component ℚ 1 (ofCouple ℚ (a (n := 2) 0 1) 1) ≠ 0 := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_linearMap_ofCouple ℚ (n := 2) (m := 1) (fun _ _ => (1 : ℚ))
    (fun _ _ _ _ _ _ _ _ _ _ => rfl)
  intro h
  have h1 := hφ (a 0 1) 1 (degree_arrow _ _ _)
  rw [hφ' _ h] at h1
  exact zero_ne_one h1

/-- On fewer than three strands there is no 6T relation: every function on the couples with
`m` arrows on two strands is induced by a linear map on `𝒜ᵛ_2`. -/
theorem exists_linearMap_ofCouple_two {m : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (g : HorizontalDiagram 2 → Equiv.Perm (Fin 2) → M) :
    ∃ φ : SixTermSpace k (.inl 2) →ₗ[k] M,
      ∀ (D : HorizontalDiagram 2) (β : Equiv.Perm (Fin 2)), D.degree = m →
        φ (ofCouple k D β) = g D β := by
  obtain ⟨φ, hφ, -⟩ := exists_linearMap_ofCouple k (m := m) g
    (fun u v p q r hpq hpr hqr γ _ => by
      exfalso
      revert p q r
      decide)
  exact ⟨φ, hφ⟩

/-- Formal sums may have infinitely many non-zero terms: every term of the sum of the powers
of the arrow `a_01` is non-zero. -/
theorem component_geometric_ne_zero (m : ℕ) : component ℚ m geometric ≠ 0 := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_linearMap_ofCouple ℚ (n := 2) (m := m) (fun _ _ => (1 : ℚ))
    (fun _ _ _ _ _ _ _ _ _ _ => rfl)
  have hd : (a (n := 2) 0 1 ^ m).degree = m := by
    rw [degree_pow, a, degree_arrow, mul_one]
  intro h
  have h1 := hφ (a 0 1 ^ m) 1 hd
  have h2 : component ℚ m (ofCouple ℚ (a (n := 2) 0 1 ^ m) 1) = component ℚ m geometric := by
    rw [ofCouple_eq ℚ hd, component_ofDegree]
    rfl
  rw [hφ' _ (h2.trans h)] at h1
  exact zero_ne_one h1

/-! ### Three strands, two arrows -/

/-- On three strands no two arrows lie on four distinct strands, so a diagram is a word. -/
theorem eq_of_horizontalCon_three {x y : FreeMonoid (HorizontalArrow 3)}
    (h : horizontalCon 3 x y) : x = y := by
  have four : ∀ p q r s : Fin 3, p ≠ q → r ≠ s → p ≠ r → p ≠ s → q ≠ r → q = s := by
    decide
  have key : ∀ a b : HorizontalArrow 3, ¬a.OnDistinctStrands b :=
    fun a b h => h.2.2.2 (four _ _ _ _ a.2 b.2 h.1 h.2.1 h.2.2.1)
  have hle : horizontalCon 3 ≤ Con.ker (MonoidHom.id (FreeMonoid (HorizontalArrow 3))) :=
    Con.conGen_le.2 fun x y ⟨a, b, hab, _, _⟩ => absurd hab (key a b)
  exact hle h

/-- The value of a table on a diagram with two arrows on three strands: the entry of the
lower arrow and the upper arrow. Diagrams with another number of arrows are sent to `0`. -/
def tableValue (w : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ℤ) (D : HorizontalDiagram 3) : ℤ :=
  Con.liftOn D (fun x => match FreeMonoid.toList x with
    | [b, c] => w b.1 c.1
    | _ => 0) fun _ _ h => by rw [eq_of_horizontalCon_three h]

/-- A weight system of degree two on three strands from a table: a table of integers on the
pairs of arrows that satisfies the 6T relation gives a linear functional on `𝒜ᵛ_3`. -/
theorem exists_linearMap_table (w : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ℤ)
    (hw : ∀ p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r →
      w (p, q) (p, r) + w (p, q) (q, r) + w (p, r) (q, r) =
        w (p, r) (p, q) + w (q, r) (p, q) + w (q, r) (p, r)) :
    ∃ φ : SixTermSpace ℚ (.inl 3) →ₗ[ℚ] ℚ, ∀ (p q r s : Fin 3) (hpq : p ≠ q) (hrs : r ≠ s)
      (β : Equiv.Perm (Fin 3)),
      φ (ofCouple ℚ (arrow p q hpq * arrow r s hrs) β) = w (p, q) (r, s) := by
  obtain ⟨φ, hφ, -⟩ := exists_linearMap_ofCouple ℚ (n := 3) (m := 2)
    (fun D _ => (tableValue w D : ℚ)) (fun u v p q r hpq hpr hqr γ hm => by
      obtain rfl := eq_one_of_degree_eq_zero (D := u) (by omega)
      obtain rfl := eq_one_of_degree_eq_zero (D := v) (by omega)
      simp only [one_mul, mul_one]
      exact_mod_cast hw p q r hpq hpr hqr)
  refine ⟨φ, fun p q r s hpq hrs β => ?_⟩
  rw [hφ _ β (by rw [degree_mul, degree_arrow, degree_arrow])]
  rfl

/-- A table that satisfies the 6T relation on three strands. -/
def table (x y : Fin 3 × Fin 3) : ℤ :=
  if x = (0, 1) ∧ y = (0, 2) then 1
  else if x = (0, 1) ∧ y = (1, 2) then 1
  else if x = (1, 2) ∧ y = (0, 2) then 2
  else if x = (0, 2) ∧ y = (2, 1) then 1
  else if x = (0, 2) ∧ y = (1, 0) then 2
  else 0

theorem table_sixTerm : ∀ p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r →
    table (p, q) (p, r) + table (p, q) (q, r) + table (p, r) (q, r) =
      table (p, r) (p, q) + table (q, r) (p, q) + table (q, r) (p, r) := by
  decide

/-- Tails do not commute in `𝒜ᵛ_3`: the TC relation is not a consequence of 6T. -/
theorem ofCouple_tails_ne (β : Equiv.Perm (Fin 3)) :
    ofCouple ℚ (a 0 1 * a 0 2) β ≠ ofCouple ℚ (a 0 2 * a 0 1) β := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_table table table_sixTerm
  intro h
  have h1 := congrArg φ h
  rw [a, a, hφ, hφ] at h1
  exact absurd (Int.cast_injective h1) (by decide)

/-- Heads do not commute in `𝒜ᵛ_3`. -/
theorem ofCouple_heads_ne (β : Equiv.Perm (Fin 3)) :
    ofCouple ℚ (a 0 2 * a 1 2) β ≠ ofCouple ℚ (a 1 2 * a 0 2) β := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_table table table_sixTerm
  intro h
  have h1 := congrArg φ h
  rw [a, a, hφ, hφ] at h1
  exact absurd (Int.cast_injective h1) (by decide)

/-- An arrow does not commute with an arrow that starts where it ends. -/
theorem ofCouple_head_tail_ne (β : Equiv.Perm (Fin 3)) :
    ofCouple ℚ (a 0 1 * a 1 2) β ≠ ofCouple ℚ (a 1 2 * a 0 1) β := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_table table table_sixTerm
  intro h
  have h1 := congrArg φ h
  rw [a, a, hφ, hφ] at h1
  exact absurd (Int.cast_injective h1) (by decide)

/-- The `→4T` relation `[a_pq, a_pr] + [a_pq, a_qr] = 0`, which is what remains of 6T once
tails commute, does not hold in `𝒜ᵛ_3`. -/
theorem ofCouple_fourTerm_ne (β : Equiv.Perm (Fin 3)) :
    ofCouple ℚ (a 0 1 * a 0 2) β + ofCouple ℚ (a 0 1 * a 1 2) β ≠
      ofCouple ℚ (a 0 2 * a 0 1) β + ofCouple ℚ (a 1 2 * a 0 1) β := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_table table table_sixTerm
  intro h
  have h1 := congrArg φ h
  rw [a, a, a, map_add, map_add, hφ, hφ, hφ, hφ] at h1
  norm_cast at h1

/-- Nor does the relation `[a_pq, a_qr] + [a_pr, a_qr] = 0` that would remain of 6T if heads
commuted. -/
theorem ofCouple_headFourTerm_ne (β : Equiv.Perm (Fin 3)) :
    ofCouple ℚ (a 0 1 * a 1 2) β + ofCouple ℚ (a 0 2 * a 1 2) β ≠
      ofCouple ℚ (a 1 2 * a 0 1) β + ofCouple ℚ (a 1 2 * a 0 2) β := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_table table table_sixTerm
  intro h
  have h1 := congrArg φ h
  rw [a, a, a, map_add, map_add, hφ, hφ, hφ, hφ] at h1
  norm_cast at h1

/-- The six terms of a 6T relation carry the same skeleton permutation: the left side with
the 3-cycle is not the right side with the identity. -/
theorem ofCouple_sixTerm_cycle_ne :
    ofCouple ℚ (a 0 1 * a 0 2) cycle + ofCouple ℚ (a 0 1 * a 1 2) cycle +
        ofCouple ℚ (a 0 2 * a 1 2) cycle ≠
      ofCouple ℚ (a 0 2 * a 0 1) 1 + ofCouple ℚ (a 1 2 * a 0 1) 1 +
        ofCouple ℚ (a 1 2 * a 0 2) 1 := by
  obtain ⟨φ, hφ, -⟩ := exists_linearMap_ofCouple ℚ (n := 3) (m := 2)
    (fun _ γ => if γ = cycle then (1 : ℚ) else 0) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
  have hd : ∀ (p q r s : Fin 3) (hpq : p ≠ q) (hrs : r ≠ s),
      (arrow p q hpq * arrow r s hrs).degree = 2 := fun p q r s hpq hrs => by
    rw [degree_mul, degree_arrow, degree_arrow]
  have hc : (1 : Equiv.Perm (Fin 3)) ≠ cycle := by decide
  intro h
  have h1 := congrArg φ h
  simp only [a, map_add, hφ _ _ (hd _ _ _ _ _ _), if_true, if_neg hc] at h1
  revert h1
  norm_num

/-! ### The long line -/

/-- The arrow diagram on the long line with the given word of ends. -/
def line (w : List (ℕ ⊕ ℕ)) (h : WKnot.IsArrowWord w := by decide) : WKnot.ArrowDiagram :=
  ⟨w, h⟩

theorem ofLine_eq {D : WKnot.ArrowDiagram} {m : ℕ} (h : D.degree = m) :
    ofLine k D = ofDegree k m (Finsupp.single
      (Subtype.mk (p := fun E : WKnot.ArrowDiagram => E.degree = m) D h) 1) := by
  subst h
  rfl

/-- The 6T relation on the long line is the relation of Polyak's groups `Ã m` of
`WKnot.SixTermQuotient`, with coefficients in `k`: sending a diagram with `m` arrows to its
class in `𝒜ᵛ(↑)` is an additive map on `Ã m`. -/
theorem exists_addMonoidHom_sixTermQuotient (m : ℕ) :
    ∃ φ : WKnot.SixTermQuotient m →+ SixTermSpace k (.inr ()),
      ∀ D : {D : WKnot.ArrowDiagram // D.degree = m},
        φ (WKnot.SixTermQuotient.of D) = ofLine k D.1 := by
  let F : ({D : WKnot.ArrowDiagram // D.degree = m} →₀ ℤ) →+ SixTermSpace k (.inr ()) :=
    (ofDegree k (s := .inr ()) m).toAddMonoidHom.comp
      (Finsupp.mapRange.addMonoidHom (Int.castAddHom k))
  have hle : Submodule.span ℤ (WKnot.sixTermRelators m) ≤ LinearMap.ker F.toIntLinearMap :=
    Submodule.span_le.2 fun r hr => ofDegree_eq_zero k (s := .inr ()) ⟨r, hr, rfl⟩
  refine ⟨((Submodule.span ℤ (WKnot.sixTermRelators m)).liftQ _ hle).toAddMonoidHom,
    fun D => ?_⟩
  change ofDegree k (s := .inr ()) m
    (Finsupp.mapRange (Int.castAddHom k) (map_zero _) (Finsupp.single D 1)) = _
  rw [Finsupp.mapRange_single, ofLine_eq k D.2]
  simp

/-- **The 6T relation** holds in `𝒜ᵛ(↑)`: for three arrows that form a triangle in a diagram
with `m + 1` arrows, so that their six ends fill three disjoint intervals of the line, the
six diagrams with `m` arrows of `WKnot.sixTerms`, with their signs, add up to zero. -/
theorem sum_sixTerms_ofLine {m : ℕ} {E : WKnot.ArrowDiagram} {a b c : ℕ}
    (hE : E.degree = m + 1) (h : WKnot.IsTriangle E.word a b c) :
    ((WKnot.sixTerms E.word a b c).map fun p => (p.1 : k) • ofLine k p.2).sum = 0 := by
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_sixTermQuotient k m
  have h0 := congrArg φ (WKnot.SixTermQuotient.sum_sixTerms_cls hE h)
  rw [map_list_sum, List.map_map, map_zero] at h0
  rw [← h0]
  refine congrArg _ (List.map_congr_left fun p hp => ?_)
  have hp' : p.2.degree = m := by
    have := WKnot.ArrowSpace.degree_sixTerms h p hp
    omega
  rw [Function.comp_apply, map_zsmul, WKnot.SixTermQuotient.cls_of_degree_eq hp', hφ,
    Int.cast_smul_eq_zsmul]

/-- The 6T relation for three intervals that follow each other along the line, without
further arrows: `a₁₂ a₁₃` and `a₁₃ a₂₃` are both the diagram of two arrows whose tails come
first and whose heads follow in the same order, `a₁₂ a₂₃` is two arrows side by side, and
`a₁₃ a₁₂`, `a₂₃ a₁₃` are both the diagram of two nested arrows with the tails first; so the
first plus the second is twice the third. -/
theorem ofLine_sixTerm_three_arcs :
    ofLine ℚ (line [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]) +
        ofLine ℚ (line [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]) =
      (2 : ℚ) • ofLine ℚ (line [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]) := by
  have key := sum_sixTerms_ofLine ℚ (m := 2)
    (E := ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1, Sum.inr 2], by decide⟩)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  rw [WKnot.sixTerms_three_arcs] at key
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at key
  rw [two_smul, ← sub_eq_zero, ← key]
  simp only [line]
  abel

/-- A 6T relation on the line for three intervals that lie along the line in the order `r`,
`p`, `q`, with a further arrow whose tail lies between the first two intervals and whose head
lies between the last two. -/
theorem ofLine_sixTerm_between :
    ofLine ℚ (line [Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1]) +
        ofLine ℚ (line [Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2]) +
        ofLine ℚ (line [Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2]) =
      ofLine ℚ (line [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2]) +
        ofLine ℚ (line [Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1]) +
        ofLine ℚ (line [Sum.inr 2, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2]) := by
  have key := sum_sixTerms_ofLine ℚ (m := 3)
    (E := ⟨[Sum.inr 2, Sum.inr 3, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1,
      Sum.inl 3], by decide⟩) (a := 1) (b := 2) (c := 3) (by decide) (by decide)
  have e : WKnot.sixTerms [Sum.inr 2, Sum.inr 3, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0,
      Sum.inr 1, Sum.inl 3] 1 2 3 =
      [(1, line [Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1]),
        (1, line [Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2]),
        (1, line [Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2]),
        (-1, line [Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2]),
        (-1, line [Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1]),
        (-1, line [Sum.inr 2, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2])] := by
    decide
  rw [e] at key
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul] at key
  rw [← sub_eq_zero, ← key]
  abel

/-- Additive maps on Polyak's group `Ã m` with values in a vector space over `k` induce
linear maps on `𝒜ᵛ(↑)`, which read the term of degree `m`. -/
theorem exists_linearMap_ofLine {m : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (ψ : WKnot.SixTermQuotient m →+ M) :
    ∃ φ : SixTermSpace k (.inr ()) →ₗ[k] M,
      (∀ D : {D : WKnot.ArrowDiagram // D.degree = m},
        φ (ofLine k D.1) = ψ (WKnot.SixTermQuotient.of D)) ∧
      ∀ x : SixTermSpace k (.inr ()), component k m x = 0 → φ x = 0 := by
  have key : ∀ r : {D : WKnot.ArrowDiagram // D.degree = m} →₀ ℤ,
      Finsupp.linearCombination k (fun D => ψ (WKnot.SixTermQuotient.of D))
        (r.mapRange (Int.cast : ℤ → k) Int.cast_zero) = ψ (WKnot.SixTermQuotient.proj m r) := by
    intro r
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [Finsupp.mapRange_add (fun x y => Int.cast_add x y), map_add, hf, hg, map_add, map_add]
    | single D z =>
      rw [Finsupp.mapRange_single, Finsupp.linearCombination_single,
        WKnot.SixTermQuotient.proj_single, map_zsmul, Int.cast_smul_eq_zsmul]
  have hle : Submodule.span k (sixTermInstances k (.inr ()) m) ≤ LinearMap.ker
      (Finsupp.linearCombination k fun D : DegreeBasis (.inr ()) m =>
        ψ (WKnot.SixTermQuotient.of D)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact (key r).trans (by rw [WKnot.SixTermQuotient.proj_eq_zero_of_mem hr, map_zero])
  refine ⟨((Submodule.span k (sixTermInstances k (.inr ()) m)).liftQ _ hle).comp
    (component k m), fun D => ?_, fun x hx => ?_⟩
  · rw [LinearMap.comp_apply, ofLine_eq k D.2, component_ofDegree, Submodule.liftQ_apply,
      Finsupp.linearCombination_single, one_smul]
  · rw [LinearMap.comp_apply, hx, map_zero]

/-- No arrow diagram on the line is zero in `𝒜ᵛ(↑)`. -/
theorem ofLine_ne_zero (D : WKnot.ArrowDiagram) : ofLine k D ≠ 0 := by
  obtain ⟨ε, hε⟩ := WKnot.SixTermQuotient.exists_augmentation D.degree
  obtain ⟨φ, hφ, -⟩ := exists_linearMap_ofLine k ((Int.castAddHom k).comp ε)
  intro h
  have h1 := hφ ⟨D, rfl⟩
  rw [h, map_zero, AddMonoidHom.comp_apply, hε] at h1
  simp at h1

/-- RI is not imposed: the arrow that points along the line and the arrow that points
against it have different classes in `𝒜ᵛ(↑)`. -/
theorem ofLine_right_ne_left :
    ofLine ℚ (line [Sum.inl 0, Sum.inr 0]) ≠ ofLine ℚ (line [Sum.inr 0, Sum.inl 0]) := by
  obtain ⟨ψ, hψ⟩ := WKnot.SixTermQuotient.exists_lift (n := 1)
    (fun D => if D.word = [Sum.inl 0, Sum.inr 0] then (1 : ℤ) else 0)
    (fun E a b c hE h => absurd h (WKnot.not_isTriangle_of_degree_le_two (by omega) a b c))
  obtain ⟨φ, hφ, -⟩ := exists_linearMap_ofLine ℚ ((Int.castAddHom ℚ).comp ψ)
  intro h
  have h1 := hφ ⟨line [Sum.inl 0, Sum.inr 0], by decide⟩
  have h2 := hφ ⟨line [Sum.inr 0, Sum.inl 0], by decide⟩
  rw [AddMonoidHom.comp_apply, hψ] at h1 h2
  rw [h, h2] at h1
  revert h1
  simp [line]

/-- TC is not imposed: exchanging the two neighbouring tails of the diagram of two parallel
arrows gives the diagram of two nested arrows, which has a different class in `𝒜ᵛ(↑)`. -/
theorem ofLine_tails_ne :
    ofLine ℚ (line [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]) ≠
      ofLine ℚ (line [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]) := by
  obtain ⟨ψ, hψ⟩ := WKnot.SixTermQuotient.exists_lift (n := 2) WKnot.coordTwo
    (fun E a b c hE h => WKnot.sum_sixTerms_coordTwo hE h)
  obtain ⟨φ, hφ, -⟩ := exists_linearMap_ofLine ℚ
    (((Int.castAddHom ℚ).comp (Pi.evalAddMonoidHom (fun _ : Fin 7 => ℤ) 5)).comp ψ)
  intro h
  have h1 := hφ ⟨line [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩
  have h2 := hφ ⟨line [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩
  rw [AddMonoidHom.comp_apply, hψ] at h1 h2
  rw [h, h2] at h1
  have e1 : WKnot.coordTwo (line [Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]) 5 = 1 := by
    decide
  have e2 : WKnot.coordTwo (line [Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]) 5 = 0 := by
    decide
  simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, e1, e2] at h1
  revert h1
  simp

end Arrow.SixTermSpace.Sanity
