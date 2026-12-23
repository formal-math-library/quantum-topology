/-
Tests for Rouquier's monoidal category of quiver Hecke algebras.
-/
import Canon.KacMoody.Half
import Canon.KacMoody.StandardDatum
import Canon.Lemmas.KacMoody.Half
import Canon.Lemmas.KacMoody.HalfCartan
import Canon.Lemmas.KacMoody.HalfKLRCorner
import Canon.Lemmas.KacMoody.HalfNilIdempotent
import Canon.Lemmas.KacMoody.HalfSerre
import Canon.Lemmas.KacMoody.HalfThreeStrands
import Canon.Lemmas.KacMoody.HalfTwoStrand
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests for the category `B`

The words of the generating objects and of their products, the relations on two and three
strands as equalities of arrows, with the relations of Khovanov and Lauda for the matrix of a
graph, the relations for the matrix `Q` that Rouquier attaches to a Cartan matrix and for its
specialisation by Khovanov and Lauda (`KacMoody.standardDatum`), with type `B₂` as an example,
the comparison of the arrows of `B` with the quiver Hecke algebras `KLRAlgebra Q ν` (the arrows
between two words are a corner `1_j R(ν) 1_i`), the first values of the endomorphisms `b_n`,
the fact that they are idempotents, that `E_s^3` is the sum of six copies of the image of
`b_3`, that `E_s E_t E_s` is the sum of `E_t E_s^{(2)}` and `E_s^{(2)} E_t` for `a_st = -1`
(the Serre relation), that `b_n` is the flip of the idempotent `e_{s,n}` of Khovanov and Lauda
in the nil Hecke ring and that no `b_n` is zero over `ℚ`, with `b_2` neither the identity nor
one of its
neighbours `x₂ ; τ`, `τ ; x₁`, `x₁` for one colour over `ℚ`, the element `x₂ ; τ` with the
strands counted from the right squaring to its negative, and the fact that the identity of
`E E`, the dot and the crossing are not zero for one colour over `ℚ`, nor, for two colours
joined by an edge, the identity of `E_0 E_1`, the identity of `E_0 E_1 E_0` and the difference
of the two ways of crossing the three strands of `E_0 E_1 E_0`; there the dots on the first and
on the third strand are different, which fixes the sign of the correction term of the braid
relation.
-/

namespace KacMoody.B

universe u w

open PresentedBicategory CategoryTheory Bicategory

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The 2-category `B k Q` has exactly one object. -/
theorem obj_unique (a : B k Q) : a = obj k Q := rfl

/-- The word of the generating object `E_s` has the single letter `s`. -/
theorem E_val (s : I) : (E k Q s).1 = [s] := rfl

/-- The composite `E t ≫ E s` of 1-morphisms is the object `E_s E_t` of `B`: its word is
`[s, t]`. -/
theorem E_comp_E_val (s t : I) : (E k Q t ≫ E k Q s).1 = [s, t] := rfl

/-- The object of a concatenation of words is the product of the objects. -/
theorem word_append (v w : List I) : word k Q (v ++ w) = word k Q w ≫ word k Q v := rfl

/-- The object of the empty word is the unit object. -/
theorem word_nil : word k Q ([] : List I) = 𝟙 (obj k Q) := rfl

/-- The crossing of two strands of the same colour squares to zero. -/
theorem cross_comp_cross_self (s : I) : cross k Q s s ≫ cross k Q s s = 0 :=
  halfCross_comp_self (Q := Q) (fun _ _ => subset_rfl) s

/-- Relation (3) for one colour: `x₁ ; τ - τ ; x₂ = 1` on `E_s E_s`, where `x₁` is the dot on
the first strand and `x₂` the dot on the second. -/
theorem dot_cross_sub (s : I) :
    (E k Q s ◁ dot k Q s) ≫ cross k Q s s - cross k Q s s ≫ (dot k Q s ▷ E k Q s) = 𝟙 _ :=
  halfDot_cross_sub (Q := Q) (fun _ _ => subset_rfl) s

/-- Relation (4) for one colour: `x₂ ; τ - τ ; x₁ = -1` on `E_s E_s`. -/
theorem dot_cross_sub' (s : I) :
    (dot k Q s ▷ E k Q s) ≫ cross k Q s s - cross k Q s s ≫ (E k Q s ◁ dot k Q s) = -𝟙 _ :=
  halfDot_cross_sub' (Q := Q) (fun _ _ => subset_rfl) s

/-- Relation (1) for two colours `s ≠ t`: on `E_s E_t`, `τ_st ; τ_ts = Q_st(x₁, x₂)`, the sum
over the monomials `c u^p v^q` of `Q s t` of `c` times `p` dots on the first strand followed
by `q` dots on the second strand. -/
theorem cross_comp_cross {s t : I} (hst : s ≠ t) :
    cross k Q s t ≫ cross k Q t s =
      ∑ m ∈ (Q s t).support, (Q s t).coeff m •
        ((End.of (E k Q t ◁ dot k Q s) ^ m 0) ≫ (End.of (dot k Q t ▷ E k Q s) ^ m 1)) :=
  halfCross_comp_cross (Q := Q) (fun _ _ => subset_rfl) hst

/-- If `Q s t = u` for two colours `s ≠ t`, then `τ_st ; τ_ts` is the dot on the first strand
of `E_s E_t`, the strand of colour `s`. -/
theorem cross_comp_cross_of_eq_X {s t : I} (hst : s ≠ t) (hQ : Q s t = MvPolynomial.X 0) :
    cross k Q s t ≫ cross k Q t s = E k Q t ◁ dot k Q s :=
  halfCross_comp_cross_of_eq_X (Q := Q) (fun _ _ => subset_rfl) hst hQ

/-- For the matrix `Q` of a simple graph and two vertices `s`, `t` joined by an edge, the
relation of Khovanov and Lauda holds on `E_s E_t`: `τ_st ; τ_ts = x₁ + x₂`, the sum of the dots
on the two strands. -/
theorem cross_comp_cross_of_adj (G : SimpleGraph I) {s t : I} (h : G.Adj s t) :
    cross k (KLRAlgebra.graphDatum G) s t ≫ cross k (KLRAlgebra.graphDatum G) t s =
      E k (KLRAlgebra.graphDatum G) t ◁ dot k (KLRAlgebra.graphDatum G) s +
        dot k (KLRAlgebra.graphDatum G) t ▷ E k (KLRAlgebra.graphDatum G) s :=
  halfCross_comp_cross_of_eq_add (fun _ _ => subset_rfl) h.ne
    (by simp [KLRAlgebra.graphDatum, h, h.ne])

/-- For the matrix `Q` of a simple graph and two different vertices `s`, `t` not joined by an
edge, `τ_st ; τ_ts` is the identity of `E_s E_t`. -/
theorem cross_comp_cross_of_not_adj (G : SimpleGraph I) {s t : I} (hst : s ≠ t)
    (h : ¬ G.Adj s t) :
    cross k (KLRAlgebra.graphDatum G) s t ≫ cross k (KLRAlgebra.graphDatum G) t s = 𝟙 _ :=
  halfCross_comp_cross_of_eq_one (fun _ _ => subset_rfl) hst
    (by simp [KLRAlgebra.graphDatum, h, hst])

/-- Relation (3) for two colours `s ≠ t`: `x₁ ; τ_st = τ_st ; x₂`, the dot on the strand of
colour `s` slides through the crossing. -/
theorem dot_cross {s t : I} (hst : s ≠ t) :
    (E k Q t ◁ dot k Q s) ≫ cross k Q s t = cross k Q s t ≫ (dot k Q s ▷ E k Q t) :=
  halfDot_comp_cross (Q := Q) (fun _ _ => subset_rfl) hst

/-- Relation (4) for two colours `s ≠ t`: `x₂ ; τ_st = τ_st ; x₁`, the dot on the strand of
colour `t` slides through the crossing. -/
theorem dot_cross' {s t : I} (hst : s ≠ t) :
    (dot k Q t ▷ E k Q s) ≫ cross k Q s t = cross k Q s t ≫ (E k Q s ◁ dot k Q t) :=
  halfDot_comp_cross' (Q := Q) (fun _ _ => subset_rfl) hst

/-- Relation (2) when `s ≠ u` or `s = t = u`: the two ways of crossing the three strands of
`E_s E_t E_u` agree; the associativity constraints are identities. -/
theorem cross_braid {s t u : I} (h : s ≠ u ∨ (s = t ∧ t = u)) :
    E k Q u ◁ cross k Q s t ≫ (α_ _ _ _).inv ≫ cross k Q s u ▷ E k Q t ≫ (α_ _ _ _).hom ≫
        E k Q s ◁ cross k Q t u =
      (α_ _ _ _).inv ≫ cross k Q t u ▷ E k Q s ≫ (α_ _ _ _).hom ≫ E k Q t ◁ cross k Q s u ≫
        (α_ _ _ _).inv ≫ cross k Q s t ▷ E k Q u ≫ (α_ _ _ _).hom :=
  halfCross_braid (Q := Q) (fun _ _ => subset_rfl) h

/-- Relation (2) on `E_s E_t E_s` with `s ≠ t`: the two ways of crossing the three strands
differ by `(Q_st(x₁, x₂) - Q_st(x₃, x₂)) / (x₁ - x₃)`, to which the monomial `c u^p v^q` of
`Q s t` contributes `c` times the sum over `j < p` of `x₁^j x₃^(p - 1 - j) x₂^q`. -/
theorem cross_braid_sub {s t : I} (hst : s ≠ t) :
    E k Q s ◁ cross k Q s t ≫ (α_ _ _ _).inv ≫ cross k Q s s ▷ E k Q t ≫ (α_ _ _ _).hom ≫
        E k Q s ◁ cross k Q t s -
      (α_ _ _ _).inv ≫ cross k Q t s ▷ E k Q s ≫ (α_ _ _ _).hom ≫ E k Q t ◁ cross k Q s s ≫
        (α_ _ _ _).inv ≫ cross k Q s t ▷ E k Q s ≫ (α_ _ _ _).hom =
      ∑ m ∈ (Q s t).support, (Q s t).coeff m • ∑ j ∈ Finset.range (m 0),
        (End.of (E k Q s ◁ (E k Q t ◁ dot k Q s)) ^ j) ≫
          (End.of (dot k Q s ▷ (E k Q t ≫ E k Q s)) ^ (m 0 - 1 - j)) ≫
            (End.of (E k Q s ◁ (dot k Q t ▷ E k Q s)) ^ m 1) :=
  halfCross_braid_sub (Q := Q) (fun _ _ => subset_rfl) hst

/-- The category `B(C)` of a Cartan matrix `(a_st)`, case `a_st = 0`: if `Q s t` is a constant
`a` for two colours `s ≠ t`, then `τ_st ; τ_ts` is `a` times the identity of `E_s E_t`. -/
theorem cross_comp_cross_of_eq_C {s t : I} (hst : s ≠ t) (a : k)
    (hQ : Q s t = MvPolynomial.C a) :
    cross k Q s t ≫ cross k Q t s = a • 𝟙 _ :=
  halfCross_comp_cross_of_eq_C (Q := Q) (fun _ _ => subset_rfl) hst a hQ

/-- The category `B(C)` of a Cartan matrix `(a_st)`, case `a_st ≠ 0`: write `m = -a_st` and
`n = -a_ts`. If `Q s t = a u^m + ∑_{r < m, p < n} c_{r p} u^r v^p + b v^n` for two colours
`s ≠ t`, the form of the matrix attached to the Cartan matrix, then on `E_s E_t`
`τ_st ; τ_ts = a x₁^m + ∑_{r < m, p < n} c_{r p} x₁^r x₂^p + b x₂^n`, where `x₁` is the dot
on the first strand, of colour `s`, and `x₂` the dot on the second strand, of colour `t`. -/
theorem cross_comp_cross_of_eq_sum {s t : I} (hst : s ≠ t) (m n : ℕ) (a b : k) (c : ℕ → ℕ → k)
    (hQ : Q s t = MvPolynomial.C a * MvPolynomial.X 0 ^ m +
      ∑ r ∈ Finset.range m, ∑ p ∈ Finset.range n,
        MvPolynomial.C (c r p) * (MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ p) +
      MvPolynomial.C b * MvPolynomial.X 1 ^ n) :
    cross k Q s t ≫ cross k Q t s =
      a • (End.of (E k Q t ◁ dot k Q s) ^ m).asHom +
        ∑ r ∈ Finset.range m, ∑ p ∈ Finset.range n, c r p •
          ((End.of (E k Q t ◁ dot k Q s) ^ r) ≫ (End.of (dot k Q t ▷ E k Q s) ^ p)) +
        b • (End.of (dot k Q t ▷ E k Q s) ^ n).asHom :=
  halfCross_comp_cross_of_eq_sum (Q := Q) (fun _ _ => subset_rfl) hst m n a b c hQ

/-- The braid relation of `B(C)` for a Cartan matrix: if
`Q s t = a u^m + ∑_{r < m, p < n} c_{r p} u^r v^p + b v^n` for two colours `s ≠ t`, the two
ways of crossing the three strands of `E_s E_t E_s` differ by
`a ∑_{j < m} x₁^j x₃^(m - 1 - j) + ∑_{r < m, p < n} c_{r p} ∑_{j < r} x₁^j x₃^(r - 1 - j) x₂^p`;
the term `b v^n` does not contribute. -/
theorem cross_braid_sub_of_eq_sum {s t : I} (hst : s ≠ t) (m n : ℕ) (a b : k) (c : ℕ → ℕ → k)
    (hQ : Q s t = MvPolynomial.C a * MvPolynomial.X 0 ^ m +
      ∑ r ∈ Finset.range m, ∑ p ∈ Finset.range n,
        MvPolynomial.C (c r p) * (MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ p) +
      MvPolynomial.C b * MvPolynomial.X 1 ^ n) :
    E k Q s ◁ cross k Q s t ≫ (α_ _ _ _).inv ≫ cross k Q s s ▷ E k Q t ≫ (α_ _ _ _).hom ≫
        E k Q s ◁ cross k Q t s -
      (α_ _ _ _).inv ≫ cross k Q t s ▷ E k Q s ≫ (α_ _ _ _).hom ≫ E k Q t ◁ cross k Q s s ≫
        (α_ _ _ _).inv ≫ cross k Q s t ▷ E k Q s ≫ (α_ _ _ _).hom =
      a • ∑ j ∈ Finset.range m,
          (End.of (E k Q s ◁ (E k Q t ◁ dot k Q s)) ^ j) ≫
            (End.of (dot k Q s ▷ (E k Q t ≫ E k Q s)) ^ (m - 1 - j)) +
        ∑ r ∈ Finset.range m, ∑ p ∈ Finset.range n, c r p • ∑ j ∈ Finset.range r,
          (End.of (E k Q s ◁ (E k Q t ◁ dot k Q s)) ^ j) ≫
            (End.of (dot k Q s ▷ (E k Q t ≫ E k Q s)) ^ (r - 1 - j)) ≫
              (End.of (E k Q s ◁ (dot k Q t ▷ E k Q s)) ^ p) :=
  halfCross_braid_sub_of_eq_sum (Q := Q) (fun _ _ => subset_rfl) hst m n a b c hQ

/-- For the matrix `Q` of Khovanov and Lauda of a Cartan datum with Cartan matrix `(a_st)` and
two colours `s ≠ t` with `a_st = 0`, `τ_st ; τ_ts` is the identity of `E_s E_t`. -/
theorem cross_comp_cross_standardDatum_of_eq_zero (C : QuantumGroup.CartanDatum I) {s t : I}
    (hst : s ≠ t) (h : C.cartan s t = 0) :
    cross k (standardDatum k C) s t ≫ cross k (standardDatum k C) t s = 𝟙 _ :=
  halfCross_comp_cross_of_eq_one (fun _ _ => subset_rfl) hst
    (by rw [standardDatum, if_neg hst, if_pos h])

/-- For the matrix `Q` of Khovanov and Lauda of a Cartan datum with Cartan matrix `(a_st)` and
two colours `s ≠ t` with `a_st ≠ 0`, on `E_s E_t` one has `τ_st ; τ_ts = x₁^(-a_st) +
x₂^(-a_ts)`: `-a_st` dots on the strand of colour `s` plus `-a_ts` dots on the strand of
colour `t`. -/
theorem cross_comp_cross_standardDatum (C : QuantumGroup.CartanDatum I) {s t : I}
    (hst : s ≠ t) (h : C.cartan s t ≠ 0) :
    cross k (standardDatum k C) s t ≫ cross k (standardDatum k C) t s =
      (End.of (E k (standardDatum k C) t ◁ dot k (standardDatum k C) s) ^
          (-C.cartan s t).toNat).asHom +
        (End.of (dot k (standardDatum k C) t ▷ E k (standardDatum k C) s) ^
          (-C.cartan t s).toNat).asHom :=
  halfCross_comp_cross_of_eq_pow_add_pow (fun _ _ => subset_rfl) hst _ _
    (by rw [standardDatum, if_neg hst, if_neg h])

/-- For the matrix `Q` of Khovanov and Lauda of a Cartan datum with Cartan matrix `(a_st)` and
two colours `s ≠ t` with `a_st ≠ 0`, the two ways of crossing the three strands of
`E_s E_t E_s` differ by `∑_{j < -a_st} x₁^j x₃^(-a_st - 1 - j)`, where `x₁` and `x₃` are the
dots on the two strands of colour `s`. -/
theorem cross_braid_sub_standardDatum (C : QuantumGroup.CartanDatum I) {s t : I}
    (hst : s ≠ t) (h : C.cartan s t ≠ 0) :
    E k (standardDatum k C) s ◁ cross k (standardDatum k C) s t ≫ (α_ _ _ _).inv ≫
        cross k (standardDatum k C) s s ▷ E k (standardDatum k C) t ≫ (α_ _ _ _).hom ≫
          E k (standardDatum k C) s ◁ cross k (standardDatum k C) t s -
      (α_ _ _ _).inv ≫ cross k (standardDatum k C) t s ▷ E k (standardDatum k C) s ≫
        (α_ _ _ _).hom ≫ E k (standardDatum k C) t ◁ cross k (standardDatum k C) s s ≫
          (α_ _ _ _).inv ≫ cross k (standardDatum k C) s t ▷ E k (standardDatum k C) s ≫
            (α_ _ _ _).hom =
      ∑ j ∈ Finset.range (-C.cartan s t).toNat,
        (End.of (E k (standardDatum k C) s ◁
            (E k (standardDatum k C) t ◁ dot k (standardDatum k C) s)) ^ j) ≫
          (End.of (dot k (standardDatum k C) s ▷
            (E k (standardDatum k C) t ≫ E k (standardDatum k C) s)) ^
              ((-C.cartan s t).toNat - 1 - j)) :=
  halfCross_braid_sub_of_eq_pow_add_pow (fun _ _ => subset_rfl) hst _ _
    (by rw [standardDatum, if_neg hst, if_neg h])

/-- In type `B₂`, with Cartan matrix of rows `(2, -2)` and `(-1, 2)`, on `E_0 E_1` the double
crossing is `x₁ ; x₁ + x₂`: two dots on the strand of colour `0` plus one dot on the strand of
colour `1`. -/
theorem cross_comp_cross_typeB2 :
    cross k (standardDatum k QuantumGroup.CartanDatum.typeB2) 0 1 ≫
        cross k (standardDatum k QuantumGroup.CartanDatum.typeB2) 1 0 =
      (E k (standardDatum k QuantumGroup.CartanDatum.typeB2) 1 ◁
          dot k (standardDatum k QuantumGroup.CartanDatum.typeB2) 0) ≫
        (E k (standardDatum k QuantumGroup.CartanDatum.typeB2) 1 ◁
          dot k (standardDatum k QuantumGroup.CartanDatum.typeB2) 0) +
      dot k (standardDatum k QuantumGroup.CartanDatum.typeB2) 1 ▷
        E k (standardDatum k QuantumGroup.CartanDatum.typeB2) 0 := by
  have h := cross_comp_cross_standardDatum k QuantumGroup.CartanDatum.typeB2
    (s := 0) (t := 1) (by decide) (by decide)
  have h1 : (-QuantumGroup.CartanDatum.typeB2.cartan 0 1).toNat = 2 := by decide
  have h2 : (-QuantumGroup.CartanDatum.typeB2.cartan 1 0).toNat = 1 := by decide
  rw [h1, h2, pow_two, pow_one] at h
  exact h

/-- For the matrix `Q` of a simple graph and two vertices `s`, `t` joined by an edge, the
braid relation of Khovanov and Lauda holds on `E_s E_t E_s`: the two ways of crossing the three
strands differ by the identity. -/
theorem cross_braid_sub_of_adj (G : SimpleGraph I) {s t : I} (h : G.Adj s t) :
    E k (KLRAlgebra.graphDatum G) s ◁ cross k (KLRAlgebra.graphDatum G) s t ≫ (α_ _ _ _).inv ≫
        cross k (KLRAlgebra.graphDatum G) s s ▷ E k (KLRAlgebra.graphDatum G) t ≫
          (α_ _ _ _).hom ≫ E k (KLRAlgebra.graphDatum G) s ◁ cross k (KLRAlgebra.graphDatum G) t s -
      (α_ _ _ _).inv ≫ cross k (KLRAlgebra.graphDatum G) t s ▷ E k (KLRAlgebra.graphDatum G) s ≫
        (α_ _ _ _).hom ≫ E k (KLRAlgebra.graphDatum G) t ◁ cross k (KLRAlgebra.graphDatum G) s s ≫
          (α_ _ _ _).inv ≫ cross k (KLRAlgebra.graphDatum G) s t ▷ E k (KLRAlgebra.graphDatum G) s ≫
            (α_ _ _ _).hom = 𝟙 _ :=
  halfCross_braid_sub_of_adj G (fun _ _ => subset_rfl) h

/-- The comparison of `B` with the quiver Hecke algebras `H_n(C)`, here `KLRAlgebra Q ν`: for
every `ν` there are linear maps from the arrows of `B` to `KLRAlgebra Q ν` which send a
composite `η ; θ` to the product `Φ(θ) Φ(η)`, and, for a sequence `i` of `Seq ν` with its word
`List.ofFn i`, the identity of the object of the word to `1_i`, the dot on the strand `a` (with
the objects of the `a` letters before it and of the letters after it on its two sides) to
`x_{a,i}`, and the crossing of the strands `a` and `a + 1` to `τ_{a,i}`. Between the objects of
the words of two sequences `i` and `j` the map is injective and its values are the elements
`1_j r 1_i`: the arrows of `B` from `E_i` to `E_j` are the corner `1_j R(ν) 1_i`. -/
theorem exists_linearMap_klrAlgebra (ν : Multiset I) :
    ∃ Φ : ∀ f g : obj k Q ⟶ obj k Q, (f ⟶ g) →ₗ[k] KLRAlgebra Q ν,
      (∀ (f g h : obj k Q ⟶ obj k Q) (η : f ⟶ g) (θ : g ⟶ h),
        Φ f h (η ≫ θ) = Φ g h θ * Φ f g η) ∧
      (∀ i : KLRAlgebra.Seq ν, Φ _ _ (𝟙 (word k Q (List.ofFn i.1))) = KLRAlgebra.idem Q i) ∧
      (∀ (i : KLRAlgebra.Seq ν) (a : Fin (Multiset.card ν)),
        Φ _ _ (word k Q ((List.ofFn i.1).drop (a + 1)) ◁
          (dot k Q (i.1 a) ▷ word k Q ((List.ofFn i.1).take a))) = KLRAlgebra.dot Q a i) ∧
      (∀ (i : KLRAlgebra.Seq ν) (a : Fin (Multiset.card ν - 1)),
        Φ _ _ (word k Q ((List.ofFn i.1).drop (a + 2)) ◁
          (cross k Q (i.1 (KLRAlgebra.lo a)) (i.1 (KLRAlgebra.hi a)) ▷
            word k Q ((List.ofFn i.1).take a))) = KLRAlgebra.cross Q a i) ∧
      (∀ i j : KLRAlgebra.Seq ν,
        Function.Injective (Φ (word k Q (List.ofFn i.1)) (word k Q (List.ofFn j.1)))) ∧
      ∀ (i j : KLRAlgebra.Seq ν) (r : KLRAlgebra Q ν),
        ∃ η : word k Q (List.ofFn i.1) ⟶ word k Q (List.ofFn j.1),
          Φ _ _ η = KLRAlgebra.idem Q j * r * KLRAlgebra.idem Q i :=
  ⟨fun f g => halfKLR Q ν f g, fun _ _ _ η θ => halfKLR_comp η θ,
    fun i => (halfKLR_id _).trans (wordIdem_ofFn i),
    fun i a => (halfKLR_dot _ _ _).trans (layerKLR_ofFn_dot i a),
    fun i a => (halfKLR_cross _ _ _ _).trans (layerKLR_ofFn_cross i a),
    fun i j => homKLR_injective i.coe_ofFn j.coe_ofFn,
    fun i j r => by
      obtain ⟨η, hη⟩ := exists_homKLR_eq (Q := Q) i.coe_ofFn j.coe_ofFn r
      exact ⟨η, hη.trans (by rw [wordIdem_ofFn, wordIdem_ofFn])⟩⟩

/-- The endomorphisms of `E_s^n` are the ring `KLRAlgebra Q (n s)`, the nil Hecke ring of `n`
strands (for `ν = n s` there is one sequence and `1_i = 1`): the comparison is a linear
bijection which sends the identity to `1`, a composite `η ; θ` to the product `Φ(θ) Φ(η)`, and
`b_n` to the flip `ψ(e_{s,n})` of the idempotent `e_{s,n} = x_1^{n-1} ⋯ x_{n-1} τ_{w_0}` of
Khovanov and Lauda: the flip appears because the comparison reverses the order of the
factors. -/
theorem exists_linearEquiv_end_power (s : I) (n : ℕ) :
    ∃ e : (power k Q s n ⟶ power k Q s n) ≃ₗ[k] KLRAlgebra Q (n • ({s} : Multiset I)),
      e (𝟙 _) = 1 ∧ (∀ η θ : power k Q s n ⟶ power k Q s n, e (η ≫ θ) = e θ * e η) ∧
        e (divIdem k Q s n) = KLRAlgebra.psi Q _ (KLRAlgebra.nilIdem Q s n) :=
  exists_linearEquiv_end_replicate Q s n

/-- The word of `E_s^n` has `n` letters `s`. -/
theorem power_val (s : I) (n : ℕ) : (power k Q s n).1 = List.replicate n s := rfl

/-- `E_s^0` is the unit object. -/
theorem power_zero (s : I) : power k Q s 0 = 𝟙 (obj k Q) := rfl

/-- `E_s^1` is `E_s`. -/
theorem power_one (s : I) : power k Q s 1 = E k Q s := rfl

/-- `E_s^(n + 1)` is the product of `E_s` and `E_s^n`. -/
theorem power_succ (s : I) (n : ℕ) : power k Q s (n + 1) = power k Q s n ≫ E k Q s := rfl

/-- On no strand, `b_0` is the identity. -/
theorem divIdem_zero (s : I) : divIdem k Q s 0 = 𝟙 _ := halfDivCell_zero s

/-- On one strand, `b_1` is the identity. -/
theorem divIdem_one (s : I) : divIdem k Q s 1 = 𝟙 _ := halfDivCell_one s

/-- On two strands, `b_2 = x₁ ; τ`: the dot on the first strand followed by the crossing. -/
theorem divIdem_two (s : I) :
    divIdem k Q s 2 = (E k Q s ◁ dot k Q s) ≫ cross k Q s s := halfDivCell_two s

/-- The endomorphism `b_n` of `E_s^n` is an idempotent. -/
theorem divIdem_comp_self (s : I) (n : ℕ) :
    divIdem k Q s n ≫ divIdem k Q s n = divIdem k Q s n :=
  halfDivCell_comp_self (Q := Q) (fun _ _ => subset_rfl) s n

/-- The object `E_s^3` is the sum of six copies of the image of `b_3`: there are 2-morphisms
`η_i` and `θ_i` of `E_s^3`, for six indices `i`, with `θ_i ; η_i = b_3`, `θ_i ; η_j = 0` for
`i ≠ j` and `∑ η_i ; θ_i = 1`; the case `n = 3` of `E_s^n ≃ n! · E_s^{(n)}`. -/
theorem exists_divIdem_three_factor (s : I) :
    ∃ η θ : Fin 6 → (power k Q s 3 ⟶ power k Q s 3),
      (∀ i j, θ i ≫ η j = if i = j then divIdem k Q s 3 else 0) ∧ ∑ i, η i ≫ θ i = 𝟙 _ :=
  ⟨threeProj k Q s, threeIncl k Q s, threeIncl_comp_threeProj k Q s,
    sum_threeProj_comp_threeIncl k Q s⟩

/-- The Serre relation for `a_st = -1` in `B`. Let `a` be a matrix of integers and `Q` a matrix
of polynomials of the kind attached to it: `Q_ts(u, v) = Q_st(v, u)` and, for `s ≠ t`, the
monomials of `Q_st` are `u^(-a_st)`, with an invertible coefficient, `v^(-a_ts)` and monomials
`u^r v^p` with `r < -a_st` and `p < -a_ts`. If `s ≠ t` and `a_st = -1`, then `E_s E_t E_s` is
the sum of the image `E_t E_s^{(2)}` of `b_2` on the last two strands of `E_t E_s E_s` and of
the image `E_s^{(2)} E_t` of `b_2` on the first two strands of `E_s E_s E_t`: there are
2-morphisms `η₁`, `θ₁` between `E_s E_t E_s` and `E_t E_s E_s` and `η₂`, `θ₂` between
`E_s E_t E_s` and `E_s E_s E_t` with `θ₁ ; η₁ = b_2`, `θ₂ ; η₂ = b_2`, `θ₁ ; η₂ = 0`,
`θ₂ ; η₁ = 0` and `η₁ ; θ₁ + η₂ ; θ₂ = 1`. -/
theorem exists_serre_factor (a : Matrix I I ℤ)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hQu : ∀ s t, s ≠ t →
      IsUnit (MvPolynomial.coeff (Finsupp.single 0 (-a s t).toNat) (Q s t)))
    (hQm : ∀ s t, s ≠ t → ∀ m ∈ (Q s t).support,
      m = Finsupp.single 0 (-a s t).toNat ∨ m = Finsupp.single 1 (-a t s).toNat ∨
        (m 0 < (-a s t).toNat ∧ m 1 < (-a t s).toNat))
    {s t : I} (hst : s ≠ t) (h1 : a s t = -1) :
    ∃ (η₁ : word k Q [s, t, s] ⟶ word k Q [t, s, s])
      (θ₁ : word k Q [t, s, s] ⟶ word k Q [s, t, s])
      (η₂ : word k Q [s, t, s] ⟶ word k Q [s, s, t])
      (θ₂ : word k Q [s, s, t] ⟶ word k Q [s, t, s]),
      θ₁ ≫ η₁ = divIdem k Q s 2 ▷ E k Q t ∧ θ₂ ≫ η₂ = E k Q t ◁ divIdem k Q s 2 ∧
        θ₁ ≫ η₂ = 0 ∧ θ₂ ≫ η₁ = 0 ∧ η₁ ≫ θ₁ + η₂ ≫ θ₂ = 𝟙 _ := by
  have e : (-a s t).toNat = 1 := by rw [h1]; rfl
  have hu := hQu s t hst
  have hm := forall_support_of_lt_one (by simpa only [e] using hQm s t hst)
  rw [e] at hu
  obtain ⟨r, hr⟩ := hu.exists_left_inv
  have h1 := tssInclSts_comp_stsProjTss k Q hst hm (hQs s t) r
  have h2 := sstInclSts_comp_stsProjSst k Q hst hm r
  have h3 := stsProj_comp_incl_add k Q hst hm r
  rw [hr, one_smul] at h1 h2 h3
  exact ⟨stsProjTss k Q s t, tssInclSts k Q s t r, stsProjSst k Q s t, sstInclSts k Q s t r,
    h1.trans (divIdem_two_whiskerRight k Q s t).symm,
    h2.trans (whiskerLeft_divIdem_two k Q s t).symm, tssInclSts_comp_stsProjSst k Q hst r,
    sstInclSts_comp_stsProjTss k Q hst r, h3⟩

/-- For one colour over `ℚ`, `b_2` is not `x₂ ; τ`, the dot on the second strand followed by
the crossing: the staircase of dots starts on the first strand. -/
theorem divIdem_two_ne :
    divIdem ℚ (fun _ _ : Unit => 0) () 2 ≠
      (dot ℚ (fun _ _ : Unit => 0) () ▷ E ℚ (fun _ _ : Unit => 0) ()) ≫
        cross ℚ (fun _ _ : Unit => 0) () () :=
  halfDivCell_two_ne two_ne_zero _

/-- For one colour over `ℚ`, `b_2` is not `τ ; x₁`, the crossing followed by the dot on the
first strand: in `b_2` the dots come first. -/
theorem divIdem_two_ne_cross_comp_dot :
    divIdem ℚ (fun _ _ : Unit => 0) () 2 ≠
      cross ℚ (fun _ _ : Unit => 0) () () ≫
        (E ℚ (fun _ _ : Unit => 0) () ◁ dot ℚ (fun _ _ : Unit => 0) ()) :=
  halfDivCell_two_ne_cross_comp_dot _

/-- For one colour over `ℚ`, `b_2` is not the dot on the first strand alone: the crossing of
the two strands follows the dots. -/
theorem divIdem_two_ne_dot :
    divIdem ℚ (fun _ _ : Unit => 0) () 2 ≠
      E ℚ (fun _ _ : Unit => 0) () ◁ dot ℚ (fun _ _ : Unit => 0) () :=
  halfDivCell_two_ne_dot _

/-- For one colour over `ℚ`, the idempotent `b_2` is not the identity of `E E`. -/
theorem divIdem_two_ne_id : divIdem ℚ (fun _ _ : Unit => 0) () 2 ≠ 𝟙 _ :=
  halfDivCell_two_ne_id _

/-- Over `ℚ`, the idempotent `b_n` is not zero for any `n`, any colour and any matrix `Q`: in
the polynomial representation of the nil Hecke ring it takes the staircase monomial to itself.
A crossing of the `n` strands along a word that is not reduced would vanish. -/
theorem divIdem_ne_zero {I : Type u} (Q : I → I → MvPolynomial (Fin 2) ℚ) (s : I) (n : ℕ) :
    divIdem ℚ Q s n ≠ 0 :=
  halfDivCell_ne_zero Q s n

/-- On two strands of one colour, the element `x₂ ; τ`, which is `b_2` with the strands counted
from the right, squares to its negative: it is an idempotent only up to the sign `-1`. -/
theorem dot_cross_comp_self (s : I) :
    ((dot k Q s ▷ E k Q s) ≫ cross k Q s s) ≫ ((dot k Q s ▷ E k Q s) ≫ cross k Q s s) =
      -((dot k Q s ▷ E k Q s) ≫ cross k Q s s) := by
  have e : cross k Q s s ≫ (dot k Q s ▷ E k Q s) =
      (E k Q s ◁ dot k Q s) ≫ cross k Q s s - 𝟙 _ := by
    rw [← dot_cross_sub k Q s]; abel
  calc ((dot k Q s ▷ E k Q s) ≫ cross k Q s s) ≫ ((dot k Q s ▷ E k Q s) ≫ cross k Q s s)
      = (dot k Q s ▷ E k Q s) ≫ (cross k Q s s ≫ (dot k Q s ▷ E k Q s)) ≫ cross k Q s s := by
        simp only [Category.assoc]
    _ = -((dot k Q s ▷ E k Q s) ≫ cross k Q s s) := by
        rw [e]
        simp only [Preadditive.sub_comp, Preadditive.comp_neg, Category.assoc,
          cross_comp_cross_self k Q s, Category.id_comp, Limits.comp_zero, zero_sub]

/-- On two strands, `b_2` and the element `x₂ ; τ` with the strands counted from the right
absorb each other up to the sign `-1`: `b_2 ; (x₂ ; τ) = -b_2` and `(x₂ ; τ) ; b_2 = x₂ ; τ`. -/
theorem divIdem_two_comp_dot_cross (s : I) :
    divIdem k Q s 2 ≫ ((dot k Q s ▷ E k Q s) ≫ cross k Q s s) = -divIdem k Q s 2 ∧
      ((dot k Q s ▷ E k Q s) ≫ cross k Q s s) ≫ divIdem k Q s 2 =
        (dot k Q s ▷ E k Q s) ≫ cross k Q s s := by
  have e : cross k Q s s ≫ (dot k Q s ▷ E k Q s) =
      (E k Q s ◁ dot k Q s) ≫ cross k Q s s - 𝟙 _ := by
    rw [← dot_cross_sub k Q s]; abel
  have e' : cross k Q s s ≫ (E k Q s ◁ dot k Q s) =
      (dot k Q s ▷ E k Q s) ≫ cross k Q s s + 𝟙 _ := by
    have h' := dot_cross_sub' k Q s
    rw [sub_eq_iff_eq_add] at h'
    rw [h']; abel
  rw [divIdem_two]
  constructor
  · calc ((E k Q s ◁ dot k Q s) ≫ cross k Q s s) ≫ ((dot k Q s ▷ E k Q s) ≫ cross k Q s s)
        = (E k Q s ◁ dot k Q s) ≫ (cross k Q s s ≫ (dot k Q s ▷ E k Q s)) ≫ cross k Q s s := by
          simp only [Category.assoc]
      _ = -((E k Q s ◁ dot k Q s) ≫ cross k Q s s) := by
          rw [e]
          simp only [Preadditive.sub_comp, Preadditive.comp_neg, Category.assoc,
            cross_comp_cross_self k Q s, Category.id_comp, Limits.comp_zero, zero_sub]
  · calc ((dot k Q s ▷ E k Q s) ≫ cross k Q s s) ≫ ((E k Q s ◁ dot k Q s) ≫ cross k Q s s)
        = (dot k Q s ▷ E k Q s) ≫ (cross k Q s s ≫ (E k Q s ◁ dot k Q s)) ≫ cross k Q s s := by
          simp only [Category.assoc]
      _ = (dot k Q s ▷ E k Q s) ≫ cross k Q s s := by
          rw [e']
          simp only [Preadditive.add_comp, Category.assoc, cross_comp_cross_self k Q s,
            Category.id_comp, Limits.comp_zero, zero_add]

/-- For one colour over `ℚ`, the element `x₂ ; τ`, which is `b_2` with the strands counted from
the right, is not an idempotent, whereas `b_2` is one. -/
theorem dot_cross_comp_self_ne :
    ((dot ℚ (fun _ _ : Unit => 0) () ▷ E ℚ (fun _ _ : Unit => 0) ()) ≫
        cross ℚ (fun _ _ : Unit => 0) () ()) ≫
      ((dot ℚ (fun _ _ : Unit => 0) () ▷ E ℚ (fun _ _ : Unit => 0) ()) ≫
        cross ℚ (fun _ _ : Unit => 0) () ()) ≠
      (dot ℚ (fun _ _ : Unit => 0) () ▷ E ℚ (fun _ _ : Unit => 0) ()) ≫
        cross ℚ (fun _ _ : Unit => 0) () () := by
  intro h
  rw [dot_cross_comp_self] at h
  have h0 : (dot ℚ (fun _ _ : Unit => 0) () ▷ E ℚ (fun _ _ : Unit => 0) ()) ≫
      cross ℚ (fun _ _ : Unit => 0) () () = 0 := by
    have h2 : (2 : ℚ) • ((dot ℚ (fun _ _ : Unit => 0) () ▷ E ℚ (fun _ _ : Unit => 0) ()) ≫
        cross ℚ (fun _ _ : Unit => 0) () ()) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h3 : divIdem ℚ (fun _ _ : Unit => 0) () 2 ≫
      ((dot ℚ (fun _ _ : Unit => 0) () ▷ E ℚ (fun _ _ : Unit => 0) ()) ≫
        cross ℚ (fun _ _ : Unit => 0) () ()) = 0 :=
    (congrArg (fun x => divIdem ℚ (fun _ _ : Unit => 0) () 2 ≫ x) h0).trans Limits.comp_zero
  exact divIdem_ne_zero (fun _ _ : Unit => 0) () 2 (neg_eq_zero.mp
    ((divIdem_two_comp_dot_cross ℚ (fun _ _ : Unit => 0) ()).1.symm.trans h3))

/-- For one colour over `ℚ`, the identity of `E E` is not zero. -/
theorem id_E_comp_E_ne_zero :
    𝟙 (E ℚ (fun _ _ : Unit => 0) () ≫ E ℚ (fun _ _ : Unit => 0) ()) ≠ 0 :=
  halfId_two_ne_zero _

/-- For the graph with two vertices joined by an edge, over `ℚ`, the identity of `E_0 E_1` is
not zero. -/
theorem id_E_comp_E_ne_zero_of_adj :
    𝟙 (E ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 1 ≫
      E ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0) ≠ 0 :=
  halfId_zero_one_ne_zero _ (by simp [KLRAlgebra.graphDatum])

/-- For the graph with two vertices joined by an edge, over a nontrivial ring, the identity of
`E_0 E_1 E_0` is not zero. -/
theorem id_E_comp_E_comp_E_ne_zero_of_adj [Nontrivial k] :
    𝟙 (E k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0 ≫
      E k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 1 ≫
        E k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0) ≠ 0 :=
  halfId_edge_ne_zero k

/-- For the graph with two vertices joined by an edge, over a nontrivial ring, the two ways of
crossing the three strands of `E_0 E_1 E_0` are different. -/
theorem cross_braid_ne_of_adj [Nontrivial k] :
    E k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0 ◁
        cross k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0 1 ≫ (α_ _ _ _).inv ≫
        cross k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0 0 ▷
          E k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 1 ≫ (α_ _ _ _).hom ≫
        E k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0 ◁
          cross k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 1 0 ≠
      (α_ _ _ _).inv ≫ cross k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 1 0 ▷
          E k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0 ≫ (α_ _ _ _).hom ≫
        E k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 1 ◁
          cross k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0 0 ≫ (α_ _ _ _).inv ≫
        cross k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0 1 ▷
          E k (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0 ≫ (α_ _ _ _).hom := by
  intro h
  have h1 := cross_braid_sub_of_adj k (⊤ : SimpleGraph (Fin 2)) (s := 0) (t := 1)
    ((SimpleGraph.top_adj _ _).2 (by decide))
  rw [h, sub_self] at h1
  exact id_E_comp_E_comp_E_ne_zero_of_adj k h1.symm

/-- For the graph with two vertices joined by an edge, over `ℚ`, a dot on the first strand of
`E_0 E_1 E_0` is not a dot on its third strand. This fixes the sign of the correction term of
the braid relation against the relation `x₁ ; τ_ss - τ_ss ; x₂ = 1`: sliding a dot through the
two ways of crossing the three strands gives `(x₁ - x₃) ; (c₁ - c₂) = x₁ - x₃` for the two
crossings `c₁`, `c₂`, so with `c₁ - c₂ = -1` in place of `1` the two dots would be equal. -/
theorem dot_first_ne_dot_third_of_adj :
    dot ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0 ▷
        (E ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 1 ≫
          E ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0) ≠
      E ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0 ◁
        (E ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 1 ◁
          dot ℚ (KLRAlgebra.graphDatum (⊤ : SimpleGraph (Fin 2))) 0) :=
  halfDot_edge_ne ℚ two_ne_zero

/-- For one colour over `ℚ`, the crossing of two strands is not zero. -/
theorem cross_ne_zero : cross ℚ (fun _ _ : Unit => 0) () () ≠ 0 :=
  halfCrossCell_ne_zero _

/-- For one colour over `ℚ`, the dot is not zero. -/
theorem dot_ne_zero : dot ℚ (fun _ _ : Unit => 0) () ≠ 0 :=
  halfDotCell_ne_zero _

end KacMoody.B
