/-
Tests for the idempotented algebra `K₀` of a graded bicategory.
-/
import Canon.Bicategory.DecategorificationAlgebra
import Canon.Bicategory.GradedDecategorification.Sanity
import Canon.KacMoody.DiagramDegree
import Canon.KacMoody.DividedPower.Sanity
import Canon.Lemmas.Bicategory.IndecomposableClasses
import Canon.Lemmas.Bicategory.PresentedFreeClasses
import Canon.Lemmas.QuantumGroup.IdempotentedAlgebra
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Tests for the idempotented algebra `K₀` of a graded bicategory

The product `x * y` of the ring `K₀` is the first component of
`SplitGrothendieck.Total.idempotentedAlgebra B`, the idempotent `[1_a]`, written
`SplitGrothendieck.Total.idempotentedAlgebra.idem B a`, is the value at `a` of its second
component, and `SplitGrothendieck.Total.idempotentedAlgebra.IsIndecomposableBasis B S` says that
the set `S` belongs to its third component, the collection of the sets `[Ḃ]`.  For `x` in a
summand `K₀(a, b)` the element of the algebra that it gives is written
`SplitGrothendieck.Total.ofHom B a b x`.

* On two summands the product is the composition of the split Grothendieck category of the
  shifted 1-morphisms when the middle objects agree and zero otherwise; classes of composable
  1-morphisms multiply to the class of the composite, with the shifts added; the product is
  bilinear over the Laurent polynomials and `T` acts by the grading shift.
* The idempotents are pairwise orthogonal; `[1_c] x` and `x [1_c]` are `x` or `0` according to
  the target and the source of `x`; `[1_b] x [1_a]` is the component of `x` in `K₀(a, b)`, and
  the summands embed.
* With a single object the algebra has a unit; with infinitely many objects whose identity
  1-morphisms have nonzero classes it has neither a left nor a right unit.
* The sets `[Ḃ]`: every graded bicategory has one; its elements are classes of indecomposable
  1-morphisms, each in one summand; two of its elements that differ by a power of `T` are
  equal; two sets `[Ḃ]` differ by powers of `T`, and multiplying the elements of one by powers
  of `T` gives one again; sets of representatives of the indecomposable 1-morphisms up to
  isomorphism and shift, as in the source, give one when the classes tell the indecomposables
  apart.
* The one-object bicategory of the polynomial ring `ℤ[X]`: the Laurent polynomials act
  faithfully on `[1]`, which is a unit; the classes `T ^ t [1]` are classes of indecomposables,
  and every set `[Ḃ]` contains exactly one of them; the set of all classes of indecomposables
  is not a set `[Ḃ]`, nor is the empty set.
* The one-object bicategory of the zero ring: the empty set is the only set `[Ḃ]`.
* The 2-category `U` of Khovanov and Lauda: the classes of divided-power 1-morphisms multiply
  as in the idempotented quantum group, `[E_w 1_μ] [E_{w'} 1_λ] = [E_{w w'} 1_λ]`, and
  `[E_i 1_{λ + α_i}] [E_i 1_λ] = (T ^ d_i + T ^ (-d_i)) [E_i^{(2)} 1_λ]`; for `sl₂` the element
  `E 1_{-1}` is not zero, the algebra is not commutative, and
  `(E 1_{-1}) (F 1_1) = (F 1_3) (E 1_1) + 1_1`.
* The free 2-category `Ũ` of Khovanov–Lauda diagrams with infinitely many weights: the algebra
  has no unit.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory KTheory Idempotents Limits

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

namespace SplitGrothendieck

namespace Total

open idempotentedAlgebra

section General

variable (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  [DecidableEq B]

theorem ofHom_apply_same (a b : B)
    (x : (mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk b)) :
    (ofHom B a b x) (a, b) = x :=
  DirectSum.of_eq_same (β := fun p : B × B =>
    (mk (Shifted.mk p.1) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk p.2)) (a, b) x

theorem ofHom_apply_of_ne (a b a' b' : B) (hne : ((a, b) : B × B) ≠ (a', b'))
    (x : (mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk b)) :
    (ofHom B a b x) (a', b') = 0 :=
  DirectSum.of_eq_of_ne (β := fun p : B × B =>
    (mk (Shifted.mk p.1) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk p.2)) (a, b) (a', b')
    x hne.symm

/-- The first component of the idempotented algebra is the product of the ring `K₀`. -/
theorem idempotentedAlgebra_fst_apply (x y : Total B) : (idempotentedAlgebra B).1 x y = x * y :=
  rfl

/-- The second component of the idempotented algebra is the family of the idempotents
`[1_a]`. -/
theorem idempotentedAlgebra_snd_apply (a : B) : (idempotentedAlgebra B).2.1 a = idem B a :=
  rfl

/-- The idempotent `[1_a]` is the identity of `a` in the split Grothendieck category, as an
element of the summand `K₀(a, a)`. -/
theorem idem_eq_ofHom_id (a : B) :
    idem B a = ofHom B a a (𝟙 (mk (Shifted.mk a) : SplitGrothendieck (Shifted B))) :=
  rfl

/-- The idempotent `[1_a]` is the class `[1_a{0}, 1]` of the identity 1-morphism of `a` with no
grading shift and the identity idempotent. -/
theorem idem_eq_ofHom_classOfShiftedIdem (a : B) :
    idem B a = ofHom B a a (classOfShiftedIdem (𝟙 a) 0 (𝟙 _) (Category.id_comp _)
      (Grading.id_mem _)) := by
  rw [idem_eq_ofHom_id, classOfShiftedIdem_one]

/-- On two summands with matching middle object the product of `K₀` is the composition of the
split Grothendieck category of the shifted 1-morphisms: for `x` in `K₀(b, c)` and `y` in
`K₀(a, b)` it is the composite of `y` followed by `x`, in `K₀(a, c)`. -/
theorem ofHom_mul_ofHom (a b c : B)
    (x : (mk (Shifted.mk b) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk c))
    (y : (mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk b)) :
    ofHom B b c x * ofHom B a b y = ofHom B a c (y ≫ x) :=
  QuantumGroup.HomSum.mul_of_of_same (LaurentPolynomial ℤ) (comp B) a b c x y

/-- The product of elements of two summands whose middle objects differ is zero: `x y = 0` for
`x` in `K₀(b, c)` and `y` in `K₀(a, b')` with `b' ≠ b`. -/
theorem ofHom_mul_ofHom_of_ne (a b b' c : B) (hb : b' ≠ b)
    (x : (mk (Shifted.mk b) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk c))
    (y : (mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk b')) :
    ofHom B b c x * ofHom B a b' y = 0 :=
  QuantumGroup.HomSum.mul_of_of_ne (LaurentPolynomial ℤ) (comp B) a b b' c hb x y

/-- The product of the classes of two composable 1-morphisms with grading shifts and
idempotents of degree zero is the class of the composite 1-morphism, with the shifts added
and the idempotents composed horizontally: `[g{t}, e'] [f{s}, e] = [(f ≫ g){s + t}, e ∗ e']`
for `f : a ⟶ b` and `g : b ⟶ c`. -/
theorem ofHom_classOfShiftedIdem_mul {a b c : B} (f : a ⟶ b) (s : ℤ) (e : f ⟶ f)
    (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0) (g : b ⟶ c) (t : ℤ) (e' : g ⟶ g)
    (he' : e' ≫ e' = e') (hdeg' : e' ∈ Grading.deg g g 0)
    (h : (e ▷ g ≫ f ◁ e') ≫ (e ▷ g ≫ f ◁ e') = e ▷ g ≫ f ◁ e') :
    ofHom B b c (classOfShiftedIdem g t e' he' hdeg') *
        ofHom B a b (classOfShiftedIdem f s e he hdeg) =
      ofHom B a c (classOfShiftedIdem (f ≫ g) (s + t) (e ▷ g ≫ f ◁ e') h
        (Grading.mem_of_eq (add_zero 0) (Grading.comp_mem (Grading.whiskerRight_mem g hdeg)
          (Grading.whiskerLeft_mem f hdeg')))) := by
  rw [ofHom_mul_ofHom, classOfShiftedIdem_comp f s e he hdeg g t e' he' hdeg' h]

/-- The variable `T` acts on the algebra `K₀` by the grading shift: `T ^ n [f{t}, e] =
[f{t + n}, e]`; for `n = 1` this is the shift by one. -/
theorem T_smul_ofHom_classOfShiftedIdem {a b : B} (f : a ⟶ b) (t n : ℤ) (e : f ⟶ f)
    (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) •
        ofHom B a b (classOfShiftedIdem f t e he hdeg) =
      ofHom B a b (classOfShiftedIdem f (t + n) e he hdeg) := by
  rw [← map_smul, SplitGrothendieck.T_smul_classOfShiftedIdem]

/-- Laurent polynomials move out of the left factor of a product of `K₀`. -/
theorem smul_mul_eq (p : LaurentPolynomial ℤ) (x y : Total B) : (p • x) * y = p • (x * y) :=
  smul_mul_assoc p x y

/-- Laurent polynomials move out of the right factor of a product of `K₀`. -/
theorem mul_smul_eq (p : LaurentPolynomial ℤ) (x y : Total B) : x * (p • y) = p • (x * y) :=
  mul_smul_comm p x y

/-- The idempotents are pairwise orthogonal: `[1_a] [1_b]` is `[1_a]` for `a = b` and `0`
otherwise. -/
theorem idem_mul_idem (a b : B) : idem B a * idem B b = if a = b then idem B a else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, idem_eq_ofHom_id, ofHom_mul_ofHom, Category.comp_id]
  · rw [if_neg hab]
    exact ofHom_mul_ofHom_of_ne B b a b a (fun e => hab e.symm) _ _

/-- Targets: for `x` in `K₀(a, b)`, `[1_c] x` is `x` when `c = b` and `0` otherwise. -/
theorem idem_mul_ofHom (a b c : B)
    (x : (mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk b)) :
    idem B c * ofHom B a b x = if b = c then ofHom B a b x else 0 := by
  by_cases hbc : b = c
  · subst hbc
    rw [if_pos rfl, idem_eq_ofHom_id, ofHom_mul_ofHom, Category.comp_id]
  · rw [if_neg hbc]
    exact ofHom_mul_ofHom_of_ne B a c b c hbc _ _

/-- See more: for `x` in `K₀(a, b)`, `x [1_c]` is `x` when `c = a` and `0` otherwise. -/
theorem ofHom_mul_idem (a b c : B)
    (x : (mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk b)) :
    ofHom B a b x * idem B c = if a = c then ofHom B a b x else 0 := by
  by_cases hac : a = c
  · subst hac
    rw [if_pos rfl, idem_eq_ofHom_id, ofHom_mul_ofHom, Category.id_comp]
  · rw [if_neg hac]
    exact ofHom_mul_ofHom_of_ne B c a c b (fun e => hac e.symm) _ _

/-- Multiplication by the shifted idempotent `T ^ n [1_b]`, the class of the identity 1-morphism
of `b` with the grading shift `n`, shifts the grading: `(T ^ n [1_b]) [f{t}, e] =
[f{t + n}, e]` for `f : a ⟶ b`. -/
theorem T_smul_idem_mul_ofHom_classOfShiftedIdem {a b : B} (f : a ⟶ b) (t n : ℤ) (e : f ⟶ f)
    (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0) :
    ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • idem B b) *
        ofHom B a b (classOfShiftedIdem f t e he hdeg) =
      ofHom B a b (classOfShiftedIdem f (t + n) e he hdeg) := by
  rw [smul_mul_assoc, idem_mul_ofHom, if_pos rfl, T_smul_ofHom_classOfShiftedIdem]

/-- The Laurent multiples of an idempotent `[1_a]` multiply as Laurent polynomials:
`(p [1_a]) (q [1_a]) = (p q) [1_a]`. -/
theorem smul_idem_mul_smul_idem (a : B) (p q : LaurentPolynomial ℤ) :
    (p • idem B a) * (q • idem B a) = (p * q) • idem B a := by
  rw [smul_mul_assoc, mul_smul_comm, idem_mul_idem, if_pos rfl, smul_smul]

/-- The summands embed into the algebra. -/
theorem ofHom_injective (a b : B) : Function.Injective (ofHom B a b) :=
  DirectSum.of_injective (β := fun p : B × B =>
    (mk (Shifted.mk p.1) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk p.2)) (a, b)

/-- The summand `K₀(a, b)` inside the algebra: for every `x` of `K₀`, the element
`[1_b] x [1_a]` is the component of `x` in the summand `K₀(a, b)`. -/
theorem idem_mul_mul_idem (x : Total B) (a b : B) :
    idem B b * (x * idem B a) = ofHom B a b (x (a, b)) := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, mul_zero, DirectSum.zero_apply, map_zero]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy, DirectSum.add_apply, map_add]
  | of p z =>
    obtain ⟨a', b'⟩ := p
    have hz : DirectSum.of (fun p : B × B =>
        (mk (Shifted.mk p.1) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk p.2)) (a', b') z =
        ofHom B a' b' z := rfl
    rw [hz, ofHom_mul_idem]
    by_cases ha : a' = a
    · subst ha
      rw [if_pos rfl, idem_mul_ofHom]
      by_cases hb : b' = b
      · subst hb
        rw [if_pos rfl, ofHom_apply_same]
      · rw [if_neg hb, ofHom_apply_of_ne B a' b' a' b (fun e => hb (Prod.ext_iff.1 e).2),
          map_zero]
    · rw [if_neg ha, mul_zero, ofHom_apply_of_ne B a' b' a b
        (fun e => ha (Prod.ext_iff.1 e).1), map_zero]

/-- With a single object the algebra `K₀` has a unit, the class of the identity 1-morphism:
it is then the ring of endomorphisms of the object in the split Grothendieck category. -/
theorem idem_mul_and_mul_idem_of_unique [Unique B] (x : Total B) :
    idem B default * x = x ∧ x * idem B default = x := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨mul_zero _, zero_mul _⟩
  | add x y hx hy => exact ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
  | of p z =>
    obtain ⟨a, b⟩ := p
    have hz : DirectSum.of (fun p : B × B =>
        (mk (Shifted.mk p.1) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk p.2)) (a, b) z =
        ofHom B a b z := rfl
    rw [hz, idem_mul_ofHom, ofHom_mul_idem, if_pos (Subsingleton.elim _ _),
      if_pos (Subsingleton.elim _ _)]
    exact ⟨rfl, rfl⟩

/-- `K₀` has no unit when there are infinitely many objects whose identity 1-morphisms have
nonzero classes: no element `e` of the algebra satisfies `e x = x` for all `x`.  (A finite sum
of elements of summands misses some idempotent `[1_a]`.) -/
theorem not_exists_left_unit [Infinite B]
    (h1 : ∀ a : B, 𝟙 (mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ≠ 0) :
    ¬ ∃ e : Total B, ∀ x : Total B, e * x = x := by
  rintro ⟨e, he⟩
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ((DFinsupp.support e).image fun p : B × B => p.1)
  have h0 : e (a, a) = 0 := by
    by_contra hne
    exact ha (Finset.mem_image.2 ⟨(a, a), DFinsupp.mem_support_iff.2 hne, rfl⟩)
  have h2 := congrArg (fun x : Total B => x (a, a)) (he (idem B a))
  have h3 : (e * idem B a) (a, a) = comp B a a a (e (a, a)) (𝟙 _) :=
    QuantumGroup.HomSum.mul_of_apply (LaurentPolynomial ℤ) (comp B) e a a (𝟙 _)
  simp only at h2
  rw [h3, h0, map_zero, LinearMap.zero_apply, idem_eq_ofHom_id, ofHom_apply_same] at h2
  exact h1 a h2.symm

/-- Under the same assumption `K₀` has no right unit either. -/
theorem not_exists_right_unit [Infinite B]
    (h1 : ∀ a : B, 𝟙 (mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ≠ 0) :
    ¬ ∃ e : Total B, ∀ x : Total B, x * e = x := by
  rintro ⟨e, he⟩
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ((DFinsupp.support e).image fun p : B × B => p.1)
  have h0 : e (a, a) = 0 := by
    by_contra hne
    exact ha (Finset.mem_image.2 ⟨(a, a), DFinsupp.mem_support_iff.2 hne, rfl⟩)
  have h2 := congrArg (fun x : Total B => x (a, a)) (he (idem B a))
  have h3 : (idem B a * e) (a, a) = comp B a a a (𝟙 _) (e (a, a)) :=
    QuantumGroup.HomSum.of_mul_apply (LaurentPolynomial ℤ) (comp B) e a a (𝟙 _)
  simp only at h2
  rw [h3, h0, map_zero, idem_eq_ofHom_id, ofHom_apply_same] at h2
  exact h1 a h2.symm

end General

section Basis

variable (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  [DecidableEq B]

/-- The third component of the idempotented algebra is the collection of the sets `[Ḃ]`. -/
theorem idempotentedAlgebra_snd_snd (S : Set (Total B)) :
    S ∈ (idempotentedAlgebra B).2.2 ↔ IsIndecomposableBasis B S :=
  Iff.rfl

variable {B}

/-- Every element of a set `[Ḃ]` is the class of an indecomposable 1-morphism from some object
`a` to some object `b`, so it lies in the summand `K₀(a, b)`: it is fixed by `[1_b]` on the
left and by `[1_a]` on the right. -/
theorem idempotentedAlgebra.IsIndecomposableBasis.exists_indecomposable {S : Set (Total B)}
    (hS : IsIndecomposableBasis B S) {s : Total B} (hs : s ∈ S) :
    ∃ (a b : B) (P : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))),
      Indecomposable P ∧ s = ofHom B a b (SplitK0.of P) ∧ idem B b * s = s ∧
        s * idem B a = s := by
  obtain ⟨a, b, P, hP, rfl⟩ := hS.1 hs
  exact ⟨a, b, P, hP, rfl, by rw [idem_mul_ofHom, if_pos rfl], by rw [ofHom_mul_idem, if_pos rfl]⟩

/-- A set `[Ḃ]` holds one class from each orbit: two of its elements that differ by a power of
`T` are equal. -/
theorem idempotentedAlgebra.IsIndecomposableBasis.eq_of_smul_eq {S : Set (Total B)}
    (hS : IsIndecomposableBasis B S) {s s' : Total B} (hs : s ∈ S) (hs' : s' ∈ S) {t : ℤ}
    (h : (LaurentPolynomial.T t : LaurentPolynomial ℤ) • s = s') : s = s' :=
  (hS.2 s' (hS.1 hs')).unique ⟨hs, t, h⟩ ⟨hs', 0, by rw [LaurentPolynomial.T_zero, one_smul]⟩

/-- The sets `[Ḃ]` are determined up to powers of `T`: if `S` and `S'` are two of them, every
element of `S` is a power of `T` times exactly one element of `S'`. -/
theorem idempotentedAlgebra.IsIndecomposableBasis.existsUnique_smul_eq {S S' : Set (Total B)}
    (hS : IsIndecomposableBasis B S) (hS' : IsIndecomposableBasis B S') {s : Total B}
    (hs : s ∈ S) :
    ∃! s', s' ∈ S' ∧ ∃ t : ℤ, (LaurentPolynomial.T t : LaurentPolynomial ℤ) • s' = s :=
  hS'.2 s (hS.1 hs)

variable (B)

/-- Every graded bicategory has a set `[Ḃ]`: choose one class in each orbit of classes of
indecomposable 1-morphisms under the powers of `T`. -/
theorem exists_isIndecomposableBasis : ∃ S : Set (Total B), IsIndecomposableBasis B S := by
  classical
  let r : Setoid (indecomposableClasses B) :=
    { r := fun c c' => ∃ t : ℤ, (LaurentPolynomial.T t : LaurentPolynomial ℤ) • c.1 = c'.1
      iseqv :=
        { refl := fun c => ⟨0, by rw [LaurentPolynomial.T_zero, one_smul]⟩
          symm := fun {c c'} ⟨t, h⟩ => ⟨-t, by
            rw [← h, smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel,
              LaurentPolynomial.T_zero, one_smul]⟩
          trans := fun {c c' c''} ⟨t, h⟩ ⟨t', h'⟩ => ⟨t' + t, by
            rw [← h', ← h, smul_smul, ← LaurentPolynomial.T_add]⟩ } }
  refine ⟨Set.range fun q : _root_.Quotient r => (_root_.Quotient.out q).1, ?_, fun c hc => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact (_root_.Quotient.out q).2
  · refine ⟨(_root_.Quotient.out (_root_.Quotient.mk r ⟨c, hc⟩)).1, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
    · exact _root_.Quotient.exact (_root_.Quotient.out_eq (_root_.Quotient.mk r ⟨c, hc⟩))
    · rintro _ ⟨⟨q, rfl⟩, t, ht⟩
      have hq : q = _root_.Quotient.mk r ⟨c, hc⟩ := by
        rw [← _root_.Quotient.out_eq q]
        exact _root_.Quotient.sound ⟨t, ht⟩
      rw [hq]

variable {B} in
/-- The sets `[Ḃ]` are determined only up to powers of `T`: multiplying each element of a set
`[Ḃ]` by a power of `T`, chosen for each element, gives a set `[Ḃ]` again. -/
theorem idempotentedAlgebra.IsIndecomposableBasis.image_smul {S : Set (Total B)}
    (hS : IsIndecomposableBasis B S) (n : Total B → ℤ) :
    IsIndecomposableBasis B
      ((fun s => (LaurentPolynomial.T (n s) : LaurentPolynomial ℤ) • s) '' S) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact T_smul_mem_indecomposableClasses B (hS.1 hs) (n s)
  · obtain ⟨s, ⟨hs, t, ht⟩, huniq⟩ := hS.2 c hc
    refine ⟨_, ⟨⟨s, hs, rfl⟩, t - n s, ?_⟩, ?_⟩
    · rw [smul_smul, ← LaurentPolynomial.T_add, sub_add_cancel, ht]
    · rintro _ ⟨⟨s', hs', rfl⟩, t', ht'⟩
      rw [smul_smul, ← LaurentPolynomial.T_add] at ht'
      rw [huniq s' ⟨hs', _, ht'⟩]

/-- The form of the source.  Let `Ḃ(a, b)` be sets of indecomposable completed 1-morphisms such
that every indecomposable one is isomorphic to a grading shift of exactly one member.  If the
classes of indecomposable 1-morphisms are not zero and tell them apart up to isomorphism and
shift, as they do when these classes are linearly independent, then the set `[Ḃ]` of the classes
of the members is one of the sets of the third component. -/
theorem isIndecomposableBasis_of_representatives
    (D : ∀ a b : B, Set (Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))))
    (hD : ∀ a b, ∀ Q ∈ D a b, Indecomposable Q)
    (hrep : ∀ (a b : B) (P : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))),
      Indecomposable P → ∃! Q, Q ∈ D a b ∧
        ∃ t : ℤ, Nonempty (P ≅ karComp (Shifted.karIdShift (Shifted.mk a) t) Q))
    (hne : ∀ (a b : B) (P : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))),
      Indecomposable P → ofHom B a b (SplitK0.of P) ≠ 0)
    (hsep : ∀ (a b : B) (P Q : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)))
      (t : ℤ), Indecomposable P → Indecomposable Q →
        (LaurentPolynomial.T t : LaurentPolynomial ℤ) • ofHom B a b (SplitK0.of Q) =
          ofHom B a b (SplitK0.of P) →
        Nonempty (P ≅ karComp (Shifted.karIdShift (Shifted.mk a) t) Q)) :
    IsIndecomposableBasis B {x | ∃ (a b : B) (Q : Karoubi
      (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))), Q ∈ D a b ∧
        x = ofHom B a b (SplitK0.of Q)} := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, b, Q, hQ, rfl⟩
    exact ⟨a, b, Q, hD a b Q hQ, rfl⟩
  · rintro _ ⟨a, b, P, hP, rfl⟩
    obtain ⟨Q, ⟨hQ, t, ⟨i⟩⟩, huniq⟩ := hrep a b P hP
    refine ⟨ofHom B a b (SplitK0.of Q), ⟨⟨a, b, Q, hQ, rfl⟩, t, ?_⟩, ?_⟩
    · rw [← of_karComp_karIdShift, SplitK0.of_iso i]
    · rintro _ ⟨⟨a', b', Q', hQ', rfl⟩, t', ht'⟩
      have hab : ((a', b') : B × B) = (a, b) := by
        by_contra hne'
        have h := congrArg (fun x : Total B => x (a, b)) ht'
        simp only at h
        rw [← map_smul, ofHom_apply_of_ne B a' b' a b hne', ofHom_apply_same] at h
        exact hne a b P hP (by rw [← h, map_zero])
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hab
      rw [huniq Q' ⟨hQ', t', hsep a' b' P Q' t' hP (hD a' b' Q' hQ') ht'⟩]

end Basis

section Poly

attribute [local instance] polyGrading

variable [DecidableEq (RingBicat (AddMonoidAlgebra ℤ ℕ))]

/-- For the one-object bicategory of the polynomial ring `ℤ[X]`, graded by the degree, the
Laurent polynomials act faithfully on the idempotent `[1]` of the algebra `K₀`: the shifts of
the identity 1-morphism by different integers have different classes, and no integer multiple
of `[1]` vanishes. -/
theorem poly_laurent_smul_idem_injective :
    Function.Injective fun p : LaurentPolynomial ℤ =>
      p • idem (RingBicat (AddMonoidAlgebra ℤ ℕ)) (RingBicat.star _) := by
  intro p q hpq
  simp only [idem_eq_ofHom_id, ← map_smul] at hpq
  exact poly_laurent_smul_id_injective (ofHom_injective _ _ _ hpq)

/-- For the polynomial ring graded by the degree the variable `T` does not act trivially on the
algebra `K₀`: `T [1] ≠ [1]`. -/
theorem poly_T_smul_idem_ne :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
        idem (RingBicat (AddMonoidAlgebra ℤ ℕ)) (RingBicat.star _) ≠
      idem (RingBicat (AddMonoidAlgebra ℤ ℕ)) (RingBicat.star _) := by
  intro h
  simp only [idem_eq_ofHom_id, ← map_smul] at h
  exact poly_T_smul_id_ne (ofHom_injective _ _ _ h)

/-- For the one-object bicategory of the polynomial ring, the idempotent `[1]` is a unit of the
algebra `K₀`, and it is not zero. -/
theorem poly_idem_mul_and_mul_idem (x : Total (RingBicat (AddMonoidAlgebra ℤ ℕ))) :
    idem (RingBicat (AddMonoidAlgebra ℤ ℕ)) (RingBicat.star _) * x = x ∧
      x * idem (RingBicat (AddMonoidAlgebra ℤ ℕ)) (RingBicat.star _) = x ∧
      idem (RingBicat (AddMonoidAlgebra ℤ ℕ)) (RingBicat.star _) ≠ 0 := by
  have : Unique (RingBicat (AddMonoidAlgebra ℤ ℕ)) := ⟨⟨RingBicat.star _⟩, fun _ => rfl⟩
  refine ⟨(idem_mul_and_mul_idem_of_unique _ x).1, (idem_mul_and_mul_idem_of_unique _ x).2,
    fun h0 => ?_⟩
  have h1 : (1 : LaurentPolynomial ℤ) = 0 := poly_laurent_smul_idem_injective (by
    show (1 : LaurentPolynomial ℤ) • idem _ _ = (0 : LaurentPolynomial ℤ) • idem _ _
    rw [one_smul, zero_smul, h0])
  exact one_ne_zero h1

/-- For the one-object bicategory of the polynomial ring `ℤ[X]`, graded by the degree, the
identity 1-morphism is indecomposable in every grading shift, since the ring has no idempotent
other than `0` and `1`: all the elements `T ^ t [1]` are classes of indecomposable
1-morphisms. -/
theorem poly_T_smul_idem_mem_indecomposableClasses (t : ℤ) :
    (LaurentPolynomial.T t : LaurentPolynomial ℤ) •
        idem (RingBicat (AddMonoidAlgebra ℤ ℕ)) (RingBicat.star _) ∈
      indecomposableClasses (RingBicat (AddMonoidAlgebra ℤ ℕ)) := by
  rw [idem_eq_ofHom_classOfShiftedIdem, T_smul_ofHom_classOfShiftedIdem]
  refine ofHom_classOfShiftedIdem_mem_indecomposableClasses _ _ _ _ _ _
    (one_ne_zero (α := AddMonoidAlgebra ℤ ℕ)) fun g _ hgg _ => ?_
  have hr : ∀ r : AddMonoidAlgebra ℤ ℕ, r * r = r → r = 0 ∨ r = 1 := fun r h =>
    (mul_eq_zero.1 (show r * (r - 1) = 0 by rw [mul_sub, h, mul_one, sub_self])).imp_right
      sub_eq_zero.1
  exact hr g hgg

/-- For the polynomial ring, every set `[Ḃ]` contains exactly one of the elements `T ^ t [1]`,
the classes of the shifts of the identity 1-morphism. -/
theorem poly_existsUnique_T_smul_idem_mem
    {S : Set (Total (RingBicat (AddMonoidAlgebra ℤ ℕ)))}
    (hS : IsIndecomposableBasis (RingBicat (AddMonoidAlgebra ℤ ℕ)) S) :
    ∃! t : ℤ, (LaurentPolynomial.T t : LaurentPolynomial ℤ) •
      idem (RingBicat (AddMonoidAlgebra ℤ ℕ)) (RingBicat.star _) ∈ S := by
  have h0 := poly_T_smul_idem_mem_indecomposableClasses 0
  rw [LaurentPolynomial.T_zero, one_smul] at h0
  obtain ⟨s, ⟨hs, t, ht⟩, -⟩ := hS.2 _ h0
  have hs' : s = (LaurentPolynomial.T (-t) : LaurentPolynomial ℤ) •
      idem (RingBicat (AddMonoidAlgebra ℤ ℕ)) (RingBicat.star _) := by
    rw [← ht, smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      one_smul]
  subst hs'
  refine ⟨-t, hs, fun t' ht' => ?_⟩
  have heq := hS.eq_of_smul_eq ht' hs (t := -t - t') (by
    rw [smul_smul, ← LaurentPolynomial.T_add, sub_add_cancel])
  have hT := poly_laurent_smul_idem_injective heq
  have h1 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff t') hT
  simp only [LaurentPolynomial.T_apply] at h1
  by_contra hne
  rw [if_pos trivial, if_neg (fun h => hne h.symm)] at h1
  exact one_ne_zero h1

/-- Non-example.  For the polynomial ring the set of all the classes of indecomposable
1-morphisms is not a set `[Ḃ]`: it contains `[1]` and `T [1]`, two classes of one orbit. -/
theorem poly_not_isIndecomposableBasis_indecomposableClasses :
    ¬IsIndecomposableBasis (RingBicat (AddMonoidAlgebra ℤ ℕ))
      (indecomposableClasses (RingBicat (AddMonoidAlgebra ℤ ℕ))) := fun hS => by
  have h := (poly_existsUnique_T_smul_idem_mem hS).unique
    (poly_T_smul_idem_mem_indecomposableClasses 0) (poly_T_smul_idem_mem_indecomposableClasses 1)
  norm_num at h

/-- Non-example.  For the polynomial ring the empty set is not a set `[Ḃ]`. -/
theorem poly_not_isIndecomposableBasis_empty :
    ¬IsIndecomposableBasis (RingBicat (AddMonoidAlgebra ℤ ℕ)) ∅ := fun hS => by
  obtain ⟨t, ht, -⟩ := poly_existsUnique_T_smul_idem_mem hS
  exact ht

end Poly

section Zero

attribute [local instance] zeroGrading

variable [DecidableEq (RingBicat PUnit.{u + 1})]

/-- For the one-object bicategory of the zero ring, in which every 1-morphism is zero, there is
no indecomposable 1-morphism, and the empty set is the only set `[Ḃ]`. -/
theorem zero_isIndecomposableBasis_iff (S : Set (Total (RingBicat PUnit.{u + 1}))) :
    IsIndecomposableBasis (RingBicat PUnit.{u + 1}) S ↔ S = ∅ := by
  have : ∀ (a b : RingBicat PUnit.{u + 1}) (f g : a ⟶ b), Subsingleton (f ⟶ g) :=
    fun _ _ _ _ => (inferInstance : Subsingleton PUnit)
  have h0 := indecomposableClasses_eq_empty_of_subsingleton (RingBicat PUnit.{u + 1})
  constructor
  · intro hS
    exact Set.subset_empty_iff.1 (h0 ▸ hS.1)
  · rintro rfl
    refine ⟨Set.empty_subset _, fun c hc => ?_⟩
    rw [h0] at hc
    exact absurd hc (Set.notMem_empty c)

end Zero

end Total

end SplitGrothendieck

end CategoryTheory.Bicategory

namespace KacMoody

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody.DividedPower

universe u v w

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Classes

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  [Fact (IsBubbleCompatible α h Q c)] [DecidableEq (U k α h Q c)]

/-- The class `[E_w 1_λ]` of the divided-power 1-morphism of `U` attached to a signed sequence
with divided powers `w`, as an element of the algebra `K₀` of `U` with its grading: it lies in
the summand of the pair of weights `(λ, μ)`, where `μ = λ + wtDiv α w`. -/
noncomputable def U.divElement (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    SplitGrothendieck.Total (U k α h Q c) :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  SplitGrothendieck.Total.ofHom (U k α h Q c) (U.obj k α h Q c lam) (U.obj k α h Q c mu)
    (U.divClass k α h Q c C hα hQ0 hQ w lam mu hw)

/-- The idempotent `[1_λ]` of the algebra `K₀` of `U` with its grading, for a weight `λ`. -/
noncomputable def U.idemElement (lam : X) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    SplitGrothendieck.Total (U k α h Q c) :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  SplitGrothendieck.Total.idempotentedAlgebra.idem (U k α h Q c) (U.obj k α h Q c lam)

omit [DecidableEq (U k α h Q c)] in
theorem U.obj_injective : Function.Injective (U.obj k α h Q c) :=
  fun _ _ e => congrArg Subtype.val e

/-- In the algebra `K₀` of `U` the classes of divided-power 1-morphisms multiply as the
elements of the idempotented quantum group that they are named after:
`[E_w 1_μ] [E_{w'} 1_λ] = [E_{w w'} 1_λ]` when `μ` is the weight that `E_{w'} 1_λ` arrives
at. -/
theorem U_divElement_mul_divElement (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divElement k α h Q c C hα hQ0 hQ w mu nu hw *
        U.divElement k α h Q c C hα hQ0 hQ w' lam mu hw' =
      U.divElement k α h Q c C hα hQ0 hQ (w ++ w') lam nu hww' := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  unfold U.divElement
  rw [SplitGrothendieck.Total.ofHom_mul_ofHom,
    ← U_divClass_append k α h Q c C hα hQ0 hQ w w' lam mu nu hw' hw hww']

/-- In the algebra `K₀` of `U` the product `[E_w 1_μ] [E_{w'} 1_λ]` is zero when `μ` is not
the weight that `E_{w'} 1_λ` arrives at. -/
theorem U_divElement_mul_divElement_of_ne (w w' : List (ℤˣ × I × ℕ)) (lam mu mu' nu : X)
    (hmu : mu' ≠ mu) (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu')
    (hw : mu + QuantumGroup.Udot.wtDiv α w = nu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divElement k α h Q c C hα hQ0 hQ w mu nu hw *
        U.divElement k α h Q c C hα hQ0 hQ w' lam mu' hw' = 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact SplitGrothendieck.Total.ofHom_mul_ofHom_of_ne (U k α h Q c) _ _ _ _
    (fun e => hmu (U.obj_injective k α h Q c e)) _ _

/-- The idempotent `[1_λ]` of the algebra `K₀` of `U` is the class of the empty sequence. -/
theorem U_divElement_nil (lam : X) (hw : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divElement k α h Q c C hα hQ0 hQ [] lam lam hw = U.idemElement k α h Q c C hα hQ0 hQ lam := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  unfold U.divElement U.idemElement
  rw [SplitGrothendieck.Total.idem_eq_ofHom_id]
  rw [U_divClass_nil k α h Q c C hα hQ0 hQ lam hw]

/-- `[1_μ] [E_w 1_λ] = [E_w 1_λ] = [E_w 1_λ] [1_λ]` in the algebra `K₀` of `U`, where `μ` is
the weight that `E_w 1_λ` arrives at. -/
theorem U_idemElement_mul_divElement_mul_idemElement (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.idemElement k α h Q c C hα hQ0 hQ mu * U.divElement k α h Q c C hα hQ0 hQ w lam mu hw =
        U.divElement k α h Q c C hα hQ0 hQ w lam mu hw ∧
      U.divElement k α h Q c C hα hQ0 hQ w lam mu hw * U.idemElement k α h Q c C hα hQ0 hQ lam =
        U.divElement k α h Q c C hα hQ0 hQ w lam mu hw := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  unfold U.divElement U.idemElement
  rw [SplitGrothendieck.Total.idem_mul_ofHom, SplitGrothendieck.Total.ofHom_mul_idem, if_pos rfl,
    if_pos rfl]
  exact ⟨rfl, rfl⟩

/-- `[1_ν] [E_w 1_λ] = 0` in the algebra `K₀` of `U` when `ν` is not the weight that
`E_w 1_λ` arrives at, and `[E_w 1_λ] [1_ν] = 0` when `ν ≠ λ`. -/
theorem U_idemElement_mul_divElement_of_ne (w : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (mu ≠ nu → U.idemElement k α h Q c C hα hQ0 hQ nu *
        U.divElement k α h Q c C hα hQ0 hQ w lam mu hw = 0) ∧
      (lam ≠ nu → U.divElement k α h Q c C hα hQ0 hQ w lam mu hw *
        U.idemElement k α h Q c C hα hQ0 hQ nu = 0) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  unfold U.divElement U.idemElement
  rw [SplitGrothendieck.Total.idem_mul_ofHom, SplitGrothendieck.Total.ofHom_mul_idem]
  exact ⟨fun hne => if_neg fun e => hne (U.obj_injective k α h Q c e),
    fun hne => if_neg fun e => hne (U.obj_injective k α h Q c e)⟩

/-- The variable `T` acts on the algebra `K₀` of `U` by the grading shift: `T ^ s [E_w 1_λ]`
is the class of the shifted divided-power 1-morphism `E_w 1_λ {s}` of `U.divPowObj`. -/
theorem U_T_smul_divElement (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (s : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (LaurentPolynomial.T s : LaurentPolynomial ℤ) •
        U.divElement k α h Q c C hα hQ0 hQ w lam mu hw =
      SplitGrothendieck.Total.ofHom (U k α h Q c) (U.obj k α h Q c lam) (U.obj k α h Q c mu)
        (KTheory.SplitK0.of (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  unfold U.divElement
  rw [← map_smul, U_T_smul_divClass k α h Q c C hα hQ0 hQ w lam mu hw s]

end Classes

section KhovanovLauda

variable (k : Type w) [Field k] (α : I → X) (h : I → X →+ ℤ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  [Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1)]
  [DecidableEq (U k α h (standardDatum k C) fun _ _ => 1)]

/-- In the algebra `K₀` of the 2-category of Khovanov and Lauda of a Cartan datum over a field,
with their matrix `Q` and all bubble parameters `1`, the square of `E_i` is the second divided
power taken `[2]_i` times:
`[E_i 1_{λ + α_i}] [E_i 1_λ] = (T ^ d_i + T ^ (-d_i)) [E_i^{(2)} 1_λ]`. -/
theorem U_divElement_standardDatum_E_mul_E (i : I) (lam : X)
    (hw1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i)
    (hw2 : lam + α i + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i + α i)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = lam + α i + α i) :
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    U.divElement k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
          [(1, i, 1)] (lam + α i) (lam + α i + α i) hw2 *
        U.divElement k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
          [(1, i, 1)] lam (lam + α i) hw1 =
      (LaurentPolynomial.T (C.d i : ℤ) + LaurentPolynomial.T (-(C.d i : ℤ)) :
          LaurentPolynomial ℤ) •
        U.divElement k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
          [(1, i, 2)] lam (lam + α i + α i) hw := by
  let _ := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
    Fact.out
  unfold U.divElement
  rw [SplitGrothendieck.Total.ofHom_mul_ofHom, ← map_smul]
  exact congrArg _ (U_divClass_standardDatum_E_comp_E k α h C hα i lam hw1 hw2 hw)

end KhovanovLauda

section Sl2

variable (k : Type w) [Field k]

/-- The grading of the 2-category of Khovanov and Lauda of `sl₂` over a field `k`: one index,
weights `ℤ`, simple root `2`, simple coroot the identity, their matrix `Q` and bubble
parameter `1`. -/
@[instance_reducible]
noncomputable def sl2Grading :
    Grading (U k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) fun _ _ => 1) :=
  U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (standardDatum k sl2Datum)
    (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out

attribute [local instance] sl2Grading

variable [DecidableEq (U k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
  (standardDatum k sl2Datum) fun _ _ => 1)]

/-- The element `E 1_λ` of the algebra `K₀` of the 2-category of Khovanov and Lauda of `sl₂`;
it lies in the summand of the weights `(λ, μ)`, where `μ = λ + 2`. -/
noncomputable def sl2E (lam mu : ℤ) (hw : lam + 2 = mu) :
    SplitGrothendieck.Total (U k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) fun _ _ => 1) :=
  U.divElement k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out [(1, (), 1)] lam mu (by simpa [QuantumGroup.Udot.wtDiv] using hw)

/-- The element `F 1_λ` of the algebra `K₀` of the 2-category of Khovanov and Lauda of `sl₂`;
it lies in the summand of the weights `(λ, μ)`, where `μ = λ - 2`. -/
noncomputable def sl2F (lam mu : ℤ) (hw : lam - 2 = mu) :
    SplitGrothendieck.Total (U k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) fun _ _ => 1) :=
  U.divElement k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out [(-1, (), 1)] lam mu (by simpa [QuantumGroup.Udot.wtDiv, sub_eq_add_neg] using hw)

/-- The element `E^{(2)} 1_λ` of the algebra `K₀` of the 2-category of Khovanov and Lauda of
`sl₂`, the class of the second divided power; it lies in the summand of the weights `(λ, μ)`,
where `μ = λ + 4`. -/
noncomputable def sl2E2 (lam mu : ℤ) (hw : lam + 4 = mu) :
    SplitGrothendieck.Total (U k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) fun _ _ => 1) :=
  U.divElement k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out [(1, (), 2)] lam mu (by simpa [QuantumGroup.Udot.wtDiv] using hw)

/-- The idempotent `1_λ` of the algebra `K₀` of the 2-category of Khovanov and Lauda of
`sl₂`. -/
noncomputable def sl2One (lam : ℤ) :
    SplitGrothendieck.Total (U k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) fun _ _ => 1) :=
  U.idemElement k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out lam

/-- In the algebra `K₀` of the 2-category of Khovanov and Lauda of `sl₂` over a field,
`1_1 (E 1_{-1}) = E 1_{-1}`, and this element is not zero: the two-dimensional representation
gives it the trace `1`. -/
theorem sl2One_mul_sl2E :
    sl2One k 1 * sl2E k (-1) 1 rfl = sl2E k (-1) 1 rfl ∧ sl2E k (-1) 1 rfl ≠ 0 := by
  refine ⟨(U_idemElement_mul_divElement_mul_idemElement k _ _ _ _ sl2Datum _ _ _ _ _ _ _).1,
    fun h0 => ?_⟩
  exact U_divClass_sl2_E_ne_zero k (SplitGrothendieck.Total.ofHom_injective _ _ _
    (h0.trans (map_zero _).symm))

/-- The algebra `K₀` of the 2-category of Khovanov and Lauda of `sl₂` over a field is not
commutative: `(E 1_{-1}) 1_1 = 0`, because `E 1_{-1}` starts at the weight `-1`, whereas
`1_1 (E 1_{-1}) = E 1_{-1}` is not zero. -/
theorem sl2E_mul_sl2One_and_not_commutative :
    sl2E k (-1) 1 rfl * sl2One k 1 = 0 ∧
      ¬ ∀ x y : SplitGrothendieck.Total (U k (fun _ : Unit => (2 : ℤ))
        (fun _ => AddMonoidHom.id ℤ) (standardDatum k sl2Datum) fun _ _ => 1), x * y = y * x := by
  have h0 : sl2E k (-1) 1 rfl * sl2One k 1 = 0 :=
    (U_idemElement_mul_divElement_of_ne k _ _ _ _ sl2Datum _ _ _ _ (-1) 1 1 _).2 (by decide)
  refine ⟨h0, fun hc => (sl2One_mul_sl2E k).2 ?_⟩
  rw [← (sl2One_mul_sl2E k).1, hc, h0]

/-- In the algebra `K₀` of the 2-category of Khovanov and Lauda of `sl₂` over a field, where
`d = 1`, the square of `E` is the second divided power taken `[2]` times:
`(E 1_{λ + 2}) (E 1_λ) = (T + T⁻¹) E^{(2)} 1_λ`. -/
theorem sl2E_mul_sl2E (lam : ℤ) :
    sl2E k (lam + 2) (lam + 2 + 2) rfl * sl2E k lam (lam + 2) rfl =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
        sl2E2 k lam (lam + 2 + 2) (by ring) :=
  U_divElement_standardDatum_E_mul_E k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    sl2Datum (fun _ _ => rfl) () lam _ _ _

/-- The relation of `sl₂` at the weight `1` as an identity of products in the algebra `K₀` of
the 2-category of Khovanov and Lauda of `sl₂` over a field:
`(E 1_{-1}) (F 1_1) = (F 1_3) (E 1_1) + 1_1`. -/
theorem sl2E_mul_sl2F :
    sl2E k (-1) 1 rfl * sl2F k 1 (-1) rfl = sl2F k 3 1 rfl * sl2E k 1 3 rfl + sl2One k 1 := by
  have h1 := U_divElement_mul_divElement k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out [(1, (), 1)] [(-1, (), 1)] 1 (-1) 1 (by simp [QuantumGroup.Udot.wtDiv])
    (by simp [QuantumGroup.Udot.wtDiv]) (by simp [QuantumGroup.Udot.wtDiv])
  have h2 := U_divElement_mul_divElement k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out [(-1, (), 1)] [(1, (), 1)] 1 3 1 (by simp [QuantumGroup.Udot.wtDiv])
    (by simp [QuantumGroup.Udot.wtDiv]) (by simp [QuantumGroup.Udot.wtDiv])
  have h3 := U_divElement_nil k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out 1 (by simp [QuantumGroup.Udot.wtDiv])
  refine h1.trans (Eq.trans ?_ (congrArg₂ (· + ·) h2.symm h3))
  unfold U.divElement
  rw [← map_add]
  exact congrArg _ (U_divClass_sl2_E_F_eq_F_E_add_one k)

end Sl2

section Free

variable (k : Type w) [CommRing k] [Nontrivial k] (α : I → X) (C : QuantumGroup.CartanDatum I)
  (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- In the free 2-category `Ũ` of Khovanov–Lauda diagrams over a nontrivial ring, graded by the
degree of diagrams, the class of the identity 1-morphism of every weight is not zero: the
multiplicative linear form that sends every elementary diagram to `1` gives it the trace `1`. -/
theorem UTilde_id_ne_zero (lam : UTilde k α) :
    letI := UTilde.grading k α C h hα
    𝟙 (SplitGrothendieck.mk (Shifted.mk lam) : SplitGrothendieck (Shifted (UTilde k α))) ≠ 0 := by
  let _ := UTilde.grading k α C h hα
  rw [← SplitGrothendieck.classOf_id (Shifted.mk lam)]
  exact classOf_shifted_ne_zero (KLPiece.deg C α h) (𝟙 lam) 0

/-- In the algebra `K₀` of the free 2-category `Ũ` of Khovanov–Lauda diagrams over a nontrivial
ring, graded by the degree of diagrams, the idempotent `[1_λ]` of every weight is not zero. -/
theorem UTilde_idem_ne_zero [DecidableEq (UTilde k α)] (lam : UTilde k α) :
    letI := UTilde.grading k α C h hα
    SplitGrothendieck.Total.idempotentedAlgebra.idem (UTilde k α) lam ≠ 0 := by
  let _ := UTilde.grading k α C h hα
  exact fun h0 => UTilde_id_ne_zero k α C h hα lam
    (SplitGrothendieck.Total.ofHom_injective _ _ _ (h0.trans (map_zero _).symm))

/-- The algebra `K₀` of the free 2-category `Ũ` of Khovanov–Lauda diagrams over a nontrivial
ring, graded by the degree of diagrams, has neither a left nor a right unit when there are
infinitely many weights. -/
theorem UTilde_not_exists_unit [Infinite X] [DecidableEq (UTilde k α)] :
    letI := UTilde.grading k α C h hα
    (¬ ∃ e : SplitGrothendieck.Total (UTilde k α), ∀ x, e * x = x) ∧
      ¬ ∃ e : SplitGrothendieck.Total (UTilde k α), ∀ x, x * e = x := by
  let _ := UTilde.grading k α C h hα
  have : Infinite (UTilde k α) :=
    Infinite.of_injective (fun x : X => (PresentedBicategory.mk x : UTilde k α))
      (fun _ _ e => congrArg Subtype.val e)
  exact ⟨SplitGrothendieck.Total.not_exists_left_unit _ (UTilde_id_ne_zero k α C h hα),
    SplitGrothendieck.Total.not_exists_right_unit _ (UTilde_id_ne_zero k α C h hα)⟩

end Free

end KacMoody
