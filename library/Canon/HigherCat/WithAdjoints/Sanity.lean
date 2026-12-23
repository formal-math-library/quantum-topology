import Canon.HigherCat.WithAdjoints
import Canon.HigherCat.Adjoints.Sanity
import Canon.HigherCat.CategoryWithAdjoints
import Canon.HigherCat.Duals.Witnesses.PicardExtension
import Canon.HigherCat.InftyCategory.Sanity
import Canon.HigherCat.KDualizable.Sanity
import Canon.HigherCat.Truncation.Sanity
import Canon.Lemmas.HigherCat.OrderSpaceComplete
import Canon.Lemmas.HigherCat.ZeroLineComplete

/-!
# Tests of `(∞, n)`-categories with adjoints

* The form: an `(∞, n)`-category that admits adjoints for `k`-morphisms for all `0 < k < n`;
  with two directions only the 1-morphisms count, with three the 1-morphisms and the
  2-morphisms, and with at most one direction every `(∞, n)`-category qualifies.
* The recursion of the source: the 1-morphisms have adjoints, and the diagram of all
  1-morphisms, with one direction fewer, has adjoints.
* Adjoints with units and counits: for the 2-category of a preordered monoid the adjoints are
  those of the monoid, given by a unit inequality and a counit inequality.
* Examples: a space, as a constant diagram, is an `(∞, n)`-category with adjoints exactly when
  it is a Kan complex; a partial order, regarded as an `(∞, 2)`-category with identity
  2-morphisms only, is one exactly when only equal elements are related, because there an
  adjoint is an inverse; the 2-category of the line and the zero space is one, and there the
  zero space has adjoints without being invertible.
* Non-examples, one for each clause: the partial order `0 < 1` as an `(∞, 2)`-category, whose
  arrow has no adjoint; the 2-categories of the ordered monoid of natural numbers and of the
  unbounded monotone self-maps of the natural numbers; the 2-category of the line and the zero
  space regarded as an `(∞, 3)`-category, whose 1-morphisms have adjoints and whose
  2-morphisms do not; the simplicial interval as a constant diagram, which has adjoints and is
  not an `(∞, n)`-category; the category with two isomorphic objects, which is a Segal space
  that is not complete.
* Properties: invariance under isomorphism, the passage to one more direction, and the
  agreement with the `(∞, n)`-categories with adjoints of `HigherCat.IsCategoryWithAdjoints`.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

variable {n : ℕ}

/-! ### The form of the definition -/

/-- An `(∞, n)`-category with adjoints is an `(∞, n)`-category that admits adjoints for
`k`-morphisms for every `k` with `0 < k < n`. -/
theorem isInftyNCategoryWithAdjoints_iff_forall_admitsAdjoints
    (X : NUpleSimplicialSpace.{u} n) :
    IsInftyNCategoryWithAdjoints X ↔
      IsInftyNCategory X ∧ ∀ k : ℕ, 0 < k → k < n → AdmitsAdjoints k X :=
  Iff.rfl

/-- The `(∞, n)`-categories with adjoints are those of Ayala and Francis, the
`(∞, n)`-categories with adjoints of `HigherCat.IsCategoryWithAdjoints`. -/
theorem isInftyNCategoryWithAdjoints_iff_isCategoryWithAdjoints
    (X : NUpleSimplicialSpace.{u} n) :
    IsInftyNCategoryWithAdjoints X ↔ IsCategoryWithAdjoints X :=
  Iff.rfl

/-- With at most one direction no dimension lies strictly between `0` and `n`: every
`(∞, n)`-category is one with adjoints. -/
theorem isInftyNCategoryWithAdjoints_iff_of_le_one (X : NUpleSimplicialSpace.{u} n)
    (hn : n ≤ 1) : IsInftyNCategoryWithAdjoints X ↔ IsInftyNCategory X :=
  ⟨fun h => h.1, fun h => ⟨h, hasAdjoints_of_le_one X hn⟩⟩

/-- With two directions the condition concerns the 1-morphisms only. -/
theorem isInftyNCategoryWithAdjoints_two_iff (X : NUpleSimplicialSpace.{u} 2) :
    IsInftyNCategoryWithAdjoints X ↔ IsInftyNCategory X ∧ AdmitsAdjoints 1 X :=
  and_congr Iff.rfl (hasAdjoints_two_iff X)

/-- With three directions the condition concerns the 1-morphisms and the 2-morphisms. -/
theorem isInftyNCategoryWithAdjoints_three_iff (X : NUpleSimplicialSpace.{u} 3) :
    IsInftyNCategoryWithAdjoints X ↔
      IsInftyNCategory X ∧ AdmitsAdjoints 1 X ∧ AdmitsAdjoints 2 X :=
  and_congr Iff.rfl (hasAdjoints_three_iff X)

/-- The recursion of the source, with at least two directions. A diagram `X` is an
`(∞, n + 2)`-category with adjoints exactly when it is an `(∞, n + 2)`-category, its
1-morphisms have adjoints, and the diagram `X_{1, •}` of all its 1-morphisms, which has one
direction fewer, has adjoints. The `k`-morphisms of that diagram are the `(k + 1)`-morphisms
of `X`, and it collects the higher categories of morphisms between two objects of `X`, through
which the source passes from `k` to `k + 1`. -/
theorem isInftyNCategoryWithAdjoints_succ_iff (X : NUpleSimplicialSpace.{u} (n + 2)) :
    IsInftyNCategoryWithAdjoints X ↔
      IsInftyNCategory X ∧ AdmitsAdjoints 1 X ∧ HasAdjoints (X.curry _⦋1⦌) := by
  constructor
  · intro h
    exact ⟨h.1, h.2 1 Nat.one_pos (by omega), fun k hk hkn =>
      (admitsAdjoints_succ_iff hk X).1 (h.2 (k + 1) (Nat.succ_pos k) (by omega))⟩
  · rintro ⟨h, h₁, h₂⟩
    refine ⟨h, fun k hk hkn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · exact h₁
    · exact (admitsAdjoints_succ_iff hk' X).2 (h₂ k hk' (by omega))

/-- Adjoints are given by units and counits in the homotopy 2-category. A preordered monoid `M`
is a 2-category with one object: its 1-morphisms are the elements of `M`, composed by the
product, and there is one 2-morphism from `x` to `y` when `x ≤ y`. It is an `(∞, 2)`-category
with adjoints exactly when it is an `(∞, 2)`-category in which every element `x` has a left
adjoint `y`, with the unit `1 ≤ y * x` and the counit `x * y ≤ 1`, and a right adjoint `y`,
with the unit `1 ≤ x * y` and the counit `y * x ≤ 1`. -/
theorem isInftyNCategoryWithAdjoints_monoidNerve_iff {M : Type u} [Monoid M] [Preorder M]
    [MulLeftMono M] [MulRightMono M] :
    IsInftyNCategoryWithAdjoints (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1
        (monoidNerve M)) ↔
      IsInftyNCategory (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M)) ∧
        ∀ x : M, (∃ y, 1 ≤ y * x ∧ x * y ≤ 1) ∧ ∃ y, 1 ≤ x * y ∧ y * x ≤ 1 :=
  and_congr Iff.rfl ((hasAdjoints_two_iff _).trans admitsAdjoints_monoidNerve_iff)

/-- One more direction. An n-uple simplicial space `X`, regarded with one more direction in
which it is constant, so that its `(n + 1)`-morphisms are identities, is an
`(∞, n + 1)`-category with adjoints exactly when `X` is an `(∞, n)`-category with adjoints
whose `n`-morphisms have adjoints as well, the units and counits being paths. -/
theorem isInftyNCategoryWithAdjoints_extension_iff (X : NUpleSimplicialSpace.{u} n) :
    IsInftyNCategoryWithAdjoints X.extension ↔
      IsInftyNCategoryWithAdjoints X ∧ AdmitsAdjoints n X :=
  (and_congr (isCompleteNFoldSegal_extensionFunctor_obj_iff X)
    (hasAdjoints_extension_iff X)).trans and_assoc.symm

/-! ### Examples -/

/-- A simplicial set, as a constant diagram, is an `(∞, n)`-category with adjoints exactly when
it is a Kan complex: in an `∞`-groupoid every morphism is invertible, hence has adjoints. -/
theorem isInftyNCategoryWithAdjoints_const_iff (n : ℕ) (K : SSet.{u}) :
    IsInftyNCategoryWithAdjoints (NUpleSimplicialSpace.const n K) ↔ SSet.KanComplex K :=
  ⟨fun h => (isInftyNCategory_const_iff n K).1 h.1,
    fun h => ⟨(isInftyNCategory_const_iff n K).2 h, hasAdjoints_const K⟩⟩

/-- A partial order `P`, regarded as an `(∞, 2)`-category with identity 2-morphisms only, is an
`(∞, 2)`-category with adjoints exactly when only equal elements of `P` are related: when all
2-morphisms are invertible, a 1-morphism with an adjoint is invertible, and the invertible
arrows of a partial order are its identities. -/
theorem isInftyNCategoryWithAdjoints_extension_orderSpace_iff (P : Type u) [PartialOrder P] :
    IsInftyNCategoryWithAdjoints (ofSimplicial.obj (orderSpace P)).extension ↔
      ∀ p q : P, p ≤ q → p = q := by
  constructor
  · intro h p q hpq
    exact le_antisymm hpq
      (le_of_admitsAdjoints_extension_orderSpace (h.2 1 Nat.one_pos (by decide)) hpq)
  · intro hP
    exact ⟨isCompleteNFoldSegal_extension_orderSpace P,
      (hasAdjoints_two_iff _).2 (admitsAdjoints_extension_orderSpace_of_eq hP)⟩

/-- The zero map from the line to the zero space, a 2-morphism of the 2-category of the line
and the zero space. -/
def zeroLineNerve.zeroMap : (zeroLineRow 1) _⦋1⦌ :=
  zeroLineNerve.zeroMaps (k := 1) (l := 1)
    (Fin.cons (MonoidChain.unit (ZeroLineChain 0) 1) fun _ => zeroLineNerve.zeroPoint 1)

/-- The 2-category of the line and the zero space does not admit adjoints for 2-morphisms,
with identities as 3-morphisms: the zero map from the line to the zero space has no right
adjoint, which would be an inverse. -/
theorem not_admitsAdjoints_two_zeroLineNerve :
    ¬ AdmitsAdjoints 2 (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve) := by
  rw [admitsAdjoints_iff_of_iso (cellsTopIso zeroLineNerve)]
  intro h
  obtain ⟨g, hg⟩ := (h zeroLineNerve.zeroMap).2
  exact absurd (hg.isLine_of_const_zeroLineRow rfl) (by decide)

/-- The 2-category of the line and the zero space is not essentially constant: it has one
object and two 1-morphisms, and the zero space is not the identity of the object. -/
theorem not_isEssentiallyConstant_zeroLineNerve :
    ¬ IsEssentiallyConstant
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve) := by
  intro h
  have h1 := h ![⦋1⦌, ⦋0⦌]
  have e : (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve).map
        (toZero ![⦋1⦌, ⦋0⦌]).op =
      discrete.map (↾fun x : MonoidChain (ZeroLineChain 0) 0 =>
        (show MonoidChain (ZeroLineChain 0) 1 from
          ((NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve).map
            (toZero ![⦋1⦌, ⦋0⦌]).op).app (op ⦋0⦌) x)) :=
    discrete_hom_ext fun x => rfl
  rw [e] at h1
  obtain ⟨x, hx⟩ := ((isWeakEquivalence_discrete_map_iff _).1 h1).2 (zeroLineNerve.zeroPoint 1)
  have h2 := congrArg (fun c : MonoidChain (ZeroLineChain 0) 1 => (c.1 0 1).val 0 0) hx
  have h3 : (x.1 0 0).val 0 0 = true := by
    rw [x.2.1 0 0 le_rfl]
    rfl
  exact absurd (h3.symm.trans h2) (by decide)

/-- An `(∞, 2)`-category with adjoints that is not a groupoid. The 2-category with one object
whose 1-morphisms are the line and the zero space over the field with two elements, composed
by the tensor product, and whose 2-morphisms are the linear maps, is an `(∞, 2)`-category with
adjoints: the zero space, which is not invertible, is adjoint to itself, with zero maps as
unit and counit. It is not essentially constant, as an `∞`-groupoid would be. And nothing is
asked of its 2-morphisms, which do not all have adjoints. -/
theorem isInftyNCategoryWithAdjoints_zeroLineNerve :
    IsInftyNCategoryWithAdjoints
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve) ∧
      ¬ IsEssentiallyConstant
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve) ∧
      ¬ AdmitsAdjoints 2 (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve) :=
  ⟨⟨isCompleteNFoldSegal_deloopingSpace_zeroLineGamma.of_iso deloopingSpaceZeroLineGammaIso,
      (hasAdjoints_two_iff _).2 admitsAdjoints_zeroLineNerve⟩,
    not_isEssentiallyConstant_zeroLineNerve, not_admitsAdjoints_two_zeroLineNerve⟩

/-! ### Non-examples -/

/-- The partial order `0 < 1`, regarded as an `(∞, 2)`-category, is not one with adjoints: its
arrow is not invertible and has no adjoint. -/
theorem not_isInftyNCategoryWithAdjoints_extension_orderSpace_fin_two :
    ¬ IsInftyNCategoryWithAdjoints (ofSimplicial.obj (orderSpace (Fin 2))).extension :=
  fun h => absurd ((isInftyNCategoryWithAdjoints_extension_orderSpace_iff (Fin 2)).1 h 0 1
    (by decide)) (by decide)

/-- The ordered monoid of natural numbers, a 2-category with one object, is not an
`(∞, 2)`-category with adjoints: the 1-morphism `1` has no adjoint. -/
theorem not_isInftyNCategoryWithAdjoints_nat :
    ¬ IsInftyNCategoryWithAdjoints
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℕ))) :=
  fun h => not_hasAdjoints_nat h.2

/-- Adjoints on both sides are asked: the 2-category of the unbounded monotone self-maps of
the natural numbers, in which every 1-morphism has a left adjoint, is not an
`(∞, 2)`-category with adjoints. -/
theorem not_isInftyNCategoryWithAdjoints_unboundedEnd :
    ¬ IsInftyNCategoryWithAdjoints
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve UnboundedEnd)) :=
  fun h => not_hasAdjoints_unboundedEnd h.2

/-- Adjoints are asked in every dimension below `n`, not for the 1-morphisms only. The
2-category of the line and the zero space, regarded as a 3-category with identity 3-morphisms
only, is an `(∞, 3)`-category whose 1-morphisms have adjoints, and it is not an
`(∞, 3)`-category with adjoints: its 2-morphisms, the linear maps, do not all have adjoints. -/
theorem admitsAdjoints_one_and_not_isInftyNCategoryWithAdjoints_extension_zeroLineNerve :
    IsInftyNCategory
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve).extension ∧
      AdmitsAdjoints 1
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve).extension ∧
      ¬ IsInftyNCategoryWithAdjoints
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve).extension :=
  ⟨isCompleteNFoldSegal_extensionFunctor_obj isInftyNCategoryWithAdjoints_zeroLineNerve.1.1,
    admitsAdjoints_zeroLineNerve,
    fun h => not_admitsAdjoints_two_zeroLineNerve
      ((isInftyNCategoryWithAdjoints_extension_iff _).1 h).2⟩

/-- Having adjoints does not make an `(∞, n)`-category: the simplicial interval, as a constant
diagram, has adjoints, and it is not an `(∞, n)`-category with adjoints, because its levels are
not Kan complexes. -/
theorem hasAdjoints_and_not_isInftyNCategoryWithAdjoints_const_stdSimplex_one (n : ℕ) :
    HasAdjoints (NUpleSimplicialSpace.const n (Δ[1] : SSet.{u})) ∧
      ¬ IsInftyNCategoryWithAdjoints (NUpleSimplicialSpace.const n (Δ[1] : SSet.{u})) :=
  ⟨hasAdjoints_const _, fun h => not_isInftyNCategory_const_stdSimplex_one n h.1⟩

/-- Completeness is asked: the nerve of the category with two objects and exactly one arrow
between any two of them is a 1-fold Segal space, and it is not an `(∞, 1)`-category with
adjoints, although with one direction no adjoint is asked for. -/
theorem not_isInftyNCategoryWithAdjoints_nerve_codiscrete_bool :
    ¬ IsInftyNCategoryWithAdjoints (ofSimplicial.obj (nerve (Codiscrete Bool) ⋙ discrete)) :=
  fun h => not_isInftyNCategory_nerve_codiscrete_bool h.1

/-! ### Properties -/

/-- An n-uple simplicial space isomorphic to an `(∞, n)`-category with adjoints is one. -/
theorem IsInftyNCategoryWithAdjoints.of_iso {X Y : NUpleSimplicialSpace.{u} n} (e : X ≅ Y)
    (h : IsInftyNCategoryWithAdjoints X) : IsInftyNCategoryWithAdjoints Y :=
  ⟨h.1.of_iso e, fun k h0 hk => (admitsAdjoints_iff_of_nupleIso e).1 (h.2 k h0 hk)⟩

/-- The nerve of a partial order is an `(∞, 1)`-category with adjoints: with one direction
nothing is asked of its arrows. -/
theorem isInftyNCategoryWithAdjoints_nerve_of_partialOrder (P : Type u) [PartialOrder P] :
    IsInftyNCategoryWithAdjoints (ofSimplicial.obj (nerve P ⋙ discrete)) :=
  (isInftyNCategoryWithAdjoints_iff_of_le_one _ le_rfl).2
    (isInftyNCategory_nerve_of_partialOrder P)

end HigherCat
