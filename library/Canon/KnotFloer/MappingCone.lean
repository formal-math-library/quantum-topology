/-
The mapping cones of the surgery formulas in knot Floer homology, built from the full knot
complex `CFK^∞`.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Data.Int.Interval

/-!
# Mapping cones from the full knot complex

A knot complex is a finitely generated free complex over `F₂[U]` whose generators carry two
gradings `M` and `A`, the differential lowering `M` by one and not raising `A`.  Inverting `U`
gives the full complex `CFK^∞`, with a basis element `[x, a]` for each generator `x` and each
integer `a`, placed at the point `(a, a + A x)` of the plane, which makes it filtered by `ℤ ⊕ ℤ`.
A convex set `S` of levels cuts out a subquotient complex `C{S}`, a quotient when `S` is closed
upwards, and the complexes `A⁺ₛ` and `B⁺` of the surgery formulas are of this kind.

## Main definitions

* `KnotFloer.KnotComplex G`: a knot complex on the generators `G`, with the differential
  `KnotFloer.infinityDifferential` of its full complex and the multiplication
  `KnotFloer.infinityShift G s` by `U ^ s`.
* `KnotFloer.region C S hS`: the complex `C{S}` with its differential, variable and
  grading.
* `KnotFloer.IsHomotopyEquiv P Q e`: `e` is a graded `F₂[U]`-equivariant chain homotopy equivalence
  from `P` to `Q`.
* `KnotFloer.KnotComplex.HasSphereHomology C d`: `C{i = 0}` has the homology of the three-sphere,
  moved to the degree `d`.
* `KnotFloer.IsFlipEquivalence C e`: `e` is such an equivalence from `C{j ≥ 0}` to `C{i ≥ 0}`, which
  both compute the Floer homology of the ambient manifold.
* `FurtherNotions.KnotFloer.IsCanonicalFlip C e`: it is the only one up to homotopy, as for knots in the
  three-sphere.
* `KnotFloer.FlipEquivalence C`: the flip equivalences of `C`.
* `KnotFloer.HasFlipEquivalence C`: there is exactly one up to homotopy.
* `KnotFloer.flipEquivalence C hC`: a map that represents it; a proof `hC` may be written wherever a
  flip equivalence is asked, standing for it.
* `KnotFloer.verticalMap C s`, `KnotFloer.horizontalMap C s e`: the chain maps `vₛ` and `hₛ`
  from `A⁺ₛ` to `B⁺`, the latter ending in the flip equivalence `e`.
* `KnotFloer.coneDifferential C e s step`: the differential of the mapping cone of
  `D : ⊕ₙ A⁺_{s n} → ⊕ₙ B⁺`, with its variable `KnotFloer.coneU` and its grading
  `KnotFloer.coneGrading C s step`.
-/

noncomputable section

namespace KnotFloer

open Finsupp

variable {G : Type*}

/-- The differential of the full knot complex `CFK^∞` over the field with two elements, whose
basis elements are the pairs `[x, a]` of a generator `x` and an integer `a`: when the differential
`δ` of the complex over `F[U]` sends `x` to a sum of terms `U ^ k · y`, it sends `[x, a]` to the
sum of the `[y, a - k]`. -/
def infinityDifferential
    (δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))) :
    (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2) :=
  linearCombination (ZMod 2) fun p =>
    (δ (single p.1 1)).sum fun y f =>
      f.support.sum fun m => single (y, p.2 - (m 0 : ℤ)) (f.coeff m)

variable (G) in
/-- Multiplication by `U ^ s` on the full knot complex, for an integer `s`: `[x, a]` goes to
`[x, a - s]`. -/
def infinityShift (s : ℤ) : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) fun p => (p.1, p.2 - s)

/-- The Maslov grading of the basis element `[x, a]` of the full knot complex: `M x + 2 a`. -/
def infinityGrading (M : G → ℤ) (p : G × ℤ) : ℤ :=
  M p.1 + 2 * p.2

/-- A *knot complex* on the generators `G`, that is, an Alexander filtered, Maslov graded complex:
the finitely generated free complex over `F₂[U]` on `G`, with a differential of square zero and two
integer functions on `G`, the Maslov grading `M` and the Alexander grading `A`, such that a term
`U ^ k · y` of the differential of `x` has Maslov grading `M y - 2 k = M x - 1` and Alexander
grading `A y - k ≤ A x`.  It is the same as a `ℤ ⊕ ℤ`-filtered complex over `F₂[U, U⁻¹]` with the
filtered basis `[x, a]` at the levels `(a, a + A x)`: the first level does not rise as the exponents
`k` are natural numbers, the second by the last condition, and `U` lowers both levels by one and the
Maslov grading by two.  No knot enters, and nothing is asked of the homology: that the complex comes
from a given diagram of a knot is said by `KnotFloer.IsKnotComplex`, and that it has the homology of
the three-sphere by `KnotFloer.KnotComplex.HasSphereHomology`.

See more: oss-concordance-homomorphisms-knot p.14
See more: ozsvath-szabo-knot-floer-integer-surgeries p.9
See more: gainullin-knots-complements p.7
Convention: the algebraic notion, a kind of complex; no knot enters. The coefficients are the field with two elements, and the finite basis over F₂ adjoined U, with its two integer functions, is part of the data. -/
structure KnotComplex (G : Type*) where
  /-- The differential over `F₂[U]`. -/
  differential : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G →₀ MvPolynomial (Fin 1) (ZMod 2))
  /-- The Maslov grading of a generator. -/
  maslov : G → ℤ
  /-- The Alexander grading of a generator. -/
  alexander : G → ℤ
  /-- There are finitely many generators. -/
  finite_generator : Finite G
  /-- The differential squares to zero. -/
  differential_sq : differential ∘ₗ differential = 0
  /-- The differential lowers the Maslov grading by one. -/
  maslov_differential : ∀ x y, ∀ m ∈ (differential (single x 1) y).support,
    maslov y - 2 * (m 0 : ℤ) = maslov x - 1
  /-- The differential does not raise the Alexander grading. -/
  alexander_differential : ∀ x y, ∀ m ∈ (differential (single x 1) y).support,
    alexander y - (m 0 : ℤ) ≤ alexander x

section FullComplex

variable {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
  (G →₀ MvPolynomial (Fin 1) (ZMod 2))}

/-- The basis elements of `CFK^∞` at the place `a` of an element of the complex over `F₂[U]`:
the term `U ^ k · y` goes to `[y, a - k]`. -/
def toInfinity (a : ℤ) : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →+ (G × ℤ →₀ ZMod 2) :=
  liftAddHom fun y =>
    { toFun := fun f => f.support.sum fun m => single (y, a - (m 0 : ℤ)) (f.coeff m)
      map_zero' := by simp
      map_add' := fun f g => by
        have key : ∀ h : MvPolynomial (Fin 1) (ZMod 2),
            (h.support.sum fun m => single (y, a - (m 0 : ℤ)) (h.coeff m)) =
              (AddMonoidAlgebra.coeff h).sum fun m c => single (y, a - (m 0 : ℤ)) c := fun h => rfl
        rw [key, key, key, AddMonoidAlgebra.coeff_add]
        exact sum_add_index' (fun _ => single_zero _) fun _ _ _ => single_add _ _ _ }

/-- A term `c U ^ k · y` goes to `c [y, a - k]`. -/
theorem toInfinity_single_monomial (a : ℤ) (y : G) (m : Fin 1 →₀ ℕ) (c : ZMod 2) :
    toInfinity a (single y (MvPolynomial.monomial m c)) = single (y, a - (m 0 : ℤ)) c := by
  classical
  simp only [toInfinity, liftAddHom_apply_single]
  show (MvPolynomial.monomial m c).support.sum _ = _
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

/-- The differential of `[x, a]` is read off that of `x`. -/
theorem infinityDifferential_single (p : G × ℤ) :
    infinityDifferential δ (single p 1) = toInfinity p.2 (δ (single p.1 1)) := by
  simp only [infinityDifferential, linearCombination_single, one_smul, toInfinity,
    liftAddHom_apply]
  rfl

/-- Multiplication by `c U ^ k` lowers the place by `k`. -/
theorem toInfinity_monomial_smul (a : ℤ) (m : Fin 1 →₀ ℕ) (c : ZMod 2)
    (w : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    toInfinity a (MvPolynomial.monomial m c • w) = c • toInfinity (a - (m 0 : ℤ)) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [smul_add, map_add, map_add, smul_add, hu, hv]
  | single y f =>
    induction f using MvPolynomial.induction_on' with
    | monomial m' c' =>
      rw [smul_single, smul_eq_mul, MvPolynomial.monomial_mul, toInfinity_single_monomial,
        toInfinity_single_monomial, smul_single, smul_eq_mul, Finsupp.add_apply, Nat.cast_add,
        sub_sub]
    | add f g hf hg => rw [single_add, smul_add, map_add, map_add, smul_add, hf, hg]

/-- The differential of `CFK^∞` is the one over `F₂[U]` read at every place. -/
theorem infinityDifferential_toInfinity (a : ℤ) (v : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    infinityDifferential δ (toInfinity a v) = toInfinity a (δ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single y f =>
    induction f using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [toInfinity_single_monomial, ← smul_single_one _ c, map_smul, infinityDifferential_single,
        ← smul_single_one y (MvPolynomial.monomial m c), map_smul, toInfinity_monomial_smul]
    | add f g hf hg => simp only [single_add, map_add, hf, hg]

end FullComplex

namespace KnotComplex

variable (C : KnotComplex G)

/-- The differential of the full complex squares to zero. -/
theorem infinityDifferential_sq :
    infinityDifferential C.differential ∘ₗ infinityDifferential C.differential = 0 := by
  refine Finsupp.lhom_ext fun p c => ?_
  rw [← smul_single_one p c, map_smul, map_smul, LinearMap.zero_apply]
  simp only [LinearMap.comp_apply]
  rw [infinityDifferential_single, infinityDifferential_toInfinity, ← LinearMap.comp_apply,
    C.differential_sq, LinearMap.zero_apply, map_zero, smul_zero]

/-- The terms of the differential of `[x, a]` have both levels at most those of `[x, a]` and
Maslov grading one less. -/
theorem mem_support_infinityDifferential {p q : G × ℤ}
    (h : q ∈ (infinityDifferential C.differential (single p 1)).support) :
    (q.2, q.2 + C.alexander q.1) ≤ (p.2, p.2 + C.alexander p.1) ∧
      infinityGrading C.maslov q = infinityGrading C.maslov p + -1 := by
  classical
  simp only [infinityDifferential, linearCombination_single, one_smul] at h
  obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum h)
  obtain ⟨m, hm, hq⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hy)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
  have hM := C.maslov_differential p.1 y m hm
  have hA := C.alexander_differential p.1 y m hm
  simp only [infinityGrading, Prod.mk_le_mk]
  omega

/-- Multiplication by a power of `U` commutes with the differential of the full complex. -/
theorem infinityShift_comp_infinityDifferential (s : ℤ) :
    infinityShift G s ∘ₗ infinityDifferential C.differential =
      infinityDifferential C.differential ∘ₗ infinityShift G s := by
  refine Finsupp.lhom_ext fun p c => ?_
  rw [← smul_single_one p c, map_smul, map_smul]
  congr 1
  simp only [LinearMap.comp_apply, infinityShift, lmapDomain_apply, mapDomain_single,
    infinityDifferential_single]
  generalize C.differential (single p.1 1) = v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, mapDomain_add, hu, hw]
  | single y f =>
    induction f using MvPolynomial.induction_on' with
    | monomial m c =>
      simp only [toInfinity_single_monomial, mapDomain_single, sub_right_comm]
    | add f g hf hg => simp only [single_add, map_add, mapDomain_add, hf, hg]

end KnotComplex

/-- The map induced by an endomorphism `f` of the full knot complex between the spaces spanned by
two sets `P` and `Q` of basis elements: the basis elements outside `Q` are dropped from the values
of `f`.  For regions closed upwards and `f` the differential this is the differential of the
quotient complex `C{S}`; for `f` the identity it is the projection of one quotient complex onto
another. -/
def projection (f : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)) (P Q : Set (G × ℤ)) :
    (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2) :=
  lsubtypeDomain Q ∘ₗ f ∘ₗ lmapDomain (ZMod 2) (ZMod 2) Subtype.val

/-- If no basis element outside `Q` is at once a term of the value of `g` at an element of `P`
and mapped by `f` to a combination meeting `R`, then the composite of the maps that `g` and `f`
induce from the span of `P` to that of `Q` and on to that of `R` is induced by the composite of
`f` and `g`. -/
theorem projection_comp (f g : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2))
    (P Q R : Set (G × ℤ))
    (h : ∀ p ∈ P, ∀ q ∉ Q, ∀ r ∈ R, g (single p 1) q = 0 ∨ f (single q 1) r = 0) :
    projection f Q R ∘ₗ projection g P Q = projection (f ∘ₗ g) P R := by
  classical
  refine Finsupp.lhom_ext fun p c => ?_
  rw [← smul_single_one p c, map_smul, map_smul]
  refine congrArg (c • ·) (Finsupp.ext fun r => ?_)
  show f (mapDomain Subtype.val (subtypeDomain (· ∈ Q) (g (mapDomain Subtype.val (single p 1)))))
      r.1 = f (g (mapDomain Subtype.val (single p 1))) r.1
  have h' := fun q hq => h p.1 p.2 q hq r.1 r.2
  rw [← mapDomain_single (f := Subtype.val) (a := p)] at h'
  generalize g (mapDomain Subtype.val (single p 1)) = w at h' ⊢
  induction w using Finsupp.induction with
  | zero => simp
  | single_add q d u hqu hd ih =>
    have hu : ∀ x ∉ Q, u x = 0 ∨ f (single x 1) r.1 = 0 := fun x hx => by
      rcases eq_or_ne x q with rfl | hxq
      · exact Or.inl (notMem_support_iff.1 hqu)
      · simpa [hxq] using h' x hx
    simp only [subtypeDomain_add, mapDomain_add, map_add, Finsupp.add_apply, ih hu]
    refine congrArg (· + f u r.1) ?_
    by_cases hq : q ∈ Q
    · congr 2
      rw [show subtypeDomain (· ∈ Q) (single q d) = single ⟨q, hq⟩ d from Finsupp.ext fun x =>
        single_apply_left Subtype.val_injective ⟨q, hq⟩ x d, mapDomain_single]
    · have hf : f (single q 1) r.1 = 0 := (h' q hq).resolve_left (by
        simp [notMem_support_iff.1 hqu, hd])
      rw [show subtypeDomain (· ∈ Q) (single q d) = 0 from Finsupp.ext fun x =>
        single_eq_of_ne fun e : x.1 = q => hq (e ▸ x.2), mapDomain_zero, map_zero,
        ← smul_single_one q d, map_smul, Finsupp.smul_apply, hf, smul_zero]
      rfl

/-- The value of a projected map on a basis element. -/
theorem projection_apply_single (f : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2))
    (P Q : Set (G × ℤ)) (p : P) (q : Q) :
    projection f P Q (single p 1) q = f (single p.1 1) q.1 := by
  simp [projection]
  rfl

/-- The basis elements `[x, a]` whose filtration level `(i, j) = (a, a + A x)` lies in `S`. -/
def regionBasis (A : G → ℤ) (S : Set (ℤ × ℤ)) : Set (G × ℤ) :=
  {p | (p.2, p.2 + A p.1) ∈ S}

/-- The linear map `f` between spans of basis elements with gradings `d` and `d'` is homogeneous
of degree `c`. -/
def IsHomogeneous {P Q : Type*} (d : P → ℤ) (d' : Q → ℤ) (c : ℤ)
    (f : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)) : Prop :=
  ∀ p, ∀ q ∈ (f (single p 1)).support, d' q = d p + c

/-- Multiplication by `U` lowers both levels by one. -/
theorem level_le_of_infinityShift_ne_zero (A : G → ℤ) {p q : G × ℤ}
    (h : infinityShift G 1 (single p 1) q ≠ 0) :
    (q.2, q.2 + A q.1) ≤ (p.2, p.2 + A p.1) := by
  simp only [infinityShift, lmapDomain_apply, mapDomain_single] at h
  obtain rfl := (Finsupp.single_apply_ne_zero.1 h).1
  simp only [Prod.mk_le_mk]
  omega

/-- A *graded chain complex of `F₂[U]`-modules with a homogeneous basis over `F₂`*: the vector
space over the field with two elements on a set of indices, each with an integer degree, a
differential of square zero and degree `-1`, and a commuting variable `U` of degree `-2`.

See more: standard textbooks
Convention: over the field with two elements, so without signs; the grading is an integral lift of the relative one; the basis is part of the data, indexed by a subset of a given type. -/
structure GradedUComplex (α : Type*) where
  /-- The indices of the basis. -/
  basis : Set α
  /-- The differential. -/
  differential : Module.End (ZMod 2) (basis →₀ ZMod 2)
  /-- The action of the variable `U`. -/
  U : Module.End (ZMod 2) (basis →₀ ZMod 2)
  /-- The grading of the basis. -/
  grading : basis → ℤ
  /-- The differential squares to zero. -/
  differential_sq : differential ∘ₗ differential = 0
  /-- The variable commutes with the differential. -/
  U_comp_differential : U ∘ₗ differential = differential ∘ₗ U
  /-- The differential lowers the grading by one. -/
  differential_homogeneous : IsHomogeneous grading grading (-1) differential
  /-- The variable lowers the grading by two. -/
  U_homogeneous : IsHomogeneous grading grading (-2) U

/-- The chains of a complex on basis elements. -/
abbrev GradedUComplex.Chain {α : Type*} (P : GradedUComplex α) : Type _ := P.basis →₀ ZMod 2

/-- The complex `C{S}` of a knot complex `C` for a set `S` of levels that is convex in the product
order: the complex of `F₂[U]`-modules spanned by the basis elements `[x, a]` of the full complex
with level `(a, a + A x)` in `S`, whose differential and variable are those of the full complex
followed by dropping what lies outside `S`, and whose grading is the Maslov grading `M x + 2 a`.
For `S` closed upwards, as a set closed upwards is convex, this is the quotient of the full
complex by the subcomplex spanned by the basis elements with level outside `S`; in general it is a
subquotient.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.9
See more: gainullin-knots-complements p.7
See more: ozsvath-szabo-knot-invariants p.26
Convention: the set of levels may be any convex one, for which the complex is a subquotient; those of the first two sources are closed upwards. -/
@[reducible] def region (C : KnotComplex G) (S : Set (ℤ × ℤ)) (hS : S.OrdConnected) :
    GradedUComplex (G × ℤ) where
  basis := regionBasis C.alexander S
  differential := projection (infinityDifferential C.differential) _ _
  U := projection (infinityShift G 1) _ _
  grading p := infinityGrading C.maslov p.1
  differential_sq := by
    rw [projection_comp _ _ _ _ _ (fun p hp q hq r hr => or_iff_not_and_not.2 fun ⟨h₁, h₂⟩ =>
      hq (hS.out hr hp
        ⟨(C.mem_support_infinityDifferential (mem_support_iff.2 h₂)).1,
          (C.mem_support_infinityDifferential (mem_support_iff.2 h₁)).1⟩)),
      C.infinityDifferential_sq]
    simp [projection]
  U_comp_differential := by
    rw [projection_comp _ _ _ _ _ (fun p hp q hq r hr => or_iff_not_and_not.2 fun ⟨h₁, h₂⟩ =>
      hq (hS.out hr hp ⟨level_le_of_infinityShift_ne_zero C.alexander h₂,
        (C.mem_support_infinityDifferential (mem_support_iff.2 h₁)).1⟩)),
      projection_comp _ _ _ _ _ (fun p hp q hq r hr => or_iff_not_and_not.2 fun ⟨h₁, h₂⟩ =>
        hq (hS.out hr hp ⟨(C.mem_support_infinityDifferential (mem_support_iff.2 h₂)).1,
          level_le_of_infinityShift_ne_zero C.alexander h₁⟩)),
      C.infinityShift_comp_infinityDifferential]
  differential_homogeneous p q hq := by
    rw [mem_support_iff, projection_apply_single] at hq
    exact (C.mem_support_infinityDifferential (mem_support_iff.2 hq)).2
  U_homogeneous p q hq := by
    rw [mem_support_iff, projection_apply_single] at hq
    simp only [infinityShift, lmapDomain_apply, mapDomain_single] at hq
    simp only [infinityGrading, (Finsupp.single_apply_ne_zero.1 hq).1]
    ring

/-- The region `max (i, j - s) ≥ 0` of the plane, whose quotient complex is `A⁺ₛ`. -/
def aRegion (s : ℤ) : Set (ℤ × ℤ) :=
  {p | 0 ≤ max p.1 (p.2 - s)}

/-- The region `i ≥ 0` of the plane, whose quotient complex is `B⁺`.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.9
See more: gainullin-knots-complements p.7 -/
def bRegion : Set (ℤ × ℤ) :=
  {p | 0 ≤ p.1}

/-- The region `j ≥ 0` of the plane, whose quotient complex is the other model of `CF⁺` of the
three-sphere.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.9
See more: gainullin-knots-complements p.7 -/
def bRegion' : Set (ℤ × ℤ) :=
  {p | 0 ≤ p.2}

/-- The region of `A⁺ₛ` is closed upwards. -/
theorem isUpperSet_aRegion (s : ℤ) : IsUpperSet (aRegion s) := fun _ _ h ha =>
  le_trans (show (0 : ℤ) ≤ _ from ha) (max_le_max h.1 (Int.sub_le_sub_right h.2 s))

/-- The region of `B⁺` is closed upwards. -/
theorem isUpperSet_bRegion : IsUpperSet bRegion := fun _ _ h ha =>
  le_trans (show (0 : ℤ) ≤ _ from ha) h.1

/-- The region `j ≥ 0` is closed upwards. -/
theorem isUpperSet_bRegion' : IsUpperSet bRegion' := fun _ _ h ha =>
  le_trans (show (0 : ℤ) ≤ _ from ha) h.2

/-- The complex `A⁺ₛ = C{max (i, j - s) ≥ 0}`. -/
abbrev aComplex (C : KnotComplex G) (s : ℤ) : GradedUComplex (G × ℤ) :=
  region C (aRegion s) (isUpperSet_aRegion s).ordConnected

/-- The complex `B⁺ = C{i ≥ 0}`. -/
abbrev bComplex (C : KnotComplex G) : GradedUComplex (G × ℤ) :=
  region C bRegion isUpperSet_bRegion.ordConnected

/-- The complex `C{j ≥ 0}`. -/
abbrev bComplex' (C : KnotComplex G) : GradedUComplex (G × ℤ) :=
  region C bRegion' isUpperSet_bRegion'.ordConnected

/-- The linear map `f` is a chain map of `F₂[U]`-modules between two complexes on basis elements,
homogeneous of degree `c`. -/
def IsGradedChainMap {α : Type*} (P Q : GradedUComplex α) (c : ℤ)
    (f : P.Chain →ₗ[ZMod 2] Q.Chain) : Prop :=
  f ∘ₗ P.differential = Q.differential ∘ₗ f ∧ f ∘ₗ P.U = Q.U ∘ₗ f ∧
    IsHomogeneous P.grading Q.grading c f

/-- Two maps of degree `c` between complexes on basis elements are chain homotopic: their sum is
`H ∂ + ∂ H` for an `F₂[U]`-linear map `H` of degree `c + 1`. -/
def IsHomotopic {α : Type*} (P Q : GradedUComplex α) (c : ℤ) (f g : P.Chain →ₗ[ZMod 2] Q.Chain) :
    Prop :=
  ∃ H : P.Chain →ₗ[ZMod 2] Q.Chain, H ∘ₗ P.U = Q.U ∘ₗ H ∧
    IsHomogeneous P.grading Q.grading (c + 1) H ∧
    f + g = H ∘ₗ P.differential + Q.differential ∘ₗ H

/-- The identity projection of a quotient complex onto a smaller one is a chain map. -/
theorem isGradedChainMap_projection_id (C : KnotComplex G) {S T : Set (ℤ × ℤ)}
    (hS : IsUpperSet S) (hT : IsUpperSet T) (h : T ⊆ S) :
    IsGradedChainMap (region C S hS.ordConnected) (region C T hT.ordConnected) 0
      (projection LinearMap.id _ _) := by
  have hid : ∀ p ∉ regionBasis C.alexander S, ∀ r ∈ regionBasis C.alexander T,
      (LinearMap.id : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] _) (single p 1) r = 0 := fun p hp r hr =>
    single_eq_of_ne fun e => hp (e ▸ h hr)
  refine ⟨?_, ?_, fun p q hq => ?_⟩
  · rw [projection_comp _ _ _ _ _ (fun _ _ q hq r hr => Or.inr (hid q hq r hr)),
      projection_comp _ _ _ _ _ fun _ _ p hp r hr => Or.inr ?_,
      LinearMap.id_comp, LinearMap.comp_id]
    by_contra hne
    exact hp (hT (C.mem_support_infinityDifferential (mem_support_iff.2 hne)).1 hr)
  · rw [projection_comp _ _ _ _ _ (fun _ _ q hq r hr => Or.inr (hid q hq r hr)),
      projection_comp _ _ _ _ _ fun _ _ p hp r hr => Or.inr ?_,
      LinearMap.id_comp, LinearMap.comp_id]
    simp only [infinityShift, lmapDomain_apply, mapDomain_single]
    refine single_eq_of_ne fun e => hp (hT ?_ hr)
    subst e
    simp only [Prod.mk_le_mk]
    omega
  · rw [mem_support_iff, projection_apply_single, LinearMap.id_apply] at hq
    have h' := Finsupp.support_single_subset (mem_support_iff.2 hq)
    rw [Finset.mem_singleton] at h'
    simp [h']

/-- The chain map `vₛ : A⁺ₛ → B⁺`: the projection, which kills the basis elements with `i < 0`.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.9
See more: gainullin-knots-complements p.7 -/
def verticalMap (C : KnotComplex G) (s : ℤ) :
    {f : (aComplex C s).Chain →ₗ[ZMod 2] (bComplex C).Chain //
      IsGradedChainMap (aComplex C s) (bComplex C) 0 f} :=
  ⟨projection LinearMap.id _ _,
    isGradedChainMap_projection_id C (isUpperSet_aRegion s) isUpperSet_bRegion fun _ hp =>
      le_trans (show (0 : ℤ) ≤ _ from hp) (le_max_left _ _)⟩

/-- The linear map `e` between complexes of `F₂[U]`-modules is an equivariant *chain homotopy
equivalence* that preserves the grading: it is a homogeneous `F₂[U]`-linear chain map of degree
zero, and there is such a map back whose two composites with it are chain homotopic to the
identities by `F₂[U]`-linear maps of degree one. -/
def IsHomotopyEquiv {α : Type*} (P Q : GradedUComplex α) (e : P.Chain →ₗ[ZMod 2] Q.Chain) : Prop :=
  IsGradedChainMap P Q 0 e ∧
  ∃ e' : Q.Chain →ₗ[ZMod 2] P.Chain,
    IsGradedChainMap Q P 0 e' ∧
    IsHomotopic Q Q 0 (e ∘ₗ e') LinearMap.id ∧
    IsHomotopic P P 0 (e' ∘ₗ e) LinearMap.id

/-- The complex `C{i = 0}`, which computes the hat version of the Floer homology of the
three-manifold that contains the knot. -/
abbrev hatComplex (C : KnotComplex G) : GradedUComplex (G × ℤ) :=
  region C (Prod.fst ⁻¹' {0}) (Set.ordConnected_singleton.preimage_mono monotone_fst)

/-- The homology of `C{i = 0}` is that of the hat complex of the three-sphere, moved to the degree
`d`: one copy of `F₂`, in this degree.  That is, some cycle of degree `d` is not a boundary, and
every cycle is a boundary or differs from this one by a boundary.  For knots in the three-sphere `d`
is zero, for those in the Poincaré sphere it is `2` or `-2`, by its orientation. -/
def KnotComplex.HasSphereHomology (C : KnotComplex G) (d : ℤ) : Prop :=
  ∃ c ∈ supported (ZMod 2) (ZMod 2) {p | (hatComplex C).grading p = d},
    (hatComplex C).differential c = 0 ∧ c ∉ LinearMap.range (hatComplex C).differential ∧
      ∀ z, (hatComplex C).differential z = 0 → z ∈ LinearMap.range (hatComplex C).differential ∨
        z - c ∈ LinearMap.range (hatComplex C).differential

/-- The linear map `e` is a *flip equivalence* of the knot complex `C`: a graded `F[U]`-equivariant
chain homotopy equivalence from `C{j ≥ 0}` to `C{i ≥ 0}`.  For a knot in a homology sphere `Y` both
complexes compute `CF⁺(Y)`, so Heegaard moves induce such a map, the canonical equivalence of the
sources.  Over the three-sphere every flip equivalence is chain homotopic to it.  Over other
manifolds, such as the Brieskorn sphere `Σ(2, 3, 7)`, there can be several classes, and the complex
`C` alone does not tell which of them is the canonical one.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.9 ; ozsvath-szabo-knot-floer-integer-surgeries p.10
See more: gainullin-knots-complements p.7
Convention: any equivalence, as in the second source; the canonical one of the first, induced by Heegaard moves and not explicit, is among them, and for knots in the three-sphere the only one up to homotopy (and sign, absent over F₂). -/
structure IsFlipEquivalence (C : KnotComplex G)
    (e : ((region C bRegion' isUpperSet_bRegion'.ordConnected).basis →₀ ZMod 2) →ₗ[ZMod 2]
      ((region C bRegion isUpperSet_bRegion.ordConnected).basis →₀ ZMod 2)) : Prop where
  /-- It is a graded equivariant chain homotopy equivalence. -/
  isHomotopyEquiv : IsHomotopyEquiv (bComplex' C) (bComplex C) e

/-- The linear map `e` is *the* flip equivalence of the knot complex `C`, which is determined up to
chain homotopy: every other one is chain homotopic to it by an equivariant map of degree one.  The
ambient manifold of the knot has the Floer homology of the three-sphere, up to a shift of the
degree, as far as `C{i = 0}` tells; over such a manifold every flip equivalence is canonical, the
one induced by Heegaard moves among them.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.9
See more: gainullin-knots-complements p.7
Convention: the setting is knots in the three-sphere or another homology sphere that is an L-space: there canonical (up to sign, absent over F₂) is unique up to homotopy, as is the map induced by Heegaard moves. Any map in its class has the property; complexes with several classes have no canonical map. -/
def _root_.FurtherNotions.KnotFloer.IsCanonicalFlip (C : KnotComplex G)
    (e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain) : Prop :=
  IsHomotopyEquiv (bComplex' C) (bComplex C) e ∧
    (∀ e', IsHomotopyEquiv (bComplex' C) (bComplex C) e' →
      IsHomotopic (bComplex' C) (bComplex C) 0 e e') ∧
      ∃ d, C.HasSphereHomology d

/-- The flip equivalences of the knot complex `C`. -/
abbrev FlipEquivalence (C : KnotComplex G) : Type _ :=
  {e : ((region C bRegion' isUpperSet_bRegion'.ordConnected).basis →₀ ZMod 2) →ₗ[ZMod 2]
    ((region C bRegion isUpperSet_bRegion.ordConnected).basis →₀ ZMod 2) // IsFlipEquivalence C e}

/-- The complexes `C{j ≥ 0}` and `C{i ≥ 0}` of `C` have exactly one graded `F[U]`-equivariant
chain homotopy equivalence from the first to the second up to homotopy, as for a knot in the
three-sphere: the homology of `C{i = 0}` is that of the three-sphere up to a shift of the degree,
there is such an equivalence, and every one is chain homotopic to it by an equivariant map of
degree one.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.9
Convention: the setting is knots in the three-sphere, where `C{i ≥ 0}` computes one tower, so canonical (up to sign, absent over F₂) is the same as unique up to homotopy; knots in manifolds with larger Floer homology and abstract complexes with several classes are not covered. -/
def HasFlipEquivalence (C : KnotComplex G) : Prop :=
  ∃ e, FurtherNotions.KnotFloer.IsCanonicalFlip C e

/-- A complex with exactly one flip equivalence up to homotopy gives that equivalence. -/
@[coe]
def HasFlipEquivalence.toFlipEquivalence {C : KnotComplex G} (hC : HasFlipEquivalence C) :
    FlipEquivalence C :=
  ⟨hC.choose, ⟨hC.choose_spec.1⟩⟩

/-- That equivalence is canonical. -/
theorem HasFlipEquivalence.isCanonicalFlip {C : KnotComplex G} (hC : HasFlipEquivalence C) :
    FurtherNotions.KnotFloer.IsCanonicalFlip C hC.toFlipEquivalence.1 :=
  hC.choose_spec

/-- A complex with exactly one flip equivalence up to homotopy may be given in place of that
equivalence. -/
instance HasFlipEquivalence.coeFlipEquivalence (C : KnotComplex G) :
    CoeOut (HasFlipEquivalence C) (FlipEquivalence C) :=
  ⟨HasFlipEquivalence.toFlipEquivalence⟩

/-- The chain homotopy equivalence from `C{j ≥ 0}` to `C{i ≥ 0}` of a knot complex that has
exactly one up to homotopy: it is graded and `F[U]`-equivariant, and every map with these
properties is chain homotopic to it by an equivariant map of degree one.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.9
See more: gainullin-knots-complements p.7
Convention: any representative of the one homotopy class is chosen, the sources' being induced by Heegaard moves and not explicit; complexes with several classes are not covered, those of knots in the three-sphere having one. -/
def flipEquivalence (C : KnotComplex G) (hC : HasFlipEquivalence C) : FlipEquivalence C :=
  hC.toFlipEquivalence

/-- Every flip equivalence is chain homotopic to the chosen one. -/
theorem isHomotopic_flipEquivalence (C : KnotComplex G) (hC : HasFlipEquivalence C)
    (e : FlipEquivalence C) :
    IsHomotopic (bComplex' C) (bComplex C) 0 (flipEquivalence C hC).1 e.1 :=
  hC.choose_spec.2.1 e.1 e.2.1

/-- Multiplication by `U ^ s` read from `A⁺ₛ` to `C{j ≥ 0}`, which is the projection onto
`C{j ≥ s}` followed by its identification with `C{j ≥ 0}`, is a chain map of degree `-2 s`. -/
theorem isGradedChainMap_projection_shift (C : KnotComplex G) (s : ℤ) :
    IsGradedChainMap (aComplex C s) (bComplex' C) (-(2 * s))
      (projection (infinityShift G s) _ _) := by
  have hs : ∀ p ∉ regionBasis C.alexander (aRegion s), ∀ r ∈ regionBasis C.alexander bRegion',
      infinityShift G s (single p 1) r = 0 := fun p hp r hr => by
    simp only [infinityShift, lmapDomain_apply, mapDomain_single]
    refine single_eq_of_ne fun e => hp ?_
    subst e
    exact le_max_of_le_right (le_trans (show (0 : ℤ) ≤ _ from hr) (by simp only; omega))
  refine ⟨?_, ?_, fun p q hq => ?_⟩
  · rw [projection_comp _ _ _ _ _ (fun _ _ q hq r hr => Or.inr (hs q hq r hr)),
      projection_comp _ _ _ _ _ fun _ _ p hp r hr => Or.inr ?_,
      C.infinityShift_comp_infinityDifferential]
    by_contra hne
    exact hp (isUpperSet_bRegion' (C.mem_support_infinityDifferential (mem_support_iff.2 hne)).1 hr)
  · rw [projection_comp _ _ _ _ _ (fun _ _ q hq r hr => Or.inr (hs q hq r hr)),
      projection_comp _ _ _ _ _ fun _ _ p hp r hr => Or.inr ?_]
    · congr 1
      exact Finsupp.lhom_ext fun p c => by
        simp [infinityShift, sub_right_comm]
    · simp only [infinityShift, lmapDomain_apply, mapDomain_single]
      refine single_eq_of_ne fun e => hp (isUpperSet_bRegion' ?_ hr)
      subst e
      simp only [Prod.mk_le_mk]
      omega
  · rw [mem_support_iff, projection_apply_single] at hq
    simp only [infinityShift, lmapDomain_apply, mapDomain_single] at hq
    have h' := Finsupp.support_single_subset (mem_support_iff.2 hq)
    rw [Finset.mem_singleton] at h'
    simp only [infinityGrading, h']
    ring

/-- The composite of two graded chain maps is one, the degrees adding. -/
theorem IsGradedChainMap.comp {α : Type*} {P Q R : GradedUComplex α} {c d : ℤ}
    {f : Q.Chain →ₗ[ZMod 2] R.Chain} {g : P.Chain →ₗ[ZMod 2] Q.Chain}
    (hf : IsGradedChainMap Q R d f) (hg : IsGradedChainMap P Q c g) :
    IsGradedChainMap P R (c + d) (f ∘ₗ g) := by
  refine ⟨?_, ?_, fun p r hr => ?_⟩
  · rw [LinearMap.comp_assoc, hg.1, ← LinearMap.comp_assoc, hf.1, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, hg.2.1, ← LinearMap.comp_assoc, hf.2.1, LinearMap.comp_assoc]
  · classical
    rw [LinearMap.comp_apply, ← Finsupp.sum_single (g (single p 1)), map_finsuppSum] at hr
    obtain ⟨q, hq, hr⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hr)
    rw [← smul_single_one q, map_smul] at hr
    have := hf.2.2 q r (Finsupp.support_smul hr)
    have := hg.2.2 p q hq
    omega

/-- A chain homotopy equivalence after a graded chain map is a graded chain map of the same
degree. -/
theorem IsHomotopyEquiv.comp {α : Type*} {P Q R : GradedUComplex α} {c : ℤ}
    {e : Q.Chain →ₗ[ZMod 2] R.Chain} (he : IsHomotopyEquiv Q R e)
    {g : P.Chain →ₗ[ZMod 2] Q.Chain} (hg : IsGradedChainMap P Q c g) :
    IsGradedChainMap P R (c + 0) (e ∘ₗ g) :=
  he.1.comp hg

/-- The chain map `hₛ : A⁺ₛ → B⁺`: the projection onto `C{j ≥ s}`, followed by multiplication by
`U ^ s`, which identifies it with `C{j ≥ 0}`, followed by the chain homotopy equivalence `e` from
`C{j ≥ 0}` to `C{i ≥ 0}`.  It has degree `-2 s`.  For a knot in the three-sphere any two such maps
`e` are chain homotopic, so that `hₛ` is determined up to homotopy.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.9
See more: gainullin-knots-complements p.7
Convention: the chain homotopy equivalence is the argument `e`. The sources mean the canonical one, induced by Heegaard moves and not explicit; for knots in the three-sphere every `e` is chain homotopic to it, in other homology spheres `e` has to be chosen so. -/
def horizontalMap (C : KnotComplex G) (s : ℤ) (e : FlipEquivalence C) :
    {f : (aComplex C s).Chain →ₗ[ZMod 2] (bComplex C).Chain //
      IsGradedChainMap (aComplex C s) (bComplex C) (-(2 * s)) f} :=
  ⟨e.1 ∘ₗ projection (infinityShift G s) _ _,
    add_zero (-(2 * s)) ▸ e.2.1.comp (isGradedChainMap_projection_shift C s)⟩

/-- The basis of the mapping cone of `D : ⊕ₙ (n, A⁺_{s n}) → ⊕ₙ (n, B⁺)`: the labelled basis
elements of the source, then those of the target. -/
abbrev ConeBasis (C : KnotComplex G) (s : ℤ → ℤ) : Type _ :=
  (Σ n : ℤ, regionBasis C.alexander (aRegion (s n))) ⊕ (ℤ × regionBasis C.alexander bRegion)

/-- The inclusion of the copy of `A⁺_{s n}` with the label `n` in the mapping cone. -/
def coneInclA (C : KnotComplex G) (s : ℤ → ℤ) (n : ℤ) :
    (aComplex C (s n)).Chain →ₗ[ZMod 2] (ConeBasis C s →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) fun p => Sum.inl ⟨n, p⟩

/-- The inclusion of the copy of `B⁺` with the label `n` in the mapping cone. -/
def coneInclB (C : KnotComplex G) (s : ℤ → ℤ) (n : ℤ) :
    (bComplex C).Chain →ₗ[ZMod 2] (ConeBasis C s →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) fun p => Sum.inr (n, p)

/-- The differential of the mapping cone of `D : ⊕ₙ (n, A⁺_{s n}) → ⊕ₙ (n, B⁺)`, where `D` sends
`a` with the label `n` to `v_{s n} a` with the label `n` plus `h_{s n} a` with the label
`n + step`: it is the differential of the complex in every copy, plus `D`.  With `s n = n` and
`step` the surgery coefficient this is the cone `X⁺` of all structures at once; with
`s n = ⌊(i + p n) / q⌋` and `step = 1` it is the cone of the structure `i` for the coefficient
`p / q`, which for `q = 1` is the summand of the labels congruent to `i`.

The maps `h` end in the chain homotopy equivalence `e` from `C{j ≥ 0}` to `C{i ≥ 0}`, which may be
any; that of the sources is induced by Heegaard moves.  Homotopic equivalences give isomorphic cones,
and for a knot in the three-sphere all of them are homotopic, so that there the cone is that of the
sources whichever is taken.  The variable of the cone is `KnotFloer.coneU` and its grading
`KnotFloer.coneGrading`.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.25
See more: gainullin-knots-complements p.8
Convention: the equivalence at the end of `h` is an argument, any: the sources' is not explicit, and for knots in the three-sphere all are homotopic, giving isomorphic cones. The labels are arguments too: `X⁺(n)` is `s k = k`, `step = n`, and `X⁺_{i,p/q}` is `s k = ⌊(i + p k)/q⌋`, `step = 1`. Signs are absent, the coefficients being the field with two elements. -/
def coneDifferential (C : KnotComplex G) (e : FlipEquivalence C) (s : ℤ → ℤ) (step : ℤ) :
    (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] (ConeBasis C s →₀ ZMod 2) :=
  linearCombination (ZMod 2) <| Sum.elim
    (fun p : Σ n : ℤ, regionBasis C.alexander (aRegion (s n)) =>
      coneInclA C s p.1 ((aComplex C (s p.1)).differential (single p.2 1)) +
      coneInclB C s p.1 ((verticalMap C (s p.1)).1 (single p.2 1)) +
      coneInclB C s (p.1 + step) ((horizontalMap C (s p.1) e).1 (single p.2 1)))
    fun p : ℤ × regionBasis C.alexander bRegion =>
      coneInclB C s p.1 ((bComplex C).differential (single p.2 1))

/-- The action of `U` on the mapping cone, that of the quotient complex in every copy. -/
def coneU (C : KnotComplex G) (s : ℤ → ℤ) :
    (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] (ConeBasis C s →₀ ZMod 2) :=
  linearCombination (ZMod 2) <| Sum.elim
    (fun p : Σ n : ℤ, regionBasis C.alexander (aRegion (s n)) =>
      coneInclA C s p.1 ((aComplex C (s p.1)).U (single p.2 1)))
    fun p : ℤ × regionBasis C.alexander bRegion =>
      coneInclB C s p.1 ((bComplex C).U (single p.2 1))

/-- The varying part of the constant added to the Maslov grading on the copy with the label `n`:
it grows by `2 s n` from `n` to `n + step` and is zero at the label congruent to `n` that lies
between `0`, included, and `step`. -/
def coneShift (s : ℤ → ℤ) (step n : ℤ) : ℤ :=
  2 * ((∑ k ∈ Finset.Ico 0 (n.fdiv step), s (n.fmod step + step * k)) -
    ∑ k ∈ Finset.Ico (n.fdiv step) 0, s (n.fmod step + step * k))

/-- The relative grading of the mapping cone whose map `h` changes the label by `step`: on every
copy the Maslov grading shifted by a constant, chosen so that every `v` and every `h` lowers it by
one, for `step ≠ 0`.  The constants are normalised at the label `r` between `0`, included, and
`step` of each class: the copy of `B⁺` with the label `r` is shifted by `-1` for positive `step`
and not at all for negative `step`.  With the labels themselves for `s` and `step` the surgery
coefficient these are the degrees of the source on `X⁺(n)` and on `X⁺(-n)`.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.24 ; ozsvath-szabo-knot-floer-integer-surgeries p.25
See more: gainullin-knots-complements p.8
Convention: relative, one free constant on each class of labels modulo `step`; fixed as in the first source for integer labels, while the cone of `p / q` is not normalised by correction terms. Meant for `step ≠ 0`; at `step = 0`, outside the sources, `h` need not lower the degree by one. -/
def coneGrading (C : KnotComplex G) (s : ℤ → ℤ) (step : ℤ) : ConeBasis C s → ℤ :=
  Sum.elim
    (fun p => (aComplex C (s p.1)).grading p.2 + coneShift s step p.1 + if step < 0 then 1 else 0)
    fun p => (bComplex C).grading p.2 + coneShift s step p.1 - 1 + if step < 0 then 1 else 0

end KnotFloer

end
