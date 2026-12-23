import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.RingTheory.Length

universe u

open CategoryTheory Order MonoidalCategory MonObj

noncomputable section

namespace AlgebraicGeometry

/-- A correspondence `T = (α, β) : X ← Y → X'` between `k`-schemes: an integral `k`-scheme `Y` with
finite surjective `k`-morphisms `α : Y → X`, `β : Y → X'`; the many-valued map `P ↦ {β(Q)}`,
`Q ∈ α⁻¹(P)`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 8.1.1.
Catalogue: nt-def-correspondence-between-algebraic-curves. -/
structure Correspondence (k : Type u) [Field k] (X X' : Scheme.{u}) [X.Over (Spec (.of k))]
    [X'.Over (Spec (.of k))] where
  /-- The curve `Y`. -/
  Y : Scheme.{u}
  /-- `Y` is a `k`-scheme. -/
  [over : Y.Over (Spec (.of k))]
  /-- `Y` is integral. -/
  [isIntegral : IsIntegral Y]
  /-- The leg `α : Y → X`. -/
  α : Y ⟶ X
  /-- The leg `β : Y → X'`. -/
  β : Y ⟶ X'
  /-- `α` is a `k`-morphism. -/
  [isOver_α : α.IsOver (Spec (.of k))]
  /-- `β` is a `k`-morphism. -/
  [isOver_β : β.IsOver (Spec (.of k))]
  /-- `α` is finite. -/
  [isFinite_α : IsFinite α]
  /-- `α` is surjective. -/
  [surjective_α : Surjective α]
  /-- `β` is finite. -/
  [isFinite_β : IsFinite β]
  /-- `β` is surjective. -/
  [surjective_β : Surjective β]

attribute [instance] Correspondence.over Correspondence.isIntegral Correspondence.isOver_α
  Correspondence.isOver_β Correspondence.isFinite_α Correspondence.surjective_α
  Correspondence.isFinite_β Correspondence.surjective_β

namespace Scheme

/-- The multiplicity `e_x(f) = length O_{X,x}/m_{f(x)} O_{X,x}` of `x` in the fibre of `f` over
`f(x)` (the ramification index; `0` if the length is infinite).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Sutherland, 18.785 Number Theory I, Lecture 6.
Catalogue: nt-con-divisor-map-induced-by-a-correspondence. -/
def Hom.ramificationIdx {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : ℕ :=
  (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
    (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)).toNat

/-- The pullback `f^* D = Σ_x e_x(f) D(f x) · x` of a cycle along a finite morphism.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Sutherland, 18.785 Number Theory I, Lecture 6.
Catalogue: nt-con-divisor-map-induced-by-a-correspondence. -/
def Hom.pullbackCycle {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] (D : AlgebraicCycle Y ℤ) :
    AlgebraicCycle X ℤ where
  toFun x := (f.ramificationIdx x : ℤ) * D (f x)
  supportWithinDomain' := by simp only [Function.support_mul, Set.subset_univ]
  supportLocallyFiniteWithinDomain' x _ := by
    obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain' (f x) trivial
    exact ⟨f ⁻¹' t, f.continuous.continuousAt.preimage_mem_nhds ht,
      (f.finite_preimage hfin).subset fun z hz ↦ ⟨hz.1, right_ne_zero_of_mul hz.2⟩⟩

end Scheme

namespace Correspondence

variable {k : Type u} [Field k] {X X' : Scheme.{u}} [X.Over (Spec (.of k))] [X'.Over (Spec (.of k))]

/-- The graph `X ← Γ_f → X'` of a finite surjective `k`-morphism `f`, with `Γ_f` identified with `X`
by the first projection: `α = 𝟙`, `β = f`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Sutherland, 18.785 Number Theory I, Lecture 6.
Catalogue: nt-con-a-morphism-viewed-as-a-correspondence-via-its-graph. -/
def ofHom [IsIntegral X] (f : X ⟶ X') [f.IsOver (Spec (.of k))] [IsFinite f] [Surjective f] :
    Correspondence k X X' where
  Y := X
  α := 𝟙 X
  β := f

/-- The transpose `X' ← Y → X` of `X ← Y → X'`: the two legs are swapped.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 8.1.1.
Catalogue: nt-def-transpose-correspondence-2. -/
def transpose (T : Correspondence k X X') : Correspondence k X' X where
  Y := T.Y
  α := T.β
  β := T.α

/-- The map on cycles `T_* = β_* ∘ α^*`: a point `P` goes to `Σ β(Q)` over `Q ∈ α⁻¹(P)` with
multiplicity (pushforward weighted by residue degrees, codimension preserved).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 8.1.1.
Catalogue: nt-con-divisor-map-induced-by-a-correspondence. -/
def divisorMap (T : Correspondence k X X') (D : AlgebraicCycle X ℤ) : AlgebraicCycle X' ℤ :=
  AlgebraicCycle.map T.β coheight coheight (T.α.pullbackCycle D)

end Correspondence

namespace Scheme

/-- The divisor group `Div(X)`: cycles supported on points of codimension one.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Sutherland, 18.785 Number Theory I, Lecture 6.
Catalogue: nt-def-jacobian-divisor-class-group-of-degree-0. -/
def divisors (X : Scheme.{u}) : AddSubgroup (AlgebraicCycle X ℤ) where
  carrier := {D | ∀ x, D x ≠ 0 → coheight x = 1}
  add_mem' {D E} hD hE x h := by
    by_cases hx : D x = 0
    · exact hE x (by
        simpa only [ne_eq, Function.locallyFinsuppWithin.coe_add, Pi.add_apply, hx, zero_add]
          using h)
    · exact hD x hx
  zero_mem' x h := by
    simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, ne_eq,
      not_true_eq_false] at h
  neg_mem' {D} hD x h := hD x (by
    simpa only [ne_eq, Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply, neg_eq_zero] using h)

/-- The degree `deg D = Σ_x D(x) [κ(x) : k]` of a cycle on a quasi-compact `k`-scheme.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Sutherland, 18.785 Number Theory I, Lecture 6.
Catalogue: nt-def-jacobian-divisor-class-group-of-degree-0. -/
def degree (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [CompactSpace X] :
    AlgebraicCycle X ℤ →+ ℤ where
  toFun D := ∑ᶠ x, D x * ((X ↘ Spec (.of k)).residueDegree x : ℤ)
  map_zero' := by
    simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, zero_mul, finsum_zero]
  map_add' D E := by
    have h (F : AlgebraicCycle X ℤ) :
        (Function.support fun x ↦ F x * ((X ↘ Spec (.of k)).residueDegree x : ℤ)).Finite :=
      (F.locallyFiniteSupport.finite_inter_support_of_isCompact isCompact_univ).subset
        fun x hx ↦ ⟨Set.mem_univ x, left_ne_zero_of_mul hx⟩
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, add_mul]
    exact finsum_add_distrib (h D) (h E)

/-- The degree-zero divisors `Div⁰(X)`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Sutherland, 18.785 Number Theory I, Lecture 6.
Catalogue: nt-def-jacobian-divisor-class-group-of-degree-0. -/
def degreeZeroDivisors (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [CompactSpace X] : AddSubgroup (AlgebraicCycle X ℤ) :=
  X.divisors ⊓ (degree k X).ker

/-- The principal divisors `div(f) = Σ_x ord_x(f) x`, `f ∈ k(X)^×`, of an integral locally
Noetherian scheme.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Sutherland, 18.785 Number Theory I, Lecture 6.
Catalogue: nt-def-jacobian-divisor-class-group-of-degree-0. -/
def principalDivisors (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] :
    AddSubgroup (AlgebraicCycle X ℤ) :=
  AddSubgroup.closure {D | ∃ f : X.functionField, f ≠ 0 ∧ ∀ x, D x = ord f x}

/-- `J(X) = Div⁰(X) / Prin(X)`, the group of degree-zero divisor classes (`Pic⁰(X)`).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Sutherland, 18.785 Number Theory I, Lecture 6.
Catalogue: nt-def-jacobian-divisor-class-group-of-degree-0. -/
abbrev PicZero (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [CompactSpace X]
    [IsIntegral X] [IsLocallyNoetherian X] : Type u :=
  degreeZeroDivisors k X ⧸ (principalDivisors X).addSubgroupOf (degreeZeroDivisors k X)

end Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [CompactSpace X]
  [IsIntegral X] [IsLocallyNoetherian X]

/-- `φ` is the endomorphism of `J(X)` defined by `T`: `φ [D] = [T_* D]` for `D ∈ Div⁰(X)`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 8.1.1.
Catalogue: nt-def-ring-of-correspondences. -/
def Correspondence.IsInducedEndo (T : Correspondence k X X)
    (φ : AddMonoid.End (Scheme.PicZero k X)) : Prop :=
  ∀ (D : Scheme.degreeZeroDivisors k X) (h : T.divisorMap D ∈ Scheme.degreeZeroDivisors k X),
    φ (QuotientAddGroup.mk D) = QuotientAddGroup.mk ⟨T.divisorMap D, h⟩

variable (k X) in
/-- The ring of correspondences `A(X)`: the subring of `End(J(X))` whose generators are the maps defined by
correspondences `X ← Y → X`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), §10.
See more: Sutherland, 18.785 Number Theory I, Lecture 6.
Catalogue: nt-def-ring-of-correspondences. -/
def Scheme.ringOfCorrespondences : Subring (AddMonoid.End (Scheme.PicZero k X)) :=
  Subring.closure {φ | ∃ T : Correspondence k X X, T.IsInducedEndo φ}

end AlgebraicGeometry
