import Canon.Jacobi.Glue
import Canon.Jacobi.WheelDiagram
import Canon.Jacobi.Algebra
import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.Jacobi.DiffOpLink
import Canon.RingTheory.GradedCompletionExp
import Canon.NumberTheory.ModifiedBernoulli
import Mathlib.Algebra.CharP.Invertible

/-!
# The diagrammatic differential operators and the wheeling map

An open Jacobi diagram `C` acts on diagrams with free legs by gluing all its legs to legs of one
colour: this is the diagrammatic differential operator `∂_C`. The sum over the ways of gluing,
`Jacobi.TangleDiagram.diffOp`, gives its value on a diagram; it respects the relations between
diagrams, and so defines `∂_C` on the spaces of diagrams, linearly in `C`. The wheels element `Ω`
is the exponential, in the degree completion of the algebra `B` of open diagrams, of the series
of the wheels `Jacobi.wheel` with the modified Bernoulli numbers as coefficients, and the wheeling
map `∂_Ω` is the operator of `Ω`.

## Main definitions

* `Jacobi.diffOp k s hs`: the operator `(C, D) ↦ ∂_C D`, bilinear, on the spaces of diagrams.
* `Jacobi.wheelsElement k`: the wheels element `Ω`.
* `Jacobi.wheelsOperator k s hs n`: the operator of the terms of `Ω` of degree at most `n`.
* `Jacobi.wheelingMap k s hs`: the wheeling map `∂_Ω`.
-/

namespace Jacobi

/-- The diagrammatic differential operators, as a bilinear map: `diffOp k s hs C` is the
operator `∂_C` of an element `C` of the space of open diagrams, acting on the space of diagrams
with sites `S` of the kinds `κ`, through the legs at the site `s`, which is a free colour. On
the classes of two diagrams its value is `Jacobi.TangleDiagram.diffOp`: every leg of the first
diagram is attached to a leg of the second placed at `s`, in each possible way, and the results
with a leg on every connected component are added up. For one site of kind asterisk this is the
operator `∂_C` on the space `B` of open diagrams, extended by linearity in `C`.

See more: cdm-vassiliev-book p.326, cdm-vassiliev-book p.337

Convention: the empty diagram `C` acts as the identity, also on the empty diagram `D`: the only case where `D` has no more legs in all than `C` and the value is not zero; so the operator of a series with constant term 1 fixes the unit. A gluing that closes a circle is not counted. -/
noncomputable def diffOp (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type}
    {κ : S → SiteKind} (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) :
    OpenSpace k →ₗ[k] TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  TangleSpace.lift
    (fun C => TangleSpace.lift (fun D => C.diffOp k κ s D)
      (fun _ _ h => TangleDiagram.diffOp_iso_right C k κ s h)
      (fun D v _ _ hij => TangleDiagram.diffOp_swapSlots_right C D k κ s v hij)
      (fun D v w hD hvw => TangleDiagram.diffOp_ihx_right C D k κ s v w hD hvw)
      (fun D t l₁ l₂ p q hpq ht hl =>
        TangleDiagram.diffOp_stu C D k κ s hs t l₁ l₂ p q hpq ht hl)
      (fun D t ℓ ht hℓ => TangleDiagram.diffOp_link C D k κ s t ℓ ht hℓ))
    (fun _ _ h => TangleSpace.hom_ext fun D => by
      rw [TangleSpace.lift_of, TangleSpace.lift_of]
      exact TangleDiagram.diffOp_iso_left k κ s h D)
    (fun C v _ _ hij => TangleSpace.hom_ext fun D => by
      rw [TangleSpace.lift_of, LinearMap.neg_apply, TangleSpace.lift_of]
      exact TangleDiagram.diffOp_swapSlots_left C D k κ s v hij)
    (fun C v w hC hvw => TangleSpace.hom_ext fun D => by
      rw [TangleSpace.lift_of, LinearMap.add_apply, TangleSpace.lift_of, TangleSpace.lift_of]
      exact TangleDiagram.diffOp_ihx_left C D k κ s v w hC hvw)
    (fun _ _ _ _ _ _ _ hs _ => absurd hs (by simp))
    (fun _ _ _ hs _ => absurd hs (by simp))

/-- On the classes of two diagrams the operator is given by gluing the first into the second. -/
@[simp]
theorem diffOp_of_of (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type}
    {κ : S → SiteKind} (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) (C : TangleDiagram Unit)
    (D : TangleDiagram S) :
    diffOp k s hs (TangleSpace.of k _ C) (TangleSpace.of k κ D) = C.diffOp k κ s D := by
  rw [diffOp, TangleSpace.lift_of, TangleSpace.lift_of]

/-- The wheels element `Ω = exp (∑ b_{2n} w_{2n})` in the degree completion of the algebra `B`
of open Jacobi diagrams over a field `k` of characteristic zero, where `b_{2n}` are the modified
Bernoulli numbers, `w_{2n}` is the wheel with `2n` spokes, and powers and the exponential are
taken for the product of `B`, the disjoint union. The wheel `w_m` has degree `m`, so the series
in the exponent has the term `b_m w_m` in each degree `m`, which is zero unless `m` is even and
positive.

See more: cdm-vassiliev-book p.326, bar-natan-le-thurston-wheels p.5

Convention: the series under the exponential has a term b_m w_m in every degree m, the degree of the wheel w_m; the modified Bernoulli numbers b_0 and b_m for odd m are zero, so it is the series of the terms b_2n w_2n with n ≥ 1. -/
noncomputable def wheelsElement (k : Type*) [Field k] [CharZero k] :
    GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
  GradedCompletion.exp
    ⟨PowerSeries.mk fun m => algebraMap ℚ k (modifiedBernoulli m) • wheel k m, fun m => by
      rw [PowerSeries.coeff_mk]
      exact Submodule.smul_mem _ _ (wheel_mem_degreePart k m)⟩

/-- The operator of the terms of degree at most `n` of the wheels element `Ω`, acting on the
diagrams with sites `S` through the legs at the free colour `s`: the sum of the operators
`∂_{Ω_d}` of the terms `Ω_d` of degree `d ≤ n`. -/
noncomputable def wheelsOperator (k : Type*) [Field k] [CharZero k] {S : Type}
    {κ : S → SiteKind} (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) (n : ℕ) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  ∑ d ∈ Finset.range (n + 1), diffOp k s hs (GradedCompletion.component _ d (wheelsElement k))

/-- The wheeling map `∂_Ω`: the wheels element `Ω`, applied as a diagrammatic differential
operator to the diagrams with sites `S` of the kinds `κ`, through the legs at the site `s`,
which is a free colour. A diagram `D` with `n` legs at `s` goes to the sum of `∂_{Ω_d} D` over
the terms `Ω_d` of `Ω` of degree `d ≤ n`; the term of degree `d` is a combination of products
of wheels with `d` legs in all, so the terms of higher degree have more legs than `D` has at
`s` and do not act on it. For open diagrams (one colour) this is the wheeling map of the
space `B`.

See more: cdm-vassiliev-book p.327, bar-natan-le-thurston-wheels p.5, cdm-vassiliev-book p.337

Convention: the sum over the terms of the series stops at the degree equal to the number of legs at s, the later terms acting by zero; the site s has the kind asterisk or circled asterisk, the other sites are arbitrary. -/
noncomputable def wheelingMap (k : Type*) [Field k] [CharZero k] {S : Type}
    {κ : S → SiteKind} (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  TangleSpace.lift
    (fun D => wheelsOperator k s hs (D.numLegs s) (TangleSpace.of k κ D))
    (fun D E h => by
      obtain ⟨f, g, hg, hl⟩ := id h
      have hn : E.numLegs s = D.numLegs s := by
        have := (SiteKind.SameLegs.perm (hl s)).length_eq
        rwa [List.length_map] at this
      rw [hn, TangleSpace.of_iso h])
    (fun D v i j hij => by
      rw [TangleSpace.of_swapSlots D v hij, map_neg]
      rfl)
    (fun D v w hD hvw => by
      rw [TangleSpace.of_ihx D hD hvw, map_add]
      rfl)
    (fun D t l₁ l₂ p q hpq ht hl => by
      have hts : t ≠ s := by
        rintro rfl
        rcases hs with hs | hs <;> rcases ht with ht | ht <;> rw [hs] at ht <;> cases ht
      have hq : q ∉ D.legs s := fun h =>
        D.legs_disjoint t s hts (by rw [hl]; simp) h
      have h1 : (D.fuse p q hpq).numLegs s = D.numLegs s :=
        TangleDiagram.numLegs_fuse_of_notMem D p q hpq s hq
      have h2 : (D.permLegs (Equiv.swap p q)).numLegs s = D.numLegs s :=
        List.length_map _
      rw [h1, h2, TangleSpace.of_stu D hpq ht hl, map_sub])
    (fun D t ℓ ht hℓ => by
      have h1 : ∀ v : {v : D.L // v ≠ ℓ},
          (if v.1 ∈ D.legs t then
            wheelsOperator k s hs ((D.fuse v.1 ℓ v.2).numLegs s)
              (TangleSpace.of k κ (D.fuse v.1 ℓ v.2)) else 0)
          = wheelsOperator k s hs (((D.legs s).filterMap fun l =>
              if h : l ≠ ℓ then some (⟨l, h⟩ : {l : D.L // l ≠ ℓ}) else none).length)
              (if v.1 ∈ D.legs t then TangleSpace.of k κ (D.fuse v.1 ℓ v.2) else 0) := by
        intro v
        split_ifs
        · rfl
        · rw [map_zero]
      rw [Finset.sum_congr rfl fun v _ => h1 v, ← map_sum, TangleSpace.of_link D ht hℓ,
        map_zero])

end Jacobi
