import Mathlib.RingTheory.TensorProduct.Basic
import Canon.RingTheory.GradedCompletion
import Canon.ChordDiagram.Horizontal

/-!
# Drinfeld associators as series in two free variables

A Drinfeld associator over a commutative `ℚ`-algebra `k`, with parameter `μ : k`, is a series
`Φ(A, B)` in two noncommuting variables that is group-like and satisfies the two-cycle, hexagon
and pentagon relations.  The series lives in the graded completion of the free algebra
`k⟨A, B⟩`, written as power series in a central variable `T` whose coefficient of `T ^ d` is the
part of degree `d`.

## Main definitions

* `Associator.eval Φ a b`: the substitution `Φ(T a, T b)` at two elements of a `k`-algebra, a
  power series whose coefficient of `T ^ d` is the part of degree `d` of `Φ` applied to `a`, `b`.
* `Associator.IsGroupLike Φ`: the series `Φ` is group-like.
* `Associator.IsDrinfeldAssociator μ Φ`: the predicate.
-/

open PowerSeries TensorProduct

namespace Associator

variable {k : Type*} [CommRing k]

/-- The substitution `Φ(T a, T b)` of formal multiples of two elements `a`, `b` of a `k`-algebra
`S` into a series `Φ` in two noncommuting variables: an element of `S⟦T⟧`, with `T` central,
whose coefficient of `T ^ d` is the part of degree `d` of `Φ` with `a` put for the first variable
and `b` for the second.  This is the sense of `Φ(ħ t₁₂, ħ t₂₃)` in Drinfeld's `U(g)^{⊗ 3}⟦ħ⟧`.

See more: egno-tensor-categories p.285 ; entries p.4566
Convention: `Φ(ħ a, ħ b)` in `S⟦ħ⟧`, as in `Φ(ħ t₁₂, ħ t₂₃)`, with `ħ` central; for `a`, `b` of degree one it is `Φ(a, b)` in the completion. Series `u`, `v` in a `T` with no constant term are substituted by the same map, with `S` their algebra and then `ħ = 1`: a finite sum in each degree. -/
noncomputable def eval {S : Type*} [Ring S] [Algebra k S]
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a b : S) : PowerSeries S :=
  PowerSeries.map (FreeAlgebra.lift k ![a, b]).toRingHom (Φ : PowerSeries (FreeAlgebra k (Fin 2)))

/-- The coproduct of the free algebra for which the variables are primitive: the algebra map
with `x ↦ x ⊗ 1 + 1 ⊗ x` for every variable `x`. -/
noncomputable def freeComul (k : Type*) [CommRing k] (X : Type*) :
    FreeAlgebra k X →ₐ[k] FreeAlgebra k X ⊗[k] FreeAlgebra k X :=
  FreeAlgebra.lift k fun x => FreeAlgebra.ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] FreeAlgebra.ι k x

/-- The series `exp(c a T) = ∑ₙ (cⁿ / n!) aⁿ Tⁿ` for a scalar `c` and an element `a` of a
`k`-algebra, `k` a commutative `ℚ`-algebra. -/
noncomputable def expSeries [Algebra ℚ k] {S : Type*} [Ring S] [Algebra k S] (c : k) (a : S) :
    PowerSeries S :=
  PowerSeries.mk fun n => (algebraMap ℚ k (n.factorial : ℚ)⁻¹ * c ^ n) • a ^ n

/-- A series `Φ` in noncommuting variables, an element of the graded completion of the free
algebra on a set `X` of variables, is group-like: its term of degree `0` is `1` and, for the
coproduct `Δ` of the free algebra for which every variable is primitive, the coproduct of its
term of degree `d` is `∑_{i + j = d} Φᵢ ⊗ Φⱼ`.  In the completed tensor product this says
`Δ Φ = Φ ⊗ Φ`.

See more: standard textbooks -/
structure IsGroupLike {X : Type*} (Φ : GradedCompletion (FreeAlgebra.gradedPart k X)) : Prop where
  /-- The term of degree `0` is `1`. -/
  component_zero : GradedCompletion.component (FreeAlgebra.gradedPart k X) 0 Φ = 1
  /-- `Δ Φ = Φ ⊗ Φ`, degree by degree. -/
  comul_component : ∀ d : ℕ,
    freeComul k X (GradedCompletion.component (FreeAlgebra.gradedPart k X) d Φ) =
      ∑ p ∈ Finset.antidiagonal d,
        GradedCompletion.component (FreeAlgebra.gradedPart k X) p.1 Φ ⊗ₜ[k]
          GradedCompletion.component (FreeAlgebra.gradedPart k X) p.2 Φ

variable [Algebra ℚ k]

/-- A Drinfeld associator with parameter `μ` over a commutative `ℚ`-algebra `k`: a series
`Φ(A, B)` in two noncommuting variables, an element of the graded completion of the free
algebra `k⟨A, B⟩`, such that

* `Φ` is group-like, for the coproduct with `A` and `B` primitive;
* `Φ(B, A) Φ(A, B) = 1`;
* `exp(μ A / 2) Φ(C, A) exp(μ C / 2) Φ(B, C) exp(μ B / 2) Φ(A, B) = 1` with `C = -A - B`;
* the pentagon relation
  `Φ(t₁₂, t₂₃ + t₂₄) Φ(t₁₃ + t₂₃, t₃₄) = Φ(t₂₃, t₃₄) Φ(t₁₂ + t₁₃, t₂₄ + t₃₄) Φ(t₁₂, t₂₃)`
  holds in the completion of the algebra of horizontal chord diagrams on four strands, whose
  generators `t_ij` satisfy the infinitesimal pure braid relations.

See more: standard textbooks
Convention: this is the set `M_μ(k)` of Drinfeld; the hexagon relations are the second and the third condition, in the form with `exp(μ A / 2)`, so that `μ = 1` goes with the R-matrix `exp(t / 2)` and `μ = 2 π i` with the Knizhnik–Zamolodchikov associator; `μ = 0` is allowed. -/
structure IsDrinfeldAssociator (μ : k)
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) : Prop where
  /-- `exp(μ A / 2) Φ(C, A) exp(μ C / 2) Φ(B, C) exp(μ B / 2) Φ(A, B) = 1`, `C = -A - B`. -/
  hexagon :
    expSeries ((2⁻¹ : ℚ) • μ) (FreeAlgebra.ι k (0 : Fin 2)) *
      eval Φ (-FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k (1 : Fin 2))
        (FreeAlgebra.ι k (0 : Fin 2)) *
      expSeries ((2⁻¹ : ℚ) • μ) (-FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k (1 : Fin 2)) *
      eval Φ (FreeAlgebra.ι k (1 : Fin 2))
        (-FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k (1 : Fin 2)) *
      expSeries ((2⁻¹ : ℚ) • μ) (FreeAlgebra.ι k (1 : Fin 2)) *
      eval Φ (FreeAlgebra.ι k (0 : Fin 2)) (FreeAlgebra.ι k (1 : Fin 2)) = 1
  /-- The pentagon relation on four strands. -/
  pentagon :
    eval Φ (ChordDiagram.HorizontalAlgebra.chord k (0 : Fin 4) 1 (by decide))
        (ChordDiagram.HorizontalAlgebra.chord k (1 : Fin 4) 2 (by decide) +
          ChordDiagram.HorizontalAlgebra.chord k (1 : Fin 4) 3 (by decide)) *
      eval Φ (ChordDiagram.HorizontalAlgebra.chord k (0 : Fin 4) 2 (by decide) +
          ChordDiagram.HorizontalAlgebra.chord k (1 : Fin 4) 2 (by decide))
        (ChordDiagram.HorizontalAlgebra.chord k (2 : Fin 4) 3 (by decide)) =
    eval Φ (ChordDiagram.HorizontalAlgebra.chord k (1 : Fin 4) 2 (by decide))
        (ChordDiagram.HorizontalAlgebra.chord k (2 : Fin 4) 3 (by decide)) *
      eval Φ (ChordDiagram.HorizontalAlgebra.chord k (0 : Fin 4) 1 (by decide) +
          ChordDiagram.HorizontalAlgebra.chord k (0 : Fin 4) 2 (by decide))
        (ChordDiagram.HorizontalAlgebra.chord k (1 : Fin 4) 3 (by decide) +
          ChordDiagram.HorizontalAlgebra.chord k (2 : Fin 4) 3 (by decide)) *
      eval Φ (ChordDiagram.HorizontalAlgebra.chord k (0 : Fin 4) 1 (by decide))
        (ChordDiagram.HorizontalAlgebra.chord k (1 : Fin 4) 2 (by decide))
  /-- `Φ` is group-like. -/
  groupLike :
    IsGroupLike Φ
  /-- `Φ(B, A) Φ(A, B) = 1`. -/
  swap_mul :
    eval Φ (FreeAlgebra.ι k (1 : Fin 2)) (FreeAlgebra.ι k (0 : Fin 2)) *
      eval Φ (FreeAlgebra.ι k (0 : Fin 2)) (FreeAlgebra.ι k (1 : Fin 2)) = 1

end Associator
