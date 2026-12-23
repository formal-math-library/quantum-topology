/-
The reduced multiplication and comultiplication of Khovanov's Frobenius algebra.
-/
import Canon.Lemmas.Khovanov.ReducedQuotient
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The reduced pair-of-pants maps

Let `V = R[ε]` be Khovanov's Frobenius algebra: it is free on the two generators `v₊ = 1` and
`v₋ = ε`, its multiplication `∇ : V ⊗ V → V` is the product of dual numbers
(`v₊ ⊗ v₊ ↦ v₊`, `v₊ ⊗ v₋ ↦ v₋`, `v₋ ⊗ v₊ ↦ v₋`, `v₋ ⊗ v₋ ↦ 0`) and its comultiplication
`Δ : V → V ⊗ V` is `KhovanovB.comul R` (`v₋ ↦ v₋ ⊗ v₋`, `v₊ ↦ v₋ ⊗ v₊ + v₊ ⊗ v₋`).  In the
sources `V` is the group of the unknot, and `∇` and `Δ` are the maps of the merging and of the
splitting pair of pants.

Write `⟨v₋⟩ = R ∙ ε` for the submodule spanned by `v₋` and `π : V → V / ⟨v₋⟩` for the quotient
map; `V / ⟨v₋⟩` is the group of the unknot with a marked point in the reduced theory.
Multiplication by any element preserves `⟨v₋⟩`, and `(id ⊗ π) (Δ v₋) = v₋ ⊗ π v₋ = 0`, so `∇` and
`Δ` pass to the quotient of the right-hand tensor factor.  The induced maps take the place of
`∇` and `Δ` when the marked component is one of the circles that are merged or split.

## Main definitions

* `KhovanovB.reducedPants R`: the pair `(∇r, Δr)` of the two induced maps, where
  `∇r = KhovanovB.reducedPants.mul R : V ⊗ (V / ⟨v₋⟩) → V / ⟨v₋⟩` is `a ⊗ π b ↦ π (a * b)` and
  `Δr = KhovanovB.reducedPants.comul R : V / ⟨v₋⟩ → V ⊗ (V / ⟨v₋⟩)` is `π a ↦ (id ⊗ π) (Δ a)`.
-/

open scoped TensorProduct DualNumber

namespace KhovanovB

variable (R : Type*) [CommRing R]

/-- The map `∇r : V ⊗ (V / ⟨v₋⟩) → V / ⟨v₋⟩` to which the multiplication of `V = R[ε]` descends,
the quotient by `⟨v₋⟩ = R ∙ ε` being taken in the right-hand tensor factor:
`∇r (a ⊗ [b]) = [a * b]` for `a b : V`.  It is well defined because multiplication by `a` maps
`⟨v₋⟩` into itself. -/
noncomputable def reducedPants.mul :
    R[ε] ⊗[R] (R[ε] ⧸ R ∙ (ε : R[ε])) →ₗ[R] R[ε] ⧸ R ∙ (ε : R[ε]) :=
  TensorProduct.lift <|
    Submodule.mapQLinear (R ∙ (ε : R[ε])) (R ∙ (ε : R[ε])) ∘ₗ
      (LinearMap.mul R R[ε]).codRestrict _ fun a _ hb => mul_mem_span_eps a hb

/-- The map `Δr : V / ⟨v₋⟩ → V ⊗ (V / ⟨v₋⟩)` that the comultiplication `Δ = KhovanovB.comul R`
of `V = R[ε]` induces, the quotient by `⟨v₋⟩ = R ∙ ε` being taken in the right-hand tensor
factor: `Δr [a] = (id ⊗ π) (Δ a)` for `a : V`, where `π : V → V / ⟨v₋⟩` is the quotient map.  It
is well defined because `(id ⊗ π) (Δ v₋) = v₋ ⊗ [v₋] = 0`. -/
noncomputable def reducedPants.comul :
    R[ε] ⧸ R ∙ (ε : R[ε]) →ₗ[R] R[ε] ⊗[R] (R[ε] ⧸ R ∙ (ε : R[ε])) :=
  (R ∙ (ε : R[ε])).liftQ ((R ∙ (ε : R[ε])).mkQ.lTensor R[ε] ∘ₗ KhovanovB.comul R) <|
    (Submodule.span_singleton_le_iff_mem _ _).2 <| by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, comul_eps, LinearMap.lTensor_tmul, mkQ_eps,
        TensorProduct.tmul_zero]

/-- The reduced pair-of-pants maps `(∇r, Δr)` of Khovanov's Frobenius algebra `V = R[ε]`.  Here
`V` is free on the generators `v₊ = 1` and `v₋ = ε`; the multiplication `∇ : V ⊗ V → V` is the
product of dual numbers, so that `∇ (v₊ ⊗ v₊) = v₊`, `∇ (v₊ ⊗ v₋) = ∇ (v₋ ⊗ v₊) = v₋` and
`∇ (v₋ ⊗ v₋) = 0`; the comultiplication `Δ : V → V ⊗ V` is `KhovanovB.comul R`, with
`Δ v₋ = v₋ ⊗ v₋` and `Δ v₊ = v₋ ⊗ v₊ + v₊ ⊗ v₋`; and `⟨v₋⟩ = R ∙ ε` is the submodule spanned by
`v₋`, the quotient by which is taken in the right-hand tensor factor.  The first component is the
reduced multiplication `∇r : V ⊗ (V / ⟨v₋⟩) → V / ⟨v₋⟩`, the map to which `∇` descends:
`∇r (a ⊗ [b]) = [a * b]`.  The second component is the reduced comultiplication
`Δr : V / ⟨v₋⟩ → V ⊗ (V / ⟨v₋⟩)`, the map that `Δ` induces: `Δr [a] = (id ⊗ π) (Δ a)`.  Here
`a b : V`, the map `π : V → V / ⟨v₋⟩` is the quotient map and `[a] = π a`.

See more: kronheimer-mrowka-unknot-detector p.122
See more: kronheimer-mrowka-unknot-detector p.121
See more: kronheimer-mrowka-unknot-detector p.116
Convention: the notion is the pair `(∇r, Δr)`; the source has `R = ℤ`, here `R` is any commutative ring; the source's `ℤ/4`-grading of `V` (`v₊` in degree `0`, `v₋` in degree `2`) is not a datum of the two maps: for it `∇r` is homogeneous of degree `0` and `Δr` of degree `2`. -/
noncomputable def reducedPants :
    (R[ε] ⊗[R] (R[ε] ⧸ R ∙ (ε : R[ε])) →ₗ[R] R[ε] ⧸ R ∙ (ε : R[ε])) ×
      (R[ε] ⧸ R ∙ (ε : R[ε]) →ₗ[R] R[ε] ⊗[R] (R[ε] ⧸ R ∙ (ε : R[ε]))) :=
  (reducedPants.mul R, reducedPants.comul R)

end KhovanovB
