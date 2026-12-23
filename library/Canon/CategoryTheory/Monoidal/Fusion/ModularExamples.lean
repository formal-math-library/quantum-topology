import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Mathlib.CategoryTheory.Quotient

noncomputable section

universe v u w

open Complex

namespace CategoryTheory.RibbonCategory

open MonoidalCategory

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C]

variable {k : Type w} [AddCommGroup k] (G : (𝟙_ C ⟶ 𝟙_ C) →+ k)

/-- The trace `tr_G(f) = G(cl f)` of `f : X ⟶ X` induced by an additive invariant `G` of closed
diagrams: `G` of the closure `𝟙 → X ⊗ X* → X** ⊗ X* → 𝟙` through the canonical pivotal structure.
The tensor product is bilinear (`MonoidalPreadditive`), so `tr_G` is additive.
See more: rowell-wang-math-tqc, §6.1.3, unnumbered, citing [129, Chapter XII], [127].
Catalogue: qt-con-temperley-lieb-jones-skein-theoretic-construction-of-modular. -/
def invariantTrace [MonoidalPreadditive C] {X : C} (f : X ⟶ X) : k :=
  G (η_ X Xᘁ ≫ (f ≫ canonicalPivotal X) ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ)

/-- `f : X ⟶ Y` is negligible for `tr_G`: `tr_G(f ≫ g) = 0` for every `g : Y ⟶ X`.
See more: rowell-wang-math-tqc, §6.1.3, unnumbered, citing [129, Chapter XII], [127].
Catalogue: qt-con-temperley-lieb-jones-skein-theoretic-construction-of-modular. -/
def IsNegligible [MonoidalPreadditive C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ g : Y ⟶ X, invariantTrace G (f ≫ g) = 0

/-- The relation `f ~ f'` iff `f - f'` is negligible for `tr_G`.
See more: rowell-wang-math-tqc, §6.1.3, unnumbered, citing [129, Chapter XII], [127].
Catalogue: qt-con-temperley-lieb-jones-skein-theoretic-construction-of-modular. -/
def negligibleRel [MonoidalPreadditive C] : HomRel C := fun _ _ f f' => IsNegligible G (f - f')

/-- `T̄`: the quotient of `T` by the negligible morphisms for `tr_G`, as a category (its monoidal,
braided and ribbon structure needs a monoidal quotient by a tensor ideal, not built here: the
tensor-ideal closure of `negligibleRel` is unproved).
See more: rowell-wang-math-tqc, §6.1.3, unnumbered, citing [129, Chapter XII], [127].
Catalogue: qt-con-temperley-lieb-jones-skein-theoretic-construction-of-modular. -/
abbrev NegligibleQuotient [MonoidalPreadditive C] : Type u :=
  CategoryTheory.Quotient (negligibleRel G)

end Ribbon
end CategoryTheory.RibbonCategory

namespace QuantumGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)

/-- Auxiliary: the order `ℓ = m (k + ȟ)` of `G_k`, `m` the edge multiplicity (`1` for one node),
`ȟ = h` an input (the dual Coxeter number of `g`, supplied by the caller).
See more: rowell-wang-math-tqc, §6.1.3, unnumbered (auxiliary; the printed notion is
`CartanMatrix.DynkinType.levelOrder`).
Catalogue: qt-not-abbreviated-notation-g-k-for-integer-level-quantum-group-mod. -/
def levelOrder (h k : ℕ) : ℕ := max 1 A.dynkinEdgeMultiplicity * (k + h)

/-- Auxiliary: the composite `z ↦ v(ρ(z))` for any algebra `u`, `u`-module `P` and linear `v`: a
central `z` acts on `P` by `ρ(z)`, then `v` is applied. BCGP's map `Z → V(S¹ × S¹)` fixes `u` (the
small quantum group), `P`, `V(S¹ × S¹)` and `v` (the solid torus with `P`-coloured core carrying
the coupon); it is not realised until the BCGP functor `V` and the modules `P_i` exist.
See more: bcgp-non-semisimple-tqft, §6.6, unnumbered (auxiliary; the printed notion is the map
`Z → V(S¹ × S¹)`, not realised).
Catalogue: qt-con-map-from-the-center-of-the-small-quantum-group-to-v-s-s. -/
def centerToTorusState {u P V : Type*} [Ring u] [Algebra ℂ u] [AddCommGroup P] [Module ℂ P]
    [Module u P] [IsScalarTower ℂ u P] [AddCommGroup V] [Module ℂ V]
    (v : Module.End ℂ P →ₗ[ℂ] V) : Subalgebra.center ℂ u →ₗ[ℂ] V :=
  v ∘ₗ (Algebra.lsmul ℂ ℂ P).toLinearMap ∘ₗ (Subalgebra.center ℂ u).val.toLinearMap

end QuantumGroup

namespace QuantumSl2

/-- The Kirby colour `Ω_γ = ∑_{k ∈ H_r} d(γ + k) V_{γ + k}` (`γ ∉ ℤ`), where `H_r = weightSetH r`,
`V_α = WeightModule.typical r α` and `d = normalization r` is the modified dimension.
`γ` lifts the degree.
The instance `[r.AtLeastTwo]` encodes the source's standing hypothesis on `r` (§2.1, p. 6), which
fixes the range of `V_α`.
See more: bcgp-non-semisimple-tqft.
Catalogue: qt-def-kirby-color. -/
def kirbyColor (r : ℕ) [r.AtLeastTwo] (γ : ℂ) (hγ : γ ∉ Set.range ((↑) : ℤ → ℂ)) :
    WeightModule.{0} r →₀ ℂ :=
  ∑ k ∈ weightSetH r, Finsupp.single (WeightModule.typical r (γ + k)
      (Set.mem_union_left _ fun ⟨n, hn⟩ => hγ ⟨n - k, by push_cast; linear_combination hn⟩))
    (normalization r (γ + k))

end QuantumSl2
