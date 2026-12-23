import Canon.AlgebraicGeometry.DModule.Basic
import Canon.RepresentationTheory.GeometricLanglands.WeakAction
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Derivation.Lie

noncomputable section

open scoped TensorProduct DirectSum

namespace Algebra

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]
  (F : Type*) [AddCommGroup F] [Module (diffOp k A) F]

/-- A filtration `θ = {F^0 ⊆ F^1 ⊆ ⋯}` of a left `D_X`-module `F` (`X = Spec A`): subgroups
`F^j` with `F = ⋃_j F^j` and `D_X^i F^j ⊆ F^{i+j}` for all `i, j`, `D_X^i` the operators of
order `≤ i`. The case `i = 0` makes each `F^j` an `O_X`-submodule, the case `i = 1` (`1 ∈ D^1`)
makes the `F^j` increase.
See more: Bernstein, *Algebraic theory of D-modules*, §8, unnumbered.
Catalogue: rt-def-filtration-d-x-module. -/
structure DModuleFiltration where
  /-- The piece `F^j`. -/
  piece : ℕ → AddSubgroup F
  /-- `D_X^i F^j ⊆ F^{i+j}`. -/
  smul_mem {i j : ℕ} (P : diffOp k A) :
    (P : Module.End k A) ∈ diffOpOrderLT (AlgHom.id k A) (i + 1) →
      ∀ m ∈ piece j, P • m ∈ piece (i + j)
  /-- `F = ⋃_j F^j`. -/
  exhaustive (m : F) : ∃ j, m ∈ piece j

namespace DModuleFiltration

variable {k A F} (θ : DModuleFiltration k A F)

/-- The piece `F^{i-1}` below `F^i`, with `F^{-1} = 0`.
See more: Bernstein, *Algebraic theory of D-modules*, §8, unnumbered.
Catalogue: rt-def-associated-graded-module-f-filtered-d-module. -/
def pieceBelow : ℕ → AddSubgroup F
  | 0 => ⊥
  | i + 1 => θ.piece i

/-- The graded piece `gr_i F = F^i / F^{i-1}` (so `gr_0 F = F^0`).
See more: Bernstein, *Algebraic theory of D-modules*, §8, unnumbered.
Catalogue: rt-def-associated-graded-module-f-filtered-d-module. -/
abbrev gradedPiece (i : ℕ) : Type _ := θ.piece i ⧸ (θ.pieceBelow i).addSubgroupOf (θ.piece i)

/-- The associated graded module `F̄ = ⊕_i F^i / F^{i-1}`.
See more: Bernstein, *Algebraic theory of D-modules*, §8, unnumbered.
Catalogue: rt-def-associated-graded-module-f-filtered-d-module. -/
abbrev associatedGraded : Type _ := ⨁ i, θ.gradedPiece i

/-- The action on `F̄` of the symbol `σ_i(P) ∈ Σ_i = D^i / D^{i-1}` of an operator `P` of order
`≤ i`: `gr_j F → gr_{i+j} F`, `[m] ↦ [P m]`; this is the `Σ`-module structure of `F̄`.
See more: Bernstein, *Algebraic theory of D-modules*, §8, unnumbered.
Catalogue: rt-def-associated-graded-module-f-filtered-d-module. -/
def symbolAction {i : ℕ} (P : diffOp k A)
    (hP : (P : Module.End k A) ∈ diffOpOrderLT (AlgHom.id k A) (i + 1)) (j : ℕ) :
    θ.gradedPiece j →+ θ.gradedPiece (i + j) :=
  QuotientAddGroup.map _ _
    { toFun := fun m => ⟨P • (m : F), θ.smul_mem P hP m m.2⟩
      map_zero' := Subtype.ext (smul_zero P)
      map_add' := fun m m' => Subtype.ext (smul_add P (m : F) m') }
    (by
      intro m hm
      rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
      rw [AddSubgroup.mem_addSubgroupOf] at hm
      cases j with
      | zero =>
        show P • (m : F) ∈ _
        rw [show (m : F) = 0 from hm, smul_zero]
        exact zero_mem _
      | succ j => exact θ.smul_mem P hP _ hm)

end DModuleFiltration

end Algebra

namespace LieModule

variable {k A L : Type*} [CommRing k] [CommRing A] [Algebra k A] [LieRing L] [LieAlgebra k L]
  (α : L →ₗ⁅k⁆ Derivation k A A)

/-- A `U°`-module, `U° = O_X ⊗_k U(g)` for the action `α : g → Der_k(A)` of `g` on the functions
`A`: an `A`-module `V` (a `k`-module through `k → A`) with a `k`-linear `g`-module structure
(`LieModule k L V`, so `ξ ↦ ξv` is `k`-linear, as for a module over the `k`-algebra
`O_X ⊗_k U(g)`) satisfying the Leibniz rule `ξ(a v) = α(ξ)(a) v + a ξv`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §2,
unnumbered (p. 22, prose).
Catalogue: rt-con-u-module-structure-v-o-x-f-induced-filtration. -/
class IsLeibnizCompatible (V : Type*) [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] [LieRingModule L V] [LieModule k L V] : Prop where
  lie_smul (x : L) (a : A) (v : V) : ⁅x, a • v⁆ = α x a • v + a • ⁅x, v⁆

variable (V F : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [AddCommGroup F] [Module k F]

/-- The filtration of the `U°`-module `V ⊗_{O_X} (O_X ⊗_k F) = V ⊗_k F` (with the Lie action
`ξ(v ⊗ s) = ξv ⊗ s + v ⊗ ξs`) induced by a filtration `F_i` of `O_X ⊗_k F`: the image of
`V ⊗_{O_X} F_i`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §2,
unnumbered (p. 22, prose).
Catalogue: rt-con-u-module-structure-v-o-x-f-induced-filtration. -/
def tensorFiltration (Fil : ℕ → Submodule A (A ⊗[k] F)) (i : ℕ) : Submodule A (V ⊗[k] F) :=
  LinearMap.range ((TensorProduct.AlgebraTensorModule.cancelBaseChange k A A V F).toLinearMap ∘ₗ
    (Fil i).subtype.lTensor V)

end LieModule
