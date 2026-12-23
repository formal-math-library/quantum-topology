/-
Graded bimodules over two graded algebras.
-/
import Canon.Algebra.MonoidAlgebra.GroupRing
import Canon.GradedModule.RightByGroup

/-!
# Graded bimodules

For `ℤ`-graded algebras `A` and `B`, an `A`-`B`-bimodule graded by an additive group `Λ` with a
distinguished element one, so that both actions add the degrees.

## Main definitions

* `RightGradedModuleCat.GradedBimodule 𝒜 ℬ Λ`: a graded bimodule.
-/

universe u v w

open MulOpposite

namespace RightGradedModuleCat

variable {k : Type w} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- A `Λ`-graded bimodule over `ℤ`-graded algebras `A` and `B`: an `A`-`B`-bimodule, the ground
ring acting alike from both sides, that is the internal direct sum of subspaces `deg z`,
`z : Λ`, stable under the ground ring, such that both actions add the degrees.

Convention: graded by any additive group with a distinguished element one, the complex numbers in the source; a piece is a k-submodule, given as an additive subgroup stable under the scalars.

See more: webster-knot-invariants-higher-rep p.63 -/
structure GradedBimodule (𝒜 : ℤ → Submodule k A) (ℬ : ℤ → Submodule k B) (Λ : Type v)
    [AddCommGroupWithOne Λ] [DecidableEq Λ] where
  /-- The underlying type. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isLeftModule : Module A carrier]
  [isRightModule : Module Bᵐᵒᵖ carrier]
  [smulComm : SMulCommClass A Bᵐᵒᵖ carrier]
  /-- The ground ring acts alike through both algebras. -/
  central : ∀ (r : k) (p : carrier), algebraMap k A r • p = op (algebraMap k B r) • p
  /-- The piece of each degree. -/
  deg : Λ → AddSubgroup carrier
  /-- The bimodule is the internal direct sum of its pieces. -/
  isInternal : DirectSum.IsInternal deg
  /-- The left action adds the degrees. -/
  smul_mem : ∀ {n : ℤ} {z : Λ} {a : A} {p : carrier}, a ∈ 𝒜 n → p ∈ deg z →
    a • p ∈ deg ((n : Λ) + z)
  /-- The right action adds the degrees. -/
  op_smul_mem : ∀ {n : ℤ} {z : Λ} {b : B} {p : carrier}, b ∈ ℬ n → p ∈ deg z →
    op b • p ∈ deg (z + (n : Λ))
  /-- The ground ring keeps every piece. -/
  algebraMap_smul_mem : ∀ (r : k) {z : Λ} {p : carrier}, p ∈ deg z →
    algebraMap k A r • p ∈ deg z

namespace GradedBimodule

section Instances

variable {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} {Λ : Type v} [AddCommGroupWithOne Λ]
  [DecidableEq Λ] (G : GradedBimodule 𝒜 ℬ Λ)

instance : AddCommGroup G.carrier :=
  G.isAddCommGroup

instance : Module A G.carrier :=
  G.isLeftModule

instance : Module Bᵐᵒᵖ G.carrier :=
  G.isRightModule

instance : SMulCommClass A Bᵐᵒᵖ G.carrier :=
  G.smulComm

end Instances

end GradedBimodule

end RightGradedModuleCat
