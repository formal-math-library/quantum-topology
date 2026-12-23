/-
The torsion of a representation read on a marked Heegaard splitting.
-/
import Canon.Lemmas.Gauge.SplittingTorsion.Pair
import Canon.Other.Proofs.Manifold.Casson.Heegaard
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The torsion of a representation on a marked splitting

Standard generators of the surface of a Heegaard splitting and free generators of the groups of
the two handlebodies give the words of the surface generators and, with a representation of the
group of the manifold, representations of the two free groups that agree on the surface, hence a
torsion.  A marking of Casson gives such generators; no crossing is asked for here.

* `Gauge.SplittingTorsion.SplittingGenerators`, with `leftWord`, `rightWord`, `leftRep`,
  `rightRep` and `torsion`.
* `Gauge.SplittingTorsion.SplittingGenerators.ofMarking`.
-/

open Set Topology Matrix FundamentalGroup
open scoped Manifold

noncomputable section

namespace Gauge.SplittingTorsion

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Generators of a splitting: standard ones of the surface, free ones of the handlebodies. -/
structure SplittingGenerators (g : ℕ) (U V : Set M) where
  /-- `U` and `V` are the handlebodies of a splitting of genus `g`. -/
  splitting : Canon.IsHeegaardSplitting g U V
  /-- The base point. -/
  base : ↥(U ∩ V)
  /-- The generators `aᵢ`. -/
  a : Fin g → FundamentalGroup ↥(U ∩ V) base
  /-- The generators `bᵢ`. -/
  b : Fin g → FundamentalGroup ↥(U ∩ V) base
  /-- They are standard generators of the surface group. -/
  generators : Canon.CharacterVariety.IsStandardSurfaceGenerators a b
  /-- Free generators of the group of the first handlebody. -/
  freeLeft : FreeGroup (Fin g) ≃* FundamentalGroup ↥U (Set.inclusion inter_subset_left base)
  /-- Free generators of the group of the second handlebody. -/
  freeRight : FreeGroup (Fin g) ≃* FundamentalGroup ↥V (Set.inclusion inter_subset_right base)

namespace SplittingGenerators

variable {g : ℕ} {U V : Set M} (S : SplittingGenerators g U V)

/-- The surface generators, in the order `aᵢ`, `bᵢ`. -/
def generator (j : Fin g × Fin 2) : FundamentalGroup ↥(U ∩ V) S.base :=
  ![S.a j.1, S.b j.1] j.2

/-- The surface generators as words in the generators of the first handlebody. -/
def leftWord (j : Fin g × Fin 2) : FreeGroup (Fin g) :=
  S.freeLeft.symm (FundamentalGroup.map
    ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ S.base
    (S.generator j))

/-- The surface generators as words in the generators of the second handlebody. -/
def rightWord (j : Fin g × Fin 2) : FreeGroup (Fin g) :=
  S.freeRight.symm (FundamentalGroup.map
    ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ S.base
    (S.generator j))

/-- The free generators of the first handlebody as loops of the manifold. -/
def leftLoops : FreeGroup (Fin g) →* FundamentalGroup M S.base :=
  (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M))
    (Set.inclusion inter_subset_left S.base)).comp S.freeLeft.toMonoidHom

/-- The free generators of the second handlebody as loops of the manifold. -/
def rightLoops : FreeGroup (Fin g) →* FundamentalGroup M S.base :=
  (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, M))
    (Set.inclusion inter_subset_right S.base)).comp S.freeRight.toMonoidHom

variable {n : Type} [Fintype n] [DecidableEq n] {x₀ : M}

/-- A representation of the group of the manifold at the base point of the generators, moved
along a path from `x₀`. -/
def matrixRep (ρ : FundamentalGroup M x₀ →* specialOrthogonalGroup n ℝ)
    (q : Path x₀ (S.base : M)) : FundamentalGroup M S.base →* Matrix n n ℝ :=
  ((specialOrthogonalGroup n ℝ).subtype.comp ρ).comp
    (fundamentalGroupMulEquivOfPath q).symm.toMonoidHom

/-- The torsion of a representation on the generators of a splitting. -/
def torsion (ρ : FundamentalGroup M x₀ →* specialOrthogonalGroup n ℝ)
    (q : Path x₀ (S.base : M)) : ℝ :=
  pairTorsion (Canon.SurfaceWord.orientableWord g) S.leftWord S.rightWord
    ((S.matrixRep ρ q).comp S.leftLoops) ((S.matrixRep ρ q).comp S.rightLoops)

/-- The generators of a marking. -/
def ofMarking [IsManifold (𝓡 3) 1 M] {o : Canon.ManifoldOrientation (𝓡 3) M}
    (m : Canon.HeegaardMarking o g U V) : SplittingGenerators g U V where
  splitting := m.splitting
  base := m.base
  a := m.a
  b := m.b
  generators := m.generators
  freeLeft := m.freeLeft
  freeRight := m.freeRight

end SplittingGenerators

end Gauge.SplittingTorsion
