/-
Bordisms with twisted `Hₙ`-structures.
-/
import Canon.Lemmas.ComplementaryLemmas.BarTwist.Structure

/-!
# Objects with twisted `Hₙ`-structures
-/

open Bundle Set Function Topology Manifold MulOpposite Bordism
open scoped ContDiff HnManifold

noncomputable section

universe u

namespace ComplementaryLemmas.BarTwist

variable {n : ℕ} [NeZero n] {G : Type u} [Group G] [TopologicalSpace G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}

/-- An object with another structure. -/
def object (Y : HnObject.{u} ρ) (S : HnStructure.{u} (𝓡 n) Y.germ.carrier ρ) : HnObject.{u} ρ :=
  { Y with germ := { Y.germ with hnStructure := S } }

variable {ι κ ν : Type*} {Y₀ : ι → HnObject.{u} ρ} {Y₁ : κ → HnObject.{u} ρ}
  {Y₂ : ν → HnObject.{u} ρ}

variable (B : BarData ρ)

variable {ι' κ' : Type*} {Y₀' : ι' → HnObject.{u} ρ} {Y₁' : κ' → HnObject.{u} ρ}

end ComplementaryLemmas.BarTwist
