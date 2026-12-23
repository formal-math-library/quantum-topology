import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearComplex
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.Flat.Basic

/-!
# The degree pieces of the linear complex

The linear complex of free generators is graded by their degrees; each piece is free, and the
differential lowers the degree by one.

* `DerivedGeometry.FreeGenerators.linearPiece G d`: the piece of degree `d`;
* `DerivedGeometry.FreeGenerators.linearDiff G d`: the differential out of degree `d + 1`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.FreeGenerators

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

/-- The chains of the linear complex of degree `d`. -/
noncomputable def linearPiece (d : ℕ) : Submodule A.zeroHomology G.LinearModule :=
  Finsupp.supported A.zeroHomology A.zeroHomology {i | G.degree i = d}

theorem mem_linearPiece {d : ℕ} {z : G.LinearModule} :
    z ∈ G.linearPiece d ↔ ∀ i, G.degree i ≠ d → z i = 0 :=
  Finsupp.mem_supported' _ _

noncomputable instance linearPieceAddCommGroup (d : ℕ) : AddCommGroup (G.linearPiece d) :=
  Submodule.addCommGroup _

instance linearPiece_projective (d : ℕ) : Module.Projective A.zeroHomology (G.linearPiece d) :=
  Module.Projective.of_equiv (Finsupp.supportedEquivFinsupp {i | G.degree i = d}).symm

variable [Algebra ℚ k]

/-- The differential lowers the degree by one. -/
theorem linearD_mem_linearPiece {d : ℕ} {z : G.LinearModule} (hz : z ∈ G.linearPiece (d + 1)) :
    G.linearD z ∈ G.linearPiece d := by
  rw [← z.sum_single, map_finsuppSum]
  refine Submodule.sum_mem _ fun i hi => ?_
  show G.linearD (Finsupp.single i (z i)) ∈ _
  rw [linearD_single]
  refine Submodule.smul_mem _ _ ((G.mem_linearPiece).2 fun j hj => ?_)
  have hd : G.degree i = d + 1 := by_contra fun h =>
    Finsupp.mem_support_iff.1 hi ((G.mem_linearPiece).1 hz i h)
  exact G.linearPart_apply_eq_zero (A.obj.d_mem (G.gen_mem i)) (by omega)

/-- The differential from degree `d + 1` to degree `d`. -/
noncomputable def linearDiff (d : ℕ) :
    G.linearPiece (d + 1) →ₗ[A.zeroHomology] G.linearPiece d :=
  G.linearD.restrict fun _ hz => G.linearD_mem_linearPiece hz

theorem coe_linearDiff {d : ℕ} (z : G.linearPiece (d + 1)) :
    (G.linearDiff d z).1 = G.linearD z.1 := rfl

end DerivedGeometry.FreeGenerators
