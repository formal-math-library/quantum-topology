/-
The conjugation that takes the bilinear pairing of closed manifolds to the sesquilinear one.
-/
import Canon.Bordism.Monoidal
import Canon.Bordism.UniversalPairing

/-!
# The conjugation between the two pairings

For a surface `S`, Freedman, Kitaev, Nayak, Slingerland, Walker and Wang have a bilinear pairing of
`S`-manifolds with `S̄`-manifolds and a sesquilinear pairing of `S`-manifolds.  The map between the
second factors that takes one pairing to the other is the conjugate linear extension of orientation
reversal.  For empty `S` both pairings are defined on the span of the closed manifolds.

* `Checks.ReverseConj.unionPairing`: the bilinear pairing, by disjoint union.
* `Checks.ReverseConj.forall_closedUniversalPairing_eq_iff`: the conjugation of the library takes it
  to the sesquilinear pairing, and no other map does.
-/

open BordismB

noncomputable section

namespace Checks.ReverseConj

/-- The bilinear pairing of the source for empty `S`: two closed manifolds pair to their disjoint
union. -/
def unionPairing (n : ℕ) :
    (DiffeoClass n →₀ ℂ) →ₗ[ℂ] (DiffeoClass n →₀ ℂ) →ₗ[ℂ] (DiffeoClass n →₀ ℂ) :=
  Finsupp.lsum ℂ fun M => LinearMap.toSpanSingleton ℂ _
    (Finsupp.lmapDomain ℂ ℂ (DiffeoClass.disjointUnion M))

variable {n : ℕ}

/-- The conjugation takes the bilinear pairing to the sesquilinear one. -/
theorem closedUniversalPairing_eq (x y : DiffeoClass n →₀ ℂ) :
    closedUniversalPairing n x y = unionPairing n x (DiffeoClass.reverseConj n y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single M a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | single N b => simp [closedUniversalPairing, unionPairing, DiffeoClass.reverseConj]

/-- The empty manifold is a unit for the bilinear pairing. -/
theorem unionPairing_empty (y : DiffeoClass n →₀ ℂ) :
    unionPairing n (Finsupp.single (DiffeoClass.mk (ClosedOrientedManifold.empty n)) 1) y = y := by
  have h : DiffeoClass.disjointUnion (DiffeoClass.mk (ClosedOrientedManifold.empty n)) = id := by
    funext N
    induction N using Quotient.ind with
    | _ N => exact DiffeoClass.mk_eq_mk.2 ⟨N.emptySum, N.preserves_emptySum⟩
  simp [unionPairing, h]

/-- **The map between the pairings of the source.**  A map of the span of the closed manifolds takes
the bilinear pairing to the sesquilinear one exactly when it is the conjugate linear extension of
orientation reversal. -/
theorem forall_closedUniversalPairing_eq_iff (g : (DiffeoClass n →₀ ℂ) → DiffeoClass n →₀ ℂ) :
    (∀ x y, closedUniversalPairing n x y = unionPairing n x (g y)) ↔
      g = DiffeoClass.reverseConj n := by
  refine ⟨fun h => funext fun y => ?_, ?_⟩
  · rw [← unionPairing_empty (g y), ← h, closedUniversalPairing_eq, unionPairing_empty]
  · rintro rfl
    exact closedUniversalPairing_eq

end Checks.ReverseConj
